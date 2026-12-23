//! Bytecode tokens and the constants of DS that they refer to.
//!
//! Token values follow OpenHSP hsp3struct.h and hspvar_core.h. The notices are in hsp-opcodes.tsv.

use crate::ax::{IID_SIZE, OVERLAPS, Script};
use crate::bytes::{u16_at, u32_at};

pub const MARK: u16 = 0;
pub const VAR: u16 = 1;
pub const STRING: u16 = 2;
pub const DNUM: u16 = 3;
pub const INUM: u16 = 4;
pub const STRUCT: u16 = 5;
pub const XLABEL: u16 = 6;
pub const LABEL: u16 = 7;
pub const EXTSYSVAR: u16 = 10;
pub const CMPCMD: u16 = 11;
pub const MODCMD: u16 = 12;
pub const INTFUNC: u16 = 13;
pub const SYSVAR: u16 = 14;
pub const PROGCMD: u16 = 15;
pub const DLLFUNC: u16 = 16;
pub const DLLCTRL: u16 = 17;
pub const TYPES: [&str; 18] = [
    "MARK",
    "VAR",
    "STRING",
    "DNUM",
    "INUM",
    "STRUCT",
    "XLABEL",
    "LABEL",
    "INTCMD",
    "EXTCMD",
    "EXTSYSVAR",
    "CMPCMD",
    "MODCMD",
    "INTFUNC",
    "SYSVAR",
    "PROGCMD",
    "DLLFUNC",
    "DLLCTRL",
];

const TYPE_MASK: u16 = 0x0fff;
pub const STATEMENT: u16 = 0x2000;
pub const ARGUMENT: u16 = 0x4000;
pub const WIDE: u16 = 0x8000;
/// Name of each flag, from the lowest bit above the type.
pub const FLAGS: [&str; 4] = ["single", "statement", "argument", "wide"];

/// Marks by their value. The operators come first.
pub const OPERATORS: [&str; 16] = [
    "add", "sub", "mul", "div", "mod", "and", "or", "xor", "eq", "ne", "gt", "lt", "ge", "le",
    "shr", "shl",
];
pub const OPEN: u32 = b'(' as u32;
pub const CLOSE: u32 = b')' as u32;
pub const OPEN_STRUCT: u32 = b'[' as u32;
pub const CLOSE_STRUCT: u32 = b']' as u32;
pub const OMITTED: u32 = b'?' as u32;
/// DLLCTRL values from here on are COM calls, by the index of the function.
pub const COM_FINFO_OFFSET: u32 = 0x1000;

const DOUBLE_SIZE: usize = 8;

#[derive(Clone, Copy)]
pub struct Token {
    /// The AX declares its size in 32 bits, so every offset fits.
    pub offset: u32,
    pub header: u16,
    pub kind: u16,
    pub value: u32,
    /// Words that a conditional skips when it fails.
    pub skip: Option<u16>,
}

impl Token {
    pub fn has(&self, flag: u16) -> bool {
        self.header & flag != 0
    }

    pub fn is_mark(&self, value: u32) -> bool {
        self.kind == MARK && self.value == value
    }

    pub fn is_operator(&self) -> bool {
        self.kind == MARK && self.value < OPERATORS.len() as u32
    }

    /// Whether it is goto or gosub.
    pub fn is_jump(&self) -> bool {
        self.kind == PROGCMD && self.value < 2
    }
}

/// The tokens of CS in order. The first incomplete one ends the sequence.
#[derive(Clone)]
pub struct Tokens<'a> {
    code: &'a [u8],
    pos: usize,
}

impl<'a> Tokens<'a> {
    pub fn new(code: &'a [u8]) -> Self {
        Self { code, pos: 0 }
    }
}

impl Iterator for Tokens<'_> {
    type Item = Result<Token, String>;

    fn next(&mut self) -> Option<Self::Item> {
        let start = self.pos;
        let rest = self.code.get(start..).filter(|rest| !rest.is_empty())?;
        let header = u16_at(rest, 0);
        let kind = header & TYPE_MASK;
        let wide = header & WIDE != 0;
        let operand_end = if wide { 6 } else { 4 };
        // A conditional carries the displacement of its branch (cmdfunc_ifcmd).
        let end = operand_end + if kind == CMPCMD { 2 } else { 0 };
        if rest.len() < end {
            self.pos = self.code.len();
            let missing = if rest.len() < operand_end {
                "token operand"
            } else {
                "conditional displacement"
            };
            return Some(Err(format!(
                "incomplete CS {missing} at byte offset {start:#x}"
            )));
        }
        self.pos = start + end;
        Some(Ok(Token {
            offset: start as u32,
            header,
            kind,
            value: if wide {
                u32_at(rest, 2)
            } else {
                u16_at(rest, 2).into()
            },
            skip: (kind == CMPCMD).then(|| u16_at(rest, operand_end)),
        }))
    }
}

/// What the tokens refer to in DS, by their type and whatever instruction they are in.
pub struct References {
    /// Start of each string, in order, and its end when a valid one starts there.
    strings: Vec<(u32, Option<usize>)>,
    doubles: Vec<u32>,
}

impl References {
    pub fn read(script: &Script) -> Result<Self, String> {
        let (mut starts, mut doubles) = (Vec::new(), Vec::new());
        for token in Tokens::new(script.code) {
            let token = token?;
            match token.kind {
                STRING => starts.push(token.value),
                DNUM if token.value as usize + DOUBLE_SIZE <= script.data.len() => {
                    doubles.push(token.value);
                }
                _ => {}
            }
        }
        for offsets in [&mut starts, &mut doubles] {
            offsets.sort_unstable();
            offsets.dedup();
        }
        let string = |start: u32| match script.string_at(start.into()) {
            Ok((_, end)) => Ok((start, Some(end))),
            Err(OVERLAPS) => Err(format!("CS string {OVERLAPS}")),
            Err(_) => Ok((start, None)),
        };
        let strings = starts.into_iter().map(string).collect::<Result<_, _>>()?;
        Ok(Self { strings, doubles })
    }

    fn spans(&self) -> impl Iterator<Item = (usize, usize)> {
        let strings = self.strings.iter();
        strings.filter_map(|&(start, end)| Some((start as usize, end?)))
    }

    pub fn literals<'a>(&self, script: &Script<'a>) -> impl Iterator<Item = &'a [u8]> {
        self.spans().map(|span| script.bytes(span))
    }

    pub fn literal<'a>(&self, script: &Script<'a>, start: u32) -> Option<&'a [u8]> {
        let found = self
            .strings
            .binary_search_by_key(&start, |&(start, _)| start);
        let &(_, end) = self.strings.get(found.ok()?)?;
        Some(script.bytes((start as usize, end?)))
    }

    /// DS with zeros over everything that a record or a token explains.
    pub fn unexplained(&self, script: &Script) -> Vec<u8> {
        let iids = script.iids.iter().map(|&start| (start, start + IID_SIZE));
        let doubles = self.doubles.iter().map(|&start| start as usize);
        let doubles = doubles.map(|start| (start, start + DOUBLE_SIZE));
        let names = script.metadata.iter().map(|(&start, &end)| (start, end));
        let mut data = script.data.to_vec();
        for (start, end) in iids.chain(doubles).chain(names).chain(self.spans()) {
            if let Some(explained) = data.get_mut(start..end) {
                explained.fill(0);
            }
        }
        data
    }
}
