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
        // A conditional carries the displacement of its branch (cmdfunc_ifcmd). The compiler writes it
        // only after one that starts an instruction. An `else if` without a colon puts the `if` among
        // the operands of the `else`, with nothing after it.
        let is_conditional = kind == CMPCMD && header & STATEMENT != 0;
        let end = operand_end + if is_conditional { 2 } else { 0 };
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
            skip: is_conditional.then(|| u16_at(rest, operand_end)),
        }))
    }
}

/// What the tokens refer to in DS, by their type and whatever instruction they are in.
pub struct References {
    /// Start and end of each valid string, in order.
    strings: Vec<(usize, usize)>,
    doubles: Vec<u32>,
    /// How many references to a string lead to none.
    pub lost: u32,
}

impl References {
    pub fn read(script: &Script) -> Result<Self, String> {
        let (mut starts, mut doubles) = (Vec::new(), Vec::new());
        for token in Tokens::new(script.code) {
            let token = token?;
            match token.kind {
                STRING => starts.push(token.value),
                DNUM => doubles.push(token.value),
                _ => {}
            }
        }
        starts.sort_unstable();
        starts.dedup();
        let (mut strings, mut lost) = (Vec::new(), 0);
        for start in starts {
            match script.string_at(start.into()) {
                Ok(string) => strings.push(string),
                Err(OVERLAPS) => return Err(format!("CS string {OVERLAPS}")),
                Err(_) => lost += 1,
            }
        }
        Ok(Self {
            strings,
            doubles,
            lost,
        })
    }

    pub fn literals<'a>(&self, script: &Script<'a>) -> impl Iterator<Item = &'a [u8]> {
        self.strings.iter().map(|string| script.bytes(*string))
    }

    pub fn literal<'a>(&self, script: &Script<'a>, start: u32) -> Option<&'a [u8]> {
        let start = start as usize;
        let found = self
            .strings
            .binary_search_by_key(&start, |&(start, _)| start);
        Some(script.bytes(*self.strings.get(found.ok()?)?))
    }

    /// DS with zeros over everything that a record or a token explains.
    pub fn unexplained(&self, script: &Script) -> Vec<u8> {
        let iids = script.iids.iter().map(|&start| (start, start + IID_SIZE));
        let doubles = self.doubles.iter().map(|&start| start as usize);
        let doubles = doubles.map(|start| (start, start + DOUBLE_SIZE));
        let names = script.metadata.iter().map(|(&start, &end)| (start, end));
        let mut data = script.data.to_vec();
        let strings = self.strings.iter().copied();
        for (start, end) in iids.chain(doubles).chain(names).chain(strings) {
            // A double can run past the end.
            if let Some(explained) = data.get_mut(start..end) {
                explained.fill(0);
            }
        }
        data
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ax::tests::script;

    #[test]
    fn strings_are_in_the_order_of_ds_and_each_one_once() {
        let code = [STRING, 4, STRING, 2, STRING, 4, STRING, 0].map(u16::to_le_bytes);
        let file = script(0, &[(16, code.as_flattened()), (24, b"a\0b\0c\0")]);
        let script = Script::read(&file, None).unwrap();
        let references = References::read(&script).unwrap();
        assert!(references.literals(&script).eq([b"a", b"b", b"c"]));
        let found = [0, 1, 2, 4].map(|start| references.literal(&script, start));
        assert_eq!(found, [Some(&b"a"[..]), None, Some(b"b"), Some(b"c")]);
    }

    #[test]
    fn a_double_that_runs_past_the_end_explains_nothing() {
        let unexplained = |double: u16| {
            let code = [DNUM, double].map(u16::to_le_bytes);
            let file = script(0, &[(16, code.as_flattened()), (24, &[7; 12])]);
            let script = Script::read(&file, None).unwrap();
            References::read(&script).unwrap().unexplained(&script)
        };
        assert_eq!(unexplained(4), [7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0]);
        assert_eq!(unexplained(5), [7; 12]);
    }
}
