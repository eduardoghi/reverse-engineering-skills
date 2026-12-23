//! Bytecode tokens and the constants of DS that they refer to.
//!
//! Token values follow OpenHSP hsp3struct.h and hspvar_core.h. The notices are in hsp-opcodes.tsv.

use crate::ax::{IID_SIZE, OVERLAPS, Script};
use crate::bytes::{u16_at, u32_at};

pub const STRING: u16 = 2;
pub const DNUM: u16 = 3;
pub const CMPCMD: u16 = 11;

const TYPE_MASK: u16 = 0x0fff;
pub const WIDE: u16 = 0x8000;
const DOUBLE_SIZE: usize = 8;

#[derive(Clone, Copy)]
pub struct Token {
    pub kind: u16,
    pub value: u32,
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
            kind,
            value: if wide {
                u32_at(rest, 2)
            } else {
                u16_at(rest, 2).into()
            },
        }))
    }
}

/// What the tokens refer to in DS, by their type and whatever instruction they are in.
pub struct References {
    /// Start and end of each valid string, in order.
    strings: Vec<(usize, usize)>,
    doubles: Vec<u32>,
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
        let mut strings = Vec::new();
        for start in starts {
            match script.string_at(start.into()) {
                Ok(string) => strings.push(string),
                Err(OVERLAPS) => return Err(format!("CS string {OVERLAPS}")),
                // Anything else has no text to show.
                Err(_) => {}
            }
        }
        Ok(Self { strings, doubles })
    }

    pub fn literals<'a>(&self, script: &Script<'a>) -> impl Iterator<Item = &'a [u8]> {
        self.strings.iter().map(|string| script.bytes(*string))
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
