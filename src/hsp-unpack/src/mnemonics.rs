//! Names of the opcodes in each version of HSP.

use std::array;
use std::borrow::Cow;

use crate::tokens::TYPES;

pub const VERSIONS: [&str; 3] = ["3.51", "3.6", "3.7"];
const TABLE: &str = include_str!("../../../bin/hsp-opcodes.tsv");
/// How the table writes that a version doesn't have the opcode.
const MISSING: &str = "-";

pub struct Opcode {
    /// The name, when every version in use that has the opcode agrees on it.
    pub name: Option<&'static str>,
    pub description: Cow<'static, str>,
}

pub struct Mnemonics {
    /// By token type and value. An opcode that no version in use has is `None`.
    opcodes: [Vec<Option<Opcode>>; TYPES.len()],
    /// The versions in use.
    pub versions: String,
}

impl Mnemonics {
    /// The names in `version`, an index of `VERSIONS`, or in the one that the header of a script
    /// means.
    pub fn new(version: Option<usize>, header: u32) -> Result<Self, String> {
        // The header doesn't tell 3.6 from 3.7.
        let (first, count) = match (version, header) {
            (Some(version), _) => (version, 1),
            (None, 0x350) => (0, 1),
            (None, 0x360) => (1, 2),
            (None, header) => {
                return Err(format!(
                    "unknown AX version {header:#x}. Select --hsp-version"
                ));
            }
        };
        let in_use = first..first + count;
        let versions = VERSIONS.get(in_use.clone()).unwrap_or_default();
        let mut opcodes = [const { Vec::new() }; TYPES.len()];
        for line in TABLE.lines().filter(|line| !line.starts_with('#')) {
            let mut fields = line.split('\t');
            let mut field = || fields.next().unwrap_or(MISSING);
            let (kind, value) = (field().parse::<usize>(), usize::from_str_radix(field(), 16));
            let names: [_; VERSIONS.len()] = array::from_fn(|_| field());
            let (Ok(kind), Ok(value)) = (kind, value) else {
                continue;
            };
            let Some(opcodes) = opcodes.get_mut(kind) else {
                continue;
            };
            if opcodes.len() <= value {
                opcodes.resize_with(value + 1, || None);
            }
            if let Some(opcode) = opcodes.get_mut(value) {
                let names = names.get(in_use.clone()).unwrap_or_default();
                *opcode = describe(value, versions, names);
            }
        }
        Ok(Self {
            opcodes,
            versions: versions.join(" and "),
        })
    }

    pub fn get(&self, kind: u16, value: u32) -> Option<&Opcode> {
        let opcodes = self.opcodes.get(usize::from(kind))?;
        opcodes.get(value as usize)?.as_ref()
    }
}

fn describe(value: usize, versions: &[&str], names: &[&'static str]) -> Option<Opcode> {
    let mut known = names.iter().copied().filter(|name| *name != MISSING);
    let first = known.next()?;
    let name = known.all(|name| name == first).then_some(first);
    let description = if names.iter().all(|name| *name == first) {
        Cow::Borrowed(first)
    } else {
        let choices = versions.iter().zip(names).map(|(version, name)| {
            let name = if *name == MISSING { "unknown" } else { name };
            format!("{version} {name}")
        });
        let choices = choices.collect::<Vec<_>>().join(" / ");
        format!("ambiguous opcode {value:#x} ({choices})").into()
    };
    Some(Opcode { name, description })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_line_of_the_table_is_read() {
        let mnemonics = Mnemonics::new(Some(2), 0).unwrap();
        for line in TABLE.lines().filter(|line| !line.starts_with('#')) {
            let fields: Vec<_> = line.split('\t').collect();
            let value = u32::from_str_radix(fields[1], 16).unwrap();
            let opcode = mnemonics.get(fields[0].parse().unwrap(), value);
            let name = opcode.and_then(|opcode| opcode.name);
            assert_eq!(name.unwrap_or(MISSING), fields[4], "{line}");
        }
    }
}
