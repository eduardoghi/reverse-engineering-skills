//! What an instruction does to the flags. It stands apart from [`Op`], which
//! does not hold them.
//!
//! [`Op`]: super::ops::Op

use iced_x86::Mnemonic;

use super::ops::{Src, source_of};
use crate::x86::Instruction;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum FlagEffect {
    /// No flag changes.
    Keeps,
    /// The flags of `left - right`.
    Compare { left: Src, right: Src },
    /// The flags of the `and` of `left` with another operand.
    Test { left: Src },
    /// Some flag may change in another way, or is left undefined.
    Changes,
}

pub(crate) fn flag_effect(instruction: &Instruction) -> FlagEffect {
    let operand = |at: usize| {
        instruction
            .operands()
            .get(at)
            .map_or(Src::Unknown, |operand| source_of(instruction, operand.kind))
    };
    match instruction.mnemonic {
        Mnemonic::Cmp => FlagEffect::Compare {
            left: operand(0),
            right: operand(1),
        },
        Mnemonic::Test => FlagEffect::Test { left: operand(0) },
        _ if instruction.access.modified_flags() == 0 => FlagEffect::Keeps,
        _ => FlagEffect::Changes,
    }
}
