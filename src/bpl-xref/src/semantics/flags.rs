//! What an instruction does to the flags. It stands apart from [`Op`], which
//! does not hold them.
//!
//! [`Op`]: super::ops::Op

use iced_x86::Mnemonic;

use super::ops::{BinOp, Op, ShiftOp, Src, UnOp, View, source_of};
use crate::x86::Instruction;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum FlagEffect {
    /// No flag changes.
    Keeps,
    /// `cmp`, the flags of `left - right`.
    Compare { left: Src, right: Src },
    /// `test`, the flags of `left & right`.
    Test { left: Src, right: Src },
    /// `sub`, the flags of `left - right`, which it leaves in `left`.
    Subtract { left: View, right: Src },
    /// ZF and SF are the ones of what the instruction leaves in `of`. With
    /// `whole`, CF and OF are zero, as in a comparison of it with zero.
    Result { of: View, whole: bool },
    /// Some flag may change in another way, or is left undefined.
    Changes,
}

/// `op` is the micro-operation of `instruction`.
pub(crate) fn flag_effect(instruction: &Instruction, op: &Op) -> FlagEffect {
    let operand = |at: usize| {
        instruction
            .operands()
            .get(at)
            .map_or(Src::Unknown, |operand| source_of(instruction, operand.kind))
    };
    match (instruction.mnemonic, *op) {
        (Mnemonic::Cmp, _) => FlagEffect::Compare {
            left: operand(0),
            right: operand(1),
        },
        (Mnemonic::Test, _) => FlagEffect::Test {
            left: operand(0),
            right: operand(1),
        },
        _ if instruction.access.modified_flags() == 0 => FlagEffect::Keeps,
        (_, Op::Binary { op, dst, src }) => match op {
            BinOp::Sub => FlagEffect::Subtract {
                left: dst,
                right: src,
            },
            BinOp::Add => FlagEffect::Result {
                of: dst,
                whole: false,
            },
            BinOp::And | BinOp::Or | BinOp::Xor => FlagEffect::Result {
                of: dst,
                whole: true,
            },
        },
        (
            _,
            Op::Unary {
                op: UnOp::Inc | UnOp::Dec,
                dst,
            }
            | Op::Shift {
                op: ShiftOp::Shr,
                dst,
                count: Src::Imm(_),
            },
        ) => FlagEffect::Result {
            of: dst,
            whole: false,
        },
        _ => FlagEffect::Changes,
    }
}

#[cfg(test)]
mod tests {
    use super::super::ops::{EAX, ECX, NO_SUMMARY, Part, lower};
    use super::FlagEffect::{Changes, Compare, Keeps, Result, Subtract, Test};
    use super::*;
    use crate::Va;
    use crate::x86::decode_bytes;

    const CL: View = View {
        reg: ECX,
        part: Part::Low8,
    };
    const CX: View = View {
        reg: ECX,
        part: Part::Low16,
    };
    const ECX_32: View = View {
        reg: ECX,
        part: Part::Full,
    };
    const EAX_32: View = View {
        reg: EAX,
        part: Part::Full,
    };

    fn difference(left: View, right: u32) -> FlagEffect {
        Compare {
            left: Src::Reg(left),
            right: Src::Imm(right),
        }
    }

    fn both(left: View, right: View) -> FlagEffect {
        Test {
            left: Src::Reg(left),
            right: Src::Reg(right),
        }
    }

    fn subtract(left: View, right: Src) -> FlagEffect {
        Subtract { left, right }
    }

    fn result(of: View, whole: bool) -> FlagEffect {
        Result { of, whole }
    }

    #[test]
    fn each_instruction_says_whose_flags_it_leaves() {
        let forms: &[(&str, &[u8], FlagEffect)] = &[
            ("cmp ecx, 5", &[0x83, 0xf9, 5], difference(ECX_32, 5)),
            (
                "cmp ecx, -3",
                &[0x83, 0xf9, 0xfd],
                difference(ECX_32, 0xffff_fffd),
            ),
            // The sign goes past the width of the comparison.
            (
                "cmp cx, -3",
                &[0x66, 0x83, 0xf9, 0xfd],
                difference(CX, 0xffff_fffd),
            ),
            ("cmp cl, -3", &[0x80, 0xf9, 0xfd], difference(CL, 0xfd)),
            ("test ecx, ecx", &[0x85, 0xc9], both(ECX_32, ECX_32)),
            ("test cl, cl", &[0x84, 0xc9], both(CL, CL)),
            ("test eax, ecx", &[0x85, 0xc8], both(EAX_32, ECX_32)),
            (
                "test ecx, 1",
                &[0xf7, 0xc1, 1, 0, 0, 0],
                Test {
                    left: Src::Reg(ECX_32),
                    right: Src::Imm(1),
                },
            ),
            (
                "sub ecx, 8",
                &[0x83, 0xe9, 8],
                subtract(ECX_32, Src::Imm(8)),
            ),
            ("sub cl, 8", &[0x80, 0xe9, 8], subtract(CL, Src::Imm(8))),
            (
                "sub ecx, eax",
                &[0x29, 0xc1],
                subtract(ECX_32, Src::Reg(EAX_32)),
            ),
            ("add ecx, 8", &[0x83, 0xc1, 8], result(ECX_32, false)),
            ("and ecx, 7", &[0x83, 0xe1, 7], result(ECX_32, true)),
            ("and cl, 7", &[0x80, 0xe1, 7], result(CL, true)),
            ("or ecx, ecx", &[0x09, 0xc9], result(ECX_32, true)),
            ("xor ecx, ecx", &[0x31, 0xc9], result(ECX_32, true)),
            // They leave the carry as it was.
            ("inc ecx", &[0x41], result(ECX_32, false)),
            ("dec ecx", &[0x49], result(ECX_32, false)),
            ("shr ecx, 1", &[0xd1, 0xe9], result(ECX_32, false)),
            ("shr ecx, 0x14", &[0xc1, 0xe9, 0x14], result(ECX_32, false)),
            ("shr cl, 2", &[0xc0, 0xe9, 2], result(CL, false)),
            // The processor takes the count modulo 32, and zero writes no flag.
            ("shr ecx, 0", &[0xc1, 0xe9, 0], Keeps),
            ("shr ecx, 0x20", &[0xc1, 0xe9, 0x20], Keeps),
            ("shr ecx, 0x21", &[0xc1, 0xe9, 0x21], result(ECX_32, false)),
            ("mov ecx, eax", &[0x89, 0xc1], Keeps),
            ("movzx ecx, cl", &[0x0f, 0xb6, 0xc9], Keeps),
            ("lea ecx, [eax-4]", &[0x8d, 0x48, 0xfc], Keeps),
            ("not ecx", &[0xf7, 0xd1], Keeps),
            ("push ecx", &[0x51], Keeps),
            ("jne", &[0x75, 0], Keeps),
            ("loop", &[0xe2, 0], Keeps),
            ("nop", &[0x90], Keeps),
            // By CL, zero or not.
            ("shr ecx, cl", &[0xd3, 0xe9], Changes),
            ("shl ecx, 2", &[0xc1, 0xe1, 2], Changes),
            ("sar ecx, 2", &[0xc1, 0xf9, 2], Changes),
            ("neg ecx", &[0xf7, 0xd9], Changes),
            ("adc ecx, 0", &[0x83, 0xd1, 0], Changes),
            ("sbb ecx, 0", &[0x83, 0xd9, 0], Changes),
            ("add [eax], ecx", &[0x01, 0x08], Changes),
            ("stc", &[0xf9], Changes),
            ("bt ecx, 1", &[0x0f, 0xba, 0xe1, 1], Changes),
            ("popfd", &[0x9d], Changes),
        ];
        for (text, bytes, effect) in forms {
            let instruction = decode_bytes(bytes, Va(0x40_1000)).unwrap();
            assert_eq!(usize::from(instruction.len), bytes.len(), "{text}");
            let op = lower(&instruction, || NO_SUMMARY);
            assert_eq!(flag_effect(&instruction, &op), *effect, "{text}");
        }
    }
}
