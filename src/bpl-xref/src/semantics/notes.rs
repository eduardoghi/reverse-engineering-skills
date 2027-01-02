//! What an instruction reads to calculate, which its [`Op`] does not tell.
//!
//! An [`Op`] lists the registers that an instruction reads, but not what for. A reader that
//! follows where an address goes has to tell a register whose value may reach what the
//! instruction writes from one that only says which memory it uses. The answer is in a [`Note`]
//! beside the operation, since [`Op`] has no room for it and the values do not need it.
//!
//! [`Op`]: super::ops::Op

use iced_x86::{CpuidFeature, Mnemonic, OpAccess, Register, RflagsBits};

use super::ops::{EAX, EBX, ECX, EDI, EDX, ESI, gpr, reads, repeated, writes};
use crate::x86::{CodeSize, Instruction, OperandKind};

/// The string instruction moves ESI, EDI or both by its own size, and each of them depends only
/// on itself and, when it repeats, on ECX.
const STRING: u8 = 1 << 0;
/// The instruction may keep what it reads outside the general registers and the memory.
const LEAVES: u8 = 1 << 1;
/// The instruction reads more memory than the operation tells.
const MORE_LOADS: u8 = 1 << 2;
/// The instruction stores the address of the last operand of the FPU.
const FPU_POINTER: u8 = 1 << 3;
/// The direction flag may change.
const DIRECTION: u8 = 1 << 4;
/// `bt` reads away from the address that the operation has, by a bit offset in a register.
const MOVED_LOAD: u8 = 1 << 5;
/// The instruction writes a segment register.
const SEGMENT: u8 = 1 << 6;

/// What the pass of the frame needs to know of an instruction beside its operation.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct Note {
    /// The general registers whose value may reach a register or a memory that the instruction
    /// writes, by the bits of [`Gpr`](super::ops::Gpr). The base and the index of a memory that
    /// it reads or writes are not here, unless it writes the register too.
    pub values: u8,
    /// How many bytes the instruction moves ESI or EDI, up or down by the direction flag. Zero
    /// when it is no string instruction, when it repeats, and with addresses of 16 bits, which
    /// move only SI and DI.
    pub advance: u8,
    flags: u8,
}

impl Note {
    pub(crate) fn string(self) -> bool {
        self.flags & STRING != 0
    }

    pub(crate) fn leaves(self) -> bool {
        self.flags & LEAVES != 0
    }

    pub(crate) fn more_loads(self) -> bool {
        self.flags & MORE_LOADS != 0
    }

    pub(crate) fn moved_load(self) -> bool {
        self.flags & MOVED_LOAD != 0
    }

    pub(crate) fn fpu_pointer(self) -> bool {
        self.flags & FPU_POINTER != 0
    }

    pub(crate) fn direction(self) -> bool {
        self.flags & DIRECTION != 0
    }

    pub(crate) fn segment(self) -> bool {
        self.flags & SEGMENT != 0
    }
}

pub(crate) fn note(instruction: &Instruction) -> Note {
    let operands = instruction
        .operands()
        .iter()
        .filter(|operand| matches!(operand.kind, OperandKind::Memory(_)))
        .map(|operand| operand.access);
    let implicit = instruction.access.implicit_memory().iter();
    let loads = operands
        .chain(implicit.map(|memory| memory.access))
        .filter(|&access| reads(access))
        .count();
    let string = is_string(instruction.mnemonic) && long_addresses(instruction);
    let flag = |set: bool, flag: u8| if set { flag } else { 0 };
    Note {
        values: values(instruction),
        advance: if string && !repeated(instruction) {
            instruction.memory_size.size() as u8
        } else {
            0
        },
        flags: flag(string, STRING)
            | flag(leaves(instruction), LEAVES)
            | flag(loads > 1, MORE_LOADS)
            | flag(stores_fpu_pointer(instruction.mnemonic), FPU_POINTER)
            | flag(
                instruction.access.modified_flags() & RflagsBits::DF != 0,
                DIRECTION,
            )
            | flag(tests_far_bit(instruction), MOVED_LOAD)
            | flag(instruction.access.write_segments.0 != 0, SEGMENT),
    }
}

/// The registers of [`Note::values`]. A register that the instruction reads counts unless every
/// reason that the decoder or [`implicit_values`] gives for the read is an address.
fn values(instruction: &Instruction) -> u8 {
    let access = &instruction.access;
    let bit = |register: Register| gpr(register).map_or(0, |reg| 1u8 << reg);
    let mut addresses = 0;
    let mut other = access.write_gpr.0 as u8 | implicit_values(instruction.mnemonic);
    for operand in instruction.operands() {
        match operand.kind {
            OperandKind::Register(register) if reads(operand.access) => other |= bit(register),
            // The value of an address that no memory uses may be the result.
            OperandKind::Memory(memory) => {
                let used = bit(memory.base) | bit(memory.index);
                match operand.access {
                    OpAccess::None | OpAccess::NoMemAccess => other |= used,
                    _ => addresses |= used,
                }
            }
            _ => {}
        }
    }
    access.read_gpr.0 as u8 & (other | !addresses)
}

/// The general registers that an instruction reads without naming them and does not write. The
/// decoder joins such a read with that of an address in the same register.
fn implicit_values(mnemonic: Mnemonic) -> u8 {
    use Mnemonic as M;
    let mask = |regs: &[u8]| regs.iter().fold(0, |mask, reg| mask | 1 << reg);
    match mnemonic {
        M::Cmpxchg8b => mask(&[EBX, ECX]),
        M::Mulx => mask(&[EDX]),
        M::Pcmpestri | M::Pcmpestrm | M::Vpcmpestri | M::Vpcmpestrm => mask(&[EAX, EDX]),
        M::Xsave | M::Xsavec | M::Xsaveopt | M::Xsaves | M::Xrstor | M::Xrstors => {
            mask(&[EAX, EDX])
        }
        _ => 0,
    }
}

pub(super) fn is_string(mnemonic: Mnemonic) -> bool {
    use Mnemonic as M;
    matches!(
        mnemonic,
        M::Movsb
            | M::Movsw
            | M::Movsd
            | M::Stosb
            | M::Stosw
            | M::Stosd
            | M::Lodsb
            | M::Lodsw
            | M::Lodsd
            | M::Scasb
            | M::Scasw
            | M::Scasd
            | M::Cmpsb
            | M::Cmpsw
            | M::Cmpsd
    )
}

/// Whether the instruction moves ESI or EDI with addresses of 32 bits. The SSE2 instructions that
/// share the names `movsd` and `cmpsd` write neither.
fn long_addresses(instruction: &Instruction) -> bool {
    let indexes = 1u16 << ESI | 1 << EDI;
    instruction.access.write_gpr32.0 & indexes != 0
        && instruction.operands().iter().all(|operand| {
            !matches!(operand.kind, OperandKind::Memory(memory) if memory.address_size != CodeSize::Code32)
        })
}

/// Whether the instruction may put what it reads in a register that is not general, or in state
/// that the decoder does not list. The instructions of the base set list what they write, but
/// for the flags of `popfd` and `sahf`. Of the others nothing is supposed.
fn leaves(instruction: &Instruction) -> bool {
    use CpuidFeature as F;
    const LISTED: [CpuidFeature; 20] = [
        F::INTEL8086,
        F::INTEL8086_ONLY,
        F::INTEL186,
        F::INTEL286,
        F::INTEL386,
        F::INTEL386_ONLY,
        F::INTEL486,
        F::MULTIBYTENOP,
        F::CMOV,
        F::CX8,
        F::CPUID,
        F::TSC,
        F::MOVBE,
        F::POPCNT,
        F::LZCNT,
        F::BMI1,
        F::BMI2,
        F::ADX,
        F::TBM,
        F::PAUSE,
    ];
    let access = &instruction.access;
    access.write_segments.0 != 0
        || access.other().iter().any(|other| writes(other.access))
        || matches!(
            instruction.mnemonic,
            Mnemonic::Popf | Mnemonic::Popfd | Mnemonic::Sahf
        )
        || !instruction
            .code
            .cpuid_features()
            .iter()
            .all(|feature| LISTED.contains(feature))
}

fn tests_far_bit(instruction: &Instruction) -> bool {
    use OperandKind as K;
    instruction.mnemonic == Mnemonic::Bt
        && matches!(
            instruction.operands(),
            [first, second]
                if matches!((first.kind, second.kind), (K::Memory(_), K::Register(_)))
        )
}

/// Whether the instruction stores the address of the last operand of the FPU, which any earlier
/// instruction of the FPU may have left there without giving the address away.
fn stores_fpu_pointer(mnemonic: Mnemonic) -> bool {
    use Mnemonic as M;
    matches!(
        mnemonic,
        M::Fnstenv | M::Fnsave | M::Fxsave | M::Xsave | M::Xsavec | M::Xsaveopt | M::Xsaves
    )
}
