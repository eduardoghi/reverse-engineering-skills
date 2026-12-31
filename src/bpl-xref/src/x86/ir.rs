//! Compact typed instruction representation.
//!
//! The decoder adapter owns all iced-x86 values. This module keeps only plain
//! enums and fixed-size records so the rest of the crate never holds an
//! `iced_x86::Instruction`.

use std::mem::size_of;

use crate::Va;
use iced_x86::{
    Code, CodeSize, ConditionCode, CpuidFeature, FlowControl, MemorySize, Mnemonic, OpAccess,
    Register,
};

pub const MAX_OPERANDS: usize = 5;
const MAX_OTHER_REGISTERS: usize = 6;
const MAX_IMPLICIT_MEMORY: usize = 2;

/// Bits for the eight 32-bit general registers, in the order EAX, EBX, ECX,
/// EDX, ESI, EDI, ESP, EBP.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct GprMask(pub u16);

impl GprMask {
    pub fn insert(&mut self, register: Register) {
        if let Some(index) = gpr_index(register) {
            self.0 |= 1 << index;
        }
    }

    pub fn contains(self, register: Register) -> bool {
        gpr_index(register).is_some_and(|index| self.0 & (1 << index) != 0)
    }

    pub fn remove(&mut self, register: Register) {
        if let Some(index) = gpr_index(register) {
            self.0 &= !(1 << index);
        }
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct SegmentMask(pub u8);

impl SegmentMask {
    pub fn insert(&mut self, register: Register) {
        if let Some(index) = segment_index(register) {
            self.0 |= 1 << index;
        }
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct RegisterAccess {
    pub register: Register,
    pub access: OpAccess,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct MemRef {
    pub segment: Register,
    pub base: Register,
    pub index: Register,
    pub scale: u8,
    pub displacement: u32,
    pub size: MemorySize,
    pub access: OpAccess,
    pub address_size: CodeSize,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Access {
    pub read_gpr: GprMask,
    pub write_gpr: GprMask,
    pub write_gpr8: GprMask,
    pub write_gpr16: GprMask,
    pub write_gpr32: GprMask,
    pub conditional_read_gpr: GprMask,
    pub conditional_write_gpr: GprMask,
    pub read_segments: SegmentMask,
    pub write_segments: SegmentMask,
    pub read_flags: u32,
    pub written_flags: u32,
    pub cleared_flags: u32,
    pub set_flags: u32,
    pub undefined_flags: u32,
    pub other: [RegisterAccess; MAX_OTHER_REGISTERS],
    pub other_count: u8,
    pub overflow: bool,
    pub implicit_memory: [MemRef; MAX_IMPLICIT_MEMORY],
    pub implicit_memory_count: u8,
}

impl Access {
    pub fn other(&self) -> &[RegisterAccess] {
        &self.other[..usize::from(self.other_count.min(MAX_OTHER_REGISTERS as u8))]
    }

    pub fn is_complete(&self) -> bool {
        !self.overflow
    }

    pub fn modified_flags(&self) -> u32 {
        self.written_flags | self.cleared_flags | self.set_flags | self.undefined_flags
    }

    pub fn implicit_memory(&self) -> &[MemRef] {
        &self.implicit_memory
            [..usize::from(self.implicit_memory_count.min(MAX_IMPLICIT_MEMORY as u8))]
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Prefixes(pub u16);

impl Prefixes {
    pub const LOCK: u16 = 1 << 0;
    pub const REP: u16 = 1 << 1;
    pub const REPE: u16 = 1 << 2;
    pub const REPNE: u16 = 1 << 3;
    pub const SEGMENT: u16 = 1 << 4;

    pub fn contains(self, bit: u16) -> bool {
        self.0 & bit != 0
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ImmediateKind {
    Unsigned,
    Signed,
    Absolute,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BranchKind {
    Near16,
    Near32,
    Near64,
    Far16,
    Far32,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MemoryOperand {
    pub segment: Register,
    pub segment_prefix: Register,
    pub base: Register,
    pub index: Register,
    pub scale: u8,
    pub displacement: u32,
    pub size: MemorySize,
    pub address_size: CodeSize,
    pub segment_visible: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OperandKind {
    Register(Register),
    Immediate {
        value: u32,
        kind: ImmediateKind,
        size: u8,
    },
    Memory(MemoryOperand),
    NearBranch {
        target: u32,
        kind: BranchKind,
    },
    FarBranch {
        selector: u16,
        offset: u32,
        kind: BranchKind,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Operand {
    pub access: OpAccess,
    pub kind: OperandKind,
}

/// Where a constant field lies in the encoding, as the decoder read it.
/// `size` is 0 when the instruction has no such field.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Field {
    pub offset: u8,
    pub size: u8,
}

/// The memory displacement and the first immediate of an encoding, the
/// fields that can hold an absolute address. A byte that follows them and is
/// not an operand (the 3DNow! opcode suffix, the VEX `is4` register) is in
/// neither, so their offsets are not inferred from the length.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Fields {
    pub displacement: Field,
    pub immediate: Field,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Instruction {
    pub address: Va,
    pub len: u8,
    pub op_count: u8,
    pub mnemonic: Mnemonic,
    pub code: Code,
    pub flow: FlowControl,
    pub condition: ConditionCode,
    pub operands: [Operand; MAX_OPERANDS],
    pub access: Access,
    pub prefixes: Prefixes,
    pub code_size: CodeSize,
    pub memory_size: MemorySize,
    /// Net stack pointer delta reported by iced for push, pop, call, ret and
    /// fixed stack adjustments. It is not the complete effect of instructions
    /// such as `leave`, `add esp, eax`, `mov esp, ebp` or `xchg esp, eax`.
    /// Dataflow must not treat this field as a full stack model.
    pub stack_pointer_increment: i32,
    pub fields: Fields,
}

/// Features of the PadLock instructions.
const PADLOCK: [CpuidFeature; 6] = [
    CpuidFeature::PADLOCK_ACE,
    CpuidFeature::PADLOCK_PHE,
    CpuidFeature::PADLOCK_PMM,
    CpuidFeature::PADLOCK_RNG,
    CpuidFeature::PADLOCK_GMI,
    CpuidFeature::PADLOCK_UNDOC,
];

impl Instruction {
    pub fn operands(&self) -> &[Operand] {
        &self.operands[..usize::from(self.op_count.min(MAX_OPERANDS as u8))]
    }

    pub fn is_short_branch(&self) -> bool {
        self.code.is_jcc_short() || self.code.is_jmp_short()
    }

    /// Whether an instruction that falls through may give the control to code
    /// that goes on after it with registers and memory that its access does
    /// not list. `bound` traps when the value is out of the limits in memory.
    /// A privileged instruction and `vmfunc` are for the system or the
    /// hypervisor to answer, and the leaves of `getsec` and `enclu` run other
    /// code. The PadLock instructions may write registers that the decoder
    /// does not list, as `xcryptcbc` does with `eax`. The flow and the values
    /// share this list.
    pub(crate) fn hands_over(&self) -> bool {
        let code = self.code;
        let features = code.cpuid_features();
        code.is_privileged()
            || features.iter().any(|feature| PADLOCK.contains(feature))
            || matches!(
                self.mnemonic,
                Mnemonic::Bound | Mnemonic::Getsec | Mnemonic::Enclu | Mnemonic::Vmfunc
            )
    }

    /// Whether the access lists every register and memory that the
    /// instruction may change.
    pub(crate) fn lists_its_changes(&self) -> bool {
        self.access.is_complete() && !self.hands_over()
    }
}

/// `size_of` values used in the audit report and in budget tests.
pub fn ir_sizes() -> [(&'static str, usize); 4] {
    [
        ("Instruction", size_of::<Instruction>()),
        ("Operand", size_of::<Operand>()),
        ("MemoryOperand", size_of::<MemoryOperand>()),
        ("Access", size_of::<Access>()),
    ]
}

pub(crate) fn gpr_index(register: Register) -> Option<u8> {
    match register.full_register32() {
        Register::EAX => Some(0),
        Register::EBX => Some(1),
        Register::ECX => Some(2),
        Register::EDX => Some(3),
        Register::ESI => Some(4),
        Register::EDI => Some(5),
        Register::ESP => Some(6),
        Register::EBP => Some(7),
        _ => None,
    }
}

pub(crate) fn segment_index(register: Register) -> Option<u8> {
    match register {
        Register::ES => Some(0),
        Register::CS => Some(1),
        Register::SS => Some(2),
        Register::DS => Some(3),
        Register::FS => Some(4),
        Register::GS => Some(5),
        _ => None,
    }
}

pub(crate) fn register_name(register: Register) -> String {
    format!("{register:?}").to_ascii_lowercase()
}

pub(crate) fn mnemonic_name(mnemonic: Mnemonic) -> String {
    format!("{mnemonic:?}").to_ascii_lowercase()
}

#[cfg(test)]
mod tests {
    use super::{Instruction, ir_sizes};
    use std::mem::size_of;

    #[test]
    fn ir_types_have_bounded_fixed_size() {
        for (name, size) in ir_sizes() {
            eprintln!("{name} {size} bytes");
        }
        assert!(size_of::<Instruction>() <= 256);
    }
}
