//! Decoder and typed instruction IR for 32-bit Delphi code.

mod decode;
mod ir;
mod render;

pub(crate) use decode::validate_32_bit_image;
pub use decode::{DecodeError, Decoder, RegionKind};
pub use iced_x86::{
    Code, CodeSize, ConditionCode, FlowControl, MemorySize, Mnemonic, OpAccess, Register,
};
pub(crate) use ir::register_name;
pub use ir::{
    Access, BranchKind, GprMask, ImmediateKind, Instruction, MemRef, MemoryOperand, Operand,
    OperandKind, Prefixes, RegisterAccess, SegmentMask, ir_sizes,
};
pub use render::format_instruction;
