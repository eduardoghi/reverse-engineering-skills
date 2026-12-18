//! Bounded iced-x86 adapter.

use std::mem::size_of;

use iced_x86::{
    CodeSize, Decoder as IcedDecoder, DecoderError, DecoderOptions, Instruction as IcedInstruction,
    InstructionInfoFactory, MemorySize, Mnemonic, OpAccess, OpKind, Register, UsedMemory,
    UsedRegister,
};

use super::ir::{
    Access, BranchKind, Field, Fields, ImmediateKind, Instruction, MAX_OPERANDS, MemRef,
    MemoryOperand, Operand, OperandKind, Prefixes, RegisterAccess, gpr_index, segment_index,
};
use crate::{AddressRegion, Budget, Error, PeKind, PeView, Va};

const MAX_INSTRUCTION_BYTES: u32 = 15;
const DECODE_WORK: u64 = 40;
/// Cumulative iced `Vec` growth for the register collection. The generated
/// `add_implied_accesses` arms give a conservative 82-entry bound and explicit
/// operands add at most 10, so doubling `Vec` reaches capacity 160. Charging
/// 320 entries covers 10 + 20 + 40 + 80 + 160.
const FACTORY_REGISTER_CAPACITY: usize = 320;
/// Cumulative iced `Vec` growth for the memory collection. ENTER with nesting
/// level 31 adds 62 implicit writes and explicit operands add at most 2, so
/// doubling `Vec` from 8 reaches capacity 128. Charging 256 covers
/// 8 + 16 + 32 + 64 + 128.
const FACTORY_MEMORY_CAPACITY: usize = 256;
const IMAGE_FILE_MACHINE_I386: u16 = 0x14c;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RegionKind {
    ZeroFill,
    Padding,
    Truncated,
    Unmapped,
    NotExecutable,
}

#[derive(Debug)]
pub enum DecodeError {
    Unmapped(Va),
    NotExecutable(Va),
    Unbacked { address: Va, kind: RegionKind },
    Truncated { address: Va, available: u8 },
    Invalid { address: Va, length: u8 },
    UnsupportedImage { kind: PeKind, machine: u16 },
    AddressSpace,
    Budget(Error),
}

impl From<Error> for DecodeError {
    fn from(error: Error) -> Self {
        Self::Budget(error)
    }
}

pub struct Decoder<'a> {
    image: &'a PeView<'a>,
    info: InstructionInfoFactory,
}

/// Validates the image contract shared by the decoder and other consumers of
/// 32-bit x86 code, without constructing a decoder.
pub(crate) fn validate_32_bit_image(image: &PeView<'_>) -> std::result::Result<(), DecodeError> {
    if image.kind() != PeKind::Pe32 || image.machine() != IMAGE_FILE_MACHINE_I386 {
        return Err(DecodeError::UnsupportedImage {
            kind: image.kind(),
            machine: image.machine(),
        });
    }
    let end = image
        .image_base()
        .0
        .checked_add(u64::from(image.image_size()))
        .ok_or(DecodeError::AddressSpace)?;
    if image.image_base().0 > u64::from(u32::MAX) || end > u64::from(u32::MAX) + 1 {
        return Err(DecodeError::AddressSpace);
    }
    Ok(())
}

impl<'a> Decoder<'a> {
    pub(crate) const fn factory_bytes() -> usize {
        size_of::<InstructionInfoFactory>()
            + FACTORY_REGISTER_CAPACITY * size_of::<UsedRegister>()
            + FACTORY_MEMORY_CAPACITY * size_of::<UsedMemory>()
    }

    pub fn new(
        image: &'a PeView<'a>,
        budget: &mut Budget,
    ) -> std::result::Result<Self, DecodeError> {
        validate_32_bit_image(image)?;
        budget.reserve(Self::factory_bytes() as u64)?;
        Ok(Self {
            image,
            info: InstructionInfoFactory::new(),
        })
    }

    /// Constructs a decoder around a factory whose memory the caller already
    /// accounts for. The factory keeps no image state; iced clears it before
    /// each instruction, so one factory can serve several decoders in turn.
    /// On failure the factory is handed back unchanged.
    pub(crate) fn with_factory(
        image: &'a PeView<'a>,
        info: InstructionInfoFactory,
    ) -> std::result::Result<Self, (DecodeError, InstructionInfoFactory)> {
        if let Err(error) = validate_32_bit_image(image) {
            return Err((error, info));
        }
        Ok(Self { image, info })
    }

    /// Returns the factory for reuse by a later decoder.
    pub(crate) fn into_factory(self) -> InstructionInfoFactory {
        self.info
    }

    /// Decodes one instruction at `va` inside one mapped, file-backed,
    /// executable region. Bytes never cross into another RVA region.
    pub fn decode(
        &mut self,
        va: Va,
        budget: &mut Budget,
    ) -> std::result::Result<Instruction, DecodeError> {
        let (raw, fields) = self.decode_raw(va, budget)?;
        Ok(convert(&raw, va, self.info.info(&raw), fields))
    }

    /// Enumerates the exact register accesses of the instruction at `va`.
    ///
    /// The fixed-size IR aggregates general registers by their 32-bit index and
    /// keeps only write widths, so it cannot distinguish AL from AH. This
    /// re-decodes the instruction and visits each exact access. The work is
    /// charged to `budget` before the semantic collection.
    pub fn for_each_exact_register_access(
        &mut self,
        va: Va,
        budget: &mut Budget,
        mut visit: impl FnMut(Register, OpAccess),
    ) -> std::result::Result<(), DecodeError> {
        let (raw, _) = self.decode_raw(va, budget)?;
        let info = self.info.info(&raw);
        for used in info.used_registers() {
            visit(used.register(), used.access());
        }
        Ok(())
    }

    #[inline]
    fn decode_raw(
        &mut self,
        va: Va,
        budget: &mut Budget,
    ) -> std::result::Result<(IcedInstruction, Fields), DecodeError> {
        let rva = self.image.va_to_rva(va).ok_or(DecodeError::Unmapped(va))?;
        let section = self
            .image
            .section_at(rva)
            .ok_or(DecodeError::Unmapped(va))?;
        if !section.executable {
            return Err(DecodeError::NotExecutable(va));
        }
        let region = self.image.region(rva).ok_or(DecodeError::Unmapped(va))?;
        let available = match region {
            AddressRegion::File { available, .. } if available > 0 => available,
            AddressRegion::ZeroFill { .. } => {
                return Err(DecodeError::Unbacked {
                    address: va,
                    kind: RegionKind::ZeroFill,
                });
            }
            AddressRegion::Padding { .. } => {
                return Err(DecodeError::Unbacked {
                    address: va,
                    kind: RegionKind::Padding,
                });
            }
            AddressRegion::Truncated { .. } => {
                return Err(DecodeError::Unbacked {
                    address: va,
                    kind: RegionKind::Truncated,
                });
            }
            AddressRegion::File { .. } => {
                return Err(DecodeError::Unbacked {
                    address: va,
                    kind: RegionKind::Unmapped,
                });
            }
        };
        let window_len = available.min(MAX_INSTRUCTION_BYTES) as usize;
        let tail = self
            .image
            .tail(rva)
            .map_err(|_| DecodeError::Unmapped(va))?;
        let window = &tail[..tail.len().min(window_len)];
        if window.is_empty() {
            return Err(DecodeError::Unbacked {
                address: va,
                kind: RegionKind::Unmapped,
            });
        }
        budget.work(window.len() as u64)?;
        budget.work(DECODE_WORK)?;
        let mut decoder = IcedDecoder::with_ip(32, window, va.0, DecoderOptions::NONE);
        let mut raw = IcedInstruction::default();
        decoder.decode_out(&mut raw);
        match decoder.last_error() {
            DecoderError::NoMoreBytes => {
                return Err(DecodeError::Truncated {
                    address: va,
                    available: window.len() as u8,
                });
            }
            DecoderError::InvalidInstruction => {
                return Err(DecodeError::Invalid {
                    address: va,
                    length: raw.len() as u8,
                });
            }
            DecoderError::None => {}
            _ => {
                return Err(DecodeError::Invalid {
                    address: va,
                    length: raw.len() as u8,
                });
            }
        }
        if raw.is_invalid() || raw.len() == 0 || raw.len() > window.len() {
            return Err(DecodeError::Invalid {
                address: va,
                length: raw.len() as u8,
            });
        }
        let fields = fields(&decoder, &raw);
        Ok((raw, fields))
    }
}

#[cfg(test)]
pub(crate) fn decode_bytes(
    bytes: &[u8],
    address: Va,
) -> std::result::Result<Instruction, DecodeError> {
    let mut factory = InstructionInfoFactory::new();
    let mut raw = IcedInstruction::default();
    let mut decoder = IcedDecoder::with_ip(32, bytes, address.0, DecoderOptions::NONE);
    decoder.decode_out(&mut raw);
    match decoder.last_error() {
        DecoderError::NoMoreBytes => {
            return Err(DecodeError::Truncated {
                address,
                available: bytes.len().min(15) as u8,
            });
        }
        DecoderError::InvalidInstruction => {
            return Err(DecodeError::Invalid {
                address,
                length: raw.len() as u8,
            });
        }
        DecoderError::None => {}
        _ => {
            return Err(DecodeError::Invalid {
                address,
                length: raw.len() as u8,
            });
        }
    }
    if raw.is_invalid() || raw.len() == 0 || raw.len() > bytes.len() {
        return Err(DecodeError::Invalid {
            address,
            length: raw.len() as u8,
        });
    }
    let fields = fields(&decoder, &raw);
    Ok(convert(&raw, address, factory.info(&raw), fields))
}

/// The constant fields of the instruction that `decoder` just decoded.
fn fields(decoder: &IcedDecoder<'_>, raw: &IcedInstruction) -> Fields {
    let offsets = decoder.get_constant_offsets(raw);
    Fields {
        displacement: Field {
            offset: offsets.displacement_offset() as u8,
            size: offsets.displacement_size() as u8,
        },
        immediate: Field {
            offset: offsets.immediate_offset() as u8,
            size: offsets.immediate_size() as u8,
        },
    }
}

fn convert(
    raw: &IcedInstruction,
    address: Va,
    info: &iced_x86::InstructionInfo,
    fields: Fields,
) -> Instruction {
    let op_count = raw.op_count().min(MAX_OPERANDS as u32) as u8;
    let mut operands = [Operand {
        access: OpAccess::None,
        kind: OperandKind::Register(Register::None),
    }; MAX_OPERANDS];
    let mut explicit_memory = [None; MAX_OPERANDS];
    for index in 0..u32::from(op_count) {
        let kind = raw.op_kind(index);
        let access = info.op_access(index);
        let operand = match kind {
            OpKind::Register => Operand {
                access,
                kind: OperandKind::Register(raw.op_register(index)),
            },
            OpKind::NearBranch16 | OpKind::NearBranch32 | OpKind::NearBranch64 => Operand {
                access,
                kind: OperandKind::NearBranch {
                    target: raw.near_branch_target() as u32,
                    kind: match kind {
                        OpKind::NearBranch16 => BranchKind::Near16,
                        OpKind::NearBranch32 => BranchKind::Near32,
                        _ => BranchKind::Near64,
                    },
                },
            },
            OpKind::FarBranch16 => Operand {
                access,
                kind: OperandKind::FarBranch {
                    selector: raw.far_branch_selector(),
                    offset: u32::from(raw.far_branch16()),
                    kind: BranchKind::Far16,
                },
            },
            OpKind::FarBranch32 => Operand {
                access,
                kind: OperandKind::FarBranch {
                    selector: raw.far_branch_selector(),
                    offset: raw.far_branch32(),
                    kind: BranchKind::Far32,
                },
            },
            kind if is_memory(kind) => {
                let memory = memory_operand(raw, kind);
                explicit_memory[index as usize] = Some(memory);
                Operand {
                    access,
                    kind: OperandKind::Memory(memory),
                }
            }
            kind if is_immediate(kind) => Operand {
                access,
                kind: OperandKind::Immediate {
                    value: raw.immediate(index) as u32,
                    kind: immediate_kind(kind),
                    size: immediate_size(kind),
                },
            },
            _ => Operand {
                access,
                kind: OperandKind::Register(Register::None),
            },
        };
        operands[index as usize] = operand;
    }

    Instruction {
        address,
        len: raw.len() as u8,
        op_count,
        mnemonic: raw.mnemonic(),
        code: raw.code(),
        flow: raw.flow_control(),
        condition: raw.condition_code(),
        operands,
        access: build_access(raw, info, &explicit_memory),
        prefixes: Prefixes(
            (u16::from(raw.has_lock_prefix()) * Prefixes::LOCK)
                | (u16::from(raw.has_rep_prefix()) * Prefixes::REP)
                | (u16::from(raw.has_repe_prefix()) * Prefixes::REPE)
                | (u16::from(raw.has_repne_prefix()) * Prefixes::REPNE)
                | (u16::from(raw.has_segment_prefix()) * Prefixes::SEGMENT),
        ),
        code_size: raw.code_size(),
        memory_size: raw.memory_size(),
        stack_pointer_increment: raw.stack_pointer_increment(),
        fields,
    }
}

fn build_access(
    raw: &IcedInstruction,
    info: &iced_x86::InstructionInfo,
    explicit_memory: &[Option<MemoryOperand>; MAX_OPERANDS],
) -> Access {
    let mut access = Access {
        read_flags: raw.rflags_read(),
        written_flags: raw.rflags_written(),
        cleared_flags: raw.rflags_cleared(),
        set_flags: raw.rflags_set(),
        undefined_flags: raw.rflags_undefined(),
        ..Access::default()
    };
    for used in info.used_registers() {
        let register = used.register();
        let used_access = used.access();
        if let Some(index) = gpr_index(register) {
            let bit = 1u16 << index;
            if reads(used_access) {
                access.read_gpr.0 |= bit;
            }
            if writes(used_access) {
                access.write_gpr.0 |= bit;
                match register.size() {
                    1 => access.write_gpr8.0 |= bit,
                    2 => access.write_gpr16.0 |= bit,
                    4 => access.write_gpr32.0 |= bit,
                    _ => {}
                }
            }
            if conditional_read(used_access) {
                access.conditional_read_gpr.0 |= bit;
            }
            if conditional_write(used_access) {
                access.conditional_write_gpr.0 |= bit;
            }
        } else if let Some(index) = segment_index(register) {
            let bit = 1u8 << index;
            if reads(used_access) {
                access.read_segments.0 |= bit;
            }
            if writes(used_access) {
                access.write_segments.0 |= bit;
            }
        } else if usize::from(access.other_count) < access.other.len() {
            access.other[usize::from(access.other_count)] = RegisterAccess {
                register,
                access: used_access,
            };
            access.other_count += 1;
        } else {
            access.overflow = true;
        }
    }
    for used in info.used_memory() {
        let reference = MemRef {
            segment: used.segment(),
            base: used.base(),
            index: used.index(),
            scale: used.scale() as u8,
            displacement: normalize_mem_ref_displacement(used),
            size: element_size(raw.mnemonic(), used.memory_size()),
            access: used.access(),
            address_size: used.address_size(),
        };
        if explicit_memory
            .iter()
            .flatten()
            .any(|memory| same_memory(memory, &reference))
        {
            continue;
        }
        if usize::from(access.implicit_memory_count) < access.implicit_memory.len() {
            access.implicit_memory[usize::from(access.implicit_memory_count)] = reference;
            access.implicit_memory_count += 1;
        } else {
            access.overflow = true;
        }
    }
    access
}

fn memory_operand(raw: &IcedInstruction, kind: OpKind) -> MemoryOperand {
    let (segment, segment_prefix, base, address_size, segment_visible) = match kind {
        OpKind::MemorySegSI => (
            raw.memory_segment(),
            raw.segment_prefix(),
            Register::SI,
            CodeSize::Code16,
            false,
        ),
        OpKind::MemorySegESI => (
            raw.memory_segment(),
            raw.segment_prefix(),
            Register::ESI,
            CodeSize::Code32,
            false,
        ),
        OpKind::MemorySegRSI => (
            raw.memory_segment(),
            raw.segment_prefix(),
            Register::ESI,
            CodeSize::Code32,
            false,
        ),
        OpKind::MemorySegDI => (
            raw.memory_segment(),
            raw.segment_prefix(),
            Register::DI,
            CodeSize::Code16,
            false,
        ),
        OpKind::MemorySegEDI => (
            raw.memory_segment(),
            raw.segment_prefix(),
            Register::EDI,
            CodeSize::Code32,
            false,
        ),
        OpKind::MemorySegRDI => (
            raw.memory_segment(),
            raw.segment_prefix(),
            Register::EDI,
            CodeSize::Code32,
            false,
        ),
        OpKind::MemoryESDI => (
            Register::ES,
            Register::None,
            Register::DI,
            CodeSize::Code16,
            true,
        ),
        OpKind::MemoryESEDI => (
            Register::ES,
            Register::None,
            Register::EDI,
            CodeSize::Code32,
            true,
        ),
        OpKind::MemoryESRDI => (
            Register::ES,
            Register::None,
            Register::EDI,
            CodeSize::Code32,
            true,
        ),
        _ => {
            let base = raw.memory_base();
            let address_size = if (raw.memory_displ_size() == 2
                && base == Register::None
                && raw.memory_index() == Register::None)
                || base.size() == 2
                || raw.memory_index().size() == 2
            {
                CodeSize::Code16
            } else {
                CodeSize::Code32
            };
            (
                raw.memory_segment(),
                raw.segment_prefix(),
                base,
                address_size,
                false,
            )
        }
    };
    let index = match kind {
        OpKind::MemorySegSI | OpKind::MemorySegESI | OpKind::MemorySegRSI => Register::None,
        OpKind::MemorySegDI | OpKind::MemorySegEDI | OpKind::MemorySegRDI => Register::None,
        OpKind::MemoryESDI | OpKind::MemoryESEDI | OpKind::MemoryESRDI => Register::None,
        _ => raw.memory_index(),
    };
    let raw_displacement = raw.memory_displacement32();
    let displacement = if address_size == CodeSize::Code16 {
        if base == Register::None && index == Register::None {
            raw_displacement & 0xffff
        } else {
            i32::from(raw_displacement as u16 as i16) as u32
        }
    } else {
        raw_displacement
    };
    MemoryOperand {
        segment,
        segment_prefix,
        base,
        index,
        scale: raw.memory_index_scale() as u8,
        displacement,
        size: element_size(raw.mnemonic(), raw.memory_size()),
        address_size,
        segment_visible,
    }
}

#[inline]
fn element_size(mnemonic: Mnemonic, size: MemorySize) -> MemorySize {
    if size != MemorySize::Unknown {
        return size;
    }
    match mnemonic {
        Mnemonic::Movsb
        | Mnemonic::Stosb
        | Mnemonic::Lodsb
        | Mnemonic::Scasb
        | Mnemonic::Cmpsb
        | Mnemonic::Insb
        | Mnemonic::Outsb
        | Mnemonic::Xlatb => MemorySize::UInt8,
        Mnemonic::Movsw
        | Mnemonic::Stosw
        | Mnemonic::Lodsw
        | Mnemonic::Scasw
        | Mnemonic::Cmpsw
        | Mnemonic::Insw
        | Mnemonic::Outsw => MemorySize::UInt16,
        Mnemonic::Movsd
        | Mnemonic::Stosd
        | Mnemonic::Lodsd
        | Mnemonic::Scasd
        | Mnemonic::Cmpsd
        | Mnemonic::Insd
        | Mnemonic::Outsd => MemorySize::UInt32,
        _ => size,
    }
}

fn normalize_mem_ref_displacement(used: &UsedMemory) -> u32 {
    let raw = used.displacement() as u32;
    if used.address_size() == CodeSize::Code16 {
        if used.base() == Register::None && used.index() == Register::None {
            raw & 0xffff
        } else {
            i32::from(raw as u16 as i16) as u32
        }
    } else {
        raw
    }
}

fn same_memory(left: &MemoryOperand, right: &MemRef) -> bool {
    left.segment == right.segment
        && left.base == right.base
        && left.index == right.index
        && left.scale == right.scale
        && left.displacement == right.displacement
        && left.size == right.size
        && left.address_size == right.address_size
}

fn is_memory(kind: OpKind) -> bool {
    matches!(
        kind,
        OpKind::Memory
            | OpKind::MemorySegSI
            | OpKind::MemorySegESI
            | OpKind::MemorySegRSI
            | OpKind::MemorySegDI
            | OpKind::MemorySegEDI
            | OpKind::MemorySegRDI
            | OpKind::MemoryESDI
            | OpKind::MemoryESEDI
            | OpKind::MemoryESRDI
    )
}

fn is_immediate(kind: OpKind) -> bool {
    matches!(
        kind,
        OpKind::Immediate8
            | OpKind::Immediate8_2nd
            | OpKind::Immediate16
            | OpKind::Immediate32
            | OpKind::Immediate64
            | OpKind::Immediate8to16
            | OpKind::Immediate8to32
            | OpKind::Immediate8to64
            | OpKind::Immediate32to64
    )
}

fn immediate_kind(kind: OpKind) -> ImmediateKind {
    match kind {
        OpKind::Immediate8_2nd
        | OpKind::Immediate8to16
        | OpKind::Immediate8to32
        | OpKind::Immediate8to64
        | OpKind::Immediate32to64 => ImmediateKind::Signed,
        _ => ImmediateKind::Unsigned,
    }
}

fn immediate_size(kind: OpKind) -> u8 {
    match kind {
        OpKind::Immediate8
        | OpKind::Immediate8_2nd
        | OpKind::Immediate8to16
        | OpKind::Immediate8to32
        | OpKind::Immediate8to64 => 1,
        OpKind::Immediate16 => 2,
        OpKind::Immediate32 | OpKind::Immediate32to64 => 4,
        OpKind::Immediate64 => 8,
        _ => 0,
    }
}

fn reads(access: OpAccess) -> bool {
    matches!(
        access,
        OpAccess::Read | OpAccess::ReadWrite | OpAccess::ReadCondWrite | OpAccess::CondRead
    )
}

fn writes(access: OpAccess) -> bool {
    matches!(
        access,
        OpAccess::Write | OpAccess::ReadWrite | OpAccess::ReadCondWrite | OpAccess::CondWrite
    )
}

fn conditional_read(access: OpAccess) -> bool {
    matches!(access, OpAccess::CondRead)
}

fn conditional_write(access: OpAccess) -> bool {
    matches!(access, OpAccess::CondWrite | OpAccess::ReadCondWrite)
}

#[cfg(test)]
mod tests {
    use super::super::ir::{ImmediateKind, OperandKind};
    use super::{DecodeError, decode_bytes};
    use crate::Va;
    use iced_x86::{FlowControl, MemorySize, OpAccess, Register};

    #[test]
    fn partial_register_writes_map_to_the_full_register() {
        let instruction = decode_bytes(b"\xb0\x7f", Va(0x401000)).unwrap();
        assert!(matches!(
            instruction.operands()[0].kind,
            OperandKind::Register(Register::AL)
        ));
        assert!(instruction.access.write_gpr.contains(Register::EAX));
        assert!(!instruction.access.read_gpr.contains(Register::EAX));
    }

    #[test]
    fn zeroing_xor_is_write_only_in_iced() {
        let instruction = decode_bytes(b"\x31\xc0", Va(0x401000)).unwrap();
        assert!(instruction.access.write_gpr.contains(Register::EAX));
        assert!(!instruction.access.read_gpr.contains(Register::EAX));
        assert_ne!(instruction.access.modified_flags(), 0);
    }

    #[test]
    fn rep_string_operation_keeps_conditional_access_and_segments() {
        let instruction = decode_bytes(b"\xf3\xab", Va(0x401000)).unwrap();
        assert!(instruction.prefixes.contains(crate::x86::Prefixes::REP));
        assert!(instruction.access.read_gpr.contains(Register::ECX));
        assert!(
            instruction
                .access
                .conditional_write_gpr
                .contains(Register::ECX)
        );
        assert!(
            !instruction
                .access
                .conditional_read_gpr
                .contains(Register::ECX)
        );
        assert!(
            instruction
                .access
                .conditional_write_gpr
                .contains(Register::EDI)
        );
        assert!(instruction.access.read_gpr.contains(Register::EAX));
        let memory = instruction
            .operands()
            .iter()
            .find_map(|operand| match operand.kind {
                OperandKind::Memory(memory) => Some(memory),
                _ => None,
            })
            .expect("destination memory");
        assert_eq!(memory.segment, Register::ES);
        assert_eq!(memory.base, Register::EDI);
        assert!(memory.segment_visible);
    }

    #[test]
    fn lea_has_a_memory_operand_without_memory_access() {
        let instruction = decode_bytes(b"\x8d\x45\xf0", Va(0x401000)).unwrap();
        assert_eq!(instruction.access.implicit_memory_count, 0);
        let memory = instruction
            .operands()
            .iter()
            .find_map(|operand| match operand.kind {
                OperandKind::Memory(memory) => Some((memory, operand.access)),
                _ => None,
            })
            .expect("lea memory");
        assert_eq!(memory.1, OpAccess::NoMemAccess);
        assert_eq!(memory.0.base, Register::EBP);
        assert_eq!(memory.0.displacement, 0xfffffff0);
        assert!(instruction.access.write_gpr.contains(Register::EAX));
        assert!(instruction.access.read_gpr.contains(Register::EBP));
    }

    #[test]
    fn call_and_push_keep_implicit_stack_access() {
        let call = decode_bytes(b"\xe8\xf0\xff\xff\xff", Va(0x401000)).unwrap();
        assert_eq!(call.flow, FlowControl::Call);
        assert_eq!(call.stack_pointer_increment, -4);
        assert!(call.access.write_gpr.contains(Register::ESP));
        assert!(call.access.implicit_memory().iter().any(|memory| {
            memory.segment == Register::SS
                && memory.base == Register::ESP
                && memory.size == MemorySize::UInt32
                && memory.access == OpAccess::Write
        }));

        let push = decode_bytes(b"\x64\xff\x30", Va(0x401000)).unwrap();
        let memory = push
            .operands()
            .iter()
            .find_map(|operand| match operand.kind {
                OperandKind::Memory(memory) => Some(memory),
                _ => None,
            })
            .expect("fs memory");
        assert_eq!(memory.segment_prefix, Register::FS);
        assert_eq!(memory.size, MemorySize::UInt32);
        assert_eq!(push.stack_pointer_increment, -4);
    }

    #[test]
    fn operand_size_near_jump_uses_sixteen_bit_ip() {
        let instruction = decode_bytes(b"\x66\xe9\xfc\xff", Va(0x401000)).unwrap();
        assert_eq!(instruction.len, 4);
        assert_eq!(instruction.flow, FlowControl::UnconditionalBranch);
        assert!(matches!(
            instruction.operands()[0].kind,
            OperandKind::NearBranch { target: 0x1000, .. }
        ));
    }

    #[test]
    fn invalid_and_truncated_are_distinct() {
        assert!(matches!(
            decode_bytes(b"\xf0\x90", Va(0x401000)),
            Err(DecodeError::Invalid { length: 2, .. })
        ));
        assert!(matches!(
            decode_bytes(b"\x0f", Va(0x401000)),
            Err(DecodeError::Truncated { available: 1, .. })
        ));
    }

    #[test]
    fn sixteen_bit_addressing_uses_si_di_and_effective_width() {
        let instruction = decode_bytes(b"\x67\x8b\x00", Va(0x401000)).unwrap();
        let memory = instruction
            .operands()
            .iter()
            .find_map(|operand| match operand.kind {
                OperandKind::Memory(memory) => Some(memory),
                _ => None,
            })
            .unwrap();
        assert_eq!(memory.base, Register::BX);
        assert_eq!(memory.index, Register::SI);
        assert_eq!(memory.address_size, super::CodeSize::Code16);

        let absolute = decode_bytes(b"\x67\xa1\x34\x12", Va(0x401000)).unwrap();
        let memory = absolute
            .operands()
            .iter()
            .find_map(|operand| match operand.kind {
                OperandKind::Memory(memory) => Some(memory),
                _ => None,
            })
            .unwrap();
        assert_eq!(memory.base, Register::None);
        assert_eq!(memory.index, Register::None);
        assert_eq!(memory.address_size, super::CodeSize::Code16);
        assert_eq!(memory.displacement, 0x1234);
    }

    #[test]
    fn string_segments_keep_source_override_and_es_destination() {
        let source_override = decode_bytes(b"\x64\xf3\xa4", Va(0x401000)).unwrap();
        let memory: Vec<_> = source_override
            .operands()
            .iter()
            .filter_map(|operand| match operand.kind {
                OperandKind::Memory(memory) => Some(memory),
                _ => None,
            })
            .collect();
        assert_eq!(memory.len(), 2);
        assert_eq!(memory[0].segment, Register::ES);
        assert!(memory[0].segment_visible);
        assert_eq!(memory[1].segment, Register::FS);

        let combined = decode_bytes(b"\x67\x64\xf3\xa4", Va(0x401000)).unwrap();
        let combined_memory: Vec<_> = combined
            .operands()
            .iter()
            .filter_map(|operand| match operand.kind {
                OperandKind::Memory(memory) => Some(memory),
                _ => None,
            })
            .collect();
        assert_eq!(combined_memory.len(), 2);
        assert_eq!(combined_memory[0].base, Register::DI);
        assert_eq!(combined_memory[0].address_size, super::CodeSize::Code16);
        assert_eq!(combined_memory[1].base, Register::SI);
        assert_eq!(combined_memory[1].segment, Register::FS);

        let destination_override = decode_bytes(b"\x65\xf3\xab", Va(0x401000)).unwrap();
        let destination = destination_override
            .operands()
            .iter()
            .find_map(|operand| match operand.kind {
                OperandKind::Memory(memory) => Some(memory),
                _ => None,
            })
            .unwrap();
        assert_eq!(destination.segment, Register::ES);
        assert!(destination.segment_visible);
    }

    #[test]
    fn address_size_override_uses_si_and_di_for_strings() {
        let instruction = decode_bytes(b"\x67\xf3\xa4", Va(0x401000)).unwrap();
        let memory: Vec<_> = instruction
            .operands()
            .iter()
            .filter_map(|operand| match operand.kind {
                OperandKind::Memory(memory) => Some(memory),
                _ => None,
            })
            .collect();
        assert_eq!(memory.len(), 2);
        assert_eq!(memory[0].base, Register::DI);
        assert_eq!(memory[0].address_size, super::CodeSize::Code16);
        assert_eq!(memory[1].base, Register::SI);
        assert_eq!(memory[1].address_size, super::CodeSize::Code16);
    }

    #[test]
    fn partial_writes_are_distinct_from_full_writes() {
        let byte = decode_bytes(b"\xb0\x7f", Va(0x401000)).unwrap();
        assert!(byte.access.write_gpr8.contains(Register::EAX));
        assert!(!byte.access.write_gpr32.contains(Register::EAX));
        let full = decode_bytes(b"\xb8\x00\x00\x00\x00", Va(0x401000)).unwrap();
        assert!(full.access.write_gpr32.contains(Register::EAX));
        assert!(!full.access.write_gpr8.contains(Register::EAX));
    }

    #[test]
    fn read_cond_write_is_not_a_conditional_read() {
        assert!(!super::conditional_read(OpAccess::ReadCondWrite));
        assert!(super::conditional_write(OpAccess::ReadCondWrite));
        assert!(super::reads(OpAccess::ReadCondWrite));
    }

    fn memory_operands(
        instruction: &super::Instruction,
    ) -> Vec<(super::super::ir::MemoryOperand, OpAccess)> {
        instruction
            .operands()
            .iter()
            .filter_map(|operand| match operand.kind {
                OperandKind::Memory(memory) => Some((memory, operand.access)),
                _ => None,
            })
            .collect()
    }

    #[test]
    fn rep_movs_does_not_duplicate_explicit_memory_as_implicit() {
        let instruction = decode_bytes(b"\xf3\xa4", Va(0x401000)).unwrap();
        let memory = memory_operands(&instruction);
        assert_eq!(memory.len(), 2);
        assert_eq!(memory[0].0.size, MemorySize::UInt8);
        assert_eq!(memory[0].1, OpAccess::CondWrite);
        assert_eq!(memory[1].0.size, MemorySize::UInt8);
        assert_eq!(memory[1].1, OpAccess::CondRead);
        assert_eq!(instruction.access.implicit_memory_count, 0);
        assert!(instruction.access.is_complete());
    }

    #[test]
    fn rep_stos_keeps_element_width_and_conditional_access() {
        let instruction = decode_bytes(b"\xf3\xab", Va(0x401000)).unwrap();
        let memory = memory_operands(&instruction);
        assert_eq!(memory.len(), 1);
        assert_eq!(memory[0].0.size, MemorySize::UInt32);
        assert_eq!(memory[0].1, OpAccess::CondWrite);
        assert_eq!(instruction.access.implicit_memory_count, 0);
        assert!(instruction.access.is_complete());
    }

    #[test]
    fn rep_movs_with_address_and_segment_override_keeps_both_accesses() {
        for (bytes, address_size) in [
            (b"\x67\xf3\xa4".as_slice(), super::CodeSize::Code16),
            (b"\x64\xf3\xa4".as_slice(), super::CodeSize::Code32),
            (b"\x67\x64\xf3\xa4".as_slice(), super::CodeSize::Code16),
        ] {
            let instruction = decode_bytes(bytes, Va(0x401000)).unwrap();
            let memory = memory_operands(&instruction);
            assert_eq!(memory.len(), 2, "{bytes:02x?}");
            assert_eq!(memory[0].0.size, MemorySize::UInt8);
            assert_eq!(memory[1].0.size, MemorySize::UInt8);
            assert_eq!(memory[0].0.address_size, address_size);
            assert_eq!(memory[1].0.address_size, address_size);
            assert_eq!(memory[0].0.segment, Register::ES);
            assert!(memory[0].0.segment_visible);
            assert_eq!(instruction.access.implicit_memory_count, 0);
            assert!(instruction.access.is_complete());
        }
    }

    #[test]
    fn push_keeps_the_explicit_memory_and_the_implicit_stack_write() {
        let instruction = decode_bytes(b"\xff\x30", Va(0x401000)).unwrap();
        let memory = memory_operands(&instruction);
        assert_eq!(memory.len(), 1);
        assert_eq!(memory[0].0.size, MemorySize::UInt32);
        assert_eq!(memory[0].1, OpAccess::Read);
        let implicit = instruction.access.implicit_memory();
        assert_eq!(implicit.len(), 1);
        assert_eq!(implicit[0].segment, Register::SS);
        assert_eq!(implicit[0].base, Register::ESP);
        assert_eq!(implicit[0].access, OpAccess::Write);
        assert!(instruction.access.is_complete());
    }

    #[test]
    fn enter_with_maximum_nesting_exceeds_the_fixed_memory_list() {
        let enter = decode_bytes(b"\xc8\x00\x00\x1f", Va(0x401000)).unwrap();
        assert!(!enter.access.is_complete());
        assert_eq!(enter.access.implicit_memory().len(), 2);
    }

    #[test]
    fn real_metadata_overflow_is_reported_for_exceptional_instructions() {
        let skinit = decode_bytes(b"\x0f\x01\xde", Va(0x401000)).unwrap();
        assert!(!skinit.access.is_complete());
        assert_eq!(skinit.access.other().len(), 6);

        let pushad = decode_bytes(b"\x60", Va(0x401000)).unwrap();
        assert!(!pushad.access.is_complete());
        assert_eq!(pushad.access.implicit_memory().len(), 2);
    }

    #[test]
    fn incomplete_access_is_explicit() {
        let mut access = super::Access::default();
        assert!(access.is_complete());
        access.overflow = true;
        assert!(!access.is_complete());
    }

    #[test]
    fn adversarial_byte_sequences_do_not_panic() {
        let mut state = 0x9e37_79b9u32;
        for length in 1..=15usize {
            for _ in 0..512 {
                let mut bytes = [0u8; 15];
                for byte in bytes.iter_mut().take(length) {
                    state ^= state << 13;
                    state ^= state >> 17;
                    state ^= state << 5;
                    *byte = state as u8;
                }
                let _ = decode_bytes(&bytes[..length], Va(0x401000));
            }
        }
        for byte in 0..=255u8 {
            let _ = decode_bytes(&[byte], Va(0x401000));
        }
    }

    #[test]
    fn immediate_kinds_distinguish_signed_extensions() {
        let instruction = decode_bytes(b"\x6a\xff", Va(0x401000)).unwrap();
        let operand = instruction
            .operands()
            .iter()
            .find_map(|operand| match operand.kind {
                OperandKind::Immediate { kind, value, size } => Some((kind, value, size)),
                _ => None,
            })
            .expect("push immediate");
        assert_eq!(operand, (ImmediateKind::Signed, 0xffff_ffff, 1));
    }
}
