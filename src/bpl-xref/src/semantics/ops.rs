//! Micro-operations.
//!
//! Each instruction is lowered to one [`Op`]. An instruction that no specific
//! operation models becomes [`Op::Generic`], built from the register and memory
//! accesses that the decoder reports, which is always sound and only less
//! precise.

use iced_x86::{FlowControl, Mnemonic, OpAccess, Register};

use super::notes::is_string;
use crate::x86::{CodeSize, Instruction, MemoryOperand, OperandKind, Prefixes};

/// Register indexes, in the order of `crate::x86::GprMask`.
pub type Gpr = u8;
pub const EAX: Gpr = 0;
pub const EBX: Gpr = 1;
pub const ECX: Gpr = 2;
pub const EDX: Gpr = 3;
pub const ESI: Gpr = 4;
pub const EDI: Gpr = 5;
pub const ESP: Gpr = 6;
pub const EBP: Gpr = 7;
pub const GPRS: usize = 8;

/// The register view that an instruction reads or writes.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Part {
    Full,
    Low16,
    Low8,
    High8,
}

impl Part {
    /// Mask of the field in the 32-bit register and its shift.
    pub(crate) fn field(self) -> (u32, u32) {
        match self {
            Part::Full => (u32::MAX, 0),
            Part::Low16 => (0xffff, 0),
            Part::Low8 => (0xff, 0),
            Part::High8 => (0xff00, 8),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ShiftOp {
    Shl,
    Shr,
    Sar,
}

/// Address part without a register.
pub(crate) const NO_REG: u8 = 0xff;
/// Base of an address the operation cannot describe, which may be anywhere.
pub(crate) const UNKNOWN_BASE: u8 = 0xfe;
/// Summary index of a call that the flow holds no reference for.
pub(crate) const NO_SUMMARY: u32 = u32::MAX;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct View {
    pub reg: Gpr,
    pub part: Part,
}

impl View {
    /// The register that the view names, `Register::None` for a low byte that
    /// 32-bit code cannot name.
    pub(crate) fn register(self) -> Register {
        use Register as R;
        let names = match self.part {
            Part::Full => [
                R::EAX,
                R::EBX,
                R::ECX,
                R::EDX,
                R::ESI,
                R::EDI,
                R::ESP,
                R::EBP,
            ],
            Part::Low16 => [R::AX, R::BX, R::CX, R::DX, R::SI, R::DI, R::SP, R::BP],
            Part::Low8 => [
                R::AL,
                R::BL,
                R::CL,
                R::DL,
                R::None,
                R::None,
                R::None,
                R::None,
            ],
            Part::High8 => [
                R::AH,
                R::BH,
                R::CH,
                R::DH,
                R::None,
                R::None,
                R::None,
                R::None,
            ],
        };
        names[usize::from(self.reg)]
    }
}

/// The segment of a memory operand. The others are flat.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Segment {
    Flat,
    Fs,
    Gs,
}

/// A memory operand. `size` is the number of bytes, zero when the extent is
/// not fixed. `bit` is the register that moves the access away from the
/// address, above or below it, by a signed bit offset ([`bit_offset`]).
/// `prefixed` when a prefix names the segment, whichever it is.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Mem {
    pub base: u8,
    pub index: u8,
    pub scale: u8,
    pub size: u8,
    pub bit: u8,
    pub segment: Segment,
    pub prefixed: bool,
    pub disp: u32,
}

impl Mem {
    pub(crate) const UNKNOWN: Mem = Mem {
        base: UNKNOWN_BASE,
        index: NO_REG,
        scale: 1,
        size: 0,
        bit: NO_REG,
        segment: Segment::Flat,
        prefixed: false,
        disp: 0,
    };

    /// The dword at ESP plus `disp`.
    pub(crate) fn stack(disp: i32, size: u8) -> Mem {
        Mem {
            base: ESP,
            index: NO_REG,
            scale: 1,
            size,
            bit: NO_REG,
            segment: Segment::Flat,
            prefixed: false,
            disp: disp as u32,
        }
    }
}

/// What else an [`Op::Generic`] does.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Also {
    Nothing,
    /// It reads a flag that a calculation leaves, so what it writes may have a bit of another
    /// value.
    ReadsFlag,
    /// It is a `rep stosd`, which writes EAX as many times as ECX says.
    Fills,
    /// It is any other string instruction that writes at EDI, which goes on after the element. A
    /// repeated one, whose memory has no size, may write nothing.
    Steps(Element),
    /// Its write to memory may not happen. No instruction does this and reads such a flag.
    MayStore,
}

impl Also {
    /// The size of an element that a string instruction writes at EDI, 0 for any other.
    pub(crate) fn step(self) -> u8 {
        match self {
            Self::Fills | Self::Steps(Element::Dword) => 4,
            Self::Steps(Element::Word) => 2,
            Self::Steps(Element::Byte) => 1,
            Self::Nothing | Self::ReadsFlag | Self::MayStore => 0,
        }
    }
}

/// An element of a string instruction.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Element {
    Byte,
    Word,
    Dword,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Src {
    Reg(View),
    Imm(u32),
    Load(Mem),
    /// Any value, a frame address included.
    Unknown,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum BinOp {
    Add,
    Sub,
    And,
    Or,
    Xor,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum UnOp {
    Inc,
    Dec,
    Neg,
    Not,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Op {
    /// Registers written from the accesses of the decoder. `writes` are the
    /// full writes, `partial` the writes of 8 or 16 bits, `conditional` the
    /// writes that may not happen. `untracked` when the instruction reads a
    /// register outside the general registers or more memory than `load`,
    /// so a written value may be a frame address. `also` tells what else it
    /// does. `incomplete` when the
    /// decoder could not list every access, or the instruction gives the
    /// control to other code, which destroys every register and position.
    /// `load` is the memory it reads and `store` the memory it writes, with a
    /// value it does not model, but for `adds`, the constant that an `add` or a
    /// `sub` of memory adds to what is there, 0 when it is not one of a byte.
    Generic {
        reads: u8,
        writes: u8,
        partial: u8,
        conditional: u8,
        untracked: bool,
        also: Also,
        incomplete: bool,
        adds: i8,
        load: Option<Mem>,
        store: Option<Mem>,
    },
    Move {
        dst: View,
        src: Src,
    },
    /// `mov` to memory.
    Store {
        mem: Mem,
        src: Src,
    },
    Binary {
        op: BinOp,
        dst: View,
        src: Src,
    },
    Unary {
        op: UnOp,
        dst: View,
    },
    Shift {
        op: ShiftOp,
        dst: View,
        count: Src,
    },
    /// `lea` into a 32-bit register with 32-bit addressing.
    Lea {
        dst: Gpr,
        base: u8,
        index: u8,
        scale: u8,
        disp: u32,
    },
    Extend {
        signed: bool,
        width: u8,
        dst: View,
        src: Src,
    },
    CondMove {
        dst: View,
        src: Src,
    },
    SetCond {
        dst: View,
    },
    Xchg {
        a: View,
        b: View,
    },
    /// `xchg` of a register with memory.
    XchgMem {
        reg: View,
        mem: Mem,
    },
    Cdq,
    /// A push of `src`, or of a value that is no frame address (flags, the
    /// word of a segment register) without one.
    Push {
        delta: i32,
        src: Option<Src>,
    },
    /// `pushad`, every register.
    PushAll {
        delta: i32,
    },
    /// A pop into a register, into memory or into the flags.
    Pop {
        dst: Option<View>,
        store: Option<Mem>,
        delta: i32,
    },
    /// `popad`, every register but ESP loaded from the stack.
    PopAll {
        delta: i32,
    },
    Leave,
    Call {
        summary: u32,
    },
    /// `ret`, which removes the return address and `pop` bytes more. Only a
    /// finally terminal has a successor after it.
    Ret {
        pop: u16,
    },
}

impl Op {
    /// The general registers that the operation may write, by the bits of
    /// [`Gpr`]. A call and an access that the decoder could not list whole may
    /// write others.
    pub(crate) fn written(&self) -> u8 {
        let bit = |reg: Gpr| 1u8 << reg;
        match *self {
            Op::Generic {
                writes,
                partial,
                conditional,
                ..
            } => writes | partial | conditional,
            Op::Move { dst, .. }
            | Op::Binary { dst, .. }
            | Op::Unary { dst, .. }
            | Op::Shift { dst, .. }
            | Op::Extend { dst, .. }
            | Op::CondMove { dst, .. }
            | Op::SetCond { dst }
            | Op::XchgMem { reg: dst, .. } => bit(dst.reg),
            Op::Lea { dst, .. } => bit(dst),
            Op::Xchg { a, b } => bit(a.reg) | bit(b.reg),
            Op::Cdq => bit(EDX),
            Op::Push { .. } | Op::PushAll { .. } | Op::Call { .. } | Op::Ret { .. } => bit(ESP),
            Op::Pop { dst, .. } => bit(ESP) | dst.map_or(0, |dst| bit(dst.reg)),
            Op::PopAll { .. } => u8::MAX,
            Op::Leave => bit(ESP) | bit(EBP),
            Op::Store { .. } => 0,
        }
    }
}

/// The micro-operation of `instruction`. `summary` gives the index of the
/// call summary of a call site, `NO_SUMMARY` when the flow has none.
pub(crate) fn lower(instruction: &Instruction, summary: impl FnOnce() -> u32) -> Op {
    if matches!(
        instruction.flow,
        FlowControl::Call | FlowControl::IndirectCall
    ) {
        return Op::Call { summary: summary() };
    }
    specific(instruction).unwrap_or_else(|| generic(instruction))
}

/// Index of the 32-bit register that holds `register`.
pub(crate) fn gpr(register: Register) -> Option<Gpr> {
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

fn view(register: Register) -> Option<View> {
    let reg = gpr(register)?;
    let part = match register.size() {
        4 => Part::Full,
        2 => Part::Low16,
        1 if matches!(
            register,
            Register::AH | Register::BH | Register::CH | Register::DH
        ) =>
        {
            Part::High8
        }
        1 => Part::Low8,
        _ => return None,
    };
    Some(View { reg, part })
}

/// The memory operand of a 32-bit address, `Mem::UNKNOWN` in its segment for
/// an address the operation cannot follow (16-bit addressing, a register
/// outside the general ones).
#[allow(clippy::too_many_arguments)]
fn mem_of(
    segment: Register,
    base: Register,
    index: Register,
    scale: u8,
    disp: u32,
    size: usize,
    address_size: CodeSize,
    repeated: bool,
) -> Mem {
    let segment = match segment {
        Register::FS => Segment::Fs,
        Register::GS => Segment::Gs,
        _ => Segment::Flat,
    };
    let part = |register: Register| match register {
        Register::None => Some(NO_REG),
        register if register.size() == 4 => gpr(register),
        _ => None,
    };
    let (Some(base), Some(index), CodeSize::Code32) = (part(base), part(index), address_size)
    else {
        return Mem {
            segment,
            ..Mem::UNKNOWN
        };
    };
    Mem {
        base,
        index,
        scale: scale.max(1),
        size: if repeated || size > usize::from(u8::MAX) {
            0
        } else {
            size as u8
        },
        bit: NO_REG,
        segment,
        prefixed: false,
        disp,
    }
}

pub(crate) fn mem_operand(memory: MemoryOperand, repeated: bool) -> Mem {
    let mem = mem_of(
        memory.segment,
        memory.base,
        memory.index,
        memory.scale,
        memory.displacement,
        memory.size.size(),
        memory.address_size,
        repeated,
    );
    Mem {
        prefixed: memory.segment_prefix != Register::None,
        ..mem
    }
}

/// Whether a repeat prefix makes the extent of the memory accesses depend
/// on ECX.
pub(super) fn repeated(instruction: &Instruction) -> bool {
    instruction
        .prefixes
        .contains(Prefixes::REP | Prefixes::REPE | Prefixes::REPNE)
}

fn src(kind: OperandKind, repeated: bool) -> Option<Src> {
    match kind {
        OperandKind::Register(register) => view(register).map(Src::Reg),
        OperandKind::Immediate { value, .. } => Some(Src::Imm(value)),
        OperandKind::Memory(memory) => Some(Src::Load(mem_operand(memory, repeated))),
        _ => None,
    }
}

/// What an operand of `instruction` holds, `Src::Unknown` when no operation
/// models it.
pub(crate) fn source_of(instruction: &Instruction, kind: OperandKind) -> Src {
    src(kind, repeated(instruction)).unwrap_or(Src::Unknown)
}

fn dst(kind: OperandKind) -> Option<View> {
    match kind {
        OperandKind::Register(register) => view(register),
        _ => None,
    }
}

pub(super) fn reads(access: OpAccess) -> bool {
    matches!(
        access,
        OpAccess::Read | OpAccess::CondRead | OpAccess::ReadWrite | OpAccess::ReadCondWrite
    )
}

pub(super) fn writes(access: OpAccess) -> bool {
    matches!(
        access,
        OpAccess::Write | OpAccess::CondWrite | OpAccess::ReadWrite | OpAccess::ReadCondWrite
    )
}

/// The register that gives the bit offset of a `bts`, `btr` or `btc` on
/// memory, `NO_REG` for any other instruction. The offset is signed and not
/// reduced to the operand, so the instruction changes the operand at the
/// offset divided by its bits, above or below the address. An immediate
/// offset stays inside the operand at the address. `bt` changes nothing, and
/// no value depends on the bit it reads.
fn bit_offset(instruction: &Instruction) -> u8 {
    use Mnemonic as M;
    let operands = instruction.operands();
    match (instruction.mnemonic, operands.first(), operands.get(1)) {
        (M::Bts | M::Btr | M::Btc, Some(first), Some(second)) => match (first.kind, second.kind) {
            (OperandKind::Memory(_), OperandKind::Register(offset)) => {
                gpr(offset).unwrap_or(NO_REG)
            }
            _ => NO_REG,
        },
        _ => NO_REG,
    }
}

/// Whether the instruction stores or gives a register the state of the
/// processor that another one loaded, such as XMM registers, MXCSR or the
/// address of an operand of the FPU, which the decoder does not list as a
/// read. That state may hold a frame address, or a part of one. `fnstsw` and
/// `fnstcw` are left out, which `private-locals` supposes of no address.
fn reads_unlisted_state(mnemonic: Mnemonic) -> bool {
    use Mnemonic as M;
    matches!(
        mnemonic,
        M::Fxsave
            | M::Xsave
            | M::Xsavec
            | M::Xsaveopt
            | M::Fnstenv
            | M::Stmxcsr
            | M::Vstmxcsr
            | M::Rdpkru
            | M::Slwpcb
    )
}

/// Whether a processor may keep the destination, or a part of it, which the
/// decoder lists as written. One without the feature of the instruction runs
/// `rdsspd` as no operation, and `tzcnt` and `lzcnt` as `bsf` and `bsr`, which
/// write nothing when the source is zero. The manual leaves the high half that
/// `sldt` gives a 32-bit register undefined on the processors before the
/// Pentium Pro.
pub(crate) fn may_keep_destination(mnemonic: Mnemonic) -> bool {
    use Mnemonic as M;
    matches!(mnemonic, M::Rdsspd | M::Tzcnt | M::Lzcnt | M::Sldt)
}

/// Whether a mask in a register says which parts of the memory `mnemonic` writes, though the decoder
/// lists the write of all of them.
fn masks_its_store(mnemonic: Mnemonic) -> bool {
    use Mnemonic as M;
    matches!(
        mnemonic,
        M::Maskmovq
            | M::Maskmovdqu
            | M::Vmaskmovdqu
            | M::Vmaskmovps
            | M::Vmaskmovpd
            | M::Vpmaskmovd
            | M::Vpmaskmovq
    )
}

fn generic(instruction: &Instruction) -> Op {
    let access = &instruction.access;
    let repeated = repeated(instruction);
    let bit = bit_offset(instruction);
    let mut load = None;
    let mut store = None;
    let mut more_loads = false;
    let mut more_stores = false;
    let mut may_store = masks_its_store(instruction.mnemonic);
    let mut add = |mem: Mem, access: OpAccess| {
        if reads(access) {
            match load {
                None => load = Some(mem),
                Some(_) => more_loads = true,
            }
        }
        if writes(access) {
            may_store |= matches!(access, OpAccess::CondWrite | OpAccess::ReadCondWrite);
            match store {
                None => store = Some(mem),
                Some(_) => more_stores = true,
            }
        }
    };
    for operand in instruction.operands() {
        if let OperandKind::Memory(memory) = operand.kind {
            let mut mem = mem_operand(memory, repeated);
            if bit != NO_REG {
                (mem.bit, mem.size) = (bit, 0);
            }
            add(mem, operand.access);
        }
    }
    for memory in access.implicit_memory() {
        add(
            mem_of(
                memory.segment,
                memory.base,
                memory.index,
                memory.scale,
                memory.displacement,
                memory.size.size(),
                memory.address_size,
                repeated,
            ),
            memory.access,
        );
    }
    // `clzero` clears the aligned line of 64 bytes that holds its address. The
    // line may start in the frame although the address is above it, in an
    // object of the caller, so no address says where it lands.
    if more_stores || instruction.mnemonic == Mnemonic::Clzero {
        store = Some(Mem::UNKNOWN);
    }
    let other_read = access.other().iter().any(|other| reads(other.access))
        || instruction.operands().iter().any(|operand| {
            matches!(operand.kind, OperandKind::Register(register) if gpr(register).is_none())
                && reads(operand.access)
        });
    let writes = access.write_gpr.0 as u8;
    // The manual leaves the whole result of a `bswap` of 16 bits undefined, and
    // it may be the swap of the 32 bits.
    let full = if instruction.mnemonic == Mnemonic::Bswap {
        writes
    } else {
        access.write_gpr32.0 as u8
    };
    let kept = if may_keep_destination(instruction.mnemonic) {
        writes
    } else {
        0
    };
    let adds = match (instruction.mnemonic, instruction.operands()) {
        (Mnemonic::Add, [_, by]) => immediate(by.kind),
        (Mnemonic::Sub, [_, by]) => immediate(by.kind).wrapping_neg(),
        _ => 0,
    };
    let at_edi = store.is_some_and(|mem| mem.base == EDI);
    let element = match instruction.memory_size.size() {
        _ if !at_edi || !is_string(instruction.mnemonic) => None,
        1 => Some(Element::Byte),
        2 => Some(Element::Word),
        _ => Some(Element::Dword),
    };
    Op::Generic {
        reads: access.read_gpr.0 as u8,
        writes: writes & full,
        partial: writes & !full,
        conditional: access.conditional_write_gpr.0 as u8 | kept,
        untracked: more_loads || other_read || reads_unlisted_state(instruction.mnemonic),
        also: if repeated && instruction.mnemonic == Mnemonic::Stosd {
            Also::Fills
        } else if access.read_flags & !iced_x86::RflagsBits::DF != 0 {
            Also::ReadsFlag
        } else if let Some(element) = element {
            Also::Steps(element)
        } else if may_store {
            Also::MayStore
        } else {
            Also::Nothing
        },
        incomplete: !instruction.lists_its_changes(),
        adds: i8::try_from(adds).unwrap_or(0),
        load,
        store,
    }
}

fn immediate(kind: OperandKind) -> i32 {
    match kind {
        OperandKind::Immediate { value, .. } => value as i32,
        _ => 0,
    }
}

fn specific(instruction: &Instruction) -> Option<Op> {
    use Mnemonic as M;
    let operands = instruction.operands();
    let first = operands.first().map(|operand| operand.kind);
    let second = operands.get(1).map(|operand| operand.kind);
    let two = operands.len() == 2;
    let repeated = repeated(instruction);
    Some(match instruction.mnemonic {
        M::Mov if two => match first? {
            OperandKind::Memory(memory) => Op::Store {
                mem: mem_operand(memory, repeated),
                src: src(second?, repeated)?,
            },
            kind => Op::Move {
                dst: dst(kind)?,
                src: src(second?, repeated)?,
            },
        },
        M::Add | M::Sub | M::And | M::Or | M::Xor if two => Op::Binary {
            op: match instruction.mnemonic {
                M::Add => BinOp::Add,
                M::Sub => BinOp::Sub,
                M::And => BinOp::And,
                M::Or => BinOp::Or,
                _ => BinOp::Xor,
            },
            dst: dst(first?)?,
            src: src(second?, repeated)?,
        },
        M::Inc | M::Dec | M::Neg | M::Not if operands.len() == 1 => Op::Unary {
            op: match instruction.mnemonic {
                M::Inc => UnOp::Inc,
                M::Dec => UnOp::Dec,
                M::Neg => UnOp::Neg,
                _ => UnOp::Not,
            },
            dst: dst(first?)?,
        },
        M::Shl | M::Sal | M::Shr | M::Sar if two => Op::Shift {
            op: match instruction.mnemonic {
                M::Shr => ShiftOp::Shr,
                M::Sar => ShiftOp::Sar,
                _ => ShiftOp::Shl,
            },
            dst: dst(first?)?,
            count: src(second?, repeated)?,
        },
        M::Lea if two => {
            let dst = dst(first?)?;
            let OperandKind::Memory(memory) = second? else {
                return None;
            };
            if dst.part != Part::Full || memory.address_size != CodeSize::Code32 {
                return None;
            }
            let reg_or_none = |register: Register| match register {
                Register::None => Some(NO_REG),
                register => gpr(register),
            };
            Op::Lea {
                dst: dst.reg,
                base: reg_or_none(memory.base)?,
                index: reg_or_none(memory.index)?,
                scale: memory.scale,
                disp: memory.displacement,
            }
        }
        M::Movzx | M::Movsx if two => {
            let width = match second? {
                OperandKind::Register(register) => register.size(),
                OperandKind::Memory(memory) => memory.size.size(),
                _ => return None,
            };
            if !matches!(width, 1 | 2) {
                return None;
            }
            Op::Extend {
                signed: instruction.mnemonic == M::Movsx,
                width: 8 * width as u8,
                dst: dst(first?)?,
                src: src(second?, repeated)?,
            }
        }
        mnemonic if two && is_cmov(mnemonic) => Op::CondMove {
            dst: dst(first?)?,
            src: src(second?, repeated)?,
        },
        mnemonic if operands.len() == 1 && is_setcc(mnemonic) => Op::SetCond { dst: dst(first?)? },
        M::Xchg if two => match (first?, second?) {
            (OperandKind::Memory(memory), kind) | (kind, OperandKind::Memory(memory)) => {
                Op::XchgMem {
                    reg: dst(kind)?,
                    mem: mem_operand(memory, repeated),
                }
            }
            (a, b) => Op::Xchg {
                a: dst(a)?,
                b: dst(b)?,
            },
        },
        M::Cdq => Op::Cdq,
        M::Push if operands.len() == 1 => {
            let delta = instruction.stack_pointer_increment;
            // A segment register, the only operand without a source, may leave
            // the high half of a slot of 32 bits as it was.
            let segment = (delta != -2).then_some(Src::Unknown);
            Op::Push {
                delta,
                src: src(first?, repeated).or(segment),
            }
        }
        M::Pushfd | M::Pushf => Op::Push {
            delta: instruction.stack_pointer_increment,
            src: None,
        },
        M::Pushad | M::Pusha => Op::PushAll {
            delta: instruction.stack_pointer_increment,
        },
        M::Pop if operands.len() == 1 => match first? {
            OperandKind::Memory(memory) => Op::Pop {
                dst: None,
                store: Some(mem_operand(memory, repeated)),
                delta: instruction.stack_pointer_increment,
            },
            kind => Op::Pop {
                dst: Some(dst(kind)?),
                store: None,
                delta: instruction.stack_pointer_increment,
            },
        },
        M::Popfd | M::Popf => Op::Pop {
            dst: None,
            store: None,
            delta: instruction.stack_pointer_increment,
        },
        M::Popad => Op::PopAll {
            delta: instruction.stack_pointer_increment,
        },
        M::Leave if instruction.code == iced_x86::Code::Leaved => Op::Leave,
        M::Ret => Op::Ret {
            pop: match first {
                Some(OperandKind::Immediate { value, .. }) => value as u16,
                _ => 0,
            },
        },
        _ => return None,
    })
}

fn is_cmov(mnemonic: Mnemonic) -> bool {
    use Mnemonic as M;
    matches!(
        mnemonic,
        M::Cmova
            | M::Cmovae
            | M::Cmovb
            | M::Cmovbe
            | M::Cmove
            | M::Cmovg
            | M::Cmovge
            | M::Cmovl
            | M::Cmovle
            | M::Cmovne
            | M::Cmovno
            | M::Cmovnp
            | M::Cmovns
            | M::Cmovo
            | M::Cmovp
            | M::Cmovs
    )
}

fn is_setcc(mnemonic: Mnemonic) -> bool {
    use Mnemonic as M;
    matches!(
        mnemonic,
        M::Seta
            | M::Setae
            | M::Setb
            | M::Setbe
            | M::Sete
            | M::Setg
            | M::Setge
            | M::Setl
            | M::Setle
            | M::Setne
            | M::Setno
            | M::Setnp
            | M::Setns
            | M::Seto
            | M::Setp
            | M::Sets
    )
}

/// The most memory operands of one operation, those of `pushad` and `popad`.
pub(crate) const MEMORY_OPERANDS: usize = 8;

/// Calls `f` with every memory operand that `op` reads or writes, the stack
/// accesses of pushes and pops included, with the state before it.
pub(crate) fn memory_operands(op: &Op, mut f: impl FnMut(Mem)) {
    let src = |src: Src, f: &mut dyn FnMut(Mem)| {
        if let Src::Load(mem) = src {
            f(mem);
        }
    };
    match *op {
        Op::Generic { load, store, .. } => {
            load.into_iter().chain(store).for_each(&mut f);
        }
        Op::Move { src: s, .. }
        | Op::Binary { src: s, .. }
        | Op::Extend { src: s, .. }
        | Op::CondMove { src: s, .. }
        | Op::Shift { count: s, .. } => src(s, &mut f),
        Op::Store { mem, src: s } => {
            src(s, &mut f);
            f(mem);
        }
        Op::XchgMem { mem, .. } => f(mem),
        Op::Push { delta, src: s } => {
            if let Some(s) = s {
                src(s, &mut f);
            }
            f(Mem::stack(delta, delta.unsigned_abs().min(4) as u8));
        }
        Op::PushAll { delta } => {
            let size = (delta.unsigned_abs() / 8).min(4) as u8;
            for at in 1..=8 {
                f(Mem::stack(-at * i32::from(size), size));
            }
        }
        Op::Pop { store, delta, .. } => {
            f(Mem::stack(0, delta.unsigned_abs().min(4) as u8));
            if let Some(mem) = store {
                // The address of a pop into memory uses ESP after the pop.
                f(Mem {
                    disp: if mem.base == ESP {
                        mem.disp.wrapping_add(delta as u32)
                    } else {
                        mem.disp
                    },
                    ..mem
                });
            }
        }
        Op::PopAll { delta } => {
            let size = (delta.unsigned_abs() / 8).min(4) as u8;
            for at in 0..8 {
                f(Mem::stack(at * i32::from(size), size));
            }
        }
        Op::Leave => f(Mem {
            base: EBP,
            ..Mem::stack(0, 4)
        }),
        Op::Unary { .. }
        | Op::Lea { .. }
        | Op::SetCond { .. }
        | Op::Xchg { .. }
        | Op::Cdq
        | Op::Call { .. }
        | Op::Ret { .. } => {}
    }
}
