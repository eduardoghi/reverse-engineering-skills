//! Micro-operations and their transfer over the state.
//!
//! Each instruction is decoded once and lowered to one [`Op`]. An instruction
//! that no specific operation models becomes [`Op::Generic`], built from the
//! register and memory accesses that the decoder reports, which is always
//! sound and only less precise.
//!
//! Rules that the operations follow.
//!
//! - The result of a transfer depends on the hypotheses of every operand it
//!   reads, so its set is their union. A result that does not depend on its
//!   operands (`xor r, r`, an immediate) has none of its own.
//! - Every operation not modeled exactly whose operand may be a frame address
//!   gives `TopF`, never `Bits` nor `Top`.
//! - A load from a stack position of the keys gives the value of the
//!   position. A load through an address that may be in the frame without
//!   being a known position gives `TopF`, or `Origin(site, Load, true)` when
//!   the address is one `Origin` plus a displacement. A load from elsewhere,
//!   `fs:` and `gs:` included, gives `Origin(site, Load, escaped)`. Both
//!   origins have the hypotheses of the address and of the escape bit. A read
//!   of a register outside the general registers (XMM, MMX, x87, segment,
//!   control) gives `TopF`.
//! - A write to a known position replaces it when it covers it, and makes it
//!   unknown when it overlaps it. A write through an address that may be in
//!   the frame without being known, or whose extent is not fixed (a repeated
//!   string instruction, a bit instruction with its offset in a register),
//!   makes every position unknown. A write through an address that is not in
//!   the frame changes no local position while the escape is off, keeps the
//!   incoming arguments under H-NOALIAS, and makes every position unknown
//!   once the escape is on. `fs:` and `gs:` never
//!   touch the stack. A possible frame address written anywhere but a known
//!   local position turns the escape on.
//! - A push of a segment register into 32 bits gives `TopF`, since current
//!   processors write only the low 16 and the rest is what the stack held.
//! - When ESP rises from `Entry(ESP, a)` to `Entry(ESP, b)`, the positions in
//!   `[a, b)` become unknown. When ESP is not a known frame address, every
//!   position is unknown.
//! - A shortcut that keeps or fixes a value because of what an operand holds
//!   (a shift by zero) still unites the hypotheses of that operand.
//! - A conditional write joins the old value with the new one.
//! - A partial write keeps the knowledge of the bits it does not write. An
//!   implicit write of 8 or 16 bits, whose exact register the access mask
//!   does not tell, forgets the low 16 bits.
//! - A position that becomes unknown keeps its hypotheses, and takes those
//!   of the operands that made it unknown, so every transfer is monotone
//!   with the hypotheses compared as sets.

use iced_x86::{FlowControl, Mnemonic, OpAccess, Register};

use super::domain::{
    self, Arena, EAX, EBP, ECX, EDX, ESP, GPRS, Gpr, Kind, OriginKind, Part, Sets, ShiftOp, Value,
    known_bits,
};
use super::effects::{CallFlow, CallSummary, StackDelta, UNKNOWN_CALL};
use super::hypotheses::{Hypothesis, HypothesisSet};
use super::state::{Keys, State, overwritten, search_work, spend};
use crate::locate::Exhaustion;
use crate::x86::{CodeSize, Instruction, MemoryOperand, OperandKind, Prefixes};

/// Address part without a register.
pub(crate) const NO_REG: u8 = 0xff;
/// Base of an address the operation cannot describe, which may be anywhere.
const UNKNOWN_BASE: u8 = 0xfe;
/// Summary index of a call that the flow holds no reference for.
pub(crate) const NO_SUMMARY: u32 = u32::MAX;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct View {
    pub reg: Gpr,
    pub part: Part,
}

/// A memory operand. `size` is the number of bytes, zero when the extent is
/// not fixed. `bit` is the register that moves the access away from the
/// address, above or below it, by a signed bit offset ([`bit_offset`]).
/// `segment` is an `fs:` or `gs:` access, which never addresses the stack.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Mem {
    pub base: u8,
    pub index: u8,
    pub scale: u8,
    pub size: u8,
    pub bit: u8,
    pub segment: bool,
    pub disp: u32,
}

impl Mem {
    const UNKNOWN: Mem = Mem {
        base: UNKNOWN_BASE,
        index: NO_REG,
        scale: 1,
        size: 0,
        bit: NO_REG,
        segment: false,
        disp: 0,
    };

    /// The dword at ESP plus `disp`.
    fn stack(disp: i32, size: u8) -> Mem {
        Mem {
            base: ESP,
            index: NO_REG,
            scale: 1,
            size,
            bit: NO_REG,
            segment: false,
            disp: disp as u32,
        }
    }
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
    /// so a written value may be a frame address. `incomplete` when the
    /// decoder could not list every access, or the instruction gives the
    /// control to other code, which destroys every register and position.
    /// `load` is the memory it reads and `store` the memory it writes, with a
    /// value it does not model.
    Generic {
        reads: u8,
        writes: u8,
        partial: u8,
        conditional: u8,
        untracked: bool,
        incomplete: bool,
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

/// What a transfer reads besides the state.
pub(crate) struct Cx<'a> {
    pub summaries: &'a [CallSummary],
    pub keys: &'a Keys,
    pub arena: Arena<'a>,
    /// Receives, before each step on the positions runs, the work it may do, one unit per
    /// key or listed position that it reads, compares, copies or moves. A refusal stops the
    /// transfer with the state partly changed, which only an analysis that stops with it
    /// sees. The weight of the operation covers the rest.
    pub pay: &'a mut dyn FnMut(u64) -> Result<(), Exhaustion>,
    /// The ranks of the offsets among the keys, when the fixed point built them.
    pub ranks: Option<&'a Ranks>,
}

/// Most offsets between the first key and the last one for which a flow builds the table of
/// its [`Ranks`], one byte each, the bytes of the memory ceiling of every flow.
pub(crate) const RANK_SPAN: usize = 4096;

/// Most offsets for which the table is built before any search.
pub(crate) const EAGER_SPAN: usize = 1024;

/// The number of local keys and, once built, how many keys lie below each offset from the
/// first key to the last, so that finding where an offset falls among the keys reads one byte
/// instead of searching them. The table is built only once the searches it would have spared
/// cost what it costs ([`Ranks::wants_table`]), so it never costs more than they did.
pub(crate) struct Ranks {
    locals: usize,
    first: i64,
    below: Vec<u8>,
    /// Searches of the keys made without the table.
    searched: std::cell::Cell<u64>,
}

impl Ranks {
    /// The offsets from the first key of `keys` to the last one, when there are keys.
    fn span(keys: &Keys) -> Option<usize> {
        let (&first, &last) = (keys.first()?, keys.last()?);
        Some((i64::from(last) - i64::from(first)) as usize + 1)
    }

    /// The ranks of `keys` without a table, when there are keys, by a search of the local keys,
    /// [`search_work`] of the keys.
    pub(crate) fn of(keys: &Keys) -> Option<Ranks> {
        let first = i64::from(*keys.first()?);
        let locals = keys.partition_point(|&key| {
            spend(1);
            key < 0
        });
        Some(Ranks {
            locals,
            first,
            below: Vec::new(),
            searched: std::cell::Cell::new(0),
        })
    }

    /// Work of the table of `keys`, one unit per offset of the span and per key, none when it
    /// spans more than [`RANK_SPAN`] offsets and is never built.
    pub(crate) fn table_work(keys: &Keys) -> u64 {
        Self::span(keys)
            .filter(|&span| span <= RANK_SPAN)
            .map_or(0, |span| (span + keys.len()) as u64)
    }

    /// Whether the table is still to build and the searches made without it cost, at
    /// [`search_work`] of the keys each and the one unit of a lookup in the table less, at
    /// least the [`Ranks::table_work`] of building it, and `room` bytes hold it.
    pub(crate) fn wants_table(&self, keys: &Keys, room: u64) -> bool {
        let work = Self::table_work(keys);
        let spared = self.searched.get() * search_work(keys.len()).saturating_sub(1);
        let bytes = work.saturating_sub(keys.len() as u64);
        self.below.is_empty()
            && work > 0
            && (bytes <= EAGER_SPAN as u64 || spared >= work)
            && bytes <= room
    }

    /// Builds the table by a walk that visits each offset of the span and each key once,
    /// [`Ranks::table_work`] units.
    pub(crate) fn build(&mut self, keys: &Keys) {
        let span = Self::span(keys).unwrap_or(0);
        self.below.reserve_exact(span);
        let mut next = 0;
        for offset in self.first..self.first + span as i64 {
            spend(1);
            while i64::from(keys[next]) < offset {
                spend(1);
                next += 1;
            }
            self.below.push(next as u8);
        }
    }

    /// Bytes of the table.
    pub(crate) fn bytes(&self) -> u64 {
        self.below.capacity() as u64
    }
}

/// The number of keys below `bound`, from the ranks when they give it, otherwise by a search
/// of the keys. At most [`below_work`] units.
pub(crate) fn below(keys: &Keys, ranks: Option<&Ranks>, bound: i64) -> usize {
    match ranks {
        Some(ranks) if bound == 0 => {
            spend(1);
            ranks.locals
        }
        Some(ranks) if !ranks.below.is_empty() => {
            spend(1);
            match bound - ranks.first {
                at if at <= 0 => 0,
                at => ranks
                    .below
                    .get(at as usize)
                    .map_or(keys.len(), |&count| usize::from(count)),
            }
        }
        _ => {
            if let Some(ranks) = ranks {
                ranks.searched.set(ranks.searched.get() + 1);
            }
            keys.partition_point(|&key| {
                spend(1);
                i64::from(key) < bound
            })
        }
    }
}

/// Work of one [`below`] of `bound`.
fn below_work(keys: &Keys, ranks: Option<&Ranks>, bound: i64) -> u64 {
    match ranks {
        Some(ranks) if bound == 0 || !ranks.below.is_empty() => 1,
        _ => search_work(keys.len()),
    }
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

/// The memory operand of a 32-bit address, `Mem::UNKNOWN` for an address the
/// operation cannot follow (16-bit addressing, a register outside the
/// general ones).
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
    let part = |register: Register| match register {
        Register::None => Some(NO_REG),
        register if register.size() == 4 => gpr(register),
        _ => None,
    };
    let (Some(base), Some(index), CodeSize::Code32) = (part(base), part(index), address_size)
    else {
        return Mem::UNKNOWN;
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
        segment: matches!(segment, Register::FS | Register::GS),
        disp,
    }
}

fn mem_operand(memory: MemoryOperand, repeated: bool) -> Mem {
    mem_of(
        memory.segment,
        memory.base,
        memory.index,
        memory.scale,
        memory.displacement,
        memory.size.size(),
        memory.address_size,
        repeated,
    )
}

/// Whether a repeat prefix makes the extent of the memory accesses depend
/// on ECX.
fn repeated(instruction: &Instruction) -> bool {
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

fn dst(kind: OperandKind) -> Option<View> {
    match kind {
        OperandKind::Register(register) => view(register),
        _ => None,
    }
}

fn reads(access: OpAccess) -> bool {
    matches!(
        access,
        OpAccess::Read | OpAccess::CondRead | OpAccess::ReadWrite | OpAccess::ReadCondWrite
    )
}

fn writes(access: OpAccess) -> bool {
    matches!(
        access,
        OpAccess::Write | OpAccess::CondWrite | OpAccess::ReadWrite | OpAccess::ReadCondWrite
    )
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
/// `fnstcw` are left out, as the known limit of the README tells.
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

fn generic(instruction: &Instruction) -> Op {
    let access = &instruction.access;
    let repeated = repeated(instruction);
    let bit = bit_offset(instruction);
    let mut load = None;
    let mut store = None;
    let mut more_loads = false;
    let mut more_stores = false;
    let mut add = |mem: Mem, access: OpAccess| {
        if reads(access) {
            match load {
                None => load = Some(mem),
                Some(_) => more_loads = true,
            }
        }
        if writes(access) {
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
    Op::Generic {
        reads: access.read_gpr.0 as u8,
        writes: writes & full,
        partial: writes & !full,
        conditional: access.conditional_write_gpr.0 as u8 | kept,
        untracked: more_loads || other_read || reads_unlisted_state(instruction.mnemonic),
        incomplete: !instruction.lists_its_changes(),
        load,
        store,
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

fn union_of(state: &State, regs: u8) -> HypothesisSet {
    (0..GPRS as u8)
        .filter(|reg| regs & (1 << reg) != 0)
        .fold(HypothesisSet::EMPTY, |set, reg| {
            set.union(state.reg(reg).hypotheses())
        })
}

/// Where a memory operand points.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Place {
    /// `Entry(ESP, offset)`.
    Frame(i32),
    /// Possibly in the frame, at an offset the analysis does not know.
    AnyFrame,
    /// Not in the frame.
    Other,
    /// `fs:` or `gs:`.
    Segment,
}

/// Where `mem` points in `state`, with the hypotheses of its address.
pub(crate) fn place(state: &State, mem: Mem, sets: &Sets) -> (Place, HypothesisSet) {
    if mem.segment {
        return (Place::Segment, HypothesisSet::EMPTY);
    }
    if mem.base == UNKNOWN_BASE {
        return (Place::AnyFrame, HypothesisSet::EMPTY);
    }
    let operand = |reg: u8| match reg {
        NO_REG => Value::constant(0),
        reg => state.reg(reg),
    };
    let (base, index) = (operand(mem.base), operand(mem.index));
    let bit = operand(mem.bit);
    let scaled = match mem.scale {
        2 => domain::shift(ShiftOp::Shl, domain::flat(index, sets), 1),
        4 => domain::shift(ShiftOp::Shl, domain::flat(index, sets), 2),
        8 => domain::shift(ShiftOp::Shl, domain::flat(index, sets), 3),
        _ => domain::flat(index, sets),
    };
    let sum = domain::add(
        domain::add(domain::flat(base, sets), scaled),
        Kind::Const(mem.disp),
    );
    let hypotheses = base
        .hypotheses()
        .union(index.hypotheses())
        .union(bit.hypotheses());
    let place = match sum {
        // The bit offset moves the access to an offset the analysis does not
        // know, as an index that may be a frame address does.
        kind if mem.bit != NO_REG && (domain::is_frame(kind) || bit.may_be_frame()) => {
            Place::AnyFrame
        }
        Kind::Entry { reg: ESP, delta } => Place::Frame(delta),
        kind if domain::is_frame(kind) => Place::AnyFrame,
        _ => Place::Other,
    };
    (place, hypotheses)
}

/// Whether the address of `mem` is one `Origin` that may be a frame address, plus a
/// displacement, without an index or a bit offset in a register.
fn origin_base(state: &State, mem: Mem) -> bool {
    mem.index == NO_REG
        && mem.bit == NO_REG
        && usize::from(mem.base) < GPRS
        && matches!(state.reg(mem.base).kind(), Kind::Origin { frame: true, .. })
}

/// The value that `mem` holds in `state`, loaded by the instruction at
/// `site`.
fn load(state: &State, mem: Mem, site: u32, cx: &mut Cx<'_>) -> Result<Value, Exhaustion> {
    let sets = cx.arena.sets();
    let (place, hypotheses) = place(state, mem, sets);
    Ok(match place {
        Place::Frame(offset) => {
            let part = match mem.size {
                4 => Part::Full,
                2 => Part::Low16,
                1 => Part::Low8,
                _ => return Ok(Value::top_f(hypotheses)),
            };
            (cx.pay)(below_work(cx.keys, cx.ranks, i64::from(offset)))?;
            let index = below(cx.keys, cx.ranks, i64::from(offset));
            match cx.keys.get(index) {
                Some(&key) if key == offset => {
                    let value = state.slot_paid(index, cx.keys, &mut cx.pay)?;
                    let value = if part == Part::Full {
                        value
                    } else {
                        Value::new(
                            domain::read_part(domain::flat(value, sets), part),
                            value.hypotheses(),
                        )
                    };
                    value.assuming(hypotheses)
                }
                _ => Value::top_f(hypotheses),
            }
        }
        // The base is some value that one load or one call gave, which may be
        // a frame address. Below it are only the same origin without the mark,
        // whose load is this one at most, and above it only `TopF`, so naming
        // the load keeps the transfer monotone. A known position is below
        // `TopF` and not below an `Origin`, so no other base may do this.
        Place::AnyFrame if origin_base(state, mem) => Value::new(
            Kind::Origin {
                site,
                kind: OriginKind::Load,
                frame: true,
            },
            hypotheses.union(state.memory),
        ),
        // Any position, or a value the memory holds while the escape is off.
        Place::AnyFrame => {
            (cx.pay)(below_work(cx.keys, cx.ranks, 0))?;
            let split = below(cx.keys, cx.ranks, 0);
            let (_, slots) = state.read_range(cx.keys, split, 0..cx.keys.len(), &mut cx.pay)?;
            Value::top_f(hypotheses.union(state.memory).union(slots))
        }
        // While the escape is off the value is not a frame address, if the
        // hypotheses of the memory hold.
        Place::Other | Place::Segment => Value::new(
            Kind::Origin {
                site,
                kind: OriginKind::Load,
                frame: state.escaped,
            },
            hypotheses.union(state.memory),
        ),
    })
}

/// Writes `new` to `mem`. A strong write replaces a position it covers, a
/// weak one (a value the operation does not model) makes it unknown.
fn store(
    state: &mut State,
    mem: Mem,
    new: Value,
    strong: bool,
    cx: &mut Cx<'_>,
) -> Result<(), Exhaustion> {
    let sets = cx.arena.sets();
    let keys = cx.keys;
    let (place, hypotheses) = place(state, mem, sets);
    let frame = new.may_be_frame();
    // A value stored where no local position follows it escapes when it may
    // be a frame address, and the escape staying off depends on its
    // hypotheses and those of the address otherwise.
    let untracked = |state: &mut State| {
        state.escaped |= frame;
        state.memory = state.memory.union(new.hypotheses()).union(hypotheses);
    };
    match place {
        Place::Segment => untracked(state),
        Place::Frame(offset) if mem.size != 0 => {
            let size = i32::from(mem.size);
            // The write reaches the keys in `(offset - 4, offset + size)`.
            let (low, high) = (i64::from(offset) - 3, i64::from(offset) + i64::from(size));
            (cx.pay)(below_work(keys, cx.ranks, low) + below_work(keys, cx.ranks, high))?;
            let (low, high) = (below(keys, cx.ranks, low), below(keys, cx.ranks, high));
            let mut covered = false;
            state.rewrite(keys, low..high, &mut cx.pay, |index, old| {
                covered |= keys[index] == offset && mem.size <= 4;
                match (keys[index] == offset, mem.size, strong) {
                    (true, 4, true) => new.assuming(hypotheses),
                    (true, 1 | 2, true) => {
                        let part = if mem.size == 2 {
                            Part::Low16
                        } else {
                            Part::Low8
                        };
                        Value::new(
                            domain::write_part(
                                domain::flat(old, sets),
                                part,
                                domain::flat(new, sets),
                            ),
                            old.hypotheses().union(new.hypotheses()).union(hypotheses),
                        )
                    }
                    _ => overwritten(old, new, hypotheses, sets),
                }
            })?;
            // The write reaches any other position when the address is not
            // the one it seems.
            if !hypotheses.is_empty() {
                state.assume_all(keys, hypotheses, hypotheses, &mut cx.pay)?;
            }
            // A local position holds the value only if the address is the
            // one it seems. An incoming argument is reached by a pointer of
            // the caller. A value with hypotheses may be a frame address when
            // they are false, so the escape staying off then depends on those
            // of the address too.
            if !covered || offset >= 0 {
                untracked(state);
            } else if frame || !new.hypotheses().is_empty() {
                state.memory = state.memory.union(hypotheses);
            }
        }
        // The incoming arguments list `NoAlias` as when a pointer outside
        // the frame cannot reach them, so the result only rises with the
        // state.
        Place::Frame(_) | Place::AnyFrame => {
            smash(state, new, hypotheses, cx)?;
            untracked(state);
        }
        Place::Other => {
            let alias = hypotheses.with(Hypothesis::NoAlias);
            if state.escaped {
                smash(state, new, hypotheses, cx)?;
            } else {
                // No position changes unless the hypotheses that say so fail.
                state.assume_all(keys, hypotheses, alias, &mut cx.pay)?;
            }
            untracked(state);
        }
    }
    Ok(())
}

/// Every position unknown after `new` was written at an unknown place, the
/// incoming arguments under H-NOALIAS too.
fn smash(
    state: &mut State,
    new: Value,
    hypotheses: HypothesisSet,
    cx: &mut Cx<'_>,
) -> Result<(), Exhaustion> {
    let keys = cx.keys;
    let sets = cx.arena.sets();
    let alias = hypotheses.with(Hypothesis::NoAlias);
    (cx.pay)(below_work(keys, cx.ranks, 0))?;
    let split = below(keys, cx.ranks, 0);
    state.smash(keys, split, new, hypotheses, alias, sets, &mut cx.pay)
}

/// The value that `src` reads, zero-extended for a partial register.
fn read(state: &State, src: Src, site: u32, cx: &mut Cx<'_>) -> Result<Value, Exhaustion> {
    match src {
        Src::Reg(view) => Ok(read_view(state, view, cx)),
        Src::Imm(value) => Ok(Value::constant(value)),
        Src::Load(mem) => load(state, mem, site, cx),
        Src::Unknown => Ok(Value::top_f(HypothesisSet::EMPTY)),
    }
}

/// Writes `new` into the view `dst`. A partial write also depends on the
/// bits it keeps.
fn write(state: &mut State, dst: View, new: Value, sets: &Sets) {
    let old = state.reg(dst.reg);
    let value = if dst.part == Part::Full {
        new
    } else {
        Value::new(
            domain::write_part(domain::flat(old, sets), dst.part, domain::flat(new, sets)),
            old.hypotheses().union(new.hypotheses()),
        )
    };
    state.regs[usize::from(dst.reg)] = value;
}

fn read_view(state: &State, View { reg, part }: View, cx: &Cx<'_>) -> Value {
    let value = state.reg(reg);
    if part == Part::Full {
        value
    } else {
        Value::new(
            domain::read_part(domain::flat(value, cx.arena.sets()), part),
            value.hypotheses(),
        )
    }
}

/// The kind of `value` for the arithmetic.
fn flat(value: Value, cx: &Cx<'_>) -> Kind {
    domain::flat(value, cx.arena.sets())
}

/// Applies `op`, the instruction at RVA `site`, to a reached state.
pub(crate) fn apply(
    state: &mut State,
    op: &Op,
    site: u32,
    cx: &mut Cx<'_>,
) -> Result<(), Exhaustion> {
    let esp = state.reg(ESP);
    step(state, op, site, cx)?;
    prune(state, esp, cx)
}

fn step(state: &mut State, op: &Op, site: u32, cx: &mut Cx<'_>) -> Result<(), Exhaustion> {
    match *op {
        Op::Generic {
            reads,
            writes,
            partial,
            conditional,
            untracked,
            incomplete,
            load: loaded,
            store: stored,
        } => {
            if incomplete {
                let any = Value::top_f(union_of(state, 0xff));
                state.regs = [any; GPRS];
                state.forget_paid(cx.keys, any.hypotheses(), any.hypotheses(), &mut cx.pay)?;
                state.escaped = true;
                return Ok(());
            }
            let loaded = match loaded {
                Some(mem) => Some(load(state, mem, site, cx)?),
                None => None,
            };
            let mut hypotheses = union_of(state, reads);
            let mut frame = untracked
                || (0..GPRS as u8)
                    .filter(|reg| reads & (1 << reg) != 0)
                    .any(|reg| state.reg(reg).may_be_frame());
            if let Some(loaded) = loaded {
                hypotheses = hypotheses.union(loaded.hypotheses());
                frame |= loaded.may_be_frame();
            }
            let new = Value::any(frame, hypotheses);
            if let Some(mem) = stored {
                store(state, mem, new, false, cx)?;
            }
            let before = state.regs;
            for reg in 0..GPRS as u8 {
                let bit = 1 << reg;
                let old = before[usize::from(reg)];
                let value = if writes & bit != 0 {
                    new
                } else if partial & bit != 0 {
                    Value::new(
                        domain::write_part(flat(old, cx), Part::Low16, new.kind()),
                        old.hypotheses().union(hypotheses),
                    )
                } else {
                    continue;
                };
                let value = if conditional & bit != 0 {
                    domain::join(old, value, &mut cx.arena)
                } else {
                    value
                };
                state.regs[usize::from(reg)] = value;
            }
        }
        Op::Move { dst, src } => {
            let value = read(state, src, site, cx)?;
            write(state, dst, value, cx.arena.sets());
        }
        Op::Store { mem, src } => {
            let value = read(state, src, site, cx)?;
            store(state, mem, value, true, cx)?;
        }
        Op::Binary { op, dst, src } => binary(state, op, dst, src, site, cx)?,
        Op::Unary { op, dst } => {
            let a = read_view(state, dst, cx);
            let a_kind = flat(a, cx);
            let kind = match op {
                UnOp::Inc => domain::add(a_kind, Kind::Const(1)),
                UnOp::Dec => domain::sub(a_kind, Kind::Const(1)),
                UnOp::Neg => domain::neg(a_kind),
                UnOp::Not => domain::not(a_kind),
            };
            write(
                state,
                dst,
                Value::new(kind, a.hypotheses()),
                cx.arena.sets(),
            );
        }
        Op::Shift { op, dst, count } => shift(state, op, dst, count, site, cx)?,
        Op::Lea {
            dst,
            base,
            index,
            scale,
            disp,
        } => {
            let operand = |reg: u8| match reg {
                NO_REG => Value::constant(0),
                reg => state.reg(reg),
            };
            let (base, index) = (operand(base), operand(index));
            let scaled = match scale {
                2 => domain::shift(ShiftOp::Shl, flat(index, cx), 1),
                4 => domain::shift(ShiftOp::Shl, flat(index, cx), 2),
                8 => domain::shift(ShiftOp::Shl, flat(index, cx), 3),
                _ => flat(index, cx),
            };
            let sum = domain::add(domain::add(flat(base, cx), scaled), Kind::Const(disp));
            let hypotheses = base.hypotheses().union(index.hypotheses());
            state.regs[usize::from(dst)] = Value::new(sum, hypotheses);
        }
        Op::Extend {
            signed,
            width,
            dst,
            src,
        } => {
            let value = read(state, src, site, cx)?;
            let kind = if signed {
                domain::sign_extend(flat(value, cx), u32::from(width))
            } else {
                flat(value, cx)
            };
            write(
                state,
                dst,
                Value::new(kind, value.hypotheses()),
                cx.arena.sets(),
            );
        }
        Op::CondMove { dst, src } => {
            let old = state.reg(dst.reg);
            let value = read(state, src, site, cx)?;
            write(state, dst, value, cx.arena.sets());
            let new = state.reg(dst.reg);
            state.regs[usize::from(dst.reg)] = domain::join(old, new, &mut cx.arena);
        }
        Op::SetCond { dst } => {
            write(
                state,
                dst,
                Value::new(domain::bits(!1, 0), HypothesisSet::EMPTY),
                cx.arena.sets(),
            );
        }
        Op::Xchg { a, b } => {
            let (va, vb) = (read_view(state, a, cx), read_view(state, b, cx));
            write(state, a, vb, cx.arena.sets());
            write(state, b, va, cx.arena.sets());
        }
        Op::XchgMem { reg, mem } => {
            let loaded = load(state, mem, site, cx)?;
            let old = read_view(state, reg, cx);
            store(state, mem, old, true, cx)?;
            write(state, reg, loaded, cx.arena.sets());
        }
        Op::Cdq => {
            let eax = state.reg(EAX);
            let eax_kind = flat(eax, cx);
            let kind = match known_bits(eax_kind) {
                Some((mask, value)) if mask & 0x8000_0000 != 0 => {
                    Kind::Const(((value as i32) >> 31) as u32)
                }
                _ => domain::unknown(&[eax_kind]),
            };
            state.regs[usize::from(EDX)] = Value::new(kind, eax.hypotheses());
        }
        Op::Push { delta, src } => {
            let value = match src {
                Some(src) => read(state, src, site, cx)?,
                None => Value::top(HypothesisSet::EMPTY),
            };
            adjust_esp(state, delta);
            let size = delta.unsigned_abs().min(4) as u8;
            store(state, Mem::stack(0, size), value, true, cx)?;
        }
        Op::PushAll { delta } => {
            let size = (delta.unsigned_abs() / 8).min(4) as u8;
            let regs = state.regs;
            let mut offset = 0i32;
            for reg in [EAX, ECX, EDX, super::domain::EBX, ESP, EBP, 4, 5] {
                offset -= i32::from(size);
                let value = regs[usize::from(reg)];
                let value = if size == 4 {
                    value
                } else {
                    Value::new(
                        domain::read_part(flat(value, cx), Part::Low16),
                        value.hypotheses(),
                    )
                };
                store(state, Mem::stack(offset, size), value, true, cx)?;
            }
            adjust_esp(state, delta);
        }
        Op::Pop {
            dst,
            store: to,
            delta,
        } => {
            let size = delta.unsigned_abs().min(4) as u8;
            let loaded = load(state, Mem::stack(0, size), site, cx)?;
            adjust_esp(state, delta);
            if let Some(dst) = dst {
                write(state, dst, loaded, cx.arena.sets());
            }
            if let Some(mem) = to {
                store(state, mem, loaded, true, cx)?;
            }
        }
        Op::PopAll { delta } => {
            let size = (delta.unsigned_abs() / 8).min(4) as u8;
            let mut values = [Value::BOT; GPRS];
            let order = [5u8, 4, EBP, ESP, super::domain::EBX, EDX, ECX, EAX];
            for (at, reg) in order.into_iter().enumerate() {
                let mem = Mem::stack(at as i32 * i32::from(size), size);
                values[usize::from(reg)] = load(state, mem, site, cx)?;
            }
            for reg in (0..GPRS as u8).filter(|&reg| reg != ESP) {
                let value = values[usize::from(reg)];
                if size == 4 {
                    state.regs[usize::from(reg)] = value;
                } else {
                    write(
                        state,
                        View {
                            reg,
                            part: Part::Low16,
                        },
                        value,
                        cx.arena.sets(),
                    );
                }
            }
            adjust_esp(state, delta);
        }
        Op::Leave => {
            state.regs[usize::from(ESP)] = state.reg(EBP);
            let loaded = load(state, Mem::stack(0, 4), site, cx)?;
            adjust_esp(state, 4);
            state.regs[usize::from(EBP)] = loaded;
        }
        Op::Call { summary } => {
            let summary = cx.summaries.get(summary as usize).unwrap_or(&UNKNOWN_CALL);
            let summary = *summary;
            call(state, &summary, site, cx)?;
        }
        Op::Ret { pop } => adjust_esp(state, 4 + i32::from(pop)),
    }
    Ok(())
}

fn adjust_esp(state: &mut State, delta: i32) {
    let esp = state.reg(ESP);
    state.regs[usize::from(ESP)] = Value::new(
        domain::add(esp.kind(), Kind::Const(delta as u32)),
        esp.hypotheses(),
    );
}

/// The positions after ESP went from `before` to its current value. Those
/// it left behind become unknown, those below it when it was not known
/// before, and all of them when it is not a known frame address.
fn prune(state: &mut State, before: Value, cx: &mut Cx<'_>) -> Result<(), Exhaustion> {
    if cx.keys.is_empty() || !state.reached() {
        return Ok(());
    }
    let (keys, ranks) = (cx.keys, cx.ranks);
    let below = |bound: i32| below(keys, ranks, i64::from(bound));
    let work = |bound: i32| below_work(keys, ranks, i64::from(bound));
    let dead = |_, old: Value| Value::top_f(old.hypotheses());
    match (before.kind(), state.reg(ESP).kind()) {
        (Kind::Entry { reg: ESP, delta: a }, Kind::Entry { reg: ESP, delta: b }) => {
            if b > a {
                (cx.pay)(work(a) + work(b))?;
                let (low, high) = (below(a), below(b));
                state.rewrite(keys, low..high, &mut cx.pay, dead)?;
            }
        }
        // From an unknown ESP every position below the new one is dead, as
        // after any rise to it, which keeps the transfer monotone.
        (_, Kind::Entry { reg: ESP, delta: b }) => {
            (cx.pay)(work(b))?;
            let high = below(b);
            state.rewrite(keys, 0..high, &mut cx.pay, dead)?;
        }
        (_, _) => {
            let esp = state.reg(ESP).hypotheses();
            state.forget_paid(keys, esp, esp, &mut cx.pay)?;
        }
    }
    Ok(())
}

fn binary(
    state: &mut State,
    op: BinOp,
    dst: View,
    src: Src,
    site: u32,
    cx: &mut Cx<'_>,
) -> Result<(), Exhaustion> {
    if src == Src::Reg(dst) {
        match op {
            // `sub r, r` and `xor r, r` give zero whatever `r` holds.
            BinOp::Sub | BinOp::Xor => {
                write(state, dst, Value::constant(0), cx.arena.sets());
                return Ok(());
            }
            // `and r, r` and `or r, r` keep `r`.
            BinOp::And | BinOp::Or => return Ok(()),
            BinOp::Add => {}
        }
    }
    let a = read_view(state, dst, cx);
    let b = read(state, src, site, cx)?;
    let (ka, kb) = (flat(a, cx), flat(b, cx));
    let kind = match op {
        BinOp::Add => domain::add(ka, kb),
        BinOp::Sub => domain::sub(ka, kb),
        BinOp::And => domain::and(ka, kb),
        BinOp::Or => domain::or(ka, kb),
        BinOp::Xor => domain::xor(ka, kb),
    };
    write(
        state,
        dst,
        Value::new(kind, a.hypotheses().union(b.hypotheses())),
        cx.arena.sets(),
    );
    Ok(())
}

fn shift(
    state: &mut State,
    op: ShiftOp,
    dst: View,
    count: Src,
    site: u32,
    cx: &mut Cx<'_>,
) -> Result<(), Exhaustion> {
    let a = read_view(state, dst, cx);
    let count_value = read(state, count, site, cx)?;
    let hypotheses = a.hypotheses().union(count_value.hypotheses());
    let amount = match flat(count_value, cx) {
        Kind::Const(value) => Some(value & 31),
        Kind::Bits { mask, value } if mask & 31 == 31 => Some(value & 31),
        _ => None,
    };
    let a_kind = flat(a, cx);
    let kind = match amount {
        // The value stays, and now depends on the count being zero.
        Some(0) => {
            let kept = state.reg(dst.reg);
            state.regs[usize::from(dst.reg)] = kept.assuming(count_value.hypotheses());
            return Ok(());
        }
        Some(amount) => {
            let operand = match (op, dst.part) {
                // An arithmetic shift of a field shifts its own sign in.
                (ShiftOp::Sar, Part::Low8 | Part::High8) => domain::sign_extend(a_kind, 8),
                (ShiftOp::Sar, Part::Low16) => domain::sign_extend(a_kind, 16),
                _ => a_kind,
            };
            domain::shift(op, operand, amount)
        }
        None => domain::unknown(&[a_kind, flat(count_value, cx)]),
    };
    write(state, dst, Value::new(kind, hypotheses), cx.arena.sets());
    Ok(())
}

/// The state after a call with `summary` at RVA `site`.
///
/// The callee receives EAX, ECX, EDX, the arguments it removes and whatever
/// escaped. A callee that removes an unknown amount removes the pushed
/// arguments up to the entry stack pointer, or, called with ESP at or above
/// it, any of the incoming arguments. Only a callee that removes some bytes
/// bounds by the convention what it reads. One that removes none, or an
/// unknown amount, may also read every position above ESP, the incoming
/// arguments included, since the caller removes its arguments. Under H-ABI
/// it reads there only what the function wrote, and a frame address that
/// the function wrote where no position follows it already made the frame
/// escape, so there the bytes no position covers do not count. When what
/// it receives may hold a frame address, the callee may keep it, return it
/// or store it, so the escape turns on, every position becomes unknown, the
/// results are `Origin(site, CallResult, true)` and the other destroyed
/// registers `TopF`. Otherwise, under H-ABI, the results are
/// `Origin(site, CallResult, false)` and the other destroyed registers `Top`,
/// and the positions above the arguments keep their values. A destroyed
/// register may also hold its old value, since the callee may write it on
/// some paths only, so EBX, ESI, EDI or EBP with a frame address, which the
/// callee does not receive in them, becomes `TopF`. The positions below
/// ESP (the frame of the callee and the return address) and the arguments it
/// removes become `TopF`, since the callee may leave its own frame addresses
/// there. For the same reason the escape turns on when the arguments it
/// removes may reach the incoming ones, or ESP is an unknown frame address.
///
/// A callee that works in the frame of its caller
/// (`CallSummary::caller_frame`) receives the frame address in EBP, against
/// the convention, so it counts as one that receives it in an argument.
pub(crate) fn call(
    state: &mut State,
    summary: &CallSummary,
    site: u32,
    cx: &mut Cx<'_>,
) -> Result<(), Exhaustion> {
    let (keys, ranks) = (cx.keys, cx.ranks);
    let below = |bound: i32| below(keys, ranks, i64::from(bound));
    let work = |bound: i32| below_work(keys, ranks, i64::from(bound));
    let esp = state.reg(ESP);
    let offset = match esp.kind() {
        Kind::Entry { reg: ESP, delta } => Some(delta),
        _ => None,
    };
    // The end of the arguments the callee removes, from the entry stack
    // pointer.
    let end = offset.map(|at| match summary.stack {
        StackDelta::CalleePops(bytes) => at.saturating_add(i32::from(bytes)),
        StackDelta::Unknown if at < 0 => 0,
        StackDelta::Unknown => i32::MAX,
    });
    // What the callee receives, and the hypotheses that say it holds no
    // frame address.
    // A byte of the arguments that no position covers may hold a frame
    // address the analysis does not see, the garbage below the entry or a
    // frame address that an earlier callee left.
    let mut given = state.escaped
        || summary.caller_frame
        || match (offset, end) {
            (Some(at), Some(end)) => !covered(keys, ranks, at, end, &mut cx.pay)?,
            _ => esp.may_be_frame(),
        };
    // The end of what the callee may read, bounded only by a count it
    // removes, which holds if that count is the real one (README).
    let reach = match summary.stack {
        StackDelta::CalleePops(bytes) if bytes > 0 => end,
        _ => end.map(|_| i32::MAX),
    };
    // Where the arguments are depends on ESP, and which ones the callee reads
    // on the count it removes. With a count of zero that is false, it reads
    // dwords that no position covers.
    let count = match summary.stack {
        StackDelta::CalleePops(_) => summary.stack_hypotheses,
        StackDelta::Unknown => HypothesisSet::EMPTY,
    };
    let mut received = state.memory.union(esp.hypotheses()).union(count);
    for reg in [EAX, ECX, EDX] {
        let value = state.reg(reg);
        given |= value.may_be_frame();
        received = received.union(value.hypotheses());
    }
    let passed = match (offset, reach) {
        (Some(at), Some(reach)) => {
            (cx.pay)(work(at) + work(reach))?;
            let first = below(at);
            first..below(reach).max(first)
        }
        _ => 0..keys.len(),
    };
    (cx.pay)(work(0))?;
    let split = below(0);
    let (frame, hypotheses) = state.read_range(keys, split, passed, &mut cx.pay)?;
    given |= frame;
    received = received.union(hypotheses);
    let abi = received.with(Hypothesis::AbiAssumed);
    let destroyed = (summary.clobbers.0 | summary.result.0) as u8;
    let results = summary.result.0 as u8;
    let before = state.regs;
    for reg in (0..GPRS as u8).filter(|&reg| reg != ESP) {
        let kept = summary
            .preserved
            .iter()
            .filter(|(preserved, _)| *preserved == reg)
            .fold(None, |set: Option<HypothesisSet>, (_, preservation)| {
                Some(set.unwrap_or_default().union(preservation.hypotheses()))
            });
        state.regs[usize::from(reg)] = match kept {
            Some(hypotheses) if destroyed & (1 << reg) == 0 => {
                before[usize::from(reg)].assuming(hypotheses)
            }
            _ if results & (1 << reg) != 0 => Value::new(
                Kind::Origin {
                    site,
                    kind: OriginKind::CallResult,
                    frame: given,
                },
                abi,
            ),
            _ => {
                let old = before[usize::from(reg)];
                Value::any(given || old.may_be_frame(), abi.union(old.hypotheses()))
            }
        };
    }
    state.regs[usize::from(ESP)] = match summary.stack {
        StackDelta::CalleePops(bytes) => Value::new(
            domain::add(esp.kind(), Kind::Const(u32::from(bytes))),
            esp.hypotheses().union(summary.stack_hypotheses),
        ),
        StackDelta::Unknown => Value::top_f(HypothesisSet::EMPTY),
    };
    let reaches_args = match end {
        Some(end) => end > 0,
        None => esp.may_be_frame(),
    };
    let stack = esp.hypotheses().union(summary.stack_hypotheses).union(abi);
    let alias = stack.with(Hypothesis::NoAlias);
    if given {
        state.forget_paid(keys, stack, alias, &mut cx.pay)?;
        state.escaped = true;
        state.memory = state.memory.union(abi);
    } else if let (Some(_), Some(end)) = (offset, end) {
        // The positions above the arguments stay under the hypotheses, those
        // below their end become any value.
        state.assume_all(keys, stack, alias, &mut cx.pay)?;
        (cx.pay)(work(end))?;
        let dead = 0..below(end);
        state.rewrite(keys, dead, &mut cx.pay, |_, old| {
            Value::top_f(old.hypotheses())
        })?;
        state.escaped |= reaches_args;
        state.memory = state.memory.union(abi);
    } else {
        state.forget_paid(keys, stack, alias, &mut cx.pay)?;
        state.escaped |= reaches_args;
        state.memory = state.memory.union(abi);
    }
    // The values after a call that may not return hold for the executions
    // where it returns, so only the reach of the point depends on it.
    if summary.flow != CallFlow::Returns {
        state.needs_return = true;
    }
    Ok(())
}

/// Whether the positions of `keys`, four bytes each, cover every byte of
/// `[start, end)`. A key that ends at or before `start` covers none, so the
/// walk starts after them and stops at the first key at or after `end`.
/// Paid before each step, two lookups of the keys ([`below`]) and then one
/// unit per key in between and one more, if there is one.
fn covered(
    keys: &Keys,
    ranks: Option<&Ranks>,
    start: i32,
    end: i32,
    pay: &mut impl FnMut(u64) -> Result<(), Exhaustion>,
) -> Result<bool, Exhaustion> {
    let (first, last) = (i64::from(start) - 3, i64::from(end));
    pay(below_work(keys, ranks, first) + below_work(keys, ranks, last))?;
    let (first, last) = (below(keys, ranks, first), below(keys, ranks, last));
    pay(((last + 1).min(keys.len()).saturating_sub(first)) as u64)?;
    let mut next = i64::from(start);
    for &key in &keys[first..] {
        spend(1);
        let key = i64::from(key);
        if next >= i64::from(end) {
            break;
        }
        if key > next {
            return Ok(false);
        }
        next = next.max(key + 4);
    }
    Ok(next >= i64::from(end))
}

/// A copy of `entry` to apply operations to, paid before it runs, one unit per listed
/// position.
pub(crate) fn start(entry: &State, cx: &mut Cx<'_>) -> Result<State, Exhaustion> {
    (cx.pay)(entry.listed() as u64)?;
    spend(entry.listed() as u64);
    Ok(entry.clone())
}

/// Whether `value` is an exact stack position that two points can compare.
pub(crate) fn known_esp(value: Value) -> Option<Kind> {
    value.is_atom().then(|| value.kind())
}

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

/// [`apply`] in the arena of the tests, with the positions `keys`.
#[cfg(test)]
pub(crate) fn apply_test(
    state: &mut State,
    op: &Op,
    site: u32,
    summaries: &[CallSummary],
    keys: &Keys,
) {
    domain::with_test_sets(|sets| {
        let mut cx = Cx {
            summaries,
            keys,
            arena: Arena::Building(sets),
            pay: &mut |_| Ok(()),
            ranks: None,
        };
        let _ = apply(state, op, site, &mut cx);
    });
}
