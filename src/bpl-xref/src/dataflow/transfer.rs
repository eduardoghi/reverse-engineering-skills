//! Micro-operations and their transfer over the register state.
//!
//! Each instruction is decoded once and lowered to one [`Op`] of at most 16
//! bytes. An instruction that no specific operation models becomes
//! [`Op::Generic`], built from the register and memory accesses that the
//! decoder reports, which is always sound and only less precise.
//!
//! Rules that the operations follow.
//!
//! - The result of a transfer depends on the hypotheses of every operand it
//!   reads, so its set is their union. A result that does not depend on its
//!   operands (`xor r, r`, an immediate) has none of its own.
//! - Every operation not modeled exactly whose operand may be a frame address
//!   gives `TopF`, never `Bits` nor `Top`.
//! - Every load from memory gives `TopF`, since memory may hold a frame
//!   address (a pushed and popped `esp`, a stored `lea`). So does every read
//!   of a register outside the general registers (XMM, MMX, x87, segment,
//!   control), which the domain does not follow.
//! - A shortcut that keeps or fixes a value because of what an operand holds
//!   (a shift by zero) still unites the hypotheses of that operand.
//! - A conditional write joins the old value with the new one.
//! - A partial write keeps the knowledge of the bits it does not write. An
//!   implicit write of 8 or 16 bits, whose exact register the access mask
//!   does not tell, forgets the low 16 bits.

use iced_x86::{FlowControl, Mnemonic, OpAccess, Register};

use super::domain::{self, EAX, EBP, EDX, ESP, GPRS, Gpr, Kind, Part, ShiftOp, Value, known_bits};
use super::effects::{CallFlow, CallSummary, StackDelta, UNKNOWN_CALL};
use super::hypotheses::HypothesisSet;
use super::state::State;
use crate::x86::{Instruction, OperandKind};

/// Lea operand without a register.
const NO_REG: u8 = 0xff;
/// Summary index of a call that the flow holds no reference for.
pub(crate) const NO_SUMMARY: u32 = u32::MAX;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct View {
    pub reg: Gpr,
    pub part: Part,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Src {
    Reg(View),
    Imm(u32),
    /// A memory read, with the registers of its address.
    Load {
        regs: u8,
    },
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
    /// writes that may not happen. `untracked` when the instruction reads
    /// memory or a register outside the general registers, so a written
    /// value may be a frame address. `incomplete` when the decoder could not
    /// list every access, which destroys every register.
    Generic {
        reads: u8,
        writes: u8,
        partial: u8,
        conditional: u8,
        untracked: bool,
        incomplete: bool,
    },
    Move {
        dst: View,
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
    Cdq,
    Push {
        delta: i32,
    },
    Pop {
        dst: Option<View>,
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

fn reg_bit(register: Register) -> u8 {
    gpr(register).map_or(0, |reg| 1 << reg)
}

fn src(kind: OperandKind) -> Option<Src> {
    match kind {
        OperandKind::Register(register) => view(register).map(Src::Reg),
        OperandKind::Immediate { value, .. } => Some(Src::Imm(value)),
        OperandKind::Memory(memory) => Some(Src::Load {
            regs: reg_bit(memory.base) | reg_bit(memory.index),
        }),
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

fn generic(instruction: &Instruction) -> Op {
    let access = &instruction.access;
    let explicit_load = instruction
        .operands()
        .iter()
        .any(|operand| matches!(operand.kind, OperandKind::Memory(_)) && reads(operand.access));
    let implicit_load = access
        .implicit_memory()
        .iter()
        .any(|memory| reads(memory.access));
    let other_read = access.other().iter().any(|other| reads(other.access))
        || access.read_segments.0 != 0
        || instruction.operands().iter().any(|operand| {
            matches!(operand.kind, OperandKind::Register(register) if gpr(register).is_none())
                && reads(operand.access)
        });
    let writes = access.write_gpr.0 as u8;
    let full = access.write_gpr32.0 as u8;
    Op::Generic {
        reads: access.read_gpr.0 as u8,
        writes: writes & full,
        partial: writes & !full,
        conditional: access.conditional_write_gpr.0 as u8,
        untracked: explicit_load || implicit_load || other_read,
        incomplete: !access.is_complete(),
    }
}

fn specific(instruction: &Instruction) -> Option<Op> {
    use Mnemonic as M;
    let operands = instruction.operands();
    let first = operands.first().map(|operand| operand.kind);
    let second = operands.get(1).map(|operand| operand.kind);
    let two = operands.len() == 2;
    Some(match instruction.mnemonic {
        M::Mov if two => Op::Move {
            dst: dst(first?)?,
            src: src(second?)?,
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
            src: src(second?)?,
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
            count: src(second?)?,
        },
        M::Lea if two => {
            let dst = dst(first?)?;
            let OperandKind::Memory(memory) = second? else {
                return None;
            };
            if dst.part != Part::Full || memory.address_size != iced_x86::CodeSize::Code32 {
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
                src: src(second?)?,
            }
        }
        mnemonic if two && is_cmov(mnemonic) => Op::CondMove {
            dst: dst(first?)?,
            src: src(second?)?,
        },
        mnemonic if operands.len() == 1 && is_setcc(mnemonic) => Op::SetCond { dst: dst(first?)? },
        M::Xchg if two => match (dst(first?), dst(second?)) {
            (Some(a), Some(b)) => Op::Xchg { a, b },
            (Some(reg), None) => Op::Move {
                dst: reg,
                src: src(second?)?,
            },
            (None, Some(reg)) => Op::Move {
                dst: reg,
                src: src(first?)?,
            },
            (None, None) => return None,
        },
        M::Cdq => Op::Cdq,
        M::Push | M::Pushad | M::Pushfd | M::Pushf | M::Pusha => Op::Push {
            delta: instruction.stack_pointer_increment,
        },
        M::Pop if operands.len() == 1 => Op::Pop {
            dst: dst(first?),
            delta: instruction.stack_pointer_increment,
        },
        M::Popfd | M::Popf => Op::Pop {
            dst: None,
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

/// The value that `src` reads, zero-extended for a partial register.
fn read(state: &State, src: Src) -> Value {
    match src {
        Src::Reg(View { reg, part }) => {
            let value = state.reg(reg);
            Value::new(domain::read_part(value.kind(), part), value.hypotheses())
        }
        Src::Imm(value) => Value::constant(value),
        Src::Load { regs } => Value::top_f(union_of(state, regs)),
    }
}

/// Writes `new` into the view `dst`. A partial write also depends on the
/// bits it keeps.
fn write(state: &mut State, dst: View, new: Value) {
    let old = state.reg(dst.reg);
    let value = if dst.part == Part::Full {
        new
    } else {
        Value::new(
            domain::write_part(old.kind(), dst.part, new.kind()),
            old.hypotheses().union(new.hypotheses()),
        )
    };
    state.regs[usize::from(dst.reg)] = value;
}

fn read_view(state: &State, view: View) -> Value {
    read(state, Src::Reg(view))
}

/// Applies `op` to a reached state. `summaries` holds the call summaries
/// of the flow.
pub(crate) fn apply(state: &mut State, op: &Op, summaries: &[CallSummary]) {
    match *op {
        Op::Generic {
            reads,
            writes,
            partial,
            conditional,
            untracked,
            incomplete,
        } => generic_apply(
            state,
            reads,
            writes,
            partial,
            conditional,
            untracked,
            incomplete,
        ),
        Op::Move { dst, src } => {
            let value = read(state, src);
            write(state, dst, value);
        }
        Op::Binary { op, dst, src } => binary(state, op, dst, src),
        Op::Unary { op, dst } => {
            let a = read_view(state, dst);
            let kind = match op {
                UnOp::Inc => domain::add(a.kind(), Kind::Const(1)),
                UnOp::Dec => domain::sub(a.kind(), Kind::Const(1)),
                UnOp::Neg => domain::neg(a.kind()),
                UnOp::Not => domain::not(a.kind()),
            };
            write(state, dst, Value::new(kind, a.hypotheses()));
        }
        Op::Shift { op, dst, count } => shift(state, op, dst, count),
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
                2 => domain::shift(ShiftOp::Shl, index.kind(), 1),
                4 => domain::shift(ShiftOp::Shl, index.kind(), 2),
                8 => domain::shift(ShiftOp::Shl, index.kind(), 3),
                _ => index.kind(),
            };
            let sum = domain::add(domain::add(base.kind(), scaled), Kind::Const(disp));
            let hypotheses = base.hypotheses().union(index.hypotheses());
            state.regs[usize::from(dst)] = Value::new(sum, hypotheses);
        }
        Op::Extend {
            signed,
            width,
            dst,
            src,
        } => {
            let value = read(state, src);
            let kind = if signed {
                domain::sign_extend(value.kind(), u32::from(width))
            } else {
                value.kind()
            };
            write(state, dst, Value::new(kind, value.hypotheses()));
        }
        Op::CondMove { dst, src } => {
            let old = state.reg(dst.reg);
            let value = read(state, src);
            write(state, dst, value);
            let new = state.reg(dst.reg);
            state.regs[usize::from(dst.reg)] = old.join(new);
        }
        Op::SetCond { dst } => {
            write(
                state,
                dst,
                Value::new(domain::bits(!1, 0), HypothesisSet::EMPTY),
            );
        }
        Op::Xchg { a, b } => {
            let (va, vb) = (read_view(state, a), read_view(state, b));
            write(state, a, vb);
            write(state, b, va);
        }
        Op::Cdq => {
            let eax = state.reg(EAX);
            let kind = match known_bits(eax.kind()) {
                Some((mask, value)) if mask & 0x8000_0000 != 0 => {
                    Kind::Const(((value as i32) >> 31) as u32)
                }
                _ => domain::unknown(&[eax.kind()]),
            };
            state.regs[usize::from(EDX)] = Value::new(kind, eax.hypotheses());
        }
        Op::Push { delta } => adjust_esp(state, delta),
        Op::Pop { dst, delta } => {
            let esp = state.reg(ESP);
            let loaded = Value::top_f(esp.hypotheses());
            adjust_esp(state, delta);
            if let Some(dst) = dst {
                write(state, dst, loaded);
            }
        }
        Op::PopAll { delta } => {
            let loaded = Value::top_f(state.reg(ESP).hypotheses());
            for reg in (0..GPRS as u8).filter(|&reg| reg != ESP) {
                state.regs[usize::from(reg)] = loaded;
            }
            adjust_esp(state, delta);
        }
        Op::Leave => {
            let ebp = state.reg(EBP);
            state.regs[usize::from(ESP)] =
                Value::new(domain::add(ebp.kind(), Kind::Const(4)), ebp.hypotheses());
            state.regs[usize::from(EBP)] = Value::top_f(ebp.hypotheses());
        }
        Op::Call { summary } => {
            let summary = summaries.get(summary as usize).unwrap_or(&UNKNOWN_CALL);
            call(state, summary);
        }
        Op::Ret { pop } => adjust_esp(state, 4 + i32::from(pop)),
    }
}

fn adjust_esp(state: &mut State, delta: i32) {
    let esp = state.reg(ESP);
    state.regs[usize::from(ESP)] = Value::new(
        domain::add(esp.kind(), Kind::Const(delta as u32)),
        esp.hypotheses(),
    );
}

fn binary(state: &mut State, op: BinOp, dst: View, src: Src) {
    if src == Src::Reg(dst) {
        match op {
            // `sub r, r` and `xor r, r` give zero whatever `r` holds.
            BinOp::Sub | BinOp::Xor => {
                write(state, dst, Value::constant(0));
                return;
            }
            // `and r, r` and `or r, r` keep `r`.
            BinOp::And | BinOp::Or => return,
            BinOp::Add => {}
        }
    }
    let a = read_view(state, dst);
    let b = read(state, src);
    let kind = match op {
        BinOp::Add => domain::add(a.kind(), b.kind()),
        BinOp::Sub => domain::sub(a.kind(), b.kind()),
        BinOp::And => domain::and(a.kind(), b.kind()),
        BinOp::Or => domain::or(a.kind(), b.kind()),
        BinOp::Xor => domain::xor(a.kind(), b.kind()),
    };
    write(
        state,
        dst,
        Value::new(kind, a.hypotheses().union(b.hypotheses())),
    );
}

fn shift(state: &mut State, op: ShiftOp, dst: View, count: Src) {
    let a = read_view(state, dst);
    let count_value = read(state, count);
    let hypotheses = a.hypotheses().union(count_value.hypotheses());
    let amount = match count_value.kind() {
        Kind::Const(value) => Some(value & 31),
        Kind::Bits { mask, value } if mask & 31 == 31 => Some(value & 31),
        _ => None,
    };
    let kind = match amount {
        // The value stays, and now depends on the count being zero.
        Some(0) => {
            let kept = state.reg(dst.reg);
            state.regs[usize::from(dst.reg)] = kept.assuming(count_value.hypotheses());
            return;
        }
        Some(amount) => {
            let operand = match (op, dst.part) {
                // An arithmetic shift of a field shifts its own sign in.
                (ShiftOp::Sar, Part::Low8 | Part::High8) => domain::sign_extend(a.kind(), 8),
                (ShiftOp::Sar, Part::Low16) => domain::sign_extend(a.kind(), 16),
                _ => a.kind(),
            };
            domain::shift(op, operand, amount)
        }
        None => domain::unknown(&[a.kind(), count_value.kind()]),
    };
    write(state, dst, Value::new(kind, hypotheses));
}

#[allow(clippy::too_many_arguments)]
fn generic_apply(
    state: &mut State,
    reads: u8,
    writes: u8,
    partial: u8,
    conditional: u8,
    untracked: bool,
    incomplete: bool,
) {
    if incomplete {
        let loaded = Value::top_f(union_of(state, 0xff));
        state.regs = [loaded; GPRS];
        return;
    }
    let hypotheses = union_of(state, reads);
    let frame = untracked
        || (0..GPRS as u8)
            .filter(|reg| reads & (1 << reg) != 0)
            .any(|reg| state.reg(reg).may_be_frame());
    let new = if frame { Kind::TopF } else { Kind::Top };
    let before = *state;
    for reg in 0..GPRS as u8 {
        let bit = 1 << reg;
        let old = before.reg(reg);
        let value = if writes & bit != 0 {
            Value::new(new, hypotheses)
        } else if partial & bit != 0 {
            Value::new(
                domain::write_part(old.kind(), Part::Low16, new),
                old.hypotheses().union(hypotheses),
            )
        } else {
            continue;
        };
        let value = if conditional & bit != 0 {
            old.join(value)
        } else {
            value
        };
        state.regs[usize::from(reg)] = value;
    }
}

/// The registers after a call with `summary`. A destroyed register holds
/// any value, a frame address included, since the callee may leave in it an
/// address of the frame of the caller derived from its own ESP.
pub(crate) fn call(state: &mut State, summary: &CallSummary) {
    let destroyed = (summary.clobbers.0 | summary.result.0) as u8;
    let before = *state;
    for reg in (0..GPRS as u8).filter(|&reg| reg != ESP) {
        let kept = summary
            .preserved
            .iter()
            .filter(|(preserved, _)| *preserved == reg)
            .fold(None, |set: Option<HypothesisSet>, (_, preservation)| {
                Some(set.unwrap_or_default().union(preservation.hypotheses()))
            });
        state.regs[usize::from(reg)] = match kept {
            Some(hypotheses) if destroyed & (1 << reg) == 0 => before.reg(reg).assuming(hypotheses),
            _ => Value::top_f(HypothesisSet::EMPTY),
        };
    }
    let esp = before.reg(ESP);
    state.regs[usize::from(ESP)] = match summary.stack {
        StackDelta::CalleePops(bytes) => Value::new(
            domain::add(esp.kind(), Kind::Const(u32::from(bytes))),
            esp.hypotheses().union(summary.stack_hypotheses),
        ),
        StackDelta::Unknown => Value::top_f(HypothesisSet::EMPTY),
    };
    // The values after a call that may not return hold for the executions
    // where it returns, so only the reach of the point depends on it.
    if summary.flow != CallFlow::Returns {
        state.needs_return = true;
    }
}

/// Whether `kind` is an exact stack position that two points can compare.
pub(crate) fn known_esp(value: Value) -> Option<Kind> {
    value.is_atom().then(|| value.kind())
}
