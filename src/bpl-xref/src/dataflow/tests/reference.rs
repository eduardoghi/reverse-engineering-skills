//! The transfers as they were before they worked on the lists in batches, one position at a
//! time through `State::slot` and `State::set_slot`, against which the tests compare them.

use super::super::domain::{
    self, EAX, EBP, ECX, EDX, ESP, GPRS, Kind, OriginKind, Part, Sets, ShiftOp, Value, known_bits,
};
use super::super::effects::{CallFlow, CallSummary, StackDelta, UNKNOWN_CALL};
use super::super::hypotheses::{Hypothesis, HypothesisSet};
use super::super::state::{Keys, State, overwritten};
use super::super::transfer::{self, BinOp, Cx, Mem, NO_REG, Op, Place, Segment, Src, UnOp, View};

/// The dword at ESP plus `disp`.
fn stack(disp: i32, size: u8) -> Mem {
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

fn union_of(state: &State, regs: u8) -> HypothesisSet {
    (0..GPRS as u8)
        .filter(|reg| regs & (1 << reg) != 0)
        .fold(HypothesisSet::EMPTY, |set, reg| {
            set.union(state.reg(reg).hypotheses())
        })
}

/// The value that `mem` holds in `state`, loaded by the instruction at
/// `site`.
fn load(state: &State, mem: Mem, site: u32, cx: &Cx<'_>) -> Value {
    let sets = cx.arena.sets();
    let (place, hypotheses) = transfer::place(state, mem, sets);
    match place {
        Place::Frame(offset) => {
            let part = match mem.size {
                4 => Part::Full,
                2 => Part::Low16,
                1 => Part::Low8,
                _ => return Value::top_f(hypotheses),
            };
            match cx.keys.binary_search(&offset) {
                Ok(index) => {
                    let value = state.slot(index, cx.keys);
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
                Err(_) => Value::top_f(hypotheses),
            }
        }
        Place::AnyFrame
            if mem.segment == Segment::Flat
                && mem.index == NO_REG
                && mem.bit == NO_REG
                && mem.base < 8
                && matches!(state.reg(mem.base).kind(), Kind::Origin { frame: true, .. }) =>
        {
            Value::new(
                Kind::Origin {
                    site,
                    kind: OriginKind::Load,
                    frame: true,
                },
                hypotheses.union(state.memory),
            )
        }
        // Any position, or a value the memory holds while the escape is off.
        Place::AnyFrame => {
            let slots = (0..cx.keys.len()).fold(state.memory, |set, index| {
                set.union(state.slot(index, cx.keys).hypotheses())
            });
            Value::top_f(hypotheses.union(slots))
        }
        // While the escape is off the value is not a frame address, if the
        // hypotheses of the memory hold.
        Place::Other | Place::Thread(_) => {
            // Only the four bytes at 2Ch of the block of the thread are as other memory.
            let variables = match (place, mem.size) {
                (Place::Thread(None), _) | (Place::Thread(_), 0) => false,
                (Place::Thread(Some(at)), size) => {
                    hypotheses.is_empty()
                        && (0x2c..0x30).contains(&u64::from(at))
                        && u64::from(at) + u64::from(size) <= 0x30
                }
                _ => true,
            };
            Value::new(
                Kind::Origin {
                    site,
                    kind: OriginKind::Load,
                    frame: state.escaped || !variables,
                },
                hypotheses.union(state.memory),
            )
        }
    }
}

/// Writes `new` to `mem`. A strong write replaces a position it covers, a
/// weak one (a value the operation does not model) makes it unknown.
fn store(state: &mut State, mem: Mem, new: Value, strong: bool, cx: &Cx<'_>) {
    let sets = cx.arena.sets();
    let keys = cx.keys;
    let (place, hypotheses) = transfer::place(state, mem, sets);
    let frame = new.may_be_frame();
    // A value stored where no local position follows it escapes when it may
    // be a frame address, and the escape staying off depends on its
    // hypotheses and those of the address otherwise.
    let untracked = |state: &mut State| {
        state.escaped |= frame;
        state.memory = state.memory.union(new.hypotheses()).union(hypotheses);
    };
    match place {
        Place::Thread(Some(at))
            if mem.size != 0 && u64::from(at) + u64::from(mem.size) <= 0x1000 =>
        {
            state.assume_all_reference(keys, hypotheses, hypotheses);
            untracked(state);
        }
        Place::Frame(offset) if mem.size != 0 => {
            let size = i32::from(mem.size);
            let low = keys.partition_point(|&key| key <= offset.saturating_sub(4));
            let high = keys.partition_point(|&key| key < offset.saturating_add(size));
            let mut covered = false;
            for index in low..high {
                let old = state.slot(index, keys);
                let value = match (keys[index] == offset, mem.size, strong) {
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
                };
                covered |= keys[index] == offset && mem.size <= 4;
                state.set_slot(index, value, keys);
            }
            // The write reaches any other position when the address is not
            // the one it seems.
            state.assume_all_reference(keys, hypotheses, hypotheses);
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
        Place::Frame(_) | Place::AnyFrame | Place::Thread(_) => {
            smash(state, new, hypotheses, cx);
            untracked(state);
        }
        Place::Other => {
            if state.escaped {
                smash(state, new, hypotheses, cx);
            } else {
                // No position changes unless the hypotheses that say so fail.
                let hypotheses = hypotheses.with(Hypothesis::PrivateFrame);
                let alias = hypotheses.with(Hypothesis::NoAlias);
                state.assume_all_reference(keys, hypotheses, alias);
            }
            untracked(state);
        }
    }
}

/// Every position unknown after `new` was written at an unknown place, the
/// incoming arguments under `NoAlias` too.
fn smash(state: &mut State, new: Value, hypotheses: HypothesisSet, cx: &Cx<'_>) {
    let keys = cx.keys;
    let hypotheses = hypotheses.with(Hypothesis::PrivateFrame);
    let alias = hypotheses.with(Hypothesis::NoAlias);
    for (index, &key) in keys.iter().enumerate() {
        let old = state.slot(index, keys);
        let assumed = if key >= 0 { alias } else { hypotheses };
        let value = overwritten(old, new, assumed, cx.arena.sets());
        if value != old {
            state.set_slot(index, value, keys);
        }
    }
}

/// The value that `src` reads, zero-extended for a partial register.
fn read(state: &State, src: Src, site: u32, cx: &Cx<'_>) -> Value {
    match src {
        Src::Reg(View { reg, part }) => {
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
        Src::Imm(value) => Value::constant(value),
        Src::Load(mem) => load(state, mem, site, cx),
        Src::Unknown => Value::top_f(HypothesisSet::EMPTY),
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

fn read_view(state: &State, view: View, cx: &Cx<'_>) -> Value {
    read(state, Src::Reg(view), 0, cx)
}

/// The kind of `value` for the arithmetic.
fn flat(value: Value, cx: &Cx<'_>) -> Kind {
    domain::flat(value, cx.arena.sets())
}

/// Applies `op`, the instruction at RVA `site`, to a reached state.
pub(super) fn apply(state: &mut State, op: &Op, site: u32, cx: &mut Cx<'_>) {
    let esp = state.reg(ESP);
    step(state, op, site, cx);
    prune(state, esp, cx);
}

fn step(state: &mut State, op: &Op, site: u32, cx: &mut Cx<'_>) {
    match *op {
        Op::Generic {
            reads,
            writes,
            partial,
            conditional,
            untracked,
            flags: _,
            incomplete,
            adds,
            load: loaded,
            store: stored,
        } => {
            if incomplete {
                let any = Value::top_f(union_of(state, 0xff));
                state.regs = [any; GPRS];
                state.forget_reference(cx.keys, any.hypotheses(), any.hypotheses());
                state.escaped = true;
                return;
            }
            let loaded = loaded.map(|mem| load(state, mem, site, cx));
            let mut hypotheses = union_of(state, reads);
            let mut frame = untracked
                || (0..GPRS as u8)
                    .filter(|reg| reads & (1 << reg) != 0)
                    .any(|reg| state.reg(reg).may_be_frame());
            if let Some(loaded) = loaded {
                hypotheses = hypotheses.union(loaded.hypotheses());
                frame |= loaded.may_be_frame();
            }
            let moved = match loaded.map(Value::kind) {
                Some(from @ Kind::Arg { offset: 0, .. }) if adds != 0 => {
                    Some(domain::add(from, Kind::Const(i32::from(adds) as u32)))
                }
                _ => None,
            };
            let any = Value::any(frame, hypotheses);
            let new = moved.map_or(any, |kind| Value::new(kind, hypotheses));
            if let Some(mem) = stored {
                store(state, mem, new, moved.is_some(), cx);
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
            let value = read(state, src, site, cx);
            write(state, dst, value, cx.arena.sets());
        }
        Op::Store { mem, src } => {
            let value = read(state, src, site, cx);
            store(state, mem, value, true, cx);
        }
        Op::Binary { op, dst, src } => binary(state, op, dst, src, site, cx),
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
        Op::Shift { op, dst, count } => shift(state, op, dst, count, site, cx),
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
            let value = read(state, src, site, cx);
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
            let value = read(state, src, site, cx);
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
            let loaded = load(state, mem, site, cx);
            let old = read_view(state, reg, cx);
            store(state, mem, old, true, cx);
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
                Some(src) => read(state, src, site, cx),
                None => Value::top(HypothesisSet::EMPTY),
            };
            adjust_esp(state, delta);
            let size = delta.unsigned_abs().min(4) as u8;
            store(state, stack(0, size), value, true, cx);
        }
        Op::PushAll { delta } => {
            let size = (delta.unsigned_abs() / 8).min(4) as u8;
            let regs = state.regs;
            let mut offset = 0i32;
            for reg in [EAX, ECX, EDX, domain::EBX, ESP, EBP, 4, 5] {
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
                store(state, stack(offset, size), value, true, cx);
            }
            adjust_esp(state, delta);
        }
        Op::Pop {
            dst,
            store: to,
            delta,
        } => {
            let size = delta.unsigned_abs().min(4) as u8;
            let loaded = load(state, stack(0, size), site, cx);
            adjust_esp(state, delta);
            if let Some(dst) = dst {
                write(state, dst, loaded, cx.arena.sets());
            }
            if let Some(mem) = to {
                store(state, mem, loaded, true, cx);
            }
        }
        Op::PopAll { delta } => {
            let size = (delta.unsigned_abs() / 8).min(4) as u8;
            let mut values = [Value::BOT; GPRS];
            let order = [5u8, 4, EBP, ESP, domain::EBX, EDX, ECX, EAX];
            for (at, reg) in order.into_iter().enumerate() {
                let mem = stack(at as i32 * i32::from(size), size);
                values[usize::from(reg)] = load(state, mem, site, cx);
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
            let loaded = load(state, stack(0, 4), site, cx);
            adjust_esp(state, 4);
            state.regs[usize::from(EBP)] = loaded;
        }
        Op::Call { summary } => {
            let summary = cx.summaries.get(summary as usize).unwrap_or(&UNKNOWN_CALL);
            let summary = *summary;
            call(state, &summary, site, cx);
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

/// The positions after ESP went from `before` to its current value. Those
/// it left behind become unknown, those below it when it was not known
/// before, and all of them when it is not a known frame address.
fn prune(state: &mut State, before: Value, cx: &Cx<'_>) {
    if cx.keys.is_empty() || !state.reached() {
        return;
    }
    let keys = cx.keys;
    match (before.kind(), state.reg(ESP).kind()) {
        (Kind::Entry { reg: ESP, delta: a }, Kind::Entry { reg: ESP, delta: b }) => {
            if b > a {
                let low = keys.partition_point(|&key| key < a);
                let high = keys.partition_point(|&key| key < b);
                for index in low..high {
                    let old = state.slot(index, keys);
                    state.set_slot(index, Value::top_f(old.hypotheses()), keys);
                }
            }
        }
        // From an unknown ESP every position below the new one is dead, as
        // after any rise to it, which keeps the transfer monotone.
        (_, Kind::Entry { reg: ESP, delta: b }) => {
            let high = keys.partition_point(|&key| key < b);
            for index in 0..high {
                let old = state.slot(index, keys);
                let value = Value::top_f(old.hypotheses());
                if value != old {
                    state.set_slot(index, value, keys);
                }
            }
        }
        (_, _) => {
            let esp = state.reg(ESP).hypotheses();
            state.forget_reference(keys, esp, esp);
        }
    }
}

fn binary(state: &mut State, op: BinOp, dst: View, src: Src, site: u32, cx: &mut Cx<'_>) {
    if src == Src::Reg(dst) {
        match op {
            // `sub r, r` and `xor r, r` give zero whatever `r` holds.
            BinOp::Sub | BinOp::Xor => {
                write(state, dst, Value::constant(0), cx.arena.sets());
                return;
            }
            // `and r, r` and `or r, r` keep `r`.
            BinOp::And | BinOp::Or => return,
            BinOp::Add => {}
        }
    }
    let a = read_view(state, dst, cx);
    let b = read(state, src, site, cx);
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
}

fn shift(state: &mut State, op: ShiftOp, dst: View, count: Src, site: u32, cx: &mut Cx<'_>) {
    let a = read_view(state, dst, cx);
    let count_value = read(state, count, site, cx);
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
            return;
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
}

/// The state after a call with `summary` at RVA `site`.
///
/// The callee receives EAX, ECX, EDX, the arguments it removes and whatever
/// escaped. A callee that removes an unknown amount removes the pushed
/// arguments up to the entry stack pointer, or, called with ESP at or above
/// it, any of the incoming arguments. Only a callee that removes some bytes
/// bounds by the convention what it reads. One that removes none, or an
/// unknown amount, may also read every position above ESP, the incoming
/// arguments included, since the caller removes its arguments. Under `AbiAssumed`
/// it reads there only what the function wrote, and a frame address that
/// the function wrote where no position follows it already made the frame
/// escape, so there the bytes no position covers do not count. When what
/// it receives may hold a frame address, the callee may keep it, return it
/// or store it, so the escape turns on, every position becomes unknown and
/// the destroyed registers `TopF`, a result `Origin(site, CallResult, true)`.
/// Otherwise, under `AbiAssumed`, the results are `Origin(site, CallResult, false)`
/// and the other destroyed registers `Top`, and the positions above the
/// arguments keep their values. A destroyed register may also hold its old
/// value, since the callee may write it on some paths only. The positions below
/// ESP (the frame of the callee and the return address) and the arguments it
/// removes become `TopF`, since the callee may leave its own frame addresses
/// there. For the same reason the escape turns on when the arguments it
/// removes may reach the incoming ones, or ESP is an unknown frame address.
/// A callee that leaves an exception frame in the stack of its caller removes
/// an unknown amount, turns the escape on and makes every position unknown.
fn call(state: &mut State, summary: &CallSummary, site: u32, cx: &mut Cx<'_>) {
    let keys = cx.keys;
    let esp = state.reg(ESP);
    let offset = match esp.kind() {
        Kind::Entry { reg: ESP, delta } => Some(delta),
        _ => None,
    };
    // The end of the arguments the callee removes, from the entry stack
    // pointer.
    let end = offset.map(|at| match summary.stack {
        StackDelta::CalleePops(bytes) => at.saturating_add(i32::from(bytes)),
        StackDelta::Unknown | StackDelta::LinksFrame if at < 0 => 0,
        StackDelta::Unknown | StackDelta::LinksFrame => i32::MAX,
    });
    // What the callee receives, and the hypotheses that say it holds no
    // frame address.
    // A byte of the arguments that no position covers may hold a frame
    // address the analysis does not see, the garbage below the entry or a
    // frame address that an earlier callee left.
    let mut given = state.escaped
        || summary.caller_frame
        || match (offset, end) {
            (Some(at), Some(end)) => !covered(keys, at, end),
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
        StackDelta::Unknown | StackDelta::LinksFrame => HypothesisSet::EMPTY,
    };
    let mut received = state.memory.union(esp.hypotheses()).union(count);
    for reg in [EAX, ECX, EDX] {
        let value = state.reg(reg);
        given |= value.may_be_frame();
        received = received.union(value.hypotheses());
    }
    for (index, &key) in keys.iter().enumerate() {
        let passed = match (offset, reach) {
            (Some(at), Some(reach)) => key >= at && key < reach,
            _ => true,
        };
        if passed {
            let value = state.slot(index, keys);
            given |= value.may_be_frame();
            received = received.union(value.hypotheses());
        }
    }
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
                Some(
                    set.unwrap_or_default()
                        .union(summary.keeping(*preservation)),
                )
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
                let new = if given {
                    Value::top_f(abi)
                } else {
                    Value::top(abi)
                };
                domain::join(before[usize::from(reg)], new, &mut cx.arena)
            }
        };
    }
    state.regs[usize::from(ESP)] = match summary.stack {
        StackDelta::CalleePops(bytes) => Value::new(
            domain::add(esp.kind(), Kind::Const(u32::from(bytes))),
            esp.hypotheses().union(summary.stack_hypotheses),
        ),
        StackDelta::Unknown | StackDelta::LinksFrame => Value::top_f(HypothesisSet::EMPTY),
    };
    let reaches_args = match end {
        Some(end) => end > 0,
        None => esp.may_be_frame(),
    };
    let stack = esp.hypotheses().union(summary.stack_hypotheses).union(abi);
    let stack = stack.with(Hypothesis::PrivateFrame);
    let alias = stack.with(Hypothesis::NoAlias);
    if given || summary.stack == StackDelta::LinksFrame {
        state.forget_reference(keys, stack, alias);
        state.escaped = true;
        state.memory = state.memory.union(abi);
    } else if let (Some(_), Some(end)) = (offset, end) {
        // The positions above the arguments stay under the hypotheses, those
        // below their end become any value.
        state.assume_all_reference(keys, stack, alias);
        let below = keys.partition_point(|&key| key < end);
        for index in 0..below {
            let old = state.slot(index, keys);
            let value = Value::top_f(old.hypotheses());
            if value != old {
                state.set_slot(index, value, keys);
            }
        }
        state.escaped |= reaches_args;
        state.memory = state.memory.union(abi);
    } else {
        state.forget_reference(keys, stack, alias);
        state.escaped |= reaches_args;
        state.memory = state.memory.union(abi);
    }
    // The values after a call that may not return hold for the executions
    // where it returns, so only the reach of the point depends on it.
    if summary.flow != CallFlow::Returns {
        state.needs_return = true;
    }
}

/// Whether the positions of `keys`, four bytes each, cover every byte of
/// `[start, end)`.
fn covered(keys: &Keys, start: i32, end: i32) -> bool {
    let mut next = i64::from(start);
    for &key in keys {
        let key = i64::from(key);
        if next >= i64::from(end) {
            break;
        }
        if key > next {
            return false;
        }
        next = next.max(key + 4);
    }
    next >= i64::from(end)
}
