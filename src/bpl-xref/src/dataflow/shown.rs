//! The addresses of the frame that the code shows and the dataflow does not keep.
//!
//! The dataflow knows an address of the frame while the function calculates it from ESP. It knows
//! nothing of one that comes back, from a variable of the program, from `fs:[0]` or from a callee
//! that gives back what it received. This pass follows those from where the function wrote them to
//! where it reads them, with the numbers added since, so that a write through one is known to reach
//! the position that it reaches.
//!
//! It says nothing that is not certain, but for the writes. An address or a number that rests on a
//! hypothesis is not known here. A variable has the address on every path that comes to the read, with
//! the write as the last one, and a write through any other pointer in between takes it away. After a
//! call the callee may have changed it, and only the writes through the address are told, which
//! [`super::records`] takes to deny. A register has it on every path too.
//!
//! What a routine that was not read gives back and what goes through another object are not followed.
//!
//! # Cost
//!
//! Nothing for a function without any of those reads. The blocks are paid for on each visit, and a
//! block is visited again only when something is lost at its entry.

use std::cell::Cell;

use super::domain::{Arena, EAX, EBP, EDX, ESP, GPRS, Gpr, Kind, OriginKind, Part, Value};
use super::effects::{CallSummary, GivesBack, UNKNOWN_CALL};
use super::solve::{Fixpoint, Meter, Program, STEP_WORK, charge};
use super::state::State;
use super::transfer::{self, BinOp, Cx, Mem, NO_REG, Op, Place, Segment, Src, UnOp, View};
use crate::cfg::sort_work;
use crate::dataflow::{HypothesisSet, Sets};
use crate::locate::Exhaustion;
use crate::sorting::sort_held;

/// The program with its fixed point.
#[derive(Clone, Copy)]
pub(super) struct Code<'a> {
    pub program: &'a Program,
    pub fixpoint: &'a Fixpoint,
    pub sets: &'a Sets,
}

/// What the pass finds, each list by the operation, in order.
#[derive(Debug, Default)]
pub(super) struct Shown {
    /// The registers that an operation leaves with an address of the frame, and its offset.
    pub registers: Vec<Known>,
    /// The writes through such a register, or through one that a callee may have changed in the
    /// memory, and the offset where they start.
    pub writes: Vec<(u32, i32)>,
    /// A callee uses an address below ESP that it receives in one of them.
    pub below: bool,
}

/// The register `reg` has the address of the frame at `at` after the operation `op`.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) struct Known {
    pub op: u32,
    pub reg: Gpr,
    pub at: i32,
}

/// What pays for the work of an operation.
pub(super) type Pay<'a> = dyn FnMut(u64) -> Result<(), Exhaustion> + 'a;

/// Goes over the operations of the block at `at`, with the state before each. `see` gets what pays
/// for its own work.
pub(super) fn walk(
    code: Code<'_>,
    at: usize,
    meter: &mut dyn Meter,
    mut see: impl FnMut(u32, u32, &State, &mut Pay<'_>) -> Result<(), Exhaustion>,
) -> Result<(), Exhaustion> {
    let Code {
        program,
        fixpoint,
        sets,
    } = code;
    let block = &program.blocks[at];
    meter.charge(STEP_WORK * u64::from(block.ops))?;
    let mut paid = 0;
    let mut pay = |units| charge(meter, &mut paid, units);
    let mut cx = Cx {
        summaries: &program.summaries,
        writes: &program.writes,
        changed: 0,
        keys: &fixpoint.keys,
        changes: &program.changes,
        arena: Arena::Reading(sets),
        pay: &mut pay,
        ranks: None,
    };
    let mut state = transfer::start(&fixpoint.entry[at], &mut cx)?;
    let ops = program.ops(block).iter().zip(program.sites(block));
    for (index, (op, &site)) in ops.enumerate() {
        see(block.first_op + index as u32, site, &state, &mut *cx.pay)?;
        transfer::apply(&mut state, op, site, &mut cx)?;
    }
    Ok(())
}

/// Gives `f` each write of `op`, with what it writes.
pub(super) fn writes(op: &Op, mut f: impl FnMut(Mem, Option<Src>)) {
    match *op {
        Op::Generic {
            store: Some(mem), ..
        } => f(mem, None),
        Op::Store { mem, src } => f(mem, Some(src)),
        Op::XchgMem { reg, mem } => f(mem, Some(Src::Reg(reg))),
        Op::Push { delta, src } => f(Mem::stack(delta, delta.unsigned_abs().min(4) as u8), src),
        Op::PushAll { delta } => f(Mem::stack(delta, delta.unsigned_abs().min(32) as u8), None),
        Op::Pop {
            store: Some(mem),
            delta,
            ..
        } => {
            let raised = if mem.base == ESP { delta as u32 } else { 0 };
            f(
                Mem {
                    disp: mem.disp.wrapping_add(raised),
                    ..mem
                },
                None,
            );
        }
        _ => {}
    }
}

/// The offset of `value`, when it is an address of the frame with no hypothesis.
pub(super) fn offset(value: Value) -> Option<i32> {
    match value.kind() {
        Kind::Entry { reg: ESP, delta } if value.hypotheses().is_empty() => Some(delta),
        _ => None,
    }
}

/// The number that `reg` has with no hypothesis, 0 for none.
fn number(state: &State, reg: Gpr) -> Option<u32> {
    if reg == NO_REG {
        return Some(0);
    }
    let value = state.regs.get(usize::from(reg))?;
    match value.kind() {
        Kind::Const(number) if value.hypotheses().is_empty() => Some(number),
        _ => None,
    }
}

/// What `mem` starts from, by `from` of a register, and the bytes that it adds, when those rest on no
/// hypothesis.
pub(super) fn based<T>(
    state: &State,
    mem: Mem,
    from: impl Fn(Gpr) -> Option<T>,
) -> Option<(T, i32)> {
    if mem.segment != Segment::Flat || mem.bit != NO_REG {
        return None;
    }
    let scale = u32::from(mem.scale.max(1));
    let on = |from_reg: Gpr, other: Gpr, scale: u32| {
        let start = from(from_reg)?;
        let more = number(state, other)?.wrapping_mul(scale);
        Some((start, more.wrapping_add(mem.disp) as i32))
    };
    on(mem.base, mem.index, scale).or_else(|| on(mem.index, mem.base, 1).filter(|_| scale == 1))
}

/// The lowest and the highest address of the frame that `mem` starts at when it adds a register
/// whose highest bits are known to an address of the frame, and what both rest on.
pub(super) fn spread(state: &State, mem: Mem) -> Option<(i64, i64, HypothesisSet)> {
    if mem.segment != Segment::Flat || mem.bit != NO_REG {
        return None;
    }
    let on = |from: Gpr, other: Gpr, scale: u8| {
        let from = state.regs.get(usize::from(from))?;
        let other = state.regs.get(usize::from(other))?;
        let Kind::Entry { reg: ESP, delta } = from.kind() else {
            return None;
        };
        let (low, high) = match other.kind() {
            Kind::Bits { mask, value } if mask & 1 << 31 != 0 => (value, value | !mask),
            _ => return None,
        };
        let start = i64::from(delta) + i64::from(mem.disp as i32);
        let at = |more: u32| start + i64::from(more) * i64::from(scale);
        Some((
            at(low),
            at(high),
            from.hypotheses().union(other.hypotheses()),
        ))
    };
    let scale = mem.scale.max(1);
    on(mem.base, mem.index, scale).or_else(|| on(mem.index, mem.base, 1).filter(|_| scale == 1))
}

/// The offset of the address of the frame that `reg` has with no hypothesis.
pub(super) fn frame_in(state: &State, reg: Gpr) -> Option<i32> {
    offset(*state.regs.get(usize::from(reg))?)
}

/// The address of the four bytes of a variable of the program that `mem` is.
fn variable(state: &State, mem: Mem) -> Option<u32> {
    let flat = mem.segment == Segment::Flat && mem.bit == NO_REG && mem.size == 4;
    let index = number(state, mem.index).filter(|_| flat)?;
    let index = index.wrapping_mul(mem.scale.max(1).into());
    Some(
        number(state, mem.base)?
            .wrapping_add(index)
            .wrapping_add(mem.disp),
    )
}

/// Whether `op` is a write of an address of the frame in a variable, or a load of the program that
/// may give one back, or a call that does.
pub(super) fn is_source(state: &State, op: &Op, summaries: &[CallSummary]) -> bool {
    match *op {
        Op::Store {
            mem,
            src: Src::Reg(view),
        } => offset(state.reg(view.reg)).is_some() && variable(state, mem).is_some(),
        Op::Pop { store: Some(_), .. } => true,
        Op::Call { summary } => {
            let summary = summaries.get(summary as usize);
            summary.is_some_and(|summary| summary.gives_eax == GivesBack::Received)
                && offset(state.reg(EAX)).is_some()
        }
        _ => false,
    }
}

/// An address of the frame.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Spot {
    at: i32,
    /// No callee may have put another one in the variable that it comes from.
    sure: bool,
}

impl Spot {
    fn sure(at: i32) -> Self {
        Self { at, sure: true }
    }

    fn plus(self, more: i32) -> Self {
        Self {
            at: self.at.wrapping_add(more),
            ..self
        }
    }
}

/// What the registers have, and after them the variables, `None` when it is not known.
type Held = Option<Spot>;

struct Pass<'a> {
    code: Code<'a>,
    /// The loads of `fs:[0]`, by their address, with the record that it has there.
    first: &'a [(u32, i32)],
    /// The variables that some operation writes an address of the frame in, sorted.
    variables: Vec<u32>,
    /// Whether an address read since it was cleared is one that the dataflow does not know.
    beyond: Cell<bool>,
}

/// What an operation does besides changing what is held.
#[derive(Default)]
struct Done {
    set: [Option<(Gpr, Spot)>; 2],
    wrote: Held,
    below: bool,
}

impl Pass<'_> {
    fn at(&self, held: &[Held], state: &State, reg: Gpr) -> Held {
        let own = frame_in(state, reg).map(Spot::sure);
        own.or_else(|| self.beyond(*held[..GPRS].get(usize::from(reg))?))
    }

    fn beyond(&self, at: Held) -> Held {
        self.beyond.set(self.beyond.get() || at.is_some());
        at
    }

    /// The offset of the frame that `mem` is at.
    fn position(&self, held: &[Held], state: &State, mem: Mem) -> Held {
        let (at, more) = based(state, mem, |reg| self.at(held, state, reg))?;
        Some(at.plus(more))
    }

    /// The address that a value of the dataflow is, the ones that `fs:[0]` gave included.
    fn value(&self, value: Value) -> Held {
        let site = match value.kind() {
            Kind::Origin {
                site,
                kind: OriginKind::Load,
                ..
            } if value.hypotheses().is_empty() => site,
            _ => return offset(value).map(Spot::sure),
        };
        self.first(site)
    }

    /// What the load of `fs:[0]` at `site` gives.
    fn first(&self, site: u32) -> Held {
        let found = self.first.binary_search_by_key(&site, |&(site, _)| site);
        self.beyond(found.ok().map(|at| Spot::sure(self.first[at].1)))
    }

    /// What is in the position at `offset` of the frame.
    fn slot(&self, state: &State, offset: i32) -> Held {
        let keys = &self.code.fixpoint.keys;
        let index = keys.binary_search(&offset).ok()?;
        self.value(state.slot(index, keys))
    }

    /// The address that `op`, at `site`, reads from `mem`.
    fn load(&self, held: &[Held], state: &State, mem: Mem, site: u32) -> Held {
        if mem.size != 4 {
            return None;
        }
        if mem.segment == Segment::Fs {
            return self.first(site);
        }
        if let Some(from) = self.position(held, state, mem) {
            let found = self.slot(state, from.at)?;
            let sure = from.sure && found.sure;
            return Some(Spot { sure, ..found });
        }
        let at = self.variables.binary_search(&variable(state, mem)?).ok()?;
        self.beyond(held[GPRS + at])
    }

    fn read(&self, held: &[Held], state: &State, src: Src, site: u32) -> Held {
        match src {
            Src::Reg(view) if view.part == Part::Full => self.at(held, state, view.reg),
            Src::Load(mem) => self.load(held, state, mem, site),
            _ => None,
        }
    }

    /// Changes `held` by `op`, at `site`, which runs in `state`.
    fn step(&self, held: &mut [Held], state: &State, op: &Op, site: u32) -> Done {
        let summaries = &self.code.program.summaries;
        let mut done = Done::default();
        let whole = |view: View| view.part == Part::Full;
        let mut set = [None; 2];
        self.beyond.set(false);
        match *op {
            Op::Move { dst, src } if whole(dst) => {
                set[0] = self.read(held, state, src, site).map(|at| (dst.reg, at));
            }
            Op::Binary {
                op: op @ (BinOp::Add | BinOp::Sub),
                dst,
                src,
            } if whole(dst) => {
                let (value, reg) = match src {
                    Src::Imm(number) => (Some(number), None),
                    Src::Reg(view) if whole(view) => (number(state, view.reg), Some(view.reg)),
                    _ => (None, None),
                };
                let own = self.at(held, state, dst.reg);
                let at = match op {
                    BinOp::Sub => own
                        .zip(value)
                        .map(|(at, value)| at.plus((value as i32).wrapping_neg())),
                    _ => own
                        .zip(value)
                        .or_else(|| self.at(held, state, reg?).zip(number(state, dst.reg)))
                        .map(|(at, value)| at.plus(value as i32)),
                };
                set[0] = at.map(|at| (dst.reg, at));
            }
            Op::Unary {
                op: op @ (UnOp::Inc | UnOp::Dec),
                dst,
            } if whole(dst) => {
                let by = if op == UnOp::Inc { 1 } else { -1 };
                let at = self.at(held, state, dst.reg);
                set[0] = at.map(|at| (dst.reg, at.plus(by)));
            }
            Op::Lea {
                dst,
                base,
                index,
                scale,
                disp,
            } => {
                let mem = Mem {
                    base,
                    index,
                    scale,
                    disp,
                    ..Mem::stack(0, 4)
                };
                set[0] = self.position(held, state, mem).map(|at| (dst, at));
            }
            Op::Xchg { a, b } if whole(a) && whole(b) => {
                let (one, other) = (held[usize::from(a.reg)], held[usize::from(b.reg)]);
                self.beyond.set(true);
                set = [other.map(|at| (a.reg, at)), one.map(|at| (b.reg, at))];
            }
            Op::XchgMem { reg, mem } if whole(reg) => {
                set[0] = self.load(held, state, mem, site).map(|at| (reg.reg, at));
            }
            Op::Pop {
                dst: Some(dst),
                delta: 4,
                ..
            } if whole(dst) => {
                let at = offset(state.reg(ESP)).and_then(|esp| self.slot(state, esp));
                set[0] = at.map(|at| (dst.reg, at));
            }
            Op::Call { summary } => {
                let summary = summaries.get(summary as usize).unwrap_or(&UNKNOWN_CALL);
                if summary.gives_eax == GivesBack::Received {
                    set[0] = self.at(held, state, EAX).map(|at| (EAX, at));
                    self.beyond.set(true);
                }
                if let Some(esp) = offset(state.reg(ESP)) {
                    let used = (0..=EDX).filter(|&reg| summary.uses.0 & 1 << reg != 0);
                    let mut used = used.filter_map(|reg| held[usize::from(reg)]);
                    done.below = used.any(|spot| spot.sure && spot.at < esp);
                }
            }
            _ => {}
        }
        // The dataflow follows the others itself.
        if !self.beyond.replace(false) {
            set = [None; 2];
        }
        writes(op, |mem, src| {
            let at = self.position(held, state, mem);
            done.wrote = at.filter(|_| self.beyond.get());
            if let Some(at) = at {
                if !at.sure {
                    doubt(&mut held[GPRS..]);
                }
                return;
            }
            if mem.segment == Segment::Fs {
                return;
            }
            let value = match (src, op) {
                (Some(src), _) => self.read(held, state, src, site),
                (None, Op::Pop { delta: 4, .. }) => {
                    offset(state.reg(ESP)).and_then(|esp| self.slot(state, esp))
                }
                _ => None,
            };
            let sized = !matches!(op, Op::Generic { .. });
            let at = (sized && mem.size != 0).then_some(mem);
            let at = at.and_then(|mem| variable(state, Mem { size: 4, ..mem }));
            if let Some(at) = at {
                for (&variable, held) in self.variables.iter().zip(&mut held[GPRS..]) {
                    if variable == at && mem.size == 4 {
                        *held = value;
                    } else if variable.wrapping_sub(at) < mem.size.into()
                        || at.wrapping_sub(variable) < 4
                    {
                        *held = None;
                    }
                }
            } else if mem.base != ESP || mem.index != NO_REG {
                let place = transfer::place(state, mem, self.code.sets).0;
                if !matches!(place, Place::Frame(_)) {
                    held[GPRS..].fill(None);
                }
            }
        });
        match op {
            Op::Call { .. } => doubt(&mut held[GPRS..]),
            Op::Generic {
                incomplete: true, ..
            } => held[GPRS..].fill(None),
            _ => {}
        }
        let changed = changed(op, summaries);
        for (reg, held) in held[..GPRS].iter_mut().enumerate() {
            if changed & 1 << reg != 0 {
                *held = None;
            }
        }
        for (reg, at) in set.into_iter().flatten().filter(|&(reg, _)| reg != ESP) {
            held[usize::from(reg)] = Some(at);
        }
        done.set = set;
        done
    }
}

/// What `held` has may be another address after code that was not read.
fn doubt(held: &mut [Held]) {
    for spot in held.iter_mut().flatten() {
        spot.sure = false;
    }
}

/// The registers that `op` may change, or keep only under a hypothesis.
pub(super) fn changed(op: &Op, summaries: &[CallSummary]) -> u8 {
    match *op {
        Op::Generic {
            incomplete: true, ..
        }
        | Op::PopAll { .. } => 0xff,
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
        | Op::SetCond { dst } => 1 << dst.reg,
        Op::Lea { dst, .. } => 1 << dst,
        Op::Xchg { a, b } => 1 << a.reg | 1 << b.reg,
        Op::XchgMem { reg, .. } => 1 << reg.reg,
        Op::Cdq => 1 << EDX,
        Op::Pop { dst, .. } => dst.map_or(0, |dst| 1 << dst.reg),
        Op::Leave => 1 << EBP,
        Op::Call { summary } => {
            let summary = summaries.get(summary as usize).unwrap_or(&UNKNOWN_CALL);
            let destroyed = (summary.clobbers.0 | summary.result.0) as u8;
            let kept = summary.preserved.iter();
            let kept = kept.filter(|&&(_, how)| summary.keeping(how).is_empty());
            let kept = kept.fold(0, |all, &(reg, _)| all | 1 << reg);
            destroyed | !kept
        }
        Op::Store { .. } | Op::Push { .. } | Op::PushAll { .. } | Op::Ret { .. } => 0,
    }
}

/// The addresses that `code` shows. `first` are the loads of `fs:[0]`, sorted by their address, with
/// the record that it has there. `held` is what the caller has in memory.
pub(super) fn shown(
    code: Code<'_>,
    first: &[(u32, i32)],
    held: u64,
    meter: &mut dyn Meter,
) -> Result<Shown, Exhaustion> {
    let mut out = Shown::default();
    let program = code.program;
    let blocks = program.blocks.len();
    meter.charge(blocks as u64)?;
    let sources =
        |at: &usize| code.fixpoint.entry[*at].reached() && code.fixpoint.notes[*at].source;
    if first.is_empty() && !(0..blocks).any(|at| sources(&at)) {
        return Ok(out);
    }
    let mut pass = Pass {
        code,
        first,
        variables: Vec::new(),
        beyond: Cell::new(false),
    };
    for at in (0..blocks).filter(sources) {
        walk(code, at, meter, |op, _, state, _| {
            let mem = match program.ops[op as usize] {
                Op::Store { mem, .. } if is_source(state, &program.ops[op as usize], &[]) => mem,
                Op::Pop {
                    store: Some(mem), ..
                } => mem,
                _ => return Ok(()),
            };
            pass.variables.extend(variable(state, mem));
            Ok(())
        })?;
    }
    meter.charge(sort_work(pass.variables.len()))?;
    sort_held(&mut pass.variables);
    pass.variables.dedup();
    let width = GPRS + pass.variables.len();
    let bytes = (blocks + 1) * width * size_of::<Held>()
        + blocks * (2 * size_of::<bool>() + size_of::<u32>())
        + pass.variables.capacity() * size_of::<u32>();
    let kept = held + bytes as u64;
    meter.hold(kept)?;
    let mut entry: Vec<Held> = vec![None; blocks * width];
    let mut now: Vec<Held> = vec![None; width];
    let mut seen = vec![false; blocks];
    let mut queued = vec![false; blocks];
    let mut queue = Vec::with_capacity(blocks);
    let start = program.entry as usize;
    (seen[start], queued[start]) = (true, true);
    queue.push(program.entry);
    while let Some(at) = queue.pop() {
        let at = at as usize;
        queued[at] = false;
        now.copy_from_slice(&entry[at * width..][..width]);
        meter.charge(
            (width + program.ops(&program.blocks[at]).len() * pass.variables.len()) as u64,
        )?;
        walk(code, at, meter, |op, site, state, _| {
            pass.step(&mut now, state, &program.ops[op as usize], site);
            Ok(())
        })?;
        let block = &program.blocks[at];
        meter.charge(u64::from(block.succs) * width as u64)?;
        for succ in program.succs(block) {
            let target = succ.target as usize;
            if !code.fixpoint.entry[target].reached() {
                continue;
            }
            let to = &mut entry[target * width..][..width];
            let mut changed = !std::mem::replace(&mut seen[target], true);
            if succ.exceptional {
                changed |= to.iter().any(Option::is_some);
                to.fill(None);
            } else if changed {
                to.copy_from_slice(&now);
            } else {
                for (to, now) in to.iter_mut().zip(&now) {
                    let both = to.zip(*now).filter(|(one, other)| one.at == other.at);
                    let both = both.map(|(one, other)| Spot {
                        sure: one.sure && other.sure,
                        ..one
                    });
                    changed |= *to != both;
                    *to = both;
                }
            }
            if changed && !std::mem::replace(&mut queued[target], true) {
                queue.push(succ.target);
            }
        }
    }
    for at in (0..blocks).filter(|&at| seen[at]) {
        now.copy_from_slice(&entry[at * width..][..width]);
        meter.charge(
            (width + program.ops(&program.blocks[at]).len() * pass.variables.len()) as u64,
        )?;
        // An operation leaves at most two registers and writes at most once.
        let ops = program.blocks[at].ops as usize;
        let known = 2 * (out.registers.len() + 2 * ops) * size_of::<Known>();
        let writes = 2 * (out.writes.len() + ops) * size_of::<(u32, i32)>();
        meter.hold(kept + (known + writes) as u64)?;
        walk(code, at, meter, |op, site, state, _| {
            let done = pass.step(&mut now, state, &program.ops[op as usize], site);
            let set = done.set.into_iter().flatten();
            let set = set.filter(|&(reg, spot)| reg != ESP && spot.sure);
            out.registers.extend(set.map(|(reg, spot)| Known {
                op,
                reg,
                at: spot.at,
            }));
            out.writes.extend(done.wrote.map(|spot| (op, spot.at)));
            out.below |= done.below;
            Ok(())
        })?;
    }
    Ok(out)
}
