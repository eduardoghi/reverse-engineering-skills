//! What a body leaves in memory for certain, told by what it received.
//!
//! A caller supposes that a routine leaves its variables and its objects as they were. The body
//! denies that when, on every path to every return, the last value of a place is a known number.
//! The places are the dwords at a distance from what a register or a stack argument had at the
//! entry, and from ESP above the return address.
//!
//! What may have changed a place takes it out. That is a call, a write through an address that is
//! not told by the same register or argument, one of other than a whole dword, one that may not
//! happen and one of a value that is not known, so a body that puts back what was there leaves
//! nothing. An address or a value that holds only under a hypothesis is not known, unless it is one
//! that every caller supposes of its own frame after the call, as that the routines called follow
//! the convention. The frame of the body, the variables of the module and the block of the thread
//! are other places.
//!
//! # In the frame of the caller
//!
//! A call puts each number in the position of the frame that it falls in, as a store of the caller
//! would, when the caller has there an address of its frame that rests on no hypothesis
//! ([`written`]). The number of another object of the same class is another value too.

use super::domain::{Arena, EAX, ECX, EDX, ESP, GPRS, Gpr, Kind, OriginKind, Part, Sets, Value};
use super::hypotheses::{Hypothesis, HypothesisSet};
use super::solve::{JOIN_WORK, STEP_WORK, charge_budget};
use super::state::{Keys, State, search_work};
use super::transfer::{self, Also, Cx, Mem, NO_REG, Op, Place as Spot, Src, UNKNOWN_BASE, View};
use super::{CallSummary, CfgBudget, Exhaustion, FaultSite, Program, StackDelta};
use crate::cfg::{CfgResource, sort_work};

/// Most values that a routine is told to leave. One that leaves more says so ([`Left::cut`]).
pub const MOST_LEFT: usize = 32;
/// Most places that a body is searched for. One that writes in more is also cut.
const PLACES: usize = 512;
/// What both are told as.
const CEILING: CfgResource = CfgResource::Dataflow;
/// What a caller supposes of every position of its frame after the call too. An address or a value may
/// rest on it, since without it the caller has no answer to deny.
const SHARED: HypothesisSet =
    HypothesisSet::of(Hypothesis::AbiAssumed).with(Hypothesis::PrivateFrame);
/// How many of them each search follows.
const BATCH: usize = u64::BITS as usize;

/// What a routine received.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Received {
    Register(Gpr),
    /// The dword at this distance from the ESP of the entry.
    Argument(i32),
    /// What `fs:[0]` had at the entry, the address of the record of the last exception frame. The
    /// handler of that record is at 4 and the EBP that it saved at 8.
    Record,
}

/// A dword that a routine leaves at a distance from what it received.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Write {
    pub disp: i32,
    /// `None` when it is one of some numbers.
    pub value: Option<u32>,
}

/// What a routine leaves for certain. The places are all told by one base, since a write by another
/// one may be of any of them.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Left {
    base: Received,
    count: u8,
    writes: [Write; MOST_LEFT],
    /// It leaves more than what is here, and what kept that out.
    cut: Option<CfgResource>,
}

impl Default for Left {
    fn default() -> Self {
        Self::NOTHING
    }
}

impl Left {
    pub const NOTHING: Self = Self {
        base: Received::Register(ESP),
        count: 0,
        writes: [Write {
            disp: 0,
            value: None,
        }; MOST_LEFT],
        cut: None,
    };

    /// Of a routine of which `limit` left a part out. The part may write anywhere, and may change
    /// any register.
    pub const fn unread(limit: CfgResource) -> Self {
        Self {
            cut: Some(limit),
            ..Self::NOTHING
        }
    }

    pub fn base(&self) -> Received {
        self.base
    }

    pub fn writes(&self) -> &[Write] {
        &self.writes[..usize::from(self.count)]
    }

    pub fn is_empty(&self) -> bool {
        self.count == 0 && self.cut.is_none()
    }

    /// The limit that left some place out, so nothing is known of what else the routine writes.
    pub fn cut(&self) -> Option<CfgResource> {
        self.cut
    }

    /// The limit that left out a part of the routine itself, which may change a register too.
    pub fn part_out(&self) -> Option<CfgResource> {
        self.cut.filter(|&limit| limit != CEILING)
    }

    #[cfg(test)]
    pub(super) fn of(base: Received, all: &[Write], cut: bool) -> Self {
        Self {
            base,
            count: all.len() as u8,
            writes: std::array::from_fn(|at| all.get(at).copied().unwrap_or_default()),
            cut: cut.then_some(CEILING),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Place {
    base: Received,
    disp: i32,
}

impl Place {
    /// The nearest to what was received first.
    fn order(&self) -> (u32, i32, Received) {
        (self.disp.unsigned_abs(), self.disp, self.base)
    }
}

const EAX_WHOLE: Src = Src::Reg(View {
    reg: EAX,
    part: Part::Full,
});

/// What one operation does to the places.
#[derive(Clone, Copy, Debug)]
struct Touch {
    block: u32,
    /// Where it writes, `None` when that may be anywhere out of the frame.
    place: Option<Place>,
    size: u8,
    /// What it leaves there for certain.
    value: Option<u32>,
    /// The load that gave the address of a place of [`Received::Record`], if that is what it read.
    record: Option<u32>,
}

impl Touch {
    /// What it does to the dword at `place`: nothing, or to leave a known value there or another.
    fn on(&self, place: Place) -> Option<Option<u32>> {
        let Some(own) = self.place.filter(|own| own.base == place.base) else {
            return Some(None);
        };
        let (one, other) = (i64::from(own.disp), i64::from(place.disp));
        let apart = one + i64::from(self.size) <= other || other + 4 <= one;
        if apart && self.size != 0 {
            None
        } else if one == other {
            Some(self.value)
        } else {
            Some(None)
        }
    }
}

/// What the body of `program` leaves, given its fixed point. Each block is paid for before it is
/// read.
pub(super) fn left(
    budget: &mut CfgBudget<'_>,
    program: &Program,
    states: &[State],
    keys: &[i32],
    sets: &Sets,
    summaries: &[CallSummary],
) -> Result<Left, Exhaustion> {
    let stores = program.ops.iter().filter(|op| touches(op)).count();
    charge_budget(budget, program.ops.len() as u64)?;
    if stores == 0 {
        return Ok(Left::NOTHING);
    }
    let blocks = program.blocks.len() * (size_of::<Kept>() + size_of::<u32>());
    let room = stores * (size_of::<Touch>() + size_of::<Place>());
    let room = room + blocks + program.ops.len() * size_of::<u32>();
    budget
        .reserve_temp(room as u64)
        .map_err(|stop| Exhaustion::Cfg(stop.resource()))?;
    let run = (|| {
        if !may_leave(budget, program, states)? {
            return Ok(Left::NOTHING);
        }
        let mut touched = Vec::with_capacity(stores);
        let mut records = Records::default();
        for (at, block) in program.blocks.iter().enumerate() {
            if !states[at].reached() {
                continue;
            }
            charge_budget(budget, STEP_WORK * u64::from(block.ops))?;
            let mut pay = |units| charge_budget(budget, units);
            let mut cx = Cx {
                summaries,
                keys,
                arena: Arena::Reading(sets),
                pay: &mut pay,
                ranks: None,
            };
            let mut state = transfer::start(&states[at], &mut cx)?;
            for (op, &site) in program.ops(block).iter().zip(program.sites(block)) {
                records.see(&state, op, site, sets);
                if touches(op)
                    && let Some(touch) = touch(&state, op, at as u32, sets)
                {
                    touched.push(touch);
                }
                transfer::apply(&mut state, op, site, &mut cx)?;
            }
        }
        records.settle(budget, &mut touched)?;
        let mut places: Vec<Place> = Vec::with_capacity(stores);
        let known = touched.iter().filter(|touch| touch.value.is_some());
        places.extend(known.filter_map(|touch| touch.place));
        charge_budget(budget, sort_work(places.len()))?;
        places.sort_unstable_by_key(Place::order);
        places.dedup();
        let mut left = Left::NOTHING;
        left.cut = (places.len() > PLACES).then_some(CEILING);
        places.truncate(PLACES);
        for places in places.chunks(BATCH) {
            // Once to join the paths and once to list what is left.
            charge_budget(budget, 2 * (places.len() * touched.len()) as u64)?;
            let mut blocks = vec![Kept::default(); program.blocks.len()];
            for touch in &touched {
                let block = &mut blocks[touch.block as usize];
                for (at, &place) in places.iter().enumerate() {
                    if let Some(value) = touch.on(place) {
                        block.touch(1 << at, value.is_some());
                    }
                }
            }
            let kept = kept(budget, program, states, blocks, places.len())?;
            settle(&touched, places, kept, &mut left);
            if left.cut.is_some() && left.count != 0 {
                break;
            }
        }
        Ok(left)
    })();
    budget.release_temp(room as u64, FaultSite::DataflowTemp);
    run
}

/// The loads of `fs:[0]`, which read what it had at the entry when no instruction of the body may
/// write it.
#[derive(Default)]
struct Records {
    written: bool,
    loads: Vec<u32>,
}

impl Records {
    /// Reads `op`, which runs in `state`.
    fn see(&mut self, state: &State, op: &Op, site: u32, sets: &Sets) {
        let offset = |mem: Mem| match transfer::place(state, mem, sets) {
            (Spot::Thread(offset), _) => Some(offset),
            _ => None,
        };
        if let Op::Move {
            src: Src::Load(mem),
            ..
        } = *op
            && mem.size == 4
            && offset(mem) == Some(Some(0))
        {
            self.loads.push(site);
        }
        self.written |= match *op {
            Op::Call { .. }
            | Op::Generic {
                incomplete: true, ..
            } => true,
            Op::Store { mem, .. }
            | Op::XchgMem { mem, .. }
            | Op::Generic {
                store: Some(mem), ..
            }
            | Op::Pop {
                store: Some(mem), ..
            } => {
                mem.base == UNKNOWN_BASE
                    || offset(mem).is_some_and(|at| mem.size == 0 || at.is_none_or(|at| at < 4))
            }
            _ => false,
        };
    }

    /// Leaves without a place the writes through what another load gave, or all of them.
    fn settle(
        mut self,
        budget: &mut CfgBudget<'_>,
        touched: &mut [Touch],
    ) -> Result<(), Exhaustion> {
        charge_budget(budget, sort_work(self.loads.len()))?;
        self.loads.sort_unstable();
        let search = search_work(self.loads.len());
        charge_budget(budget, search * touched.len() as u64)?;
        for touch in touched {
            let Some(site) = touch.record else { continue };
            if self.written || self.loads.binary_search(&site).is_err() {
                (touch.place, touch.value) = (None, None);
            }
        }
        Ok(())
    }
}

/// Whether some place may have a known value at every reached return, by the shape of the
/// instructions alone. Most bodies end each path with a call or with values that they load, and are
/// not read further.
fn may_leave(
    budget: &mut CfgBudget<'_>,
    program: &Program,
    states: &[State],
) -> Result<bool, Exhaustion> {
    let mut blocks = vec![Kept::default(); program.blocks.len()];
    charge_budget(budget, GPRS as u64 * blocks.len() as u64)?;
    for (at, block) in program.blocks.iter().enumerate() {
        let state = &states[at];
        if !state.reached() {
            continue;
        }
        // The registers that may have a number.
        let mut numbers = (0..GPRS as u8)
            .filter(|&reg| matches!(state.reg(reg).kind(), Kind::Const(_)))
            .fold(0, |numbers, reg| numbers | 1 << reg);
        let number = |numbers: u8, src: Src| match src {
            Src::Imm(_) => true,
            Src::Reg(view) => numbers >> view.reg & 1 != 0,
            Src::Load(_) | Src::Unknown => false,
        };
        for op in program.ops(block) {
            match *op {
                Op::Call { .. }
                | Op::Generic {
                    incomplete: true, ..
                } => blocks[at].touch(1, false),
                Op::Store { src, .. } | Op::Push { src: Some(src), .. } if number(numbers, src) => {
                    blocks[at].touch(1, true);
                }
                Op::XchgMem { reg, .. } if number(numbers, Src::Reg(reg)) => {
                    blocks[at].touch(1, true);
                }
                Op::Generic {
                    also: Also::Fills, ..
                } if number(numbers, EAX_WHOLE) => blocks[at].touch(1, true),
                Op::PushAll { .. } if numbers != 0 => blocks[at].touch(1, true),
                _ => {}
            }
            numbers = match *op {
                Op::Call { .. } => numbers & !(1 << EAX | 1 << ECX | 1 << EDX),
                // A number that comes from the frame was counted when it was put there.
                Op::Move {
                    dst,
                    src: src @ (Src::Reg(_) | Src::Load(_)),
                } if !number(numbers, src) => numbers & !(1 << dst.reg),
                _ => numbers | op.written(),
            };
        }
    }
    Ok(kept(budget, program, states, blocks, 1)? != 0)
}

/// Whether `op` may write in memory.
fn touches(op: &Op) -> bool {
    matches!(
        op,
        Op::Store { .. }
            | Op::XchgMem { .. }
            | Op::Call { .. }
            | Op::Push { .. }
            | Op::PushAll { .. }
            | Op::Generic { store: Some(_), .. }
            | Op::Generic {
                incomplete: true,
                ..
            }
            | Op::Pop { store: Some(_), .. }
    )
}

/// What `op` does in `state`, `None` when it only writes in the frame of the body.
fn touch(state: &State, op: &Op, block: u32, sets: &Sets) -> Option<Touch> {
    let anywhere = Touch {
        block,
        place: None,
        size: 0,
        value: None,
        record: None,
    };
    let (mem, src) = match *op {
        Op::Store { mem, src } => (mem, Some(src)),
        Op::XchgMem { reg, mem } => (mem, Some(Src::Reg(reg))),
        Op::Push { src, delta } => (Mem::stack(delta, delta.unsigned_abs() as u8), src),
        Op::PushAll { delta } => (Mem::stack(delta, delta.unsigned_abs() as u8), None),
        // Once, it is a store of EAX in either direction.
        Op::Generic {
            also: Also::Fills,
            store: Some(mem),
            ..
        } if state.reg(ECX) == Value::constant(1) => (Mem { size: 4, ..mem }, Some(EAX_WHOLE)),
        Op::Generic {
            store: Some(mem), ..
        } => (mem, None),
        // The processor adds to ESP before it computes the address.
        Op::Pop {
            store: Some(mem),
            delta,
            ..
        } => {
            let moved = if mem.base == ESP { delta as u32 } else { 0 };
            let disp = mem.disp.wrapping_add(moved);
            (Mem { disp, ..mem }, None)
        }
        _ => return Some(anywhere),
    };
    // No caller has the frame in the block of the thread.
    if let (Spot::Thread(at), rests) = transfer::place(state, mem, sets)
        && transfer::thread_block(at, mem.size)
        && rests.is_subset(SHARED)
    {
        return None;
    }
    let known = transfer::address(state, mem, sets).filter(|(_, rests)| rests.is_subset(SHARED));
    let Some((address, _)) = known else {
        return Some(anywhere);
    };
    let record = loaded(state, mem);
    let (base, disp) = match address {
        _ if record.is_some() => (Received::Record, mem.disp as i32),
        Kind::Entry { reg: ESP, delta }
            if delta.saturating_add(i32::from(mem.size)) <= 4 && mem.size != 0 =>
        {
            return None;
        }
        Kind::Entry { reg, delta } if reg != ESP || delta >= 4 => (Received::Register(reg), delta),
        Kind::Arg { offset, delta } => (Received::Argument(offset), delta),
        // A variable of the module, which is no place of a frame, and a caller only reads the places
        // that fall in its own.
        Kind::Const(_) => return None,
        _ => return Some(anywhere),
    };
    let value = match src {
        Some(Src::Imm(value)) => Some(value),
        Some(Src::Reg(view)) if view.part == Part::Full => {
            let value = state.reg(view.reg);
            match value.kind() {
                Kind::Const(number) if value.hypotheses().is_subset(SHARED) => Some(number),
                _ => None,
            }
        }
        _ => None,
    };
    Some(Touch {
        block,
        place: Some(Place { base, disp }),
        size: mem.size,
        value: value.filter(|_| mem.size == 4),
        record,
    })
}

/// The load that gave the only register of the address of `mem`.
fn loaded(state: &State, mem: Mem) -> Option<u32> {
    if mem.index != NO_REG || usize::from(mem.base) >= GPRS {
        return None;
    }
    match state.reg(mem.base).kind() {
        Kind::Origin {
            site,
            kind: OriginKind::Load,
            ..
        } => Some(site),
        _ => None,
    }
}

/// The places with a known value on every path to a block, by their bits.
#[derive(Clone, Copy, Debug, Default)]
struct Kept {
    start: u64,
    /// The ones that the block changes, and those that it leaves with a known value.
    touched: u64,
    known: u64,
    queued: bool,
}

impl Kept {
    fn touch(&mut self, places: u64, known: bool) {
        self.touched |= places;
        self.known = self.known & !places | if known { places } else { 0 };
    }

    fn end(self) -> u64 {
        self.known | self.start & !self.touched
    }
}

/// The places, `count` of them, that have a known value at every reached return, by their bits, from
/// what each block of `blocks` does to them. A block is read again only when one of them no longer
/// has it at its start.
fn kept(
    budget: &mut CfgBudget<'_>,
    program: &Program,
    states: &[State],
    mut blocks: Vec<Kept>,
    count: usize,
) -> Result<u64, Exhaustion> {
    charge_budget(budget, blocks.len() as u64)?;
    let all = u64::MAX >> (BATCH - count);
    let mut pending: Vec<u32> = Vec::with_capacity(blocks.len());
    for (at, block) in blocks.iter_mut().enumerate() {
        block.start = if at == program.entry as usize { 0 } else { all };
        block.queued = states[at].reached();
        if block.queued {
            pending.push(at as u32);
        }
    }
    while let Some(at) = pending.pop() {
        let succs = program.succs(&program.blocks[at as usize]);
        charge_budget(budget, JOIN_WORK * (1 + succs.len() as u64))?;
        blocks[at as usize].queued = false;
        let end = blocks[at as usize].end();
        for succ in succs {
            let next = &mut blocks[succ.target as usize];
            let start = if succ.exceptional {
                0
            } else {
                next.start & end
            };
            if start != next.start {
                next.start = start;
                if !next.queued {
                    next.queued = true;
                    pending.push(succ.target);
                }
            }
        }
    }
    let returns = program.blocks.iter().enumerate();
    let returns = returns.filter(|(at, block)| block.return_pop.is_some() && states[*at].reached());
    let left = returns.fold(None, |left: Option<u64>, (at, _)| {
        Some(left.unwrap_or(all) & blocks[at].end())
    });
    Ok(left.unwrap_or(0))
}

/// Adds to `left` the writes of the places of `kept`. A place has every value that some write leaves
/// in it, whether or not that one reaches a return.
fn settle(touched: &[Touch], places: &[Place], kept: u64, left: &mut Left) {
    for (at, &place) in places.iter().enumerate() {
        if kept >> at & 1 == 0 {
            continue;
        }
        let count = usize::from(left.count);
        debug_assert!(count == 0 || left.base == place.base);
        left.base = place.base;
        if count == MOST_LEFT {
            left.cut = Some(CEILING);
            return;
        }
        let writes = touched.iter().filter(|touch| touch.place == Some(place));
        let mut values = writes.filter_map(|touch| touch.value);
        let first = values.next();
        left.writes[count] = Write {
            disp: place.disp,
            value: first.filter(|&first| values.all(|value| value == first)),
        };
        left.count += 1;
    }
}

#[cfg(test)]
thread_local! {
    /// How many places of the frame of a caller were found.
    pub(super) static LEFT_PLACES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// A dword of the frame of a caller that a call leaves with another value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Written {
    /// From the ESP of the entry of the caller.
    pub at: i32,
    /// `None` when the callee leaves one of some values.
    pub value: Option<u32>,
}

/// What a call does to the frame of the caller by what its callee leaves.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Reached {
    pub writes: [Option<Written>; MOST_LEFT],
    /// It may leave a value in any other position, by the ESP of a caller that does not know it or
    /// because the summary is cut.
    pub anywhere: bool,
    /// The limit that cut the summary of the callee, when the caller needs what it left out.
    pub cut: Option<CfgResource>,
    /// What the address of the positions rests on. Every position of the caller rests on it after
    /// the call.
    pub hypotheses: HypothesisSet,
}

/// What the callee of `summary` leaves in the frame of the caller that calls it in `state`. The
/// positions are paid for before they are read. The record of an exception frame may be of the
/// caller, and is left to who knows its place.
pub(crate) fn written(
    state: &State,
    summary: &CallSummary,
    keys: &Keys,
    pay: &mut dyn FnMut(u64) -> Result<(), Exhaustion>,
) -> Result<Reached, Exhaustion> {
    let mut out = Reached {
        writes: [None; MOST_LEFT],
        anywhere: false,
        cut: None,
        hypotheses: HypothesisSet::EMPTY,
    };
    let left = &summary.left;
    if left.is_empty() {
        return Ok(out);
    }
    // What every position of the caller rests on after the call. An address that rests on anything
    // else would take a value away by a name that it does not have.
    let stack = state.reg(ESP).hypotheses().union(summary.stack_hypotheses);
    let shared = stack.union(SHARED);
    let known = |value: Value| match value.kind() {
        Kind::Entry { reg: ESP, delta } if value.hypotheses().is_subset(shared) => {
            Some((delta, value.hypotheses()))
        }
        _ => None,
    };
    // From before the call puts the return address.
    let esp = known(state.reg(ESP)).and_then(|(esp, rests)| Some((esp.checked_sub(4)?, rests)));
    let base = match left.base() {
        Received::Register(ESP) => esp,
        Received::Register(reg) => known(state.reg(reg)),
        Received::Argument(at) => {
            pay(search_work(keys.len()) + JOIN_WORK)?;
            let slot = |esp: i32| keys.binary_search(&esp.checked_add(at)?).ok();
            match esp.and_then(|(esp, _)| slot(esp)) {
                // It lists what the ESP of the call rests on too, as any load by it.
                Some(slot) => {
                    let value = state.slot_paid(slot, keys, &mut &mut *pay)?;
                    known(value.assuming(state.reg(ESP).hypotheses()))
                }
                None => None,
            }
        }
        Received::Record => None,
    };
    // A write by an ESP that nobody can tell is still in the stack of the caller. The arguments that
    // the callee removes are its own.
    let own = match summary.stack {
        StackDelta::CalleePops(bytes) => 4 + i32::from(bytes),
        StackDelta::Unknown | StackDelta::LinksFrame => 4,
    };
    let lost = left.base() == Received::Register(ESP)
        && esp.is_none()
        && left.writes().iter().any(|write| write.disp >= own);
    // Without a place the base is not known either.
    let unknown = left.writes().is_empty() || left.base() == Received::Record;
    out.cut = left.cut.filter(|_| unknown || lost || base.is_some());
    out.anywhere = lost || out.cut.is_some();
    if let Some((base, rests)) = base {
        out.hypotheses = rests;
        for (out, write) in out.writes.iter_mut().zip(left.writes()) {
            let at = base.checked_add(write.disp);
            *out = at.map(|at| Written {
                at,
                value: write.value,
            });
        }
    }
    #[cfg(test)]
    LEFT_PLACES.with(|count| count.set(count.get() + out.writes.iter().flatten().count()));
    Ok(out)
}
