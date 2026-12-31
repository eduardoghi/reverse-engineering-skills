//! What a body leaves in memory for certain, told by what it received.
//!
//! A caller supposes that a routine leaves its variables and its objects as they were. The body
//! denies that when, on every path to every return, the last value of a place is a known number or
//! something that it received, with a known number added to it.
//! The places are the dwords at a distance from what a register or a stack argument had at the
//! entry, and from ESP above the return address. A wider write is one in each of its dwords.
//!
//! What may have changed a place takes it out. That is a call, a write through an address that is
//! not told by the same register or argument, one of other than a whole dword, one that may not
//! happen and one of a value that is not known, so a body that puts back what was there leaves
//! nothing. A jump to other code ends the body as a return does, since that code keeps the frame of
//! its caller by the convention, as any routine that is called. An address or a value that holds
//! only under a hypothesis is not known, unless it is one that every caller supposes of its own
//! frame after the call, as that the routines called follow the convention. The frame of the body,
//! the variables of the module and the block of the thread are other places.
//!
//! # In the frame of the caller
//!
//! A call puts each number in the position of the frame that it falls in, as a store of the caller
//! would, when the caller has there an address of its frame that rests on no hypothesis
//! ([`written`]). The number of another object of the same class is another value too.

use super::domain::{
    self, Arena, EAX, EBP, ECX, EDX, ESP, GPRS, Gpr, Kind, OriginKind, Part, Sets, Value,
};
use super::hypotheses::{Hypothesis, HypothesisSet};
use super::solve::{JOIN_WORK, STEP_WORK, charge_budget};
use super::state::{Keys, State, search_work, spend};
use super::transfer::{
    self, Also, BinOp, Cx, Mem, NO_REG, Op, Place as Spot, Segment, Src, UNKNOWN_BASE, View,
};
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

/// A value that a routine leaves for certain.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Put {
    Number(u32),
    /// What it received, plus this distance.
    Received(Received, i32),
}

/// What a routine leaves at a distance from what it received.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Write {
    pub disp: i32,
    /// How many bytes it changes from there, in each dword the fewest when the paths differ.
    pub size: u8,
    /// The dword that it leaves. `None` when it is one of some numbers, no dword, or what an
    /// instruction that only writes puts there.
    pub value: Option<Put>,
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
            size: 0,
            value: None,
        }; MOST_LEFT],
        cut: None,
    };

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

/// The bytes of a dword.
const DWORD: u8 = 4;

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
    /// What it leaves there for certain, `Some(None)` when nothing tells which value or it is of no
    /// dword.
    value: Option<Option<Put>>,
    /// The load that gave the address of a place of [`Received::Record`], if that is what it read,
    /// and the one that gave a value of it.
    records: [Option<u32>; 2],
}

impl Touch {
    /// It by the dwords that it changes for certain, each one a place, so that another write over one
    /// of them leaves the others. One that may not change them stays whole.
    fn dwords(self) -> impl Iterator<Item = Self> {
        let place = self.place.filter(|_| self.value.is_some());
        let size = if place.is_some() { self.size } else { 0 };
        let dwords = (0..size.max(1)).step_by(DWORD.into());
        dwords.map(move |from| match place {
            Some(Place { base, disp }) => {
                let disp = disp.wrapping_add(from.into());
                Self {
                    place: Some(Place { base, disp }),
                    size: DWORD.min(size - from),
                    ..self
                }
            }
            None => self,
        })
    }
}

/// The most places that `op` writes in, by its dwords.
fn most_places(op: &Op) -> usize {
    let size = match *op {
        _ if !touches(op) => return 0,
        Op::Store { mem, .. }
        | Op::XchgMem { mem, .. }
        | Op::Generic {
            store: Some(mem), ..
        }
        | Op::Pop {
            store: Some(mem), ..
        } => mem.size,
        _ => DWORD,
    };
    usize::from(size.div_ceil(DWORD).max(1))
}

/// What the writes of known values leave in a place.
#[derive(Clone, Copy, Debug)]
enum Values {
    None,
    One(Put),
    /// So many bytes, the fewest when the paths differ, of one of some numbers, of no dword or of
    /// what an instruction that only writes puts there.
    Numbers(u8),
    /// One of some values, and what the routine received may be one, so a caller cannot tell it
    /// from what was there.
    Any,
}

impl Values {
    /// With what `touch` leaves there too.
    fn with(self, touch: &Touch) -> Self {
        let size = match self {
            Self::Numbers(size) => size.min(touch.size),
            _ => touch.size,
        };
        match (self, touch.value) {
            (Self::None, Some(Some(value))) => Self::One(value),
            (Self::One(one), Some(Some(value))) if one == value => self,
            (
                Self::None | Self::One(Put::Number(_)) | Self::Numbers(_),
                Some(None | Some(Put::Number(_))),
            ) => Self::Numbers(size),
            _ => Self::Any,
        }
    }

    /// What the summary says of it, with its bytes.
    fn told(self) -> Option<(u8, Option<Put>)> {
        match self {
            Self::One(value) => Some((DWORD, Some(value))),
            Self::Numbers(size) => Some((size, None)),
            Self::None | Self::Any => None,
        }
    }
}

/// What an operation does to the places, which are in the order of their base and distance.
#[derive(Clone, Copy, Debug, Default)]
struct Reach {
    block: u32,
    /// The places of its base. It may change every other one.
    own: (u16, u16),
    /// Of those, the ones that it changes.
    near: (u16, u16),
    /// The one where it leaves a known value.
    known: Option<u16>,
}

impl Reach {
    fn of(touch: &Touch, places: &[Place]) -> Self {
        let block = touch.block;
        let Some(at) = touch.place else {
            return Self {
                block,
                ..Self::default()
            };
        };
        let before = |disp: i64| {
            let least = |place: &Place| (place.base, i64::from(place.disp)) < (at.base, disp);
            places.partition_point(|place| {
                spend(1);
                least(place)
            }) as u16
        };
        let disp = i64::from(at.disp);
        let own = (before(i64::MIN), before(i64::MAX));
        let near = match touch.size {
            0 => own,
            size => (before(disp - 3), before(disp + i64::from(size))),
        };
        let known = touch
            .value
            .map(|_| before(disp))
            .filter(|&found| places.get(usize::from(found)) == Some(&at));
        Self {
            block,
            own,
            near,
            known,
        }
    }

    /// Does it to `kept`, which has the places from `first` on.
    fn apply(&self, kept: &mut Kept, first: usize) {
        let bits = |(from, to): (u16, u16)| {
            let below = |end: u16| match usize::from(end).saturating_sub(first) {
                BATCH.. => u64::MAX,
                end => (1 << end) - 1,
            };
            below(to) & !below(from)
        };
        kept.touch(!bits(self.own) | bits(self.near), false);
        if let Some(at) = self.known {
            kept.touch(bits((at, at + 1)), true);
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
    let stores = program.ops.iter().map(most_places).sum::<usize>();
    charge_budget(budget, program.ops.len() as u64)?;
    if stores == 0 {
        return Ok(Left::NOTHING);
    }
    let blocks = program.blocks.len() * (size_of::<Kept>() + size_of::<u32>());
    let room = stores * (size_of::<Touch>() + size_of::<Place>());
    let room = room + blocks + program.ops.len() * size_of::<u32>();
    let each = size_of::<Values>() + size_of::<(Place, (u8, Option<Put>))>();
    let room = room + stores * size_of::<Reach>() + stores.min(PLACES) * each;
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
                changes: &program.changes,
                arena: Arena::Reading(sets),
                pay: &mut pay,
                ranks: None,
            };
            let mut state = transfer::start(&states[at], &mut cx)?;
            let mut near = Near::default();
            for (op, &site) in program.ops(block).iter().zip(program.sites(block)) {
                records.see(&state, op, site, sets);
                if touches(op)
                    && let Some(touch) = touch(&state, &near, op, site, at as u32, &mut cx)?
                {
                    touched.extend(touch.dwords());
                }
                near.step(&state, op);
                transfer::apply(&mut state, op, site, &mut cx)?;
            }
            // The code after the jump would not return to the caller. A call leaves the place in the
            // frame unknown, and the jump is taken to find the return address as a `ret` is.
            let entry = Kind::Entry { reg: ESP, delta: 0 };
            let esp = state.reg(ESP).kind();
            if block.jumps_out && esp != entry && !matches!(esp, Kind::TopF) {
                return Ok(Left::NOTHING);
            }
        }
        debug_assert!(touched.len() <= stores, "more places than were reserved");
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
        charge_budget(budget, sort_work(places.len()))?;
        places.sort_unstable_by_key(|place| (place.base, place.disp));
        // The five searches of each one, and what it does to the places of a batch.
        let batches = places.len().div_ceil(BATCH) as u64;
        let each = 5 * search_work(places.len()) + batches;
        charge_budget(budget, each * touched.len() as u64)?;
        let mut reaches = Vec::with_capacity(stores);
        // What the writes of a known value leave in each one, and the bytes that all of them write,
        // whether or not each write reaches a return.
        let mut values = vec![Values::None; places.len()];
        for touch in &touched {
            let reach = Reach::of(touch, &places);
            if let Some(at) = reach.known {
                let value = &mut values[usize::from(at)];
                *value = value.with(touch);
            }
            reaches.push(reach);
        }
        let mut found: Vec<(Place, (u8, Option<Put>))> = Vec::with_capacity(places.len());
        for (batch, some) in places.chunks(BATCH).enumerate() {
            let first = batch * BATCH;
            let mut blocks = vec![Kept::default(); program.blocks.len()];
            for reach in &reaches {
                reach.apply(&mut blocks[reach.block as usize], first);
            }
            let kept = kept(budget, program, states, blocks, some.len())?;
            let left = (0..some.len()).filter(|at| kept >> at & 1 != 0);
            found.extend(left.filter_map(|at| Some((some[at], values[first + at].told()?))));
        }
        charge_budget(budget, sort_work(found.len()))?;
        found.sort_unstable_by_key(|(place, _)| place.order());
        for (place, (size, value)) in found {
            let count = usize::from(left.count);
            debug_assert!(count == 0 || left.base == place.base);
            left.base = place.base;
            // The next bytes of a write that tells no value, as of a wider one, are of the same.
            if let Some(last) = left.writes[..count].last_mut()
                && last.value.is_none()
                && value.is_none()
                && i64::from(last.disp) + i64::from(last.size) == i64::from(place.disp)
                && let Some(all) = last.size.checked_add(size)
            {
                last.size = all;
                continue;
            }
            if count == MOST_LEFT {
                left.cut = Some(CEILING);
                break;
            }
            left.writes[count] = Write {
                disp: place.disp,
                size,
                value,
            };
            left.count += 1;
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
        let search = 2 * search_work(self.loads.len());
        charge_budget(budget, search * touched.len() as u64)?;
        for touch in touched {
            let other = |site: Option<u32>| {
                site.is_some_and(|site| self.written || self.loads.binary_search(&site).is_err())
            };
            let [place, value] = touch.records.map(other);
            if place {
                touch.place = None;
            }
            if place || value {
                touch.value = None;
            }
        }
        Ok(())
    }
}

/// Whether some place may have a known value at every reached return or jump out, by the shape of
/// the instructions alone. Most bodies end each path with a call or with values that they load, and
/// are not read further.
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
        let of = |has: fn(Kind) -> bool| {
            let regs = (0..GPRS as u8).filter(|&reg| has(state.reg(reg).kind()));
            regs.fold(0, |all, reg| all | 1 << reg)
        };
        let mut numbers = of(|kind| matches!(kind, Kind::Const(_) | Kind::Set(_)));
        let mut addresses = Addresses {
            regs: of(|kind| received(kind).is_some()),
            frame: [ESP, EBP].map(|reg| match state.reg(reg).kind() {
                Kind::Entry { reg: ESP, delta } => Some(delta),
                _ => None,
            }),
        };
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
                // The word may have been there before the block.
                Op::Pop { store: Some(_), .. } => blocks[at].touch(1, true),
                _ if only_writes(op).is_some() => blocks[at].touch(1, true),
                _ if addresses.puts(op) => blocks[at].touch(1, true),
                _ => {}
            }
            addresses.step(op);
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

/// The registers that may have an address told by what the routine received, by the shape of the
/// instructions alone.
struct Addresses {
    regs: u8,
    /// How far ESP and EBP are from the ESP of the entry.
    frame: [Option<i32>; 2],
}

impl Addresses {
    fn offset(&self, reg: Gpr) -> Option<i32> {
        match reg {
            ESP => self.frame[0],
            EBP => self.frame[1],
            _ => None,
        }
    }

    /// Whether `op` puts one of them out of the frame of the routine.
    fn puts(&self, op: &Op) -> bool {
        let (mem, src) = match *op {
            Op::Store { mem, src } => (mem, src),
            Op::XchgMem { reg, mem } => (mem, Src::Reg(reg)),
            Op::Push {
                src: Some(src),
                delta,
            } if self.offset(ESP).is_some() => (Mem::stack(delta, 4), src),
            _ => return false,
        };
        let Src::Reg(view) = src else { return false };
        let at = self.offset(mem.base).filter(|_| mem.index == NO_REG);
        self.regs >> view.reg & 1 != 0 && at.is_none_or(|at| at.saturating_add(mem.disp as i32) > 0)
    }

    fn step(&mut self, op: &Op) {
        let has = |regs: u8, reg: Gpr| usize::from(reg) < GPRS && regs >> reg & 1 != 0;
        let [esp, ebp] = self.frame;
        let moved = |at: Option<i32>, by: i32| at.and_then(|at| at.checked_add(by));
        // The register that has one now, and how far that is from the ESP of the entry.
        let now = match *op {
            Op::Move {
                dst,
                src: Src::Reg(view),
            } if has(self.regs, view.reg) => Some((dst.reg, self.offset(view.reg))),
            Op::Move {
                dst,
                src: Src::Load(mem),
            } if mem.segment == Segment::Fs || self.offset(mem.base).is_some() => {
                Some((dst.reg, None))
            }
            Op::Lea {
                dst, base, disp, ..
            } if has(self.regs, base) => Some((dst, moved(self.offset(base), disp as i32))),
            Op::Binary {
                op: sign @ (BinOp::Add | BinOp::Sub),
                dst,
                src: Src::Imm(number),
            } if has(self.regs, dst.reg) => {
                let by = match sign {
                    BinOp::Sub => number.wrapping_neg(),
                    _ => number,
                };
                Some((dst.reg, moved(self.offset(dst.reg), by as i32)))
            }
            Op::Push { delta, .. } | Op::PushAll { delta } | Op::Pop { delta, .. } => {
                Some((ESP, moved(esp, delta)))
            }
            Op::Leave => Some((ESP, moved(ebp, 4))),
            _ => None,
        };
        let lost = match op {
            Op::Call { .. } => 1 << EAX | 1 << ECX | 1 << EDX,
            _ => op.written(),
        };
        self.regs &= !lost;
        if lost >> EBP & 1 != 0 {
            self.frame[1] = None;
        }
        if lost >> ESP & 1 != 0 || matches!(op, Op::Call { .. }) {
            self.frame[0] = None;
        }
        self.regs |= 1 << ESP;
        if let Some((reg, at)) = now {
            self.regs |= 1 << reg;
            match reg {
                ESP => self.frame[0] = at,
                EBP => self.frame[1] = at,
                _ => {}
            }
        }
    }
}

/// Whether `op` may write in memory.
pub(super) fn touches(op: &Op) -> bool {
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

/// Where `op` writes a value of its own, as `stosd`, `movd` and `fstp` do, without a load that could
/// bring what was there.
fn only_writes(op: &Op) -> Option<Mem> {
    match *op {
        Op::Generic {
            also: also @ (Also::Nothing | Also::Steps(_)),
            incomplete: false,
            load: None,
            store,
            ..
        } => store.filter(|mem| also == Also::Nothing || mem.size != 0),
        _ => None,
    }
}

/// The number that `value` is, `Some(None)` when it is one of some.
fn number(value: Value, sets: &Sets) -> Option<Option<u32>> {
    if !value.hypotheses().is_subset(SHARED) {
        return None;
    }
    match value.kind() {
        Kind::Const(number) => Some(Some(number)),
        Kind::Set(set) => {
            let mut atoms = sets.atoms(set).iter();
            atoms
                .all(|one| matches!(one.kind(), Kind::Const(_)))
                .then_some(None)
        }
        _ => None,
    }
}

/// What the instruction `op` at `site` does in `state`, `None` when it only writes in the frame of
/// the body.
fn touch(
    state: &State,
    near: &Near,
    op: &Op,
    site: u32,
    block: u32,
    cx: &mut Cx<'_>,
) -> Result<Option<Touch>, Exhaustion> {
    let popped = match *op {
        Op::Pop { store: Some(_), .. } => Some(transfer::load(state, Mem::stack(0, 4), site, cx)?),
        _ => None,
    };
    Ok(touch_of(state, near, op, popped, block, cx.arena.sets()))
}

/// [`touch`], where a `pop` brings the value `popped`.
fn touch_of(
    state: &State,
    near: &Near,
    op: &Op,
    popped: Option<Value>,
    block: u32,
    sets: &Sets,
) -> Option<Touch> {
    let anywhere = Touch {
        block,
        place: None,
        size: 0,
        value: None,
        records: [None; 2],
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
    let mut from = None;
    let value = match (src, popped) {
        (Some(Src::Imm(value)), _) => Some(Some(Put::Number(value))),
        (Some(Src::Reg(view)), _) if view.part == Part::Full => {
            let value = state.reg(view.reg);
            from = near.of(state, view.reg);
            match from {
                Some((_, disp)) => Some(Some(Put::Received(Received::Record, disp))),
                None => told(value, sets),
            }
        }
        // A part of an address that it received may be what was there.
        (Some(Src::Reg(view)), _) => number(state.reg(view.reg), sets).map(|_| None),
        (_, Some(popped)) => number(popped, sets).map(|one| one.map(Put::Number)),
        _ => only_writes(op).map(|_| None),
    };
    // What was there before.
    let same = Put::Received(Received::Argument(disp), 0);
    let value = value.filter(|&value| base != Received::Register(ESP) || value != Some(same));
    Some(Touch {
        block,
        place: Some(Place { base, disp }),
        size: mem.size,
        value: value
            .filter(|_| mem.size != 0)
            .map(|value| value.filter(|_| mem.size == DWORD)),
        records: [record, from.map(|(site, _)| site)],
    })
}

/// What the summary may say that `value` is, `Some(None)` when it is one of some numbers.
fn told(value: Value, sets: &Sets) -> Option<Option<Put>> {
    if let Some(number) = number(value, sets) {
        return Some(number.map(Put::Number));
    }
    let known = value.hypotheses().is_subset(SHARED);
    let (from, disp) = received(value.kind()).filter(|_| known)?;
    Some(Some(Put::Received(from, disp)))
}

/// What the routine received that `kind` is, and the distance from it.
fn received(kind: Kind) -> Option<(Received, i32)> {
    match kind {
        Kind::Entry { reg, delta } => Some((Received::Register(reg), delta)),
        Kind::Arg { offset, delta } => Some((Received::Argument(offset), delta)),
        _ => None,
    }
}

/// The registers that the block leaves at a distance from what a load gave, with its instruction,
/// which the states do not have.
#[derive(Clone, Copy, Debug, Default)]
struct Near([Option<(u32, i32)>; GPRS]);

impl Near {
    fn of(&self, state: &State, reg: Gpr) -> Option<(u32, i32)> {
        let loaded = || match state.reg(reg).kind() {
            Kind::Origin {
                site,
                kind: OriginKind::Load,
                ..
            } => Some((site, 0)),
            _ => None,
        };
        self.0.get(usize::from(reg)).copied()?.or_else(loaded)
    }

    /// Goes past `op`, which runs in `state`.
    fn step(&mut self, state: &State, op: &Op) {
        let full = |view: View| view.part == Part::Full;
        let moved = match *op {
            Op::Lea {
                dst,
                base,
                index: NO_REG,
                disp,
                ..
            } => Some((dst, self.of(state, base).zip(Some(disp)))),
            Op::Binary {
                op: sign @ (BinOp::Add | BinOp::Sub),
                dst,
                src: Src::Imm(number),
            } if full(dst) => {
                let more = match sign {
                    BinOp::Sub => number.wrapping_neg(),
                    _ => number,
                };
                Some((dst.reg, self.of(state, dst.reg).zip(Some(more))))
            }
            _ => None,
        };
        if matches!(op, Op::Call { .. }) {
            *self = Self::default();
        }
        for reg in (0..GPRS).filter(|&reg| op.written() >> reg & 1 != 0) {
            self.0[reg] = None;
        }
        if let Some((dst, from)) = moved {
            let from = from.map(|((site, at), more)| (site, at.wrapping_add(more as i32)));
            self.0[usize::from(dst)] = from;
        }
    }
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

/// The places, `count` of them, that have a known value at every reached return or jump out, by
/// their bits, from what each block of `blocks` does to them. A block is read again only when one of
/// them no longer has it at its start.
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
    let returns = returns.filter(|(at, block)| {
        (block.return_pop.is_some() || block.jumps_out) && states[*at].reached()
    });
    let left = returns.fold(None, |left: Option<u64>, (at, _)| {
        Some(left.unwrap_or(all) & blocks[at].end())
    });
    Ok(left.unwrap_or(0))
}

#[cfg(test)]
thread_local! {
    /// How many places of the frame of a caller were found.
    pub(super) static LEFT_PLACES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Bytes of the frame of a caller that a call leaves with another value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Written {
    /// From the ESP of the entry of the caller.
    pub at: i32,
    pub size: u8,
    /// `None` when the callee leaves one of some numbers, or no dword.
    pub value: Option<Value>,
}

/// What a call does to the frame of the caller by what its callee leaves.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Reached {
    /// What the base of the summary is, by the ESP of the entry of the caller.
    pub base: Option<i32>,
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
        base: None,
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
        out.base = Some(base);
        for (out, write) in out.writes.iter_mut().zip(left.writes()) {
            let Some(at) = base.checked_add(write.disp) else {
                continue;
            };
            let value = match write.value {
                Some(Put::Number(number)) => Some(Value::constant(number)),
                Some(Put::Received(from, more)) => {
                    // Any other may be what is there.
                    let value = given(state, from, more, keys, &mut *pay)?;
                    let known = value.filter(is_known);
                    pay(search_work(keys.len()) + JOIN_WORK)?;
                    let there = match keys.binary_search(&at) {
                        Ok(slot) => Some(state.slot_paid(slot, keys, &mut &mut *pay)?),
                        Err(_) => None,
                    };
                    let same = |one: &Value| there.is_some_and(|there| there.kind() == one.kind());
                    let Some(value) = known.filter(|value| !same(value)) else {
                        continue;
                    };
                    Some(value)
                }
                None => None,
            };
            *out = Some(Written {
                at,
                size: write.size,
                value,
            });
        }
    }
    #[cfg(test)]
    LEFT_PLACES.with(|count| count.set(count.get() + out.writes.iter().flatten().count()));
    Ok(out)
}

/// Whether a caller can tell `value` from the object or the class that was there, as an address of
/// its frame or a number.
fn is_known(value: &Value) -> bool {
    matches!(value.kind(), Kind::Const(_) | Kind::Entry { reg: ESP, .. })
}

#[cfg(test)]
impl CallSummary {
    /// Without what the callee leaves that a caller in `state` does not know, which it supposes to
    /// be what was there.
    pub(super) fn supposed_in(&self, state: &State, keys: &Keys) -> Self {
        let left = &self.left;
        let known = |write: &&Write| match write.value {
            Some(Put::Received(from, more)) => {
                let value = given(state, from, more, keys, &mut |_| Ok(())).expect("no quota");
                value.as_ref().is_some_and(is_known)
            }
            _ => true,
        };
        let writes: Vec<Write> = left.writes().iter().filter(known).copied().collect();
        let mut out = Self {
            left: Left::of(left.base, &writes, false),
            ..*self
        };
        out.left.cut = left.cut;
        out
    }
}

/// What a callee that is called in `state` received, plus `more`. The record of an exception frame
/// is left to who knows its place.
pub(super) fn given(
    state: &State,
    from: Received,
    more: i32,
    keys: &Keys,
    pay: &mut dyn FnMut(u64) -> Result<(), Exhaustion>,
) -> Result<Option<Value>, Exhaustion> {
    let esp = state.reg(ESP);
    // From before the call puts the return address.
    let entry = Value::new(domain::sub(esp.kind(), Kind::Const(4)), esp.hypotheses());
    let value = match from {
        Received::Register(ESP) => entry,
        Received::Register(reg) => state.reg(reg),
        Received::Argument(at) => {
            pay(search_work(keys.len()) + JOIN_WORK)?;
            let Kind::Entry { reg: ESP, delta } = entry.kind() else {
                return Ok(None);
            };
            let slot = delta.checked_add(at);
            let Some(slot) = slot.and_then(|at| keys.binary_search(&at).ok()) else {
                return Ok(None);
            };
            let value = state.slot_paid(slot, keys, &mut &mut *pay)?;
            value.assuming(esp.hypotheses())
        }
        Received::Record => return Ok(None),
    };
    if more == 0 {
        return Ok(Some(value));
    }
    let kind = domain::add(value.kind(), Kind::Const(more as u32));
    Ok(Some(Value::new(kind, value.hypotheses())))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dataflow::tests::interpreter::Random;

    /// What `touch` does to the dword at `place`, read from the two alone. That is nothing, or to
    /// leave a known value there or another.
    fn on(touch: &Touch, place: Place) -> Option<bool> {
        let Some(own) = touch.place.filter(|own| own.base == place.base) else {
            return Some(false);
        };
        let written = i64::from(own.disp)..i64::from(own.disp) + i64::from(touch.size);
        let dword = i64::from(place.disp)..i64::from(place.disp) + 4;
        let apart = written.end <= dword.start || dword.end <= written.start;
        match apart && touch.size != 0 {
            true => None,
            false => Some(own == place && touch.value.is_some()),
        }
    }

    #[test]
    fn the_places_of_a_write_are_the_ones_that_it_reaches() {
        let bases = [
            Received::Register(EAX),
            Received::Argument(4),
            Received::Record,
        ];
        let mut random = Random(7);
        let mut seen = [0; 3];
        for round in 0..300 {
            let ends = [i32::MIN, -8, i32::MAX - 90];
            let mut place = || Place {
                base: bases[random.below(3) as usize],
                disp: ends[random.below(3) as usize] + random.below(90) as i32,
            };
            let mut places: Vec<Place> = (0..1 + round % 150).map(|_| place()).collect();
            let touches: Vec<Touch> = (0..40)
                .map(|at| {
                    let place = if at % 2 == 0 {
                        places[at % places.len()]
                    } else {
                        place()
                    };
                    let size = [0, 1, 2, 4, 4, 8, 32][at % 7];
                    Touch {
                        block: 0,
                        place: (at % 13 != 12).then_some(place),
                        size,
                        value: (size == 4 && places.contains(&place))
                            .then_some(Some(Put::Number(5))),
                        records: [None; 2],
                    }
                })
                .collect();
            places.sort_unstable_by_key(|place| (place.base, place.disp));
            places.dedup();
            for touch in &touches {
                let reach = Reach::of(touch, &places);
                for (batch, some) in places.chunks(BATCH).enumerate() {
                    let mut kept = Kept::default();
                    reach.apply(&mut kept, batch * BATCH);
                    for (bit, &place) in some.iter().enumerate() {
                        let has = |bits: u64| bits >> bit & 1 != 0;
                        let told = has(kept.touched).then(|| has(kept.known));
                        assert_eq!(told, on(touch, place), "{touch:?} at {place:?}");
                        seen[told.map_or(0, |known| 1 + usize::from(known))] += 1;
                    }
                }
            }
        }
        assert!(seen.iter().all(|&count| count > 1000), "{seen:?}");
    }
}
