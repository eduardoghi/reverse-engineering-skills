//! Which operation last changed a stack position before each load of it.
//!
//! [`crate::dataflow::defs`] answers the same question about the registers. Here a position has a
//! definition for each operation that may change it, and what is taken not to change it stays in
//! what the answer rests on ([`Rest`]).
//!
//! | What runs | The position |
//! |---|---|
//! | the function writes its four bytes from a register, a constant or a load | [`LocalSite::Stored`] |
//! | the function writes some of its bytes, or may | [`LocalSite::Touched`] |
//! | ESP goes up to a known place above it | [`LocalSite::Touched`] |
//! | a push or a call with an unknown ESP | stays, with `StackBelowLocals`, unless the function gave its space back |
//! | a call whose callee leaves a known value there | [`LocalSite::Left`] |
//! | a call whose callee leaves more than its summary holds | [`LocalSite::Cut`] |
//! | a call whose callee writes above its arguments, by an ESP that nobody can tell | [`LocalSite::Lost`] |
//! | a write through an address that is not of the frame, or a call | [`LocalSite::Touched`] when exposed, and otherwise stays, with `PrivateLocals` |
//! | a call, after a push wrote it | [`LocalSite::Touched`], since it may be an argument |
//! | a handler starts | [`LocalSite::HandlerEntry`] |
//!
//! # The leaves
//!
//! A register that a load defines holds what the position had, and that is what the register
//! stored there held. [`Local::leaves`] goes on through every store and load that the dataflow
//! places, with the definitions of the register at each store. A way that only comes back to
//! itself adds nothing.
//!
//! # Cost
//!
//! The positions go in batches of at most [`BATCH`], and each one is solved once, for all of its
//! loads. A batch costs a walk over the whole function, and a chain of copies asks for one position
//! at a time. So the search of the leaves completes its batches with other positions that the
//! function reads ([`Unsolved`]), up to 1, 2, 4 and so on until [`BATCH`]. A short chain pays for
//! little more than it asks, and over `n` positions the search never needs more than
//! `7 + n / BATCH` batches, rounded up.
//! What the operations of a block do to a position does not depend on what comes in, so the fixed
//! point visits blocks and not operations.

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use super::classes::{Class, Code, Step};
use super::events::{Event, EventKind, Mover, Spot, Written};
use super::exposure::{BATCH, Exposed, Pass};
use super::space::{Given, Space};
use crate::Va;
use crate::cfg::{CfgResource, search_work, sort_work};
use crate::dataflow::defs::{self, Asked, DEFINITIONS, DefSite, Defined, Definitions};
use crate::dataflow::domain::{ESP, GPRS, Gpr, Part};
use crate::dataflow::hypotheses::{Hypothesis, HypothesisSet};
use crate::dataflow::points::Located;
use crate::dataflow::solve::{self, Meter, Program, VisitOrder, argument_bit, changed_at};
use crate::dataflow::state::{defer, spend};
use crate::dataflow::transfer::{Op, Src};
use crate::locate::Exhaustion;
use crate::program::{ProgramSet, Supposition};
use crate::sorting::{sort_held, sort_held_by_key, sort_room};
use crate::x86::FlowControl;

/// Where the four bytes that a store leaves come from.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum StoredFrom {
    Register(Gpr),
    Constant(u32),
    /// The four bytes that the same instruction reads.
    Memory,
}

/// What last changed a position. Only [`LocalSite::Stored`] tells what it has.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum LocalSite {
    /// What the position had when the function took its space, with what the push that took it
    /// wrote.
    Initial,
    /// What the caller left in an argument.
    Argument,
    /// What the position has when the handler at the address starts.
    HandlerEntry(Va),
    /// The instruction at the address wrote the four bytes.
    Stored(Va, StoredFrom),
    /// The callee of the call at the address left another value there ([`crate::dataflow::left`]),
    /// where the place rests on the hypotheses of these bits. The address has 32 bits, as the ones
    /// of the files, so that this variant is no larger than the others.
    Left(u32, u8),
    /// The callee of the call at the address may have changed it, in a place that the limit left out
    /// of its summary. The address has 32 bits, as in `Left`.
    Cut(u32, CfgResource),
    /// The callee of the call at the address may have changed it, since it writes in the stack of the
    /// function, which does not know its own ESP there. The address has 32 bits, as in `Left`.
    Lost(u32),
    /// The instruction at the address may have changed some of them.
    Touched(Va),
}

/// Where a loaded value was before it went through the stack.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum Leaf {
    Local(LocalSite),
    /// What this definition of a register left there.
    Register(DefSite),
}

/// What an answer rests on.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct Rest {
    pub hypotheses: HypothesisSet,
    pub program: ProgramSet,
    /// The load asked is reached only if a call that may not return returns, or a store of a
    /// register that the leaves go through is. Nothing here tells that of a load between them, nor
    /// of a definition in one of the paths.
    pub needs_return: bool,
    /// Some part of it was in another position before.
    pub moved: bool,
}

impl Rest {
    const NOTHING: Rest = Rest {
        hypotheses: HypothesisSet::EMPTY,
        program: ProgramSet::EMPTY,
        needs_return: false,
        moved: false,
    };

    fn on(hypotheses: HypothesisSet) -> Rest {
        Rest {
            hypotheses,
            ..Rest::NOTHING
        }
    }

    fn supposing(self, supposition: Supposition) -> Rest {
        Rest {
            program: self.program.union(ProgramSet::of(supposition)),
            ..self
        }
    }

    fn assuming(self, hypothesis: Hypothesis) -> Rest {
        Rest {
            hypotheses: self.hypotheses.with(hypothesis),
            ..self
        }
    }

    pub(crate) fn union(self, other: Rest) -> Rest {
        Rest {
            hypotheses: self.hypotheses.union(other.hypotheses),
            program: self.program.union(other.program),
            needs_return: self.needs_return || other.needs_return,
            moved: self.moved || other.moved,
        }
    }
}

/// Up to [`DEFINITIONS`] distinct sorted items and what they rest on. With more of them it keeps
/// nothing, so the order in which the paths came does not matter.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Few<T> {
    items: [Option<T>; DEFINITIONS],
    /// Above [`DEFINITIONS`] when there are more.
    len: u8,
    pub rest: Rest,
}

impl<T: Copy + Ord> Few<T> {
    const NONE: Few<T> = Few {
        items: [None; DEFINITIONS],
        len: 0,
        rest: Rest::NOTHING,
    };
    const UNKNOWN: Few<T> = Few {
        len: DEFINITIONS as u8 + 1,
        ..Few::NONE
    };

    fn one(item: T, rest: Rest) -> Few<T> {
        let mut few = Few::NONE;
        few.items[0] = Some(item);
        few.len = 1;
        few.rest = rest;
        few
    }

    /// The items, none when there are more than it lists.
    pub(crate) fn iter(&self) -> impl Iterator<Item = T> + use<T> {
        self.items.into_iter().flatten()
    }

    pub(crate) fn is_unknown(&self) -> bool {
        usize::from(self.len) > DEFINITIONS
    }

    #[cfg(test)]
    pub(crate) fn single(&self) -> Option<T> {
        self.items[0].filter(|_| self.len == 1)
    }

    fn and(self, rest: Rest) -> Few<T> {
        if self.is_unknown() {
            return self;
        }
        Few {
            rest: self.rest.union(rest),
            ..self
        }
    }

    fn add(&mut self, item: T) {
        spend(1);
        if self.is_unknown() {
            return;
        }
        let len = usize::from(self.len);
        let at = self.items[..len].partition_point(|&one| one < Some(item));
        if at < len && self.items[at] == Some(item) {
            return;
        }
        if len == DEFINITIONS {
            *self = Few::UNKNOWN;
            return;
        }
        self.items[at..=len].rotate_right(1);
        self.items[at] = Some(item);
        self.len += 1;
    }

    /// The items of both. At most [`JOIN_WORK`].
    fn join(&self, other: &Few<T>) -> Few<T> {
        spend(1);
        if self.is_unknown() || other.is_unknown() {
            return Few::UNKNOWN;
        }
        let mut out = *self;
        for item in other.iter() {
            out.add(item);
        }
        out.and(other.rest)
    }

    /// At most [`JOIN_WORK`].
    fn map<U: Copy + Ord>(&self, of: impl FnMut(T) -> U) -> Few<U> {
        spend(1);
        if self.is_unknown() {
            return Few::UNKNOWN;
        }
        let mut out = Few::NONE;
        for item in self.iter().map(of) {
            out.add(item);
        }
        out.and(self.rest)
    }
}

/// One unit and one per item of a side.
const JOIN_WORK: u64 = 1 + DEFINITIONS as u64;

/// What a load finds in its position.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Local {
    /// The offset of the position from the entry stack pointer.
    pub position: i32,
    pub sites: Few<LocalSite>,
    /// Where the value came from, or the quota that stopped the search.
    pub leaves: Result<Few<Leaf>, Exhaustion>,
}

/// A definition as a number, its place and two marks. Place 0 is the entry of the function, then
/// come the entry of each block as a handler and each operation of the program. The limits of a
/// flow keep it far below `u32`.
type Id = u32;

/// The operation wrote the four bytes from something that has a name.
const STORED: Id = 1;
/// A push wrote the position, and a callee may take it for an argument.
const PUSHED: Id = 2;
const MARKS: Id = 4;

fn handler(block: usize) -> Id {
    (1 + block as Id) * MARKS
}

fn operation(blocks: usize, op: u32) -> Id {
    (1 + blocks as Id + op) * MARKS
}

/// What a position has after some operations of a block. Without a definition of its own it has
/// what came in, where what a push wrote is now of the last `call`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Held {
    id: Option<Id>,
    call: Option<Id>,
    rest: Rest,
}

impl Held {
    const ENTRY: Held = Held {
        id: None,
        call: None,
        rest: Rest::NOTHING,
    };

    /// The operation `id` does `change` to the position.
    fn apply(&mut self, id: Id, change: Change) {
        match change {
            Change::Keep(rest) => self.rest = self.rest.union(rest),
            Change::Pass(rest) => {
                match self.id {
                    Some(held) if held & PUSHED != 0 => self.id = Some(id | PUSHED),
                    Some(_) => {}
                    None => self.call = Some(id),
                }
                self.rest = self.rest.union(rest);
            }
            Change::Define(marks, rest) => {
                *self = Held {
                    id: Some(id | marks),
                    call: None,
                    rest,
                }
            }
        }
    }

    /// What it has in a block where `entry` came in. At most [`JOIN_WORK`].
    fn of(&self, entry: &Few<Id>) -> Few<Id> {
        match (self.id, self.call) {
            (Some(id), _) => Few::one(id, self.rest),
            (None, None) => entry.and(self.rest),
            (None, Some(call)) => entry
                .map(|id| if id & PUSHED != 0 { call | PUSHED } else { id })
                .and(self.rest),
        }
    }
}

/// What an event does to a position.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Change {
    Keep(Rest),
    /// The same for a callee, which may still change what a push left there.
    Pass(Rest),
    /// The marks of the definition.
    Define(Id, Rest),
}

/// A function and what the other parts of the pass say of it.
pub(crate) struct Frame<'a> {
    code: Code<'a>,
    space: &'a Space,
    pass: &'a Pass<'a>,
    /// Address of the image, for the names.
    base: u64,
    /// The function moves ESP to a place that nothing tells, so a push may be anywhere after.
    wanders: bool,
    events: u64,
}

impl<'a> Frame<'a> {
    pub(crate) fn new(
        code: Code<'a>,
        space: &'a Space,
        pass: &'a Pass<'a>,
        base: u64,
        meter: &mut dyn Meter,
    ) -> Result<Self, Exhaustion> {
        let (mut wanders, mut events) = (false, 0);
        for block in code.reached() {
            let here = code.events.of(block);
            meter.charge(1 + here.len() as u64)?;
            spend(1 + here.len() as u64);
            events += here.len() as u64;
            wanders |= here.iter().any(|event| {
                let stack = matches!(
                    event.kind,
                    EventKind::Stack {
                        to: None,
                        by: Mover::Other,
                        ..
                    }
                );
                stack
            });
        }
        Ok(Frame {
            code,
            space,
            pass,
            base,
            wanders,
            events,
        })
    }

    fn va(&self, op: u32) -> Va {
        Va(self.base + u64::from(self.code.program.sites[op as usize]))
    }

    /// Bytes that everything which came before still holds.
    fn held(&self) -> u64 {
        self.pass.held()
    }

    /// The name of the definition `id` of `position`.
    fn site(&self, id: Id, position: i32) -> LocalSite {
        let blocks = &self.code.program.blocks;
        let place = (id / MARKS) as usize;
        match place.checked_sub(1) {
            None if position >= 4 => LocalSite::Argument,
            None => LocalSite::Initial,
            Some(block) if block < blocks.len() => {
                LocalSite::HandlerEntry(self.va(blocks[block].first_op))
            }
            Some(place) => {
                let op = (place - blocks.len()) as u32;
                self.change(op, position, id & STORED != 0)
            }
        }
    }

    /// What `op` does to the four bytes of `position`, which it writes whole from one place only when
    /// `stored`.
    fn change(&self, op: u32, position: i32, stored: bool) -> LocalSite {
        let at = self.va(op);
        let calls = matches!(self.code.program.ops[op as usize], Op::Call { .. });
        let mut site = LocalSite::Touched(at);
        for event in self.code.events.of_op(op).iter().rev() {
            match event.kind {
                EventKind::Write {
                    spot: Spot::At(written),
                    size: 4,
                    value,
                    ..
                } if written == position => {
                    let from = match value {
                        Written::Register(reg) => StoredFrom::Register(reg),
                        Written::Constant(value) => StoredFrom::Constant(value),
                        Written::Loaded => StoredFrom::Memory,
                        Written::Changed if calls => {
                            return LocalSite::Left(at.0 as u32, event.hypotheses.bits());
                        }
                        Written::Changed => return site,
                    };
                    return if stored {
                        LocalSite::Stored(at, from)
                    } else {
                        site
                    };
                }
                // Of a part of it, or with what is around it.
                EventKind::Write {
                    spot: Spot::At(written),
                    size,
                    value: Written::Changed,
                    pushed: false,
                    ..
                } if calls
                    && i64::from(written) < i64::from(position) + 4
                    && i64::from(position) < i64::from(written) + i64::from(size) =>
                {
                    return LocalSite::Left(at.0 as u32, event.hypotheses.bits());
                }
                EventKind::Write {
                    spot: Spot::Between(start, end),
                    ..
                } if i64::from(start) < i64::from(position) + 4 && position < end => {
                    return LocalSite::Left(at.0 as u32, event.hypotheses.bits());
                }
                EventKind::Call { cut: Some(by), .. } => {
                    site = LocalSite::Cut(at.0 as u32, by);
                }
                EventKind::Call { anywhere: true, .. } => site = LocalSite::Lost(at.0 as u32),
                _ => {}
            }
        }
        site
    }

    /// The position whose four bytes `op` reads.
    fn read(&self, op: u32) -> Option<i32> {
        let events = self.code.events.of_op(op).iter();
        events.map(|event| event.kind).find_map(|kind| match kind {
            EventKind::Read {
                spot: Spot::At(at),
                size: 4,
            } => Some(at),
            _ => None,
        })
    }

    /// The operation and the position of a load whose whole value `site` is.
    fn load(&self, site: DefSite) -> Option<(u32, i32)> {
        let DefSite::Operation(va, reg) = site else {
            return None;
        };
        let program = self.code.program;
        let rva = (va.0 - self.base) as u32;
        let op = program.sites.partition_point(|&site| {
            spend(1);
            site < rva
        });
        let whole = match program.ops[op] {
            Op::Move {
                dst,
                src: Src::Load(_),
            } => dst,
            Op::Pop { dst: Some(dst), .. } => dst,
            _ => return None,
        };
        if whole.reg != reg || whole.part != Part::Full || reg == ESP {
            return None;
        }
        Some((op as u32, self.read(op as u32)?))
    }

    /// Work of [`Frame::read`], [`Frame::stored`] and [`Frame::site`], which look at the events of
    /// one operation.
    fn events_work(&self) -> u64 {
        2 * search_work(self.events as usize) + 17
    }

    /// Work of [`Frame::load`].
    fn load_work(&self) -> u64 {
        search_work(self.code.program.sites.len()) + self.events_work()
    }
}

/// Where an event happens.
struct Point<'s> {
    step: &'s Step<'s, Class>,
    exposed: &'s Exposed,
    /// The function gave back what is below this offset.
    given: Given,
    wanders: bool,
    /// What the areas that the function clears rest on.
    cleanup: HypothesisSet,
    /// The arguments that the operation changes, as [`solve::Changes`] has them.
    changed: u32,
}

impl Point<'_> {
    /// What the position at `position`, of the bit `bit`, rests on past whoever has the
    /// addresses that left. `None` when one of those may reach it.
    fn private(&self, position: i32, bit: u64) -> Option<Rest> {
        let exposed = self.exposed;
        if exposed.all || exposed.positions & bit != 0 {
            return None;
        }
        let mut rest = Rest::on(exposed.hypotheses).supposing(Supposition::PrivateLocals);
        if exposed.spared & bit != 0 {
            rest = rest.supposing(Supposition::UpwardBlocks);
        }
        if exposed.cleaned & bit != 0 {
            let areas = Rest::on(self.cleanup).supposing(Supposition::CleanupBounds);
            rest = rest.union(areas);
        }
        if exposed.lost {
            rest = rest.supposing(Supposition::StackBelowLocals);
        }
        if argument(position) {
            rest = rest.assuming(Hypothesis::NoAlias);
        }
        Some(rest)
    }

    /// The same past a push or a call with an unknown ESP.
    fn above(&self, position: i32) -> Option<Rest> {
        let kept = !self.wanders && i64::from(position) >= self.given.below;
        kept.then(|| Rest::NOTHING.supposing(Supposition::StackBelowLocals))
    }

    fn change(&self, event: &Event, position: i32, bit: u64) -> Change {
        let own = Rest::on(event.hypotheses);
        let keep = |rest: Option<Rest>, by: fn(Rest) -> Change| match rest {
            Some(rest) => by(rest.union(own)),
            None => Change::Define(0, own),
        };
        let at = i64::from(position);
        let covers = |offset: i32, size: u8| {
            let from = i64::from(offset) - at;
            // Without a size the write may go either way.
            size == 0 || (from < 4 && from + i64::from(size) > 0)
        };
        match event.kind {
            EventKind::Write {
                spot,
                size,
                value,
                pushed,
                saves_frame: _,
            } => match spot {
                Spot::At(offset) if covers(offset, size) => {
                    let whole = (offset, size) == (position, 4) && value != Written::Changed;
                    let stored = if whole { STORED } else { 0 };
                    Change::Define(stored | if pushed { PUSHED } else { 0 }, own)
                }
                Spot::Either(low, high) if covers(low, size) || covers(high, size) => {
                    Change::Define(0, own)
                }
                Spot::Between(start, end) if i64::from(start) < at + 4 && position < end => {
                    Change::Define(0, own)
                }
                Spot::At(_) | Spot::Either(..) | Spot::Between(..) => Change::Keep(own),
                Spot::Through { .. } if pushed => keep(self.above(position), Change::Keep),
                Spot::Through {
                    outside: true,
                    regs,
                    ..
                } => {
                    if argument_bit(position, 4) & self.changed != 0 {
                        return Change::Define(0, own);
                    }
                    let through = regs != 0 && argument(position);
                    let own = own.assuming(Hypothesis::PrivateFrame);
                    Change::Keep(if through {
                        own.assuming(Hypothesis::NoAlias)
                    } else {
                        own
                    })
                }
                Spot::Through { regs, from, .. } => {
                    let used = (0..GPRS).filter(|&reg| regs & 1 << reg != 0);
                    let class = used.map(|reg| self.step.before[reg]);
                    let class = class.fold(Class::Foreign, Class::join);
                    let left = self.exposed.positions | self.exposed.spared != 0;
                    let up = from.is_some_and(|from| from >= 0);
                    let hit = match (class, from) {
                        (Class::Near(near), Some(from)) => covers(near.wrapping_add(from), size),
                        // It may be any address of the frame, above or below its block.
                        (Class::Astray, _) => true,
                        _ => false,
                    };
                    if !class.foreign() || hit || (!up && left) {
                        return Change::Define(0, own);
                    }
                    // Nothing shows that it stayed in its block.
                    let moved = left && class != Class::Foreign;
                    let own = if moved {
                        own.supposing(Supposition::UpwardBlocks)
                    } else {
                        own
                    };
                    let keep = |rest: Option<Rest>, by: fn(Rest) -> Change| match rest {
                        Some(rest) => by(rest.union(own)),
                        None => Change::Define(0, own),
                    };
                    keep(self.private(position, bit), Change::Keep)
                }
                Spot::Thread(_) => Change::Keep(Rest::NOTHING),
                Spot::OtherSegment | Spot::Unknown => Change::Define(0, own),
            },
            EventKind::Handover
            | EventKind::Call {
                caller_frame: true, ..
            }
            | EventKind::Call { anywhere: true, .. } => Change::Define(0, own),
            EventKind::Call { esp, pops, .. } => {
                let stack = match (esp.map(i64::from), pops) {
                    (Some(esp), Some(pops)) => {
                        (at >= esp + i64::from(pops)).then_some(Rest::NOTHING)
                    }
                    (Some(esp), None) => {
                        (at >= esp).then(|| Rest::NOTHING.supposing(Supposition::StackBelowLocals))
                    }
                    (None, _) => self.above(position),
                };
                let private = self.private(position, bit);
                let rest = stack.zip(private).map(|(stack, private)| {
                    let rest = stack.union(private);
                    rest.assuming(Hypothesis::AbiAssumed)
                });
                keep(rest, Change::Pass)
            }
            EventKind::Stack {
                from,
                to: Some(to),
                by,
            } if !matches!(by, Mover::Call(_)) && from.is_none_or(|from| from < to) => {
                match at < to.into() {
                    true => Change::Define(0, own),
                    false => Change::Keep(own),
                }
            }
            EventKind::Stack { .. }
            | EventKind::Read { .. }
            | EventKind::Exit { .. }
            | EventKind::Open { .. }
            | EventKind::Close { .. } => Change::Keep(Rest::NOTHING),
        }
    }
}

/// Whether some byte of the position is of what the caller left.
fn argument(position: i32) -> bool {
    position > -4
}

/// A load of four bytes, with what its position has right before it.
#[derive(Clone, Copy, Debug)]
struct Load {
    position: i32,
    op: u32,
    found: Few<Id>,
}

/// The loads of the positions solved, by position and by operation in each batch.
#[derive(Default)]
struct Loads {
    all: Vec<Load>,
    /// Each position solved, sorted, with where its loads are in `all`.
    positions: Vec<(i32, u32, u32)>,
    /// How many times it went over the function.
    batches: u64,
}

impl Loads {
    fn has(&self, position: i32) -> Result<usize, usize> {
        self.positions.binary_search_by(|one| {
            spend(1);
            one.0.cmp(&position)
        })
    }

    /// The index of the load by `op` of the position at `at` of the ones solved.
    fn find(&self, op: u32, at: usize) -> Option<usize> {
        let (_, start, end) = self.positions[at];
        let own = &self.all[start as usize..end as usize];
        let at = own.partition_point(|load| {
            spend(1);
            load.op < op
        });
        own.get(at)
            .filter(|load| load.op == op)
            .map(|_| start as usize + at)
    }

    /// Work of [`Loads::has`] and [`Loads::find`] together.
    fn search_work(&self) -> u64 {
        search_work(self.positions.len()) + search_work(self.all.len())
    }

    fn heap_bytes(&self) -> u64 {
        (self.all.capacity() * size_of::<Load>()
            + self.positions.capacity() * size_of::<(i32, u32, u32)>()) as u64
    }

    /// Solves the sorted `positions`, at most [`BATCH`] and none of them solved before.
    fn solve(
        &mut self,
        frame: &Frame<'_>,
        positions: &[i32],
        priority: &[u64],
        held_before: u64,
        meter: &mut dyn Meter,
    ) -> Result<(), Exhaustion> {
        self.batches += 1;
        let program = frame.code.program;
        let (blocks, count) = (program.blocks.len(), positions.len());
        // The reads of the positions, whose number the first pass over the events tells.
        let search = search_work(count);
        meter.charge(frame.events * search)?;
        let mut reads = 0;
        for event in frame.code.reached().flat_map(|at| frame.code.events.of(at)) {
            reads += usize::from(read_of(event, positions).is_some());
        }
        let cells = blocks * count;
        let bytes = blocks * (2 * size_of::<Exposed>() + size_of::<u64>() + size_of::<bool>())
            + blocks * size_of::<Reverse<(u64, u32)>>()
            + cells * (size_of::<Held>() + size_of::<Few<Id>>())
            + reads * (size_of::<(u32, u32, u32, Held)>() + 2 * size_of::<Load>())
            + 2 * (self.positions.len() + count) * size_of::<(i32, u32, u32)>();
        meter.hold(frame.held() + held_before + 2 * self.heap_bytes() + bytes as u64)?;
        let exposure = frame.pass.expose(positions, meter)?;
        meter.charge(cells as u64 + frame.pass.walk_work(count))?;
        meter.charge(frame.events * (count as u64 + search))?;
        spend(cells as u64);
        let mut held = vec![Held::ENTRY; cells];
        let mut read: Vec<(u32, u32, u32, Held)> = Vec::with_capacity(reads);
        for block in frame.code.reached() {
            let here = &mut held[block * count..][..count];
            let mut given = frame.space.entry(block);
            frame
                .pass
                .walk(&exposure, block, positions, |step, exposed, after| {
                    for event in step.events {
                        if let Some(index) = read_of(event, positions) {
                            let mut now = here[index];
                            now.rest = now.rest.union(Rest::on(event.hypotheses));
                            read.push((index as u32, step.op, block as u32, now));
                        }
                    }
                    let point = Point {
                        step,
                        exposed,
                        given,
                        wanders: frame.wanders,
                        cleanup: frame.pass.cleanup_hypotheses(),
                        changed: match program.changes.is_empty() {
                            true => 0,
                            false => changed_at(&program.changes, program.sites[step.op as usize]),
                        },
                    };
                    let id = operation(blocks, step.op);
                    for event in step.events {
                        spend(count as u64);
                        for (index, (held, &position)) in here.iter_mut().zip(positions).enumerate()
                        {
                            held.apply(id, point.change(event, position, 1 << index));
                        }
                    }
                    given = after;
                });
        }
        let entry = visit(program, &held, count, priority, meter)?;
        meter.charge(sort_work(reads) + reads as u64 * JOIN_WORK)?;
        // In the room of the loads that go on to `all`.
        const {
            assert!(size_of::<(u32, u32, u32, Held)>() <= 4 * size_of::<Load>());
        }
        sort_held_by_key(&mut read, |&(index, op, ..)| (index, op));
        // One instruction may read the same position twice.
        read.dedup_by_key(|&mut (index, op, ..)| (index, op));
        self.all.reserve_exact(read.len());
        // No test holds this one, since it saves less than what the batch reserves by excess.
        self.positions.reserve_exact(count);
        let mut read = read.into_iter().peekable();
        for (at, &position) in positions.iter().enumerate() {
            let start = self.all.len() as u32;
            while let Some((_, op, block, held)) = read.next_if(|one| one.0 as usize == at) {
                let found = held.of(&entry[block as usize * count + at]);
                self.all.push(Load {
                    position,
                    op,
                    found,
                });
            }
            self.positions
                .push((position, start, self.all.len() as u32));
        }
        meter.charge(sort_work(self.positions.len()))?;
        // In the room of the copy that made it larger.
        sort_held(&mut self.positions);
        Ok(())
    }
}

/// The positions that the function reads, sorted, from which the search completes a batch.
struct Unsolved {
    all: Vec<i32>,
    /// Those before it are solved or in the batch that comes next.
    next: usize,
}

impl Unsolved {
    /// `held_before` is what the search has besides the frame.
    fn of(
        frame: &Frame<'_>,
        held_before: u64,
        meter: &mut dyn Meter,
    ) -> Result<Unsolved, Exhaustion> {
        let read = |event: &Event| match event.kind {
            EventKind::Read {
                spot: Spot::At(at),
                size: 4,
            } => Some(at),
            _ => None,
        };
        meter.charge(2 * frame.events)?;
        spend(2 * frame.events);
        let events = || frame.code.reached().flat_map(|at| frame.code.events.of(at));
        let count = events().filter_map(read).count();
        meter.charge(sort_work(count))?;
        let bytes = (count * size_of::<i32>()) as u64 + sort_room::<i32>(count);
        meter.hold(frame.held() + held_before + bytes)?;
        let mut all = Vec::with_capacity(count);
        all.extend(events().filter_map(read));
        sort_held(&mut all);
        all.dedup();
        Ok(Unsolved { all, next: 0 })
    }

    /// Completes the sorted `batch` up to `most` positions, in the order of the positions, so what
    /// a batch has does not depend on the order in which the loads were found.
    fn complete(
        &mut self,
        batch: &mut Vec<i32>,
        most: usize,
        loads: &Loads,
        meter: &mut dyn Meter,
    ) -> Result<(), Exhaustion> {
        let asked = batch.len();
        let search = 1 + search_work(loads.positions.len()) + search_work(asked);
        while batch.len() < most
            && let Some(&position) = self.all.get(self.next)
        {
            meter.charge(search)?;
            spend(1);
            self.next += 1;
            let there = batch[..asked].binary_search_by(|one| {
                spend(1);
                one.cmp(&position)
            });
            if there.is_err() && loads.has(position).is_err() {
                batch.push(position);
            }
        }
        meter.charge(sort_work(batch.len()))?;
        sort_held(batch);
        Ok(())
    }

    fn heap_bytes(&self) -> u64 {
        (self.all.capacity() * size_of::<i32>()) as u64
    }
}

/// The index in `positions` of the one whose four bytes `event` reads.
fn read_of(event: &Event, positions: &[i32]) -> Option<usize> {
    let EventKind::Read {
        spot: Spot::At(at),
        size: 4,
    } = event.kind
    else {
        return None;
    };
    let found = positions.binary_search_by(|one| {
        spend(1);
        one.cmp(&at)
    });
    found.ok()
}

/// What each position has at the entry of each block, the union over every path. A block is
/// visited again only for the positions that changed at its entry.
fn visit(
    program: &Program,
    held: &[Held],
    count: usize,
    priority: &[u64],
    meter: &mut dyn Meter,
) -> Result<Vec<Few<Id>>, Exhaustion> {
    let blocks = program.blocks.len();
    let mut entry = vec![Few::NONE; held.len()];
    let mut changed = vec![0u64; blocks];
    let mut queued = vec![false; blocks];
    let mut queue = BinaryHeap::with_capacity(blocks);
    let start = program.entry as usize;
    entry[start * count..][..count].fill(Few::one(0, Rest::NOTHING));
    changed[start] = u64::MAX >> (BATCH - count);
    queued[start] = true;
    queue.push(Reverse((priority[start], program.entry)));
    while let Some(Reverse((_, at))) = queue.pop() {
        let at = at as usize;
        queued[at] = false;
        let mut bits = std::mem::take(&mut changed[at]);
        let succs = program.succs(&program.blocks[at]);
        meter.charge(u64::from(bits.count_ones()) * JOIN_WORK * (1 + succs.len() as u64))?;
        while bits != 0 {
            let index = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let exit = held[at * count + index].of(&entry[at * count + index]);
            for succ in succs {
                let target = succ.target as usize;
                let incoming = match succ.exceptional {
                    true => Few::one(handler(target), Rest::NOTHING),
                    false => exit,
                };
                let cell = &mut entry[target * count + index];
                let joined = cell.join(&incoming);
                if joined != *cell {
                    *cell = joined;
                    changed[target] |= 1 << index;
                    if !queued[target] {
                        queued[target] = true;
                        queue.push(Reverse((priority[target], succ.target)));
                    }
                }
            }
        }
    }
    Ok(entry)
}

/// The definitions of each register that the function stores in a known position, right before
/// the store, and of ESP before each load asked.
struct Stores {
    asked: Vec<(u32, Gpr)>,
    found: Vec<Option<Defined>>,
}

impl Stores {
    fn of(frame: &Frame<'_>, loads: &[u32], meter: &mut dyn Meter) -> Result<Stores, Exhaustion> {
        let program = frame.code.program;
        let stores = |event: &Event| match event.kind {
            EventKind::Write {
                spot: Spot::At(_),
                size: 4,
                value: Written::Register(reg),
                ..
            } => Some((event.op, reg)),
            _ => None,
        };
        meter.charge(2 * frame.events)?;
        spend(2 * frame.events);
        let events = || frame.code.reached().flat_map(|at| frame.code.events.of(at));
        let count = loads.len() + events().filter_map(stores).count();
        let bytes = count
            * (size_of::<(u32, Gpr)>()
                + size_of::<Option<Defined>>()
                + size_of::<Asked>()
                + size_of::<Located>());
        let solver = defs::solver_bytes(program.blocks.len() as u64, count as u64);
        meter.hold(frame.held() + bytes as u64 + solver)?;
        meter.charge(sort_work(count) + count as u64 * defs::ASKED_WORK)?;
        let mut asked: Vec<(u32, Gpr)> = Vec::with_capacity(count);
        asked.extend(loads.iter().map(|&op| (op, ESP)));
        asked.extend(events().filter_map(stores));
        // In the room of the answers, which come later.
        sort_held(&mut asked);
        asked.dedup();
        let mut points = Vec::with_capacity(asked.len());
        let mut located: Vec<Located> = Vec::with_capacity(asked.len());
        let (mut block, mut last) = (0, None);
        for &(op, reg) in &asked {
            if last != Some(op) {
                last = Some(op);
                while program.blocks[block].first_op + program.blocks[block].ops <= op {
                    block += 1;
                }
                located.push(Located::Start {
                    block: block as u32,
                    op: op - program.blocks[block].first_op,
                    control: FlowControl::Next,
                });
            }
            points.push(Asked {
                point: located.len() as u32 - 1,
                after: false,
                reg,
            });
        }
        let mut found = vec![None; asked.len()];
        defs::solve_definitions(
            program,
            &program.summaries,
            frame.base,
            VisitOrder::ReversePostorder,
            &located,
            &points,
            &mut found,
            meter,
        )?;
        Ok(Stores { asked, found })
    }

    /// Work of [`Stores::before`].
    fn search_work(&self) -> u64 {
        search_work(self.asked.len())
    }

    fn before(&self, op: u32, reg: Gpr) -> Option<&Defined> {
        let at = self.asked.binary_search_by(|one| {
            spend(1);
            one.cmp(&(op, reg))
        });
        self.found[at.ok()?].as_ref()
    }

    fn heap_bytes(&self) -> u64 {
        (self.asked.capacity() * size_of::<(u32, Gpr)>()
            + self.found.capacity() * size_of::<Option<Defined>>()) as u64
    }
}

/// What the search of the leaves knows of a load.
#[derive(Clone, Copy)]
struct Node {
    load: u32,
    leaves: Few<Leaf>,
}

/// The lists of the search of the leaves.
#[derive(Default)]
struct Search {
    /// The loads seen, in the order of the search.
    nodes: Vec<Node>,
    /// Where each load is in `nodes`.
    place: Vec<Option<u32>>,
    /// What a load reads may be what another one left, the pairs being that one and this one.
    edges: Vec<(u32, u32)>,
    /// A load whose position is not solved yet, with the node that needs it.
    waiting: Vec<(i32, u32, u32)>,
}

impl Search {
    /// Makes room for `more` places, nodes, edges and waiting loads, the places with no node yet.
    /// Reserves first what the lists hold meanwhile, besides the `held` bytes of all the rest.
    fn grow(
        &mut self,
        more: [usize; 4],
        held: u64,
        meter: &mut dyn Meter,
    ) -> Result<(), Exhaustion> {
        let [places, nodes, edges, waiting] = more;
        let bytes = growing(&self.place, places)
            + growing(&self.nodes, nodes)
            + growing(&self.edges, edges)
            + growing(&self.waiting, waiting);
        meter.hold(held + bytes)?;
        grow(&mut self.place, places);
        grow(&mut self.nodes, nodes);
        grow(&mut self.edges, edges);
        grow(&mut self.waiting, waiting);
        self.place.resize(self.place.len() + places, None);
        Ok(())
    }

    /// The node of `load`, a new one the first time.
    fn see(&mut self, load: usize) -> u32 {
        *self.place[load].get_or_insert_with(|| {
            self.nodes.push(Node {
                load: load as u32,
                leaves: Few::NONE,
            });
            self.nodes.len() as u32 - 1
        })
    }

    fn heap_bytes(&self) -> u64 {
        growing(&self.nodes, 0)
            + growing(&self.place, 0)
            + growing(&self.edges, 0)
            + growing(&self.waiting, 0)
    }
}

/// How many items `list` has room for once [`grow`] makes room for `more`. It doubles, so that
/// the copies cost no more than the pushes.
fn room<T>(list: &Vec<T>, more: usize) -> usize {
    match list.len() + more {
        needed if needed <= list.capacity() => list.capacity(),
        needed => needed.max(2 * list.capacity()),
    }
}

/// Bytes that `list` holds while [`grow`] makes room for `more` items, the old buffer with the
/// new one.
fn growing<T>(list: &Vec<T>, more: usize) -> u64 {
    let (now, then) = (list.capacity(), room(list, more));
    let both = if then > now { now + then } else { now };
    (both * size_of::<T>()) as u64
}

fn grow<T>(list: &mut Vec<T>, more: usize) {
    list.reserve_exact(room(list, more) - list.len());
}

/// Follows the loads at the indexes `from` of `loads` to their leaves, solving what positions it
/// still needs. Gives the leaves of each. `own` is what the caller holds besides the frame and the
/// loads.
fn follow(
    frame: &Frame<'_>,
    stores: &Stores,
    loads: &mut Loads,
    own: u64,
    from: &[Option<u32>],
    priority: &[u64],
    meter: &mut dyn Meter,
) -> Result<Vec<Few<Leaf>>, Exhaustion> {
    meter.charge((loads.all.len() + from.len()) as u64)?;
    let mut search = Search::default();
    let rest = frame.held() + own + loads.heap_bytes();
    search.grow([loads.all.len(), from.len(), 0, 0], rest, meter)?;
    spend((loads.all.len() + from.len()) as u64);
    // How far the next batch is completed, and from what.
    let mut most = 1;
    let mut unsolved: Option<Unsolved> = None;
    let mut own = own;
    let mut next = 0;
    for &load in from.iter().flatten() {
        search.see(load as usize);
    }
    loop {
        while next < search.nodes.len() {
            meter.charge(1)?;
            spend(1);
            let rest = frame.held() + own + loads.heap_bytes();
            let Load {
                position, found, ..
            } = loads.all[search.nodes[next].load as usize];
            let mut own = if found.is_unknown() {
                Few::UNKNOWN
            } else {
                Few::NONE.and(found.rest)
            };
            for id in found.iter() {
                meter.charge(1 + frame.events_work())?;
                let site = frame.site(id, position);
                let LocalSite::Stored(_, StoredFrom::Register(reg)) = site else {
                    own.add(Leaf::Local(site));
                    continue;
                };
                let op = id / MARKS - 1 - frame.code.program.blocks.len() as u32;
                // No test holds the price of this search nor that of the loads below. The step
                // before each one pays for the 17 events that an operation may have, and what is
                // left of that covers a search of any list that a test can afford.
                meter.charge(stores.search_work())?;
                let Some(defined) = stores.before(op, reg) else {
                    own = Few::UNKNOWN;
                    continue;
                };
                own = own.and(Rest {
                    needs_return: defined.needs_return,
                    ..Rest::on(defined.values)
                });
                if defined.definitions == Definitions::Unknown {
                    own = Few::UNKNOWN;
                }
                for &site in defined.definitions.sites() {
                    meter.charge(1 + frame.load_work())?;
                    let Some((op, position)) = frame.load(site) else {
                        own.add(Leaf::Register(site));
                        continue;
                    };
                    own = own.and(Rest {
                        moved: true,
                        ..Rest::NOTHING
                    });
                    meter.charge(loads.search_work())?;
                    match loads.has(position) {
                        Err(_) => {
                            search.grow([0, 0, 0, 1], rest, meter)?;
                            search.waiting.push((position, op, next as u32));
                        }
                        Ok(at) => {
                            let load = loads.find(op, at);
                            let load = load.expect("every load of a solved position is there");
                            search.grow([0, 1, 1, 0], rest, meter)?;
                            let load = search.see(load);
                            search.edges.push((load, next as u32));
                        }
                    }
                }
            }
            search.nodes[next].leaves = own;
            next += 1;
        }
        if search.waiting.is_empty() {
            break;
        }
        let waiting = search.waiting.len();
        meter.charge(sort_work(waiting) + waiting as u64)?;
        let held = own + search.heap_bytes() + loads.heap_bytes();
        meter.hold(frame.held() + held + sort_room::<(i32, u32, u32)>(waiting))?;
        sort_held(&mut search.waiting);
        let mut positions: Vec<i32> = Vec::with_capacity(BATCH);
        for &(position, ..) in &search.waiting {
            if positions.last() != Some(&position) {
                if positions.len() == BATCH {
                    break;
                }
                positions.push(position);
            }
        }
        let last = positions[positions.len() - 1];
        if positions.len() < most {
            let rest = match &mut unsolved {
                Some(rest) => rest,
                None => {
                    let held = own + search.heap_bytes() + loads.heap_bytes();
                    let rest = unsolved.insert(Unsolved::of(frame, held, meter)?);
                    own += rest.heap_bytes();
                    rest
                }
            };
            rest.complete(&mut positions, most, loads, meter)?;
        }
        most = BATCH.min(2 * most);
        let held = own + search.heap_bytes() + loads.heap_bytes();
        loads.solve(frame, &positions, priority, held, meter)?;
        let ready = search.waiting.partition_point(|one| one.0 <= last);
        meter.charge(ready as u64 * (1 + loads.search_work()))?;
        // The loads that are ready go to new nodes, and their edges with them.
        let rest = frame.held() + own + loads.heap_bytes();
        let places = loads.all.len() - search.place.len();
        search.grow([places, ready, ready, 0], rest, meter)?;
        for at in 0..ready {
            let (position, op, to) = search.waiting[at];
            let at = loads.has(position).ok();
            let load = at.and_then(|at| loads.find(op, at));
            let load = load.expect("every load of a solved position is there");
            let load = search.see(load);
            search.edges.push((load, to));
        }
        search.waiting.drain(..ready);
    }

    // What each load leaves goes on to the ones that read it, until nothing changes.
    meter.charge(sort_work(search.edges.len()) + search.nodes.len() as u64)?;
    let marks = search.nodes.len() * (size_of::<u32>() + size_of::<bool>());
    let rest = own + loads.heap_bytes() + search.heap_bytes();
    // The room of the sort is free again before the marks.
    let more = sort_room::<(u32, u32)>(search.edges.len()).max(marks as u64);
    meter.hold(frame.held() + rest + more)?;
    let Search {
        mut nodes,
        place,
        mut edges,
        ..
    } = search;
    sort_held(&mut edges);
    edges.dedup();
    let mut queue: Vec<u32> = (0..nodes.len() as u32).collect();
    let mut queued = vec![true; nodes.len()];
    while let Some(at) = queue.pop() {
        meter.charge(1 + search_work(edges.len()))?;
        queued[at as usize] = false;
        let first = edges.partition_point(|&(one, _)| {
            spend(1);
            one < at
        });
        let leaves = nodes[at as usize].leaves;
        for &(_, to) in edges[first..].iter().take_while(|&&(one, _)| one == at) {
            meter.charge(JOIN_WORK)?;
            let node = &mut nodes[to as usize].leaves;
            let joined = node.join(&leaves);
            if joined != *node {
                *node = joined;
                if !queued[to as usize] {
                    queued[to as usize] = true;
                    queue.push(to);
                }
            }
        }
    }
    let leaves = from.iter().map(|&load| {
        let node = load.and_then(|load| place[load as usize]);
        let leaves = node.map_or(Few::UNKNOWN, |node| nodes[node as usize].leaves);
        // Only ways that come back to themselves.
        if leaves.len == 0 {
            Few::UNKNOWN
        } else {
            leaves
        }
    });
    Ok(leaves.collect())
}

/// What a load finds, `None` for one that reads no four bytes at a known position.
type Read = Option<Result<Local, Exhaustion>>;

/// What the pass did.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct Counts {
    pub batches: u64,
    pub positions: u64,
    pub loads: u64,
}

/// What the loads at the sorted operations `asked` find. A quota that stops a batch or the leaves
/// is given too, leaves its own refusal in what it stopped, and takes back nothing solved before
/// it. What forms the answers is paid before the first batch, by the most that it may take, so the
/// quota that does not cover it is the error, and a greater quota never gives fewer answers.
pub(crate) fn locals(
    frame: &Frame<'_>,
    asked: &[u32],
    meter: &mut dyn Meter,
) -> Result<(Vec<Read>, Option<Exhaustion>, Counts), Exhaustion> {
    let stores = Stores::of(frame, asked, meter)?;
    let blocks = frame.code.program.blocks.len();
    let own = stores.heap_bytes()
        + (asked.len() * size_of::<(Option<i32>, i32, Option<u32>, Few<Leaf>, Read)>()
            + (BATCH + BATCH / 2) * size_of::<i32>()
            + blocks * size_of::<u64>()) as u64;
    // The marks, the order and the stack of the search that gives the priorities.
    let search = blocks * (3 * size_of::<bool>() + size_of::<u32>() + size_of::<(u32, u32)>());
    meter.hold(frame.held() + own + search as u64)?;
    let (priority, _) = solve::priorities(frame.code.program, VisitOrder::ReversePostorder, meter)?;
    meter.charge(asked.len() as u64 * (1 + frame.events_work()) + sort_work(asked.len()))?;
    let reads: Vec<Option<i32>> = asked.iter().map(|&op| frame.read(op)).collect();
    let mut positions: Vec<i32> = Vec::with_capacity(asked.len());
    positions.extend(reads.iter().flatten());
    // In the room of the answers, which come later.
    sort_held(&mut positions);
    positions.dedup();
    // The search of the load of each answer, and the names of its definitions.
    let answers = reads.iter().flatten().count() as u64;
    let each = 1
        + search_work(positions.len())
        + search_work(frame.events as usize)
        + JOIN_WORK
        + stores.search_work()
        + DEFINITIONS as u64 * frame.events_work();
    let forming = asked.len() as u64 + answers * each;
    meter.charge(forming)?;
    defer(forming as i64);
    let mut loads = Loads::default();
    let mut stopped = None;
    for batch in positions.chunks(BATCH) {
        if let Err(exhaustion) = loads.solve(frame, batch, &priority, own, meter) {
            stopped = Some(exhaustion);
            break;
        }
    }
    defer(-(forming as i64));
    let from: Vec<Option<u32>> = asked
        .iter()
        .zip(&reads)
        .map(|(&op, read)| Some(loads.find(op, loads.has((*read)?).ok()?)? as u32))
        .collect();
    let answer = |at: usize| {
        let position = reads[at]?;
        let Some(load) = from[at] else {
            return stopped.map(Err);
        };
        let reach = Rest {
            needs_return: stores
                .before(asked[at], ESP)
                .is_some_and(|found| found.needs_return),
            ..Rest::NOTHING
        };
        let found = loads.all[load as usize].found;
        Some(Ok(Local {
            position,
            sites: found.map(|id| frame.site(id, position)).and(reach),
            leaves: stopped.map_or(Ok(Few::UNKNOWN), Err),
        }))
    };
    let mut answers: Vec<Read> = (0..asked.len()).map(answer).collect();
    if stopped.is_none() && from.iter().any(Option::is_some) {
        let leaves = follow(frame, &stores, &mut loads, own, &from, &priority, meter);
        for (at, answer) in answers.iter_mut().enumerate() {
            let Some(Ok(local)) = answer else { continue };
            // The leaves need the return of the calls before the load too.
            let reach = Rest {
                needs_return: local.sites.rest.needs_return,
                ..Rest::NOTHING
            };
            local.leaves = match &leaves {
                Ok(leaves) => Ok(leaves[at].and(reach)),
                Err(exhaustion) => Err(*exhaustion),
            };
        }
        stopped = leaves.err();
    }
    let counts = Counts {
        batches: loads.batches,
        positions: loads.positions.len() as u64,
        loads: loads.all.len() as u64,
    };
    Ok((answers, stopped, counts))
}
