//! The writes that may go to an exception record and that have no single place.
//!
//! The dataflow has one address of the frame for a register, or none. That says nothing of a pointer
//! that is one of two places, of an index that the code does not bound or of ESP in a handler, and
//! each of those may write over a record that is linked. This pass keeps for each register the lowest
//! and the highest place that the address may have, and gives [`super::records`] the writes that it
//! finds. It says what may be, and never what is.
//!
//! A place counts when the code makes the address from the frame, whatever it adds to it. A number
//! that the code bounds, as after a `movzx` or an `and`, bounds the place, and any other one makes
//! it any place. An address that comes ready, in an argument, from a callee or from an object where
//! the function put none, is not one of the frame. A comparison bounds nothing.
//!
//! What the function puts in the memory is kept without its order, by the position or the variable
//! that has it, and together for the rest.
//!
//! The block of the thread has its own address at `fs:[18h]`, and a write by that one goes to the
//! same `fs:[0]` as one through the segment. No record is known by such a write, so it is told apart.
//!
//! # Cost
//!
//! Little for a function where no block may write, or take ESP, to more than one place, and for one
//! without a record and without a read of `fs:[18h]`. In any other the blocks are paid for on each
//! visit. A block is visited again when what it starts with grows, or when it reads the
//! memory and what is there grew. What still grows after a few times loses its bounds, so neither
//! goes on for long.

use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::ops::Range;
use std::rc::Rc;

use super::domain::{
    EAX, EBP, EBX, ECX, EDI, EDX, ESI, ESP, GPRS, Gpr, Kind, OriginKind, Part, Value,
};
use super::effects::{GivesBack, StackDelta, UNKNOWN_CALL};
use super::hypotheses::HypothesisSet;
use super::left::Received;
use super::records::{END, Record, UNTOLD, repeats, stepped};
use super::shown::{Code, Pay, walk, writes};
use super::solve::{Marks, Meter, Program, is_astray};
use super::state::{State, spend};
use super::transfer::{self, BinOp, Mem, NO_REG, Op, Place, Segment, Src, UnOp};
use crate::cfg::search_work;
use crate::dataflow::Sets;
use crate::locate::Exhaustion;

/// Visits of a block before the ends that a way back to it still moves open.
const STEADY: u8 = 2;
/// Times that a write that already ran may change a place of the memory before the ends that still
/// move open.
const GROWTHS: u32 = 2;
/// The lowest address that a program may have memory at.
const LOWEST: i32 = 0x1_0000;
/// Words that [`Pushed`] holds.
const PUSHED: usize = 4;
/// Where the block of the thread keeps its own address.
pub(super) const SELF: u32 = 0x18;

/// The lowest and the highest of a number or of an offset. The ends of `i32` are open.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Span {
    low: i32,
    high: i32,
}

impl Span {
    const ANY: Self = Self {
        low: i32::MIN,
        high: i32::MAX,
    };

    fn at(at: i32) -> Self {
        Self { low: at, high: at }
    }

    fn only(self) -> Option<i32> {
        (self.low == self.high).then_some(self.low)
    }

    fn is_open(self) -> bool {
        self.low == i32::MIN || self.high == i32::MAX
    }

    /// The sums, or any place when one of them goes past what a register holds and starts again.
    fn plus(self, other: Self) -> Self {
        let low = match (self.low, other.low) {
            (i32::MIN, _) | (_, i32::MIN) => Some(i32::MIN),
            (one, other) => one.checked_add(other),
        };
        let high = match (self.high, other.high) {
            (i32::MAX, _) | (_, i32::MAX) => Some(i32::MAX),
            (one, other) => one.checked_add(other),
        };
        low.zip(high)
            .map_or(Self::ANY, |(low, high)| Self { low, high })
    }

    /// The opposite of a number, which has no open end.
    fn negated(self) -> Self {
        Self {
            low: -self.high,
            high: -self.low,
        }
    }

    /// Each number of it through `f`, which keeps their order. `None` past what a register holds.
    fn each(self, f: impl Fn(i64) -> i64) -> Option<Self> {
        let of = |end: i32| i32::try_from(f(end.into())).ok();
        let span = Self {
            low: of(self.low)?,
            high: of(self.high)?,
        };
        (!span.is_open()).then_some(span)
    }

    fn hull(self, other: Self) -> Self {
        Self {
            low: self.low.min(other.low),
            high: self.high.max(other.high),
        }
    }

    /// `self`, which holds `old`, with the ends that moved open.
    fn opened(self, old: Self) -> Self {
        Self {
            low: if self.low < old.low {
                i32::MIN
            } else {
                self.low
            },
            high: if self.high > old.high {
                i32::MAX
            } else {
                self.high
            },
        }
    }
}

fn either(one: Option<Span>, other: Option<Span>) -> Option<Span> {
    match (one, other) {
        (Some(one), Some(other)) => Some(one.hull(other)),
        (one, other) => one.or(other),
    }
}

/// What a register or a place of the memory may have.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
enum Held {
    /// No address, and nothing bounds the number.
    #[default]
    Nothing,
    /// A number, which has no open end.
    Number(Span),
    /// An address of the frame, by its offset there, or any number.
    Frame(Span),
    /// The same for an address of the block of the thread.
    Thread(Span),
    /// An address of either, anywhere.
    Either,
}

impl Held {
    fn of(number: Option<Span>, frame: Option<Span>, thread: Option<Span>) -> Self {
        match (frame, thread) {
            (Some(at), None) => Self::Frame(at),
            (None, Some(at)) => Self::Thread(at),
            (Some(_), Some(_)) => Self::Either,
            (None, None) => number
                .filter(|number| !number.is_open())
                .map_or(Self::Nothing, Self::Number),
        }
    }

    fn only(number: i32) -> Self {
        Self::of(Some(Span::at(number)), None, None)
    }

    fn number(self) -> Option<Span> {
        match self {
            Self::Number(number) => Some(number),
            _ => None,
        }
    }

    fn frame(self) -> Option<Span> {
        match self {
            Self::Frame(at) => Some(at),
            Self::Either => Some(Span::ANY),
            _ => None,
        }
    }

    fn thread(self) -> Option<Span> {
        match self {
            Self::Thread(at) => Some(at),
            Self::Either => Some(Span::ANY),
            _ => None,
        }
    }

    fn is_address(self) -> bool {
        matches!(self, Self::Frame(_) | Self::Thread(_) | Self::Either)
    }

    /// Which of them it is, as [`Entry`] keeps it.
    fn kind(self) -> u32 {
        match self {
            Self::Nothing => 0,
            Self::Number(_) => 1,
            Self::Frame(_) => 2,
            Self::Thread(_) => 3,
            Self::Either => 4,
        }
    }

    fn span(self) -> Option<Span> {
        match self {
            Self::Number(span) | Self::Frame(span) | Self::Thread(span) => Some(span),
            Self::Nothing | Self::Either => None,
        }
    }

    fn from_kind(kind: u32, span: impl FnOnce() -> Span) -> Self {
        match kind {
            0 => Self::Nothing,
            1 => Self::Number(span()),
            2 => Self::Frame(span()),
            3 => Self::Thread(span()),
            _ => Self::Either,
        }
    }

    fn join(self, other: Self) -> Self {
        let number = self.number().zip(other.number());
        Self::of(
            number.map(|(a, b)| a.hull(b)),
            either(self.frame(), other.frame()),
            either(self.thread(), other.thread()),
        )
    }

    /// `self`, which holds `old`, with what still grows open.
    fn opened(self, old: Self) -> Self {
        match (self, old) {
            (Self::Number(_), _) if self != old => Self::Nothing,
            (Self::Frame(new), Self::Frame(old)) => Self::Frame(new.opened(old)),
            (Self::Thread(new), Self::Thread(old)) => Self::Thread(new.opened(old)),
            _ => self,
        }
    }

    /// The addresses moved by the numbers of `by`, by any when nothing bounds it.
    fn moved(self, by: Option<Span>) -> Self {
        let by = by.unwrap_or(Span::ANY);
        match self {
            Self::Nothing | Self::Number(_) => Self::Nothing,
            Self::Frame(at) => Self::Frame(at.plus(by)),
            Self::Thread(at) => Self::Thread(at.plus(by)),
            Self::Either => self,
        }
    }

    fn plus(self, other: Self) -> Self {
        match (self, other) {
            (Self::Number(one), Self::Number(other)) => Self::of(Some(one.plus(other)), None, None),
            _ => self.moved(other.number()).join(other.moved(self.number())),
        }
    }

    /// After a write of `part` of the register.
    fn in_part(self, part: Part) -> Self {
        let field = part.field().0 as i32;
        match self {
            Self::Number(number) if number.low >= 0 => {
                let (low, high) = (number.low & !field, number.high | field);
                Self::of(Some(Span { low, high }), None, None)
            }
            _ => self.moved(None),
        }
    }

    fn times(self, scale: i32) -> Self {
        match self {
            _ if scale == 1 => self,
            Self::Number(number) => Self::of(number.each(|one| one * i64::from(scale)), None, None),
            _ => self.moved(None),
        }
    }
}

/// What the registers have at a point.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct Point {
    regs: [Held; GPRS],
    /// ESP comes from another register or from the memory, or moves by a number that nothing bounds,
    /// so it may be above a record that is linked.
    is_moved: bool,
    low: Low,
}

/// How high ESP may be where the dataflow does not know it. On each path it is not above a record
/// that the path links, and how far it went from there is known, while [`Point::is_moved`] does not
/// hold.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct Low {
    /// How far it is at least below the records that are linked, 0 or less, on the paths that do not
    /// come from a handler.
    room: i32,
    /// The least that it may be on those, `None` without one.
    least: Option<i32>,
    /// The highest that it may be on the paths that come from a handler, which starts below its own
    /// record, `None` without one.
    handled: Option<i32>,
    /// How far it is at most above the lowest record that is linked on those. Their own record went
    /// out, and it was below the others by its size.
    above: i32,
    /// The bytes that each of those has on the stack besides what the RTL left, [`UNTOLD`] when that
    /// is not known. Without one a return goes back to the RTL.
    own: i32,
}

impl Low {
    /// Where ESP is `at`, or nowhere that is known, below what is linked.
    fn at(at: i32) -> Self {
        Self {
            least: Some(at),
            ..Self::default()
        }
    }

    /// After any of `by` more bytes. Nothing raises it above a record that is linked.
    fn moved(self, by: Span) -> Self {
        Self {
            room: match self.least {
                Some(_) => self.room.saturating_add(by.high).min(0),
                None => 0,
            },
            least: self.least.map(|at| at.saturating_add(by.low)),
            handled: self.handled.map(|at| at.saturating_add(by.high)),
            above: match self.handled {
                Some(_) => self.above.saturating_add(by.high),
                None => 0,
            },
            own: match by.only().and_then(|by| self.own.checked_sub(by)) {
                _ if self.handled.is_none() => 0,
                Some(own) if own >= 0 && self.own != UNTOLD => own,
                _ => UNTOLD,
            },
        }
    }

    /// A write by ESP that ends where `end` says for where that is.
    fn by(self, end: impl Fn(i32) -> i32) -> By {
        let (handled, above) = match self.handled {
            Some(handled) => (end(handled), end(self.above)),
            None => (i32::MIN, i32::MIN),
        };
        By::Esp {
            least: self.least,
            more: end(self.room),
            handled,
            above,
        }
    }

    /// After a write whose lowest place is `at`.
    fn written(self, at: i32) -> Self {
        let own = match self.handled.is_some_and(|handled| at <= handled) {
            // It may be where a return takes the address that it goes to.
            true => UNTOLD,
            false => self.own,
        };
        Self { own, ..self }
    }

    /// After a callee that removes an unknown number of bytes, but no record that is linked.
    fn lost(self) -> Self {
        Self {
            room: 0,
            least: match self.handled {
                Some(_) => Some(i32::MIN),
                None => self.least,
            },
            handled: None,
            ..Self::default()
        }
    }

    fn join(self, other: Self, opens: bool) -> Self {
        let room = match (self.least, other.least) {
            (None, _) => other.room,
            (_, None) => self.room,
            _ if opens && other.room > self.room => 0,
            _ => self.room.max(other.room),
        };
        let both = |one: Option<i32>, other: Option<i32>, of: fn(i32, i32) -> i32| {
            one.zip(other)
                .map(|(one, other)| of(one, other))
                .or(one)
                .or(other)
        };
        let least = both(self.least, other.least, i32::min);
        let handled = both(self.handled, other.handled, i32::max);
        Self {
            room,
            least: least.map(|at| {
                if opens && Some(at) < self.least {
                    i32::MIN
                } else {
                    at
                }
            }),
            handled: handled.map(|at| {
                if opens && Some(at) > self.handled {
                    i32::MAX
                } else {
                    at
                }
            }),
            above: match (self.handled, other.handled) {
                (None, _) => other.above,
                (_, None) => self.above,
                _ if opens && other.above > self.above => i32::MAX,
                _ => self.above.max(other.above),
            },
            own: match (self.handled, other.handled) {
                (None, _) => other.own,
                (_, None) => self.own,
                _ if self.own == other.own => self.own,
                _ => UNTOLD,
            },
        }
    }
}

/// A [`Point`] as it is kept for the blocks that start with it, with only the bounds that it has.
#[derive(Clone, Debug)]
struct Entry {
    /// The bounds of the registers that have some, in order.
    spans: Box<[Span]>,
    /// [`Held::kind`] of each register, in [`KIND_BITS`] bits, and [`Point::is_moved`] above them.
    kinds: u32,
    room: i32,
    /// [`Low::least`], with the highest number for `None`.
    least: i32,
    /// [`Low::handled`], with the lowest number for `None`.
    handled: i32,
    above: i32,
    own: i32,
}

const KIND_BITS: usize = 3;

impl Entry {
    fn of(point: &Point) -> Self {
        let kinds = point.regs.iter().rev();
        let kinds = kinds.fold(u32::from(point.is_moved), |all, held| {
            all << KIND_BITS | held.kind()
        });
        let Low {
            room,
            least,
            handled,
            above,
            own,
        } = point.low;
        Self {
            above,
            own,
            spans: point.regs.iter().filter_map(|held| held.span()).collect(),
            kinds,
            room,
            least: least.map_or(i32::MAX, |at| at.min(i32::MAX - 1)),
            handled: handled.map_or(i32::MIN, |at| at.max(i32::MIN + 1)),
        }
    }

    fn point(&self) -> Point {
        let mut spans = self.spans.iter();
        Point {
            regs: std::array::from_fn(|reg| {
                let kind = self.kinds >> (reg * KIND_BITS) & ((1 << KIND_BITS) - 1);
                Held::from_kind(kind, || *spans.next().unwrap_or(&Span::ANY))
            }),
            is_moved: self.kinds >> (GPRS * KIND_BITS) != 0,
            low: Low {
                room: self.room,
                least: (self.least != i32::MAX).then_some(self.least),
                handled: (self.handled != i32::MIN).then_some(self.handled),
                above: self.above,
                own: self.own,
            },
        }
    }

    /// With the two counts of its [`Rc`].
    fn bytes(&self) -> usize {
        2 * size_of::<usize>() + size_of::<Self>() + size_of_val(&*self.spans)
    }

    /// The bytes that are free once nobody else has `entry`.
    fn freed(entry: Rc<Self>) -> usize {
        Rc::into_inner(entry).map_or(0, |entry| entry.bytes())
    }
}

/// What a write goes by.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum By {
    Address,
    /// ESP, which is on each path not above a record that this one links, unless `least`, the least
    /// that it may be, already is. The write ends at most `more` above that record. On the paths from
    /// a handler, which `least` is not of, it ends at most at `handled` and at most `above` above the
    /// record, each the least number without such a path.
    Esp {
        least: Option<i32>,
        more: i32,
        handled: i32,
        above: i32,
    },
    /// What a callee received, when nobody else knows where that is.
    Received,
}

/// A write that may go to more than one place.
#[derive(Clone, Copy, Debug)]
pub(super) struct Reach {
    pub op: u32,
    /// The lowest place where it starts and the highest where it ends.
    pub low: i32,
    pub high: i32,
    pub by: By,
    pub under: HypothesisSet,
    /// It may start below the ESP of a call after which that is not known, as no local does.
    pub is_below: bool,
}

/// What [`places`] finds.
#[derive(Debug, Default)]
pub(super) struct Places {
    /// By the operation, in order.
    pub writes: Vec<Reach>,
    /// A write by the address of the block of the thread may go to `fs:[0]`.
    pub links: bool,
}

/// A place of the memory.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Slot {
    Frame(i32),
    Variable(u32),
    /// The frame, by an ESP that is not known. A load of one known position does not look here.
    Stack,
    /// The frame, by another address with more than one place.
    Spread,
    /// Any other memory.
    Away,
}

/// What a place of the memory has.
#[derive(Clone, Copy, Debug, Default)]
struct Cell {
    held: Held,
    /// How many times it grew by a block that was visited before.
    grown: u32,
    /// The last of the blocks that read it since it grew, in [`Kept::readers`], from 1.
    readers: u32,
}

/// The words from an ESP that is not known up, as far as the block put them there and nothing that
/// may change one of them came after. So what the code pushes and takes back, or gives to a routine,
/// is that one, and not any of the ones that the function ever pushes.
///
/// A call ends it, since the callee may remove them or write over them.
#[derive(Clone, Copy, Debug, Default)]
struct Pushed {
    words: [Held; PUSHED],
    count: usize,
}

impl Pushed {
    fn push(&mut self, held: Held) {
        self.words.copy_within(..PUSHED - 1, 1);
        self.words[0] = held;
        self.count = (self.count + 1).min(PUSHED);
    }

    fn pop(&mut self) {
        self.words.copy_within(1.., 0);
        self.count = self.count.saturating_sub(1);
    }

    fn clear(&mut self) {
        self.count = 0;
    }

    /// The word at `disp` from ESP, `None` when it is not known which one it is.
    fn at(&self, disp: i32) -> Option<Held> {
        let disp = usize::try_from(disp).ok()?;
        let words = &self.words[..self.count];
        words.get(disp / 4).filter(|_| disp % 4 == 0).copied()
    }
}

/// The addresses that the function puts in the memory, at any time.
#[derive(Default)]
struct Kept {
    slots: Vec<(Slot, Cell)>,
    /// Each block that reads a place, with the one before it in the list of that place.
    readers: Vec<(u32, u32)>,
    /// The last of the blocks that read many places of the frame at once.
    wide: u32,
    /// What any position of the frame has.
    any: Held,
    /// The blocks that read a place before it grew.
    stale: Vec<u32>,
    /// The block that is visited was visited before.
    is_again: bool,
}

impl Kept {
    /// The position of `slot`, which is new when nobody named it before.
    fn find(&mut self, slot: Slot, pay: &mut Pay<'_>) -> Result<usize, Exhaustion> {
        let search = search_work(self.slots.len());
        pay(search)?;
        spend(search);
        let at = match self.slots.binary_search_by_key(&slot, |&(at, _)| at) {
            Ok(at) => return Ok(at),
            Err(at) => at,
        };
        let moved = (self.slots.len() - at) as u64;
        pay(moved)?;
        spend(moved);
        self.slots.insert(at, (slot, Cell::default()));
        Ok(at)
    }

    /// Puts `held` in `slot`.
    fn put(&mut self, slot: Slot, held: Held, pay: &mut Pay<'_>) -> Result<(), Exhaustion> {
        if !held.is_address() {
            return Ok(());
        }
        let at = self.find(slot, pay)?;
        let cell = &mut self.slots[at].1;
        let old = cell.held;
        let new = old.join(held);
        let new = match cell.grown >= GROWTHS {
            true => new.opened(old),
            false => new,
        };
        if new == old {
            return Ok(());
        }
        cell.held = new;
        cell.grown += u32::from(self.is_again);
        let mut next = std::mem::take(&mut cell.readers);
        self.wake(&mut next, pay)?;
        if matches!(slot, Slot::Frame(_)) {
            self.any = self.any.join(new);
            next = std::mem::take(&mut self.wide);
            self.wake(&mut next, pay)?;
        }
        Ok(())
    }

    fn wake(&mut self, next: &mut u32, pay: &mut Pay<'_>) -> Result<(), Exhaustion> {
        while let Some(&(block, before)) = self.readers.get((*next as usize).wrapping_sub(1)) {
            pay(1)?;
            self.stale.push(block);
            *next = before;
        }
        Ok(())
    }

    /// What `slot` has, for `block`.
    fn get(&mut self, slot: Slot, block: u32, pay: &mut Pay<'_>) -> Result<Held, Exhaustion> {
        let at = self.find(slot, pay)?;
        let cell = &mut self.slots[at].1;
        list(&mut self.readers, &mut cell.readers, block);
        Ok(cell.held)
    }

    /// What the frame has from one end of `at` to the other, both included, for `block`. An end that is
    /// open takes every position.
    fn get_all(&mut self, at: Span, block: u32, pay: &mut Pay<'_>) -> Result<Held, Exhaustion> {
        list(&mut self.readers, &mut self.wide, block);
        if at.is_open() {
            return Ok(self.any);
        }
        let search = search_work(self.slots.len());
        pay(search)?;
        spend(search);
        let first = Slot::Frame(at.low);
        let from = self.slots.partition_point(|&(slot, _)| slot < first);
        let slots = self.slots[from..].iter();
        let mut all = Held::Nothing;
        for (_, cell) in slots.take_while(|&&(slot, _)| slot <= Slot::Frame(at.high)) {
            pay(1)?;
            spend(1);
            all = all.join(cell.held);
        }
        Ok(all)
    }

    fn bytes(&self) -> usize {
        self.slots.capacity() * size_of::<(Slot, Cell)>()
            + self.readers.capacity() * size_of::<(u32, u32)>()
            + self.stale.capacity() * size_of::<u32>()
    }
}

/// Puts `block` in the list of `readers` whose last one is `last`.
fn list(readers: &mut Vec<(u32, u32)>, last: &mut u32, block: u32) {
    let is_there = |last: u32| Some(readers.get((last as usize).checked_sub(1)?)?.0 == block);
    if is_there(*last) != Some(true) {
        readers.push((block, *last));
        *last = readers.len() as u32;
    }
}

struct Pass<'a> {
    code: Code<'a>,
    /// Where the records are, `None` without one that has a place.
    all: Option<Span>,
    /// The bytes where a write may matter, every one while some record has no place.
    near: Span,
    /// The loads of `fs:[0]` with the record that it has there, by their address.
    first: &'a [(u32, i32)],
    kept: Kept,
    pushed: Pushed,
    /// The highest known ESP of a call after which it is not known. A record opened later is below it,
    /// unless the callee removes what it receives.
    lost: Option<i32>,
    /// The block that is visited.
    block: u32,
    /// What each visit of a block gave.
    given: Vec<Reach>,
}

/// The writes of the program that may go to one of `records` and that the dataflow does not place.
/// `first` has the loads of `fs:[0]` while a record is linked.
pub(super) fn places(
    code: Code<'_>,
    records: &[Record],
    first: &[(u32, i32)],
    held: u64,
    meter: &mut dyn Meter,
) -> Result<Places, Exhaustion> {
    let program = code.program;
    let mut found = Places::default();
    meter.charge(program.blocks.len() as u64)?;
    let notes = &code.fixpoint.notes;
    let has_any = notes.iter().any(|noted| noted.has(Marks::ASTRAY)) || raises(code, held, meter)?;
    let has_any = has_any && !records.is_empty();
    if !has_any && !notes.iter().any(|noted| noted.has(Marks::THREAD)) {
        return Ok(found);
    }
    let blocks = program.blocks.len();
    let each = size_of::<Option<Rc<Entry>>>()
        + size_of::<u8>()
        + size_of::<bool>()
        + size_of::<Range<u32>>()
        + size_of::<u32>();
    let held = held + (blocks * each) as u64;
    meter.hold(held)?;
    meter.charge((2 * records.len()) as u64)?;
    let ats = records
        .iter()
        .filter_map(|record| i32::try_from(record.at?).ok());
    let all = ats.map(Span::at).reduce(Span::hull);
    let mut pass = Pass {
        code,
        all,
        near: match all {
            Some(all) if records.iter().all(|record| record.at.is_some()) => Span {
                low: all.low,
                high: all.high.saturating_add(END as i32),
            },
            None if records.is_empty() => Span::at(0),
            _ => Span::ANY,
        },
        first,
        kept: Kept::default(),
        pushed: Pushed::default(),
        lost: None,
        block: 0,
        given: Vec::new(),
    };
    let mut entry: Vec<Option<Rc<Entry>>> = vec![None; blocks];
    let mut visits = vec![0u8; blocks];
    let mut queued = vec![false; blocks];
    // The writes that the last visit of each block gave.
    let mut given = vec![0..0u32; blocks];
    let mut queue = BinaryHeap::with_capacity(blocks);
    let start = program.entry as usize;
    // The function can go back to its start with an ESP that is not known.
    let initial = Entry::of(&Point {
        low: Low::at(0),
        ..Point::default()
    });
    let mut heap = initial.bytes();
    entry[start] = Some(Rc::new(initial));
    queued[start] = true;
    queue.push(Reverse(program.entry));
    while let Some(Reverse(at)) = queue.pop() {
        let at = at as usize;
        queued[at] = false;
        visits[at] = visits[at].saturating_add(1);
        let Some(mut last) = entry[at].clone() else {
            continue;
        };
        let now = last.point();
        pass.kept.is_again = visits[at] > 1;
        let first = pass.given.len();
        let exit = pass.visit(at, now, meter, &mut found.links)?;
        let old = given[at].start as usize..given[at].end as usize;
        if old.len() == pass.given.len() - first {
            // Most visits find the same writes, with other ends.
            pass.given.copy_within(first.., old.start);
            pass.given.truncate(first);
        } else {
            given[at] = first as u32..pass.given.len() as u32;
        }
        meter.hold(held + (heap + pass.bytes()) as u64)?;
        let mut again = |block: u32| {
            if !std::mem::replace(&mut queued[block as usize], true) {
                queue.push(Reverse(block));
            }
        };
        pass.kept.stale.drain(..).for_each(&mut again);
        let succs = program.succs(&program.blocks[at]);
        meter.charge((succs.len() * GPRS) as u64)?;
        // Many blocks change nothing, or end with the same for each of their ways out.
        let mut point = now;
        for succ in succs {
            let target = succ.target as usize;
            let state = &code.fixpoint.entry[target];
            if !state.reached() {
                continue;
            }
            let out = match succ.exceptional {
                true => pass.handler(at, &exit),
                false => exit,
            };
            let out = pass.needed(out, state);
            let old = entry[target].as_ref().map(|old| old.point());
            let new = match old {
                None => out,
                // Every loop has a way to a block that is not after it.
                Some(old) => old.join(out, target <= at && visits[target] >= STEADY),
            };
            if old != Some(new) {
                if new != point {
                    point = new;
                    let new = Rc::new(Entry::of(&new));
                    heap += new.bytes();
                    heap -= Entry::freed(std::mem::replace(&mut last, new));
                }
                let old = entry[target].replace(Rc::clone(&last));
                heap -= old.map_or(0, Entry::freed);
                again(succ.target);
            }
        }
        heap -= Entry::freed(last);
    }
    let count = given.iter().map(ExactSizeIterator::len).sum::<usize>();
    let bytes = heap + pass.bytes() + count * size_of::<Reach>();
    meter.hold(held + bytes as u64)?;
    meter.charge(count as u64)?;
    found.writes.reserve_exact(count);
    for given in given {
        let given = given.start as usize..given.end as usize;
        let writes = pass.given[given].iter();
        found.writes.extend(writes.map(|&reach| Reach {
            is_below: pass.lost.is_some_and(|lost| reach.low < lost),
            ..reach
        }));
    }
    Ok(found)
}

/// Whether a handler, or what runs after it with an ESP that is not known, takes ESP up. It starts
/// below its own record, so that may take it over another one. No other code has such an ESP above a
/// record that is linked.
fn raises(code: Code<'_>, held: u64, meter: &mut dyn Meter) -> Result<bool, Exhaustion> {
    let Code {
        program, fixpoint, ..
    } = code;
    if !fixpoint.notes.iter().any(|noted| noted.has(Marks::RAISES)) {
        return Ok(false);
    }
    let blocks = program.blocks.len();
    meter.charge((blocks + program.succs.len()) as u64)?;
    meter.hold(held + (blocks * (size_of::<bool>() + size_of::<u32>())) as u64)?;
    let mut seen = vec![false; blocks];
    let mut queue = Vec::with_capacity(blocks);
    let mut add = |block: u32, queue: &mut Vec<u32>| {
        let entry = &fixpoint.entry[block as usize];
        let is_new = entry.reached() && !is_exact(entry.reg(ESP));
        if is_new && !std::mem::replace(&mut seen[block as usize], true) {
            queue.push(block);
        }
    };
    for succ in program.succs.iter().filter(|succ| succ.exceptional) {
        add(succ.target, &mut queue);
    }
    while let Some(block) = queue.pop() {
        if fixpoint.notes[block as usize].has(Marks::RAISES) {
            return Ok(true);
        }
        for succ in program.succs(&program.blocks[block as usize]) {
            add(succ.target, &mut queue);
        }
    }
    Ok(false)
}

impl Point {
    fn join(self, other: Self, opens: bool) -> Self {
        let join = |reg: usize| {
            let new = self.regs[reg].join(other.regs[reg]);
            match opens {
                true => new.opened(self.regs[reg]),
                false => new,
            }
        };
        Self {
            regs: std::array::from_fn(join),
            is_moved: self.is_moved || other.is_moved,
            low: self.low.join(other.low, opens),
        }
    }
}

/// Whether the operation at `index` takes from the stack where the finally body that ends with the
/// block at `at` goes on, as its `ret` or the `pop` of its `pop reg; jmp reg` does.
fn ends_a_finally(program: &Program, at: usize, index: u32) -> bool {
    let block = &program.blocks[at];
    let left = block.first_op + block.ops - 1 - index;
    block.is_finally_end
        && match program.ops[index as usize] {
            Op::Ret { .. } => left == 0,
            Op::Pop { .. } => left == 1,
            _ => false,
        }
}

/// Whether `value` is one address of the frame.
fn is_exact(value: Value) -> bool {
    matches!(value.kind(), Kind::Entry { reg: ESP, .. })
}

/// The number that `value` is, when its highest bits are known.
fn number(value: Value) -> Option<Span> {
    let span = match value.kind() {
        Kind::Const(number) => Span::at(number as i32),
        Kind::Bits { mask, value } if mask & 1 << 31 != 0 => Span {
            low: value as i32,
            high: (value | !mask) as i32,
        },
        _ => return None,
    };
    (!span.is_open()).then_some(span)
}

impl Pass<'_> {
    /// Goes over the block at `at`, which starts with `now`, and gives what it leaves. `links` is for
    /// a write that may link another record.
    fn visit(
        &mut self,
        at: usize,
        mut now: Point,
        meter: &mut dyn Meter,
        links: &mut bool,
    ) -> Result<Point, Exhaustion> {
        self.block = at as u32;
        self.pushed.clear();
        let code = self.code;
        let search = search_work(self.first.len());
        meter.charge(u64::from(code.program.blocks[at].ops) * (1 + search))?;
        walk(code, at, meter, |index, site, state, pay| {
            let op = &code.program.ops[index as usize];
            *links |= self.look(index, &now, state, op, pay)?;
            if now.low.own == 0 && ends_a_finally(code.program, at, index) {
                // The RTL runs after it on the paths from a handler.
                now.low.handled = None;
                now.low.above = 0;
            }
            now = self.step(&now, state, op, site, pay)?;
            Ok(())
        })?;
        Ok(now)
    }

    /// What the handler of the record that the block at `at` opens starts with, after `exit`.
    fn handler(&self, at: usize, exit: &Point) -> Point {
        let esp = self.told(self.code.fixpoint.exit_esp[at], exit.regs[usize::from(ESP)]);
        let high = esp.frame().map_or(i32::MAX, |esp| esp.high);
        let mut point = Point::default();
        point.regs[usize::from(ESP)] = Held::Frame(Span {
            low: i32::MIN,
            high,
        });
        point.low = Low {
            handled: Some(high),
            above: -(END as i32),
            ..Low::default()
        };
        point
    }

    /// `out` without what a block that starts with `state` has from the dataflow.
    fn needed(&self, out: Point, state: &State) -> Point {
        let needed = |reg: usize| {
            let value = state.regs[reg];
            match value.kind() {
                Kind::Entry { reg: ESP, .. } | Kind::Const(_) => Held::Nothing,
                _ => self.told(value, out.regs[reg]),
            }
        };
        let regs = std::array::from_fn(needed);
        match is_exact(state.reg(ESP)) {
            true => Point {
                regs,
                ..Point::default()
            },
            false => Point { regs, ..out },
        }
    }

    /// What `value` is, with `own` where the dataflow does not say it.
    fn told(&self, value: Value, own: Held) -> Held {
        match value.kind() {
            Kind::Entry { reg: ESP, delta } => Held::Frame(Span::at(delta)),
            Kind::Origin {
                site,
                kind: OriginKind::Load,
                ..
            } if self.is_first(site) => self.first(site),
            _ => Held::of(
                number(value).or(own.number()),
                own.frame().filter(|_| value.may_be_frame()),
                own.thread(),
            ),
        }
    }

    fn is_first(&self, site: u32) -> bool {
        let found = self.first.binary_search_by_key(&site, |&(at, _)| at);
        found.is_ok()
    }

    /// The record that `fs:[0]` has at the load at `site`, or all of them where it has not always the
    /// same one.
    fn first(&self, site: u32) -> Held {
        let found = self.first.binary_search_by_key(&site, |&(at, _)| at);
        match found.map(|at| self.first[at].1) {
            Ok(UNTOLD) => self.all(),
            Ok(at) => Held::Frame(Span::at(at)),
            Err(_) => Held::Nothing,
        }
    }

    fn all(&self) -> Held {
        self.all.map_or(Held::Nothing, Held::Frame)
    }

    fn reg(&self, now: &Point, state: &State, reg: Gpr) -> Held {
        self.told(state.reg(reg), now.regs[usize::from(reg)])
    }

    /// The address of `mem`, in the frame or in the block of the thread.
    fn address(&self, now: &Point, state: &State, mem: Mem) -> Held {
        let of = |reg: u8| match reg {
            NO_REG => Held::only(0),
            _ => self.reg(now, state, reg),
        };
        let is_known = |reg: u8| reg == NO_REG || usize::from(reg) < GPRS;
        if !is_known(mem.base) || mem.segment != Segment::Flat {
            return Held::Nothing;
        }
        let index = of(mem.index).times(mem.scale.max(1).into());
        let mut at = of(mem.base).plus(index).plus(Held::only(mem.disp as i32));
        if mem.bit != NO_REG {
            // The bit goes on in the dwords that follow, or in the ones before.
            let bits = of(mem.bit).number();
            at = at.moved(bits.and_then(|bits| bits.each(|bit| bit.div_euclid(32) * 4)));
        }
        at
    }

    /// What the four bytes at `mem` have.
    fn load(
        &mut self,
        now: &Point,
        state: &State,
        mem: Mem,
        site: u32,
        pay: &mut Pay<'_>,
    ) -> Result<Held, Exhaustion> {
        if mem.size != 4 {
            return Ok(Held::Nothing);
        }
        let sets = self.code.sets;
        if mem.segment == Segment::Fs {
            return Ok(match transfer::place(state, mem, sets).0 {
                Place::Thread(Some(SELF)) => Held::Thread(Span::at(0)),
                _ => self.first(site),
            });
        }
        let at = self.address(now, state, mem);
        let block = self.block;
        let slot = self.slot(now, state, mem);
        let mut held = Held::Nothing;
        match (slot, at.frame()) {
            (Slot::Frame(at), _) => {
                let keys = &self.code.fixpoint.keys;
                pay(2 * search_work(keys.len()))?;
                spend(2 * search_work(keys.len()));
                let value = keys.binary_search(&at).ok().map(|at| state.slot(at, keys));
                if let Some(value) = value.filter(|value| !is_astray(*value)) {
                    return Ok(self.told(value, Held::Nothing));
                }
                held = self.kept.get(Slot::Spread, block, pay)?;
            }
            (Slot::Stack, _) if let Some(word) = self.pushed.at(mem.disp as i32) => {
                return Ok(word);
            }
            (_, Some(place)) => {
                for slot in [Slot::Stack, Slot::Spread] {
                    held = held.join(self.kept.get(slot, block, pay)?);
                }
                held = held.join(self.kept.get_all(place, block, pay)?);
            }
            _ => {}
        }
        if !matches!(slot, Slot::Stack | Slot::Spread) {
            held = held.join(self.kept.get(slot, block, pay)?);
        }
        if at.thread().is_some_and(|at| at.low <= 0 && at.high >= 0) {
            held = held.join(self.all());
        }
        Ok(held)
    }

    fn read(
        &mut self,
        now: &Point,
        state: &State,
        src: Src,
        site: u32,
        pay: &mut Pay<'_>,
    ) -> Result<Held, Exhaustion> {
        Ok(match src {
            Src::Reg(view) if view.part == Part::Full => self.reg(now, state, view.reg),
            Src::Imm(number) => Held::only(number as i32),
            Src::Load(mem) => self.load(now, state, mem, site, pay)?,
            Src::Reg(_) | Src::Unknown => Held::Nothing,
        })
    }

    fn put(
        &mut self,
        now: &Point,
        state: &State,
        mem: Mem,
        held: Held,
        pay: &mut Pay<'_>,
    ) -> Result<(), Exhaustion> {
        if mem.segment != Segment::Flat {
            return Ok(());
        }
        self.kept.put(self.slot(now, state, mem), held, pay)
    }

    fn slot(&self, now: &Point, state: &State, mem: Mem) -> Slot {
        let by_esp = mem.base == ESP && mem.index == NO_REG;
        match self.address(now, state, mem).frame().map(Span::only) {
            Some(Some(at)) => Slot::Frame(at),
            Some(None) if by_esp => Slot::Stack,
            Some(None) => Slot::Spread,
            None => variable(state, Mem { size: 4, ..mem }, self.code.sets)
                .map_or(Slot::Away, Slot::Variable),
        }
    }

    /// What the registers have after `op`.
    fn step(
        &mut self,
        now: &Point,
        state: &State,
        op: &Op,
        site: u32,
        pay: &mut Pay<'_>,
    ) -> Result<Point, Exhaustion> {
        let mut out = *now;
        let mut set = |reg: Gpr, held: Held| out.regs[usize::from(reg)] = held;
        let of = |reg: Gpr| self.told(state.reg(reg), now.regs[usize::from(reg)]);
        let by = |more: i32| Some(Span::at(more));
        let mut pushed = self.pushed;
        // How far ESP goes, `None` when only a known number or the room of a local does not say it.
        let mut way = None;
        match *op {
            Op::Move { dst, .. }
            | Op::Binary { dst, .. }
            | Op::Unary { dst, .. }
            | Op::Shift { dst, .. }
            | Op::Extend { dst, .. }
            | Op::CondMove { dst, .. }
            | Op::SetCond { dst }
                if dst.part != Part::Full =>
            {
                set(dst.reg, of(dst.reg).in_part(dst.part));
            }
            Op::Move { dst, src } => {
                let held = self.read(now, state, src, site, pay)?;
                out.regs[usize::from(dst.reg)] = held;
            }
            Op::CondMove { dst, src } => {
                let old = of(dst.reg);
                let held = self.read(now, state, src, site, pay)?;
                out.regs[usize::from(dst.reg)] = old.join(held);
            }
            Op::Extend {
                signed, width, dst, ..
            } => {
                let half = 1i32 << (width - 1);
                let (low, high) = if signed {
                    (-half, half - 1)
                } else {
                    (0, 2 * half - 1)
                };
                set(dst.reg, Held::Number(Span { low, high }));
            }
            Op::SetCond { .. } => {}
            Op::Binary { op, dst, src } => {
                let old = of(dst.reg);
                let held = self.read(now, state, src, site, pay)?;
                // The code takes room for its locals by a number that it computes.
                way = match (op, held.number()) {
                    (BinOp::Sub, None) => Some(Span {
                        low: i32::MIN,
                        high: 0,
                    }),
                    (BinOp::Add | BinOp::Sub | BinOp::And, Some(_)) => {
                        binary(op, Held::Frame(Span::at(0)), held).frame()
                    }
                    _ => None,
                };
                out.regs[usize::from(dst.reg)] = binary(op, old, held);
            }
            Op::Unary { op, dst } => {
                let old = of(dst.reg);
                way = match op {
                    UnOp::Inc => by(1),
                    UnOp::Dec => by(-1),
                    _ => None,
                };
                set(
                    dst.reg,
                    match way {
                        Some(way) => old.plus(Held::Number(way)),
                        None => old.moved(None),
                    },
                );
            }
            Op::Shift { dst, .. } => set(dst.reg, of(dst.reg).moved(None)),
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
                way = by(disp as i32).filter(|_| base == ESP && index == NO_REG);
                let held = self.address(now, state, mem);
                out.regs[usize::from(dst)] = held;
            }
            Op::Cdq => set(EDX, Held::Nothing),
            Op::Xchg { a, b } => {
                let (one, other) = (of(a.reg), of(b.reg));
                if a.part == Part::Full {
                    set(a.reg, other);
                    set(b.reg, one);
                } else {
                    set(a.reg, one.in_part(a.part));
                    set(b.reg, other.in_part(b.part));
                }
            }
            Op::XchgMem { reg, mem } => {
                let old = of(reg.reg);
                let held = self.load(now, state, mem, site, pay)?;
                if reg.part == Part::Full {
                    self.put(now, state, mem, old, pay)?;
                    out.regs[usize::from(reg.reg)] = held;
                } else {
                    out.regs[usize::from(reg.reg)] = old.in_part(reg.part);
                }
            }
            Op::Store { mem, src } => {
                let held = self.read(now, state, src, site, pay)?;
                self.put(now, state, mem, held, pay)?;
            }
            Op::Push { delta, src } => {
                way = by(delta);
                let old = of(ESP);
                let mut word = Held::Nothing;
                if let Some(src) = src {
                    word = self.read(now, state, src, site, pay)?;
                    self.put(now, state, Mem::stack(delta, 4), word, pay)?;
                }
                pushed.push(word);
                out.regs[usize::from(ESP)] = old.moved(by(delta));
            }
            Op::PushAll { delta } => {
                way = by(delta);
                let old = of(ESP);
                for (at, reg) in (1..).zip([EAX, ECX, EDX, EBX, ESP, EBP, ESI, EDI]) {
                    let held = self.reg(now, state, reg);
                    self.put(now, state, Mem::stack(-4 * at, 4), held, pay)?;
                }
                out.regs[usize::from(ESP)] = old.moved(by(delta));
            }
            Op::Pop { dst, store, delta } => {
                way = by(delta).filter(|_| dst.is_none_or(|dst| dst.reg != ESP));
                let old = of(ESP);
                let part = dst.map(|dst| of(dst.reg).in_part(dst.part));
                let held = self.load(now, state, Mem::stack(0, 4), site, pay)?;
                out.regs[usize::from(ESP)] = old.moved(by(delta));
                if let Some((dst, part)) = dst.zip(part) {
                    out.regs[usize::from(dst.reg)] = match dst.part {
                        Part::Full => held,
                        _ => part,
                    };
                }
                if store.is_some() {
                    let mut to = None;
                    writes(op, |mem, _| to = Some(mem));
                    if let Some(mem) = to {
                        self.put(now, state, mem, held, pay)?;
                    }
                }
            }
            Op::PopAll { delta } => {
                way = by(delta);
                let old = of(ESP);
                for (at, reg) in (0..).zip([EDI, ESI, EBP, ESP, EBX, EDX, ECX, EAX]) {
                    if reg != ESP {
                        let mem = Mem::stack(4 * at, 4);
                        out.regs[usize::from(reg)] = self.load(now, state, mem, site, pay)?;
                    }
                }
                out.regs[usize::from(ESP)] = old.moved(by(delta));
            }
            Op::Leave => {
                let old = of(EBP);
                let mem = Mem {
                    base: EBP,
                    ..Mem::stack(0, 4)
                };
                out.regs[usize::from(EBP)] = self.load(now, state, mem, site, pay)?;
                out.regs[usize::from(ESP)] = old.moved(by(4));
            }
            Op::Call { summary } => {
                let summaries = &self.code.program.summaries;
                let summary = summaries.get(summary as usize).unwrap_or(&UNKNOWN_CALL);
                let destroyed = (summary.clobbers.0 | summary.result.0) as u8;
                let is_given = summary.gives_eax == GivesBack::Received;
                for reg in (0..GPRS as u8).filter(|&reg| destroyed >> reg & 1 != 0) {
                    if reg != ESP && !(reg == EAX && is_given) {
                        set(reg, Held::Nothing);
                    }
                }
                let old = of(ESP);
                match summary.stack {
                    StackDelta::CalleePops(bytes) => set(ESP, old.moved(by(bytes.into()))),
                    // How much it removes is not known.
                    StackDelta::Unknown => {
                        if let Kind::Entry { reg: ESP, delta } = state.reg(ESP).kind() {
                            self.lost = self.lost.max(Some(delta));
                        }
                        set(ESP, old.moved(None));
                    }
                    // The record that it links is at ESP.
                    StackDelta::LinksFrame => set(ESP, old),
                }
            }
            Op::Generic {
                reads,
                writes,
                partial,
                conditional,
                also,
                incomplete,
                adds,
                store,
                ..
            } => {
                let step = i32::from(also.step());
                let to = store
                    .filter(|_| step == 0)
                    .map(|mem| Mem { size: 4, ..mem });
                if let Some(mem) = to
                    && let slot @ (Slot::Frame(_) | Slot::Variable(_)) = self.slot(now, state, mem)
                {
                    // It changes what is there.
                    let there = self.kept.get(slot, self.block, pay)?;
                    let more = (adds != 0).then(|| Span::at(adds.into()));
                    self.kept.put(slot, there.moved(more), pay)?;
                }
                let of = |reg: Gpr| self.reg(now, state, reg);
                let repeated = (writes | conditional) >> ECX & 1 != 0;
                for reg in (0..GPRS as u8).filter(|&reg| op.written() >> reg & 1 != 0) {
                    let (bit, old) = (1 << reg, of(reg));
                    let held = if incomplete {
                        Held::Nothing
                    } else if (step != 0 || repeated) && matches!(reg, ESI | EDI) {
                        old.moved(Some(extent(now, state, op).unwrap_or(Span {
                            low: 0,
                            high: i32::MAX,
                        })))
                    } else if conditional & !partial & bit != 0 {
                        old
                    } else if (partial | reads) & bit != 0 {
                        old.moved(None)
                    } else {
                        Held::Nothing
                    };
                    set(reg, held);
                }
            }
            Op::Ret { pop } => {
                way = by(4 + i32::from(pop));
                set(ESP, of(ESP).moved(way));
            }
        }
        let mut write = None;
        writes(op, |mem, _| write = Some(mem));
        self.pushed = match *op {
            Op::Push { delta: -4, .. } => pushed,
            Op::Pop {
                dst,
                store: None,
                delta: 4,
            } if dst.is_none_or(|dst| dst.reg != ESP) => {
                pushed.pop();
                pushed
            }
            Op::Call { .. } => Pushed::default(),
            _ if op.written() >> ESP & 1 != 0 => Pushed::default(),
            // An address of the frame may be of one of them.
            _ if let Some(mem) = write
                && self.address(now, state, mem).frame().is_some() =>
            {
                Pushed::default()
            }
            _ => pushed,
        };
        let (was_known, old) = match state.reg(ESP).kind() {
            Kind::Entry { reg: ESP, delta } => (true, Low::at(delta)),
            _ => (false, now.low),
        };
        out.is_moved = now.is_moved && !was_known;
        out.low = match *op {
            Op::Call { .. } => {
                let bytes = stepped(op, &self.code.program.summaries);
                let bytes = bytes.and_then(|bytes| i32::try_from(bytes).ok());
                bytes.map_or(old.lost(), |bytes| old.moved(Span::at(bytes)))
            }
            _ if op.written() >> ESP & 1 == 0 => old,
            _ => {
                out.is_moved |= way.is_none();
                way.map_or(old, |way| old.moved(way))
            }
        };
        if let Some(mem) = write.filter(|_| !matches!(op, Op::Push { .. } | Op::PushAll { .. })) {
            if mem.segment != Segment::Flat {
                // A new record is at ESP.
                out.low.room = 0;
                out.low.above = out.low.above.max(0);
            } else if let Some(at) = self.address(now, state, mem).frame() {
                out.low = out.low.written(at.low);
            }
        }
        Ok(out)
    }

    /// Gives the writes of `op` that may go to a record and have no single place, and returns whether
    /// one of them may link another record.
    fn look(
        &mut self,
        index: u32,
        now: &Point,
        state: &State,
        op: &Op,
        pay: &mut Pay<'_>,
    ) -> Result<bool, Exhaustion> {
        let mut links = false;
        let mut write = None;
        writes(op, |mem, _| write = Some(mem));
        if let Some(mem) = write {
            // A bit is in one dword, whatever the size of the access.
            let own = match mem.size {
                0 => (mem.bit != NO_REG).then_some(4),
                size => Some(size.into()),
            };
            let size = own.or_else(|| Some(extent(now, state, op)?.high.into()));
            let is_sized = mem.size != 0 || repeats(state, op).is_some();
            let to = transfer::address(state, mem, self.code.sets);
            let has_place = to.is_some_and(|(at, _)| matches!(at, Kind::Entry { reg: ESP, .. }));
            // The search of the records takes what has one place.
            if has_place && is_sized {
                return Ok(links);
            }
            let at = self.address(now, state, mem);
            let end = |high: i32| match size {
                Some(size) if high != i32::MAX => clamped(i64::from(high) + size),
                _ => i32::MAX,
            };
            links = at.thread().is_some_and(|at| at.low < 4 && end(at.high) > 0);
            let end_of = |from: i32| {
                let size = size.unwrap_or(i32::MAX.into());
                clamped(i64::from(mem.disp as i32) + i64::from(from) + size)
            };
            let esp = self.reg(now, state, ESP).frame();
            let by = match esp.filter(|_| !now.is_moved) {
                Some(_) if mem.base == ESP && mem.index == NO_REG => {
                    let by = now.low.by(end_of);
                    if !self.is_over(by) {
                        return Ok(links);
                    }
                    by
                }
                _ => By::Address,
            };
            let reach = at.frame().map(|place| Reach {
                op: index,
                low: place.low,
                high: end(place.high),
                by,
                under: rests(state, [mem.base, mem.index]),
                is_below: false,
            });
            self.give(reach, pay)?;
        }
        let Op::Call { summary } = *op else {
            return Ok(links);
        };
        let esp = self.reg(now, state, ESP);
        // The callee writes from its return address down, over every record that ESP is above.
        let by = match now.is_moved {
            true => By::Address,
            false => now.low.by(|from| from),
        };
        let is_above = self.is_over(by);
        // The search of the records takes an ESP that is known.
        if let Some(at) = esp
            .frame()
            .filter(|_| is_above && !is_exact(state.reg(ESP)))
        {
            let reach = Reach {
                op: index,
                low: i32::MIN,
                high: at.high,
                by,
                under: rests(state, [ESP, NO_REG]),
                is_below: false,
            };
            self.give(Some(reach), pay)?;
        }
        let summary = self.code.program.summaries.get(summary as usize);
        let Some(summary) = summary.filter(|summary| !summary.left.is_empty()) else {
            return Ok(links);
        };
        let (base, from) = match summary.left.base() {
            Received::Register(ESP) | Received::Record => return Ok(links),
            Received::Register(reg) => (self.reg(now, state, reg), reg),
            Received::Argument(at) => {
                let held = self.load(now, state, Mem::stack(at - 4, 4), 0, pay)?;
                (held, ESP)
            }
        };
        let left = summary.left.writes();
        pay(left.len() as u64)?;
        for write in left.iter().filter(|_| base.frame().is_some()) {
            let place = base.frame().map(|place| place.plus(Span::at(write.disp)));
            let reach = place.map(|place| Reach {
                op: index,
                low: place.low,
                high: place.high.saturating_add(write.size as i32),
                by: By::Received,
                under: rests(state, [from, NO_REG]),
                is_below: false,
            });
            self.give(reach, pay)?;
        }
        Ok(links)
    }

    /// Whether a write by `by` may be over a record that is linked.
    fn is_over(&self, by: By) -> bool {
        let By::Esp {
            least, more, above, ..
        } = by
        else {
            return true;
        };
        // One that ends below every record that is linked is as a push.
        let is_low = least
            .zip(self.all)
            .is_none_or(|(least, all)| least <= all.low);
        above > 0 || least.is_some() && (more > 0 || !is_low)
    }

    /// Leaves out a write that no record is near.
    fn give(&mut self, reach: Option<Reach>, pay: &mut Pay<'_>) -> Result<(), Exhaustion> {
        pay(1)?;
        let near = self.near;
        let reach = reach.filter(|reach| reach.low < near.high && reach.high > near.low);
        self.given.extend(reach);
        Ok(())
    }

    fn bytes(&self) -> usize {
        self.kept.bytes() + self.given.capacity() * size_of::<Reach>()
    }
}

fn clamped(at: i64) -> i32 {
    at.clamp(i32::MIN.into(), i32::MAX.into()) as i32
}

/// What the values of `regs` rest on.
fn rests(state: &State, regs: [Gpr; 2]) -> HypothesisSet {
    let values = regs
        .into_iter()
        .filter_map(|reg| state.regs.get(usize::from(reg)));
    values.fold(HypothesisSet::EMPTY, |all, value| {
        all.union(value.hypotheses())
    })
}

/// How many bytes a string instruction writes, `None` when nothing bounds how many times it repeats.
fn extent(now: &Point, state: &State, op: &Op) -> Option<Span> {
    let Op::Generic { also, writes, .. } = *op else {
        return None;
    };
    let step = i32::from(also.step());
    if step == 0 || writes >> ECX & 1 == 0 {
        return (step != 0).then(|| Span::at(step));
    }
    let count = number(state.reg(ECX)).or(now.regs[usize::from(ECX)].number());
    let count = count.filter(|count| count.low >= 0)?;
    count.each(|one| one * i64::from(step))
}

/// The variable of the program that `mem` is.
fn variable(state: &State, mem: Mem, sets: &Sets) -> Option<u32> {
    match transfer::address(state, mem, sets)?.0 {
        Kind::Const(at) if mem.size == 4 => Some(at),
        _ => None,
    }
}

/// What `op` gives of `old` and `other`.
fn binary(op: BinOp, old: Held, other: Held) -> Held {
    // An address may still be there, moved by any number.
    let made = old.moved(None).join(other.moved(None));
    match op {
        BinOp::Add => old.plus(other),
        // A number less an address still has the address. Anything else less an address is the
        // bytes from one to the other, which nothing bounds.
        BinOp::Sub if other.is_address() && old.number().is_some() => made,
        BinOp::Sub if other.is_address() => Held::Nothing,
        BinOp::Sub => old.plus(
            other
                .number()
                .map_or(Held::Nothing, |by| Held::Number(by.negated())),
        ),
        BinOp::And => {
            let most = |held: Held| Some(held.number().filter(|one| one.low >= 0)?.high);
            let most = most(old).into_iter().chain(most(other)).min();
            let mask = |held: Held| held.number().and_then(Span::only);
            match (most, mask(other)) {
                // No address is as low as that.
                (Some(high), _) if high < LOWEST || !made.is_address() => {
                    Held::Number(Span { low: 0, high })
                }
                (Some(_), _) => made,
                // It clears the lowest bits.
                (None, Some(mask)) => old.moved(Some(Span {
                    low: mask + 1,
                    high: 0,
                })),
                (None, None) => made,
            }
        }
        BinOp::Or | BinOp::Xor => made,
    }
}
