//! What an instruction or a call may write in memory.
//!
//! A function does the same thing to an object whether it writes there itself or by a routine, so
//! both are told in one form. The places are told by what a register or a stack argument has right
//! before the instruction, or at the entry of the routine. Who reads the writes says what those have
//! there.
//!
//! These are the writes that some path makes. What a routine leaves for certain, on every path, is
//! told apart ([`Left`]).
//!
//! A write that a certain one covers on every path to the return is not one of those of a routine,
//! nor is one that puts back what was there.

use super::domain::{ESP, Kind, Value};
use super::effects::{CallSummary, StackDelta};
use super::hypotheses::HypothesisSet;
use super::left::{self, DWORD, MOST_LEFT, Reached, Received, SHARED};
use super::solve::JOIN_WORK;
use super::state::{Keys, State};
use super::{Exhaustion, Gpr};
use crate::Budget;
use crate::cfg::{CfgStop, search_work, sort_work};

pub(super) mod list;

/// Where the address of a write comes from.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Base {
    Register(Gpr),
    /// The dword at this distance from the ESP of the entry of the routine.
    Argument(i32),
    /// The frame of the caller, by the distance from the ESP of the entry of the routine, from 4
    /// on.
    Frame,
    /// The data of the image, by the address.
    Fixed,
    /// The record that `fs:[0]` has at the call, also by the address that `fs:[18h]` gives.
    Record,
    /// An address that is only calculated, which can be any one.
    Any,
}

/// How much of what is at the address the write can change.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Extent {
    Bytes(u8),
    /// More bytes than [`Extent::Bytes`] tells, which is the only reason not to say how many.
    Past,
    /// Any byte from there on.
    From,
    /// Any byte of what the base has.
    Anywhere,
}

/// What the write puts there.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Put {
    Number(u32),
    /// What the base has, plus this distance.
    Received(Base, i32),
    /// A value that comes from somewhere that is not told, whole.
    Unknown,
    /// A value that the code makes by a calculation or in parts.
    Made,
}

/// A write that a routine, or one that it calls, may make before it returns, or that an instruction
/// makes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MayWrite {
    pub base: Base,
    /// The object is what is at this distance from the base, and the base itself without it.
    pub via: Option<i32>,
    /// From the object, or the address with [`Base::Fixed`].
    pub disp: i32,
    pub extent: Extent,
    pub value: Put,
    /// Every path to a return makes it, and no other of the list may be over it.
    pub always: bool,
    /// The image that has `site` and the number, 0 for the one of the call.
    pub image: u16,
    /// The instruction, as an RVA.
    pub site: u32,
}

/// Whether the body of a routine and those of the ones that it calls were read.
#[expect(dead_code, reason = "no list goes past the routine called")]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Read {
    Whole,
    /// Some were not, the first one called at this RVA.
    Unread(u32),
    Cut(Exhaustion),
}

impl MayWrite {
    /// The end of the bytes that it may change from its base on.
    fn end(&self) -> i64 {
        match self.extent {
            Extent::Bytes(size) => i64::from(self.disp) + i64::from(size),
            Extent::Past | Extent::From | Extent::Anywhere => i64::MAX,
        }
    }

    /// The end, from its base, of what it is taken to change in the frame of the caller. Past an
    /// address that the caller gives, [`super::frame::exposure`] says how far one that left gets. By
    /// the ESP of the routine the caller gave none.
    fn told_end(&self) -> i64 {
        match self.extent {
            Extent::Past | Extent::From | Extent::Anywhere if self.base != Base::Frame => {
                (i64::from(self.disp) + i64::from(DWORD)).max(0)
            }
            _ => self.end(),
        }
    }

    /// The order of a list, first by all but the instruction.
    fn order(&self) -> (impl Ord + use<>, u32) {
        let place = (self.base, self.via, self.disp, self.extent);
        ((place, self.value, self.always, self.image), self.site)
    }

    /// The bytes from the object that it may change, up to before the second one.
    fn bytes(&self) -> (i64, i64) {
        let first = i64::from(self.disp);
        match self.extent {
            Extent::Bytes(size) => (first, first + i64::from(size)),
            Extent::Past | Extent::From => (first, i64::MAX),
            Extent::Anywhere => (i64::MIN, i64::MAX),
        }
    }
}

/// What a call may leave, as a part of a list of writes.
#[derive(Clone, Copy, Debug, Default, Eq, Ord, PartialEq, PartialOrd)]
pub struct MayLeave {
    pub first: u32,
    pub count: u32,
}

impl MayLeave {
    pub(crate) const NOTHING: Self = Self { first: 0, count: 0 };

    /// The ones of `all` that it is.
    pub(crate) fn of(self, all: &[MayWrite]) -> &[MayWrite] {
        let first = self.first as usize;
        all.get(first..first + self.count as usize).unwrap_or(&[])
    }
}

/// The lists of the routines read, one after the other.
#[derive(Debug, Default)]
pub(crate) struct Writes {
    all: Vec<MayWrite>,
    /// The bytes charged for them and not yet told.
    pub charged: u64,
}

impl Writes {
    pub(crate) fn all(&self) -> &[MayWrite] {
        &self.all
    }

    /// Where the next list starts.
    pub(crate) fn end(&self) -> usize {
        self.all.len()
    }

    /// What was added since the list ended at `first`.
    pub(crate) fn since(&self, first: usize) -> MayLeave {
        MayLeave {
            first: first as u32,
            count: (self.all.len() - first) as u32,
        }
    }

    /// Adds `more`, whose bytes are charged before.
    pub(crate) fn add(&mut self, budget: &mut Budget, more: &[MayWrite]) -> Result<(), Exhaustion> {
        let needed = self.all.len() + more.len();
        if needed > self.all.capacity() {
            let held = budget.used().memory_bytes;
            let room = needed.max(2 * self.all.capacity());
            let grown = budget.allocate(&mut self.all, room);
            self.charged += budget.used().memory_bytes - held;
            grown.map_err(|error| Exhaustion::Cfg(CfgStop::Budget(error).resource()))?;
        }
        self.all.extend_from_slice(more);
        Ok(())
    }
}

/// A part of the frame of a caller that a call may change.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Changed {
    pub at: i32,
    /// Before which position it ends, [`i32::MAX`] for all from there on.
    pub end: i32,
    /// What every path leaves there, when the caller has it.
    pub value: Option<(Value, Put)>,
    /// Whether what it puts there may be an address of the frame of the caller.
    pub is_frame: bool,
    /// What the address rests on.
    pub rests: HypothesisSet,
}

/// Adds to `out`, which has what the callee of `summary` leaves for certain, what the writes of
/// `list` may change in the frame of the caller that calls it in `state`. A write whose end is not told
/// may be anywhere from where it starts up to the address that the routine got. The writes by what is
/// no address of the frame are passed over together, and the places have no value when one of those may
/// be over them.
pub(super) fn in_frame(
    state: &State,
    summary: &CallSummary,
    list: &[MayWrite],
    keys: &Keys,
    pay: &mut dyn FnMut(u64) -> Result<(), Exhaustion>,
    out: &mut Reached,
) -> Result<(), Exhaustion> {
    if list.is_empty() {
        return Ok(());
    }
    let shared = state.reg(ESP).hypotheses();
    let shared = shared.union(summary.stack_hypotheses).union(SHARED);
    let known = |value: Value| match value.kind() {
        Kind::Entry { reg: ESP, delta } if value.hypotheses().is_subset(shared) => {
            Some((delta, value.hypotheses()))
        }
        _ => None,
    };
    let esp = known(state.reg(ESP)).and_then(|(esp, rests)| Some((esp.checked_sub(4)?, rests)));
    // The arguments that the callee removes are its own.
    let own = match summary.stack {
        StackDelta::CalleePops(bytes) => 4 + i32::from(bytes),
        StackDelta::Unknown | StackDelta::LinksFrame => 4,
    };
    let left = Told::of(out, pay)?;
    let mut may: Vec<Changed> = Vec::new();
    let mut rest = list;
    let mut is_loose = false;
    while let Some(first) = rest.first() {
        let base = first.base;
        pay(2 * search_work(rest.len()))?;
        let (of_base, others) = rest.split_at(rest.partition_point(|one| one.base == base));
        rest = others;
        let direct = of_base.partition_point(|one| one.via.is_none());
        is_loose |= direct < of_base.len();
        let of_base = &of_base[..direct];
        let from = match base {
            Base::Frame => {
                let is_callers = |one: &MayWrite| one.end() > i64::from(own);
                pay(of_base.len() as u64)?;
                out.anywhere |= esp.is_none() && of_base.iter().any(is_callers);
                esp
            }
            _ => caller_value(state, base, 0, keys, pay)?.and_then(known),
        };
        let Some((from, rests)) = from else {
            is_loose |= !matches!(base, Base::Fixed | Base::Record);
            continue;
        };
        let is_left = Base::from(summary.left.base()) == base;
        pay((of_base.len() + left.count) as u64)?;
        let mut told = left.all().iter().peekable();
        for write in of_base {
            if base == Base::Frame && write.end() <= i64::from(own) {
                continue;
            }
            let Some(at) = from.checked_add(write.disp) else {
                continue;
            };
            let mut one = Changed {
                at,
                end: (i64::from(from) + write.told_end()).min(i32::MAX.into()) as i32,
                value: None,
                is_frame: !matches!(write.value, Put::Number(_)),
                rests,
            };
            while told.next_if(|(_, end)| *end <= at).is_some() {}
            let is_over = |(start, end): &&(i32, i32)| *start <= at && *end >= one.end;
            if is_left && told.peek().is_some_and(is_over) {
                continue;
            }
            if matches!(write.extent, Extent::Bytes(DWORD)) {
                let value = match write.value {
                    Put::Number(number) => Some(Value::constant(number)),
                    Put::Received(from, more) => caller_value(state, from, more, keys, pay)?,
                    Put::Unknown | Put::Made => None,
                };
                if let Some(value) = value {
                    if is_there(state, value, at, keys, pay)? {
                        continue;
                    }
                    one.is_frame = value.may_be_frame();
                    one.value = write.always.then_some((value, write.value));
                }
            }
            may.push(one);
        }
    }
    if !may.is_sorted_by_key(|one| (one.at, one.end)) {
        pay(sort_work(may.len()))?;
        may.sort_unstable_by_key(|one| (one.at, one.end));
    }
    if is_loose {
        may.iter_mut().for_each(|one| one.value = None);
    }
    apart(&mut may, &left);
    out.may = may;
    Ok(())
}

/// Leaves in the sorted `may` no value of a place that another of them or of `left` may be over,
/// since which one was written last is not known, and joins the ones that follow each other without
/// a value.
fn apart(may: &mut Vec<Changed>, left: &Told) {
    let mut told = left.all().iter().peekable();
    let mut before: Option<usize> = None;
    for at in 0..may.len() {
        let one = may[at];
        while told.next_if(|(_, end)| *end <= one.at).is_some() {}
        if told.peek().is_some_and(|(start, _)| *start < one.end) {
            may[at].value = None;
        }
        if let Some(before) = before
            && one.at < may[before].end
        {
            may[at].value = None;
            may[before].value = None;
        }
        if before.is_none_or(|before| may[before].end < one.end) {
            before = Some(at);
        }
    }
    may.dedup_by(|one, last| {
        let end = one.end.max(last.end);
        // One that is longer than a size tells has no class of its own.
        let is_told = end == last.end || u8::try_from(i64::from(end) - i64::from(last.at)).is_ok();
        let is_one = (one.value, last.value) == (None, None)
            && (one.is_frame, one.rests) == (last.is_frame, last.rests);
        let is_joined = is_told && is_one && one.at <= last.end;
        if is_joined {
            last.end = end;
        }
        is_joined
    });
}

/// Where the callee leaves something for certain, from which position to before which, in order.
struct Told {
    all: [(i32, i32); 2 * MOST_LEFT],
    count: usize,
}

impl Told {
    fn of(
        out: &Reached,
        pay: &mut dyn FnMut(u64) -> Result<(), Exhaustion>,
    ) -> Result<Self, Exhaustion> {
        pay(out.writes.len() as u64)?;
        let mut told = Self {
            all: [(0, 0); 2 * MOST_LEFT],
            count: 0,
        };
        for one in out.writes.iter().flatten() {
            told.all[told.count] = (one.at, one.at.saturating_add(one.size.into()));
            told.count += 1;
        }
        let all = &mut told.all[..told.count];
        if !all.is_sorted() {
            pay(sort_work(all.len()))?;
            all.sort_unstable();
        }
        Ok(told)
    }

    fn all(&self) -> &[(i32, i32)] {
        &self.all[..self.count]
    }
}

/// What the caller has in `base` at the call, plus `more`.
fn caller_value(
    state: &State,
    base: Base,
    more: i32,
    keys: &Keys,
    pay: &mut dyn FnMut(u64) -> Result<(), Exhaustion>,
) -> Result<Option<Value>, Exhaustion> {
    let from = match base {
        Base::Register(reg) => Received::Register(reg),
        Base::Frame => Received::Register(ESP),
        Base::Argument(at) => Received::Argument(at),
        Base::Fixed | Base::Record | Base::Any => return Ok(None),
    };
    left::given(state, from, more, keys, pay)
}

/// Whether the caller has `value` at `at`.
fn is_there(
    state: &State,
    value: Value,
    at: i32,
    keys: &Keys,
    pay: &mut dyn FnMut(u64) -> Result<(), Exhaustion>,
) -> Result<bool, Exhaustion> {
    if !matches!(
        value.kind(),
        Kind::Const(_) | Kind::Entry { .. } | Kind::Origin { .. }
    ) {
        return Ok(false);
    }
    pay(search_work(keys.len()) + JOIN_WORK)?;
    Ok(match keys.binary_search(&at) {
        Ok(slot) => state.slot_paid(slot, keys, &mut &mut *pay)?.kind() == value.kind(),
        Err(_) => false,
    })
}

impl From<Received> for Base {
    fn from(from: Received) -> Self {
        match from {
            Received::Register(ESP) => Base::Frame,
            Received::Register(reg) => Base::Register(reg),
            Received::Argument(at) => Base::Argument(at),
            Received::Record => Base::Record,
        }
    }
}

/// The writes of `list`, of a routine that is called at `site`, by what the caller has before the
/// call. The frame of the caller is by its ESP.
pub(crate) fn at_call(list: &[MayWrite], site: u32) -> impl Iterator<Item = MayWrite> {
    list.iter().map(move |one| {
        let mut one = MayWrite { site, ..*one };
        if one.base == Base::Frame {
            one.base = Base::Register(ESP);
            // The call puts the return address.
            let from = one.via.as_mut().unwrap_or(&mut one.disp);
            *from = from.saturating_sub(4);
        }
        one
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dataflow::EAX;

    #[test]
    fn a_call_has_the_writes_of_its_routine_by_its_own_stack() {
        let write = |base, via, disp| MayWrite {
            base,
            via,
            disp,
            extent: Extent::Bytes(DWORD),
            value: Put::Unknown,
            always: true,
            image: 0,
            site: 0x10,
        };
        let list = [
            write(Base::Register(EAX), None, 8),
            write(Base::Argument(4), Some(8), 12),
            write(Base::Frame, None, 8),
            write(Base::Frame, Some(8), 12),
        ];
        let found: Vec<_> = at_call(&list, 0x1000)
            .map(|one| (one.base, one.via, one.disp, one.site))
            .collect();
        let stack = Base::Register(ESP);
        assert_eq!(
            found,
            [
                (Base::Register(EAX), None, 8, 0x1000),
                (Base::Argument(4), Some(8), 12, 0x1000),
                (stack, None, 4, 0x1000),
                (stack, Some(4), 12, 0x1000),
            ]
        );
    }
}
