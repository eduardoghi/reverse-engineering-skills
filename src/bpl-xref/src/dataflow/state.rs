//! Register, stack and memory states at a point.

use super::domain::{self, Arena, GPRS, Gpr, Kind, Sets, Value};
use super::hypotheses::{Hypothesis, HypothesisSet};

/// The stack positions of a flow, `K(f)`. Each key is the offset of a dword
/// from the entry stack pointer (`Entry(ESP, e)`), sorted, at most
/// [`MAX_KEYS`] of them.
pub type Keys = [i32];

/// Most stack positions of one flow.
pub const MAX_KEYS: usize = 128;

/// The eight registers, the stack positions and the escape bit at one point,
/// and whether the point is reached only if a call that may not return
/// returns. A point that no execution reaches has every register `Bot`, and a
/// reached point has none.
///
/// Positions are kept sparse, by their index in the keys of the flow, and a
/// missing one holds what `base` gives. A local holds `TopF` and an incoming
/// argument its entry value, or `TopF` once every position was forgotten at
/// once, each with the hypotheses of its side. Joins keep one form for each
/// state (`State::normalize`). A position whose value is unknown holds
/// `TopF` or `Top`, never `Bot`.
///
/// `escaped` tells that a frame address may be stored where no position
/// follows it (memory outside the stack, a position outside the keys) or
/// given to a callee. While it is off, a pointer that is not a frame address
/// cannot reach a local position, and memory outside the positions holds no
/// frame address. `memory` holds the hypotheses that this rests on, and
/// grows on every path, the escaped ones included, so that the transfers
/// stay monotone.
///
/// The reach mark is not a hypothesis of the values. A value at a point
/// speaks only of the executions that reach the point, so it does not depend
/// on a call returning. The mark is true when every path from the entry
/// crosses such a call, the join is their conjunction, and `true` is the
/// lower element.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct State {
    pub(crate) regs: [Value; GPRS],
    pub(crate) slots: Slots,
    pub(crate) base: Base,
    pub(crate) escaped: bool,
    pub(crate) memory: HypothesisSet,
    pub(crate) needs_return: bool,
}

impl State {
    /// Whether this state over `sets` is `other` over `others`.
    pub(crate) fn same(&self, sets: &Sets, other: &State, others: &Sets) -> bool {
        let (left, right) = (self.slots.listed(), other.slots.listed());
        let same = |(&one, &two)| sets.same(one, two, others);
        self.base == other.base
            && self.escaped == other.escaped
            && self.memory == other.memory
            && self.needs_return == other.needs_return
            && self.regs.iter().zip(&other.regs).all(same)
            && left.len() == right.len()
            && left
                .iter()
                .zip(right)
                .all(|((at, one), (to, two))| at == to && same((one, two)))
    }

    pub const UNREACHED: State = State {
        regs: [Value::BOT; GPRS],
        slots: Slots::EMPTY,
        base: Base::INITIAL,
        escaped: false,
        memory: HypothesisSet::EMPTY,
        needs_return: true,
    };

    /// The state at the function entry, each register its own entry value,
    /// each position its initial value and no escape.
    pub fn entry() -> State {
        State {
            regs: std::array::from_fn(|reg| Value::entry(reg as Gpr, 0)),
            slots: Slots::EMPTY,
            base: Base::INITIAL,
            escaped: false,
            memory: HypothesisSet::EMPTY,
            needs_return: false,
        }
    }

    /// The state over `keys` that an exception handler receives from the block
    /// that ends with the opening of its frame, whose exit has the reach mark
    /// `needs_return`. The RTL gives control
    /// with every register undefined, the frame pointer included unless `ebp`
    /// gives it, every position unknown and the escape on.
    pub fn havoc(needs_return: bool, ebp: Option<Value>, keys: &Keys) -> State {
        let mut regs = [Value::top_f(HypothesisSet::EMPTY); GPRS];
        if let Some(ebp) = ebp {
            regs[usize::from(super::domain::EBP)] = ebp;
        }
        State {
            regs,
            slots: Slots::EMPTY,
            base: Base {
                forgotten: has_args(keys),
                ..Base::INITIAL
            },
            escaped: true,
            memory: HypothesisSet::EMPTY,
            needs_return,
        }
    }

    pub fn reached(&self) -> bool {
        !self.regs[0].is_bot()
    }

    pub fn reg(&self, reg: Gpr) -> Value {
        self.regs[usize::from(reg)]
    }

    /// The value of the position at `index` of `keys`, by a search of the list
    /// ([`Slots::find`]).
    pub fn slot(&self, index: usize, keys: &Keys) -> Value {
        let found = self.slots.find(index, keys.len());
        match self.slots.get(found) {
            Some(&(at, value)) if usize::from(at) == index => value,
            _ => self.base.absent(keys[index]),
        }
    }

    /// [`State::slot`], paid before it runs.
    pub(crate) fn slot_paid<E>(
        &self,
        index: usize,
        keys: &Keys,
        pay: &mut impl FnMut(u64) -> Result<(), E>,
    ) -> Result<Value, E> {
        pay(self.slots.find_work(index, keys.len()))?;
        Ok(self.slot(index, keys))
    }

    /// Positions that the list holds.
    pub(crate) fn listed(&self) -> usize {
        self.slots.len()
    }

    /// Sets the position at `index`, dropping it when it holds its initial
    /// value.
    pub(crate) fn set_slot(&mut self, index: usize, value: Value, keys: &Keys) {
        let at = index as u8;
        let initial = self.base.absent(keys[index]);
        let place = self.slots.find(index, keys.len());
        let found = self.slots.get(place).is_some_and(|&(key, _)| key == at);
        match self.slots.list() {
            Some(list) if found && value == initial => {
                list.tally(list.entries[place].1, keys[index] < 0, false);
                list.entries.remove(place);
                if list.entries.is_empty() {
                    self.slots = Slots::EMPTY;
                }
            }
            Some(list) if found => list.set(place, value, keys),
            _ if value == initial => {}
            Some(list) => {
                // Exact capacity, since the bytes of the positions count
                // toward the memory ceiling of the flow.
                list.entries.reserve_exact(1);
                list.entries.insert(place, (at, value));
                list.tally(value, keys[index] < 0, true);
            }
            None => self.slots = Slots::of(vec![(at, value)], keys),
        }
    }

    /// Gives the positions the one form that their values determine, so
    /// that equal states compare equal. Each side takes as its base the
    /// value of its first position that a base can give, and lists the
    /// others that differ from it.
    pub(crate) fn normalize(&mut self, keys: &Keys) {
        spend(keys.len() as u64);
        let values = self.values(keys);
        self.set_slots(&values, keys);
    }

    /// The value of every key, in their order, by one walk of the list. One unit per key,
    /// which the caller spends.
    fn values(&self, keys: &Keys) -> Vec<Value> {
        let mut listed = self.slots.iter().peekable();
        (0..keys.len())
            .map(|index| {
                listed
                    .next_if(|&&(at, _)| usize::from(at) == index)
                    .map_or(self.base.absent(keys[index]), |&(_, value)| value)
            })
            .collect()
    }

    /// Sets every position, `values` in the order of `keys`, in the form
    /// that [`normalize`](Self::normalize) gives. At most `3 * keys + 1` units.
    fn set_slots(&mut self, values: &[Value], keys: &Keys) {
        // One unit, one per key for the walk of the locals, which also finds where the
        // incoming arguments start, and for the search of the base of the arguments, and
        // one per key for the count of the list and for the list.
        spend(1);
        let mut base = Base::INITIAL;
        let mut split = 0;
        let mut found = false;
        while split < keys.len() && keys[split] < 0 {
            spend(1);
            if !found && values[split].kind() == Kind::TopF {
                base.locals = values[split].hypotheses();
                found = true;
            }
            split += 1;
        }
        if let Some(value) = values
            .iter()
            .zip(keys)
            .skip(split)
            .inspect(|_| spend(1))
            .find_map(|(&value, &key)| {
                (value.kind() == Kind::TopF || value == entry_arg(key, value.hypotheses()))
                    .then_some(value)
            })
        {
            base.forgotten = value.kind() == Kind::TopF;
            base.args = value.hypotheses();
        }
        spend(keys.len() as u64);
        let kept = values
            .iter()
            .zip(keys)
            .filter(|&(&value, &key)| value != base.absent(key))
            .count();
        self.base = base;
        self.slots = Slots::exact(
            kept,
            values
                .iter()
                .enumerate()
                .map(|(index, &value)| (index as u8, value)),
            |&(at, value)| value != base.absent(keys[usize::from(at)]),
            keys,
        );
    }

    /// Every position `TopF`, with `locals` or `args` and the hypotheses of
    /// every position of its side, which keeps the transfers monotone. Any
    /// value holds whatever its hypotheses, so their union loses nothing. A
    /// side with every position listed has none that holds its base, whose
    /// hypotheses may then come from values that later writes replaced, so
    /// the base does not count there.
    pub(crate) fn forget(&mut self, keys: &Keys, locals: HypothesisSet, args: HypothesisSet) {
        let (mut low, mut high) = (locals, args);
        let (all_locals, all_args) = whole_sides(&self.slots, self.slots.locals(), keys);
        if !all_locals {
            low = low.union(self.base.locals);
        }
        if !all_args {
            high = high.union(self.base.args);
        }
        for &(at, value) in self.slots.iter() {
            spend(1);
            if keys[usize::from(at)] >= 0 {
                high = high.union(value.hypotheses());
            } else {
                low = low.union(value.hypotheses());
            }
        }
        self.slots = Slots::EMPTY;
        self.base = Base {
            forgotten: has_args(keys),
            locals: if has_locals(keys) {
                low
            } else {
                HypothesisSet::EMPTY
            },
            args: if has_args(keys) {
                high
            } else {
                HypothesisSet::EMPTY
            },
        };
    }

    /// [`State::forget`], paid before it runs, one unit per listed position.
    pub(crate) fn forget_paid<E>(
        &mut self,
        keys: &Keys,
        locals: HypothesisSet,
        args: HypothesisSet,
        pay: &mut impl FnMut(u64) -> Result<(), E>,
    ) -> Result<(), E> {
        pay(self.slots.len() as u64)?;
        self.forget(keys, locals, args);
        Ok(())
    }

    /// Every position with `locals` or `args` more, as a write that cannot reach any of them
    /// unless those hypotheses fail. The listed values take them in place, and the list is
    /// built again, once and with its exact capacity, only when one of them now holds what the
    /// base gives. Paid before each step, one unit per listed position, and as many more when
    /// the list is built again.
    pub(crate) fn assume_all<E>(
        &mut self,
        keys: &Keys,
        locals: HypothesisSet,
        args: HypothesisSet,
        pay: &mut impl FnMut(u64) -> Result<(), E>,
    ) -> Result<(), E> {
        pay(self.slots.len() as u64)?;
        if has_locals(keys) {
            self.base.locals = self.base.locals.union(locals);
        }
        if has_args(keys) {
            self.base.args = self.base.args.union(args);
        }
        let base = self.base;
        let differs = |&(at, value): &(u8, Value)| value != base.absent(keys[usize::from(at)]);
        let Some(list) = self.slots.list() else {
            return Ok(());
        };
        let mut kept = 0;
        for at in 0..list.entries.len() {
            spend(1);
            let (index, value) = list.entries[at];
            let added = if keys[usize::from(index)] >= 0 {
                args
            } else {
                locals
            };
            list.set(at, value.assuming(added), keys);
            kept += usize::from(differs(&list.entries[at]));
        }
        if kept != list.entries.len() {
            pay(list.entries.len() as u64)?;
            let slots = std::mem::take(&mut self.slots);
            self.slots = Slots::exact(kept, slots.iter().copied(), differs, keys);
        }
        Ok(())
    }

    /// Sets each key of the indexes `range` to what `f` gives from its index and its value,
    /// as [`State::set_slot`] on each of them in order gives, since a listed position never
    /// holds what the base gives. The listed keys of the range change in place, and the list
    /// is built again, once and with its exact capacity, only when a key enters or leaves it,
    /// `f` giving again the value of each key that it did not list. So `f` must give the same
    /// value for the same arguments. Paid before each step, the search of the range in the
    /// list and one unit per key of the range, and, when the list is built again, one unit per
    /// listed position and per key of the range.
    pub(crate) fn rewrite<E>(
        &mut self,
        keys: &Keys,
        range: std::ops::Range<usize>,
        pay: &mut impl FnMut(u64) -> Result<(), E>,
        mut f: impl FnMut(usize, Value) -> Value,
    ) -> Result<(), E> {
        if range.is_empty() {
            return Ok(());
        }
        let len = self.slots.len();
        pay(self.slots.find_work(range.start, keys.len()) + range.len() as u64)?;
        let start = self.slots.find(range.start, keys.len());
        let base = self.base;
        let absent = |index: usize| base.absent(keys[index]);
        let (mut inside, mut left, mut entered) = (0, 0, 0);
        let mut list = self.slots.list();
        for index in range.clone() {
            spend(1);
            match list.as_deref_mut() {
                Some(list)
                    if list
                        .entries
                        .get(start + inside)
                        .is_some_and(|&(at, _)| usize::from(at) == index) =>
                {
                    let at = start + inside;
                    inside += 1;
                    list.set(at, f(index, list.entries[at].1), keys);
                    left += usize::from(list.entries[at].1 == absent(index));
                }
                _ => entered += usize::from(f(index, absent(index)) != absent(index)),
            }
        }
        if left == 0 && entered == 0 {
            return Ok(());
        }
        pay((len + range.len()) as u64)?;
        let kept = len - left + entered;
        let old = std::mem::take(&mut self.slots);
        if kept == 0 {
            return Ok(());
        }
        let mut list = Vec::with_capacity(kept);
        list.extend(old[..start].iter().inspect(|_| spend(1)));
        let mut listed = old[start..start + inside].iter().peekable();
        for index in range {
            spend(1);
            let value = match listed.next_if(|entry| usize::from(entry.0) == index) {
                Some(&(_, value)) => value,
                None => f(index, absent(index)),
            };
            if value != absent(index) {
                list.push((index as u8, value));
            }
        }
        list.extend(old[start + inside..].iter().inspect(|_| spend(1)));
        debug_assert_eq!(list.len(), kept);
        self.slots = Slots::of(list, keys);
        Ok(())
    }

    /// Sets every key to what `f` gives from its side (`true` for the incoming arguments) and
    /// its value, as [`State::rewrite`] over every key gives, when `f` depends on the value only
    /// through its hypotheses and whether it may be a frame address. The keys that the list
    /// leaves out then give one value for each side, since the base gives them the same
    /// hypotheses and the same kind of address, so only the listed ones are set one by one. The
    /// list is built again, once and with its exact capacity, only when a key enters or leaves
    /// it. `split` is the number of local keys. Paid before each step, one unit per listed
    /// position and two for the sides, and, when the list is built again, one unit per key and
    /// per listed position.
    fn rewrite_sides<E>(
        &mut self,
        keys: &Keys,
        split: usize,
        pay: &mut impl FnMut(u64) -> Result<(), E>,
        f: impl Fn(bool, Value) -> Value,
        unchanged: impl Fn(&List) -> bool,
    ) -> Result<(), E> {
        let len = self.slots.len();
        pay(len as u64 + 2)?;
        spend(2);
        let base = self.base;
        let absent = |index: usize| base.absent(keys[index]);
        let side = |index: usize| (index < keys.len()).then(|| f(index >= split, absent(index)));
        let (local, arg) = (side(0).filter(|_| split > 0), side(split));
        let (mut left, mut locals) = (0, 0);
        if let Some(list) = self.slots.list() {
            if unchanged(list) {
                // No listed value changes, so the walk is not needed.
                (left, locals) = (0, usize::from(list.locals));
            } else {
                for at in 0..list.entries.len() {
                    spend(1);
                    let (index, value) = list.entries[at];
                    let index = usize::from(index);
                    list.set(at, f(index >= split, value), keys);
                    left += usize::from(list.entries[at].1 == absent(index));
                    locals += usize::from(index < split);
                }
            }
        }
        let enters = |value: Option<Value>, index: usize, unlisted: usize| {
            unlisted * usize::from(value.is_some_and(|value| value != absent(index)))
        };
        let entered = enters(local, 0, split - locals)
            + enters(arg, split, keys.len() - split - (len - locals));
        if left == 0 && entered == 0 {
            return Ok(());
        }
        pay((len + keys.len()) as u64)?;
        let kept = len - left + entered;
        let old = std::mem::take(&mut self.slots);
        if kept == 0 {
            return Ok(());
        }
        let mut list = Vec::with_capacity(kept);
        let mut listed = old.iter().peekable();
        for index in 0..keys.len() {
            spend(1);
            let value = match listed.next_if(|entry| usize::from(entry.0) == index) {
                Some(&(_, value)) => value,
                None if index < split => local.unwrap_or(absent(index)),
                None => arg.unwrap_or(absent(index)),
            };
            if value != absent(index) {
                list.push((index as u8, value));
            }
        }
        debug_assert_eq!(list.len(), kept);
        self.slots = Slots::of(list, keys);
        Ok(())
    }

    /// Every position after `new` was written at an unknown place, with `locals` more on the
    /// locals and `args` more on the incoming arguments, each one [`overwritten`], through
    /// [`State::rewrite_sides`]. The listed values change only when one of them is not `Top`
    /// or `TopF` as the result is, or lacks one of the hypotheses that its side adds, which
    /// the counts of the list tell, so a write that changes no listed value walks none.
    /// `split` is the number of local keys.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn smash<E>(
        &mut self,
        keys: &Keys,
        split: usize,
        new: Value,
        locals: HypothesisSet,
        args: HypothesisSet,
        sets: &Sets,
        pay: &mut impl FnMut(u64) -> Result<(), E>,
    ) -> Result<(), E> {
        let flat = domain::flat(new, sets);
        let unchanged = |list: &List| {
            let tops = if domain::is_frame(flat) {
                list.tops[1]
            } else {
                list.tops[0] + list.tops[1]
            };
            !new.is_bot()
                && usize::from(tops) == list.entries.len()
                && list.all_hold(true, new.hypotheses().union(locals))
                && list.all_hold(false, new.hypotheses().union(args))
        };
        self.rewrite_sides(
            keys,
            split,
            pay,
            |arg, old| overwritten(old, new, if arg { args } else { locals }, sets),
            unchanged,
        )
    }

    /// Whether a key of the indexes `range` may hold a frame address, and the union of the
    /// hypotheses of their values, as reading each of them gives. A side with a key of the
    /// range that the list leaves out adds what the base gives there, the same at every local
    /// and at every incoming argument but its offset. When the range holds every listed
    /// position the counts of the list give them, otherwise the listed ones of the range are
    /// read. `split` is the number of local keys. Paid before each step, the searches of the
    /// list ([`Slots::find`]) for the ends of the range, and one unit per listed position
    /// read.
    pub(crate) fn read_range<E>(
        &self,
        keys: &Keys,
        split: usize,
        range: std::ops::Range<usize>,
        pay: &mut impl FnMut(u64) -> Result<(), E>,
    ) -> Result<(bool, HypothesisSet), E> {
        let slots = &self.slots;
        pay(slots.find_work(range.start, keys.len()) + slots.find_work(range.end, keys.len()))?;
        let (from, to) = (
            slots.find(range.start, keys.len()),
            slots.find(range.end, keys.len()),
        );
        let (frame, hypotheses, locals, listed) = if from == 0 && to == slots.len() {
            (
                slots.frames(),
                slots.hypotheses(),
                slots.locals(),
                slots.len(),
            )
        } else {
            pay((to - from) as u64)?;
            let (mut frame, mut hypotheses, mut locals) = (false, HypothesisSet::EMPTY, 0);
            for &(at, value) in &slots[from..to] {
                spend(1);
                frame |= value.may_be_frame();
                hypotheses = hypotheses.union(value.hypotheses());
                locals += usize::from(usize::from(at) < split);
            }
            (frame, hypotheses, locals, to - from)
        };
        let (mut frame, mut hypotheses) = (frame, hypotheses);
        let middle = split.clamp(range.start, range.end);
        for (count, listed, index) in [
            (middle - range.start, locals, range.start),
            (range.end - middle, listed - locals, middle),
        ] {
            if count > listed {
                let value = self.base.absent(keys[index]);
                frame |= value.may_be_frame();
                hypotheses = hypotheses.union(value.hypotheses());
            }
        }
        Ok((frame, hypotheses))
    }

    /// Work of [`State::abstract_loop`], charged before it runs, one unit per register and
    /// two per listed position.
    pub(crate) fn alpha_work(&self) -> u64 {
        GPRS as u64 + 2 * self.slots.len() as u64
    }

    /// Joins `other` into `self`, and tells whether `self` changed, with no quota.
    pub(crate) fn join_from(&mut self, other: &State, keys: &Keys, arena: &mut Arena<'_>) -> bool {
        match self.join_paid(other, keys, arena, &mut |_| Ok::<(), ()>(())) {
            Ok(changed) => changed,
            Err(()) => unreachable!("a join without a quota is never refused"),
        }
    }

    /// Joins `other` into `self`, and tells whether `self` changed. `pay` receives the work
    /// of each step before it runs, one unit per value it may visit, so the charge is never
    /// below the work. A refused step stops the join with `self` partly joined, which only
    /// an analysis that stops with it sees.
    ///
    /// The positions follow these paths, and each gives the state that joining every key and
    /// putting the result in its form ([`State::set_slots`]) gives.
    /// - Into an unreached state, `other` is copied (`GPRS + 3 * list + 4`). When the base of
    ///   its form is the one it has, the copy leaves out the listed keys that hold what the
    ///   base gives ([`State::copy_listed`]), otherwise every key is read again
    ///   (`4 * keys + 1` more).
    /// - A key that neither list holds has on each side the value of its base, locals `TopF`
    ///   and incoming arguments their entry value or `TopF`, so their join is the value of the
    ///   joined base at that key ([`Base::join`], 2 units). Only the listed keys are joined,
    ///   in the order of the keys, so the sets are interned in the same order. When the base
    ///   of the form of the result is the joined base, the joined keys that differ from it are
    ///   the list (`3 * lists + 6`). Otherwise every key is listed again from the joined values
    ///   (`4 * keys + 1` more).
    /// - When the join of the bases is no base, every key is joined (`6 * keys + 1`).
    ///
    /// No step searches the keys or the lists, and each list is built once with its exact
    /// capacity, so no step reallocates.
    pub(crate) fn join_paid<E>(
        &mut self,
        other: &State,
        keys: &Keys,
        arena: &mut Arena<'_>,
        pay: &mut impl FnMut(u64) -> Result<(), E>,
    ) -> Result<bool, E> {
        if !other.reached() {
            return Ok(false);
        }
        let mine = self.slots.len() as u64;
        let theirs = other.slots.len() as u64;
        let all = keys.len() as u64;
        if !self.reached() {
            pay(GPRS as u64 + 3 * theirs + 4)?;
            if !self.copy_listed(other, keys) {
                pay(4 * all + 1)?;
                self.normalize(keys);
            }
            return Ok(true);
        }
        pay(GPRS as u64 + mine + theirs)?;
        spend(GPRS as u64 + mine + theirs);
        let mut changed = false;
        if self.needs_return && !other.needs_return {
            self.needs_return = false;
            changed = true;
        }
        if other.escaped && !self.escaped {
            self.escaped = true;
            changed = true;
        }
        let memory = self.memory.union(other.memory);
        if memory != self.memory {
            self.memory = memory;
            changed = true;
        }
        for (mine, theirs) in self.regs.iter_mut().zip(other.regs.iter()) {
            let joined = domain::join(*mine, *theirs, arena);
            if joined != *mine {
                *mine = joined;
                changed = true;
            }
        }
        if self.slots == other.slots && self.base == other.base {
            return Ok(changed);
        }
        pay(2)?;
        // A key that neither list holds has on each side the value of its base, and the
        // join of the two is the value of the joined base, the same for every such key.
        let Some(base) = self.base.join(other.base, keys, arena) else {
            pay(6 * all + 1)?;
            return Ok(self.join_every_key(other, keys, arena) || changed);
        };
        pay(3 * (mine + theirs) + 6)?;
        let listed = self.join_listed(other, keys, base, arena);
        let joined = listed.joined;
        if !listed.rose && !self.base.rises_to(base, &joined, listed.locals, keys) {
            return Ok(changed);
        }
        let form = form_base(&joined, base, keys);
        if form == base {
            self.base = base;
            self.slots = Slots::exact(
                listed.kept,
                joined.into_iter(),
                |&(at, value)| value != base.absent(keys[usize::from(at)]),
                keys,
            );
            return Ok(true);
        }
        pay(4 * all + 1)?;
        spend(all);
        let mut at = joined.iter().peekable();
        let values: Vec<Value> = (0..keys.len())
            .map(
                |index| match at.next_if(|&&(key, _)| usize::from(key) == index) {
                    Some(&(_, value)) => value,
                    None => base.absent(keys[index]),
                },
            )
            .collect();
        self.set_slots(&values, keys);
        Ok(true)
    }

    /// Joins every key of `other` into `self` and puts the result in its form, `6 * keys + 1`
    /// units, and tells whether a position changed.
    fn join_every_key(&mut self, other: &State, keys: &Keys, arena: &mut Arena<'_>) -> bool {
        // The base of a side may change while every position keeps its
        // value, so the change is read from the values.
        spend(3 * keys.len() as u64);
        let before = self.values(keys);
        let joined: Vec<Value> = before
            .iter()
            .zip(other.values(keys))
            .map(|(&mine, theirs)| domain::join(mine, theirs, arena))
            .collect();
        if joined == before {
            return false;
        }
        self.set_slots(&joined, keys);
        true
    }

    /// The joined values of the keys that either list holds, in the order of the keys, a key
    /// that one list leaves out holding the base of its side. One unit per key.
    fn join_listed(&self, other: &State, keys: &Keys, base: Base, arena: &mut Arena<'_>) -> Listed {
        let (mut a, mut b) = (self.slots.iter().peekable(), other.slots.iter().peekable());
        let mut joined = Vec::with_capacity(self.slots.len() + other.slots.len());
        let (mut rose, mut kept, mut locals) = (false, 0, 0);
        loop {
            let at = match (a.peek(), b.peek()) {
                (None, None) => break,
                (Some(&&(x, _)), None) => x,
                (None, Some(&&(y, _))) => y,
                (Some(&&(x, _)), Some(&&(y, _))) => x.min(y),
            };
            spend(1);
            let key = keys[usize::from(at)];
            let mine = a
                .next_if(|&&(index, _)| index == at)
                .map_or(self.base.absent(key), |&(_, value)| value);
            let theirs = b
                .next_if(|&&(index, _)| index == at)
                .map_or(other.base.absent(key), |&(_, value)| value);
            let value = domain::join(mine, theirs, arena);
            rose |= value != mine;
            kept += usize::from(value != base.absent(key));
            locals += usize::from(key < 0);
            joined.push((at, value));
        }
        Listed {
            joined,
            rose,
            kept,
            locals,
        }
    }

    /// Copies `other` into `self`. When the base of the form of `other` is the one it has,
    /// the copy is in that form, without the listed keys that hold what the base gives, and
    /// `true`. Otherwise the copy is as it is, and `false`. At most `GPRS + 3 * list + 4`
    /// units.
    fn copy_listed(&mut self, other: &State, keys: &Keys) -> bool {
        let base = other.base;
        let differs = |&(at, value): &(u8, Value)| value != base.absent(keys[usize::from(at)]);
        let in_form = form_base(&other.slots, base, keys) == base;
        let kept = if in_form {
            spend(other.slots.len() as u64);
            other.slots.iter().filter(|entry| differs(entry)).count()
        } else {
            other.slots.len()
        };
        spend(GPRS as u64);
        let slots = if kept == other.slots.len() {
            spend(other.slots.len() as u64);
            other.slots.clone()
        } else {
            Slots::exact(kept, other.slots.iter().copied(), differs, keys)
        };
        *self = State {
            regs: other.regs,
            slots,
            base,
            escaped: other.escaped,
            memory: other.memory,
            needs_return: other.needs_return,
        };
        in_form
    }

    /// Applies [`domain::alpha`] to every register and position.
    pub(crate) fn abstract_loop(&mut self, keys: &Keys) {
        if !self.reached() {
            return;
        }
        for value in &mut self.regs {
            spend(1);
            *value = domain::alpha(*value);
        }
        // The values change in place, and the list is built again, once and with its exact
        // capacity, only when a position now holds what the base gives or the list has room
        // left by the positions a transfer dropped.
        let base = self.base;
        let differs = |&(at, value): &(u8, Value)| value != base.absent(keys[usize::from(at)]);
        let Some(list) = self.slots.list() else {
            return;
        };
        let mut kept = 0;
        for at in 0..list.entries.len() {
            spend(1);
            list.set(at, domain::alpha(list.entries[at].1), keys);
            kept += usize::from(differs(&list.entries[at]));
        }
        if kept != list.entries.len() || list.entries.capacity() != list.entries.len() {
            let slots = std::mem::take(&mut self.slots);
            self.slots = Slots::exact(kept, slots.iter().copied(), differs, keys);
        }
    }

    pub(crate) fn leq(&self, other: &State, keys: &Keys, sets: &Sets) -> bool {
        if !self.reached() {
            return true;
        }
        if !other.reached() {
            return false;
        }
        (self.needs_return || !other.needs_return)
            && (!self.escaped || other.escaped)
            && self.memory.is_subset(other.memory)
            && self
                .regs
                .iter()
                .zip(other.regs.iter())
                .all(|(mine, theirs)| domain::leq(*mine, *theirs, sets))
            && (0..keys.len())
                .all(|index| domain::leq(self.slot(index, keys), other.slot(index, keys), sets))
    }

    /// Union of the hypotheses of every register, position and of the
    /// escape bit.
    pub fn hypotheses(&self) -> HypothesisSet {
        let regs = self.regs.iter().fold(HypothesisSet::EMPTY, |set, value| {
            set.union(value.hypotheses())
        });
        regs.union(self.memory)
            .union(self.base.locals)
            .union(self.base.args)
            .union(self.slots.hypotheses())
    }

    /// Whether every path to the point crosses a call that may not return.
    /// An unreached point is the lower element and has the mark too, so a
    /// consumer reads `reached` first.
    pub fn needs_return(&self) -> bool {
        self.needs_return
    }

    /// Whether a frame address may be stored where no position follows it.
    pub fn escaped(&self) -> bool {
        self.escaped
    }

    /// The hypotheses that a claim that the point is reached depends on,
    /// `Returns` when the reach mark is set.
    pub fn reach_hypotheses(&self) -> HypothesisSet {
        if self.needs_return {
            HypothesisSet::of(Hypothesis::Returns)
        } else {
            HypothesisSet::EMPTY
        }
    }

    /// Bytes of the positions beyond the state itself.
    pub(crate) fn heap_bytes(&self) -> u64 {
        self.slots.heap_bytes()
    }
}

// Work that the joins and `α` do, counted apart from what the solver
// charges, so that the tests compare both.
#[cfg(test)]
thread_local! {
    pub(crate) static SPENT: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[inline]
pub(crate) fn spend(_units: u64) {
    #[cfg(test)]
    SPENT.with(|spent| spent.set(spent.get() + _units));
}

#[cfg(test)]
thread_local! {
    pub(crate) static DEFERRED: std::cell::Cell<i64> = const { std::cell::Cell::new(0) };
}

/// Tells the tests that `units` of what was paid are for a later step, and less than none of them
/// when that step comes.
#[inline]
pub(crate) fn defer(_units: i64) {
    #[cfg(test)]
    DEFERRED.with(|deferred| deferred.set(deferred.get() + _units));
}

/// What a position that a state does not list holds. Locals hold `TopF`,
/// incoming arguments their entry value until every position is forgotten,
/// each with the hypotheses of its side. A side without keys has none, and
/// `forgotten` is false without incoming arguments, so that the base of a state
/// without listed positions is the one of its form ([`form_base`]).
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct Base {
    forgotten: bool,
    locals: HypothesisSet,
    args: HypothesisSet,
}

/// Most entries that a binary search over `n` sorted entries compares, `⌈log2 n⌉ + 1`, as
/// `binary_search_by` and `partition_point` do.
pub(crate) fn search_work(n: usize) -> u64 {
    match n {
        0 => 0,
        n => u64::from(usize::BITS - (n - 1).leading_zeros()) + 1,
    }
}

/// What [`State::join_listed`] gives. The joined keys, whether one of them rose, how many
/// differ from what the joined base gives and how many are locals.
struct Listed {
    joined: Vec<(u8, Value)>,
    rose: bool,
    kept: usize,
    locals: usize,
}

impl Base {
    pub(crate) const INITIAL: Base = Base {
        forgotten: false,
        locals: HypothesisSet::EMPTY,
        args: HypothesisSet::EMPTY,
    };

    /// The base whose value at every key is the join of what the two bases give there, if
    /// it is a base. Locals are `TopF` on both sides. Incoming arguments give their entry
    /// value or `TopF`, so the join at any of them stands for all of them. The last key is
    /// the one read, so no key is searched, and a join that no base gives leaves `None`. Two
    /// units.
    fn join(self, other: Base, keys: &Keys, arena: &mut Arena<'_>) -> Option<Base> {
        spend(2);
        if self == other {
            return Some(self);
        }
        let mut base = Base {
            forgotten: self.forgotten || other.forgotten,
            locals: self.locals.union(other.locals),
            args: self.args.union(other.args),
        };
        if let Some(&key) = keys.last().filter(|&&key| key >= 0) {
            let value = domain::join(self.absent(key), other.absent(key), arena);
            if value != base.absent(key) {
                return None;
            }
        } else {
            base.forgotten = false;
            base.args = HypothesisSet::EMPTY;
        }
        if !has_locals(keys) {
            base.locals = HypothesisSet::EMPTY;
        }
        Some(base)
    }

    /// Whether a key that `listed` leaves out changes from what `self` gives to what `other`
    /// gives, `locals` being the number of listed locals. Two units.
    fn rises_to(self, other: Base, listed: &[(u8, Value)], locals: usize, keys: &Keys) -> bool {
        spend(2);
        if self == other {
            return false;
        }
        let (all_locals, all_args) = whole_sides(listed, locals, keys);
        (!all_locals && self.locals != other.locals)
            || (!all_args && (self.forgotten, self.args) != (other.forgotten, other.args))
    }

    fn absent(self, key: i32) -> Value {
        if key < 0 {
            Value::top_f(self.locals)
        } else if self.forgotten {
            Value::top_f(self.args)
        } else {
            entry_arg(key, self.args)
        }
    }
}

/// Whether `listed` holds every local and every incoming argument of `keys`, `locals` being the
/// number of listed locals. The listed keys are distinct and in order, so a side is all listed
/// when its listed keys run from its first key to its last one, which the keys next to them
/// tell, with no walk of either.
fn whole_sides(listed: &[(u8, Value)], locals: usize, keys: &Keys) -> (bool, bool) {
    let is_local = |index: usize| keys.get(index).is_some_and(|&key| key < 0);
    let all_locals = locals == 0 && !has_locals(keys)
        || locals > 0 && usize::from(listed[locals - 1].0) == locals - 1 && !is_local(locals);
    let all_args = match listed.get(locals) {
        None => !has_args(keys),
        Some(&(first, _)) => {
            let first = usize::from(first);
            (first == 0 || is_local(first - 1)) && listed.len() - locals == keys.len() - first
        }
    };
    (all_locals, all_args)
}

/// The base that [`State::set_slots`] gives for the values that `list` and `base` hold, the
/// keys that `list` leaves out holding what `base` gives. Each side stops at its first key
/// that a base can give, and one that the list leaves out is one, so the walk visits each
/// entry of the list at most once and each side one key more. At most one unit per entry of
/// the list and four more.
fn form_base(list: &[(u8, Value)], base: Base, keys: &Keys) -> Base {
    spend(2);
    let mut listed = list.iter().peekable();
    let mut form = Base::INITIAL;
    if has_locals(keys) {
        let mut index = 0;
        loop {
            spend(1);
            let value = listed
                .next_if(|&&(at, _)| usize::from(at) == index)
                .map_or(base.absent(keys[index]), |&(_, value)| value);
            if value.kind() == Kind::TopF {
                form.locals = value.hypotheses();
                break;
            }
            index += 1;
            if index == keys.len() || keys[index] >= 0 {
                break;
            }
        }
    }
    if !has_args(keys) {
        return form;
    }
    while listed
        .next_if(|&&(at, _)| keys[usize::from(at)] < 0)
        .is_some()
    {
        spend(1);
    }
    // The first incoming argument is listed when the first listed one starts the keys or
    // follows a local. Otherwise it holds what `base` gives, which a base gives, the same at
    // every incoming argument.
    let mut index = match listed.peek() {
        Some(&&(at, _)) if at == 0 || keys[usize::from(at) - 1] < 0 => usize::from(at),
        _ => {
            spend(1);
            form.forgotten = base.forgotten;
            form.args = base.args;
            return form;
        }
    };
    loop {
        spend(1);
        let value = listed
            .next_if(|&&(at, _)| usize::from(at) == index)
            .map_or(base.absent(keys[index]), |&(_, value)| value);
        if value.kind() == Kind::TopF || value == entry_arg(keys[index], value.hypotheses()) {
            form.forgotten = value.kind() == Kind::TopF;
            form.args = value.hypotheses();
            break;
        }
        index += 1;
        if index == keys.len() {
            break;
        }
    }
    form
}

fn entry_arg(offset: i32, hypotheses: HypothesisSet) -> Value {
    Value::new(Kind::Arg { offset, delta: 0 }, hypotheses)
}

fn has_locals(keys: &Keys) -> bool {
    keys.first().is_some_and(|&key| key < 0)
}

fn has_args(keys: &Keys) -> bool {
    keys.last().is_some_and(|&key| key >= 0)
}

/// The positions of a state that differ from their initial value, by index
/// in the keys. A state without any, the most common, holds one null
/// pointer, so that a block entry stays near the size of its registers.
// The box keeps the pointer thin, a `Vec` would add 16 bytes to every state.
#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
pub(crate) struct Slots(Option<Box<List>>);

/// The listed positions, with counts of their values that follow from the entries, so that
/// equal lists have equal counts and the unions and checks that they answer need no walk.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct List {
    entries: Vec<(u8, Value)>,
    /// For the locals and for the incoming arguments, how many listed values hold each
    /// hypothesis.
    hypotheses: [[u8; 8]; 2],
    /// Listed locals.
    locals: u8,
    /// Listed values that may be frame addresses.
    frames: u8,
    /// Listed values `Top` and `TopF`.
    tops: [u8; 2],
}

/// Most bytes of the list of a state over `keys` positions.
pub(crate) fn list_bytes(keys: usize) -> usize {
    size_of::<List>() + keys * size_of::<(u8, Value)>()
}

impl List {
    /// The counts of `entries`, positions of `keys`, which their building already paid.
    fn new(entries: Vec<(u8, Value)>, keys: &Keys) -> List {
        let mut list = List {
            entries,
            hypotheses: [[0; 8]; 2],
            locals: 0,
            frames: 0,
            tops: [0; 2],
        };
        for at in 0..list.entries.len() {
            let (index, value) = list.entries[at];
            list.tally(value, keys[usize::from(index)] < 0, true);
        }
        list
    }

    /// Counts `value`, of a local when `local`, in, or out when `up` is false.
    fn tally(&mut self, value: Value, local: bool, up: bool) {
        let step = |count: &mut u8, counted: bool| {
            if counted {
                *count = if up { *count + 1 } else { *count - 1 };
            }
        };
        let bits = value.hypotheses().bits();
        for (bit, count) in self.hypotheses[usize::from(!local)].iter_mut().enumerate() {
            step(count, bits & (1 << bit) != 0);
        }
        step(&mut self.locals, local);
        step(&mut self.frames, value.may_be_frame());
        step(&mut self.tops[0], value.kind() == Kind::Top);
        step(&mut self.tops[1], value.kind() == Kind::TopF);
    }

    /// Sets the value of the entry at `at`, a position of `keys`.
    fn set(&mut self, at: usize, value: Value, keys: &Keys) {
        let (index, old) = self.entries[at];
        if old != value {
            let local = keys[usize::from(index)] < 0;
            self.tally(old, local, false);
            self.tally(value, local, true);
            self.entries[at].1 = value;
        }
    }

    /// Whether every listed value of a side (`local`) holds every hypothesis of `wanted`.
    fn all_hold(&self, local: bool, wanted: HypothesisSet) -> bool {
        let listed = if local {
            self.locals
        } else {
            self.entries.len() as u8 - self.locals
        };
        (0..8).all(|bit| {
            wanted.bits() & (1 << bit) == 0 || self.hypotheses[usize::from(!local)][bit] == listed
        })
    }
}

impl Slots {
    pub(crate) const EMPTY: Slots = Slots(None);

    fn listed(&self) -> &[(u8, Value)] {
        self.0.as_deref().map_or(&[], |list| &list.entries)
    }

    /// The list of `entries`, positions of `keys`, none when there are none.
    fn of(entries: Vec<(u8, Value)>, keys: &Keys) -> Slots {
        if entries.is_empty() {
            Slots::EMPTY
        } else {
            Slots(Some(Box::new(List::new(entries, keys))))
        }
    }

    /// The `kept` entries of `entries` that `keep` accepts, in their order, allocated once
    /// with exact capacity, since the bytes of the positions count toward the memory ceiling
    /// of the flow. One unit per entry read, none when `kept` is zero.
    fn exact(
        kept: usize,
        entries: impl Iterator<Item = (u8, Value)>,
        keep: impl Fn(&(u8, Value)) -> bool,
        keys: &Keys,
    ) -> Slots {
        if kept == 0 {
            return Slots::EMPTY;
        }
        let mut list = Vec::with_capacity(kept);
        list.extend(entries.inspect(|_| spend(1)).filter(keep));
        debug_assert_eq!(list.len(), kept);
        Slots::of(list, keys)
    }

    fn list(&mut self) -> Option<&mut List> {
        self.0.as_deref_mut()
    }

    /// Union of the hypotheses of the listed values.
    fn hypotheses(&self) -> HypothesisSet {
        self.0.as_ref().map_or(HypothesisSet::EMPTY, |list| {
            let bits = (0..8)
                .filter(|&bit| list.hypotheses.iter().any(|side| side[bit] != 0))
                .fold(0u8, |bits, bit| bits | (1 << bit));
            HypothesisSet::from_bits(bits)
        })
    }

    /// Listed locals.
    fn locals(&self) -> usize {
        self.0.as_ref().map_or(0, |list| usize::from(list.locals))
    }

    /// Whether a listed value may be a frame address.
    fn frames(&self) -> bool {
        self.0.as_ref().is_some_and(|list| list.frames != 0)
    }

    /// Where the entries of the keys at `index` and after start, among `keys` keys. The
    /// listed keys before `index` are distinct and below it, and those after are distinct
    /// and at most `keys - index`, so the place lies in the window that
    /// [`Slots::window`] gives, which a search of the window finds.
    fn find(&self, index: usize, keys: usize) -> usize {
        let (low, high) = self.window(index, keys);
        low + self[low..high].partition_point(|&(at, _)| {
            spend(1);
            usize::from(at) < index
        })
    }

    /// The entries between which [`Slots::find`] searches.
    fn window(&self, index: usize, keys: usize) -> (usize, usize) {
        let len = self.len();
        ((len + index).saturating_sub(keys).min(len), index.min(len))
    }

    /// Most entries that [`Slots::find`] compares.
    fn find_work(&self, index: usize, keys: usize) -> u64 {
        let (low, high) = self.window(index, keys);
        search_work(high - low)
    }

    fn heap_bytes(&self) -> u64 {
        self.0
            .as_ref()
            .map_or(0, |list| list_bytes(list.entries.capacity()) as u64)
    }
}

impl std::ops::Deref for Slots {
    type Target = [(u8, Value)];

    fn deref(&self) -> &Self::Target {
        self.0
            .as_deref()
            .map_or(&[], |list| list.entries.as_slice())
    }
}

#[cfg(test)]
impl State {
    /// The join that reads and joins every key and puts the result in its form, against
    /// which the tests compare [`State::join_paid`].
    pub(crate) fn join_reference(
        &mut self,
        other: &State,
        keys: &Keys,
        arena: &mut Arena<'_>,
    ) -> bool {
        if !other.reached() {
            return false;
        }
        if !self.reached() {
            *self = other.clone();
            self.normalize(keys);
            return true;
        }
        let mut changed = false;
        if self.needs_return && !other.needs_return {
            self.needs_return = false;
            changed = true;
        }
        if other.escaped && !self.escaped {
            self.escaped = true;
            changed = true;
        }
        let memory = self.memory.union(other.memory);
        if memory != self.memory {
            self.memory = memory;
            changed = true;
        }
        for (mine, theirs) in self.regs.iter_mut().zip(other.regs.iter()) {
            let joined = domain::join(*mine, *theirs, arena);
            if joined != *mine {
                *mine = joined;
                changed = true;
            }
        }
        if self.slots != other.slots || self.base != other.base {
            let before: Vec<Value> = (0..keys.len())
                .map(|index| self.slot(index, keys))
                .collect();
            let joined: Vec<Value> = before
                .iter()
                .enumerate()
                .map(|(index, &mine)| domain::join(mine, other.slot(index, keys), arena))
                .collect();
            if joined != before {
                changed = true;
                self.set_slots(&joined, keys);
            }
        }
        changed
    }
}

#[cfg(test)]
impl State {
    /// `α` by setting each position again into an empty list, against which the tests
    /// compare [`State::abstract_loop`].
    pub(crate) fn alpha_reference(&mut self, keys: &Keys) {
        if !self.reached() {
            return;
        }
        for value in &mut self.regs {
            *value = domain::alpha(*value);
        }
        let slots = std::mem::take(&mut self.slots);
        for &(at, value) in slots.iter() {
            self.set_slot(usize::from(at), domain::alpha(value), keys);
        }
    }

    /// [`State::forget`] by reading every position, against which the tests compare it.
    pub(crate) fn forget_reference(
        &mut self,
        keys: &Keys,
        locals: HypothesisSet,
        args: HypothesisSet,
    ) {
        let (mut low, mut high) = (locals, args);
        for (index, &key) in keys.iter().enumerate() {
            let side = if key < 0 { &mut low } else { &mut high };
            *side = side.union(self.slot(index, keys).hypotheses());
        }
        let values: Vec<Value> = keys
            .iter()
            .map(|&key| Value::top_f(if key < 0 { low } else { high }))
            .collect();
        self.set_slots(&values, keys);
    }

    /// [`State::assume_all`] by setting each listed position again, against which the tests
    /// compare it.
    #[cfg(test)]
    pub(crate) fn assume_all_reference(
        &mut self,
        keys: &Keys,
        locals: HypothesisSet,
        args: HypothesisSet,
    ) {
        if has_locals(keys) {
            self.base.locals = self.base.locals.union(locals);
        }
        if has_args(keys) {
            self.base.args = self.base.args.union(args);
        }
        let entries: Vec<(u8, Value)> = self.slots.iter().copied().collect();
        for (at, value) in entries {
            let added = if keys[usize::from(at)] >= 0 {
                args
            } else {
                locals
            };
            self.set_slot(usize::from(at), value.assuming(added), keys);
        }
    }

    /// Whether the counts of the list are those that its entries give, and no listed position
    /// holds what the base gives.
    #[cfg(test)]
    pub(crate) fn slots_are_counted(&self, keys: &Keys) -> bool {
        self.slots.0.as_ref().is_none_or(|list| {
            **list == List::new(list.entries.clone(), keys)
                && list
                    .entries
                    .iter()
                    .all(|&(at, value)| value != self.base.absent(keys[usize::from(at)]))
        })
    }

    /// Whether the list holds no room beyond its positions, so that its bytes are those of
    /// its positions.
    pub(crate) fn slots_are_exact(&self) -> bool {
        self.slots.0.as_ref().is_none_or(|list| {
            !list.entries.is_empty() && list.entries.capacity() == list.entries.len()
        })
    }

    /// [`State::leq`] in the arena of the tests.
    pub(crate) fn leq_test(&self, other: &State, keys: &Keys) -> bool {
        domain::with_test_sets(|sets| self.leq(other, keys, sets))
    }
}

/// A position after a write that may change it without replacing it, `Top`
/// or `TopF` by what the old and the new value may hold.
pub(crate) fn overwritten(old: Value, new: Value, hypotheses: HypothesisSet, sets: &Sets) -> Value {
    let kind = domain::unknown(&[domain::flat(old, sets), domain::flat(new, sets)]);
    Value::new(
        kind,
        old.hypotheses().union(new.hypotheses()).union(hypotheses),
    )
}

/// The registers and positions before one instruction, as
/// [`super::Solution::state_before`] computes them. `is_fact` tells whether
/// they come from an exact solution or from a diagnostic.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StateView {
    pub(crate) state: State,
    pub(crate) exact: bool,
}

impl StateView {
    /// Whether the values are facts, from an `Exact` result. A view of a
    /// diagnostic solution is never a fact.
    pub fn is_fact(&self) -> bool {
        self.exact
    }

    /// The reach mark of the point, meaningful only when `reached`.
    pub fn needs_return(&self) -> bool {
        self.state.needs_return()
    }

    pub fn reach_hypotheses(&self) -> HypothesisSet {
        self.state.reach_hypotheses()
    }

    pub fn reached(&self) -> bool {
        self.state.reached()
    }

    pub fn reg(&self, reg: Gpr) -> Value {
        self.state.reg(reg)
    }

    pub fn kind(&self, reg: Gpr) -> Kind {
        self.state.reg(reg).kind()
    }

    pub fn state(&self) -> &State {
        &self.state
    }
}
