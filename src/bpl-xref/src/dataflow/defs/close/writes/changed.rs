//! The readers of an object that get from it a number that was written there just before, by the
//! function or by a routine that it calls.
//!
//! The write is in the block of the reader, with nothing that may write in memory between the two.
//! What tells that both have one object is what the states of that block say, and one block can have
//! many readers. So all of them are listed first and each block is read once, whatever it has. The
//! lists are in the order of the operations, and the reading goes through them together.

use super::*;

/// What a write goes through.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Holder {
    /// The word of the frame that is this argument of the routine of a call, by its distance from
    /// the ESP of the entry.
    Word(i32),
    /// This one of the two registers that are read at the write.
    Read(usize),
}

/// The number that the routine of a call leaves at `disp` of what its base has.
fn left_at(summary: &CallSummary, disp: i32) -> Option<u32> {
    let mut writes = summary.left.writes().iter();
    match writes.find(|write| write.disp == disp)?.value? {
        Put::Number(number) => Some(number),
        Put::Received(..) => None,
    }
}

/// Who has an object in `reg` at the operation `op`, given by one definition.
#[derive(Clone, Copy, Debug)]
struct Holding {
    to: Reader,
    block: usize,
    reg: Gpr,
    disp: i32,
    site: DefSite,
    values: HypothesisSet,
    /// The write before it, by its position in the list, and the number that a routine leaves
    /// there. None when no write before it says anything.
    put: Option<(usize, Option<u32>)>,
    /// What it takes for the two to have one object, by the definition of the register, by the
    /// place of the frame that has it and by its value.
    same: Option<HypothesisSet>,
    by_place: Option<HypothesisSet>,
    by_value: Option<HypothesisSet>,
}

impl Holding {
    /// Whether only the states tell if the two have one object, or what the function puts there.
    fn is_open(&self) -> bool {
        self.put.is_some_and(|(_, number)| match self.same {
            Some(needs) => number.is_none() && !needs.is_subset(self.values),
            None => true,
        })
    }
}

/// A write with a reader after it.
#[derive(Clone, Copy, Debug)]
struct Before {
    op: usize,
    holder: Holder,
    /// The load of the frame, in the same block, that gave the register that it goes through.
    load: Option<usize>,
    /// The place of the frame that has the object there, and what tells that.
    place: Option<(i32, HypothesisSet)>,
    given: Option<(Value, HypothesisSet)>,
    /// What the function itself puts there.
    number: Option<u32>,
}

/// A load of a place of the frame, and the last write through what it gave.
#[derive(Clone, Copy, Debug)]
struct Loaded {
    op: usize,
    until: usize,
    /// The place while nothing may have changed it.
    place: Option<(i32, HypothesisSet)>,
}

/// The lists of [`Read::find_changed`], kept from one function to the next.
#[derive(Debug, Default)]
pub(in super::super) struct Changed {
    holding: Vec<Holding>,
    /// Those that the reading of the blocks has to compare with the write before them, and what
    /// loads the object after it, with the operation of each one.
    order: Vec<(usize, u32)>,
    again: Vec<(usize, u32)>,
    before: Vec<Before>,
    loaded: Vec<Loaded>,
    /// What each definition of the list that was once in a place of the frame rests on.
    rests: Vec<(DefSite, HypothesisSet)>,
}

fn sort<T: Copy, K: Ord>(
    items: &mut [T],
    meter: &mut FlowMeter<'_, '_>,
    key: impl Fn(&T) -> K,
) -> Result<(), Stop> {
    let budget = meter.budget.parent_mut();
    budget.sort(items.len())?;
    Ok(sort_by_key(items, budget, key)?)
}

/// The position in `list`, from `at` on, of the first one that is not before `op`.
fn skip<T>(list: &[T], mut at: usize, op: usize, op_of: impl Fn(&T) -> usize) -> usize {
    while list.get(at).is_some_and(|one| op_of(one) < op) {
        at += 1;
    }
    at
}

impl Read<'_> {
    /// Finds the readers of an object that get from it the number that was written there just before.
    /// A write of the table through a register with the definition of the reader is found with the
    /// other ones.
    pub(super) fn find_changed(
        &self,
        found: &[Option<Defined>],
        asked: &dyn Fn(usize) -> (u32, Option<Gpr>),
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        let mut lists = std::mem::take(&mut closing.changed);
        lists.holding.clear();
        lists.order.clear();
        lists.again.clear();
        lists.before.clear();
        lists.loaded.clear();
        lists.rests.clear();
        for at in 0..closing.origins.len() {
            meter.charge(1)?;
            let (site, origin) = closing.origins[at];
            if let Origin::Load { base, disp } = origin
                && let Some(op) = self.op_of(site, meter)?
                && let Op::Move {
                    src: Src::Load(mem),
                    ..
                } = &self.program.ops[op]
                && let Some((reg, _)) = based(mem)
            {
                let to = match disp {
                    0 => Reader::Load(site),
                    _ => Reader::Field(site),
                };
                self.hold(to, (op, reg, base), disp, &mut lists, meter)?;
            }
        }
        for (at, found) in found.iter().enumerate() {
            meter.charge(1)?;
            if let Some(found) = found
                && let (rva, Some(reg)) = asked(at)
            {
                let base = Reaching {
                    from: found.definitions,
                    values: found.values,
                };
                let op = self.op_at(rva, meter)?;
                self.hold(
                    Reader::Asked(at as u32),
                    (op, reg, base),
                    0,
                    &mut lists,
                    meter,
                )?;
            }
        }
        self.find_before(&mut lists, closing, meter)?;
        self.compare(&mut lists, meter)?;
        if !lists.before.is_empty() {
            self.list_changed(&mut lists, closing, meter)?;
        }
        closing.changed = lists;
        Ok(())
    }

    fn hold(
        &self,
        to: Reader,
        (op, reg, base): (usize, Gpr, Reaching),
        disp: i32,
        lists: &mut Changed,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        let Definitions::One(site) = base.from else {
            return Ok(());
        };
        if op >= self.program.ops.len() {
            return Ok(());
        }
        let block = self.block_of(op, meter)?;
        let budget = meter.budget.parent_mut();
        budget.push(&mut lists.order, (op, lists.holding.len() as u32))?;
        let holding = Holding {
            to,
            block,
            reg,
            disp,
            site,
            values: base.values,
            put: None,
            same: None,
            by_place: None,
            by_value: None,
        };
        Ok(budget.push(&mut lists.holding, holding)?)
    }

    /// Finds the write before each reader, and leaves in the lists what the reading of the blocks
    /// has to compare.
    fn find_before(
        &self,
        lists: &mut Changed,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        sort(&mut lists.order, meter, |&one| one)?;
        // The operations before `next` were looked at, and `last` is the last one there that may
        // write in memory.
        let (mut next, mut last) = (0, None);
        for at in 0..lists.order.len() {
            meter.charge(1)?;
            let (op, one) = lists.order[at];
            let holding = lists.holding[one as usize];
            let first = self.program.blocks[holding.block].first_op as usize;
            if next < first {
                (next, last) = (first, None);
            }
            for write in (next..op).rev() {
                meter.charge(1)?;
                if self.may_write(write) {
                    last = Some(write);
                    break;
                }
            }
            next = op;
            let Some(write) = last else {
                continue;
            };
            let Some((holder, number)) = self.number_at(write, holding.disp, meter)? else {
                continue;
            };
            let mut same = None;
            let mut load = None;
            if let Holder::Read(which) = holder {
                let given = self.look(write, closing, meter)?[which];
                let is_same = given.from == Definitions::One(holding.site);
                if is_same && holding.disp == 0 {
                    continue;
                }
                same = is_same.then_some(given.values);
                // Another reader of the same write may have it by the place.
                if let Definitions::One(site) = given.from {
                    let ops = first..write;
                    load = self.loaded_by(site, meter)?.filter(|op| ops.contains(op));
                }
            }
            if same.is_none()
                && let Some(again) = self.loaded_by(holding.site, meter)?
                && (write + 1..=op).contains(&again)
            {
                let budget = meter.budget.parent_mut();
                budget.push(&mut lists.again, (again, one))?;
            }
            // Those of one write come together, and it has at most one for each holder.
            let mut listed = lists.before.iter().rev().take_while(|one| one.op == write);
            let put = match listed.position(|one| one.holder == holder) {
                Some(back) => lists.before.len() - 1 - back,
                None => {
                    let before = Before {
                        op: write,
                        holder,
                        load,
                        place: None,
                        given: None,
                        number: None,
                    };
                    let budget = meter.budget.parent_mut();
                    budget.push(&mut lists.before, before)?;
                    lists.before.len() - 1
                }
            };
            let holding = &mut lists.holding[one as usize];
            (holding.put, holding.same) = (Some((put, number)), same);
        }
        meter.charge(lists.order.len() as u64)?;
        let holding = &lists.holding;
        lists
            .order
            .retain(|&(_, one)| holding[one as usize].is_open());
        sort(&mut lists.again, meter, |&one| one)?;
        for at in 0..lists.before.len() {
            meter.charge(1)?;
            let Before { op, load, .. } = lists.before[at];
            if let Some(load) = load {
                let loaded = Loaded {
                    op: load,
                    until: op,
                    place: None,
                };
                let budget = meter.budget.parent_mut();
                budget.push(&mut lists.loaded, loaded)?;
            }
        }
        sort(&mut lists.loaded, meter, |one| (one.op, one.until))?;
        meter.charge(lists.loaded.len() as u64)?;
        lists.loaded.dedup_by(|next, one| {
            let is_same = next.op == one.op;
            if is_same {
                one.until = next.until;
            }
            is_same
        });
        Ok(())
    }

    fn may_write(&self, op: usize) -> bool {
        match self.program.ops[op] {
            Op::Call { summary } => !self.writes_nothing(summary),
            ref op => left::touches(op),
        }
    }

    /// What the write `op` goes through when it leaves one dword at `disp` of that, with the number
    /// when a routine leaves it.
    fn number_at(
        &self,
        op: usize,
        disp: i32,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Option<(Holder, Option<u32>)>, Stop> {
        let op = &self.program.ops[op];
        if let &Op::Call { summary } = op {
            let Some(summary) = self.program.summaries.get(summary as usize) else {
                return Ok(None);
            };
            meter.charge(summary.left.writes().len() as u64)?;
            let left = match by_argument(summary) {
                Some(argument) => {
                    left_at(summary, disp).map(|number| (Holder::Word(argument), number))
                }
                None => {
                    number_left(summary, disp).map(|(which, number)| (Holder::Read(which), number))
                }
            };
            return Ok(left.map(|(holder, number)| (holder, Some(number))));
        }
        let write = write_of(op).filter(|_| happens(op) && disp != 0);
        let is_there = write.is_some_and(|(mem, _)| {
            let at = based(&mem).filter(|(base, _)| ![EBP, ESP].contains(base));
            mem.size == 4 && at.is_some_and(|(_, at)| at == disp)
        });
        Ok(is_there.then_some((Holder::Read(0), None)))
    }

    /// The load of a dword of the frame that gives `site`.
    fn loaded_by(
        &self,
        site: DefSite,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Option<usize>, Stop> {
        let op = self.op_of(site, meter)?;
        Ok(op.filter(|&op| of_frame(&self.program.ops[op]).is_some_and(|mem| mem.size == 4)))
    }

    /// Reads once each block with a write and a reader after it. The object of the two is the same
    /// when both were loaded from one place of the frame, the one of the reader after the write, or
    /// when both have one value.
    fn compare(&self, lists: &mut Changed, meter: &mut FlowMeter<'_, '_>) -> Result<(), Stop> {
        let Changed {
            holding,
            order,
            again,
            before,
            loaded,
            ..
        } = lists;
        let count = order.len() + again.len() + before.len() + loaded.len();
        meter.charge(count as u64)?;
        let sets = &self.solution.sets;
        let (mut next, mut reload, mut write) = (0, 0, 0);
        let mut load = 0;
        while let Some(&(_, one)) = order.get(next) {
            let block = holding[one as usize].block;
            let first = self.program.blocks[block].first_op as usize;
            let mut end = next;
            while let Some(&(_, one)) = order.get(end)
                && holding[one as usize].block == block
            {
                end += 1;
            }
            let steps = order[end - 1].0 + 1 - first;
            load = skip(loaded, load, first, |one| one.op);
            // The loads from here to `load` were read, and those before are of no use any more.
            let mut gone = load;
            write = skip(before, write, first, |one| one.op);
            reload = skip(again, reload, first, |one| one.0);
            self.each_state(block, steps, meter, |index, state, cx| {
                let what = &self.program.ops[index];
                let in_frame = |mem| match transfer::place(state, mem, sets) {
                    (transfer::Place::Frame(at), needs) => Some((at, needs)),
                    _ => None,
                };
                while let Some(before) = before.get_mut(write).filter(|one| one.op == index) {
                    write += 1;
                    before.number = number_stored(what, state).map(|(number, _)| number);
                    if let Holder::Read(which) = before.holder {
                        let read = reads_of(what).map(|regs| state.reg(regs[which]));
                        before.given = read.map(|value| (value, HypothesisSet::EMPTY));
                        if let Some(op) = before.load {
                            (cx.pay)(search_work(loaded.len()))?;
                            let at = loaded.binary_search_by_key(&op, |one| one.op);
                            before.place = at.ok().and_then(|at| loaded[at].place);
                        }
                    } else if let Holder::Word(argument) = before.holder {
                        let esp = state.reg(ESP);
                        // The call puts the return address below it.
                        let word = match esp.kind() {
                            Kind::Entry { reg: ESP, delta } => delta
                                .checked_sub(4)
                                .and_then(|top| top.checked_add(argument)),
                            _ => None,
                        };
                        before.place = word.map(|word| (word, esp.hypotheses()));
                        (cx.pay)(search_work(cx.keys.len()))?;
                        if let Some(slot) = word.and_then(|word| cx.keys.binary_search(&word).ok())
                        {
                            let value = state.slot_paid(slot, cx.keys, &mut cx.pay)?;
                            before.given = Some((value, esp.hypotheses()));
                        }
                    }
                }
                if left::touches(what) {
                    // Only a write in another place of the frame keeps the object in the ones there.
                    let other = transfer::stored(what);
                    let other = other.and_then(|mem| Some((in_frame(mem)?, mem.size)));
                    let other = other.filter(|&(_, size)| size != 0);
                    (cx.pay)((load - gone) as u64)?;
                    for one in &mut loaded[gone..load] {
                        one.place = one.place.and_then(|(at, needs)| {
                            let ((to, own), size) = other?;
                            (!reaches(to, size, at)).then_some((at, needs.union(own)))
                        });
                    }
                    let is_gone = |one: &Loaded| one.place.is_none() || one.until <= index;
                    while gone < load && is_gone(&loaded[gone]) {
                        gone += 1;
                    }
                }
                if let Some(one) = loaded.get_mut(load).filter(|one| one.op == index) {
                    one.place = of_frame(what).and_then(in_frame);
                    load += 1;
                }
                let put = |one: &Holding| one.put.map(|(put, _)| before[put]);
                while let Some(&(_, one)) = again.get(reload).filter(|one| one.0 == index) {
                    reload += 1;
                    let holding = &mut holding[one as usize];
                    let from = put(holding).and_then(|before| before.place);
                    let at = of_frame(what).and_then(in_frame);
                    holding.by_place = match (at, from) {
                        (Some((at, needs)), Some((from, own))) if at == from => {
                            Some(needs.union(own))
                        }
                        _ => None,
                    };
                }
                while let Some(&(_, one)) = order.get(next).filter(|one| one.0 == index) {
                    next += 1;
                    let holding = &mut holding[one as usize];
                    let Some((given, needs)) = put(holding).and_then(|before| before.given) else {
                        continue;
                    };
                    let read = state.reg(holding.reg);
                    let is_one = match given.kind() {
                        Kind::Entry { reg, .. } => reg != ESP,
                        kind => matches!(kind, Kind::Origin { .. }),
                    };
                    let needs = needs.union(given.hypotheses()).union(read.hypotheses());
                    holding.by_value = (is_one && given.kind() == read.kind()).then_some(needs);
                }
                Ok(())
            })?;
            next = end;
        }
        Ok(())
    }

    /// Lists what was written for each reader that has the object of the write. What tells that is
    /// all in what the object of the reader rests on, or the number is only supposed.
    fn list_changed(
        &self,
        lists: &mut Changed,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        for at in 0..closing.origins.len() {
            meter.charge(1)?;
            let (site, origin) = closing.origins[at];
            let rests = match origin {
                Origin::Held { entry, reach } => entry.values.union(reach),
                Origin::Stored { value, reach, .. } => value.values.union(reach),
                _ => continue,
            };
            let budget = meter.budget.parent_mut();
            budget.push(&mut lists.rests, (site, rests))?;
        }
        sort(&mut lists.rests, meter, |one| one.0)?;
        for holding in &lists.holding {
            meter.charge(1)?;
            let Some((put, number)) = holding.put else {
                continue;
            };
            let before = &lists.before[put];
            let (needs, rests) = match holding.same {
                Some(needs) => (needs, holding.values),
                None => {
                    meter.charge(search_work(lists.rests.len()))?;
                    let rests = lists.rests.binary_search_by_key(&holding.site, |one| one.0);
                    let rests = match rests {
                        Ok(at) => holding.values.union(lists.rests[at].1),
                        Err(_) => holding.values,
                    };
                    // One of the two is enough.
                    let known = [holding.by_place, holding.by_value];
                    let known = known.into_iter().flatten();
                    let known = known
                        .clone()
                        .find(|needs| needs.is_subset(rests))
                        .or(holding.by_place)
                        .or(holding.by_value);
                    let Some(needs) = known else {
                        continue;
                    };
                    (needs, rests)
                }
            };
            // What the function puts in a field that is known to be the same one denies nothing,
            // since what creates the object may change its table later.
            let number = match number {
                None if needs.is_subset(rests) => None,
                None => before.number,
                number => number,
            };
            if let Some(number) = number {
                let written = Written {
                    to: holding.to,
                    at: Va(self.base + u64::from(self.program.sites[before.op])),
                    value: left_under(number, needs, rests),
                    rests: needs,
                };
                let budget = meter.budget.parent_mut();
                budget.push(&mut closing.written, written)?;
            }
        }
        Ok(())
    }
}
