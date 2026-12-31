//! What the code outside of a function does to the answers about its calls.
//!
//! The registers of a call are read from the start of its function, and that
//! says nothing of who enters past it ([`super`]). [`Analysis::entries_to`]
//! looks for such a way to each call, at the end of the work of a command. One
//! that is certain takes the answer away. What the file does not settle, as
//! bytes near the function that no examined flow has, is left for the answer
//! to say ([`Supposition::IndexedOwners`]).
//!
//! Only the code on a path to a call is looked at, and what falls into it from
//! outside of the function. One search serves [`LOT`] calls of a function, and
//! each one gets what it would get alone, unless a quota of the session ends.

use super::*;
use crate::cfg::BLOCK_NORETURN_CALL;

/// Calls of a function looked for together, one bit each.
const LOT: usize = u64::BITS as usize;

/// What the file shows of the ways to a call past the start of its function.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Entry {
    /// None, with the code around the function read whole.
    Closed,
    /// None that is certain, and something that the examined flows do not
    /// settle.
    Unexamined,
    /// A certain one.
    Open(WayIn),
    /// None in what was looked at before the quota ended.
    Unread(Exhaustion),
}

impl Entry {
    /// With `way`, a certain one. The first by kind and by address is told, whatever
    /// else was asked.
    fn with(self, way: WayIn) -> Self {
        let order = |way: &WayIn| (way.kind, way.at, way.into, way.from);
        match self {
            Self::Open(other) if order(&other) <= order(&way) => self,
            _ => Self::Open(way),
        }
    }
}

/// A block of a function, with the calls of a lot that it leads to.
#[derive(Clone, Copy)]
struct Reach {
    start: u32,
    end: u32,
    /// From its start.
    from: u64,
    /// From its end.
    after: u64,
    /// Whether it goes on to the block right after it.
    goes_on: bool,
}

/// Blocks that go on one to the next, the first of which leads to some of the calls
/// of a lot. The ones after the last call are in it too, so that what is found of a
/// part is the same whatever calls are asked.
struct Part {
    /// Without the start of the function, which is no way in.
    bytes: Range<Va>,
    /// The calls that its first byte leads to, those of who falls into it.
    first: u64,
}

impl Analysis<'_, '_> {
    /// What the file shows of the ways past the start of `function` to each of
    /// `sites`, calls of its flow in ascending order. Whoever asks has read the
    /// flow already, and it is of no matter here why it is not exact. `entries`
    /// has room for one more of each site, which was paid for.
    pub(crate) fn entries_to(
        &mut self,
        function: Va,
        sites: &[Va],
        entries: &mut Vec<Entry>,
    ) -> Result<(), AnalysisError> {
        let mut session = std::mem::take(&mut self.callers);
        let mut places = std::mem::take(&mut session.places);
        let mut ways = std::mem::take(&mut session.ways);
        let mut looked = Ok(());
        for lot in sites.chunks(LOT) {
            let first = entries.len();
            entries.extend(lot.iter().map(|_| Entry::Closed));
            let entries = &mut entries[first..];
            let found =
                self.look_past(&mut session, &mut places, function, lot, &mut ways, entries);
            match found {
                Ok(()) => {}
                Err(Stop::Quota(cause)) => unread(entries, u64::MAX, cause),
                Err(Stop::Failed(error)) => {
                    looked = Err(error);
                    break;
                }
            }
        }
        session.places = places;
        session.ways = ways;
        self.callers = session;
        looked
    }

    /// Writes in `entries` what is found. A quota is an error when it stands for every
    /// call of the function. The limit of one flow that the search reads is only of
    /// the calls that the flow may enter.
    fn look_past(
        &mut self,
        session: &mut CallerSession,
        places: &mut FlowPlaces,
        function: Va,
        sites: &[Va],
        ways: &mut Vec<WayIn>,
        entries: &mut [Entry],
    ) -> Result<(), Stop> {
        let image = self.image();
        let base = image.image_base().0;
        let mut own: Vec<u32> = Vec::new();
        let blocks = self.with_flows(|flows, cache, cfg| {
            let flow = flows.get(cache, cfg, function)?;
            // One built again with what was left of a quota may lack a part.
            if let Some(cause) = budget_cause(flow.status, flow.overlap_resolution) {
                return Err(Stop::Quota(cause));
            }
            let budget = cfg.parent_mut();
            places.read(image, flow, budget)?;
            calls_to_the_next(flow, &mut own, budget)?;
            reaches(flow, base, sites, budget)
        })??;
        let parts = parts(&blocks, base, function, self.budget())?;
        let mut unexamined = 0;
        for part in &parts {
            ways.clear();
            let bytes = std::slice::from_ref(&part.bytes);
            let searched = self.ways_into(session, places, bytes, ways);
            // Those of the calls by bytes that are not certain to be one.
            let mut doubted = 0;
            // Each way was paid for when it was found, and so was the search here.
            for &way in &*ways {
                let from = way.from.map_or(0, |from| (from.0 - base) as u32);
                let goes_on = way.kind == WayKind::Called && own.binary_search(&from).is_ok();
                if goes_on {
                    continue;
                }
                let mut calls = calls_from(&blocks, base, sites, way.into).unwrap_or(u64::MAX);
                if way.confirmed {
                    self.budget().work(u64::from(calls.count_ones()))?;
                    while calls != 0 {
                        let entry = &mut entries[calls.trailing_zeros() as usize];
                        *entry = entry.with(way);
                        calls &= calls - 1;
                    }
                    continue;
                }
                if let (Some(Doubt::Inside), Some(from)) = (way.doubt, way.from) {
                    // Who runs these bytes is already on a path to the calls that they
                    // lead to, and was looked for there.
                    calls &= !calls_from(&blocks, base, sites, from).unwrap_or(0);
                }
                unexamined |= calls;
                if way.kind == WayKind::Called {
                    doubted |= calls;
                }
            }
            let searched = match searched {
                Err(Stop::Quota(cause)) if !cause.spent() => {
                    unread(entries, part.first, cause);
                    continue;
                }
                searched => searched?,
            };
            match searched.cut {
                Some(cause) if cause.spent() => return Err(Stop::Quota(cause)),
                Some(cause) => unread(entries, doubted, cause),
                None => {}
            }
            if searched.unguarded != 0 {
                unexamined |= part.first;
            }
            if searched.pointers == Pointers::Unknown || !searched.tables {
                unexamined = u64::MAX;
            }
        }
        for (at, entry) in entries.iter_mut().enumerate() {
            if unexamined & 1 << at != 0 && *entry == Entry::Closed {
                *entry = Entry::Unexamined;
            }
        }
        Ok(())
    }
}

/// Says that `cause` ended the search for the ways to `calls`. One that is certain stands
/// whatever comes after it, and the first quota is told.
fn unread(entries: &mut [Entry], calls: u64, cause: Exhaustion) {
    for (at, entry) in entries.iter_mut().enumerate() {
        if calls & 1 << at != 0 && !matches!(entry, Entry::Open(_) | Entry::Unread(_)) {
            *entry = Entry::Unread(cause);
        }
    }
}

/// Adds to `own` the calls of `flow` to the instruction after them, when the flow
/// goes on there. It does with what the registers had and with nothing of the
/// stack, which is what the call itself brings.
fn calls_to_the_next(flow: &Flow, own: &mut Vec<u32>, budget: &mut Budget) -> crate::Result<()> {
    budget.work(flow.calls.len() as u64)?;
    for call in flow.calls.iter().filter(|call| call.goes_to_the_next()) {
        budget.work(search_work(flow.blocks.len()))?;
        let after = flow
            .block_starts()
            .partition_point(|&at| at <= call.site_rva);
        let block = after.checked_sub(1).map(|at| &flow.blocks[at]);
        if block.is_some_and(|block| block.flags & BLOCK_NORETURN_CALL == 0) {
            budget.push(own, call.site_rva)?;
        }
    }
    Ok(())
}

/// The blocks of `flow`, in order, with those of `sites` that each one leads to.
fn reaches(flow: &Flow, base: u64, sites: &[Va], budget: &mut Budget) -> Result<Vec<Reach>, Stop> {
    let starts = flow.block_starts();
    let search = search_work(starts.len());
    let mut blocks: Vec<Reach> = Vec::new();
    budget.allocate(&mut blocks, starts.len())?;
    budget.work(starts.len() as u64 + (sites.len() + flow.edges.len()) as u64 * search)?;
    blocks.extend(flow.blocks.iter().map(|block| Reach {
        start: block.start_rva,
        end: block.start_rva + u32::from(block.len),
        from: 0,
        after: 0,
        goes_on: false,
    }));
    for (at, site) in sites.iter().enumerate() {
        let site = (site.0 - base) as u32;
        let next = starts.partition_point(|&start| start <= site);
        let block = next.checked_sub(1).map(|block| &mut blocks[block]);
        let Some(block) = block.filter(|block| site < block.end) else {
            return Err(CfgError::Internal("the call is not one of the flow").into());
        };
        block.from |= 1 << at;
    }
    let mut targets: Vec<Option<u32>> = Vec::new();
    budget.allocate(&mut targets, flow.edges.len())?;
    targets.extend(flow.edges.iter().map(|edge| {
        let target = starts.binary_search(&edge.target_rva);
        target.ok().map(|at| at as u32)
    }));
    for at in 0..blocks.len() {
        let first = flow.blocks[at].edge_first as usize;
        let next = &targets[first..first + usize::from(flow.blocks[at].edge_count)];
        let after = starts.get(at + 1) == Some(&blocks[at].end);
        blocks[at].goes_on = after && next.contains(&Some(at as u32 + 1));
    }
    budget.work(targets.len() as u64)?;
    loop {
        budget.work((blocks.len() + targets.len()) as u64)?;
        let mut changed = false;
        for at in (0..blocks.len()).rev() {
            let first = flow.blocks[at].edge_first as usize;
            let next = &targets[first..first + usize::from(flow.blocks[at].edge_count)];
            let next = next.iter().flatten();
            let after = next.fold(0, |calls, &next| calls | blocks[next as usize].from);
            changed |= after & !blocks[at].from != 0;
            blocks[at].after = after;
            blocks[at].from |= after;
        }
        if !changed {
            return Ok(blocks);
        }
    }
}

/// The parts of `blocks` that lead to a call. One starts past the start of `function`.
fn parts(
    blocks: &[Reach],
    base: u64,
    function: Va,
    budget: &mut Budget,
) -> crate::Result<Vec<Part>> {
    budget.work(blocks.len() as u64)?;
    let mut parts: Vec<Part> = Vec::new();
    let va = |rva: u32| Va(base + u64::from(rva));
    let mut next = 0;
    while let Some(first) = blocks.get(next) {
        let start = va(first.start);
        let from = Va(start.0 + u64::from(start == function));
        let mut last = next;
        while blocks[last].goes_on && va(blocks[last].end) != function {
            last += 1;
        }
        next = last + 1;
        let end = va(blocks[last].end);
        if first.from != 0 && from < end {
            let part = Part {
                bytes: from..end,
                first: first.from,
            };
            budget.push(&mut parts, part)?;
        }
    }
    Ok(parts)
}

/// The calls that who enters at `at` gets to, `None` when no block has it.
fn calls_from(blocks: &[Reach], base: u64, sites: &[Va], at: Va) -> Option<u64> {
    let rva = (at.0 - base) as u32;
    let next = blocks.partition_point(|block| block.start <= rva);
    let block = blocks[..next].last().filter(|block| rva < block.end)?;
    // What the block leads to besides the calls before `at` in it.
    let first = sites.partition_point(|&site| site < Va(base + u64::from(block.start)));
    let last = sites.partition_point(|&site| site < at);
    Some(block.after | block.from & !(calls_before(last) & !calls_before(first)))
}

/// The first `count` calls of a lot.
fn calls_before(count: usize) -> u64 {
    match count {
        LOT.. => u64::MAX,
        _ => (1 << count) - 1,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cfg::CfgResource;

    /// The first cause is told, and what is certain stays.
    #[test]
    fn a_quota_changes_only_the_calls_that_have_no_answer_yet() {
        let way = WayIn {
            at: Va(8),
            into: Va(8),
            kind: WayKind::Named,
            from: None,
            confirmed: true,
            doubt: None,
        };
        let [first, second] = [CfgResource::Blocks, CfgResource::Edges].map(Exhaustion::Cfg);
        let before = [
            Entry::Open(way),
            Entry::Unread(first),
            Entry::Unexamined,
            Entry::Closed,
            Entry::Closed,
        ];
        let mut entries = before;
        unread(&mut entries, 0b1111, second);
        let cut = Entry::Unread(second);
        assert_eq!(entries, [before[0], before[1], cut, cut, before[4]]);
    }
}
