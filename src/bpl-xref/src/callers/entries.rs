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
use crate::cfg::{BLOCK_NORETURN_CALL, FLOW_CACHE_ENTRIES, FlowOptions};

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

/// What the search reads of the flow of a function. It is kept from the time that
/// the cache has the flow, since building that again costs more than all the
/// rest ([`Analysis::keep_map`]).
#[derive(Default)]
pub(crate) struct FlowMap {
    places: FlowPlaces,
    /// Its calls to the instruction after them ([`calls_to_the_next`]).
    own: Vec<u32>,
    /// The start and the end of each block, in order, and where the ones that it
    /// goes on to end in `next`.
    blocks: Vec<(u32, u32, u32)>,
    /// The blocks that each one goes on to, by their place in `blocks`.
    next: Vec<u32>,
}

impl FlowMap {
    /// Takes the place of the map before.
    fn read(&mut self, image: &PeView<'_>, flow: &Flow, budget: &mut Budget) -> crate::Result<()> {
        self.places.read(image, flow, budget)?;
        self.own.clear();
        calls_to_the_next(flow, &mut self.own, budget)?;
        let starts = flow.block_starts();
        budget.work(starts.len() as u64 + flow.edges.len() as u64 * search_work(starts.len()))?;
        self.blocks.clear();
        self.next.clear();
        budget.allocate(&mut self.blocks, starts.len())?;
        budget.allocate(&mut self.next, flow.edges.len())?;
        for block in &flow.blocks {
            let first = block.edge_first as usize;
            let edges = &flow.edges[first..first + usize::from(block.edge_count)];
            let next = edges
                .iter()
                .filter_map(|edge| starts.binary_search(&edge.target_rva).ok());
            self.next.extend(next.map(|at| at as u32));
            let end = block.start_rva + u32::from(block.len);
            self.blocks
                .push((block.start_rva, end, self.next.len() as u32));
        }
        Ok(())
    }

    /// The bytes of a copy, which takes no more than its items.
    pub(super) fn bytes(&self) -> u64 {
        let places = &self.places;
        let pairs = places.spans.len() + places.tables.len();
        let pairs = pairs + places.jumps.len() + places.stops.len();
        let words = places.starts.len() + places.stubs.len() + self.own.len() + self.next.len();
        let triples = places.frames.len() + self.blocks.len();
        MAP_ENTRY + (pairs * 8 + words * 4 + triples * 12) as u64
    }

    fn copy(&self, budget: &mut Budget) -> crate::Result<Self> {
        fn all<T: Copy>(from: &[T], budget: &mut Budget) -> crate::Result<Vec<T>> {
            budget.work(from.len() as u64)?;
            let mut to = Vec::new();
            budget.allocate(&mut to, from.len())?;
            to.extend_from_slice(from);
            Ok(to)
        }
        let places = &self.places;
        budget.reserve(MAP_ENTRY)?;
        Ok(Self {
            places: FlowPlaces {
                spans: all(&places.spans, budget)?,
                tables: all(&places.tables, budget)?,
                starts: all(&places.starts, budget)?,
                frames: all(&places.frames, budget)?,
                stubs: all(&places.stubs, budget)?,
                jumps: all(&places.jumps, budget)?,
                stops: all(&places.stops, budget)?,
                entry: places.entry,
            },
            own: all(&self.own, budget)?,
            blocks: all(&self.blocks, budget)?,
            next: all(&self.next, budget)?,
        })
    }
}

/// More than what a map takes in the list of them besides its items.
const MAP_ENTRY: u64 = 512;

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
    /// Keeps what the search reads of the flow of `function`, if the cache has it
    /// and it fits. Without it the search builds the flow again.
    pub(crate) fn keep_map(&mut self, function: Va) -> Result<(), AnalysisError> {
        let mut session = std::mem::take(&mut self.callers);
        let kept = self.map_of(&mut session, function);
        self.callers = session;
        match kept {
            Ok(()) | Err(Stop::Quota(_)) => Ok(()),
            Err(Stop::Failed(error)) => Err(error),
        }
    }

    fn map_of(&mut self, session: &mut CallerSession, function: Va) -> Result<(), Stop> {
        self.budget()
            .work(search_work(session.maps.len()) + FLOW_CACHE_ENTRIES as u64)?;
        if session.maps.contains_key(&function) {
            return Ok(());
        }
        let image = self.image();
        let map = self.with_flows(|_, cache, cfg| {
            let Some(flow) = cache.held(function, FlowOptions::LOCATE) else {
                return Ok(None);
            };
            let budget = cfg.parent_mut();
            session.map.read(image, flow, budget)?;
            match session.map.bytes() <= budget.remaining_memory() {
                true => session.map.copy(budget).map(Some),
                false => Ok(None),
            }
        })??;
        session.maps.extend(map.map(|map| (function, map)));
        Ok(())
    }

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
        let mut ways = std::mem::take(&mut session.ways);
        let paid = self.budget().work(search_work(session.maps.len()));
        let kept = match paid {
            Ok(()) => session.maps.remove(&function),
            Err(_) => None,
        };
        let is_kept = kept.is_some();
        let mut map = kept.unwrap_or_else(|| std::mem::take(&mut session.map));
        let read = match (paid, is_kept) {
            (Err(error), _) => Err(error.into()),
            (Ok(()), true) => Ok(()),
            (Ok(()), false) => self.read_map(&mut map, function),
        };
        let (mut looked, left) = match read {
            Ok(()) => (Ok(()), sites),
            Err(Stop::Quota(cause)) => {
                entries.extend(sites.iter().map(|_| Entry::Unread(cause)));
                (Ok(()), &[][..])
            }
            Err(Stop::Failed(error)) => (Err(error), &[][..]),
        };
        for lot in left.chunks(LOT) {
            let first = entries.len();
            entries.extend(lot.iter().map(|_| Entry::Closed));
            let entries = &mut entries[first..];
            let found = self.look_past(&mut session, &map, function, lot, &mut ways, entries);
            match found {
                Ok(()) => {}
                Err(Stop::Quota(cause)) => unread(entries, u64::MAX, cause),
                Err(Stop::Failed(error)) => {
                    looked = Err(error);
                    break;
                }
            }
        }
        if !is_kept {
            session.map = map;
        }
        session.ways = ways;
        self.callers = session;
        looked
    }

    /// Reads the flow of `function` again.
    fn read_map(&mut self, map: &mut FlowMap, function: Va) -> Result<(), Stop> {
        let image = self.image();
        self.with_flows(|flows, cache, cfg| {
            let flow = flows.get(cache, cfg, function)?;
            // One built again with what was left of a quota may lack a part.
            if let Some(cause) = budget_cause(flow.status, flow.overlap_resolution) {
                return Err(Stop::Quota(cause));
            }
            Ok(map.read(image, flow, cfg.parent_mut())?)
        })?
    }

    /// Writes in `entries` what is found. A quota is an error when it stands for every
    /// call of the function. The limit of one flow that the search reads is only of
    /// the calls that the flow may enter.
    fn look_past(
        &mut self,
        session: &mut CallerSession,
        map: &FlowMap,
        function: Va,
        sites: &[Va],
        ways: &mut Vec<WayIn>,
        entries: &mut [Entry],
    ) -> Result<(), Stop> {
        let base = self.image().image_base().0;
        let blocks = reaches(map, base, sites, self.budget())?;
        let parts = parts(&blocks, base, function, self.budget())?;
        let mut unexamined = 0;
        for part in &parts {
            ways.clear();
            let bytes = std::slice::from_ref(&part.bytes);
            let searched = self.ways_into(session, &map.places, bytes, ways);
            // What a quota leaves out of the second search leaves these ways as they are.
            let shown = match &searched {
                Ok(_) => self.add_shown(session, std::slice::from_ref(&map.places), bytes, ways, 0),
                Err(_) => Ok(()),
            };
            let mut spent = match shown {
                Ok(()) => None,
                Err(Stop::Quota(cause)) if cause.spent() => Some(cause),
                Err(Stop::Quota(cause)) => {
                    unread(entries, part.first, cause);
                    None
                }
                Err(error) => return Err(error),
            };
            for &way in &*ways {
                let leads = search_work(blocks.len()) + 2 * search_work(sites.len());
                let searches = 1 + u64::from(way.doubt == Some(Doubt::Inside));
                let own = search_work(map.own.len());
                self.budget().work(1 + own + searches * leads)?;
                let from = way.from.map_or(0, |from| (from.0 - base) as u32);
                let goes_on = way.kind == WayKind::Called && map.own.binary_search(&from).is_ok();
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
                match way.cut {
                    Some(cause) if cause.spent() => spent = spent.or(Some(cause)),
                    Some(cause) => {
                        self.budget().work(entries.len() as u64)?;
                        unread(entries, calls, cause);
                    }
                    None => unexamined |= calls,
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
                Some(cause) if cause.spent() => spent = spent.or(Some(cause)),
                Some(cause) => unread(entries, part.first, cause),
                None => {}
            }
            if let Some(cause) = spent {
                return Err(Stop::Quota(cause));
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

/// The blocks of `map`, in order, with those of `sites` that each one leads to.
fn reaches(
    map: &FlowMap,
    base: u64,
    sites: &[Va],
    budget: &mut Budget,
) -> Result<Vec<Reach>, Stop> {
    let search = search_work(map.blocks.len());
    let mut blocks: Vec<Reach> = Vec::new();
    budget.allocate(&mut blocks, map.blocks.len())?;
    budget.work(map.blocks.len() as u64 + sites.len() as u64 * search)?;
    blocks.extend(map.blocks.iter().map(|&(start, end, _)| Reach {
        start,
        end,
        from: 0,
        after: 0,
        goes_on: false,
    }));
    for (at, site) in sites.iter().enumerate() {
        let site = (site.0 - base) as u32;
        let next = blocks.partition_point(|block| block.start <= site);
        let block = next.checked_sub(1).map(|block| &mut blocks[block]);
        let Some(block) = block.filter(|block| site < block.end) else {
            return Err(CfgError::Internal("the call is not one of the flow").into());
        };
        block.from |= 1 << at;
    }
    let next = |at: usize| {
        let first = at.checked_sub(1).map_or(0, |before| map.blocks[before].2);
        &map.next[first as usize..map.blocks[at].2 as usize]
    };
    budget.work(map.next.len() as u64)?;
    for at in 1..blocks.len() {
        let after = blocks[at - 1].end == blocks[at].start;
        blocks[at - 1].goes_on = after && next(at - 1).contains(&(at as u32));
    }
    loop {
        budget.work((blocks.len() + map.next.len()) as u64)?;
        let mut changed = false;
        for at in (0..blocks.len()).rev() {
            let after = next(at)
                .iter()
                .fold(0, |calls, &next| calls | blocks[next as usize].from);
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

    /// Each list has items of its own, and each one is paid for.
    #[test]
    fn a_copy_of_a_map_has_every_list_and_pays_for_each() {
        let pairs = |first: u32, count: u32| (first..first + count).map(|at| (at, at + 1));
        let map = FlowMap {
            places: FlowPlaces {
                spans: pairs(10, 1).collect(),
                tables: pairs(20, 2).collect(),
                starts: (25..34).collect(),
                frames: (90..93)
                    .map(|at| FrameAddress {
                        at,
                        site: at + 10,
                        body: at + 20,
                    })
                    .collect(),
                stubs: (110..120).collect(),
                jumps: pairs(40, 4).collect(),
                stops: pairs(50, 5).collect(),
                entry: 7,
            },
            own: (60..66).collect(),
            blocks: (70..77).map(|at| (at, at + 1, at + 2)).collect(),
            next: (80..88).collect(),
        };
        let mut budget = Budget::default();
        let copy = map.copy(&mut budget).unwrap();
        let (places, other) = (&copy.places, &map.places);
        assert_eq!(places.spans, other.spans);
        assert_eq!(places.tables, other.tables);
        assert_eq!(places.starts, other.starts);
        let frames = |places: &FlowPlaces| -> Vec<_> {
            let frames = places.frames.iter();
            frames
                .map(|frame| (frame.at, frame.site, frame.body))
                .collect()
        };
        assert_eq!(frames(places), frames(other));
        assert_eq!(places.stubs, other.stubs);
        assert_eq!(places.jumps, other.jumps);
        assert_eq!(places.stops, other.stops);
        assert_eq!(places.entry, other.entry);
        assert_eq!(copy.own, map.own);
        assert_eq!(copy.blocks, map.blocks);
        assert_eq!(copy.next, map.next);
        let used = budget.used();
        assert_eq!((used.work, used.memory_bytes), (55, map.bytes()));
    }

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
            cut: None,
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
