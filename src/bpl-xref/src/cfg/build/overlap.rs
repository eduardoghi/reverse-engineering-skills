//! Overlap resolution over the explored candidates, shared by the
//! resolution without structures and by the recovery rounds.
//!
//! The rule is the one documented in `Builder::resolve_overlaps`. Two
//! algorithms compute it, with the same result.
//!
//! * The classic loop. Every pass computes reachability from the entry
//!   without the excluded candidates and settles the first conflict in
//!   address order, first between instructions, then with data ranges.
//!   Without conflicts, a bounded number of repair rounds restores rejected
//!   candidates that no kept instruction covers. A pass costs
//!   `RESOLVE_WORK` per candidate, structural edge and range, and a conflict
//!   costs two passes.
//! * The tree algorithm. It keeps a spanning tree of the reachable
//!   candidates, so that rejecting a candidate only revisits what hangs below
//!   it. A sweep in address order finds the conflicts, and only the
//!   candidates that start in the last 14 bytes before the swept one can
//!   cover it. A suspect with a reachable, unsuspected predecessor is
//!   reattached to it, and what stays suspect is no longer reachable. It
//!   pays `TOUCH_WORK` per element it reads or writes, comparisons of the
//!   binary searches included, before it runs them.
//!
//! The classic loop runs first, up to the fixed cost of the tree algorithm.
//! A flow without conflicts, or with few, ends there with the work and the
//! memory it always cost. Otherwise the loop's arrays are reused, the tree
//! algorithm's own arrays are reserved and allocated, and it runs from
//! scratch. The worst case of the tree algorithm is still not bounded below
//! one pass per conflict. The work of both is bounded only by the quotas,
//! since every unit is paid before it runs.

use super::rounds::MAX_INSTRUCTION_BYTES;
use super::*;

/// Work per element that the tree algorithm reads or writes.
const TOUCH_WORK: u64 = 1;
/// Marks a candidate without a tree parent.
const NONE: u32 = u32::MAX;

/// Candidates of one resolution, in address order.
pub(super) struct Input<'a> {
    pub keys: &'a [u32],
    pub records: &'a [Decoded],
    pub end_rva: u32,
    pub start: Option<usize>,
    /// Structural successors `(site, target)`, sorted.
    pub structural: &'a [(u32, u32)],
    /// Data ranges `(start, end, site)`, sorted by start.
    pub ranges: &'a [(u32, u32, u32)],
}

/// How a resolution ended.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Resolved {
    /// The last pass reached every candidate, so nothing is left out.
    Whole,
    /// Candidates may be left out, and no other one can be restored.
    Settled,
    /// The repair rounds ended with a rejected candidate that no kept one
    /// covers, and more rounds could end with other candidates.
    Unrepaired,
}

fn repair_rounds() -> u32 {
    #[cfg(test)]
    if let Some(rounds) = ROUNDS.with(std::cell::Cell::get) {
        return rounds;
    }
    MAX_REPAIR_ROUNDS
}

/// In the place of the covering end, a candidate that the last repair round
/// restored and no conflict rejected yet.
const RESTORED: u32 = u32::MAX;

/// What happened since the last repair round. When the conflicts rejected again
/// exactly what it restored, every other round does the same, so the candidates
/// are settled whatever the number of rounds.
struct SinceRepair {
    /// Restored and not rejected again.
    restored: usize,
    /// Another candidate was rejected or a range was dropped, or there was no
    /// round.
    changed: bool,
}

impl SinceRepair {
    /// A conflict rejected the candidate whose covering end is `cover`.
    fn reject(&mut self, cover: &mut u32) {
        if *cover == RESTORED {
            *cover = 0;
            self.restored -= 1;
        } else {
            self.changed = true;
        }
    }

    /// How the resolution ends when another round has something to restore.
    fn ended(&self) -> Resolved {
        if self.changed || self.restored > 0 {
            Resolved::Unrepaired
        } else {
            Resolved::Settled
        }
    }
}

/// Which work a payment is for.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Charge {
    /// The first pass of the classic loop, which the linear work held for
    /// `finish` covers.
    Linear,
    /// Everything else, above the work held for `finish`.
    Above,
}

/// What a resolution charges and reserves through.
pub(super) trait Host {
    /// Pays `units` of work before they run.
    fn pay(&mut self, units: u64, charge: Charge) -> Result<(), CfgStop>;
    /// Reserves temporary bytes before they are allocated.
    fn reserve(&mut self, bytes: u64) -> Result<(), CfgStop>;
    /// Releases temporary bytes after they were freed.
    fn release(&mut self, bytes: u64);
}

impl Input<'_> {
    fn successors(&self, index: usize) -> impl Iterator<Item = u32> + '_ {
        let site = self.keys[index];
        let first = self.structural.partition_point(|&(from, _)| from < site);
        let structural = self.structural[first..]
            .iter()
            .take_while(move |&&(from, _)| from == site)
            .map(|&(_, target)| target);
        self.records[index]
            .successors(site, self.end_rva)
            .into_iter()
            .flatten()
            .chain(structural)
    }

    /// Marks the candidates reachable from the entry without passing through
    /// an excluded candidate.
    fn reach(&self, excluded: &[bool], reach: &mut [bool], stack: &mut Vec<u32>) {
        reach.fill(false);
        stack.clear();
        if let Some(index) = self.start
            && !excluded[index]
        {
            reach[index] = true;
            stack.push(index as u32);
        }
        while let Some(index) = stack.pop() {
            for successor in self.successors(index as usize) {
                if let Ok(next) = self.keys.binary_search(&successor)
                    && !excluded[next]
                    && !reach[next]
                {
                    reach[next] = true;
                    stack.push(next as u32);
                }
            }
        }
    }

    fn inside_range(&self, dropped: &[bool], rva: u32) -> bool {
        self.ranges
            .iter()
            .zip(dropped)
            .any(|(&(start, end, _), &dropped)| !dropped && start <= rva && rva < end)
    }

    /// Most edges, two local successors per candidate and the structural
    /// ones.
    fn edge_bound(&self) -> u64 {
        (self.keys.len() as u64)
            .saturating_mul(2)
            .saturating_add(self.structural.len() as u64)
    }
}

/// Bytes of the classic loop. Per candidate, the key, the record and the two
/// flags that the caller holds, and the probe flag, cover and stack entry of
/// `resolve`. Per data range, its dropped flag. The tree algorithm reuses
/// all of them.
pub(super) fn temp_bytes(count: u64, ranges: u64) -> u64 {
    let per_candidate = size_of::<u32>()
        + size_of::<Decoded>()
        + 2 * size_of::<bool>()
        + size_of::<bool>()
        + 2 * size_of::<u32>();
    count
        .saturating_mul(per_candidate as u64)
        .saturating_add(ranges)
}

/// Bytes that the tree algorithm adds to `temp_bytes`, reserved only when it
/// runs. Per candidate, the tree parent, the risk flag, the suspects and the
/// lost candidates, and the offsets of both adjacencies, which hold one more
/// entry each. Per edge of `edges`, one entry in each adjacency.
pub(super) fn tree_bytes(count: u64, edges: u64) -> u64 {
    let per_candidate = 4 * size_of::<u32>() + size_of::<bool>() + size_of::<u32>();
    count
        .saturating_mul(per_candidate as u64)
        .saturating_add(edges.saturating_mul(2 * size_of::<u32>() as u64))
        .saturating_add(2 * size_of::<u32>() as u64)
}

/// Resolves the overlaps of `inp` into `excluded` and `reach`, which start
/// all false. The caller reserved `temp_bytes` before it built the keys and
/// records. The tree algorithm reserves its own bytes through `host` and
/// releases them before it returns.
pub(super) fn resolve(
    inp: &Input<'_>,
    excluded: &mut [bool],
    reach: &mut [bool],
    host: &mut dyn Host,
) -> Result<Resolved, CfgStop> {
    let count = inp.keys.len();
    let mut scratch = Scratch {
        probe: vec![false; count],
        cover: vec![0u32; count],
        dropped: vec![false; inp.ranges.len()],
        stack: Vec::with_capacity(count),
    };
    let ceiling = Costs::new(inp).fixed();
    #[cfg(test)]
    let ceiling = CEILING.with(std::cell::Cell::get).unwrap_or(ceiling);
    if let Some(resolved) = classic(inp, excluded, reach, &mut scratch, host, ceiling)? {
        return Ok(resolved);
    }
    #[cfg(test)]
    METER.with(|meter| {
        let mut value = meter.get();
        value.switches += 1;
        meter.set(value);
    });
    let bytes = tree_bytes(count as u64, inp.edge_bound());
    host.reserve(bytes)?;
    let result = Tree::run(inp, excluded, reach, scratch, host);
    host.release(bytes);
    result
}

/// Arrays of the classic loop, reused by the tree algorithm.
struct Scratch {
    probe: Vec<bool>,
    cover: Vec<u32>,
    dropped: Vec<bool>,
    stack: Vec<u32>,
}

/// The classic loop, while its spent work stays within `ceiling`. `None` when
/// the next pass would pass it, which leaves the state for the tree
/// algorithm to discard.
#[allow(clippy::needless_range_loop)]
fn classic(
    inp: &Input<'_>,
    excluded: &mut [bool],
    reach: &mut [bool],
    scratch: &mut Scratch,
    host: &mut dyn Host,
    ceiling: u64,
) -> Result<Option<Resolved>, CfgStop> {
    let count = inp.keys.len();
    let Scratch {
        probe,
        cover,
        dropped: dropped_ranges,
        stack,
    } = scratch;
    let mut repairs = 0u32;
    let mut since = SinceRepair {
        restored: 0,
        changed: true,
    };
    let mut spent = 0u64;
    let pass = (count as u64)
        .saturating_add(inp.structural.len() as u64)
        .saturating_add(inp.ranges.len() as u64)
        .saturating_mul(RESOLVE_WORK);
    let mut pay = |host: &mut dyn Host| -> Result<bool, CfgStop> {
        if spent.saturating_add(pass) > ceiling {
            return Ok(false);
        }
        let charge = if spent == 0 {
            Charge::Linear
        } else {
            Charge::Above
        };
        host.pay(pass, charge)?;
        spent += pass;
        #[cfg(test)]
        METER.with(|meter| {
            let mut value = meter.get();
            value.passes += 1;
            meter.set(value);
        });
        Ok(true)
    };
    loop {
        if !pay(host)? {
            return Ok(None);
        }
        inp.reach(excluded, reach, stack);
        // First reachable candidate that starts inside a lower reachable
        // candidate, and the lower candidate that covers it.
        let mut max_end = 0u32;
        let mut coverer = 0usize;
        let mut conflict = None;
        for index in 0..count {
            if !reach[index] {
                continue;
            }
            if inp.keys[index] < max_end {
                conflict = Some((coverer, index));
                break;
            }
            let end = inp.records[index].end(inp.keys[index]);
            if end > max_end {
                max_end = end;
                coverer = index;
            }
        }
        if let Some((lower, higher)) = conflict {
            // The lower start wins only if it stays reachable without the
            // higher one. A lower candidate reached only through the higher
            // one cannot invalidate its own predecessor, so it is the one
            // rejected. This keeps resolution from oscillating.
            if !pay(host)? {
                return Ok(None);
            }
            excluded[higher] = true;
            inp.reach(excluded, probe, stack);
            let rejected = if probe[lower] {
                higher
            } else {
                excluded[higher] = false;
                excluded[lower] = true;
                lower
            };
            since.reject(&mut cover[rejected]);
            continue;
        }
        // A kept instruction that intersects a data range loses unless the
        // structure's site is reachable only through it, as for overlapping
        // instructions. Then the range is dropped for this resolution.
        let mut range_conflict = None;
        for (range, &(start, end, site)) in inp.ranges.iter().enumerate() {
            if dropped_ranges[range] {
                continue;
            }
            let first = inp
                .keys
                .partition_point(|&key| key < start.saturating_sub(MAX_INSTRUCTION_BYTES))
                .saturating_sub(1);
            let hit = (first..count)
                .take_while(|&index| inp.keys[index] < end)
                .find(|&index| reach[index] && inp.records[index].end(inp.keys[index]) > start);
            if let Some(index) = hit {
                range_conflict = Some((range, index, site));
                break;
            }
        }
        if let Some((range, index, site)) = range_conflict {
            if !pay(host)? {
                return Ok(None);
            }
            excluded[index] = true;
            inp.reach(excluded, probe, stack);
            let site_kept = inp.keys.binary_search(&site).is_ok_and(|site| probe[site]);
            if site_kept {
                since.reject(&mut cover[index]);
            } else {
                excluded[index] = false;
                dropped_ranges[range] = true;
                since.changed = true;
            }
            continue;
        }
        let mut running = 0u32;
        let mut reached = 0usize;
        for index in 0..count {
            cover[index] = running;
            if reach[index] {
                reached += 1;
                running = running.max(inp.records[index].end(inp.keys[index]));
            }
        }
        let mut repaired = 0;
        for index in (0..count).filter(|&index| reach[index]) {
            for successor in inp.successors(index) {
                if let Ok(next) = inp.keys.binary_search(&successor)
                    && excluded[next]
                    && cover[next] <= inp.keys[next]
                    && !inp.inside_range(dropped_ranges, inp.keys[next])
                {
                    if repairs >= repair_rounds() {
                        return Ok(Some(since.ended()));
                    }
                    excluded[next] = false;
                    cover[next] = RESTORED;
                    repaired += 1;
                }
            }
        }
        if repaired == 0 {
            return Ok(Some(if reached == count {
                Resolved::Whole
            } else {
                Resolved::Settled
            }));
        }
        since = SinceRepair {
            restored: repaired,
            changed: false,
        };
        repairs += 1;
    }
}

/// Units that the tree algorithm pays for each of its fixed steps, from the
/// operations that each step runs. `search` bounds the comparisons of one
/// binary search over the candidates.
struct Costs {
    count: u64,
    structural: u64,
    ranges: u64,
    edges: u64,
    search: u64,
}

impl Costs {
    fn new(inp: &Input<'_>) -> Self {
        Self {
            count: inp.keys.len() as u64,
            structural: inp.structural.len() as u64,
            ranges: inp.ranges.len() as u64,
            edges: inp.edge_bound(),
            search: search_work(inp.keys.len()),
        }
    }

    /// Clearing the reused arrays and filling the new ones. Per candidate,
    /// the parent, the risk flag, the excluded, kept and suspect flags and an
    /// offset of the incoming adjacency, which holds one more. Per edge, its
    /// incoming entry, and per range, its flag.
    fn setup(&self) -> u64 {
        6 * self.count + 1 + self.edges + self.ranges
    }

    /// Both adjacencies. Per candidate, its visit, the two checks that end
    /// the structural cursors and its outgoing offset, and the counting,
    /// prefix, cursor and fill loops. Per successor, a binary search and the
    /// edge. Per structural successor, the cursor step and its match.
    fn adjacency(&self) -> u64 {
        let n = self.count;
        let per_successor = self.search + 1;
        4 * n
            + 1
            + (2 * n) * per_successor
            + self.structural * (per_successor + 2)
            + 2 * self.edges
            + 3 * n
    }

    /// Spanning tree with `edges` edges. Per candidate, the risk flag, the
    /// level reset, the settled flag reset, at most two queue entries and at
    /// most one level. Per edge, its relaxation.
    fn tree(&self, edges: u64) -> u64 {
        6 * self.count + edges + 3
    }

    /// One sweep over the candidates and the ranges.
    fn sweep(&self) -> u64 {
        self.count + self.ranges
    }

    /// The fixed part of one repair round with `edges` edges.
    fn repair(&self, edges: u64) -> u64 {
        2 * self.count + edges
    }

    /// Setup, adjacency, tree, one sweep and one repair round, with the
    /// largest edge count. It is also the ceiling of the classic loop.
    fn fixed(&self) -> u64 {
        (self.setup()
            + self.adjacency()
            + self.tree(self.edges)
            + self.sweep()
            + self.repair(self.edges))
            * TOUCH_WORK
    }
}

/// Paid units and run operations of the tree algorithm, and how often each
/// algorithm ran, for the tests.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Meter {
    /// Units paid by the tree algorithm.
    pub paid: u64,
    /// Elements read or written and comparisons made by it.
    pub touched: u64,
    /// Passes of the classic loop, each paid before it ran.
    pub passes: u64,
    /// Resolutions that went on with the tree algorithm.
    pub switches: u64,
}

#[cfg(test)]
thread_local! {
    pub(crate) static METER: std::cell::Cell<Meter> = std::cell::Cell::new(Meter::default());
    /// Ceiling of the classic loop instead of the fixed cost of the tree
    /// algorithm, to run either branch on any input.
    pub(crate) static CEILING: std::cell::Cell<Option<u64>> = const { std::cell::Cell::new(None) };
    /// Repair rounds in the place of [`MAX_REPAIR_ROUNDS`].
    pub(crate) static ROUNDS: std::cell::Cell<Option<u32>> = const { std::cell::Cell::new(None) };
}

/// Runs `body` with `ceiling` for the classic loop.
#[cfg(test)]
pub(crate) fn with_ceiling<T>(ceiling: Option<u64>, body: impl FnOnce() -> T) -> T {
    CEILING.with(|cell| cell.set(ceiling));
    let result = body();
    CEILING.with(|cell| cell.set(None));
    result
}

/// The meter since the last call.
#[cfg(test)]
pub(crate) fn take_meter() -> Meter {
    METER.with(|meter| meter.replace(Meter::default()))
}

/// The tree algorithm over the arrays of the classic loop and its own.
struct Tree<'a, 'h> {
    inp: &'a Input<'a>,
    host: &'h mut dyn Host,
    costs: Costs,
    excluded: &'a mut [bool],
    reach: &'a mut [bool],
    /// Settled flag while the tree is built, suspect flag afterwards.
    susp: Vec<bool>,
    /// Level while the tree is built, covering end during repairs.
    cover: Vec<u32>,
    dropped: Vec<bool>,
    work: Vec<u32>,
    parent: Vec<u32>,
    /// Starts inside the span of a lower candidate, so it can lose a
    /// conflict.
    risk: Vec<bool>,
    sus: Vec<u32>,
    lost: Vec<u32>,
    out_off: Vec<u32>,
    out: Vec<u32>,
    in_off: Vec<u32>,
    inn: Vec<u32>,
    /// Units paid and operations run, checked at every operation.
    #[cfg(test)]
    meter: (u64, u64),
}

#[allow(clippy::needless_range_loop)]
impl<'a, 'h> Tree<'a, 'h> {
    fn run(
        inp: &'a Input<'a>,
        excluded: &'a mut [bool],
        reach: &'a mut [bool],
        scratch: Scratch,
        host: &'h mut dyn Host,
    ) -> Result<Resolved, CfgStop> {
        let costs = Costs::new(inp);
        host.pay(
            (costs.setup() + costs.adjacency()) * TOUCH_WORK,
            Charge::Above,
        )?;
        let n = inp.keys.len();
        let edges = costs.edges as usize;
        let Scratch {
            mut probe,
            cover,
            mut dropped,
            stack,
        } = scratch;
        excluded.fill(false);
        reach.fill(false);
        probe.fill(false);
        dropped.fill(false);
        let mut tree = Tree {
            inp,
            host,
            excluded,
            reach,
            susp: probe,
            cover,
            dropped,
            work: stack,
            parent: vec![NONE; n],
            risk: vec![false; n],
            sus: Vec::with_capacity(n),
            lost: Vec::with_capacity(n),
            out_off: Vec::with_capacity(n + 1),
            out: Vec::with_capacity(edges),
            in_off: vec![0; n + 1],
            inn: vec![0; edges],
            #[cfg(test)]
            meter: (costs.setup() + costs.adjacency(), 0),
            costs,
        };
        tree.touch(tree.costs.setup());
        tree.adjacency();
        let result = tree.resolve();
        #[cfg(test)]
        {
            assert_eq!(tree.work.capacity(), n, "the stack grew");
            assert_eq!(tree.sus.capacity(), n, "the suspects grew");
            assert_eq!(tree.lost.capacity(), n, "the lost candidates grew");
            assert_eq!(tree.out.capacity(), edges, "the adjacency grew");
            let (paid, touched) = tree.meter;
            METER.with(|meter| {
                let mut value = meter.get();
                value.paid += paid;
                value.touched += touched;
                meter.set(value);
            });
        }
        result
    }

    fn paid(&mut self, units: u64) -> Result<(), CfgStop> {
        self.host.pay(units * TOUCH_WORK, Charge::Above)?;
        #[cfg(test)]
        {
            self.meter.0 += units;
        }
        Ok(())
    }

    /// Counts operations that already ran, and checks in the tests that
    /// they were paid before.
    #[inline]
    fn touch(&mut self, operations: u64) {
        #[cfg(test)]
        {
            self.meter.1 += operations;
            assert!(
                self.meter.1 <= self.meter.0,
                "{} operations ran with {} units paid",
                self.meter.1,
                self.meter.0
            );
        }
        let _ = operations;
    }

    /// Binary search of `target` among the candidates, counting each
    /// comparison.
    fn find(&mut self, target: u32) -> Option<usize> {
        let keys = self.inp.keys;
        let mut comparisons = 0u64;
        let found = keys.binary_search_by(|key| {
            comparisons += 1;
            key.cmp(&target)
        });
        self.touch(comparisons);
        found.ok()
    }

    /// Outgoing and incoming adjacency, paid with the setup.
    fn adjacency(&mut self) {
        let inp = self.inp;
        let n = inp.keys.len();
        let mut at = 0usize;
        self.out_off.push(0);
        self.touch(1);
        for index in 0..n {
            self.touch(1);
            let site = inp.keys[index];
            for target in inp.records[index]
                .successors(site, inp.end_rva)
                .into_iter()
                .flatten()
            {
                if let Some(next) = self.find(target) {
                    self.out.push(next as u32);
                }
                self.touch(1);
            }
            while at < inp.structural.len() && inp.structural[at].0 < site {
                at += 1;
                self.touch(1);
            }
            let mut cursor = at;
            while cursor < inp.structural.len() && inp.structural[cursor].0 == site {
                if let Some(next) = self.find(inp.structural[cursor].1) {
                    self.out.push(next as u32);
                }
                cursor += 1;
                self.touch(2);
            }
            // The two checks that ended the cursors, and the offset.
            self.out_off.push(self.out.len() as u32);
            self.touch(3);
        }
        for k in 0..self.out.len() {
            self.in_off[self.out[k] as usize + 1] += 1;
            self.touch(1);
        }
        for index in 0..n {
            self.in_off[index + 1] += self.in_off[index];
            self.touch(1);
        }
        self.inn.truncate(self.out.len());
        // A fill cursor per target, in `cover` before the tree needs it.
        for index in 0..n {
            self.cover[index] = self.in_off[index];
            self.touch(1);
        }
        for index in 0..n {
            self.touch(1);
            for k in self.out_off[index]..self.out_off[index + 1] {
                let next = self.out[k as usize] as usize;
                self.inn[self.cover[next] as usize] = index as u32;
                self.cover[next] += 1;
                self.touch(1);
            }
        }
    }

    fn edges(&self) -> u64 {
        self.out.len() as u64
    }

    /// Spanning tree and reachability of the entry from scratch.
    fn build_tree(&mut self) -> Result<(), CfgStop> {
        let n = self.inp.keys.len();
        self.paid(self.costs.tree(self.edges()))?;
        self.touch(1);
        let Some(start) = self.inp.start else {
            return Ok(());
        };
        // Tree that minimizes the candidates at risk along each path, so
        // that a candidate that may lose a conflict hangs over as little as
        // possible. Levels are the number of risky candidates before a
        // candidate. `cover` holds the level and `susp` the settled flag.
        let mut max_end = 0u32;
        for index in 0..n {
            self.risk[index] = self.inp.keys[index] < max_end;
            max_end = max_end.max(self.inp.records[index].end(self.inp.keys[index]));
        }
        self.touch(n as u64);
        self.cover.fill(u32::MAX);
        self.touch(n as u64);
        self.cover[start] = 0;
        self.work.clear();
        self.lost.clear();
        self.work.push(start as u32);
        let mut level = 0u32;
        loop {
            self.touch(1);
            while let Some(u) = self.work.pop() {
                self.touch(1);
                let u = u as usize;
                if self.susp[u] {
                    continue;
                }
                self.susp[u] = true;
                self.reach[u] = true;
                let step = u32::from(self.risk[u]);
                for k in self.out_off[u]..self.out_off[u + 1] {
                    self.touch(1);
                    let x = self.out[k as usize] as usize;
                    if self.excluded[x] || self.susp[x] || level + step >= self.cover[x] {
                        continue;
                    }
                    self.cover[x] = level + step;
                    self.parent[x] = u as u32;
                    if step == 0 {
                        self.work.push(x as u32);
                    } else {
                        self.lost.push(x as u32);
                    }
                }
            }
            if self.lost.is_empty() {
                break;
            }
            level += 1;
            std::mem::swap(&mut self.work, &mut self.lost);
            self.lost.clear();
        }
        self.susp.fill(false);
        self.touch(n as u64);
        Ok(())
    }

    /// Rejects `v`, which is reachable. `lost` receives `v` and every
    /// candidate that stops being reachable.
    fn delete(&mut self, v: usize) -> Result<(), CfgStop> {
        self.paid(1)?;
        self.touch(1);
        self.excluded[v] = true;
        self.reach[v] = false;
        self.lost.clear();
        self.lost.push(v as u32);
        self.sus.clear();
        self.work.clear();
        self.work.push(v as u32);
        // The descendants of `v` in the tree become suspects.
        while let Some(u) = self.work.pop() {
            let u = u as usize;
            let (first, last) = (self.out_off[u], self.out_off[u + 1]);
            self.paid(1 + u64::from(last - first))?;
            self.touch(1);
            for k in first..last {
                self.touch(1);
                let w = self.out[k as usize] as usize;
                if self.reach[w] && self.parent[w] == u as u32 && !self.susp[w] {
                    self.susp[w] = true;
                    self.sus.push(w as u32);
                    self.work.push(w as u32);
                }
            }
        }
        // A suspect with a reachable, unsuspected predecessor hangs from it.
        // Each suspect also pays its visit of the last loop.
        self.work.clear();
        for idx in 0..self.sus.len() {
            let w = self.sus[idx] as usize;
            let (first, last) = (self.in_off[w], self.in_off[w + 1]);
            self.paid(2 + u64::from(last - first))?;
            self.touch(1);
            let mut best: Option<u32> = None;
            for k in first..last {
                self.touch(1);
                let p = self.inn[k as usize];
                if self.reach[p as usize] && !self.susp[p as usize] {
                    best = match best {
                        Some(b)
                            if mix(u64::from(self.inp.keys[b as usize]))
                                >= mix(u64::from(self.inp.keys[p as usize])) =>
                        {
                            Some(b)
                        }
                        _ => Some(p),
                    };
                }
            }
            if let Some(p) = best {
                self.parent[w] = p;
                self.susp[w] = false;
                self.work.push(w as u32);
            }
        }
        // The reattachment spreads along the successors.
        while let Some(u) = self.work.pop() {
            let u = u as usize;
            let (first, last) = (self.out_off[u], self.out_off[u + 1]);
            self.paid(1 + u64::from(last - first))?;
            self.touch(1);
            for k in first..last {
                self.touch(1);
                let x = self.out[k as usize] as usize;
                if self.susp[x] {
                    self.susp[x] = false;
                    self.parent[x] = u as u32;
                    self.work.push(x as u32);
                }
            }
        }
        // What stays suspect is no longer reachable.
        for idx in 0..self.sus.len() {
            self.touch(1);
            let w = self.sus[idx] as usize;
            if self.susp[w] {
                self.susp[w] = false;
                self.reach[w] = false;
                self.lost.push(w as u32);
            }
        }
        Ok(())
    }

    /// Takes back the rejection of `v` that `delete` just made.
    fn undo(&mut self, v: usize) -> Result<(), CfgStop> {
        self.paid(1 + self.lost.len() as u64)?;
        self.touch(1);
        self.excluded[v] = false;
        for idx in 0..self.lost.len() {
            self.touch(1);
            self.reach[self.lost[idx] as usize] = true;
        }
        self.lost.clear();
        Ok(())
    }

    /// Largest end and first candidate that reaches it among the reachable
    /// candidates before `p` that can still cover it. It also pays the
    /// sweep's second visit of `p`.
    fn window(&mut self, p: usize) -> Result<(u32, usize), CfgStop> {
        self.paid(2 * u64::from(MAX_INSTRUCTION_BYTES))?;
        let keys = self.inp.keys;
        let mut lo = p;
        loop {
            self.touch(1);
            if lo == 0 || keys[lo - 1].saturating_add(MAX_INSTRUCTION_BYTES) <= keys[p] {
                break;
            }
            lo -= 1;
        }
        let (mut max_end, mut coverer) = (0u32, 0usize);
        for q in lo..p {
            self.touch(1);
            let end = self.inp.records[q].end(keys[q]);
            if self.reach[q] && end > max_end {
                max_end = end;
                coverer = q;
            }
        }
        Ok((max_end, coverer))
    }

    /// The first reachable candidate that intersects `range`. The two
    /// searches are paid before they run, and the scan once its length is
    /// known.
    fn range_hit(&mut self, range: usize) -> Result<Option<usize>, CfgStop> {
        let (start, end, _) = self.inp.ranges[range];
        let keys = self.inp.keys;
        self.paid(2 * self.costs.search)?;
        let mut comparisons = 0u64;
        let floor = start.saturating_sub(MAX_INSTRUCTION_BYTES);
        let first = keys
            .partition_point(|&key| {
                comparisons += 1;
                key < floor
            })
            .saturating_sub(1);
        let last = keys
            .partition_point(|&key| {
                comparisons += 1;
                key < end
            })
            .max(first);
        self.touch(comparisons);
        self.paid((last - first) as u64)?;
        for index in first..last {
            self.touch(1);
            if self.reach[index] && self.inp.records[index].end(keys[index]) > start {
                return Ok(Some(index));
            }
        }
        Ok(None)
    }

    fn resolve(&mut self) -> Result<Resolved, CfgStop> {
        let inp = self.inp;
        let n = inp.keys.len();
        let mut repairs = 0u32;
        let mut since = SinceRepair {
            restored: 0,
            changed: true,
        };
        self.build_tree()?;
        loop {
            // Conflicts between instructions, in address order. A conflict
            // visits `p` again, which `window` pays.
            self.paid(n as u64)?;
            let (mut p, mut max_end, mut coverer) = (0usize, 0u32, 0usize);
            while p < n {
                self.touch(1);
                if !self.reach[p] {
                    p += 1;
                    continue;
                }
                if inp.keys[p] < max_end {
                    let (lower, higher) = (coverer, p);
                    self.delete(higher)?;
                    let rejected = if self.reach[lower] {
                        higher
                    } else {
                        self.undo(higher)?;
                        self.delete(lower)?;
                        lower
                    };
                    since.reject(&mut self.cover[rejected]);
                    (max_end, coverer) = self.window(p)?;
                    continue;
                }
                let end = inp.records[p].end(inp.keys[p]);
                if end > max_end {
                    max_end = end;
                    coverer = p;
                }
                p += 1;
            }
            // Conflicts with data ranges, in order. A conflict visits its
            // range again, which the search of the site pays.
            self.paid(inp.ranges.len() as u64)?;
            let mut range = 0usize;
            while range < inp.ranges.len() {
                self.touch(1);
                if self.dropped[range] {
                    range += 1;
                    continue;
                }
                let Some(index) = self.range_hit(range)? else {
                    range += 1;
                    continue;
                };
                let site = inp.ranges[range].2;
                self.delete(index)?;
                self.paid(self.costs.search + 1)?;
                let kept = self.find(site).is_some_and(|site| self.reach[site]);
                if kept {
                    since.reject(&mut self.cover[index]);
                } else {
                    self.undo(index)?;
                    self.dropped[range] = true;
                    since.changed = true;
                }
            }
            self.paid(self.costs.repair(self.edges()))?;
            let mut running = 0u32;
            for index in 0..n {
                self.cover[index] = running;
                if self.reach[index] {
                    running = running.max(inp.records[index].end(inp.keys[index]));
                }
            }
            self.touch(n as u64);
            self.work.clear();
            for index in 0..n {
                self.touch(1);
                if !self.reach[index] {
                    continue;
                }
                for k in self.out_off[index]..self.out_off[index + 1] {
                    self.touch(1);
                    let next = self.out[k as usize] as usize;
                    if self.excluded[next] && self.cover[next] <= inp.keys[next] {
                        // The range test, and the restoration.
                        self.paid(inp.ranges.len() as u64 + 1)?;
                        self.touch(inp.ranges.len() as u64 + 1);
                        if inp.inside_range(&self.dropped, inp.keys[next]) {
                            continue;
                        }
                        if repairs >= repair_rounds() {
                            return Ok(since.ended());
                        }
                        self.excluded[next] = false;
                        self.cover[next] = RESTORED;
                        self.parent[next] = index as u32;
                        self.work.push(next as u32);
                    }
                }
            }
            if self.work.is_empty() {
                return Ok(Resolved::Settled);
            }
            since = SinceRepair {
                restored: self.work.len(),
                changed: false,
            };
            repairs += 1;
            self.paid(self.work.len() as u64)?;
            for idx in 0..self.work.len() {
                self.touch(1);
                let next = self.work[idx] as usize;
                self.reach[next] = true;
            }
            let mut head = 0;
            while head < self.work.len() {
                let u = self.work[head] as usize;
                head += 1;
                let (first, last) = (self.out_off[u], self.out_off[u + 1]);
                self.paid(1 + u64::from(last - first))?;
                self.touch(1);
                for k in first..last {
                    self.touch(1);
                    let x = self.out[k as usize] as usize;
                    if !self.excluded[x] && !self.reach[x] {
                        self.reach[x] = true;
                        self.parent[x] = u as u32;
                        // `work` holds every candidate at most once, since
                        // a candidate is pushed when it becomes reachable.
                        self.work.push(x as u32);
                    }
                }
            }
        }
    }
}

/// Bytes of the greedy fallback per candidate, the key, the record, the
/// kept, rejected and queued flags and a queue entry.
pub(super) fn greedy_bytes(count: u64) -> u64 {
    let per_candidate =
        size_of::<u32>() + size_of::<Decoded>() + 3 * size_of::<bool>() + size_of::<Pending>();
    count.saturating_mul(per_candidate as u64)
}

/// A queued candidate. The queue returns the lowest index first.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Pending(u32);

impl Ord for Pending {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        #[cfg(test)]
        QUEUE_COMPARISONS.with(|count| count.set(count.get() + 1));
        other.0.cmp(&self.0)
    }
}

impl PartialOrd for Pending {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

#[cfg(test)]
thread_local! {
    /// Comparisons made by the queue of the greedy fallback.
    static QUEUE_COMPARISONS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Arrays of the greedy fallback, all false and empty.
pub(super) struct Greedy<'a> {
    pub kept: &'a mut [bool],
    pub rejected: &'a mut [bool],
    pub queued: &'a mut [bool],
    pub queue: &'a mut std::collections::BinaryHeap<Pending>,
}

/// Coherent set for a resolution refused for lack of work, without data
/// ranges or structural successors. Candidates are taken by lowest address
/// from the entry. One is kept unless a kept candidate overlaps it, and only
/// the successors of kept candidates are queued. The set has no overlap,
/// every kept candidate is reachable from the entry through kept ones, the
/// entry is kept and the result does not depend on the discovery order. It
/// can differ from the exact resolution, which may keep a lower candidate
/// discovered later.
///
/// Returns the operations it ran, with the comparisons of the queue only in
/// the tests. Per candidate, it runs at most its queue entry and removal, a
/// window of 14 candidates on each side and the check that ends it, one
/// binary search for a branch target, the fallthrough found by the window,
/// and its marks.
pub(super) fn greedy(inp: &Input<'_>, arrays: Greedy<'_>) -> u64 {
    debug_assert!(inp.structural.is_empty() && inp.ranges.is_empty());
    let Greedy {
        kept,
        rejected,
        queued,
        queue,
    } = arrays;
    let keys = inp.keys;
    let count = keys.len();
    let mut operations = 0u64;
    #[cfg(test)]
    let comparisons = QUEUE_COMPARISONS.with(std::cell::Cell::get);
    if let Some(entry) = inp.start {
        queued[entry] = true;
        queue.push(Pending(entry as u32));
        operations += 1;
    }
    while let Some(Pending(index)) = queue.pop() {
        operations += 1;
        let index = index as usize;
        let start = keys[index];
        let end = inp.records[index].end(start);
        let floor = start.saturating_sub(MAX_INSTRUCTION_BYTES - 1);
        let mut clash = false;
        let mut back = index;
        loop {
            operations += 1;
            if back == 0 || keys[back - 1] < floor {
                break;
            }
            back -= 1;
            clash |= kept[back] && inp.records[back].end(keys[back]) > start;
        }
        let mut ahead = index + 1;
        loop {
            operations += 1;
            if ahead >= count || keys[ahead] >= end {
                break;
            }
            clash |= kept[ahead];
            ahead += 1;
        }
        operations += 1;
        if clash {
            rejected[index] = true;
            continue;
        }
        kept[index] = true;
        for target in inp.records[index]
            .successors(start, inp.end_rva)
            .into_iter()
            .flatten()
        {
            // The window stopped at the first candidate at or after the end.
            let next = if target == end {
                (ahead < count && keys[ahead] == end).then_some(ahead)
            } else {
                keys.binary_search_by(|key| {
                    operations += 1;
                    key.cmp(&target)
                })
                .ok()
            };
            operations += 1;
            if let Some(next) = next
                && !queued[next]
            {
                queued[next] = true;
                queue.push(Pending(next as u32));
            }
        }
    }
    #[cfg(test)]
    {
        operations += QUEUE_COMPARISONS.with(std::cell::Cell::get) - comparisons;
    }
    operations
}

/// Rescue policy among the reachable predecessors of a suspect. A fixed
/// mix of the address picks one, so the choice does not depend on the
/// discovery order.
fn mix(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

#[cfg(test)]
pub(super) mod tests {
    use super::super::rtl::Mark;
    use super::*;

    /// Small generator with a fixed seed.
    pub(crate) struct Rng(pub u64);

    impl Rng {
        pub(crate) fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }

        pub(crate) fn below(&mut self, bound: u64) -> u64 {
            self.next() % bound.max(1)
        }
    }

    /// Owned candidates, structures and ranges of a random resolution.
    pub(crate) struct Graph {
        pub keys: Vec<u32>,
        pub records: Vec<Decoded>,
        pub end_rva: u32,
        pub start: Option<usize>,
        pub structural: Vec<(u32, u32)>,
        pub ranges: Vec<(u32, u32, u32)>,
    }

    impl Graph {
        pub(crate) fn input(&self) -> Input<'_> {
            Input {
                keys: &self.keys,
                records: &self.records,
                end_rva: self.end_rva,
                start: self.start,
                structural: &self.structural,
                ranges: &self.ranges,
            }
        }
    }

    pub(crate) fn record(len: u8, flow: FlowControl, target: Option<u32>) -> Decoded {
        Decoded {
            len,
            flow,
            condition: ConditionCode::None,
            target,
            issue: None,
            call: CallClass::None,
            table_index: Register::None,
            mark: Mark::None,
            inside: false,
        }
    }

    /// Candidates packed so that many overlap, with branches forward and
    /// backward, cycles, structural successors and data ranges.
    pub(crate) fn random_graph(rng: &mut Rng, count: usize, structures: bool) -> Graph {
        let mut keys = Vec::with_capacity(count);
        let mut at = 0x1000u32;
        for _ in 0..count {
            keys.push(at);
            at += 1 + rng.below(4) as u32;
        }
        let end_rva = at + 16;
        let records = (0..count)
            .map(|index| {
                // Mostly a length that ends on a later candidate, so that
                // fallthroughs skip over candidates that branches reach.
                let len = if rng.below(4) == 0 || index + 1 == count {
                    1 + rng.below(8) as u8
                } else {
                    let ahead = (index + 1 + rng.below(3) as usize).min(count - 1);
                    (keys[ahead] - keys[index]).clamp(1, 15) as u8
                };
                let target = if rng.below(8) == 0 {
                    Some(0x1000 + rng.below(u64::from(end_rva - 0x1000)) as u32)
                } else {
                    Some(keys[rng.below(count as u64) as usize])
                };
                let flow = match rng.below(10) {
                    0..=3 => FlowControl::Next,
                    4..=7 => FlowControl::ConditionalBranch,
                    8 => FlowControl::UnconditionalBranch,
                    _ => FlowControl::Return,
                };
                record(len, flow, target)
            })
            .collect();
        let mut structural = Vec::new();
        let mut ranges = Vec::new();
        if structures {
            for _ in 0..rng.below(count as u64 / 8 + 1) {
                let site = keys[rng.below(count as u64) as usize];
                let target = keys[rng.below(count as u64) as usize];
                structural.push((site, target));
            }
            for _ in 0..rng.below(4) {
                let start = 0x1000 + rng.below(u64::from(end_rva - 0x1000)) as u32;
                let site = keys[rng.below(count as u64) as usize];
                ranges.push((start, start + 1 + rng.below(12) as u32, site));
            }
            structural.sort_unstable();
            structural.dedup();
            ranges.sort_unstable();
        }
        let start = (rng.below(16) != 0).then(|| rng.below(count as u64 / 4 + 1) as usize);
        Graph {
            keys,
            records,
            end_rva,
            start,
            structural,
            ranges,
        }
    }

    /// The resolution of the previous release, ported literally, as the
    /// oracle of the shared one. It also counts the passes it paid.
    #[allow(clippy::needless_range_loop)]
    pub(crate) fn oracle(inp: &Input<'_>) -> (Vec<bool>, Vec<bool>, u64) {
        let count = inp.keys.len();
        let mut excluded = vec![false; count];
        let mut reach = vec![false; count];
        let mut probe = vec![false; count];
        let mut cover = vec![0u32; count];
        let mut dropped_ranges = vec![false; inp.ranges.len()];
        let mut stack: Vec<u32> = Vec::with_capacity(count);
        let mut repairs = 0u32;
        let mut passes = 0u64;
        loop {
            passes += 1;
            inp.reach(&excluded, &mut reach, &mut stack);
            let mut max_end = 0u32;
            let mut coverer = 0usize;
            let mut conflict = None;
            for index in 0..count {
                if !reach[index] {
                    continue;
                }
                if inp.keys[index] < max_end {
                    conflict = Some((coverer, index));
                    break;
                }
                let end = inp.records[index].end(inp.keys[index]);
                if end > max_end {
                    max_end = end;
                    coverer = index;
                }
            }
            if let Some((lower, higher)) = conflict {
                passes += 1;
                excluded[higher] = true;
                inp.reach(&excluded, &mut probe, &mut stack);
                if !probe[lower] {
                    excluded[higher] = false;
                    excluded[lower] = true;
                }
                continue;
            }
            let mut range_conflict = None;
            for (range, &(start, end, site)) in inp.ranges.iter().enumerate() {
                if dropped_ranges[range] {
                    continue;
                }
                let first = inp
                    .keys
                    .partition_point(|&key| key < start.saturating_sub(MAX_INSTRUCTION_BYTES))
                    .saturating_sub(1);
                let hit = (first..count)
                    .take_while(|&index| inp.keys[index] < end)
                    .find(|&index| reach[index] && inp.records[index].end(inp.keys[index]) > start);
                if let Some(index) = hit {
                    range_conflict = Some((range, index, site));
                    break;
                }
            }
            if let Some((range, index, site)) = range_conflict {
                passes += 1;
                excluded[index] = true;
                inp.reach(&excluded, &mut probe, &mut stack);
                let site_kept = inp.keys.binary_search(&site).is_ok_and(|site| probe[site]);
                if !site_kept {
                    excluded[index] = false;
                    dropped_ranges[range] = true;
                }
                continue;
            }
            if repairs >= MAX_REPAIR_ROUNDS {
                break;
            }
            let mut running = 0u32;
            for index in 0..count {
                cover[index] = running;
                if reach[index] {
                    running = running.max(inp.records[index].end(inp.keys[index]));
                }
            }
            let mut repaired = false;
            for index in (0..count).filter(|&index| reach[index]) {
                for successor in inp.successors(index) {
                    if let Ok(next) = inp.keys.binary_search(&successor)
                        && excluded[next]
                        && cover[next] <= inp.keys[next]
                        && !inp.inside_range(&dropped_ranges, inp.keys[next])
                    {
                        excluded[next] = false;
                        repaired = true;
                    }
                }
            }
            if !repaired {
                break;
            }
            repairs += 1;
        }
        (excluded, reach, passes)
    }

    /// Pays and reserves without limits, or refuses the payment number
    /// `refuse`, counting both.
    #[derive(Default)]
    pub(crate) struct TestHost {
        pub paid: u64,
        pub payments: u64,
        pub refuse: Option<u64>,
        pub live: u64,
        pub peak: u64,
    }

    impl Host for TestHost {
        fn pay(&mut self, units: u64, _: Charge) -> Result<(), CfgStop> {
            self.payments += 1;
            if self.refuse == Some(self.payments) {
                return Err(CfgStop::Resource(CfgResource::FlowWork));
            }
            self.paid += units;
            Ok(())
        }

        fn reserve(&mut self, bytes: u64) -> Result<(), CfgStop> {
            self.live += bytes;
            self.peak = self.peak.max(self.live);
            Ok(())
        }

        fn release(&mut self, bytes: u64) {
            self.live -= bytes;
        }
    }

    fn run(graph: &Graph, ceiling: Option<u64>) -> (Vec<bool>, Vec<bool>, TestHost, Meter) {
        let count = graph.keys.len();
        let mut got = (vec![false; count], vec![false; count]);
        let mut host = TestHost::default();
        take_meter();
        with_ceiling(ceiling, || {
            resolve(&graph.input(), &mut got.0, &mut got.1, &mut host).unwrap();
        });
        assert_eq!(host.live, 0);
        (got.0, got.1, host, take_meter())
    }

    /// Both algorithms against the oracle on random graphs. The classic loop
    /// alone pays exactly the passes of the oracle, the tree algorithm pays
    /// every operation before it runs, and the hybrid takes the tree only
    /// above its fixed cost.
    #[test]
    fn both_algorithms_match_the_oracle_on_random_graphs() {
        let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
        let (mut switched, mut rejecting) = (0, 0);
        for case in 0..4000 {
            let count = 1 + rng.below(match case % 20 {
                0 => 2000,
                1..=4 => 300,
                _ => 40,
            }) as usize;
            let graph = random_graph(&mut rng, count, case % 2 == 0);
            let input = graph.input();
            let (excluded, reach, passes) = oracle(&input);
            rejecting += usize::from(excluded.contains(&true));
            let pass = (count + graph.structural.len() + graph.ranges.len()) as u64 * RESOLVE_WORK;
            let classic = run(&graph, Some(u64::MAX));
            assert_eq!((&classic.0, &classic.1), (&excluded, &reach), "case {case}");
            assert_eq!(classic.2.paid, passes * pass, "case {case}");
            assert_eq!(classic.3.switches, 0);
            let tree = run(&graph, Some(0));
            assert_eq!((&tree.0, &tree.1), (&excluded, &reach), "tree, case {case}");
            assert_eq!(tree.3.switches, 1);
            assert!(tree.3.touched <= tree.3.paid && tree.3.paid == tree.2.paid);
            assert_eq!(
                tree.2.peak,
                tree_bytes(count as u64, input.edge_bound()),
                "case {case}"
            );
            let hybrid = run(&graph, None);
            assert_eq!(
                (&hybrid.0, &hybrid.1),
                (&excluded, &reach),
                "hybrid, case {case}"
            );
            let fixed = Costs::new(&input).fixed();
            if passes * pass <= fixed {
                assert_eq!(hybrid.2.paid, passes * pass, "case {case}");
                assert_eq!(hybrid.3.switches, 0);
            } else {
                switched += 1;
                assert_eq!(hybrid.3.switches, 1);
                assert!(hybrid.2.paid <= fixed + tree.2.paid, "case {case}");
            }
        }
        assert!(switched > 400, "{switched} switched");
        eprintln!("{switched} switched, {rejecting} rejected something");
        assert!(rejecting > 1500, "{rejecting} rejected something");
    }

    /// A resolution that settles before the repair rounds end, or that repeats
    /// itself, is the one of any higher number of rounds. One that is told to have
    /// ended for them is the only kind that a higher number may change, and does
    /// in some. Both algorithms tell the same.
    #[test]
    fn only_a_resolution_told_to_lack_rounds_changes_with_more() {
        let mut rng = Rng(0x6a09_e667_f3bc_c908);
        let (mut repeating, mut lacking, mut changed) = (0, 0, 0);
        for case in 0..6000 {
            let count = 1 + rng.below(if case % 10 == 0 { 200 } else { 30 }) as usize;
            let graph = random_graph(&mut rng, count, case % 2 == 0);
            let at = |rounds: u32, ceiling: u64| {
                let mut got = (vec![false; count], vec![false; count]);
                let mut host = TestHost::default();
                ROUNDS.with(|cell| cell.set(Some(rounds)));
                let ended = with_ceiling(Some(ceiling), || {
                    resolve(&graph.input(), &mut got.0, &mut got.1, &mut host)
                });
                ROUNDS.with(|cell| cell.set(None));
                (ended.unwrap() == Resolved::Unrepaired, got, host.paid)
            };
            let many = at(257, u64::MAX);
            for rounds in [0, 1, 2, 3, MAX_REPAIR_ROUNDS] {
                let (lacks, given, paid) = at(rounds, u64::MAX);
                let tree = at(rounds, 0);
                assert_eq!((tree.0, &tree.1), (lacks, &given), "{case}, {rounds}");
                let next = at(rounds + 1, u64::MAX);
                let same = next.1 == given && many.1 == given;
                assert!(lacks || same, "{case}, {rounds}");
                lacking += usize::from(lacks);
                changed += usize::from(!same);
                repeating += usize::from(!lacks && many.2 > paid);
            }
        }
        eprintln!("{repeating} repeat, {lacking} lack rounds, {changed} change");
        assert!(repeating > 1000 && changed > 50);
    }

    /// `rejected` pairs of a lower `ret` of 2 bytes and a branch inside it
    /// to the head of a chain of `chain` candidates, all reached from the
    /// entry. Each branch loses its conflict and they are rejected by
    /// address. The rescue of the chain takes the branch with the largest
    /// `mix` of its address. With `adversary`, the addresses make it the
    /// next branch to be rejected, so every rejection moves the whole chain.
    fn rescue_ladder(rejected: usize, chain: usize, adversary: bool) -> Graph {
        let mut keys = Vec::new();
        let mut records = Vec::new();
        let head = 0x10_0000u32;
        let mut at = 0x1000 + 4 * rejected as u32 + 16;
        let mut pairs = Vec::new();
        for band in 0..rejected as u64 {
            let band = if adversary {
                rejected as u64 - 1 - band
            } else {
                band
            };
            let width = u64::MAX / rejected as u64;
            at += 2;
            while mix(u64::from(at)) / width != band.min(rejected as u64 - 1) {
                at += 1;
            }
            pairs.push(at);
        }
        // The search that builds the tree goes deep first, so the deepest
        // test reaches the first branch to be rejected, which then holds
        // the chain.
        for (index, &branch) in pairs.iter().rev().enumerate() {
            let jcc = |target| record(2, FlowControl::ConditionalBranch, Some(target));
            keys.extend([0x1000 + 4 * index as u32, 0x1002 + 4 * index as u32]);
            records.extend([jcc(branch - 1), jcc(branch)]);
        }
        keys.push(0x1000 + 4 * rejected as u32);
        records.push(record(1, FlowControl::Return, None));
        for &branch in &pairs {
            keys.extend([branch - 1, branch]);
            records.extend([
                record(2, FlowControl::Return, None),
                record(1, FlowControl::UnconditionalBranch, Some(head)),
            ]);
        }
        for index in 0..chain as u32 {
            keys.push(head + index);
            let last = index + 1 == chain as u32;
            let flow = if last {
                FlowControl::Return
            } else {
                FlowControl::Next
            };
            records.push(record(1, flow, None));
        }
        Graph {
            keys,
            records,
            end_rva: head + chain as u32 + 16,
            start: Some(0),
            structural: Vec::new(),
            ranges: Vec::new(),
        }
    }

    /// The rescue by `mix` has no worst case bound. Addresses chosen against
    /// it make every rejection move the whole chain, so the operations grow
    /// with rejections times chain length, while other addresses keep them
    /// linear. The result stays exact and every operation is paid first.
    #[test]
    fn addresses_against_the_rescue_hash_cost_rejections_times_chain() {
        let mut ratios = Vec::new();
        for rejected in [8usize, 32, 128] {
            let mut touched = [0u64; 2];
            for (slot, adversary) in [(0, false), (1, true)] {
                let graph = rescue_ladder(rejected, 4 * rejected, adversary);
                let (excluded, reach, _) = oracle(&graph.input());
                let tree = run(&graph, Some(0));
                assert_eq!((&tree.0, &tree.1), (&excluded, &reach));
                let branches = (0..rejected).map(|pair| 2 * rejected + 1 + 2 * pair + 1);
                assert!(branches.into_iter().all(|index| excluded[index]));
                assert!(tree.3.touched <= tree.3.paid);
                touched[slot] = tree.3.touched;
            }
            ratios.push(touched[1] as f64 / touched[0] as f64);
        }
        eprintln!("adversarial over benign operations {ratios:?}");
        assert!(ratios[2] > 2.0 * ratios[0], "{ratios:?}");
    }

    /// A refusal of any payment of the tree algorithm returns it without
    /// running anything unpaid, and with its bytes released.
    #[test]
    fn a_refused_payment_of_the_tree_leaves_nothing_unpaid() {
        let mut rng = Rng(0x2545_f491_4f6c_dd1d);
        for case in 0..60 {
            let count = 1 + rng.below(120) as usize;
            let graph = random_graph(&mut rng, count, case % 2 == 0);
            let (_, _, full, _) = run(&graph, Some(0));
            for refuse in 1..=full.payments {
                let mut got = (vec![false; count], vec![false; count]);
                let mut host = TestHost {
                    refuse: Some(refuse),
                    ..TestHost::default()
                };
                take_meter();
                let result = with_ceiling(Some(0), || {
                    resolve(&graph.input(), &mut got.0, &mut got.1, &mut host)
                });
                assert!(result.is_err(), "case {case}, payment {refuse}");
                assert_eq!(host.live, 0);
                let meter = take_meter();
                assert!(meter.touched <= meter.paid && meter.paid == host.paid);
            }
        }
    }
}
