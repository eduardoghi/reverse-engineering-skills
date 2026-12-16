//! Overlap resolution over the explored candidates, shared by the
//! resolution without structures and by the recovery rounds.
//!
//! The rule is the one documented in `Builder::resolve_overlaps`. Every pass
//! computes reachability from the entry without the excluded candidates and
//! settles the first conflict in address order, first between instructions,
//! then with data ranges. Without conflicts, a bounded number of repair
//! rounds restores rejected candidates that no kept instruction covers.

use super::rounds::MAX_INSTRUCTION_BYTES;
use super::*;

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

/// Pays `units` of work before they run.
pub(super) type Pay<'p> = &'p mut dyn FnMut(u64) -> Result<(), CfgStop>;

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
}

/// Bytes of one resolution. Per candidate, the key, the record and the two
/// flags that the caller holds, and the probe flag, cover and stack entry of
/// `resolve`. Per data range, its dropped flag.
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

/// Resolves the overlaps of `inp` into `excluded` and `reach`, which start
/// all false. Each pass over every candidate, structural edge and range is
/// paid before it runs. The caller reserved `temp_bytes` before it built the
/// keys and records.
#[allow(clippy::needless_range_loop)]
pub(super) fn resolve(
    inp: &Input<'_>,
    excluded: &mut [bool],
    reach: &mut [bool],
    pay: Pay<'_>,
) -> Result<(), CfgStop> {
    let count = inp.keys.len();
    let mut probe = vec![false; count];
    let mut cover = vec![0u32; count];
    let mut dropped_ranges = vec![false; inp.ranges.len()];
    let mut stack: Vec<u32> = Vec::with_capacity(count);
    let mut repairs = 0u32;
    let pass = (count as u64)
        .saturating_add(inp.structural.len() as u64)
        .saturating_add(inp.ranges.len() as u64)
        .saturating_mul(RESOLVE_WORK);
    loop {
        pay(pass)?;
        inp.reach(excluded, reach, &mut stack);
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
            pay(pass)?;
            excluded[higher] = true;
            inp.reach(excluded, &mut probe, &mut stack);
            if !probe[lower] {
                excluded[higher] = false;
                excluded[lower] = true;
            }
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
            pay(pass)?;
            excluded[index] = true;
            inp.reach(excluded, &mut probe, &mut stack);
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
    Ok(())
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
            .map(|_| {
                let len = 1 + rng.below(8) as u8;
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

    #[test]
    fn the_shared_resolution_matches_the_oracle_and_pays_every_pass_first() {
        let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
        for case in 0..3000 {
            let count = 1 + rng.below(if case % 10 == 0 { 400 } else { 40 }) as usize;
            let graph = random_graph(&mut rng, count, case % 2 == 0);
            let input = graph.input();
            let (excluded, reach, passes) = oracle(&input);
            let mut got = (vec![false; count], vec![false; count]);
            let pass = (count + graph.structural.len() + graph.ranges.len()) as u64 * RESOLVE_WORK;
            let mut paid = 0u64;
            resolve(&input, &mut got.0, &mut got.1, &mut |units| {
                assert_eq!(units, pass);
                paid += units;
                Ok(())
            })
            .unwrap();
            assert_eq!((excluded, reach), got, "case {case}");
            assert_eq!(paid, passes * pass, "case {case}");
        }
    }
}
