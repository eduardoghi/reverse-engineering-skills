//! Recovery rounds over the structural state of a flow.
//!
//! A round explores the closure of the entry and of the targets of the current
//! state, resolves overlaps with the structural successors and data ranges of
//! that state, and recognizes every enabled structure family again from the
//! kept set. Nothing recognized in an earlier round is reused.

use std::collections::hash_map::DefaultHasher;
use std::hash::Hasher;

use super::exceptions::FrameSet;
use super::rtl::Mark;
use super::tables::TableSet;
use super::*;

/// Structural state of a round, with the recognized structures of every
/// enabled family. Two states are equal when every family is equal.
#[derive(Debug, Default, Eq, PartialEq)]
pub(super) struct StructureState {
    pub tables: TableSet,
    pub frames: FrameSet,
}

impl StructureState {
    fn summary(&self) -> u64 {
        let mut hasher = DefaultHasher::new();
        self.tables.hash_into(&mut hasher);
        self.frames.hash_into(&mut hasher);
        hasher.finish()
    }

    fn has_active(&self) -> bool {
        self.tables.active().next().is_some() || self.frames.active().next().is_some()
    }

    /// Records of every family, active or rejected.
    fn records(&self) -> usize {
        self.tables.records.len() + self.frames.records.len()
    }

    /// Targets of the active structures, the roots of the next exploration.
    pub(super) fn targets(&self) -> impl Iterator<Item = u32> + '_ {
        self.tables
            .active()
            .flat_map(|record| self.tables.targets(record).iter().copied())
            .chain(self.frame_targets())
    }

    /// Rejects structures that are not confirmed. Returns whether any record
    /// changed.
    fn reject_unconfirmed(&mut self) -> bool {
        self.tables.reject_unconfirmed()
    }

    /// Removes structures that are not confirmed. Used by the reduction,
    /// which may only lose records.
    fn drop_unconfirmed(&mut self) {
        self.tables.drop_unconfirmed();
    }

    fn bytes(&self) -> u64 {
        self.tables.bytes() + self.frames.bytes()
    }
}

/// Successor edges and data ranges that a resolution uses, from one state.
pub(super) struct Structure {
    /// `(site, target)`, sorted.
    pub successors: Vec<(u32, u32)>,
    /// `(start, end, site)`, sorted by start.
    pub ranges: Vec<(u32, u32, u32)>,
    bytes: u64,
}

impl Structure {
    pub fn empty() -> Self {
        Self {
            successors: Vec::new(),
            ranges: Vec::new(),
            bytes: 0,
        }
    }
}

/// Kept set of one resolution, indexed by candidate.
pub(super) struct Resolution {
    pub keys: Vec<u32>,
    pub records: Vec<Decoded>,
    pub kept: Vec<bool>,
    pub excluded: Vec<bool>,
    bytes: u64,
}

/// Longest x86 instruction. A kept instruction that covers or precedes an
/// address starts at most this many bytes before it.
pub(super) const MAX_INSTRUCTION_BYTES: u32 = 15;

impl Resolution {
    /// The kept instruction that starts at the closest address below
    /// `index`, searched only where it could still end at that address.
    pub(super) fn previous_kept(&self, index: usize) -> Option<usize> {
        let floor = self.keys[index].saturating_sub(MAX_INSTRUCTION_BYTES);
        (0..index)
            .rev()
            .take_while(|&candidate| self.keys[candidate] >= floor)
            .find(|&candidate| self.kept[candidate])
    }

    /// The kept instruction whose bytes contain `rva`.
    pub(super) fn covering(&self, rva: u32) -> Option<usize> {
        let floor = rva.saturating_sub(MAX_INSTRUCTION_BYTES);
        let below = self.keys.partition_point(|&key| key <= rva);
        (0..below)
            .rev()
            .take_while(|&candidate| self.keys[candidate] >= floor)
            .find(|&candidate| {
                self.kept[candidate] && rva < self.records[candidate].end(self.keys[candidate])
            })
    }
}

impl Builder<'_, '_, '_> {
    /// Recovery rounds. Each round explores, resolves with the structures of
    /// the previous round and recognizes structures again from the kept set.
    /// It converges when the recognized state equals the state used for the
    /// resolution and every structure in it is confirmed. A repeated state or
    /// the round limit starts the monotonic reduction. The kept set of the
    /// final state is applied once, at the end.
    pub(super) fn recover_structures(&mut self, decoder: &mut Decoder<'_>, kind: WorkKind) {
        // One state summary per round, charged before the rounds start.
        let history_bytes = u64::from(MAX_RECOVERY_ROUNDS) * size_of::<u64>() as u64;
        if let Err(stop) = self.temp_reserve(history_bytes) {
            self.stop(stop);
            return;
        }
        let mut history = Vec::with_capacity(MAX_RECOVERY_ROUNDS as usize);
        self.run_rounds(decoder, kind, &mut history);
        drop(history);
        self.temp_release(history_bytes);
    }

    fn run_rounds(&mut self, decoder: &mut Decoder<'_>, kind: WorkKind, history: &mut Vec<u64>) {
        let mut current = StructureState::default();
        let mut rounds = 0u32;
        loop {
            rounds += 1;
            self.metrics.recovery_rounds = rounds;
            self.enqueue_roots(&current);
            self.decode(decoder, kind);
            if self.stop.is_some() {
                return self.abandon(current);
            }
            // Without a structure candidate nothing can be recognized, and
            // the explored set is still the closure of the entry alone.
            if !self.structural_roots && !self.has_structure_candidate() {
                return;
            }
            let (mut next, resolution) = match self.recognize_round(&current, decoder) {
                Ok(round) => round,
                Err(stop) => {
                    self.stop(stop);
                    return self.abandon(current);
                }
            };
            let compared = current.records().max(next.records()) as u64;
            if let Err(stop) = self
                .budget
                .charge_reserved_work(compared.saturating_mul(STATE_COMPARE_WORK))
            {
                self.stop(stop);
                self.release_resolution(resolution);
                self.drop_state(next);
                return self.abandon(current);
            }
            // Rejecting an unconfirmed structure changes the state, so it is
            // not a fixed point.
            if next == current && !next.reject_unconfirmed() {
                self.drop_state(next);
                self.settle_final(current, resolution);
                return;
            }
            self.release_resolution(resolution);
            let summary = next.summary();
            if rounds >= MAX_RECOVERY_ROUNDS || history.contains(&summary) {
                self.reduce(current, next, decoder);
                return;
            }
            history.push(current.summary());
            self.drop_state(current);
            if let Err(stop) = self.set_structure_reserve(&next) {
                self.stop(stop);
                return self.abandon(next);
            }
            current = next;
        }
    }

    /// Whether the explored set holds a candidate of an enabled structure.
    fn has_structure_candidate(&self) -> bool {
        let tables = self.options.include_jump_tables;
        let frames = self.options.include_exceptions;
        self.decoded.values().any(|record| {
            (tables && record.table().is_some()) || (frames && record.mark == Mark::FrameOpen)
        })
    }

    /// Ends recovery without structures after a quota stop. The final
    /// resolution in `finish` keeps only what the entry reaches without them.
    fn abandon(&mut self, current: StructureState) {
        if current.has_active() {
            self.unsettled = true;
        }
        self.drop_state(current);
        // An empty state only lowers the reserve.
        let lowered = self.set_structure_reserve(&StructureState::default());
        debug_assert!(lowered.is_ok());
    }

    fn settle_final(&mut self, state: StructureState, resolution: Resolution) {
        match self.apply_resolution(resolution) {
            Ok(()) => {
                self.resolved = true;
                self.structures = state;
            }
            Err(stop) => {
                self.stop(stop);
                self.abandon(state);
            }
        }
    }

    /// Monotonic reduction. `R` starts as the records equal in the last two
    /// states and only loses records, so it ends in at most `|R| + 1` steps.
    /// If it does not settle, no structure is kept.
    fn reduce(
        &mut self,
        previous: StructureState,
        next: StructureState,
        decoder: &mut Decoder<'_>,
    ) {
        self.unsettled = true;
        let reduced = self.intersect(&previous, &next);
        self.drop_state(previous);
        self.drop_state(next);
        let mut reduced = match reduced {
            Ok(reduced) => reduced,
            Err(stop) => {
                self.stop(stop);
                return self.abandon(StructureState::default());
            }
        };
        reduced.drop_unconfirmed();
        for _ in 0..=reduced.records() {
            if let Err(stop) = self.set_structure_reserve(&reduced) {
                self.stop(stop);
                return self.abandon(reduced);
            }
            let (recognized, resolution) = match self.recognize_round(&reduced, decoder) {
                Ok(round) => round,
                Err(stop) => {
                    self.stop(stop);
                    return self.abandon(reduced);
                }
            };
            let narrowed = self.intersect(&reduced, &recognized);
            self.drop_state(recognized);
            let mut narrowed = match narrowed {
                Ok(narrowed) => narrowed,
                Err(stop) => {
                    self.release_resolution(resolution);
                    self.stop(stop);
                    return self.abandon(reduced);
                }
            };
            narrowed.drop_unconfirmed();
            if narrowed == reduced {
                self.drop_state(narrowed);
                return self.settle_final(reduced, resolution);
            }
            self.release_resolution(resolution);
            self.drop_state(reduced);
            reduced = narrowed;
        }
        self.abandon(reduced);
    }

    fn enqueue_roots(&mut self, state: &StructureState) {
        for target in state.targets() {
            if target >= self.start_rva && target < self.end_rva {
                self.structural_roots = true;
                self.enqueue(target);
            }
        }
    }

    /// Resolution with the structures of `current`, and the structures
    /// recognized from its kept set.
    fn recognize_round(
        &mut self,
        current: &StructureState,
        decoder: &mut Decoder<'_>,
    ) -> Result<(StructureState, Resolution), CfgStop> {
        let structure = self.structure(current)?;
        let resolution = self.resolve_kept(&structure);
        self.release_structure(structure);
        let resolution = resolution?;
        match self.recognize_state(&resolution, current, decoder) {
            Ok(state) => Ok((state, resolution)),
            Err(stop) => {
                self.release_resolution(resolution);
                Err(stop)
            }
        }
    }

    /// Every enabled family, recognized from the kept set of `resolution`.
    fn recognize_state(
        &mut self,
        resolution: &Resolution,
        current: &StructureState,
        decoder: &mut Decoder<'_>,
    ) -> Result<StructureState, CfgStop> {
        let tables = if self.options.include_jump_tables {
            self.recognize_tables(resolution, current, decoder)?
        } else {
            TableSet::default()
        };
        let frames = if self.options.include_exceptions {
            match self.recognize_frames(resolution, &current.frames) {
                Ok(frames) => frames,
                Err(stop) => {
                    self.drop_table_set(tables);
                    return Err(stop);
                }
            }
        } else {
            FrameSet::default()
        };
        let mut state = StructureState { tables, frames };
        if let Err(stop) = self.structure_conflicts(&mut state) {
            self.drop_state(state);
            return Err(stop);
        }
        Ok(state)
    }

    pub(super) fn structure(&mut self, state: &StructureState) -> Result<Structure, CfgStop> {
        let mut structure = Structure::empty();
        let filled = self.fill_structure(state, &mut structure);
        structure.bytes = (structure.successors.capacity() * size_of::<(u32, u32)>()
            + structure.ranges.capacity() * size_of::<(u32, u32, u32)>())
            as u64;
        if let Err(stop) = filled {
            self.release_structure(structure);
            return Err(stop);
        }
        structure.successors.sort_unstable();
        structure.ranges.sort_unstable();
        Ok(structure)
    }

    fn fill_structure(
        &mut self,
        state: &StructureState,
        structure: &mut Structure,
    ) -> Result<(), CfgStop> {
        let set = &state.tables;
        for record in set.active() {
            for &target in set.targets(record) {
                push_accounted(
                    &mut structure.successors,
                    (record.site, target),
                    self.budget,
                    &mut self.temp_bytes,
                )?;
            }
            for (start, end, _) in record.ranges().into_iter().flatten() {
                push_accounted(
                    &mut structure.ranges,
                    (start, end, record.site),
                    self.budget,
                    &mut self.temp_bytes,
                )?;
            }
        }
        let frames = &state.frames;
        for record in frames.active() {
            for &target in frames.targets(record) {
                push_accounted(
                    &mut structure.successors,
                    (record.link, target),
                    self.budget,
                    &mut self.temp_bytes,
                )?;
            }
            if let Some(successor) = record.continuation() {
                push_accounted(
                    &mut structure.successors,
                    successor,
                    self.budget,
                    &mut self.temp_bytes,
                )?;
            }
            // An `on` table is data of the resolution, with the opening as
            // the site whose dependency decides an intersecting instruction.
            if let Some((start, end)) = record.table_range() {
                push_accounted(
                    &mut structure.ranges,
                    (start, end, record.site),
                    self.budget,
                    &mut self.temp_bytes,
                )?;
            }
        }
        Ok(())
    }

    pub(super) fn release_structure(&mut self, structure: Structure) {
        let bytes = structure.bytes;
        drop(structure);
        self.temp_release(bytes);
    }

    pub(super) fn release_resolution(&mut self, resolution: Resolution) {
        let bytes = resolution.bytes;
        drop(resolution);
        self.temp_release(bytes);
    }

    pub(super) fn drop_state(&mut self, state: StructureState) {
        let bytes = state.bytes();
        drop(state);
        self.temp_release(bytes);
    }

    /// Records of `left` equal in `right`. The memory is charged before the
    /// vectors are built, from the size of `left`.
    fn intersect(
        &mut self,
        left: &StructureState,
        right: &StructureState,
    ) -> Result<StructureState, CfgStop> {
        let tables = self.intersect_tables(&left.tables, &right.tables)?;
        match self.intersect_frames(&left.frames, &right.frames) {
            Ok(frames) => Ok(StructureState { tables, frames }),
            Err(stop) => {
                self.drop_table_set(tables);
                Err(stop)
            }
        }
    }

    /// Finish work and bytes for the structures of `state`, kept aside like
    /// the per-instruction finish reserve.
    fn set_structure_reserve(&mut self, state: &StructureState) -> Result<(), CfgStop> {
        let mut work = 0u64;
        let mut temp = 0u64;
        for record in state.tables.active() {
            let targets = u64::from(record.count);
            work = work
                .saturating_add(FINISH_WORK_PER_TABLE)
                .saturating_add(EDGE_WORK.saturating_mul(targets));
            temp = temp
                .saturating_add(FINISH_TEMP_PER_TABLE)
                .saturating_add(FINISH_TEMP_PER_TABLE_TARGET.saturating_mul(targets));
        }
        for record in state.frames.active() {
            let targets = u64::from(record.count) + 1;
            work = work
                .saturating_add(FINISH_WORK_PER_FRAME)
                .saturating_add(EDGE_WORK.saturating_mul(targets));
            temp = temp
                .saturating_add(FINISH_TEMP_PER_FRAME)
                .saturating_add(FINISH_TEMP_PER_FRAME_TARGET.saturating_mul(targets))
                .saturating_add(8 * u64::from(record.entry_count));
        }
        self.budget.set_finish_reserve(
            self.finish_work.saturating_add(work),
            self.finish_temp.saturating_add(temp),
        )?;
        self.structure_finish = (work, temp);
        Ok(())
    }

    /// Resolution over the whole explored set, with the structural successors
    /// and data ranges of one state. Nothing is removed from the explored set.
    pub(super) fn resolve_kept(&mut self, structure: &Structure) -> Result<Resolution, CfgStop> {
        let count = self.decoded.len();
        // Keys, records, kept and excluded flags, probe, cover and stack.
        let per_candidate = 4 + size_of::<Decoded>() as u64 + 2 + 1 + 4 + 4;
        let bytes = (count as u64)
            .saturating_mul(per_candidate)
            .saturating_add(structure.ranges.len() as u64);
        self.temp_reserve(bytes)?;
        let keys: Vec<u32> = self.decoded.keys().copied().collect();
        let records: Vec<Decoded> = self.decoded.values().copied().collect();
        let mut resolution = Resolution {
            kept: vec![false; count],
            excluded: vec![false; count],
            keys,
            records,
            bytes,
        };
        if let Err(stop) = self.settle(&mut resolution, structure) {
            self.release_resolution(resolution);
            return Err(stop);
        }
        Ok(resolution)
    }

    #[allow(clippy::needless_range_loop)]
    fn settle(
        &mut self,
        resolution: &mut Resolution,
        structure: &Structure,
    ) -> Result<(), CfgStop> {
        let count = resolution.keys.len();
        let graph = CandidateGraph {
            keys: &resolution.keys,
            records: &resolution.records,
            end_rva: self.end_rva,
            start: resolution.keys.binary_search(&self.start_rva).ok(),
            structural: &structure.successors,
        };
        let excluded = &mut resolution.excluded;
        let reach = &mut resolution.kept;
        let mut probe = vec![false; count];
        let mut cover = vec![0u32; count];
        let mut dropped_ranges = vec![false; structure.ranges.len()];
        let mut stack: Vec<u32> = Vec::with_capacity(count);
        let mut repairs = 0u32;
        // Each pass visits every candidate, structural edge and range.
        let pass = (count as u64)
            .saturating_add(structure.successors.len() as u64)
            .saturating_add(structure.ranges.len() as u64)
            .saturating_mul(RESOLVE_WORK);
        loop {
            self.budget.charge_reserved_work(pass)?;
            graph.reach(excluded, reach, &mut stack);
            let mut max_end = 0u32;
            let mut coverer = 0usize;
            let mut conflict = None;
            for index in 0..count {
                if !reach[index] {
                    continue;
                }
                if graph.keys[index] < max_end {
                    conflict = Some((coverer, index));
                    break;
                }
                let end = graph.records[index].end(graph.keys[index]);
                if end > max_end {
                    max_end = end;
                    coverer = index;
                }
            }
            if let Some((lower, higher)) = conflict {
                self.budget.charge_reserved_work(pass)?;
                excluded[higher] = true;
                graph.reach(excluded, &mut probe, &mut stack);
                if !probe[lower] {
                    excluded[higher] = false;
                    excluded[lower] = true;
                }
                continue;
            }
            // A kept instruction that intersects a data range loses unless
            // the structure's site is reachable only through it, as for
            // overlapping instructions. Then the range is dropped for this
            // resolution.
            let mut range_conflict = None;
            for (range, &(start, end, site)) in structure.ranges.iter().enumerate() {
                if dropped_ranges[range] {
                    continue;
                }
                let first = graph
                    .keys
                    .partition_point(|&key| key < start.saturating_sub(MAX_INSTRUCTION_BYTES))
                    .saturating_sub(1);
                let hit = (first..count)
                    .take_while(|&index| graph.keys[index] < end)
                    .find(|&index| {
                        reach[index] && graph.records[index].end(graph.keys[index]) > start
                    });
                if let Some(index) = hit {
                    range_conflict = Some((range, index, site));
                    break;
                }
            }
            if let Some((range, index, site)) = range_conflict {
                self.budget.charge_reserved_work(pass)?;
                excluded[index] = true;
                graph.reach(excluded, &mut probe, &mut stack);
                let site_kept = graph
                    .keys
                    .binary_search(&site)
                    .is_ok_and(|site| probe[site]);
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
                    running = running.max(graph.records[index].end(graph.keys[index]));
                }
            }
            let mut repaired = false;
            for index in (0..count).filter(|&index| reach[index]) {
                for successor in graph.successors(index) {
                    if let Ok(next) = graph.keys.binary_search(&successor)
                        && excluded[next]
                        && cover[next] <= graph.keys[next]
                        && !inside_range(structure, &dropped_ranges, graph.keys[next])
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

    /// Removes unreachable candidates and records rejected ones, as the
    /// resolution without structures does.
    pub(super) fn apply_resolution(&mut self, resolution: Resolution) -> Result<(), CfgStop> {
        let rejected = resolution
            .excluded
            .iter()
            .zip(&resolution.kept)
            .filter(|&(&excluded, _)| excluded)
            .count() as u64;
        let result = self.temp_reserve(rejected.saturating_mul(REJECTED_BYTES));
        if result.is_ok() {
            for index in 0..resolution.keys.len() {
                if resolution.excluded[index] {
                    self.rejected.insert(resolution.keys[index]);
                }
                if !resolution.kept[index] {
                    self.decoded.remove(&resolution.keys[index]);
                }
            }
            self.metrics.overlap_conflicts = u32::try_from(rejected).unwrap_or(u32::MAX);
        }
        self.release_resolution(resolution);
        result
    }
}

fn inside_range(structure: &Structure, dropped: &[bool], rva: u32) -> bool {
    structure
        .ranges
        .iter()
        .zip(dropped)
        .any(|(&(start, end, _), &dropped)| !dropped && start <= rva && rva < end)
}
