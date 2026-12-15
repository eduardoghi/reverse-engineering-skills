//! Jump tables of Pascal `case` statements.
//!
//! Tables are recognized from the kept instruction set of a recovery round and
//! recomputed from scratch in every round. A table only exists while its site,
//! its bound chain and its bytes are consistent with the kept set, so a
//! structure whose evidence disappears contributes no successor and no
//! `DataRange` to the next round.

use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

use iced_x86::{Code, ConditionCode, FlowControl, Mnemonic};

use super::*;
use crate::symbols::{Relocations, TableState as RelocationState};
use crate::x86::{CodeSize, Instruction, MemorySize, OperandKind, Register};
use crate::{AddressRegion, Budget, ImageId, PeView, Rva};

/// Address and index of a `jmp [index*4+disp32]` without a base register.
#[derive(Clone, Copy, Debug)]
pub(super) struct TableForm {
    index: Register,
    disp: u32,
}

impl TableForm {
    pub fn new(index: Register, disp: u32) -> Self {
        Self { index, disp }
    }

    pub fn index(self) -> Register {
        self.index
    }

    pub fn disp(self) -> u32 {
        self.disp
    }
}

pub(super) fn table_form(instruction: &Instruction) -> Option<TableForm> {
    if instruction.code != Code::Jmp_rm32 {
        return None;
    }
    let [operand] = instruction.operands() else {
        return None;
    };
    let OperandKind::Memory(memory) = operand.kind else {
        return None;
    };
    let shape = memory.base == Register::None
        && memory.index.is_gpr32()
        && memory.index != Register::ESP
        && memory.scale == 4
        && memory.address_size == CodeSize::Code32
        && memory.segment_prefix == Register::None;
    shape.then_some(TableForm {
        index: memory.index,
        disp: memory.displacement,
    })
}

/// HIGHLOW relocations of one image, sorted. Built once per session and image.
pub(crate) struct RelocationIndex {
    image_id: ImageId,
    state: RelocationState,
    targets: Vec<u32>,
}

impl RelocationIndex {
    /// Upper bound of the index memory, from the directory size. Each HIGHLOW
    /// entry takes two directory bytes and four index bytes.
    pub(crate) fn reserve_bound(image: &PeView<'_>) -> u64 {
        let size = image
            .directory(object::pe::IMAGE_DIRECTORY_ENTRY_BASERELOC)
            .ok()
            .flatten()
            .map_or(0, |directory| {
                // A declared size past the file bytes is damage, not data.
                let available = image.tail(directory.rva).map_or(0, |tail| tail.len());
                u64::from(directory.size).min(available as u64)
            });
        size.saturating_mul(2)
    }

    pub(crate) fn build(image: &PeView<'_>, budget: &mut Budget) -> crate::Result<Self> {
        let bound = Self::reserve_bound(image) / 4;
        // Exact capacity, so the index never grows past its reservation.
        let mut targets = Vec::with_capacity(bound as usize);
        let status = Relocations::scan_highlow(image, budget, |_, rva| {
            if (targets.len() as u64) < bound {
                targets.push(rva.0);
            }
            Ok(())
        })?;
        targets.sort_unstable();
        targets.dedup();
        targets.shrink_to_fit();
        Ok(Self {
            image_id: image.id(),
            state: status.state(),
            targets,
        })
    }

    pub(crate) fn image_id(&self) -> ImageId {
        self.image_id
    }

    pub(crate) fn bytes(&self) -> u64 {
        self.targets.capacity() as u64 * 4
    }

    fn relocated(&self, rva: u32) -> bool {
        self.targets.binary_search(&rva).is_ok()
    }
}

/// One recognized `jmp [index*4+disp32]` site in a round.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) struct TableRecord {
    pub site: u32,
    /// Why the site is not a table. Rejected records add no successor.
    pub reason: Option<UnresolvedReason>,
    pub table_rva: u32,
    pub index_rva: u32,
    pub bound: u32,
    pub entries: u32,
    pub default_rva: u32,
    /// First instruction of the bound chain.
    pub chain_rva: u32,
    /// Distinct targets, `targets[first..first + count]`.
    pub first: u32,
    pub count: u32,
    /// Every target inside the span is a kept instruction start.
    pub confirmed: bool,
}

impl TableRecord {
    fn rejected(site: u32, reason: UnresolvedReason) -> Self {
        Self {
            site,
            reason: Some(reason),
            table_rva: 0,
            index_rva: 0,
            bound: 0,
            entries: 0,
            default_rva: 0,
            chain_rva: 0,
            first: 0,
            count: 0,
            confirmed: false,
        }
    }

    /// Rejects a recognized table. The descriptor is kept, so a table
    /// rejected for overlapping an instruction its site depends on is
    /// recognized as the same rejected record in the next round.
    fn reject(&mut self, reason: UnresolvedReason) {
        self.reason = Some(reason);
        self.count = 0;
        self.confirmed = false;
    }

    fn ranges(&self) -> [Option<(u32, u32, DataKind)>; 2] {
        if self.reason.is_some() {
            return [None, None];
        }
        let address = Some((
            self.table_rva,
            self.table_rva
                .saturating_add(self.entries.saturating_mul(4)),
            DataKind::AddressTable,
        ));
        let index = (self.index_rva != 0).then(|| {
            (
                self.index_rva,
                self.index_rva.saturating_add(self.bound),
                DataKind::IndexTable,
            )
        });
        [address, index]
    }
}

/// Structural state of a round. Two states are equal when every record
/// (site, reason, descriptor, targets and confirmation) is equal.
#[derive(Debug, Default)]
pub(super) struct TableSet {
    pub records: Vec<TableRecord>,
    pub targets: Vec<u32>,
    /// Temporary bytes charged for the two vectors.
    bytes: u64,
}

impl PartialEq for TableSet {
    fn eq(&self, other: &Self) -> bool {
        self.records.len() == other.records.len()
            && self
                .records
                .iter()
                .zip(&other.records)
                .all(|(left, right)| {
                    same_record(left, right) && self.targets(left) == other.targets(right)
                })
    }
}

impl Eq for TableSet {}

/// Records are compared without their offset into the target vector.
fn same_record(left: &TableRecord, right: &TableRecord) -> bool {
    TableRecord { first: 0, ..*left } == TableRecord { first: 0, ..*right }
}

impl TableSet {
    pub fn targets(&self, record: &TableRecord) -> &[u32] {
        let first = record.first as usize;
        self.targets
            .get(first..first + record.count as usize)
            .unwrap_or(&[])
    }

    pub fn record(&self, site: u32) -> Option<&TableRecord> {
        self.records
            .binary_search_by_key(&site, |record| record.site)
            .ok()
            .map(|index| &self.records[index])
    }

    pub fn active(&self) -> impl Iterator<Item = &TableRecord> {
        self.records.iter().filter(|record| record.reason.is_none())
    }

    fn summary(&self) -> u64 {
        let mut hasher = DefaultHasher::new();
        for record in &self.records {
            TableRecord {
                first: 0,
                ..*record
            }
            .hash(&mut hasher);
            self.targets(record).hash(&mut hasher);
        }
        hasher.finish()
    }

    /// Appends the records present and equal in both states.
    fn intersect_into(&self, other: &Self, result: &mut Self) {
        for record in &self.records {
            if let Some(peer) = other.record(record.site)
                && same_record(record, peer)
                && self.targets(record) == other.targets(peer)
            {
                let first = result.targets.len() as u32;
                result.targets.extend_from_slice(self.targets(record));
                result.records.push(TableRecord { first, ..*record });
            }
        }
    }

    /// Rejects active tables whose targets are not all kept. Returns whether
    /// any record changed.
    fn reject_unconfirmed(&mut self) -> bool {
        let mut changed = false;
        for record in &mut self.records {
            if record.reason.is_none() && !record.confirmed {
                record.reject(UnresolvedReason::JumpTableTargetInvalid);
                changed = true;
            }
        }
        changed
    }

    /// Removes active tables that are not confirmed. Used by the reduction,
    /// which may only lose records.
    fn drop_unconfirmed(&mut self) {
        self.records
            .retain(|record| record.reason.is_some() || record.confirmed);
    }

    fn data_bytes(&self) -> u64 {
        self.records.capacity() as u64 * size_of::<TableRecord>() as u64
            + self.targets.capacity() as u64 * 4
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
const MAX_INSTRUCTION_BYTES: u32 = 15;

impl Resolution {
    /// The kept instruction that starts at the closest address below
    /// `index`, searched only where it could still end at that address.
    fn previous_kept(&self, index: usize) -> Option<usize> {
        let floor = self.keys[index].saturating_sub(MAX_INSTRUCTION_BYTES);
        (0..index)
            .rev()
            .take_while(|&candidate| self.keys[candidate] >= floor)
            .find(|&candidate| self.kept[candidate])
    }

    /// The kept instruction whose bytes contain `rva`.
    fn covering(&self, rva: u32) -> Option<usize> {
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

/// Bound proven for one site.
struct Bound {
    /// Selector values `0..count` reach the jump.
    count: u64,
    default_rva: u32,
    /// Index table address and the RVA of its displacement field.
    index: Option<(u32, u32)>,
    /// First instruction of the chain (the comparison or the mask).
    chain_start: u32,
}

enum Phase {
    /// Walking back from the jump to the conditional branch.
    BeforeBranch,
    /// Between the conditional branch and its comparison.
    AfterBranch { inclusive: bool, default_rva: u32 },
}

impl Builder<'_, '_, '_> {
    /// Recovery rounds. Each round explores, resolves with the structures of
    /// the previous round and recognizes structures again from the kept set.
    /// It converges when the recognized state equals the state used for the
    /// resolution and every table in it is confirmed. A repeated state or the
    /// round limit starts the monotonic reduction. The kept set of the final
    /// state is applied once, at the end.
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
        let mut current = TableSet::default();
        let mut rounds = 0u32;
        loop {
            rounds += 1;
            self.metrics.recovery_rounds = rounds;
            self.enqueue_roots(&current);
            self.decode(decoder, kind);
            if self.stop.is_some() {
                return self.abandon(current);
            }
            // Without a table-form candidate nothing can be recognized, and
            // the explored set is still the closure of the entry alone.
            if !self.structural_roots
                && !self.decoded.values().any(|record| record.table().is_some())
            {
                return;
            }
            let (mut next, resolution) = match self.recognize_round(&current, decoder) {
                Ok(round) => round,
                Err(stop) => {
                    self.stop(stop);
                    return self.abandon(current);
                }
            };
            let compared = current.records.len().max(next.records.len()) as u64;
            if let Err(stop) = self
                .budget
                .charge_reserved_work(compared.saturating_mul(STATE_COMPARE_WORK))
            {
                self.stop(stop);
                self.release_resolution(resolution);
                self.drop_table_set(next);
                return self.abandon(current);
            }
            // Rejecting an unconfirmed table changes the state, so it is not
            // a fixed point.
            if next == current && !next.reject_unconfirmed() {
                self.drop_table_set(next);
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
            self.drop_table_set(current);
            self.set_table_reserve(&next);
            current = next;
        }
    }

    /// Ends recovery without structures after a quota stop. The final
    /// resolution in `finish` keeps only what the entry reaches without them.
    fn abandon(&mut self, current: TableSet) {
        if current.active().next().is_some() {
            self.unsettled = true;
        }
        self.drop_table_set(current);
        self.set_table_reserve(&TableSet::default());
    }

    fn settle_final(&mut self, tables: TableSet, resolution: Resolution) {
        match self.apply_resolution(resolution) {
            Ok(()) => {
                self.resolved = true;
                self.tables = tables;
            }
            Err(stop) => {
                self.stop(stop);
                self.abandon(tables);
            }
        }
    }

    /// Monotonic reduction. `R` starts as the records equal in the last two
    /// states and only loses records, so it ends in at most `|R| + 1` steps.
    /// If it does not settle, no structure is kept.
    fn reduce(&mut self, previous: TableSet, next: TableSet, decoder: &mut Decoder<'_>) {
        self.unsettled = true;
        let reduced = self.intersect(&previous, &next);
        self.drop_table_set(previous);
        self.drop_table_set(next);
        let mut reduced = match reduced {
            Ok(reduced) => reduced,
            Err(stop) => {
                self.stop(stop);
                return self.abandon(TableSet::default());
            }
        };
        reduced.drop_unconfirmed();
        for _ in 0..=reduced.records.len() {
            self.set_table_reserve(&reduced);
            let (recognized, resolution) = match self.recognize_round(&reduced, decoder) {
                Ok(round) => round,
                Err(stop) => {
                    self.stop(stop);
                    return self.abandon(reduced);
                }
            };
            let narrowed = self.intersect(&reduced, &recognized);
            self.drop_table_set(recognized);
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
                self.drop_table_set(narrowed);
                return self.settle_final(reduced, resolution);
            }
            self.release_resolution(resolution);
            self.drop_table_set(reduced);
            reduced = narrowed;
        }
        self.abandon(reduced);
    }

    fn enqueue_roots(&mut self, set: &TableSet) {
        for record in set.active() {
            for &target in set.targets(record) {
                if target >= self.start_rva && target < self.end_rva {
                    self.structural_roots = true;
                    self.enqueue(target);
                }
            }
        }
    }

    /// Resolution with the structures of `current`, and the structures
    /// recognized from its kept set.
    fn recognize_round(
        &mut self,
        current: &TableSet,
        decoder: &mut Decoder<'_>,
    ) -> Result<(TableSet, Resolution), CfgStop> {
        let structure = self.structure(current)?;
        let resolution = self.resolve_kept(&structure);
        self.release_structure(structure);
        let resolution = resolution?;
        match self.recognize(&resolution, current, decoder) {
            Ok(recognized) => Ok((recognized, resolution)),
            Err(stop) => {
                self.release_resolution(resolution);
                Err(stop)
            }
        }
    }

    pub(super) fn structure(&mut self, set: &TableSet) -> Result<Structure, CfgStop> {
        let mut structure = Structure::empty();
        let filled = self.fill_structure(set, &mut structure);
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

    fn fill_structure(&mut self, set: &TableSet, structure: &mut Structure) -> Result<(), CfgStop> {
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

    pub(super) fn drop_table_set(&mut self, set: TableSet) {
        let bytes = set.bytes;
        drop(set);
        self.temp_release(bytes);
    }

    /// Records of `left` equal in `right`. The memory is charged before the
    /// vectors are built, from the size of `left`.
    fn intersect(&mut self, left: &TableSet, right: &TableSet) -> Result<TableSet, CfgStop> {
        let bytes = (left.records.len() * size_of::<TableRecord>() + left.targets.len() * 4) as u64;
        self.temp_reserve(bytes)?;
        let mut result = TableSet {
            records: Vec::with_capacity(left.records.len()),
            targets: Vec::with_capacity(left.targets.len()),
            bytes,
        };
        left.intersect_into(right, &mut result);
        Ok(result)
    }

    /// Finish work and bytes for the tables of `set`, kept aside like the
    /// per-instruction finish reserve.
    fn set_table_reserve(&mut self, set: &TableSet) {
        let mut work = 0u64;
        let mut temp = 0u64;
        for record in set.active() {
            let targets = u64::from(record.count);
            work = work
                .saturating_add(FINISH_WORK_PER_TABLE)
                .saturating_add(EDGE_WORK.saturating_mul(targets));
            temp = temp
                .saturating_add(FINISH_TEMP_PER_TABLE)
                .saturating_add(FINISH_TEMP_PER_TABLE_TARGET.saturating_mul(targets));
        }
        self.table_finish = (work, temp);
        self.budget.set_finish_reserve(
            self.finish_work.saturating_add(work),
            self.finish_temp.saturating_add(temp),
        );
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
            // A kept instruction that intersects a table loses unless the
            // table's site is reachable only through it, as for overlapping
            // instructions. Then the range is dropped for this resolution.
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

    /// Recognizes every kept table site against the kept set.
    fn recognize(
        &mut self,
        resolution: &Resolution,
        current: &TableSet,
        decoder: &mut Decoder<'_>,
    ) -> Result<TableSet, CfgStop> {
        let candidates = resolution.keys.len() as u64;
        self.budget
            .charge_reserved_work(candidates.saturating_mul(STRUCTURE_SCAN_WORK))?;
        let site_count = (0..resolution.keys.len())
            .filter(|&index| resolution.kept[index] && resolution.records[index].table().is_some())
            .count();
        let set = TableSet::default();
        if site_count == 0 {
            return Ok(set);
        }
        let sites_bytes = (site_count * size_of::<usize>()) as u64;
        self.temp_reserve(sites_bytes)?;
        let mut sites = Vec::with_capacity(site_count);
        sites.extend((0..resolution.keys.len()).filter(|&index| {
            resolution.kept[index] && resolution.records[index].table().is_some()
        }));
        let set = self.recognize_sites(resolution, current, decoder, &sites, set);
        drop(sites);
        self.temp_release(sites_bytes);
        set
    }

    fn recognize_sites(
        &mut self,
        resolution: &Resolution,
        current: &TableSet,
        decoder: &mut Decoder<'_>,
        sites: &[usize],
        mut set: TableSet,
    ) -> Result<TableSet, CfgStop> {
        let incoming = self.incoming(resolution, current)?;
        let relocations = match self.budget.take_relocations(self.image) {
            Ok(relocations) => relocations,
            Err(stop) => {
                self.temp_release(incoming.1);
                return Err(stop);
            }
        };
        let mut result = Ok(());
        for &index in sites {
            let site = resolution.keys[index];
            let first = set.targets.len();
            let outcome = self.read_site(
                resolution,
                index,
                &incoming.0,
                &relocations,
                decoder,
                &mut set.targets,
            );
            let record = match outcome {
                Ok(Ok(record)) => record,
                Ok(Err(reason)) => {
                    set.targets.truncate(first);
                    TableRecord::rejected(site, reason)
                }
                Err(stop) => {
                    result = Err(stop);
                    break;
                }
            };
            let first = first as u32;
            if let Err(stop) = push_accounted(
                &mut set.records,
                TableRecord { first, ..record },
                self.budget,
                &mut self.temp_bytes,
            ) {
                result = Err(stop);
                break;
            }
        }
        self.budget.return_relocations(relocations);
        self.temp_release(incoming.1);
        set.bytes = set.data_bytes();
        if let Err(stop) = result.and_then(|()| self.check_conflicts(resolution, current, &mut set))
        {
            self.drop_table_set(set);
            return Err(stop);
        }
        Ok(set)
    }

    /// Instructions that some kept instruction, structure or the entry
    /// reaches by a transfer, sorted. A bound chain must not contain them.
    fn incoming(
        &mut self,
        resolution: &Resolution,
        current: &TableSet,
    ) -> Result<(Vec<u32>, u64), CfgStop> {
        let mut targets = Vec::new();
        let mut bytes = 0u64;
        let mut push = |builder: &mut Self, target: u32| {
            push_accounted(&mut targets, target, builder.budget, &mut bytes)
        };
        let mut result = push(self, self.start_rva);
        for index in 0..resolution.keys.len() {
            if result.is_err() {
                break;
            }
            if resolution.kept[index]
                && let Some(target) = resolution.records[index].followed_branch()
            {
                result = push(self, target);
            }
        }
        for record in current.active() {
            for &target in current.targets(record) {
                if result.is_ok() {
                    result = push(self, target);
                }
            }
        }
        if let Err(stop) = result {
            drop(targets);
            self.budget.release_temp(bytes);
            return Err(stop);
        }
        self.temp_bytes = self.temp_bytes.saturating_add(bytes);
        targets.sort_unstable();
        targets.dedup();
        Ok((targets, bytes))
    }

    fn redecode(
        &mut self,
        decoder: &mut Decoder<'_>,
        pc: u32,
    ) -> Result<Option<Instruction>, CfgStop> {
        self.budget.ensure_decode_budget(WorkKind::Construction)?;
        let before = self.budget.parent_used_work();
        let decoded = decoder.decode(
            Va(self.image.image_base().0 + u64::from(pc)),
            self.budget.parent_mut(),
        );
        self.budget
            .observe_decoder_work(before, WorkKind::Construction)?;
        match decoded {
            Ok(instruction) => Ok(Some(instruction)),
            Err(DecodeError::Budget(error)) => Err(CfgStop::Resource(parent_resource(&error))),
            Err(_) => Ok(None),
        }
    }

    /// The bound chain and the table bytes of one site. Distinct targets are
    /// appended to `out`. The outer error is a quota stop, the inner one the
    /// reason the site is not a table, after which the caller truncates `out`.
    fn read_site(
        &mut self,
        resolution: &Resolution,
        index: usize,
        incoming: &[u32],
        relocations: &RelocationIndex,
        decoder: &mut Decoder<'_>,
        out: &mut Vec<u32>,
    ) -> Result<Result<TableRecord, UnresolvedReason>, CfgStop> {
        let site = resolution.keys[index];
        let Some(form) = resolution.records[index].table() else {
            return Ok(Err(UnresolvedReason::JumpTableNoBound));
        };
        let bound = match self.bound_chain(resolution, index, form, incoming, decoder)? {
            Ok(bound) => bound,
            Err(reason) => return Ok(Err(reason)),
        };
        if bound.count == 0 {
            return Ok(Err(UnresolvedReason::JumpTableAmbiguousBound));
        }
        if bound.count > u64::from(MAX_TABLE_ENTRIES) {
            return Ok(Err(UnresolvedReason::JumpTableTooLarge));
        }
        let bound_count = bound.count as u32;
        let site_end = resolution.records[index].end(site);
        let site_section = self.image.section_at(Rva(site)).map(|section| section.rva);
        let check_relocation = match relocations.state {
            RelocationState::Absent => false,
            RelocationState::Complete => true,
            RelocationState::Partial | RelocationState::Invalid => {
                return Ok(Err(UnresolvedReason::JumpTableUnrelocated));
            }
        };
        if check_relocation && !relocations.relocated(site_end.saturating_sub(4)) {
            return Ok(Err(UnresolvedReason::JumpTableUnrelocated));
        }
        // Slots that some selector value reaches. Every slot of a direct table
        // is reached. Behind an index table, a slot no index byte names is
        // still part of the table, but it is not a successor.
        let mut referenced = [u64::MAX; 4];
        let entries = if let Some((index_va, field)) = bound.index {
            let work = u64::from(bound_count).div_ceil(INDEX_BYTES_PER_WORK);
            self.budget.charge_reserved_work(work)?;
            if check_relocation && !relocations.relocated(field) {
                return Ok(Err(UnresolvedReason::JumpTableUnrelocated));
            }
            let Some(index_rva) = self.data_rva(index_va) else {
                return Ok(Err(UnresolvedReason::JumpTableUnbacked));
            };
            let bytes = match table_bytes(self.image, index_rva, bound_count, site_section) {
                Ok(bytes) => bytes,
                Err(reason) => return Ok(Err(reason)),
            };
            referenced = [0; 4];
            for &byte in bytes {
                referenced[usize::from(byte / 64)] |= 1 << (byte % 64);
            }
            u32::from(bytes.iter().copied().max().unwrap_or(0)) + 1
        } else {
            bound_count
        };
        self.budget
            .charge_reserved_work(u64::from(entries).saturating_mul(TABLE_ENTRY_WORK))?;
        let Some(table_rva) = self.data_rva(form.disp) else {
            return Ok(Err(UnresolvedReason::JumpTableUnbacked));
        };
        let Some(size) = entries.checked_mul(4) else {
            return Ok(Err(UnresolvedReason::JumpTableTooLarge));
        };
        let bytes = match table_bytes(self.image, table_rva, size, site_section) {
            Ok(bytes) => bytes,
            Err(reason) => return Ok(Err(reason)),
        };
        let first = out.len();
        for (entry, chunk) in bytes.as_chunks::<4>().0.iter().enumerate() {
            if check_relocation && !relocations.relocated(table_rva + entry as u32 * 4) {
                return Ok(Err(UnresolvedReason::JumpTableUnrelocated));
            }
            if entry < 256 && referenced[entry / 64] & (1 << (entry % 64)) == 0 {
                continue;
            }
            let va = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
            let va = Va(u64::from(va));
            let Some(rva) = self.image.va_to_rva(va) else {
                return Ok(Err(UnresolvedReason::JumpTableTargetInvalid));
            };
            if !matches!(self.image.code_class(va), crate::CodeClass::Code) {
                return Ok(Err(UnresolvedReason::JumpTableTargetInvalid));
            }
            push_accounted(out, rva.0, self.budget, &mut self.temp_bytes)?;
        }
        out[first..].sort_unstable();
        let mut write = first;
        for read in first..out.len() {
            if write == first || out[read] != out[write - 1] {
                out[write] = out[read];
                write += 1;
            }
        }
        out.truncate(write);
        let index_rva = match bound.index {
            Some((index_va, _)) => self.data_rva(index_va).unwrap_or(0),
            None => 0,
        };
        Ok(Ok(TableRecord {
            site,
            reason: None,
            table_rva,
            index_rva,
            bound: bound_count,
            entries,
            default_rva: bound.default_rva,
            chain_rva: bound.chain_start,
            first: 0,
            count: (write - first) as u32,
            confirmed: false,
        }))
    }

    fn data_rva(&self, va: u32) -> Option<u32> {
        self.image.va_to_rva(Va(u64::from(va))).map(|rva| rva.0)
    }

    /// Walks back from the jump over kept instructions linked by fallthrough
    /// and proves that every path to it passes the bound check. No instruction
    /// of the chain after the comparison may be reached by another transfer.
    fn bound_chain(
        &mut self,
        resolution: &Resolution,
        site_index: usize,
        form: TableForm,
        incoming: &[u32],
        decoder: &mut Decoder<'_>,
    ) -> Result<Result<Bound, UnresolvedReason>, CfgStop> {
        let mut needed = form.index;
        // Narrow register that a zero extension widened into `needed`.
        let mut narrow: Option<Register> = None;
        let mut index_table: Option<(u32, u32)> = None;
        let mut low_byte_load = false;
        let mut phase = Phase::BeforeBranch;
        let mut current = site_index;
        // The chain counts the jump itself.
        for step in 1..MAX_BOUND_CHAIN {
            let current_rva = resolution.keys[current];
            let Some(previous) = resolution.previous_kept(current) else {
                return Ok(Err(UnresolvedReason::JumpTableNoBound));
            };
            let previous_rva = resolution.keys[previous];
            let record = resolution.records[previous];
            if record.end(previous_rva) != current_rva || !record.falls_through() {
                return Ok(Err(UnresolvedReason::JumpTableNoBound));
            }
            // Before the branch, a stop is ambiguous only when the rest of
            // the chain shows bound evidence for the selector.
            let remaining = MAX_BOUND_CHAIN - step;
            let before_branch = matches!(phase, Phase::BeforeBranch);
            if incoming.binary_search(&current_rva).is_ok() {
                return self.stopped(
                    before_branch,
                    resolution,
                    previous,
                    needed,
                    remaining,
                    decoder,
                );
            }
            let Some(instruction) = self.redecode(decoder, previous_rva)? else {
                return Ok(Err(UnresolvedReason::JumpTableNoBound));
            };
            current = previous;
            match phase {
                Phase::BeforeBranch => {
                    if instruction.flow == FlowControl::ConditionalBranch {
                        let inclusive = match instruction.condition {
                            ConditionCode::a => true,
                            ConditionCode::ae => false,
                            _ => return Ok(Err(UnresolvedReason::JumpTableAmbiguousBound)),
                        };
                        let Some(default_rva) = record.target else {
                            return Ok(Err(UnresolvedReason::JumpTableAmbiguousBound));
                        };
                        phase = Phase::AfterBranch {
                            inclusive,
                            default_rva,
                        };
                        continue;
                    }
                    if instruction.flow != FlowControl::Next {
                        return self
                            .stopped(true, resolution, previous, needed, remaining, decoder);
                    }
                    if !writes_selector(&instruction, needed, narrow) {
                        continue;
                    }
                    match transfer(&instruction, needed) {
                        // A narrow selector is tracked through one widening
                        // of one register only.
                        Transfer::Copy(_) | Transfer::Widen(_) if narrow.is_some() => {
                            return self
                                .stopped(true, resolution, previous, needed, remaining, decoder);
                        }
                        Transfer::Copy(source) => needed = source,
                        Transfer::Widen(source) => {
                            narrow = Some(source);
                            needed = source.full_register32();
                        }
                        Transfer::IndexLoad {
                            source,
                            table,
                            low_byte,
                        } => {
                            if index_table.is_some() {
                                return self.stopped(
                                    true, resolution, previous, needed, remaining, decoder,
                                );
                            }
                            index_table = Some((table, current_rva.saturating_sub(4)));
                            low_byte_load = low_byte;
                            narrow = None;
                            needed = source;
                        }
                        Transfer::Mask(mask) => {
                            if index_table.is_some() || narrow.is_some() {
                                return Ok(Err(UnresolvedReason::JumpTableAmbiguousBound));
                            }
                            return Ok(Ok(Bound {
                                count: u64::from(mask) + 1,
                                default_rva: 0,
                                index: None,
                                chain_start: previous_rva,
                            }));
                        }
                        Transfer::Other => {
                            return self
                                .stopped(true, resolution, previous, needed, remaining, decoder);
                        }
                    }
                }
                Phase::AfterBranch {
                    inclusive,
                    default_rva,
                } => {
                    if instruction.mnemonic == Mnemonic::Cmp {
                        let operands = instruction.operands();
                        let (
                            Some(OperandKind::Register(compared)),
                            Some(OperandKind::Immediate { value, .. }),
                        ) = (
                            operands.first().map(|operand| operand.kind),
                            operands.get(1).map(|operand| operand.kind),
                        )
                        else {
                            return Ok(Err(UnresolvedReason::JumpTableAmbiguousBound));
                        };
                        if compared.full_register32() != needed.full_register32() {
                            return Ok(Err(UnresolvedReason::JumpTableAmbiguousBound));
                        }
                        // A comparison of part of the register bounds only that
                        // part, unless the jump uses its zero extension.
                        if !compared.is_gpr32() && narrow != Some(compared) {
                            return Ok(Err(UnresolvedReason::JumpTableAmbiguousBound));
                        }
                        let value = mask_to_width(value, compared);
                        let mut count = if inclusive {
                            u64::from(value) + 1
                        } else {
                            u64::from(value)
                        };
                        if let Some(source) = narrow {
                            count = count.min(1u64 << (source.size() * 8));
                        }
                        if low_byte_load && count > 256 {
                            return Ok(Err(UnresolvedReason::JumpTableAmbiguousBound));
                        }
                        return Ok(Ok(Bound {
                            count,
                            default_rva,
                            index: index_table,
                            chain_start: previous_rva,
                        }));
                    }
                    if instruction.flow != FlowControl::Next
                        || instruction.access.modified_flags() != 0
                        || writes_selector(&instruction, needed, narrow)
                    {
                        return Ok(Err(UnresolvedReason::JumpTableAmbiguousBound));
                    }
                }
            }
        }
        Ok(Err(UnresolvedReason::JumpTableNoBound))
    }

    /// The reason of a chain that stopped at `from` without a bound. After
    /// the bounding branch, or when the rest of the fallthrough chain holds
    /// bound evidence for `selector`, the bound is ambiguous. Otherwise the
    /// site has no bound.
    fn stopped(
        &mut self,
        before_branch: bool,
        resolution: &Resolution,
        from: usize,
        selector: Register,
        steps: u32,
        decoder: &mut Decoder<'_>,
    ) -> Result<Result<Bound, UnresolvedReason>, CfgStop> {
        let evidence =
            !before_branch || self.bound_evidence(resolution, from, selector, steps, decoder)?;
        Ok(Err(if evidence {
            UnresolvedReason::JumpTableAmbiguousBound
        } else {
            UnresolvedReason::JumpTableNoBound
        }))
    }

    /// Whether the fallthrough chain from `from` back, for at most `steps`
    /// kept instructions, holds evidence of a bound for `selector`, which is
    /// a conditional branch, a `cmp` or `test` of the selector or an `and` of
    /// it with an immediate.
    fn bound_evidence(
        &mut self,
        resolution: &Resolution,
        from: usize,
        selector: Register,
        steps: u32,
        decoder: &mut Decoder<'_>,
    ) -> Result<bool, CfgStop> {
        let mut current = from;
        for _ in 0..steps {
            if resolution.records[current].flow == FlowControl::ConditionalBranch {
                return Ok(true);
            }
            let Some(instruction) = self.redecode(decoder, resolution.keys[current])? else {
                return Ok(false);
            };
            let first = instruction.operands().first().map(|operand| operand.kind);
            let on_selector = matches!(first, Some(OperandKind::Register(register))
                if register.full_register32() == selector.full_register32());
            let immediate = matches!(
                instruction.operands().get(1).map(|operand| operand.kind),
                Some(OperandKind::Immediate { .. })
            );
            if on_selector
                && (matches!(instruction.mnemonic, Mnemonic::Cmp | Mnemonic::Test)
                    || (instruction.mnemonic == Mnemonic::And && immediate))
            {
                return Ok(true);
            }
            let Some(previous) = resolution.previous_kept(current) else {
                return Ok(false);
            };
            let record = resolution.records[previous];
            if record.end(resolution.keys[previous]) != resolution.keys[current]
                || !record.falls_through()
            {
                return Ok(false);
            }
            current = previous;
        }
        Ok(false)
    }

    /// Conflicts that need the whole state. Tables against each other,
    /// against kept instructions and against their own chain, and targets
    /// inside kept instructions, failed decodes or table data.
    fn check_conflicts(
        &mut self,
        resolution: &Resolution,
        current: &TableSet,
        set: &mut TableSet,
    ) -> Result<(), CfgStop> {
        let records = set.records.len() as u64;
        // Two ranges, an overlap flag, two prefix entries and a verdict per record.
        let per_record = 2 * size_of::<(u32, u8, u32, usize)>()
            + 1
            + 2 * size_of::<(u32, u32)>()
            + size_of::<(Option<UnresolvedReason>, bool)>();
        let bytes = records.saturating_mul(per_record as u64);
        self.temp_reserve(bytes)?;
        let work = records
            .saturating_mul(4)
            .saturating_add(set.targets.len() as u64);
        if let Err(stop) = self.budget.charge_reserved_work(work) {
            self.temp_release(bytes);
            return Err(stop);
        }
        self.mark_conflicts(resolution, current, set);
        self.temp_release(bytes);
        Ok(())
    }

    fn mark_conflicts(&self, resolution: &Resolution, current: &TableSet, set: &mut TableSet) {
        let mut ranges: Vec<(u32, u8, u32, usize)> = Vec::with_capacity(set.records.len() * 2);
        for (position, record) in set.records.iter().enumerate() {
            for (start, end, kind) in record.ranges().into_iter().flatten() {
                ranges.push((start, kind as u8, end, position));
            }
        }
        ranges.sort_unstable();
        // Intersecting ranges reject both tables unless they have the same
        // base and kind, which is one shared table read with each site's
        // bound. A range meets another group when an earlier group reaches
        // past its start, or when the next group starts before its end.
        let mut overlap = vec![false; set.records.len()];
        let mut earlier_end = 0u32;
        let mut group_end = 0u32;
        let mut group = None;
        for index in 0..ranges.len() {
            let (start, kind, end, position) = ranges[index];
            if group != Some((start, kind)) {
                earlier_end = earlier_end.max(group_end);
                group = Some((start, kind));
                group_end = 0;
            }
            group_end = group_end.max(end);
            let next = ranges
                .partition_point(|&(other, other_kind, _, _)| (other, other_kind) <= (start, kind));
            if earlier_end > start
                || ranges
                    .get(next)
                    .is_some_and(|&(other, _, _, _)| other < end)
            {
                overlap[position] = true;
            }
        }
        for (position, record) in set.records.iter_mut().enumerate() {
            if record.reason.is_some() {
                continue;
            }
            if overlap[position] {
                record.reject(UnresolvedReason::JumpTableOverlap);
                continue;
            }
            let site_end = resolution
                .keys
                .binary_search(&record.site)
                .map_or(record.site, |index| {
                    resolution.records[index].end(record.site)
                });
            // A range of the previous state was already an exclusion zone of
            // this resolution. A kept instruction still inside it means the
            // site depends on that instruction.
            // The same table rejected in the previous state for that reason
            // had no exclusion zone, so the instruction is still kept.
            let persisted = current.record(record.site).is_some_and(|previous| {
                matches!(
                    previous.reason,
                    None | Some(UnresolvedReason::JumpTableOverlap)
                ) && previous.table_rva == record.table_rva
                    && previous.index_rva == record.index_rva
                    && previous.entries == record.entries
            });
            let conflict = record
                .ranges()
                .into_iter()
                .flatten()
                .any(|(start, end, _)| {
                    let own = record.chain_rva < end && start < site_end;
                    own || (persisted && intersects_kept(resolution, start, end))
                });
            if conflict {
                record.reject(UnresolvedReason::JumpTableOverlap);
            }
        }
        // Prefix maximum of range ends, to test whether a target falls in
        // the data of any table that is still active.
        ranges.retain(|&(_, _, _, position)| set.records[position].reason.is_none());
        let mut reach_end = 0u32;
        let prefix: Vec<(u32, u32)> = ranges
            .iter()
            .map(|&(start, _, end, _)| {
                reach_end = reach_end.max(end);
                (start, reach_end)
            })
            .collect();
        let in_data = |target: u32| {
            let below = prefix.partition_point(|&(start, _)| start <= target);
            below > 0 && prefix[below - 1].1 > target
        };
        let mut verdicts = Vec::with_capacity(set.records.len());
        for record in &set.records {
            if record.reason.is_some() {
                verdicts.push((None, false));
                continue;
            }
            let mut all_kept = true;
            let mut invalid = false;
            for &target in set.targets(record) {
                if target < self.start_rva || target >= self.end_rva {
                    continue;
                }
                let inside = resolution
                    .covering(target)
                    .is_some_and(|index| resolution.keys[index] != target);
                if in_data(target) || inside || self.failed.contains_key(&target) {
                    invalid = true;
                    break;
                }
                all_kept &= resolution
                    .keys
                    .binary_search(&target)
                    .is_ok_and(|index| resolution.kept[index]);
            }
            if invalid {
                verdicts.push((Some(UnresolvedReason::JumpTableTargetInvalid), false));
            } else {
                verdicts.push((None, all_kept));
            }
        }
        for (record, (reason, confirmed)) in set.records.iter_mut().zip(verdicts) {
            if let Some(reason) = reason {
                record.reject(reason);
            } else if record.reason.is_none() {
                record.confirmed = confirmed;
            }
        }
    }
}

/// `len` file-backed bytes at `rva`, in the section of the jump.
fn table_bytes<'a>(
    image: &PeView<'a>,
    rva: u32,
    len: u32,
    section: Option<Rva>,
) -> Result<&'a [u8], UnresolvedReason> {
    if image.section_at(Rva(rva)).map(|section| section.rva) != section {
        return Err(UnresolvedReason::JumpTableUnbacked);
    }
    match image.region(Rva(rva)) {
        Some(AddressRegion::File { available, .. }) if available >= len => {}
        Some(AddressRegion::File { .. }) => return Err(UnresolvedReason::JumpTableTruncated),
        _ => return Err(UnresolvedReason::JumpTableUnbacked),
    }
    image
        .tail(Rva(rva))
        .ok()
        .and_then(|tail| tail.get(..len as usize))
        .ok_or(UnresolvedReason::JumpTableTruncated)
}

fn intersects_kept(resolution: &Resolution, start: u32, end: u32) -> bool {
    let first = resolution
        .keys
        .partition_point(|&key| key < start.saturating_sub(MAX_INSTRUCTION_BYTES))
        .saturating_sub(1);
    (first..resolution.keys.len())
        .take_while(|&index| resolution.keys[index] < end)
        .any(|index| {
            resolution.kept[index] && resolution.records[index].end(resolution.keys[index]) > start
        })
}

fn inside_range(structure: &Structure, dropped: &[bool], rva: u32) -> bool {
    structure
        .ranges
        .iter()
        .zip(dropped)
        .any(|(&(start, end, _), &dropped)| !dropped && start <= rva && rva < end)
}

/// Whether `instruction` may change the selector. While the selector is the
/// zero extension of an 8-bit register, a `mov` into the other 8-bit half of
/// the same register leaves it intact. `mov` has no implicit destination.
fn writes_selector(instruction: &Instruction, needed: Register, narrow: Option<Register>) -> bool {
    if !instruction.access.write_gpr.contains(needed) {
        return false;
    }
    let Some(narrow) = narrow.filter(|narrow| narrow.is_gpr8()) else {
        return true;
    };
    let destination = instruction.operands().first().map(|operand| operand.kind);
    !(instruction.mnemonic == Mnemonic::Mov
        && matches!(destination, Some(OperandKind::Register(register))
            if register.is_gpr8()
                && register != narrow
                && register.full_register32() == narrow.full_register32()))
}

/// Immediate of a comparison, as the compared width sees it.
fn mask_to_width(value: u32, register: Register) -> u32 {
    match register.size() {
        1 => value & 0xff,
        2 => value & 0xffff,
        _ => value,
    }
}

enum Transfer {
    /// `mov needed, source`, both 32-bit registers.
    Copy(Register),
    /// `movzx needed, source` from an 8-bit or 16-bit register.
    Widen(Register),
    /// A byte read from an index table addressed by `source`.
    IndexLoad {
        source: Register,
        table: u32,
        low_byte: bool,
    },
    /// `and needed, 2^k-1`.
    Mask(u32),
    Other,
}

/// How an instruction that writes the selector derives it.
fn transfer(instruction: &Instruction, needed: Register) -> Transfer {
    let operands = instruction.operands();
    let (Some(destination), Some(source)) = (
        operands.first().map(|operand| operand.kind),
        operands.get(1).map(|operand| operand.kind),
    ) else {
        return Transfer::Other;
    };
    let OperandKind::Register(destination) = destination else {
        return Transfer::Other;
    };
    if destination.full_register32() != needed.full_register32() || operands.len() != 2 {
        return Transfer::Other;
    }
    match (instruction.mnemonic, source) {
        (Mnemonic::Mov, OperandKind::Register(source))
            if destination.is_gpr32() && source.is_gpr32() =>
        {
            Transfer::Copy(source)
        }
        (Mnemonic::Movzx, OperandKind::Register(source))
            if destination.is_gpr32() && (source.is_gpr8() || source.is_gpr16()) =>
        {
            Transfer::Widen(source)
        }
        (Mnemonic::Movzx, OperandKind::Memory(memory)) if destination.is_gpr32() => {
            index_load(memory, false).map_or(Transfer::Other, |(source, table)| {
                Transfer::IndexLoad {
                    source,
                    table,
                    low_byte: false,
                }
            })
        }
        // The low byte of the register that addresses the index table. Its
        // upper bits stay those of the selector, zero when it fits a byte.
        (Mnemonic::Mov, OperandKind::Memory(memory))
            if matches!(
                destination,
                Register::AL | Register::CL | Register::DL | Register::BL
            ) =>
        {
            match index_load(memory, true) {
                Some((source, table)) if source == destination.full_register32() => {
                    Transfer::IndexLoad {
                        source,
                        table,
                        low_byte: true,
                    }
                }
                _ => Transfer::Other,
            }
        }
        (Mnemonic::And, OperandKind::Immediate { value, .. }) if destination.is_gpr32() => {
            if value != u32::MAX && (value & value.wrapping_add(1)) == 0 {
                Transfer::Mask(value)
            } else {
                Transfer::Other
            }
        }
        _ => Transfer::Other,
    }
}

/// `byte [source + disp32]` with one register and scale 1.
fn index_load(memory: crate::x86::MemoryOperand, _low_byte: bool) -> Option<(Register, u32)> {
    if memory.size != MemorySize::UInt8
        || memory.address_size != CodeSize::Code32
        || memory.segment_prefix != Register::None
    {
        return None;
    }
    let register = match (memory.base, memory.index) {
        (base, Register::None) if base.is_gpr32() => base,
        (Register::None, index) if index.is_gpr32() && memory.scale == 1 => index,
        _ => return None,
    };
    Some((register, memory.displacement))
}
