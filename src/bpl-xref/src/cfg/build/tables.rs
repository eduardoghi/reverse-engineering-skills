//! Jump tables of Pascal `case` statements.
//!
//! Tables are recognized from the kept instruction set of a recovery round and
//! recomputed from scratch in every round. A table only exists while its site,
//! its bound chain and its bytes are consistent with the kept set, so a
//! structure whose evidence disappears contributes no successor and no
//! `DataRange` to the next round.

use std::hash::{Hash, Hasher};
use std::ops::Range;

use iced_x86::{Code, FlowControl};

use super::bound::{Masked, Step, Walk, bounds_something};
use super::rounds::{KeptAt, KeptScan, MAX_INSTRUCTION_BYTES, Resolution};
use super::*;
use crate::code_index::sort_bound;
use crate::semantics::ops::{Gpr, gpr};
use crate::strings::{budgeted_sort, counted_sort, counted_sort_bound, sort_counted};
use crate::symbols::{Relocations, TableState as RelocationState};
use crate::x86::{CodeSize, Instruction, OperandKind, Register};
use crate::{AddressRegion, Budget, ImageId, PeView, Rva};

/// Address and index of a `jmp [index*4+disp32]` without a base register.
#[derive(Clone, Copy, Debug)]
pub(crate) struct TableForm {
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

pub(crate) fn table_form(instruction: &Instruction) -> Option<TableForm> {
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

/// The places of a list where an ascending run ends and another starts.
#[derive(Default)]
struct Breaks {
    places: [usize; Breaks::MOST],
    count: usize,
}

impl Breaks {
    /// The most runs that are moved to their places. With more, a sort is
    /// cheaper.
    const MOST: usize = 16;

    fn add(&mut self, place: usize) {
        if let Some(free) = self.places.get_mut(self.count) {
            *free = place;
        }
        self.count += 1;
    }

    /// Moves the runs of `list` to their places, and pays for the searches of
    /// the places and for the items moved. Gives `false`, with every item
    /// still there, when it takes more moves than [`Self::MOST`].
    fn join(&self, list: &mut [u32], budget: &mut Budget) -> crate::Result<bool> {
        let Some(places) = self.places.get(..self.count) else {
            return Ok(false);
        };
        let ends = places.iter().skip(1).copied().chain([list.len()]);
        let mut moves = 0;
        for (&start, end) in places.iter().zip(ends) {
            // Those before `at` are in order, and so are those from it on.
            let mut at = start;
            while at < end {
                budget.work(search_work(at))?;
                let next = list[at];
                let place = list[..at].partition_point(|&item| {
                    crate::look();
                    item <= next
                });
                if place == at {
                    break;
                }
                if moves == Self::MOST {
                    return Ok(false);
                }
                moves += 1;
                budget.work(search_work(end - at))?;
                let above = list[place];
                let taken = list[at..end].partition_point(|&item| {
                    crate::look();
                    item < above
                });
                budget.work((at + taken - place) as u64)?;
                list[place..at + taken].rotate_right(taken);
                at += taken;
            }
        }
        Ok(true)
    }
}

/// HIGHLOW relocations of one image, sorted. Built once per session and image.
pub(crate) struct RelocationIndex {
    image_id: ImageId,
    state: RelocationState,
    targets: Vec<u32>,
    /// No dword of the image is changed twice or in part.
    exact: bool,
    /// The headers say that the image has no relocations.
    stripped: bool,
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
        let mut exact = true;
        // Where a dword does not start past the one before it, which almost no
        // image has. The unit of work that the scan charged for the entry pays
        // for this comparison too.
        let mut breaks = Breaks::default();
        let status = Relocations::scan(image, budget, |_, entry| {
            if !entry.is_highlow() {
                exact = false;
            } else if (targets.len() as u64) < bound {
                let rva = entry.rva.0;
                if targets.last().is_some_and(|&last| {
                    crate::look();
                    rva.checked_sub(last).is_none_or(|gap| gap < 4)
                }) {
                    breaks.add(targets.len());
                }
                targets.push(rva);
            }
            Ok(())
        })?;
        if breaks.count > 0 {
            if !breaks.join(&mut targets, budget)? {
                sort_counted(&mut targets, budget)?;
            }
            budget.work(targets.len() as u64)?;
            targets.dedup_by(|next, last| {
                exact &= *next - *last >= 4;
                next == last
            });
        }
        // The capacity stays at the reserved bound. Shrinking would copy the
        // index while both buffers are live.
        Ok(Self {
            image_id: image.id(),
            state: status.state(),
            targets,
            exact,
            stripped: image.relocations_stripped(),
        })
    }

    pub(crate) fn image_id(&self) -> ImageId {
        self.image_id
    }

    pub(crate) fn bytes(&self) -> u64 {
        self.targets.capacity() as u64 * 4
    }

    /// Whether every absolute address must carry a relocation, or `None`
    /// when the relocation directory is damaged.
    pub(crate) fn required(&self) -> Option<bool> {
        match self.state {
            RelocationState::Absent => Some(false),
            RelocationState::Complete => Some(true),
            RelocationState::Partial | RelocationState::Invalid => None,
        }
    }

    pub(crate) fn relocated(&self, rva: u32) -> bool {
        self.targets.binary_search(&rva).is_ok()
    }

    /// Whether the address in the dword at `rva` stays right wherever the
    /// image is loaded. No dword of a table that changes one twice or in part
    /// is trusted, and an image without a table stays in place only when its
    /// headers say so.
    pub(crate) fn follows_image(&self, rva: u32) -> bool {
        match self.state {
            RelocationState::Complete => self.exact && self.relocated(rva),
            RelocationState::Absent => self.stripped,
            RelocationState::Partial | RelocationState::Invalid => false,
        }
    }

    /// Whether no dword of the image is changed twice or in part.
    pub(crate) fn is_exact(&self) -> bool {
        self.exact
    }

    pub(crate) fn len(&self) -> usize {
        self.targets.len()
    }
}

/// One recognized `jmp [index*4+disp32]` site in a round.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) struct TableRecord {
    pub site: u32,
    /// Why the site is not a table. Rejected records add no successor.
    pub reason: Option<UnresolvedReason>,
    /// The limit that ended the search for the bound of a rejected one. It says
    /// nothing of what the table is, so no comparison of records reads it.
    pub limit: Option<CfgResource>,
    pub table_rva: u32,
    pub index_rva: u32,
    pub bound: u32,
    pub entries: u32,
    pub default_rva: u32,
    /// First instruction of the bound chain.
    pub chain_rva: u32,
    /// Register that the comparison or the mask of the chain bounds.
    pub selector: Register,
    /// Distinct targets, `targets[first..first + count]`.
    pub first: u32,
    pub count: u32,
    /// Every target inside the span is a kept instruction start.
    pub confirmed: bool,
}

/// Size of the record of one table site in a round, which the rounds charge
/// as temporary memory.
#[cfg(test)]
pub(crate) fn table_record_size() -> usize {
    size_of::<TableRecord>()
}

impl TableRecord {
    fn rejected(site: u32, reason: UnresolvedReason) -> Self {
        Self {
            site,
            reason: Some(reason),
            limit: None,
            table_rva: 0,
            index_rva: 0,
            bound: 0,
            entries: 0,
            default_rva: 0,
            chain_rva: 0,
            selector: Register::None,
            first: 0,
            count: 0,
            confirmed: false,
        }
    }

    /// The record with only what two rounds compare.
    fn compared(&self) -> Self {
        Self {
            first: 0,
            limit: None,
            ..*self
        }
    }

    /// Rejects a recognized table. The descriptor is kept, so a table
    /// rejected for overlapping an instruction its site depends on is
    /// recognized as the same rejected record in the next round.
    pub(super) fn reject(&mut self, reason: UnresolvedReason) {
        self.reason = Some(reason);
        self.count = 0;
        self.confirmed = false;
    }

    pub(super) fn ranges(&self) -> [Option<(u32, u32, DataKind)>; 2] {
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

/// What table recognition reads in one round.
#[derive(Clone, Copy)]
pub(super) struct Round<'r> {
    pub resolution: &'r Resolution,
    /// Tables of the state the resolution used.
    pub current: &'r TableSet,
    pub scan: &'r KeptScan,
}

/// Jump tables of a round. Two sets are equal when every record (site,
/// reason, descriptor, targets and confirmation) and every bound are equal.
#[derive(Debug, Default)]
pub(super) struct TableSet {
    pub records: Vec<TableRecord>,
    pub targets: Vec<u32>,
    /// What a region proved of the tables that no chain bounds, by site. Only
    /// the second phase of an extended flow has them.
    pub bounds: Vec<RegionBound>,
    /// Temporary bytes charged for the vectors.
    bytes: u64,
}

impl PartialEq for TableSet {
    fn eq(&self, other: &Self) -> bool {
        self.records.len() == other.records.len()
            && self.bounds == other.bounds
            && self
                .records
                .iter()
                .zip(&other.records)
                .all(|(left, right)| self.same(left, other, right))
    }
}

impl Eq for TableSet {}

impl TableSet {
    /// Records are compared without their offset into the target vector.
    pub(super) fn same(&self, left: &TableRecord, other: &Self, right: &TableRecord) -> bool {
        left.compared() == right.compared() && self.targets(left) == other.targets(right)
    }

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

    /// The lowest value of the selector of `site`, which the first entry of
    /// its table is for.
    pub fn low(&self, site: u32) -> i32 {
        self.bounds
            .binary_search_by_key(&site, |bound| bound.site_rva)
            .map_or(0, |index| self.bounds[index].low)
    }

    pub(super) fn hash_into(&self, hasher: &mut impl Hasher) {
        for record in &self.records {
            record.compared().hash(hasher);
            self.targets(record).hash(hasher);
        }
    }

    /// Appends the records present and equal in both states.
    fn intersect_into(&self, other: &Self, result: &mut Self) {
        for record in &self.records {
            if let Some(peer) = other.record(record.site)
                && self.same(record, other, peer)
            {
                let first = result.targets.len() as u32;
                result.targets.extend_from_slice(self.targets(record));
                result.records.push(TableRecord { first, ..*record });
            }
        }
    }

    /// Rejects active tables whose targets are not all kept. Returns whether
    /// any record changed.
    pub(super) fn reject_unconfirmed(&mut self) -> bool {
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
    pub(super) fn drop_unconfirmed(&mut self) {
        self.records
            .retain(|record| record.reason.is_some() || record.confirmed);
    }

    /// Records, targets, bounds and the ranges of these, one unit each to read or to
    /// compare.
    pub(super) fn items(&self) -> u64 {
        let stretches = self.bounds.iter().map(|bound| bound.stretch.len());
        (self.records.len() + self.targets.len() + self.bounds.len()) as u64
            + stretches.sum::<usize>() as u64
    }

    /// Temporary bytes charged for the set.
    pub(super) fn bytes(&self) -> u64 {
        self.bytes
    }

    fn data_bytes(&self) -> u64 {
        self.records.capacity() as u64 * size_of::<TableRecord>() as u64
            + self.targets.capacity() as u64 * 4
            + self.bounds.capacity() as u64 * size_of::<RegionBound>() as u64
            + self.bounds.iter().map(RegionBound::held_bytes).sum::<u64>()
    }
}

/// Bound proven for one site.
struct Bound {
    /// Every selector value that reaches the jump is in `0..count`.
    count: u64,
    default_rva: u32,
    /// Index table address and the RVA of its displacement field.
    index: Option<(u32, u32)>,
    /// First instruction of the chain (the comparison or the mask).
    chain_start: u32,
    /// Register that the comparison or the mask bounds, as written there.
    selector: Register,
}

impl Builder<'_, '_, '_> {
    pub(super) fn drop_table_set(&mut self, set: TableSet) {
        let bytes = set.bytes;
        drop(set);
        self.temp_release(bytes);
    }

    /// Records of `left` equal in `right`. The memory is charged before the
    /// vectors are built, from the size of `left`.
    pub(super) fn intersect_tables(
        &mut self,
        left: &TableSet,
        right: &TableSet,
    ) -> Result<TableSet, CfgStop> {
        let searches = left.records.len() as u64 * search_work(right.records.len());
        self.budget.charge_reserved_work(searches + left.items())?;
        let bytes = (left.records.len() * size_of::<TableRecord>() + left.targets.len() * 4) as u64;
        self.temp_reserve(bytes)?;
        let mut result = TableSet {
            records: Vec::with_capacity(left.records.len()),
            targets: Vec::with_capacity(left.targets.len()),
            // The states of the first phase have none.
            bounds: Vec::new(),
            bytes,
        };
        left.intersect_into(right, &mut result);
        Ok(result)
    }

    /// Recognizes the kept table sites of `scan` against the kept set.
    pub(super) fn recognize_tables(
        &mut self,
        resolution: &Resolution,
        current: &TableSet,
        scan: &KeptScan,
        decoder: &mut Decoder<'_>,
    ) -> Result<TableSet, CfgStop> {
        if scan.tables.is_empty() {
            return Ok(TableSet::default());
        }
        let mut set = TableSet::default();
        let round = Round {
            resolution,
            current,
            scan,
        };
        let relocations = self.budget.take_relocations(self.image)?;
        let mut result = Ok(());
        for &index in &scan.tables {
            let site = resolution.keys[index];
            let first = set.targets.len();
            self.table_limit = None;
            let outcome = self.read_site(round, index, &relocations, decoder, &mut set);
            let record = match outcome {
                Ok(Ok(record)) => record,
                Ok(Err(reason)) => {
                    set.targets.truncate(first);
                    if let Some(bound) = set.bounds.pop_if(|bound| bound.site_rva == site) {
                        let bytes = bound.held_bytes();
                        drop(bound);
                        self.temp_release(bytes);
                    }
                    TableRecord {
                        limit: self.table_limit.filter(|_| reason.lacks_bound()),
                        ..TableRecord::rejected(site, reason)
                    }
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
        set.bytes = set.data_bytes();
        if let Err(stop) =
            result.and_then(|()| self.check_conflicts(resolution, current, scan, &mut set))
        {
            self.drop_table_set(set);
            return Err(stop);
        }
        Ok(set)
    }

    pub(super) fn redecode(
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

    /// The bound and the table bytes of one site. Distinct targets, and what a
    /// region proved when no chain gives the bound, are appended to `set`. The
    /// outer error is a quota stop, the inner one the reason the site is not a
    /// table, after which the caller takes them out.
    fn read_site(
        &mut self,
        round: Round<'_>,
        index: usize,
        relocations: &RelocationIndex,
        decoder: &mut Decoder<'_>,
        set: &mut TableSet,
    ) -> Result<Result<TableRecord, UnresolvedReason>, CfgStop> {
        let Round {
            resolution, scan, ..
        } = round;
        let site = resolution.keys[index];
        let Some(form) = resolution.records[index].table() else {
            return Ok(Err(UnresolvedReason::JumpTableNoBound));
        };
        let mut low = 0;
        let bound = match self.bound_chain(resolution, index, form, scan, decoder)? {
            Ok(bound) => bound,
            Err(reason) => {
                let region = match &scan.transfers {
                    Some(transfers) => self.region_bound(round, transfers, index, form, decoder)?,
                    None => None,
                };
                let Some((count, bound)) = region else {
                    return Ok(Err(reason));
                };
                low = bound.low as u32;
                let bytes = bound.held_bytes();
                if let Err(stop) =
                    push_accounted(&mut set.bounds, bound, self.budget, &mut self.temp_bytes)
                {
                    self.temp_release(bytes);
                    return Err(stop);
                }
                Bound {
                    count,
                    default_rva: 0,
                    index: None,
                    chain_start: site,
                    selector: form.index,
                }
            }
        };
        if bound.count == 0 {
            return Ok(Err(UnresolvedReason::JumpTableAmbiguousBound));
        }
        if bound.count > u64::from(MAX_TABLE_ENTRIES) {
            self.come_to(CfgResource::TableEntries);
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
        let first_entry = form.disp.wrapping_add(low.wrapping_mul(4));
        let Some(table_rva) = self.data_rva(first_entry) else {
            return Ok(Err(UnresolvedReason::JumpTableUnbacked));
        };
        let Some(size) = entries.checked_mul(4) else {
            return Ok(Err(UnresolvedReason::JumpTableTooLarge));
        };
        let bytes = match table_bytes(self.image, table_rva, size, site_section) {
            Ok(bytes) => bytes,
            Err(reason) => return Ok(Err(reason)),
        };
        let out = &mut set.targets;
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
            // Entries in a row often share their target.
            if out[first..].last() != Some(&rva.0) {
                push_accounted(out, rva.0, self.budget, &mut self.temp_bytes)?;
            }
        }
        self.sort_paid(&mut out[first..])?;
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
            limit: None,
            table_rva,
            index_rva,
            bound: bound_count,
            entries,
            default_rva: bound.default_rva,
            chain_rva: bound.chain_start,
            selector: bound.selector,
            first: 0,
            count: (write - first) as u32,
            confirmed: false,
        }))
    }

    /// Sorts `items`, with the comparisons of the worst case charged before.
    pub(super) fn sort_paid<T: Ord>(&mut self, items: &mut [T]) -> Result<(), CfgStop> {
        let units = sort_bound(items.len()).map_err(CfgStop::Budget)?;
        self.budget.charge_reserved_work(units)?;
        budgeted_sort(items, self.budget.parent_mut(), |_, _| 0, T::cmp).map_err(CfgStop::Budget)
    }

    /// Sorts `items` and charges the comparisons that it made, once the quotas cover the most
    /// that it may make. The lists that `finish` orders are part of the work that it holds.
    pub(super) fn sort_counted<T: Ord>(&mut self, items: &mut [T]) -> Result<(), CfgStop> {
        let most = counted_sort_bound(items.len()).map_err(CfgStop::Budget)?;
        self.budget.cover_construction(most)?;
        let compared = counted_sort(items);
        if self.budget.finishing() {
            self.budget.charge_work(compared, WorkKind::Construction)
        } else {
            self.budget.charge_reserved_work(compared)
        }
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
        scan: &KeptScan,
        decoder: &mut Decoder<'_>,
    ) -> Result<Result<Bound, UnresolvedReason>, CfgStop> {
        let Some(index) = gpr(form.index) else {
            return Ok(Err(UnresolvedReason::JumpTableNoBound));
        };
        let mut walk = Walk::new(index);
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
            if scan.is_entry(resolution, current) {
                return self.stopped(&walk, resolution, previous, remaining, decoder);
            }
            let Some(instruction) = self.redecode(decoder, previous_rva)? else {
                return Ok(Err(UnresolvedReason::JumpTableNoBound));
            };
            current = previous;
            match walk.step(&instruction, current_rva, record.target) {
                Step::Above => {}
                Step::Lost => {
                    return self.stopped(&walk, resolution, previous, remaining, decoder);
                }
                Step::Ambiguous => return Ok(Err(UnresolvedReason::JumpTableAmbiguousBound)),
                Step::Masked(mask) => {
                    let value = Masked::new(walk.reg(), mask);
                    if !self.fills_mask(resolution, previous, value, remaining - 1, decoder)? {
                        return Ok(Err(UnresolvedReason::JumpTableAmbiguousBound));
                    }
                    return Ok(Ok(Bound {
                        count: u64::from(mask) + 1,
                        default_rva: 0,
                        index: None,
                        chain_start: previous_rva,
                        selector: walk.selector(),
                    }));
                }
                Step::Compared(compared) => {
                    return Ok(Ok(Bound {
                        count: compared.count,
                        default_rva: compared.default,
                        index: compared.index,
                        chain_start: previous_rva,
                        selector: compared.selector,
                    }));
                }
            }
        }
        // The comparison may be further up, unless nothing falls into the last one.
        let more = !scan.is_entry(resolution, current)
            && resolution.previous_kept(current).is_some_and(|previous| {
                let record = resolution.records[previous];
                record.end(resolution.keys[previous]) == resolution.keys[current]
                    && record.falls_through()
            });
        if more {
            self.come_to(CfgResource::BoundSearch);
        }
        Ok(Err(UnresolvedReason::JumpTableNoBound))
    }

    /// Whether every value that the mask at `from` admits may reach it. The
    /// fallthrough chain above the mask, for at most `steps` kept
    /// instructions, must lead to the entry of the flow, where a register
    /// holds any value, with nothing on the way that may exclude one. A load
    /// or a call on the way ends it, since the program may have tested the
    /// value in memory or in the called function. One such path is enough,
    /// since what another path brings to the mask is among the values that it
    /// admits.
    fn fills_mask(
        &mut self,
        resolution: &Resolution,
        from: usize,
        mut value: Masked,
        steps: u32,
        decoder: &mut Decoder<'_>,
    ) -> Result<bool, CfgStop> {
        let mut current = from;
        for left in (0..=steps).rev() {
            let current_rva = resolution.keys[current];
            if current_rva == self.start_rva {
                return Ok(value.cuts_register());
            }
            if left == 0 {
                self.come_to(CfgResource::BoundSearch);
                break;
            }
            let Some(previous) = resolution.previous_kept(current) else {
                break;
            };
            let previous_rva = resolution.keys[previous];
            let record = resolution.records[previous];
            if record.end(previous_rva) != current_rva || !record.falls_through() {
                break;
            }
            let Some(instruction) = self.redecode(decoder, previous_rva)? else {
                break;
            };
            if !value.step_above(&instruction) {
                break;
            }
            current = previous;
        }
        Ok(false)
    }

    /// The reason of a chain that stopped at `from` without a bound. After
    /// the bounding branch, or when the rest of the fallthrough chain holds
    /// bound evidence for the selector, the bound is ambiguous. Otherwise the
    /// site has no bound.
    fn stopped(
        &mut self,
        walk: &Walk,
        resolution: &Resolution,
        from: usize,
        steps: u32,
        decoder: &mut Decoder<'_>,
    ) -> Result<Result<Bound, UnresolvedReason>, CfgStop> {
        let evidence = !walk.before_branch()
            || self.bound_evidence(resolution, from, walk.reg(), steps, decoder)?;
        Ok(Err(if evidence {
            UnresolvedReason::JumpTableAmbiguousBound
        } else {
            UnresolvedReason::JumpTableNoBound
        }))
    }

    /// Whether the fallthrough chain from `from` back, for at most `steps`
    /// kept instructions, holds evidence of a bound for `reg`
    /// ([`bounds_something`]).
    fn bound_evidence(
        &mut self,
        resolution: &Resolution,
        from: usize,
        reg: Gpr,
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
            if bounds_something(&instruction, reg) {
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
    pub(super) fn check_conflicts(
        &mut self,
        resolution: &Resolution,
        current: &TableSet,
        scan: &KeptScan,
        set: &mut TableSet,
    ) -> Result<(), CfgStop> {
        let records = set.records.len() as u64;
        // Two ranges, an overlap flag, two prefix entries and a verdict per record.
        let per_record = 2 * size_of::<DataUse>()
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
        let marked = self.mark_conflicts(resolution, current, scan, set);
        self.temp_release(bytes);
        marked
    }

    /// Every sort and search is charged before it.
    fn mark_conflicts(
        &mut self,
        resolution: &Resolution,
        current: &TableSet,
        scan: &KeptScan,
        set: &mut TableSet,
    ) -> Result<(), CfgStop> {
        let key_search = search_work(resolution.keys.len());
        if !set.bounds.is_empty() {
            let searches = set.records.len() as u64 * search_work(set.bounds.len());
            self.budget.charge_reserved_work(searches)?;
        }
        let mut ranges: Vec<DataUse> = Vec::with_capacity(set.records.len() * 2);
        for (position, record) in set.records.iter().enumerate() {
            for (start, end, kind) in record.ranges().into_iter().flatten() {
                // The address that the jump adds its index to, which two sites
                // that read one table share whatever their bounds.
                let base = match kind {
                    DataKind::AddressTable => {
                        start.wrapping_sub((set.low(record.site) as u32).wrapping_mul(4))
                    }
                    _ => start,
                };
                ranges.push((start, kind as u8, end, base, position));
            }
        }
        self.sort_paid(&mut ranges)?;
        // One pass in each direction.
        self.budget.charge_reserved_work(2 * ranges.len() as u64)?;
        // Intersecting ranges reject both tables unless they have the same
        // base and kind, which is one shared table read with each site's
        // bound. A range meets another table when one that starts before it
        // reaches past its start, or one that starts after it does so before
        // its end.
        let mut overlap = vec![false; set.records.len()];
        let mut ends = Extremes::default();
        for &(start, kind, end, base, position) in &ranges {
            overlap[position] |= ends.of_others((base, kind)) > start;
            ends.add((base, kind), end);
        }
        let mut starts = Extremes::default();
        for &(start, kind, end, base, position) in ranges.iter().rev() {
            overlap[position] |= starts.of_others((base, kind)) > u32::MAX - end;
            starts.add((base, kind), u32::MAX - start);
        }
        for (position, record) in set.records.iter_mut().enumerate() {
            if record.reason.is_some() {
                continue;
            }
            if overlap[position] {
                record.reject(UnresolvedReason::JumpTableOverlap);
                continue;
            }
            self.budget
                .charge_reserved_work(key_search + search_work(current.records.len()))?;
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
            let mut conflict = false;
            for (start, end, _) in record.ranges().into_iter().flatten() {
                conflict |= record.chain_rva < end && start < site_end;
                if persisted && !conflict {
                    self.budget.charge_reserved_work(2 * key_search)?;
                    let near = near_range(resolution, start, end);
                    self.budget.charge_reserved_work(near.len() as u64)?;
                    conflict = any_kept_past(resolution, near, start);
                }
            }
            if conflict {
                record.reject(UnresolvedReason::JumpTableOverlap);
            }
        }
        // Prefix maximum of range ends, to test whether a target falls in
        // the data of any table that is still active.
        ranges.retain(|&(_, _, _, _, position)| set.records[position].reason.is_none());
        let mut reach_end = 0u32;
        let prefix: Vec<(u32, u32)> = ranges
            .iter()
            .map(|&(start, _, end, _, _)| {
                reach_end = reach_end.max(end);
                (start, reach_end)
            })
            .collect();
        // Whether the data that starts up to `last` reaches past `first`.
        let in_data = |first: u32, last: u32| {
            let below = prefix.partition_point(|&(start, _)| start <= last);
            below > 0 && prefix[below - 1].1 > first
        };
        let range_search = search_work(prefix.len());
        let mut verdicts = Vec::with_capacity(set.records.len());
        for record in &set.records {
            if record.reason.is_some() {
                verdicts.push((None, false));
                continue;
            }
            let mut all_kept = true;
            let mut invalid = false;
            // Targets are sorted, so most tables have none near the data.
            let targets = set.targets(record);
            self.budget.charge_reserved_work(range_search)?;
            let near_data = targets
                .first()
                .zip(targets.last())
                .is_some_and(|(&first, &last)| in_data(first, last));
            for &target in targets {
                if target < self.start_rva || target >= self.end_rva {
                    continue;
                }
                if near_data {
                    self.budget.charge_reserved_work(range_search)?;
                }
                // The bytes of a kept instruction decode.
                let at = self.kept_at(resolution, scan, target)?;
                let kept = at == KeptAt::Start;
                let misplaced = !kept && {
                    self.budget
                        .charge_reserved_work(search_work(self.failed.len()))?;
                    at == KeptAt::Inside || self.failed.contains_key(&target)
                };
                if (near_data && in_data(target, target)) || misplaced {
                    invalid = true;
                    break;
                }
                all_kept &= kept;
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
        Ok(())
    }
}

/// Start, kind and end of the data that a record reads, the base that its jump
/// has written and the position of the record.
type DataUse = (u32, u8, u32, u32, usize);

/// The greatest value seen, with its group, and the greatest one of any other
/// group. Zero for none.
#[derive(Default)]
struct Extremes {
    group: (u32, u8),
    most: u32,
    of_others: u32,
}

impl Extremes {
    fn add(&mut self, group: (u32, u8), value: u32) {
        if group == self.group {
            self.most = self.most.max(value);
        } else if value > self.most {
            self.of_others = self.most;
            (self.group, self.most) = (group, value);
        } else {
            self.of_others = self.of_others.max(value);
        }
    }

    /// The greatest value of a group other than `group`.
    fn of_others(&self, group: (u32, u8)) -> u32 {
        if group == self.group {
            self.of_others
        } else {
            self.most
        }
    }
}

/// `len` file-backed bytes at `rva`, in the section of the jump.
pub(super) fn table_bytes<'a>(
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

/// Candidates that may hold bytes of `[start, end)`.
fn near_range(resolution: &Resolution, start: u32, end: u32) -> Range<usize> {
    let keys = &resolution.keys;
    let first = keys
        .partition_point(|&key| key < start.saturating_sub(MAX_INSTRUCTION_BYTES))
        .saturating_sub(1);
    first..keys.partition_point(|&key| key < end).max(first)
}

/// Whether a kept instruction of `candidates` ends past `start`.
fn any_kept_past(resolution: &Resolution, mut candidates: Range<usize>, start: u32) -> bool {
    candidates.any(|index| {
        resolution.kept[index] && resolution.records[index].end(resolution.keys[index]) > start
    })
}

pub(super) fn intersects_kept(resolution: &Resolution, start: u32, end: u32) -> bool {
    any_kept_past(resolution, near_range(resolution, start, end), start)
}

/// Bound of a jump table read from a straight run of instructions.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct RunBound {
    /// Every selector value that reaches the jump is in `0..count`.
    pub count: u32,
    /// Target of the bound check, `None` for a mask. A mask is a bound only
    /// where every value may reach it, which a run never shows.
    pub default_va: Option<u32>,
    /// Address of the index table and of the displacement field that holds
    /// it.
    pub index: Option<(u32, u32)>,
    /// Position in the run of the comparison or the mask.
    pub chain: usize,
    /// Register that the comparison or the mask bounds, as written there.
    pub selector: Register,
}

/// Whether a decoded instruction falls through to the next one, as a kept
/// instruction of a flow does.
fn run_falls_through(instruction: &Instruction) -> bool {
    matches!(
        instruction.flow,
        FlowControl::ConditionalBranch
            | FlowControl::Call
            | FlowControl::IndirectCall
            | FlowControl::Next
            | FlowControl::XbeginXabortXend
    )
}

/// The bound of the `jmp [index*4+disp32]` that ends `run`, a straight run
/// of instructions each of which starts where the one before ends, by the
/// rules of the bound chain of a flow (`Builder::bound_chain`). A run holds
/// nothing about the transfers into it, so it cannot check that no other
/// path enters the chain after the comparison. Its bound is read from the
/// bytes, never proven to dominate the jump. Without one, `limit` has the limit
/// that ended the walk.
pub(crate) fn run_bound(
    run: &[Instruction],
    limit: &mut Option<CfgResource>,
) -> Result<RunBound, UnresolvedReason> {
    let Some(jump) = run.last() else {
        return Err(UnresolvedReason::JumpTableNoBound);
    };
    let Some(form) = table_form(jump) else {
        return Err(UnresolvedReason::JumpTableNoBound);
    };
    let Some(index) = gpr(form.index) else {
        return Err(UnresolvedReason::JumpTableNoBound);
    };
    let mut walk = Walk::new(index);
    let mut current = run.len() - 1;
    let (count, bound) = loop {
        let step = (run.len() - current) as u32;
        if step >= MAX_BOUND_CHAIN {
            *limit = Some(CfgResource::BoundSearch);
            return Err(UnresolvedReason::JumpTableNoBound);
        }
        let Some(previous) = current.checked_sub(1) else {
            return Err(UnresolvedReason::JumpTableNoBound);
        };
        let instruction = &run[previous];
        if instruction.address.0 + u64::from(instruction.len) != run[current].address.0
            || !run_falls_through(instruction)
        {
            return Err(UnresolvedReason::JumpTableNoBound);
        }
        // The run keeps the target as an address, not an RVA.
        let target = match instruction.operands().first().map(|operand| operand.kind) {
            Some(OperandKind::NearBranch { target, .. }) => Some(target),
            _ => None,
        };
        match walk.step(instruction, run[current].address.0 as u32, target) {
            Step::Above => current = previous,
            Step::Lost => {
                return Err(
                    if run_bound_evidence(run, previous, walk.reg(), MAX_BOUND_CHAIN - step) {
                        UnresolvedReason::JumpTableAmbiguousBound
                    } else {
                        UnresolvedReason::JumpTableNoBound
                    },
                );
            }
            Step::Ambiguous => return Err(UnresolvedReason::JumpTableAmbiguousBound),
            Step::Masked(mask) => {
                break (
                    u64::from(mask) + 1,
                    RunBound {
                        count: 0,
                        default_va: None,
                        index: None,
                        chain: previous,
                        selector: walk.selector(),
                    },
                );
            }
            Step::Compared(compared) => {
                break (
                    compared.count,
                    RunBound {
                        count: 0,
                        default_va: Some(compared.default),
                        index: compared.index,
                        chain: previous,
                        selector: compared.selector,
                    },
                );
            }
        }
    };
    if count == 0 {
        return Err(UnresolvedReason::JumpTableAmbiguousBound);
    }
    if count > u64::from(MAX_TABLE_ENTRIES) {
        *limit = Some(CfgResource::TableEntries);
        return Err(UnresolvedReason::JumpTableTooLarge);
    }
    Ok(RunBound {
        count: count as u32,
        ..bound
    })
}

/// `Builder::bound_evidence` over a run, from position `from` back.
fn run_bound_evidence(run: &[Instruction], from: usize, reg: Gpr, steps: u32) -> bool {
    let mut current = from;
    for _ in 0..steps {
        let instruction = &run[current];
        if bounds_something(instruction, reg) {
            return true;
        }
        let Some(previous) = current.checked_sub(1) else {
            return false;
        };
        let before = &run[previous];
        if before.address.0 + u64::from(before.len) != instruction.address.0
            || !run_falls_through(before)
        {
            return false;
        }
        current = previous;
    }
    false
}

/// Tables of a run bound, checked as a flow checks a table site.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct RunTable {
    pub table_rva: u32,
    /// 0 without an index table.
    pub index_rva: u32,
    /// Entries of the address table.
    pub entries: u32,
}

/// Checks the tables of the bound of `run` with the rules of a table site of
/// a flow (`Builder::read_site` and its conflicts). The index and address
/// tables lie in file-backed bytes of the jump's section, relocated when the
/// image has relocations, apart from each other and from the instructions of
/// the run, and every reached entry points at executable code that is not
/// inside an instruction of the run nor in the tables. Work is charged to
/// `budget` before each read, at the rates of the flow.
pub(crate) fn run_table(
    image: &PeView<'_>,
    relocations: &RelocationIndex,
    run: &[Instruction],
    bound: &RunBound,
    budget: &mut Budget,
) -> crate::Result<Result<RunTable, UnresolvedReason>> {
    let (Some(jump), Some(chain)) = (run.last(), run.get(bound.chain)) else {
        return Ok(Err(UnresolvedReason::JumpTableNoBound));
    };
    let Some(form) = table_form(jump) else {
        return Ok(Err(UnresolvedReason::JumpTableNoBound));
    };
    let base = image.image_base().0;
    let rva_of = |va: u64| va.checked_sub(base).and_then(|rva| u32::try_from(rva).ok());
    let (Some(site), Some(chain_rva)) = (rva_of(jump.address.0), rva_of(chain.address.0)) else {
        return Ok(Err(UnresolvedReason::JumpTableNoBound));
    };
    let site_end = site + u32::from(jump.len);
    let site_section = image.section_at(Rva(site)).map(|section| section.rva);
    let check_relocation = match relocations.state {
        RelocationState::Absent => false,
        RelocationState::Complete => true,
        RelocationState::Partial | RelocationState::Invalid => {
            return Ok(Err(UnresolvedReason::JumpTableUnrelocated));
        }
    };
    if check_relocation && !relocations.relocated(site_end - 4) {
        return Ok(Err(UnresolvedReason::JumpTableUnrelocated));
    }
    let data_rva = |va: u32| image.va_to_rva(Va(u64::from(va))).map(|rva| rva.0);
    let mut referenced = [u64::MAX; 4];
    let mut index_range = None;
    let entries = if let Some((index_va, field)) = bound.index {
        budget.work(u64::from(bound.count).div_ceil(INDEX_BYTES_PER_WORK))?;
        if check_relocation && !rva_of(u64::from(field)).is_some_and(|f| relocations.relocated(f)) {
            return Ok(Err(UnresolvedReason::JumpTableUnrelocated));
        }
        let Some(index_rva) = data_rva(index_va) else {
            return Ok(Err(UnresolvedReason::JumpTableUnbacked));
        };
        let bytes = match table_bytes(image, index_rva, bound.count, site_section) {
            Ok(bytes) => bytes,
            Err(reason) => return Ok(Err(reason)),
        };
        referenced = [0; 4];
        for &byte in bytes {
            referenced[usize::from(byte / 64)] |= 1 << (byte % 64);
        }
        index_range = Some((index_rva, index_rva + bound.count));
        u32::from(bytes.iter().copied().max().unwrap_or(0)) + 1
    } else {
        bound.count
    };
    budget.work(u64::from(entries).saturating_mul(TABLE_ENTRY_WORK))?;
    let Some(table_rva) = data_rva(form.disp()) else {
        return Ok(Err(UnresolvedReason::JumpTableUnbacked));
    };
    let Some(size) = entries.checked_mul(4) else {
        return Ok(Err(UnresolvedReason::JumpTableTooLarge));
    };
    let bytes = match table_bytes(image, table_rva, size, site_section) {
        Ok(bytes) => bytes,
        Err(reason) => return Ok(Err(reason)),
    };
    let table_range = (table_rva, table_rva + size);
    let meets = |(start, end): (u32, u32), (low, high): (u32, u32)| start < high && low < end;
    // The tables against each other and against the run from the chain on.
    if index_range.is_some_and(|range| meets(range, table_range))
        || meets(table_range, (chain_rva, site_end))
        || index_range.is_some_and(|range| meets(range, (chain_rva, site_end)))
    {
        return Ok(Err(UnresolvedReason::JumpTableOverlap));
    }
    let in_tables = |rva: u32| {
        meets((rva, rva + 1), table_range)
            || index_range.is_some_and(|range| meets((rva, rva + 1), range))
    };
    let run_start = run.first().and_then(|first| rva_of(first.address.0));
    let inside_run = |rva: u32| {
        run.iter().any(|instruction| {
            rva_of(instruction.address.0)
                .is_some_and(|start| start < rva && rva < start + u32::from(instruction.len))
        })
    };
    for (entry, chunk) in bytes.as_chunks::<4>().0.iter().enumerate() {
        if check_relocation && !relocations.relocated(table_rva + entry as u32 * 4) {
            return Ok(Err(UnresolvedReason::JumpTableUnrelocated));
        }
        if entry < 256 && referenced[entry / 64] & (1 << (entry % 64)) == 0 {
            continue;
        }
        let va = Va(u64::from(u32::from_le_bytes(*chunk)));
        let Some(rva) = image.va_to_rva(va) else {
            return Ok(Err(UnresolvedReason::JumpTableTargetInvalid));
        };
        // Only an address between the instructions of the run may be inside one.
        let near = run_start.is_none_or(|start| start <= rva.0) && rva.0 < site_end;
        if near {
            budget.work(run.len() as u64)?;
        }
        if !matches!(image.code_class(va), crate::CodeClass::Code)
            || in_tables(rva.0)
            || (near && inside_run(rva.0))
        {
            return Ok(Err(UnresolvedReason::JumpTableTargetInvalid));
        }
    }
    Ok(Ok(RunTable {
        table_rva,
        index_rva: index_range.map_or(0, |(start, _)| start),
        entries,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The runs that `starts` end and begin, joined, with the work paid.
    fn join(list: &mut [u32], starts: &[usize]) -> (bool, u64) {
        let mut breaks = Breaks::default();
        starts.iter().for_each(|&start| breaks.add(start));
        let mut budget = Budget::default();
        crate::LOOKED.set(0);
        let joined = breaks.join(list, &mut budget).unwrap();
        assert!(crate::LOOKED.get() <= budget.used().work);
        (joined, budget.used().work)
    }

    #[test]
    fn a_run_pays_for_its_searches_and_for_what_it_moves() {
        let mut list: Vec<u32> = (10..17).chain(0..7).collect();
        assert_eq!(join(&mut list, &[7]), (true, 2 * search_work(7) + 14));
        assert!(list.is_sorted());
        // One that starts with the last value is already in its place.
        let mut list = vec![1, 5, 5, 9];
        assert_eq!(join(&mut list, &[2]), (true, search_work(2)));
        // What is not below the item above stays, and is searched for again.
        let mut list = vec![1, 5, 2, 5];
        let paid = 2 * search_work(2) + 2 + search_work(3);
        assert_eq!(join(&mut list, &[2]), (true, paid));
        assert_eq!(list, [1, 2, 5, 5]);
    }

    #[test]
    fn runs_that_take_too_many_moves_are_left_to_a_sort() {
        // Every odd number but the last goes between two even ones.
        let most = Breaks::MOST as u32;
        for (evens, joins) in [(most + 1, true), (most + 2, false)] {
            let mut list: Vec<u32> = (0..evens).map(|at| 2 * at).collect();
            list.extend((0..evens).map(|at| 2 * at + 1));
            assert_eq!(join(&mut list, &[evens as usize]).0, joins);
            assert_eq!(list.is_sorted(), joins);
            list.sort_unstable();
            assert!(list.into_iter().eq(0..2 * evens));
        }
    }
}
