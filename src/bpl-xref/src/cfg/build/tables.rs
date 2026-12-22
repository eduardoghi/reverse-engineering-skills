//! Jump tables of Pascal `case` statements.
//!
//! Tables are recognized from the kept instruction set of a recovery round and
//! recomputed from scratch in every round. A table only exists while its site,
//! its bound chain and its bytes are consistent with the kept set, so a
//! structure whose evidence disappears contributes no successor and no
//! `DataRange` to the next round.

use std::hash::{Hash, Hasher};

use iced_x86::{Code, ConditionCode, FlowControl, Mnemonic};

use super::rounds::{MAX_INSTRUCTION_BYTES, Resolution, StructureState};
use super::*;
use crate::symbols::{Relocations, TableState as RelocationState};
use crate::x86::{CodeSize, Instruction, MemorySize, OperandKind, Register};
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
        // The capacity stays at the reserved bound. Shrinking would copy the
        // index while both buffers are live.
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

    /// Whether every absolute address must carry a relocation, or `None`
    /// when the relocation directory is damaged.
    pub(super) fn required(&self) -> Option<bool> {
        match self.state {
            RelocationState::Absent => Some(false),
            RelocationState::Complete => Some(true),
            RelocationState::Partial | RelocationState::Invalid => None,
        }
    }

    pub(super) fn relocated(&self, rva: u32) -> bool {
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

/// Jump tables of a round. Two sets are equal when every record (site,
/// reason, descriptor, targets and confirmation) is equal.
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

    pub(super) fn hash_into(&self, hasher: &mut impl Hasher) {
        for record in &self.records {
            TableRecord {
                first: 0,
                ..*record
            }
            .hash(hasher);
            self.targets(record).hash(hasher);
        }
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

    /// Temporary bytes charged for the set.
    pub(super) fn bytes(&self) -> u64 {
        self.bytes
    }

    fn data_bytes(&self) -> u64 {
        self.records.capacity() as u64 * size_of::<TableRecord>() as u64
            + self.targets.capacity() as u64 * 4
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

enum Phase {
    /// Walking back from the jump to the conditional branch.
    BeforeBranch,
    /// Between the conditional branch and its comparison.
    AfterBranch { inclusive: bool, default_rva: u32 },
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

    /// Recognizes every kept table site against the kept set.
    pub(super) fn recognize_tables(
        &mut self,
        resolution: &Resolution,
        current: &StructureState,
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
        current: &StructureState,
        decoder: &mut Decoder<'_>,
        sites: &[usize],
        mut set: TableSet,
    ) -> Result<TableSet, CfgStop> {
        let incoming = self.incoming(resolution, current)?;
        let relocations = match self.budget.take_relocations(self.image) {
            Ok(relocations) => relocations,
            Err(stop) => {
                drop(incoming.0);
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
        drop(incoming.0);
        self.temp_release(incoming.1);
        set.bytes = set.data_bytes();
        if let Err(stop) =
            result.and_then(|()| self.check_conflicts(resolution, &current.tables, &mut set))
        {
            self.drop_table_set(set);
            return Err(stop);
        }
        Ok(set)
    }

    /// Instructions that some kept instruction, structure or the entry
    /// reaches by a transfer, sorted. A bound chain must not contain them.
    /// They include the targets of the jumps and calls that leave for another
    /// function, when they lie between the instructions of the flow.
    fn incoming(
        &mut self,
        resolution: &Resolution,
        current: &StructureState,
    ) -> Result<(Vec<u32>, u64), CfgStop> {
        let mut targets = Vec::new();
        let mut bytes = 0u64;
        let mut push = |builder: &mut Self, target: u32| {
            push_accounted(&mut targets, target, builder.budget, &mut bytes)
        };
        let mut result = push(self, self.start_rva);
        let within = self.start_rva..=resolution.keys.last().copied().unwrap_or(0);
        for index in 0..resolution.keys.len() {
            if result.is_err() {
                break;
            }
            if !resolution.kept[index] {
                continue;
            }
            let record = &resolution.records[index];
            let left_for = || record.left_for().filter(|target| within.contains(target));
            if let Some(target) = record.followed_branch().or_else(left_for) {
                result = push(self, target);
            }
        }
        for target in current.targets() {
            if result.is_ok() {
                result = push(self, target);
            }
        }
        if let Err(stop) = result {
            drop(targets);
            self.budget.release_temp(bytes, FaultSite::JumpTables);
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
            selector: bound.selector,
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
                            if index_table.is_some() || narrow.is_some_and(is_high_byte) {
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
                            if index_table.is_some()
                                || narrow.is_some()
                                || !self.fills_mask(
                                    resolution,
                                    previous,
                                    Masked::new(needed, mask),
                                    remaining - 1,
                                    decoder,
                                )?
                            {
                                return Ok(Err(UnresolvedReason::JumpTableAmbiguousBound));
                            }
                            return Ok(Ok(Bound {
                                count: u64::from(mask) + 1,
                                default_rva: 0,
                                index: None,
                                chain_start: previous_rva,
                                selector: needed,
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
                        let count = if inclusive {
                            u64::from(value) + 1
                        } else {
                            u64::from(value)
                        };
                        if width_bounds(count, compared, narrow) || (low_byte_load && count > 256) {
                            return Ok(Err(UnresolvedReason::JumpTableAmbiguousBound));
                        }
                        return Ok(Ok(Bound {
                            count,
                            default_rva,
                            index: index_table,
                            chain_start: previous_rva,
                            selector: compared,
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

    /// Whether every value that the mask at `from` admits may reach it. The
    /// fallthrough chain above the mask, for at most `steps` kept
    /// instructions, must lead to the birth of the masked value or to the
    /// entry, where any value may arrive, with nothing on the way that may
    /// exclude one. One such path is enough, since what another path brings to
    /// the mask is among the values that it admits.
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
                return Ok(value.cuts(4));
            }
            if left == 0 {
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
            match value.above(&instruction) {
                Above::Kept => current = previous,
                Above::Born => return Ok(true),
                Above::Limited => break,
            }
        }
        Ok(false)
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

pub(super) fn intersects_kept(resolution: &Resolution, start: u32, end: u32) -> bool {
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

/// Whether the zero extension that reads the selector from `narrow` keeps it
/// from taking each of the `count` values that the comparison of `compared`
/// admits, or is what limits it. The extension keeps the values of a 32-bit
/// register only while they fit the low part that it reads, and never when it
/// reads a high byte. A comparison of `narrow` itself with its largest value
/// excludes none.
fn width_bounds(count: u64, compared: Register, narrow: Option<Register>) -> bool {
    narrow.is_some_and(|narrow| {
        let values = 1u64 << (narrow.size() * 8);
        if compared == narrow {
            count == values
        } else {
            count > values || is_high_byte(narrow)
        }
    })
}

/// The value that `and register, 2^k-1` cuts, followed back from the mask.
/// The mask bounds the selector, but its count is the size of a table only
/// when every value that it admits may reach it, which a test before the mask
/// or a value with less than `k` free bits prevents.
struct Masked {
    /// 32-bit register that holds the value.
    register: Register,
    /// How many of its low bits decide the masked value.
    bits: u32,
}

/// What an instruction before a mask does to the values that reach it.
enum Above {
    /// Every pattern of the bits that count still comes from some value.
    Kept,
    /// The value is born there, with any pattern in the bits that count.
    Born,
    /// It may leave some pattern out.
    Limited,
}

impl Masked {
    fn new(register: Register, mask: u32) -> Self {
        Self {
            register,
            bits: mask.count_ones(),
        }
    }

    /// Whether the mask cuts some bit of a value of `size` bytes in the
    /// register. A mask that keeps the whole value is a zero extension, and
    /// the width bounds it. The low bits of the stack pointer are not free.
    fn cuts(&self, size: usize) -> bool {
        self.register != Register::ESP && (self.bits as usize) < size * 8
    }

    fn born(&self, size: usize) -> Above {
        if self.cuts(size) {
            Above::Born
        } else {
            Above::Limited
        }
    }

    /// Steps back over `instruction`, which runs right before.
    fn above(&mut self, instruction: &Instruction) -> Above {
        match instruction.flow {
            FlowControl::Next => {}
            // The result of the call.
            FlowControl::Call | FlowControl::IndirectCall if self.register == Register::EAX => {
                return self.born(4);
            }
            _ => return Above::Limited,
        }
        // It traps when the value is out of the limits in memory.
        if instruction.mnemonic == Mnemonic::Bound {
            return Above::Limited;
        }
        if !instruction.access.write_gpr.contains(self.register) {
            return Above::Kept;
        }
        let operands = instruction.operands();
        let source = operands.get(1).map(|operand| operand.kind);
        let destination = match operands.first().map(|operand| operand.kind) {
            Some(OperandKind::Register(register))
                if register.full_register32() == self.register && !is_high_byte(register) =>
            {
                register
            }
            _ => return Above::Limited,
        };
        match (instruction.mnemonic, source) {
            (
                Mnemonic::Mov | Mnemonic::Movzx | Mnemonic::Movsx,
                Some(OperandKind::Memory(memory)),
            ) => return self.born(memory.size.size().min(destination.size())),
            _ if !destination.is_gpr32() => return Above::Limited,
            (
                Mnemonic::Mov | Mnemonic::Movzx | Mnemonic::Movsx,
                Some(OperandKind::Register(source)),
            ) if source.is_gpr() && !is_high_byte(source) && self.cuts(source.size()) => {
                self.register = source.full_register32();
            }
            (Mnemonic::Lea, Some(OperandKind::Memory(memory)))
                if memory.base.is_gpr32() && memory.index == Register::None =>
            {
                self.register = memory.base;
            }
            (Mnemonic::Shr | Mnemonic::Sar, Some(OperandKind::Immediate { value, .. })) => {
                self.bits += value & 0x1f;
            }
            (Mnemonic::Add | Mnemonic::Sub, Some(OperandKind::Immediate { .. }))
            | (Mnemonic::Inc | Mnemonic::Dec | Mnemonic::Neg | Mnemonic::Not, None) => {}
            _ => return Above::Limited,
        }
        Above::Kept
    }
}

fn is_high_byte(register: Register) -> bool {
    matches!(
        register,
        Register::AH | Register::CH | Register::DH | Register::BH
    )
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

/// Bound of a jump table read from a straight run of instructions.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct RunBound {
    /// Every selector value that reaches the jump is in `0..count`.
    pub count: u32,
    /// Target of the bound check, 0 for a mask bound.
    pub default_va: u32,
    /// Address of the index table and of the displacement field that holds
    /// it.
    pub index: Option<(u32, u32)>,
    /// Position in the run of the comparison or the mask.
    pub chain: usize,
    /// Position in the run of the comparison, or of the instruction where the
    /// value that the mask cuts is born. `None` when the run does not hold
    /// it, so a test that the run does not show may bound the value further.
    pub origin: Option<usize>,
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
/// bytes, never proven to dominate the jump.
pub(crate) fn run_bound(run: &[Instruction]) -> Result<RunBound, UnresolvedReason> {
    let Some(jump) = run.last() else {
        return Err(UnresolvedReason::JumpTableNoBound);
    };
    let Some(form) = table_form(jump) else {
        return Err(UnresolvedReason::JumpTableNoBound);
    };
    let mut needed = form.index;
    let mut narrow: Option<Register> = None;
    let mut index_table: Option<(u32, u32)> = None;
    let mut low_byte_load = false;
    let mut phase = Phase::BeforeBranch;
    let mut current = run.len() - 1;
    let bound = loop {
        let step = (run.len() - current) as u32;
        if step >= MAX_BOUND_CHAIN {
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
        let remaining = MAX_BOUND_CHAIN - step;
        let stopped = |before_branch: bool, needed: Register| {
            if !before_branch || run_bound_evidence(run, previous, needed, remaining) {
                UnresolvedReason::JumpTableAmbiguousBound
            } else {
                UnresolvedReason::JumpTableNoBound
            }
        };
        let current_va = run[current].address.0 as u32;
        current = previous;
        match phase {
            Phase::BeforeBranch => {
                if instruction.flow == FlowControl::ConditionalBranch {
                    let inclusive = match instruction.condition {
                        ConditionCode::a => true,
                        ConditionCode::ae => false,
                        _ => return Err(UnresolvedReason::JumpTableAmbiguousBound),
                    };
                    let Some(OperandKind::NearBranch { target, .. }) =
                        instruction.operands().first().map(|operand| operand.kind)
                    else {
                        return Err(UnresolvedReason::JumpTableAmbiguousBound);
                    };
                    // The run keeps the target as an address, not an RVA.
                    phase = Phase::AfterBranch {
                        inclusive,
                        default_rva: target,
                    };
                    continue;
                }
                if instruction.flow != FlowControl::Next {
                    return Err(stopped(true, needed));
                }
                if !writes_selector(instruction, needed, narrow) {
                    continue;
                }
                match transfer(instruction, needed) {
                    Transfer::Copy(_) | Transfer::Widen(_) if narrow.is_some() => {
                        return Err(stopped(true, needed));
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
                        if index_table.is_some() || narrow.is_some_and(is_high_byte) {
                            return Err(stopped(true, needed));
                        }
                        index_table = Some((table, current_va.saturating_sub(4)));
                        low_byte_load = low_byte;
                        narrow = None;
                        needed = source;
                    }
                    Transfer::Mask(mask) => {
                        if index_table.is_some() || narrow.is_some() {
                            return Err(UnresolvedReason::JumpTableAmbiguousBound);
                        }
                        break RunBound {
                            count: mask.saturating_add(1),
                            default_va: 0,
                            index: None,
                            chain: previous,
                            origin: run_birth(
                                run,
                                previous,
                                Masked::new(needed, mask),
                                remaining - 1,
                            )?,
                            selector: needed,
                        };
                    }
                    Transfer::Other => return Err(stopped(true, needed)),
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
                        return Err(UnresolvedReason::JumpTableAmbiguousBound);
                    };
                    if compared.full_register32() != needed.full_register32()
                        || (!compared.is_gpr32() && narrow != Some(compared))
                    {
                        return Err(UnresolvedReason::JumpTableAmbiguousBound);
                    }
                    let value = mask_to_width(value, compared);
                    let count = if inclusive {
                        u64::from(value) + 1
                    } else {
                        u64::from(value)
                    };
                    if width_bounds(count, compared, narrow) || (low_byte_load && count > 256) {
                        return Err(UnresolvedReason::JumpTableAmbiguousBound);
                    }
                    if count > u64::from(MAX_TABLE_ENTRIES) {
                        return Err(UnresolvedReason::JumpTableTooLarge);
                    }
                    break RunBound {
                        count: count as u32,
                        default_va: default_rva,
                        index: index_table,
                        chain: previous,
                        origin: Some(previous),
                        selector: compared,
                    };
                }
                if instruction.flow != FlowControl::Next
                    || instruction.access.modified_flags() != 0
                    || writes_selector(instruction, needed, narrow)
                {
                    return Err(UnresolvedReason::JumpTableAmbiguousBound);
                }
            }
        }
    };
    if bound.count == 0 {
        return Err(UnresolvedReason::JumpTableAmbiguousBound);
    }
    if bound.count > MAX_TABLE_ENTRIES {
        return Err(UnresolvedReason::JumpTableTooLarge);
    }
    Ok(bound)
}

/// `Builder::fills_mask` over a run, which shows no entry. Position where the
/// value that the mask at `from` cuts is born, `None` when the run does not
/// hold it within `steps` instructions.
fn run_birth(
    run: &[Instruction],
    from: usize,
    mut value: Masked,
    steps: u32,
) -> Result<Option<usize>, UnresolvedReason> {
    for (position, instruction) in run[..from].iter().enumerate().rev().take(steps as usize) {
        match value.above(instruction) {
            Above::Kept => {}
            Above::Born => return Ok(Some(position)),
            Above::Limited => return Err(UnresolvedReason::JumpTableAmbiguousBound),
        }
    }
    Ok(None)
}

/// `Builder::bound_evidence` over a run, from position `from` back.
fn run_bound_evidence(run: &[Instruction], from: usize, selector: Register, steps: u32) -> bool {
    let mut current = from;
    for _ in 0..steps {
        let instruction = &run[current];
        if instruction.flow == FlowControl::ConditionalBranch {
            return true;
        }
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
        if !matches!(image.code_class(va), crate::CodeClass::Code)
            || in_tables(rva.0)
            || inside_run(rva.0)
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
