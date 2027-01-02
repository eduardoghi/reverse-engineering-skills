//! Recovery rounds over the structural state of a flow.
//!
//! A round explores the closure of the entry and of the targets of the current
//! state, resolves overlaps with the structural successors and data ranges of
//! that state, and recognizes every enabled structure family again from the
//! kept set. Nothing recognized in an earlier round is reused.

use std::collections::hash_map::DefaultHasher;
use std::hash::Hasher;

use super::address_map::AddressMap;
use super::exceptions::FrameSet;
use super::overlap;
use super::region::Transfers;
use super::rtl::Mark;
use super::tables::{TableRecord, TableSet};
use super::*;
use crate::code_index::sort_bound;
use crate::strings::counted_sort_bound;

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

    /// Records of every family and what they hold, one unit each to read or to
    /// compare.
    pub(super) fn items(&self) -> u64 {
        self.tables.items() + self.frames.items()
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

    /// Whether every active table of `settled` is here, unchanged.
    fn keeps_tables(&self, settled: &Self) -> bool {
        settled.tables.active().all(|record| {
            let peer = self.tables.record(record.site);
            peer.is_some_and(|peer| self.tables.same(peer, &settled.tables, record))
        })
    }

    /// Whether every active table of `before` is still active, with no
    /// selector value less, and every active frame is unchanged.
    fn grows(&self, before: &Self) -> bool {
        let ends = |state: &Self, site: u32, bound: u32| {
            let low = i64::from(state.tables.low(site));
            (low, low + i64::from(bound))
        };
        let tables = before.tables.active().all(|record| {
            self.tables.record(record.site).is_some_and(|peer| {
                let (low, end) = ends(before, record.site, record.bound);
                let (now_low, now_end) = ends(self, record.site, peer.bound);
                peer.reason.is_none() && now_low <= low && now_end >= end
            })
        });
        tables
            && before.frames.active().all(|record| {
                let peer = self.frames.record(record.site);
                peer.is_some_and(|peer| self.frames.same(peer, &before.frames, record))
            })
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

/// What a round of the second phase leaves.
enum Extended {
    /// Another round has to look at the state, which grew.
    Grew,
    /// A fixed point.
    Settled,
    Refused,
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
    resolved: overlap::Resolved,
    bytes: u64,
}

/// How many decoded instructions each enabled family may read, kept or not.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) struct Candidates {
    pub table_sites: usize,
    pub frame_sites: usize,
    /// Direct jumps that the flow follows, which the frames read.
    pub jumps: usize,
    /// Instructions with a way into the flow ([`Decoded::way_in`]), which the
    /// tables read.
    pub ways: usize,
}

impl Candidates {
    fn of(record: &Decoded, options: FlowOptions) -> [bool; 4] {
        [
            options.include_jump_tables && record.table().is_some(),
            options.include_exceptions && record.mark == Mark::FrameOpen,
            options.include_exceptions && record.jumps(),
            options.include_jump_tables && record.way_in().is_some(),
        ]
    }

    pub fn add(&mut self, record: &Decoded, options: FlowOptions) {
        let [table, frame, jump, way] = Self::of(record, options);
        self.table_sites += usize::from(table);
        self.frame_sites += usize::from(frame);
        self.jumps += usize::from(jump);
        self.ways += usize::from(way);
    }

    fn remove(&mut self, record: &Decoded, options: FlowOptions) {
        let [table, frame, jump, way] = Self::of(record, options);
        self.table_sites -= usize::from(table);
        self.frame_sites -= usize::from(frame);
        self.jumps -= usize::from(jump);
        self.ways -= usize::from(way);
    }

    fn structures(&self) -> usize {
        self.table_sites + self.frame_sites
    }
}

/// The addresses of the kept instructions that the tables ask about. They are
/// where the instructions start and the ways into them, which a bound chain
/// must not contain. The ways in are the entry of the flow, the targets of its
/// transfers and structures, and the other addresses that its instructions
/// hold ([`Decoded::other_entry`]).
pub(super) enum Addresses {
    /// One bit for each byte of the flow.
    Maps {
        entries: AddressMap,
        starts: AddressMap,
    },
    /// Whether each candidate is a way in. The starts are searched in the
    /// resolution.
    Marks(Vec<bool>),
}

/// Where an address is among the kept instructions.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum KeptAt {
    Start,
    /// Past the first byte of an instruction.
    Inside,
    Outside,
}

/// What one pass over the kept set collects for the families that read it.
/// `addresses` is empty without a table site, and `jumps` without a frame.
pub(super) struct KeptScan {
    /// Candidates that are table sites.
    pub tables: Vec<usize>,
    /// Candidates that open a frame.
    pub frames: Vec<usize>,
    /// `(target, site)` of every direct jump, which a finally body may be
    /// entered from after its `push CONT`. In the order of the sites until the
    /// continuations of the finally frames sort them.
    pub jumps: Vec<(u32, u32)>,
    pub addresses: Addresses,
    /// What the regions read, only in the second phase of an extended flow.
    pub transfers: Option<Transfers>,
    bytes: u64,
}

impl KeptScan {
    /// Whether the candidate at `index` is a way into the kept instructions.
    pub(super) fn is_entry(&self, resolution: &Resolution, index: usize) -> bool {
        match &self.addresses {
            Addresses::Maps { entries, .. } => entries.contains(resolution.keys[index]),
            Addresses::Marks(marks) => marks[index],
        }
    }
}

#[cfg(test)]
thread_local! {
    /// Whether every scan builds the maps, instead of the form that it would
    /// choose.
    static MAPS: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

/// Runs `body` with every scan on the maps or on the marks.
#[cfg(test)]
pub(super) fn with_maps<T>(maps: bool, body: impl FnOnce() -> T) -> T {
    MAPS.with(|cell| cell.set(Some(maps)));
    let result = body();
    MAPS.with(|cell| cell.set(None));
    result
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

    /// The position of the kept instruction that starts at `rva`.
    pub(super) fn position(&self, rva: u32) -> Option<usize> {
        let found = self.keys.binary_search(&rva).ok();
        found.filter(|&index| self.kept[index])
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
        let mut current_summary = current.summary();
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
            if !self.structural_roots && self.candidates.structures() == 0 {
                return;
            }
            let (mut next, resolution) = match self.recognize_round(&current, decoder) {
                Ok(round) => round,
                Err(stop) => {
                    self.stop(stop);
                    return self.abandon(current);
                }
            };
            let compared = current.items().max(next.items());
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
                if self.can_extend(&current) {
                    self.extend(current, resolution, rounds, decoder, kind);
                } else {
                    self.settle_final(current, resolution);
                }
                return;
            }
            self.release_resolution(resolution);
            if let Err(stop) = self.budget.charge_reserved_work(next.items()) {
                self.stop(stop);
                self.drop_state(next);
                return self.abandon(current);
            }
            let summary = next.summary();
            if rounds >= MAX_RECOVERY_ROUNDS || history.contains(&summary) {
                self.reduce(current, next, decoder);
                return;
            }
            history.push(current_summary);
            current_summary = summary;
            self.drop_state(current);
            if let Err(stop) = self.set_structure_reserve(&next) {
                self.stop(stop);
                return self.abandon(next);
            }
            current = next;
        }
    }

    /// Whether the settled `state` leaves a site that a region may bound. It
    /// does not ask whether the request reads exception frames, because an
    /// extension without them runs and is always refused.
    fn can_extend(&self, state: &StructureState) -> bool {
        let lacks_bound =
            |record: &TableRecord| record.reason.is_some_and(UnresolvedReason::lacks_bound);
        self.extension.is_some() && state.tables.records.iter().any(lacks_bound)
    }

    /// Second phase of an extended flow. The rounds go on from the settled
    /// state with regions, and every state must keep what the one before
    /// accepted. The flow is the one of a fixed point that keeps every
    /// instruction of the first phase, if `finish` finds it exhaustive.
    /// Anything else is refused, with the flow of the last round that grew or
    /// an empty one. The flow of the first phase is another request.
    fn extend(
        &mut self,
        settled: StructureState,
        resolution: Resolution,
        rounds: u32,
        decoder: &mut Decoder<'_>,
        kind: WorkKind,
    ) {
        self.region_work = Some(region::MAX_FLOW_WORK);
        let outcome = self.extended(&settled, &resolution, rounds, decoder, kind);
        self.region_work = None;
        self.release_resolution(resolution);
        self.drop_state(settled);
        match outcome {
            Ok(Some((state, extended, ended))) => {
                self.end_extension(ended);
                self.settle_final(state, extended);
            }
            refused => {
                if let Err(stop) = refused {
                    self.stop(stop);
                }
                self.end_extension(Ended::Refused);
                self.withdrawn = Some(self.stop.unwrap_or(PartialReason::UnresolvedTarget));
            }
        }
    }

    fn extended(
        &mut self,
        settled: &StructureState,
        first: &Resolution,
        rounds: u32,
        decoder: &mut Decoder<'_>,
        kind: WorkKind,
    ) -> Result<Option<(StructureState, Resolution, Ended)>, CfgStop> {
        let mut state = self.intersect(settled, settled)?;
        let mut grown = None;
        let mut left = Ok(Extended::Grew);
        for round in rounds + 1..=MAX_RECOVERY_ROUNDS {
            self.metrics.recovery_rounds = round;
            left = self.extension_round(settled, first, &mut state, &mut grown, decoder, kind);
            if !matches!(left, Ok(Extended::Grew)) {
                break;
            }
        }
        let ended = match left {
            Ok(Extended::Settled) => Ended::Accepted,
            Ok(Extended::Grew) => {
                self.come_to(CfgResource::RecoveryRounds);
                Ended::Refused
            }
            _ => Ended::Refused,
        };
        if let Some(resolution) = grown {
            // A refused flow still shows where its start may go. The tables that
            // it followed are in the bytes, and only their size is not proven.
            if left.is_ok() {
                return Ok(Some((state, resolution, ended)));
            }
            self.release_resolution(resolution);
        }
        self.drop_state(state);
        left.map(|_| None)
    }

    /// One round of the second phase. `state` is what the kept set `grown`
    /// was resolved with, and `None` there is the kept set of the first
    /// phase.
    fn extension_round(
        &mut self,
        settled: &StructureState,
        first: &Resolution,
        state: &mut StructureState,
        grown: &mut Option<Resolution>,
        decoder: &mut Decoder<'_>,
        kind: WorkKind,
    ) -> Result<Extended, CfgStop> {
        let seen = grown.as_ref().unwrap_or(first);
        if !self.returns_from_calls(seen)? {
            return Ok(Extended::Refused);
        }
        let mut next = self.recognize_state(seen, state, decoder)?;
        if let Err(stop) = self.charge_comparisons(settled, state, &next) {
            self.drop_state(next);
            return Err(stop);
        }
        if next == *state && !next.reject_unconfirmed() {
            let limits = match grown {
                Some(_) => Ok(()),
                None => self.keep_limits(settled, &next),
            };
            self.drop_state(next);
            limits?;
            // Without a kept set of its own, the regions bounded nothing.
            let holds = match grown {
                Some(grown) => self.keeps_all(first, grown)?,
                None => false,
            };
            return Ok(if holds {
                Extended::Settled
            } else {
                Extended::Refused
            });
        }
        // A region that gives no table changes nothing, not even the reason
        // of the site.
        let news =
            grown.is_some() || next.tables.active().count() != settled.tables.active().count();
        if !news || !next.keeps_tables(settled) || !next.grows(state) {
            let limits = match grown {
                Some(_) => Ok(()),
                None => self.keep_limits(settled, &next),
            };
            self.drop_state(next);
            return limits.map(|()| Extended::Refused);
        }
        self.drop_state(std::mem::replace(state, next));
        if let Some(old) = grown.take() {
            self.release_resolution(old);
        }
        self.set_structure_reserve(state)?;
        self.enqueue_roots(state);
        self.decode(decoder, kind);
        if self.stop.is_some() {
            return Ok(Extended::Refused);
        }
        let structure = self.structure(state)?;
        let resolved = self.resolve_kept(&structure);
        self.release_structure(structure);
        *grown = Some(resolved?);
        Ok(Extended::Grew)
    }

    /// Keeps the limits of the regions of `next`, the first round, that no chain
    /// of `settled` came to. A refused extension without a flow has no other place
    /// for them.
    fn keep_limits(
        &mut self,
        settled: &StructureState,
        next: &StructureState,
    ) -> Result<(), CfgStop> {
        let Some(extension) = self.extension.as_mut().filter(|of| of.limit.is_some()) else {
            return Ok(());
        };
        let (first, records) = (&settled.tables, &next.tables.records);
        let search = search_work(first.records.len());
        self.budget
            .charge_reserved_work((records.len() as u64).saturating_mul(1 + search))?;
        for record in records {
            let by_chain = |of: &TableRecord| of.limit.is_some();
            if let Some(limit) = record.limit
                && !first.record(record.site).is_some_and(by_chain)
            {
                let limit = (record.site, limit);
                push_accounted(
                    &mut extension.limits,
                    limit,
                    self.budget,
                    &mut self.temp_bytes,
                )?;
            }
        }
        Ok(())
    }

    /// Pays the comparisons of a round, `next == state`,
    /// `next.keeps_tables(settled)` and `next.grows(state)`.
    fn charge_comparisons(
        &mut self,
        settled: &StructureState,
        state: &StructureState,
        next: &StructureState,
    ) -> Result<(), CfgStop> {
        let read = settled.items() + 2 * state.items() + next.items();
        // A record is looked for in the other state, and its bound in both.
        let found = search_work(next.records().max(state.records()));
        let looks = ((settled.records() + state.records()) as u64).saturating_mul(3 * found);
        self.budget.charge_reserved_work(
            read.saturating_add(looks)
                .saturating_mul(STATE_COMPARE_WORK),
        )
    }

    /// Whether every instruction kept in `first` is kept in `second`, whose
    /// candidates hold the ones of `first`.
    fn keeps_all(&mut self, first: &Resolution, second: &Resolution) -> Result<bool, CfgStop> {
        let read = (first.keys.len() + second.keys.len()) as u64;
        self.budget
            .charge_reserved_work(read.saturating_mul(STRUCTURE_SCAN_WORK))?;
        let mut peers = second.keys.iter().zip(&second.kept);
        Ok(first
            .keys
            .iter()
            .zip(&first.kept)
            .filter(|&(_, &kept)| kept)
            .all(|(key, _)| peers.any(|(peer, &kept)| peer == key && kept)))
    }

    /// Whether no kept call is one that the flow takes as never returning.
    fn returns_from_calls(&mut self, resolution: &Resolution) -> Result<bool, CfgStop> {
        let read = resolution.keys.len() as u64;
        self.budget
            .charge_reserved_work(read.saturating_mul(STRUCTURE_SCAN_WORK))?;
        let mut records = resolution.records.iter().zip(&resolution.kept);
        Ok(!records.any(|(record, &kept)| kept && record.mark == Mark::NoReturn))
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
    pub(super) fn reduce(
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
            if let Err(stop) = self.budget.charge_reserved_work(narrowed.items()) {
                self.release_resolution(resolution);
                self.drop_state(narrowed);
                self.stop(stop);
                return self.abandon(reduced);
            }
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

    pub(super) fn enqueue_roots(&mut self, state: &StructureState) {
        for target in state.targets() {
            if target >= self.start_rva && target < self.end_rva {
                self.structural_roots = true;
                self.enqueue(target);
            }
        }
    }

    /// Resolution with the structures of `current`, and the structures
    /// recognized from its kept set.
    pub(super) fn recognize_round(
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

    /// What the families read of the kept set. The one pass, the maps and what
    /// it holds are charged before them, and so is the search that marks each
    /// way in when there is no map.
    ///
    /// The maps grow with the distance between the blocks. They are built when
    /// clearing them costs at most the pass over the instructions or the
    /// searches that they save, one for each way in and one more for each
    /// target, which the check of its table asks about.
    pub(super) fn scan_kept(
        &mut self,
        resolution: &Resolution,
        current: &StructureState,
    ) -> Result<KeptScan, CfgStop> {
        let Candidates {
            table_sites,
            frame_sites,
            jumps,
            ways,
        } = self.candidates;
        let jumps = if frame_sites > 0 { jumps } else { 0 };
        let pass =
            (resolution.keys.len() as u64 + current.items()).saturating_mul(STRUCTURE_SCAN_WORK);
        let (mut words, mut marks) = (0, 0);
        if table_sites > 0 {
            let last = resolution.keys.last().copied().unwrap_or(0);
            words = AddressMap::words(self.start_rva, last.saturating_add(1));
            let searches = (1 + ways as u64 + 2 * current.items())
                .saturating_mul(search_work(resolution.keys.len()));
            let maps = 2 * words <= pass.max(searches);
            #[cfg(test)]
            let maps = MAPS.with(std::cell::Cell::get).unwrap_or(maps);
            if !maps {
                (words, marks) = (0, resolution.keys.len());
            }
        }
        let bytes = 2 * AddressMap::bytes(words)
            + (marks
                + (table_sites + frame_sites) * size_of::<usize>()
                + jumps * size_of::<(u32, u32)>()) as u64;
        self.temp_reserve(bytes)?;
        let work = pass.saturating_add(2 * words);
        if let Err(stop) = self.budget.charge_reserved_work(work) {
            self.temp_release(bytes);
            return Err(stop);
        }
        let mut scan = KeptScan {
            tables: Vec::with_capacity(table_sites),
            frames: Vec::with_capacity(frame_sites),
            jumps: Vec::with_capacity(jumps),
            addresses: if words > 0 {
                Addresses::Maps {
                    entries: AddressMap::new(self.start_rva, words),
                    starts: AddressMap::new(self.start_rva, words),
                }
            } else {
                Addresses::Marks(vec![false; marks])
            },
            transfers: None,
            bytes,
        };
        let filled = self.fill_scan(&mut scan, resolution, current);
        match filled.and_then(|()| self.list_transfers(&mut scan, resolution, current)) {
            Ok(()) => Ok(scan),
            Err(stop) => {
                self.drop_scan(scan);
                Err(stop)
            }
        }
    }

    fn fill_scan(
        &mut self,
        scan: &mut KeptScan,
        resolution: &Resolution,
        current: &StructureState,
    ) -> Result<(), CfgStop> {
        let tables = self.candidates.table_sites > 0;
        let frames = self.candidates.frame_sites > 0;
        for (index, (&key, record)) in resolution.keys.iter().zip(&resolution.records).enumerate() {
            if !resolution.kept[index] {
                continue;
            }
            if tables {
                if let Addresses::Maps { starts, .. } = &mut scan.addresses {
                    starts.insert(key);
                }
                if let Some(target) = record.way_in() {
                    self.enter(scan, resolution, target)?;
                }
                if record.table().is_some() {
                    scan.tables.push(index);
                }
            }
            if frames {
                if record.mark == Mark::FrameOpen {
                    scan.frames.push(index);
                }
                if record.jumps()
                    && let Some(target) = record.followed_branch()
                {
                    scan.jumps.push((target, key));
                }
            }
        }
        if tables {
            for target in current.targets().chain([self.start_rva]) {
                self.enter(scan, resolution, target)?;
            }
        }
        Ok(())
    }

    /// Records `target` as a way into the instructions.
    fn enter(
        &mut self,
        scan: &mut KeptScan,
        resolution: &Resolution,
        target: u32,
    ) -> Result<(), CfgStop> {
        match &mut scan.addresses {
            Addresses::Maps { entries, .. } => entries.insert(target),
            Addresses::Marks(marks) => {
                let keys = &resolution.keys;
                if keys.last().is_none_or(|&last| target > last) || target < self.start_rva {
                    return Ok(());
                }
                self.budget.charge_reserved_work(search_work(keys.len()))?;
                if let Ok(index) = keys.binary_search(&target) {
                    marks[index] = true;
                }
            }
        }
        Ok(())
    }

    /// Where `address` is among the kept instructions, which do not overlap.
    /// The last one that starts before it is the only one that may hold it.
    pub(super) fn kept_at(
        &mut self,
        resolution: &Resolution,
        scan: &KeptScan,
        address: u32,
    ) -> Result<KeptAt, CfgStop> {
        let keys = &resolution.keys;
        let search = search_work(keys.len());
        let below = if let Addresses::Maps { starts, .. } = &scan.addresses {
            if starts.contains(address) {
                return Ok(KeptAt::Start);
            }
            let Some(below) = starts.last_before(address, MAX_INSTRUCTION_BYTES) else {
                return Ok(KeptAt::Outside);
            };
            self.budget.charge_reserved_work(search)?;
            keys.binary_search(&below).ok()
        } else {
            self.budget.charge_reserved_work(search)?;
            let after = keys.partition_point(|&key| key <= address);
            let near = |index: &usize| address - keys[*index] < MAX_INSTRUCTION_BYTES;
            let Some(last) = after.checked_sub(1).filter(near) else {
                return Ok(KeptAt::Outside);
            };
            if resolution.kept[last] && keys[last] == address {
                return Ok(KeptAt::Start);
            }
            self.budget
                .charge_reserved_work(u64::from(MAX_INSTRUCTION_BYTES))?;
            (0..after)
                .rev()
                .take_while(near)
                .find(|&index| resolution.kept[index])
        };
        let holds = below.is_some_and(|it| resolution.records[it].end(keys[it]) > address);
        Ok(if holds {
            KeptAt::Inside
        } else {
            KeptAt::Outside
        })
    }

    pub(super) fn drop_scan(&mut self, scan: KeptScan) {
        let bytes = scan.bytes + scan.transfers.as_ref().map_or(0, Transfers::bytes);
        drop(scan);
        self.temp_release(bytes);
    }

    /// Every enabled family, recognized from the kept set of `resolution`.
    fn recognize_state(
        &mut self,
        resolution: &Resolution,
        current: &StructureState,
        decoder: &mut Decoder<'_>,
    ) -> Result<StructureState, CfgStop> {
        if self.candidates.structures() == 0 {
            return Ok(StructureState::default());
        }
        let mut scan = self.scan_kept(resolution, current)?;
        let recognized = self.recognize_scanned(resolution, current, &mut scan, decoder);
        self.drop_scan(scan);
        let mut state = recognized?;
        if let Err(stop) = self.structure_conflicts(&mut state) {
            self.drop_state(state);
            return Err(stop);
        }
        Ok(state)
    }

    fn recognize_scanned(
        &mut self,
        resolution: &Resolution,
        current: &StructureState,
        scan: &mut KeptScan,
        decoder: &mut Decoder<'_>,
    ) -> Result<StructureState, CfgStop> {
        let tables = self.recognize_tables(resolution, &current.tables, scan, decoder)?;
        match self.recognize_frames(resolution, &current.frames, scan) {
            Ok(frames) => Ok(StructureState { tables, frames }),
            Err(stop) => {
                self.drop_table_set(tables);
                Err(stop)
            }
        }
    }

    pub(super) fn structure(&mut self, state: &StructureState) -> Result<Structure, CfgStop> {
        let mut structure = Structure::empty();
        let filled = self.fill_structure(state, &mut structure);
        structure.bytes = (structure.successors.capacity() * size_of::<(u32, u32)>()
            + structure.ranges.capacity() * size_of::<(u32, u32, u32)>())
            as u64;
        let sorted = filled
            .and_then(|()| self.sort_unless_sorted(&mut structure.successors))
            .and_then(|()| self.sort_unless_sorted(&mut structure.ranges));
        if let Err(stop) = sorted {
            self.release_structure(structure);
            return Err(stop);
        }
        Ok(structure)
    }

    /// Sorts `items`, which often are in order already. The comparison of each
    /// one with the next, and the sort when it runs, are charged before them.
    pub(super) fn sort_unless_sorted<T: Ord>(&mut self, items: &mut [T]) -> Result<(), CfgStop> {
        if items.len() < 2 {
            return Ok(());
        }
        self.budget.charge_reserved_work(items.len() as u64)?;
        if items.is_sorted() {
            return Ok(());
        }
        self.sort_paid(items)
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
    pub(super) fn intersect(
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
    pub(super) fn set_structure_reserve(&mut self, state: &StructureState) -> Result<(), CfgStop> {
        let mut work = 0u64;
        let mut temp = 0u64;
        let mut points = 0;
        let mut ranges = 0usize;
        for record in state.tables.active() {
            let targets = u64::from(record.count);
            // The table, and the one of its indexes.
            ranges += 2;
            work = work
                .saturating_add(FINISH_WORK_PER_TABLE)
                .saturating_add(EDGE_WORK.saturating_mul(targets));
            temp = temp
                .saturating_add(FINISH_TEMP_PER_TABLE)
                .saturating_add(FINISH_TEMP_PER_TABLE_TARGET.saturating_mul(targets));
        }
        for record in state.frames.active() {
            let targets = u64::from(record.count) + 1;
            points += record.points();
            ranges += 1;
            work = work
                .saturating_add(FINISH_WORK_PER_FRAME)
                .saturating_add(EDGE_WORK.saturating_mul(targets));
            temp = temp
                .saturating_add(FINISH_TEMP_PER_FRAME)
                .saturating_add(FINISH_TEMP_PER_FRAME_TARGET.saturating_mul(targets))
                .saturating_add(8 * u64::from(record.entry_count));
        }
        // `finish` lists the points of the frames, walks them with the blocks and
        // sorts them, which takes a pass over them and up to `sort_bound` more.
        let sort = sort_bound(points).map_err(CfgStop::Budget)?;
        work = work.saturating_add(3 * points as u64).saturating_add(sort);
        // It sorts the data ranges too.
        let sort = counted_sort_bound(ranges).map_err(CfgStop::Budget)?;
        work = work.saturating_add(sort);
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
        let bytes = overlap::temp_bytes(count as u64, structure.ranges.len() as u64);
        self.temp_reserve(bytes)?;
        let keys: Vec<u32> = self.decoded.keys().copied().collect();
        let records: Vec<Decoded> = self.decoded.values().copied().collect();
        let mut resolution = Resolution {
            kept: vec![false; count],
            excluded: vec![false; count],
            resolved: overlap::Resolved::Settled,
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

    fn settle(
        &mut self,
        resolution: &mut Resolution,
        structure: &Structure,
    ) -> Result<(), CfgStop> {
        let input = overlap::Input {
            keys: &resolution.keys,
            records: &resolution.records,
            end_rva: self.end_rva,
            start: resolution.keys.binary_search(&self.start_rva).ok(),
            structural: &structure.successors,
            ranges: &structure.ranges,
        };
        let mut host = ResolveHost {
            budget: self.budget,
            temp_bytes: &mut self.temp_bytes,
        };
        resolution.resolved = overlap::resolve(
            &input,
            &mut resolution.excluded,
            &mut resolution.kept,
            &mut host,
        )?;
        Ok(())
    }

    /// Removes unreachable candidates and records rejected ones, as the
    /// resolution without structures does. The two passes and the insertions
    /// are charged before they run, and a set that is kept whole needs none.
    pub(super) fn apply_resolution(&mut self, resolution: Resolution) -> Result<(), CfgStop> {
        let result = self.apply_kept(&resolution);
        self.release_resolution(resolution);
        result
    }

    pub(super) fn apply_kept(&mut self, resolution: &Resolution) -> Result<(), CfgStop> {
        // The candidates are the decoded instructions, in the same order.
        debug_assert_eq!(self.decoded.len(), resolution.keys.len());
        self.unrepaired = resolution.resolved == overlap::Resolved::Unrepaired;
        if resolution.resolved == overlap::Resolved::Whole {
            self.metrics.overlap_conflicts = 0;
            return Ok(());
        }
        let passes = (resolution.keys.len() as u64).saturating_mul(2);
        // `finish` holds this work for every flow, as the first pass of the
        // resolution.
        if self.budget.finishing() {
            self.budget.charge_work(passes, WorkKind::Construction)?;
        } else {
            self.budget.charge_reserved_work(passes)?;
        }
        let rejected = resolution.excluded.iter().filter(|&&out| out).count();
        if rejected > 0 {
            self.budget
                .charge_reserved_work(rejected as u64 * search_work(rejected))?;
        }
        self.temp_reserve((rejected as u64).saturating_mul(REJECTED_BYTES))?;
        let mut verdicts = resolution.kept.iter().zip(&resolution.excluded);
        let (candidates, options) = (&mut self.candidates, self.options);
        let rejected_keys = &mut self.rejected;
        self.decoded.retain(|&key, record| {
            let (keep, exclude) = verdicts.next().map_or((false, false), |(&k, &e)| (k, e));
            if exclude {
                rejected_keys.insert(key);
            }
            if !keep {
                candidates.remove(record, options);
            }
            keep
        });
        self.metrics.overlap_conflicts = u32::try_from(rejected).unwrap_or(u32::MAX);
        Ok(())
    }
}
