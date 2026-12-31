//! LRU flow cache bounded by entries and live memory.
//!
//! Entries live in one vector ordered from least to most recently used. The
//! vector and the reconstruction history are each allocated once, with the
//! exact capacity of their bound, so administrative memory never grows after
//! the first insertion or eviction and its charge equals the real capacity.
//!
//! An entry may also keep the fact of the dataflow of its flow
//! ([`FlowCache::keep_fact`]). The fact leaves with its flow, by eviction,
//! `clear` or drop, so it is never read for a flow that the cache rebuilt or
//! that left it. Its own bytes stay charged as retained memory, which the
//! eviction of flows counts.
//!
//! What the regions of an extended flow proved stays beside it in the same
//! way, and its bytes are part of the ones of the flow.

use std::collections::VecDeque;
use std::mem::size_of;

use super::budget::{CfgSessionHandle, FaultSite};
use super::*;
use crate::claim::budget_cause;
use crate::code_index::CodeIndex;
use crate::dataflow::Solution;
use crate::symbols::ImportTable;
use crate::{PeView, Va};

const FLOW_SLOT_BYTES: u64 = size_of::<Flow>() as u64;
const KEY_SLOT_BYTES: u64 = size_of::<FlowKey>() as u64;
const REFUSAL_SLOT_BYTES: u64 = size_of::<Refusal>() as u64;
const FACT_SLOT_BYTES: u64 = size_of::<Option<Solution>>() as u64;
const BOUNDS_SLOT_BYTES: u64 = size_of::<Vec<RegionBound>>() as u64;
/// Linear lookup over at most `FLOW_CACHE_ENTRIES` keys and the LRU move.
const QUERY_CHARGE: u64 = QUERY_WORK + LRU_WORK;
const LRU_WORK: u64 = 4;
const EVICT_WORK: u64 = 8;

#[derive(Clone, Debug, Default)]
pub struct CacheStats {
    pub hits: u64,
    pub misses: u64,
    pub evictions: u64,
    pub uncached: u64,
    pub reconstructions: u64,
    pub scratch_replacements: u64,
    /// Queries answered with an empty partial flow because the query work
    /// could not be charged.
    pub exhausted_queries: u64,
    /// Facts of the dataflow kept with their flow.
    pub facts_kept: u64,
    /// Facts that left the cache with their flow.
    pub facts_evicted: u64,
    /// Requests for extended flows ([`FlowOptions::extend`]).
    pub extensions: ExtensionStats,
}

/// What the requests for extended flows built.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ExtensionStats {
    pub asked: u64,
    /// Constructions with the extension, by how they ended. The ones without
    /// a table to bound are not here.
    pub accepted: u64,
    pub refused: u64,
    pub stopped: u64,
    /// Requests answered by a refusal already known.
    pub remembered: u64,
    /// Session work of the constructions with the extension.
    pub work: u64,
}

/// Where the last answer of the cache is.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Slot {
    Scratch,
    /// The most recently used entry.
    Last,
}

/// Administrative collections of the cache, each allocated once.
#[derive(Clone, Copy)]
enum AdminVec {
    Entries,
    History,
    Facts,
    Bounds,
    Refusals,
}

/// The key of a refused extension, field by field so that the limit fits in its
/// size, the limit that refused it and the ones of its tables
/// ([`Extension::limits`]).
struct Refusal {
    image_id: ImageId,
    start: Va,
    options: FlowOptions,
    limit: Option<CfgResource>,
    limits: Vec<(u32, CfgResource)>,
}

impl Refusal {
    fn is_of(&self, key: &FlowKey) -> bool {
        self.start == key.start && self.image_id == key.image_id && self.options == key.options
    }
}

/// Gives the references of `flow`, built without the extension, the `limits`
/// that the regions of the refused one came to. A quota that ends before that
/// leaves the flow to that quota, since a reference without its limit would blame
/// the code.
fn note_limits(flow: &mut Flow, limits: &[(u32, CfgResource)], budget: &mut CfgBudget<'_>) {
    if limits.is_empty() {
        return;
    }
    let work = (flow.unresolved.len() as u64).saturating_mul(search_work(limits.len()));
    if let Err(stop) = budget.charge_work(work, WorkKind::Query) {
        flow.status = FlowStatus::Partial(PartialReason::Resource(stop.resource()));
        return;
    }
    let unbounded = |edge: &&mut UnresolvedEdge| edge.reason.lacks_bound();
    for edge in flow.unresolved.iter_mut().filter(unbounded) {
        if let Ok(at) = limits.binary_search_by_key(&edge.site_rva, |&(site, _)| site) {
            edge.limit.get_or_insert(limits[at].1);
        }
    }
}

pub struct FlowCache {
    /// Least recently used first.
    entries: Vec<Flow>,
    /// The fact of the flow at the same position of `entries`. Allocated
    /// with the first fact, and as long as `entries` from then on.
    facts: Vec<Option<Solution>>,
    /// What the regions of the flow at the same position of `entries` proved.
    /// Allocated with the first extended flow, and as long as `entries` from
    /// then on.
    bounds: Vec<Vec<RegionBound>>,
    recent_evictions: VecDeque<FlowKey>,
    /// Extensions refused by their rules or by a limit that no budget changes,
    /// never by a quota, that left no flow. Forgetting one only costs its
    /// construction again.
    refusals: VecDeque<Refusal>,
    /// The one of the last answer ([`FlowCache::extension_limit`]).
    extension_limit: Option<CfgResource>,
    scratch: Option<Flow>,
    scratch_bounds: Vec<RegionBound>,
    scratch_bytes: u64,
    admin_bytes: u64,
    handle: Option<CfgSessionHandle>,
    pub stats: CacheStats,
}

impl FlowCache {
    pub fn new() -> Self {
        Self {
            entries: Vec::new(),
            facts: Vec::new(),
            bounds: Vec::new(),
            recent_evictions: VecDeque::new(),
            refusals: VecDeque::new(),
            extension_limit: None,
            scratch: None,
            scratch_bounds: Vec::new(),
            scratch_bytes: 0,
            admin_bytes: 0,
            handle: None,
            stats: CacheStats::default(),
        }
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn session_id(&self) -> Option<u64> {
        self.handle.as_ref().map(CfgSessionHandle::session_id)
    }

    /// Retained bytes charged for the entry vector and the reconstruction
    /// history. They equal the real capacities of both collections.
    pub fn admin_bytes(&self) -> u64 {
        self.admin_bytes
    }

    /// Every retained byte held by the cache, which covers entries, scratch and
    /// administrative capacity. A kept fact charges and releases its own
    /// bytes ([`FlowCache::fact_bytes`]).
    pub fn retained_bytes(&self) -> u64 {
        let limits = |of: &Refusal| Extension::limit_bytes(&of.limits);
        self.entries
            .iter()
            .map(|flow| flow.live_bytes)
            .chain(self.refusals.iter().map(limits))
            .sum::<u64>()
            .saturating_add(self.scratch_bytes)
            .saturating_add(self.admin_bytes)
    }

    /// Retained bytes of the kept facts.
    pub fn fact_bytes(&self) -> u64 {
        self.facts
            .iter()
            .flatten()
            .map(Solution::retained_bytes)
            .sum()
    }

    /// Keeps `solution` with the cached flow it was computed for, in place of
    /// any earlier one. Refused, and dropped with its bytes, when that flow is
    /// not cached, when the solution belongs to another session, or when the
    /// slots of the facts do not fit the retained quota.
    pub(crate) fn keep_fact(&mut self, budget: &mut CfgBudget<'_>, solution: Solution) -> bool {
        let same_session = self
            .handle
            .as_ref()
            .is_some_and(|handle| solution.session_id() == Some(handle.session_id()));
        let Some(position) = self.position(&solution.key()) else {
            return false;
        };
        if !same_session || !self.reserve_admin(budget, AdminVec::Facts, 0) {
            return false;
        }
        if self.facts.len() < self.entries.len() {
            self.facts.resize_with(self.entries.len(), || None);
        }
        self.facts[position] = Some(solution);
        self.stats.facts_kept += 1;
        true
    }

    /// The retained bytes of the solution kept with the entry at `position`.
    fn fact_bytes_at(&self, position: usize) -> u64 {
        self.facts
            .get(position)
            .and_then(Option::as_ref)
            .map_or(0, Solution::retained_bytes)
    }

    /// Removes the fact at `position` with its flow.
    fn remove_fact(&mut self, position: usize) -> Option<Option<Solution>> {
        if self.facts.len() <= position {
            return None;
        }
        let fact = self.facts.remove(position);
        if fact.is_some() {
            self.stats.facts_evicted += 1;
        }
        Some(fact)
    }

    fn admin_capacity_bytes(&self) -> u64 {
        let history = self.recent_evictions.capacity() as u64 * KEY_SLOT_BYTES;
        // Tests pretend the allocator gave the history more than asked.
        #[cfg(test)]
        let history = if history > 0 {
            history + PRETENDED_HISTORY_EXCESS.with(std::cell::Cell::get)
        } else {
            0
        };
        self.entries.capacity() as u64 * FLOW_SLOT_BYTES
            + history
            + self.facts.capacity() as u64 * FACT_SLOT_BYTES
            + self.bounds.capacity() as u64 * BOUNDS_SLOT_BYTES
            + self.refusals.capacity() as u64 * REFUSAL_SLOT_BYTES
    }

    fn bind_or_check(&mut self, budget: &CfgBudget<'_>) -> Result<(), CfgError> {
        match &self.handle {
            Some(handle) if handle.session_id() != budget.session_id() => {
                Err(CfgError::SessionMismatch)
            }
            Some(_) => Ok(()),
            None => {
                self.handle = Some(budget.session_handle());
                Ok(())
            }
        }
    }

    pub fn clear(&mut self, budget: &mut CfgBudget<'_>) -> Result<(), CfgError> {
        if self
            .handle
            .as_ref()
            .is_some_and(|handle| handle.session_id() != budget.session_id())
        {
            return Err(CfgError::SessionMismatch);
        }
        let bytes = self.retained_bytes();
        self.scratch = None;
        self.scratch_bounds = Vec::new();
        self.scratch_bytes = 0;
        self.facts = Vec::new();
        self.bounds = Vec::new();
        self.entries = Vec::new();
        self.recent_evictions = VecDeque::new();
        self.refusals = VecDeque::new();
        self.admin_bytes = 0;
        self.handle = None;
        budget.release_retained(bytes, FaultSite::CacheClear);
        Ok(())
    }

    fn position(&self, key: &FlowKey) -> Option<usize> {
        self.entries.iter().position(|flow| flow.key == *key)
    }

    /// Bytes still to be charged before the entry vector can hold a new
    /// flow. The vector is allocated once with `FLOW_CACHE_ENTRIES` slots.
    fn insert_admin_need(&self) -> u64 {
        if self.entries.capacity() >= FLOW_CACHE_ENTRIES {
            0
        } else {
            (FLOW_CACHE_ENTRIES - self.entries.capacity()) as u64 * FLOW_SLOT_BYTES
        }
    }

    fn can_insert(&self, budget: &CfgBudget<'_>, admin_need: u64) -> bool {
        self.entries.len() < FLOW_CACHE_ENTRIES
            && budget.retained_bytes().saturating_add(admin_need) <= budget.limits.cache_live_bytes
    }

    /// Allocates one administrative collection with the exact capacity of
    /// its bound, charged before the allocation. Each collection is allocated
    /// only while empty. If the allocator returns more capacity than charged
    /// and the excess does not fit the retained quota, the allocation is
    /// undone, so the charge never falls below the real capacity.
    fn reserve_admin(
        &mut self,
        budget: &mut CfgBudget<'_>,
        which: AdminVec,
        headroom: u64,
    ) -> bool {
        let (capacity, empty, slots, slot_bytes) = match which {
            AdminVec::Entries => (
                self.entries.capacity(),
                self.entries.is_empty(),
                FLOW_CACHE_ENTRIES,
                FLOW_SLOT_BYTES,
            ),
            AdminVec::History => (
                self.recent_evictions.capacity(),
                self.recent_evictions.is_empty(),
                RECENT_EVICTIONS,
                KEY_SLOT_BYTES,
            ),
            AdminVec::Facts => (
                self.facts.capacity(),
                self.facts.is_empty(),
                FLOW_CACHE_ENTRIES,
                FACT_SLOT_BYTES,
            ),
            AdminVec::Bounds => (
                self.bounds.capacity(),
                self.bounds.is_empty(),
                FLOW_CACHE_ENTRIES,
                BOUNDS_SLOT_BYTES,
            ),
            AdminVec::Refusals => (
                self.refusals.capacity(),
                self.refusals.is_empty(),
                RECENT_EVICTIONS,
                REFUSAL_SLOT_BYTES,
            ),
        };
        if capacity >= slots {
            return true;
        }
        if !empty {
            return false;
        }
        let charged = (slots - capacity) as u64 * slot_bytes;
        let leaves_headroom = |budget: &CfgBudget<'_>, bytes: u64| {
            budget
                .retained_bytes()
                .saturating_add(bytes)
                .saturating_add(headroom)
                <= budget.limits.cache_live_bytes
        };
        if !leaves_headroom(budget, charged) || budget.reserve_retained(charged).is_err() {
            return false;
        }
        let allocated = match which {
            AdminVec::Entries => self.entries.try_reserve_exact(slots).is_ok(),
            AdminVec::History => self.recent_evictions.try_reserve_exact(slots).is_ok(),
            AdminVec::Facts => self.facts.try_reserve_exact(slots).is_ok(),
            AdminVec::Bounds => self.bounds.try_reserve_exact(slots).is_ok(),
            AdminVec::Refusals => self.refusals.try_reserve_exact(slots).is_ok(),
        };
        let expected = self.admin_bytes.saturating_add(charged);
        let real = self.admin_capacity_bytes();
        if allocated
            && (real <= expected
                || (leaves_headroom(budget, real - expected)
                    && budget.reserve_retained(real - expected).is_ok()))
        {
            if real < expected {
                budget.release_retained(expected - real, FaultSite::CacheAdminExcess);
            }
            self.admin_bytes = real;
            return true;
        }
        match which {
            AdminVec::Entries => self.entries = Vec::new(),
            AdminVec::History => self.recent_evictions = VecDeque::new(),
            AdminVec::Facts => self.facts = Vec::new(),
            AdminVec::Bounds => self.bounds = Vec::new(),
            AdminVec::Refusals => self.refusals = VecDeque::new(),
        }
        budget.release_retained(charged, FaultSite::CacheAdminRefused);
        false
    }

    /// Returns the flow for `start` and `options`, from the cache or built
    /// now. The returned reference borrows the cache only. The budget is
    /// borrowed for the call, so a consumer can hold the flow and still
    /// charge further work, such as re-decoding one of its blocks, to the
    /// same budget.
    pub fn get<'b>(
        &'b mut self,
        image: &PeView<'_>,
        index: &CodeIndex<'_>,
        imports: &ImportTable<'_>,
        start: Va,
        options: FlowOptions,
        budget: &mut CfgBudget<'_>,
    ) -> Result<&'b Flow, CfgError> {
        // The bounds of an extended flow would be lost here.
        let options = FlowOptions {
            extend: false,
            ..options
        };
        let contest = &mut |_: &Flow, _: &mut CfgBudget<'_>| {};
        let (flow, _) =
            self.get_extended(image, index, imports, start, options, budget, contest)?;
        Ok(flow)
    }

    /// [`FlowCache::get`] for options that may ask for the extension, with
    /// what the regions of the flow proved, by site. A flow whose extension
    /// is refused is the one without it, since the claims of the other sites
    /// read it too.
    ///
    /// `contest` reads the flow of an extension that is refused after it found
    /// a bound. It proves nothing, but a jump that it holds is not proven to be
    /// of another start alone.
    #[allow(clippy::too_many_arguments)]
    pub fn get_extended<'b>(
        &'b mut self,
        image: &PeView<'_>,
        index: &CodeIndex<'_>,
        imports: &ImportTable<'_>,
        start: Va,
        options: FlowOptions,
        budget: &mut CfgBudget<'_>,
        contest: &mut dyn FnMut(&Flow, &mut CfgBudget<'_>),
    ) -> Result<(&'b Flow, &'b [RegionBound]), CfgError> {
        if image.id() != index.image_id() || image.id() != imports.image_id() {
            return Err(CfgError::ImageMismatch);
        }
        self.bind_or_check(budget)?;
        let key = FlowKey {
            image_id: image.id(),
            start,
            options,
        };
        self.extension_limit = None;
        let slot = if options.extend {
            self.fetch_extended(image, index, imports, key, budget, contest)?
        } else {
            self.fetch(image, index, imports, key, budget)?
        };
        Ok(match slot {
            Slot::Scratch => (self.scratch.as_ref().unwrap(), &self.scratch_bounds),
            Slot::Last => (
                self.entries.last().unwrap(),
                self.bounds.last().map_or(&[], Vec::as_slice),
            ),
        })
    }

    /// The limit that the last flow asked for came to in its extension, when that
    /// refused it. A higher one could give the flow its bounds.
    pub fn extension_limit(&self) -> Option<CfgResource> {
        self.extension_limit
    }

    /// Lookup and LRU update, paid before they run. Without that work the
    /// query gets an empty partial flow with the exhausted quota, and a
    /// stored entry and its LRU position stay unchanged. `None` is a miss.
    fn look(&mut self, key: FlowKey, budget: &mut CfgBudget<'_>) -> Option<Slot> {
        if let Err(stop) = budget.charge_work(QUERY_CHARGE, WorkKind::Query) {
            self.stats.exhausted_queries += 1;
            self.release_scratch(budget);
            self.scratch = Some(Flow::empty(
                key,
                FlowStatus::Partial(PartialReason::Resource(stop.resource())),
            ));
            return Some(Slot::Scratch);
        }
        let position = self.position(&key)?;
        self.stats.hits += 1;
        let flow = self.entries.remove(position);
        self.entries.push(flow);
        if self.facts.len() > position {
            let fact = self.facts.remove(position);
            self.facts.push(fact);
        }
        if self.bounds.len() > position {
            let bounds = self.bounds.remove(position);
            self.bounds.push(bounds);
        }
        Some(Slot::Last)
    }

    fn fetch(
        &mut self,
        image: &PeView<'_>,
        index: &CodeIndex<'_>,
        imports: &ImportTable<'_>,
        key: FlowKey,
        budget: &mut CfgBudget<'_>,
    ) -> Result<Slot, CfgError> {
        if let Some(slot) = self.look(key, budget) {
            return Ok(slot);
        }
        self.stats.misses += 1;
        // The previous scratch flow is released before the build, so its
        // retained bytes cannot be what refuses the new flow.
        self.release_scratch(budget);
        let (flow, _) = self.build(image, index, imports, key, budget)?;
        Ok(self.store(flow, Vec::new(), budget))
    }

    /// The flow of `key`, which asks for the extension. One without a table to
    /// bound is the flow without the extension, and answers the requests of
    /// both kinds.
    fn fetch_extended(
        &mut self,
        image: &PeView<'_>,
        index: &CodeIndex<'_>,
        imports: &ImportTable<'_>,
        key: FlowKey,
        budget: &mut CfgBudget<'_>,
        contest: &mut dyn FnMut(&Flow, &mut CfgBudget<'_>),
    ) -> Result<Slot, CfgError> {
        let plain = FlowKey {
            options: FlowOptions {
                extend: false,
                ..key.options
            },
            ..key
        };
        self.stats.extensions.asked += 1;
        if let Some(slot) = self.look(key, budget) {
            return Ok(slot);
        }
        // Only a complete flow is an entry, and it has no table to bound.
        if let Some(slot) = self.look(plain, budget) {
            return Ok(slot);
        }
        self.stats.misses += 1;
        self.release_scratch(budget);
        // The limits of a refusal that the list does not keep.
        let mut limits = Vec::new();
        if let Some(refusal) = self.refusals.iter().find(|refusal| refusal.is_of(&key)) {
            self.stats.extensions.remembered += 1;
            self.extension_limit = refusal.limit;
        } else {
            let before = budget.session_work();
            let (mut flow, mut extension) = self.build(image, index, imports, key, budget)?;
            limits = std::mem::take(&mut extension.limits);
            let ended = if budget_cause(flow.status, flow.overlap_resolution).is_some() {
                Ended::Stopped
            } else {
                extension.ended
            };
            let stats = &mut self.stats.extensions;
            stats.work += budget.session_work().saturating_sub(before);
            match ended {
                Ended::Same => flow.key = plain,
                Ended::Accepted => stats.accepted += 1,
                Ended::Stopped => stats.stopped += 1,
                Ended::Refused => stats.refused += 1,
            }
            if ended != Ended::Refused {
                let bytes = Extension::limit_bytes(&limits);
                budget.release_retained(bytes, FaultSite::CacheRefusal);
                return Ok(self.store(flow, extension.bounds, budget));
            }
            self.extension_limit = extension.limit.or(match flow.status {
                FlowStatus::Partial(PartialReason::Resource(resource)) => Some(resource),
                _ => None,
            });
            if flow.blocks.is_empty() {
                self.remember(key, &mut limits, budget);
            } else {
                // Not remembered, since the next request reads it too.
                contest(&flow, budget);
                let bytes = flow.live_bytes;
                drop((flow, extension));
                budget.release_retained(bytes, FaultSite::CacheScratch);
            }
        }
        let (mut flow, _) = self.build(image, index, imports, plain, budget)?;
        let remembered = self.refusals.iter().find(|refusal| refusal.is_of(&key));
        note_limits(
            &mut flow,
            remembered.map_or(&limits, |of| &of.limits),
            budget,
        );
        budget.release_retained(Extension::limit_bytes(&limits), FaultSite::CacheRefusal);
        Ok(self.store(flow, Vec::new(), budget))
    }

    fn build(
        &mut self,
        image: &PeView<'_>,
        index: &CodeIndex<'_>,
        imports: &ImportTable<'_>,
        key: FlowKey,
        budget: &mut CfgBudget<'_>,
    ) -> Result<(Flow, Extension), CfgError> {
        let reconstructed = self.recent_evictions.contains(&key);
        let kind = if reconstructed {
            BuildKind::Reconstruction
        } else {
            BuildKind::InitialDecode
        };
        let mut extension = Extension::default();
        let flow = {
            let mut room = |budget: &mut CfgBudget<'_>, status: FlowStatus, needed: u64| {
                self.make_room(budget, status, needed)
            };
            build_flow_accounted(
                image,
                index,
                imports,
                key.start,
                key.options,
                budget,
                kind,
                Some(&mut room),
                Some(&mut extension),
            )?
        };
        if reconstructed {
            self.stats.reconstructions += 1;
        }
        Ok((flow, extension))
    }

    /// Keeps `flow`, as an entry when it is complete and fits.
    fn store(&mut self, flow: Flow, bounds: Vec<RegionBound>, budget: &mut CfgBudget<'_>) -> Slot {
        if flow.status != FlowStatus::Complete
            || flow.live_bytes == 0
            || flow.live_bytes > budget.limits.single_flow_bytes
        {
            return self.store_scratch(flow, bounds);
        }
        let admin_need = self.insert_admin_need();
        while self.entries.len() >= FLOW_CACHE_ENTRIES
            || (budget.retained_bytes().saturating_add(admin_need) > budget.limits.cache_live_bytes
                && !self.entries.is_empty())
        {
            if budget.charge_work(EVICT_WORK, WorkKind::Query).is_err() {
                break;
            }
            self.evict_one(budget, 0);
        }
        if !self.can_insert(budget, admin_need)
            || !self.reserve_admin(budget, AdminVec::Entries, 0)
            || (!bounds.is_empty() && !self.reserve_admin(budget, AdminVec::Bounds, 0))
        {
            return self.store_scratch(flow, bounds);
        }
        debug_assert!(self.entries.len() < self.entries.capacity());
        self.entries.push(flow);
        if self.facts.capacity() > 0 {
            self.facts.push(None);
        }
        if self.bounds.capacity() > 0 {
            self.bounds.resize_with(self.entries.len() - 1, Vec::new);
            self.bounds.push(bounds);
        }
        self.scratch_bytes = 0;
        Slot::Last
    }

    fn store_scratch(&mut self, flow: Flow, bounds: Vec<RegionBound>) -> Slot {
        self.stats.uncached += 1;
        self.scratch_bytes = flow.live_bytes;
        self.scratch_bounds = bounds;
        self.scratch = Some(flow);
        Slot::Scratch
    }

    /// Keeps that the extension of `key` is refused, and takes its `limits`, if
    /// the list fits.
    fn remember(
        &mut self,
        key: FlowKey,
        limits: &mut Vec<(u32, CfgResource)>,
        budget: &mut CfgBudget<'_>,
    ) {
        if !self.reserve_admin(budget, AdminVec::Refusals, 0) {
            return;
        }
        if self.refusals.len() >= RECENT_EVICTIONS
            && let Some(old) = self.refusals.pop_front()
        {
            let bytes = Extension::limit_bytes(&old.limits);
            budget.release_retained(bytes, FaultSite::CacheRefusal);
        }
        self.refusals.push_back(Refusal {
            image_id: key.image_id,
            start: key.start,
            options: key.options,
            limit: self.extension_limit,
            limits: std::mem::take(limits),
        });
    }

    /// The flow of `start`, if the cache holds it, which stays in its place there.
    pub(crate) fn held(&self, start: Va, options: FlowOptions) -> Option<&Flow> {
        let mut flows = self.entries.iter();
        flows.find(|flow| flow.key.start == start && flow.key.options == options)
    }

    /// Whether the cache holds the flow of `key`.
    pub(crate) fn holds(&self, key: &FlowKey) -> bool {
        self.position(key).is_some()
    }

    /// [`FlowCache::get`] with the fact kept for the flow, when the flow is
    /// an entry of the cache. A flow that the cache does not hold has none.
    pub(crate) fn get_with_fact<'b>(
        &'b mut self,
        image: &PeView<'_>,
        index: &CodeIndex<'_>,
        imports: &ImportTable<'_>,
        start: Va,
        options: FlowOptions,
        budget: &mut CfgBudget<'_>,
    ) -> Result<(&'b Flow, Option<&'b Solution>), CfgError> {
        let flow: *const Flow = self.get(image, index, imports, start, options, budget)?;
        if let Some(last) = self.entries.len().checked_sub(1)
            && std::ptr::eq(&self.entries[last], flow)
        {
            let fact = self.facts.get(last).and_then(Option::as_ref);
            return Ok((&self.entries[last], fact));
        }
        match &self.scratch {
            Some(scratch) if std::ptr::eq(scratch, flow) => Ok((scratch, None)),
            _ => Err(CfgError::Internal("a flow neither cached nor scratch")),
        }
    }

    /// Called by the builder when the transfer of a finished flow of `needed`
    /// bytes to the retained pool is refused. Evicts the least recently used
    /// entries that make the flow fit, all or none. Nothing is evicted for a
    /// flow stopped by a resource, which is already truncated, when even an
    /// empty cache would not leave room, or when the eviction work is
    /// refused.
    fn make_room(&mut self, budget: &mut CfgBudget<'_>, status: FlowStatus, needed: u64) -> bool {
        if matches!(status, FlowStatus::Partial(PartialReason::Resource(_))) {
            return false;
        }
        let limit = budget.limits.cache_live_bytes;
        let mut retained = budget.retained_bytes();
        let mut victims = 0;
        for (position, flow) in self.entries.iter().enumerate() {
            if retained.saturating_add(needed) <= limit {
                break;
            }
            // An evicted entry also releases the solution kept with it.
            retained = retained
                .saturating_sub(flow.live_bytes)
                .saturating_sub(self.fact_bytes_at(position));
            victims += 1;
        }
        if retained.saturating_add(needed) > limit
            || budget
                .charge_work(EVICT_WORK.saturating_mul(victims), WorkKind::Query)
                .is_err()
        {
            return false;
        }
        for _ in 0..victims {
            self.evict_one(budget, needed);
        }
        budget.retained_bytes().saturating_add(needed) <= limit
    }

    /// Evicts the least recently used entry. The history of evicted keys is
    /// allocated only if it leaves `headroom` bytes of the retained quota for
    /// a flow waiting for the room.
    fn evict_one(&mut self, budget: &mut CfgBudget<'_>, headroom: u64) {
        if self.entries.is_empty() {
            return;
        }
        let flow = self.entries.remove(0);
        drop(self.remove_fact(0));
        if !self.bounds.is_empty() {
            self.bounds.remove(0);
        }
        let (key, bytes) = (flow.key, flow.live_bytes);
        drop(flow);
        budget.release_retained(bytes, FaultSite::CacheEvict);
        self.stats.evictions += 1;
        if !self.reserve_admin(budget, AdminVec::History, headroom) {
            // Without history the miss is classified as an initial build.
            return;
        }
        // Bounded before the push, so the history never grows.
        if self.recent_evictions.len() >= RECENT_EVICTIONS {
            self.recent_evictions.pop_front();
        }
        self.recent_evictions.push_back(key);
    }

    fn release_scratch(&mut self, budget: &mut CfgBudget<'_>) {
        self.scratch_bounds = Vec::new();
        if self.scratch.take().is_some() {
            budget.release_retained(self.scratch_bytes, FaultSite::CacheScratch);
            self.scratch_bytes = 0;
            self.stats.scratch_replacements += 1;
        }
    }
}

#[cfg(test)]
thread_local! {
    /// Capacity excess that tests pretend the allocator gave the history.
    pub(crate) static PRETENDED_HISTORY_EXCESS: std::cell::Cell<u64> =
        const { std::cell::Cell::new(0) };
}

impl Default for FlowCache {
    fn default() -> Self {
        Self::new()
    }
}

impl Drop for FlowCache {
    fn drop(&mut self) {
        let Some(handle) = self.handle.take() else {
            return;
        };
        let bytes = self.retained_bytes();
        self.facts = Vec::new();
        self.bounds = Vec::new();
        self.entries = Vec::new();
        self.recent_evictions = VecDeque::new();
        self.refusals = VecDeque::new();
        self.scratch = None;
        self.scratch_bounds = Vec::new();
        self.scratch_bytes = 0;
        self.admin_bytes = 0;
        handle.release_retained(bytes, FaultSite::CacheDropped);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Budget;
    use crate::cfg::UnresolvedReason;
    use crate::cfg::budget::CfgLimits;

    fn open_at(sites: &[(u32, UnresolvedReason)]) -> Flow {
        let key = FlowKey {
            image_id: crate::ImageId::of(&[0]),
            start: Va(0x40_1000),
            options: FlowOptions::LOCATE,
        };
        let status = FlowStatus::Partial(PartialReason::UnresolvedTarget);
        let mut flow = Flow::empty(key, status);
        let edges = sites.iter().map(|&(site_rva, reason)| UnresolvedEdge {
            site_rva,
            target_rva: 0,
            target_known: false,
            reason,
            limit: None,
        });
        flow.unresolved.extend(edges);
        flow
    }

    /// The limits of a refused extension go to the tables without a bound at their
    /// sites. A quota that ends before that is the reason of the whole flow.
    #[test]
    fn the_limits_of_a_refusal_go_to_its_tables_or_leave_the_flow_to_a_quota() {
        let mut parent = Budget::default();
        let limits = [
            (0x1010, CfgResource::BoundSearch),
            (0x1020, CfgResource::TableEntries),
            (0x1030, CfgResource::BoundSearch),
        ];
        let open = || {
            open_at(&[
                (0x1008, UnresolvedReason::JumpTableNoBound),
                (0x1010, UnresolvedReason::JumpTableAmbiguousBound),
                (0x1020, UnresolvedReason::JumpTableUnrelocated),
                (0x1030, UnresolvedReason::JumpTableNoBound),
            ])
        };
        let mut cfg = CfgBudget::new(&mut parent, CfgLimits::default());
        let mut flow = open();
        note_limits(&mut flow, &limits, &mut cfg);
        let noted: Vec<_> = flow.unresolved.iter().map(|edge| edge.limit).collect();
        let search = Some(CfgResource::BoundSearch);
        assert_eq!(noted, [None, search, None, search]);
        assert_eq!(flow.status, open().status);
        let work = cfg.session_work();
        drop(cfg);
        for session_work in 0..work {
            let limits_of = CfgLimits {
                session_work,
                ..CfgLimits::default()
            };
            let mut cfg = CfgBudget::new(&mut parent, limits_of);
            let mut flow = open();
            note_limits(&mut flow, &limits, &mut cfg);
            let ended = PartialReason::Resource(CfgResource::SessionWork);
            assert_eq!(flow.status, FlowStatus::Partial(ended), "{session_work}");
        }
    }

    #[test]
    fn insertion_guard_checks_count_and_memory() {
        let mut parent = Budget::default();
        let limits = CfgLimits {
            cache_live_bytes: 100,
            ..CfgLimits::default()
        };
        let budget = crate::cfg::CfgBudget::new(&mut parent, limits);
        let mut cache = FlowCache::new();
        let options = FlowOptions::default();
        for index in 0..FLOW_CACHE_ENTRIES {
            let key = FlowKey {
                image_id: crate::ImageId::of(&[index as u8]),
                start: Va(index as u64),
                options,
            };
            cache.entries.push(Flow::empty(key, FlowStatus::Complete));
        }
        assert!(!cache.can_insert(&budget, 0));
        cache.entries.clear();
        assert!(!cache.can_insert(&budget, 200));
    }

    #[test]
    fn the_bounds_of_extended_flows_are_charged_and_go_with_their_flows() {
        let mut parent = Budget::default();
        let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
        let mut cache = FlowCache::new();
        cache.bind_or_check(&budget).unwrap();
        // The list with the bounds of every entry.
        assert!(cache.reserve_admin(&mut budget, AdminVec::Bounds, 0));
        let slots = cache.bounds.capacity();
        assert!(slots >= FLOW_CACHE_ENTRIES);
        let bytes = (slots * size_of::<Vec<RegionBound>>()) as u64;
        assert_eq!(
            (cache.admin_bytes(), budget.retained_bytes()),
            (bytes, bytes)
        );
        // The ones of a flow that is no entry, whose bytes count them.
        let key = FlowKey {
            image_id: crate::ImageId::of(&[0]),
            start: Va(0),
            options: FlowOptions::EXTENDED,
        };
        let bound = RegionBound {
            site_rva: 0,
            low: 0,
            exits: [0; 2],
            more_exits: false,
            stretch: Vec::new(),
        };
        cache.store_scratch(Flow::empty(key, FlowStatus::Complete), vec![bound]);
        cache.release_scratch(&mut budget);
        assert_eq!(cache.scratch_bounds.capacity(), 0);
        cache.clear(&mut budget).unwrap();
        assert_eq!(budget.retained_bytes(), 0);
    }
}
