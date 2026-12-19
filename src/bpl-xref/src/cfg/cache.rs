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

use std::collections::VecDeque;
use std::mem::size_of;

use super::budget::{CfgSessionHandle, FaultSite};
use super::*;
use crate::code_index::CodeIndex;
use crate::dataflow::Solution;
use crate::symbols::ImportTable;
use crate::{PeView, Va};

const FLOW_SLOT_BYTES: u64 = size_of::<Flow>() as u64;
const KEY_SLOT_BYTES: u64 = size_of::<FlowKey>() as u64;
const FACT_SLOT_BYTES: u64 = size_of::<Option<Solution>>() as u64;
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
}

/// Administrative collections of the cache, each allocated once.
#[derive(Clone, Copy)]
enum AdminVec {
    Entries,
    History,
    Facts,
}

pub struct FlowCache {
    /// Least recently used first.
    entries: Vec<Flow>,
    /// The fact of the flow at the same position of `entries`. Allocated
    /// with the first fact, and as long as `entries` from then on.
    facts: Vec<Option<Solution>>,
    recent_evictions: VecDeque<FlowKey>,
    scratch: Option<Flow>,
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
            recent_evictions: VecDeque::new(),
            scratch: None,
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
        self.entries
            .iter()
            .map(|flow| flow.live_bytes)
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
        self.scratch_bytes = 0;
        self.facts = Vec::new();
        self.entries = Vec::new();
        self.recent_evictions = VecDeque::new();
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
        if image.id() != index.image_id() || image.id() != imports.image_id() {
            return Err(CfgError::ImageMismatch);
        }
        self.bind_or_check(budget)?;
        let key = FlowKey {
            image_id: image.id(),
            start,
            options,
        };
        // Lookup and LRU update are paid before they run. Without that work
        // the query gets an empty partial flow with the exhausted quota, and
        // a stored entry and its LRU position stay unchanged.
        if let Err(stop) = budget.charge_work(QUERY_CHARGE, WorkKind::Query) {
            self.stats.exhausted_queries += 1;
            self.release_scratch(budget);
            self.scratch = Some(Flow::empty(
                key,
                FlowStatus::Partial(PartialReason::Resource(stop.resource())),
            ));
            return Ok(self.scratch.as_ref().unwrap());
        }
        if let Some(position) = self.position(&key) {
            self.stats.hits += 1;
            let flow = self.entries.remove(position);
            self.entries.push(flow);
            if self.facts.len() > position {
                let fact = self.facts.remove(position);
                self.facts.push(fact);
            }
            return Ok(self.entries.last().unwrap());
        }
        self.stats.misses += 1;
        // The previous scratch flow is released before the build, so its
        // retained bytes cannot be what refuses the new flow.
        self.release_scratch(budget);
        let reconstructed = self.recent_evictions.contains(&key);
        let kind = if reconstructed {
            BuildKind::Reconstruction
        } else {
            BuildKind::InitialDecode
        };
        let flow = {
            let mut room = |budget: &mut CfgBudget<'_>, status: FlowStatus, needed: u64| {
                self.make_room(budget, status, needed)
            };
            build_flow_accounted(
                image,
                index,
                imports,
                start,
                options,
                budget,
                kind,
                Some(&mut room),
            )?
        };
        if reconstructed {
            self.stats.reconstructions += 1;
        }
        if flow.status != FlowStatus::Complete
            || flow.live_bytes == 0
            || flow.live_bytes > budget.limits.single_flow_bytes
        {
            self.stats.uncached += 1;
            self.scratch_bytes = flow.live_bytes;
            self.scratch = Some(flow);
            return Ok(self.scratch.as_ref().unwrap());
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
        if !self.can_insert(budget, admin_need) || !self.reserve_admin(budget, AdminVec::Entries, 0)
        {
            self.stats.uncached += 1;
            self.scratch_bytes = flow.live_bytes;
            self.scratch = Some(flow);
            return Ok(self.scratch.as_ref().unwrap());
        }
        debug_assert!(self.entries.len() < self.entries.capacity());
        self.entries.push(flow);
        if self.facts.capacity() > 0 {
            self.facts.push(None);
        }
        self.scratch_bytes = 0;
        Ok(self.entries.last().unwrap())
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
        self.entries = Vec::new();
        self.recent_evictions = VecDeque::new();
        self.scratch = None;
        self.scratch_bytes = 0;
        self.admin_bytes = 0;
        handle.release_retained(bytes, FaultSite::CacheDropped);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Budget;
    use crate::cfg::budget::CfgLimits;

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
}
