//! LRU flow cache bounded by entries and live memory.
//!
//! Entries live in one vector ordered from least to most recently used. The
//! vector and the reconstruction history are each allocated once, with the
//! exact capacity of their bound, so administrative memory never grows after
//! the first insertion or eviction and its charge equals the real capacity.

use std::collections::VecDeque;
use std::mem::size_of;

use super::budget::CfgSessionHandle;
use super::*;
use crate::code_index::CodeIndex;
use crate::symbols::ImportTable;
use crate::{PeView, Va};

const FLOW_SLOT_BYTES: u64 = size_of::<Flow>() as u64;
const KEY_SLOT_BYTES: u64 = size_of::<FlowKey>() as u64;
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
}

pub struct FlowCache {
    /// Least recently used first.
    entries: Vec<Flow>,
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
    /// administrative capacity.
    pub fn retained_bytes(&self) -> u64 {
        self.entries
            .iter()
            .map(|flow| flow.live_bytes)
            .sum::<u64>()
            .saturating_add(self.scratch_bytes)
            .saturating_add(self.admin_bytes)
    }

    fn admin_capacity_bytes(&self) -> u64 {
        self.entries.capacity() as u64 * FLOW_SLOT_BYTES
            + self.recent_evictions.capacity() as u64 * KEY_SLOT_BYTES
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
        self.entries = Vec::new();
        self.recent_evictions = VecDeque::new();
        self.admin_bytes = 0;
        self.handle = None;
        budget.release_retained(bytes);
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

    /// Charges `charged` bytes, then allocates. The real capacity is then
    /// compared with the charge; an allocator that returns more is charged
    /// for the excess, which cannot be refused once the memory exists.
    fn reserve_admin(
        &mut self,
        budget: &mut CfgBudget<'_>,
        charged: u64,
        allocate: impl FnOnce(&mut Self) -> bool,
    ) -> bool {
        if charged > 0 && budget.reserve_retained(charged).is_err() {
            return false;
        }
        let before = self.admin_bytes;
        self.admin_bytes = self.admin_bytes.saturating_add(charged);
        if !allocate(self) {
            budget.release_retained(charged);
            self.admin_bytes = before;
            return false;
        }
        let real = self.admin_capacity_bytes();
        if real > self.admin_bytes {
            let _ = budget.reserve_retained(real - self.admin_bytes);
            self.admin_bytes = real;
        } else if real < self.admin_bytes {
            budget.release_retained(self.admin_bytes - real);
            self.admin_bytes = real;
        }
        true
    }

    pub fn get<'b>(
        &'b mut self,
        image: &PeView<'_>,
        index: &CodeIndex<'_>,
        imports: &ImportTable<'_>,
        start: Va,
        options: FlowOptions,
        budget: &'b mut CfgBudget<'_>,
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
            return Ok(self.entries.last().unwrap());
        }
        self.stats.misses += 1;
        let reconstructed = self.recent_evictions.contains(&key);
        let flow = build_flow_accounted(
            image,
            index,
            imports,
            start,
            options,
            budget,
            if reconstructed {
                WorkKind::Reconstruction
            } else {
                WorkKind::InitialDecode
            },
        )?;
        if reconstructed {
            self.stats.reconstructions += 1;
        }
        if flow.status != FlowStatus::Complete
            || flow.live_bytes == 0
            || flow.live_bytes > budget.limits.single_flow_bytes
        {
            self.stats.uncached += 1;
            self.release_scratch(budget);
            self.scratch_bytes = flow.live_bytes;
            self.scratch = Some(flow);
            return Ok(self.scratch.as_ref().unwrap());
        }
        self.release_scratch(budget);
        let admin_need = self.insert_admin_need();
        while self.entries.len() >= FLOW_CACHE_ENTRIES
            || (budget.retained_bytes().saturating_add(admin_need) > budget.limits.cache_live_bytes
                && !self.entries.is_empty())
        {
            if budget.charge_work(EVICT_WORK, WorkKind::Query).is_err() {
                break;
            }
            self.evict_one(budget);
        }
        if !self.can_insert(budget, admin_need)
            || !self.reserve_admin(budget, admin_need, |cache| {
                cache
                    .entries
                    .try_reserve_exact(FLOW_CACHE_ENTRIES - cache.entries.len())
                    .is_ok()
            })
        {
            self.stats.uncached += 1;
            self.scratch_bytes = flow.live_bytes;
            self.scratch = Some(flow);
            return Ok(self.scratch.as_ref().unwrap());
        }
        debug_assert!(self.entries.len() < self.entries.capacity());
        self.entries.push(flow);
        self.scratch_bytes = 0;
        Ok(self.entries.last().unwrap())
    }

    fn evict_one(&mut self, budget: &mut CfgBudget<'_>) {
        if self.entries.is_empty() {
            return;
        }
        let flow = self.entries.remove(0);
        budget.release_retained(flow.live_bytes);
        self.stats.evictions += 1;
        let key = flow.key;
        drop(flow);
        if self.recent_evictions.capacity() < RECENT_EVICTIONS {
            let need =
                (RECENT_EVICTIONS - self.recent_evictions.capacity()) as u64 * KEY_SLOT_BYTES;
            let reserved = self.reserve_admin(budget, need, |cache| {
                cache
                    .recent_evictions
                    .try_reserve_exact(RECENT_EVICTIONS - cache.recent_evictions.len())
                    .is_ok()
            });
            if !reserved {
                // Without history the miss is classified as an initial build.
                return;
            }
        }
        // Bounded before the push, so the history never grows.
        if self.recent_evictions.len() >= RECENT_EVICTIONS {
            self.recent_evictions.pop_front();
        }
        self.recent_evictions.push_back(key);
    }

    fn release_scratch(&mut self, budget: &mut CfgBudget<'_>) {
        if self.scratch.take().is_some() {
            budget.release_retained(self.scratch_bytes);
            self.scratch_bytes = 0;
            self.stats.scratch_replacements += 1;
        }
    }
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
        self.entries = Vec::new();
        self.scratch = None;
        self.scratch_bytes = 0;
        self.admin_bytes = 0;
        handle.release_retained(bytes);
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
