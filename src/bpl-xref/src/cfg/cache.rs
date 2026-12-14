//! LRU flow cache bounded by entries and live memory.

use std::collections::{HashMap, VecDeque};
use std::mem::size_of;

use super::budget::CfgSessionHandle;
use super::*;
use crate::code_index::CodeIndex;
use crate::symbols::ImportTable;
use crate::{PeView, Va};

// Inline key and flow storage in the HashMap bucket plus conservative
// hashbrown control-byte and alignment overhead. Vec capacities are charged
// separately by KEY_BYTES.
const ENTRY_ADMIN_BYTES: u64 = size_of::<FlowKey>() as u64 + size_of::<Flow>() as u64 + 32;
const KEY_BYTES: u64 = size_of::<FlowKey>() as u64 + 8;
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
}

pub struct FlowCache {
    entries: HashMap<FlowKey, Flow>,
    lru: VecDeque<FlowKey>,
    recent_evictions: VecDeque<FlowKey>,
    scratch: Option<Flow>,
    scratch_bytes: u64,
    admin_bytes: u64,
    handle: Option<CfgSessionHandle>,
    pub stats: CacheStats,
}

fn grown_capacity(current: usize, required: usize) -> usize {
    if required <= current {
        current
    } else if current == 0 {
        required.max(8)
    } else {
        current.saturating_mul(2).max(8).max(required)
    }
}

impl FlowCache {
    pub fn new() -> Self {
        Self {
            entries: HashMap::new(),
            lru: VecDeque::new(),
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
        let mut bytes = self.admin_bytes;
        for (_, flow) in self.entries.drain() {
            bytes = bytes.saturating_add(flow.live_bytes);
        }
        bytes = bytes.saturating_add(self.scratch_bytes);
        self.scratch = None;
        self.scratch_bytes = 0;
        self.entries.clear();
        self.entries.shrink_to_fit();
        self.lru.clear();
        self.lru.shrink_to_fit();
        self.recent_evictions.clear();
        self.recent_evictions.shrink_to_fit();
        self.admin_bytes = 0;
        self.handle = None;
        budget.release_retained(bytes);
        Ok(())
    }

    fn can_insert(&self, budget: &CfgBudget<'_>, admin_need: u64) -> bool {
        self.entries.len() < FLOW_CACHE_ENTRIES
            && budget.retained_bytes().saturating_add(admin_need) <= budget.limits.cache_live_bytes
    }

    fn reserve_admin(&mut self, budget: &mut CfgBudget<'_>, bytes: u64) -> bool {
        if bytes == 0 {
            return true;
        }
        if budget.reserve_retained(bytes).is_err() {
            return false;
        }
        self.admin_bytes = self.admin_bytes.saturating_add(bytes);
        true
    }

    fn insert_admin_need(&self, key_new: bool) -> u64 {
        let mut need = 0u64;
        if key_new {
            let current = self.entries.capacity();
            if self.entries.len() + 1 > current {
                need += (grown_capacity(current, self.entries.len() + 1) - current) as u64
                    * ENTRY_ADMIN_BYTES;
            }
        }
        let lru_cap = self.lru.capacity();
        if self.lru.len() + 1 > lru_cap {
            need += (grown_capacity(lru_cap, self.lru.len() + 1) - lru_cap) as u64 * KEY_BYTES;
        }
        need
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
        if self.entries.contains_key(&key) {
            budget.charge_work(QUERY_WORK + LRU_WORK, WorkKind::Query)?;
            self.stats.hits += 1;
            self.touch(&key);
            return Ok(&self.entries[&key]);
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
        let admin_need = self.insert_admin_need(true);
        while self.entries.len() >= FLOW_CACHE_ENTRIES
            || (budget.retained_bytes().saturating_add(admin_need) > budget.limits.cache_live_bytes
                && !self.entries.is_empty())
        {
            if budget.charge_work(EVICT_WORK, WorkKind::Query).is_err() {
                break;
            }
            self.evict_one(budget);
        }
        if !self.can_insert(budget, admin_need) || !self.reserve_admin(budget, admin_need) {
            self.stats.uncached += 1;
            self.scratch_bytes = flow.live_bytes;
            self.scratch = Some(flow);
            return Ok(self.scratch.as_ref().unwrap());
        }
        self.entries.insert(key, flow);
        self.lru.push_back(key);
        self.scratch_bytes = 0;
        debug_assert!(self.entries.contains_key(&key));
        Ok(&self.entries[&key])
    }

    fn touch(&mut self, key: &FlowKey) {
        if let Some(position) = self.lru.iter().position(|candidate| candidate == key) {
            self.lru.remove(position);
        }
        self.lru.push_back(*key);
    }

    fn evict_one(&mut self, budget: &mut CfgBudget<'_>) {
        let Some(key) = self.lru.pop_front() else {
            return;
        };
        if let Some(flow) = self.entries.remove(&key) {
            budget.release_retained(flow.live_bytes);
            self.stats.evictions += 1;
            let history_cap = self.recent_evictions.capacity();
            let history_need = if self.recent_evictions.len() + 1 > history_cap {
                (grown_capacity(history_cap, self.recent_evictions.len() + 1) - history_cap) as u64
                    * KEY_BYTES
            } else {
                0
            };
            if self.reserve_admin(budget, history_need) {
                self.recent_evictions.push_back(key);
            }
            while self.recent_evictions.len() > RECENT_EVICTIONS {
                self.recent_evictions.pop_front();
            }
        }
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
        let mut bytes = self.admin_bytes.saturating_add(self.scratch_bytes);
        for (_, flow) in self.entries.drain() {
            bytes = bytes.saturating_add(flow.live_bytes);
        }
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
            cache
                .entries
                .insert(key, Flow::empty(key, FlowStatus::Complete));
        }
        assert!(!cache.can_insert(&budget, 0));
        cache.entries.clear();
        assert!(!cache.can_insert(&budget, 200));
    }
}
