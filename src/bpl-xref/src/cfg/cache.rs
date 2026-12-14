//! LRU flow cache bounded by entries and live memory.

use std::collections::{HashMap, VecDeque};

use super::*;
use crate::code_index::CodeIndex;
use crate::symbols::ImportTable;
use crate::{PeView, Va};

#[derive(Clone, Debug, Default)]
pub struct CacheStats {
    pub hits: u64,
    pub misses: u64,
    pub evictions: u64,
    pub uncached: u64,
    pub reconstructions: u64,
    pub scratch_replacements: u64,
}

struct CachedFlow {
    flow: Flow,
}

pub struct FlowCache {
    entries: HashMap<FlowKey, CachedFlow>,
    lru: VecDeque<FlowKey>,
    recent_evictions: VecDeque<FlowKey>,
    scratch: Option<Flow>,
    scratch_bytes: u64,
    pub stats: CacheStats,
}

impl FlowCache {
    pub fn new() -> Self {
        Self {
            entries: HashMap::new(),
            lru: VecDeque::new(),
            recent_evictions: VecDeque::new(),
            scratch: None,
            scratch_bytes: 0,
            stats: CacheStats::default(),
        }
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn clear(&mut self, budget: &mut CfgBudget<'_>) {
        for entry in self.entries.values() {
            budget.release_cache(entry.flow.live_bytes);
        }
        self.entries.clear();
        self.lru.clear();
        self.release_scratch(budget);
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
        let key = FlowKey {
            image_id: image.id(),
            start,
            options,
        };
        if self.entries.contains_key(&key) {
            budget.charge_work(QUERY_WORK, WorkKind::Query)?;
            self.stats.hits += 1;
            self.touch(&key);
            return Ok(&self.entries.get(&key).unwrap().flow);
        }
        self.stats.misses += 1;
        let reconstructed = self.recent_evictions.contains(&key);
        let flow = build_flow(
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
            budget.reserve_cache(flow.live_bytes)?;
            self.scratch_bytes = flow.live_bytes;
            self.scratch = Some(flow);
            return Ok(self.scratch.as_ref().unwrap());
        }
        self.release_scratch(budget);
        while self.entries.len() >= FLOW_CACHE_ENTRIES {
            self.evict_one(budget);
        }
        while budget.live_bytes().saturating_add(flow.live_bytes) > budget.limits.cache_live_bytes {
            if self.entries.is_empty() {
                break;
            }
            self.evict_one(budget);
        }
        budget.reserve_cache(flow.live_bytes)?;
        let bytes = flow.live_bytes;
        self.entries.insert(key, CachedFlow { flow });
        self.lru.push_back(key);
        self.scratch_bytes = 0;
        debug_assert!(self.entries.contains_key(&key));
        let _ = bytes;
        Ok(&self.entries.get(&key).unwrap().flow)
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
        if let Some(entry) = self.entries.remove(&key) {
            budget.release_cache(entry.flow.live_bytes);
            self.stats.evictions += 1;
            self.recent_evictions.push_back(key);
            while self.recent_evictions.len() > RECENT_EVICTIONS {
                self.recent_evictions.pop_front();
            }
        }
    }

    fn release_scratch(&mut self, budget: &mut CfgBudget<'_>) {
        if self.scratch.take().is_some() {
            budget.release_cache(self.scratch_bytes);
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
