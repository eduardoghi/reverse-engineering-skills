//! LRU flow cache bounded by entries and live memory.

use std::collections::{HashMap, VecDeque};

use super::*;
use crate::code_index::CodeIndex;
use crate::symbols::ImportTable;
use crate::{PeView, Va};

const ENTRY_ADMIN_BYTES: u64 = 96;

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
    history_bytes: u64,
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
            history_bytes: 0,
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
        for (key, flow) in self.entries.drain() {
            budget.release_retained(flow.live_bytes + ENTRY_ADMIN_BYTES);
            let _ = key;
        }
        self.lru.clear();
        budget.release_retained(self.history_bytes);
        self.history_bytes = 0;
        self.recent_evictions.clear();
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
        while self.entries.len() >= FLOW_CACHE_ENTRIES {
            self.evict_one(budget);
        }
        while budget.retained_bytes().saturating_add(ENTRY_ADMIN_BYTES)
            > budget.limits.cache_live_bytes
        {
            if self.entries.is_empty() {
                break;
            }
            self.evict_one(budget);
        }
        if budget.reserve_retained(ENTRY_ADMIN_BYTES).is_err() {
            self.stats.uncached += 1;
            self.scratch_bytes = flow.live_bytes;
            self.scratch = Some(flow);
            return Ok(self.scratch.as_ref().unwrap());
        }
        let bytes = flow.live_bytes;
        self.entries.insert(key, flow);
        self.lru.push_back(key);
        self.scratch_bytes = 0;
        debug_assert!(self.entries.contains_key(&key));
        let _ = bytes;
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
            budget.release_retained(flow.live_bytes + ENTRY_ADMIN_BYTES);
            self.stats.evictions += 1;
            self.recent_evictions.push_back(key);
            let bytes = CACHE_KEY_BYTES;
            if budget.reserve_retained(bytes).is_ok() {
                self.history_bytes = self.history_bytes.saturating_add(bytes);
            }
            while self.recent_evictions.len() > RECENT_EVICTIONS {
                self.recent_evictions.pop_front();
                if self.history_bytes >= CACHE_KEY_BYTES {
                    budget.release_retained(CACHE_KEY_BYTES);
                    self.history_bytes -= CACHE_KEY_BYTES;
                }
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
