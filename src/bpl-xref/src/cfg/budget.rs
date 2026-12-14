//! CFG budget accounting, subordinate to the session [`Budget`].

use super::*;
use crate::{Budget, Error};

/// Total CFG work and memory ceilings. These are children of the session
/// [`Budget`], never independent global limits.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CfgLimits {
    pub session_work: u64,
    pub flow_work: u64,
    pub cache_live_bytes: u64,
    pub single_flow_bytes: u64,
    pub redecode_work: u64,
}

impl CfgLimits {
    pub fn for_budget(parent: &Budget, executable_bytes: u64) -> Self {
        let remaining_work = parent.remaining_work();
        let remaining_memory = parent.remaining_memory();
        let session_work =
            remaining_work.min(executable_bytes.saturating_mul(8).clamp(4 << 20, 256 << 20));
        let cache_live_bytes = remaining_memory.min(64 << 20) / 2;
        let single_flow_bytes = cache_live_bytes.min(16 << 20);
        let redecode_work = (session_work / 2).min(32 << 20);
        Self {
            session_work,
            flow_work: session_work.min(8 << 20),
            cache_live_bytes,
            single_flow_bytes,
            redecode_work,
        }
    }
}

impl Default for CfgLimits {
    fn default() -> Self {
        Self {
            session_work: 8 << 20,
            flow_work: 8 << 20,
            cache_live_bytes: 64 << 20,
            single_flow_bytes: 16 << 20,
            redecode_work: 4 << 20,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CfgResource {
    SessionWork,
    FlowWork,
    LiveMemory,
    CacheMemory,
    Redecode,
    Instructions,
    Blocks,
    Edges,
    Span,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WorkKind {
    InitialDecode,
    Reconstruction,
    Construction,
    BoundaryQuery,
    SemanticRedecode,
    Query,
}

#[derive(Debug)]
pub enum CfgStop {
    Resource(CfgResource),
    Budget(Error),
}

impl From<CfgStop> for CfgError {
    fn from(stop: CfgStop) -> Self {
        match stop {
            CfgStop::Budget(error) => CfgError::Budget(error),
            CfgStop::Resource(resource) => CfgError::Exhausted(resource),
        }
    }
}

#[derive(Debug)]
pub enum CfgError {
    ImageMismatch,
    InvalidStart,
    Exhausted(CfgResource),
    Budget(Error),
    Internal(&'static str),
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct CfgStats {
    pub initial_decodes: u64,
    pub reconstructions: u64,
    pub boundary_queries: u64,
    pub semantic_redecodes: u64,
    pub construction_work: u64,
    pub query_work: u64,
}

/// Session-local child budget. Decoder work is observed from the parent after
/// the call; CFG-owned work is charged to the parent before the operation.
pub struct CfgBudget<'a> {
    parent: &'a mut Budget,
    pub limits: CfgLimits,
    session_work: u64,
    flow_work: u64,
    redecode_work: u64,
    live_bytes: u64,
    peak_live_bytes: u64,
    cumulative_bytes: u64,
    temp_bytes: u64,
    cache_bytes: u64,
    pub stats: CfgStats,
}

impl<'a> CfgBudget<'a> {
    pub fn new(parent: &'a mut Budget, limits: CfgLimits) -> Self {
        Self {
            parent,
            limits,
            session_work: 0,
            flow_work: 0,
            redecode_work: 0,
            live_bytes: 0,
            peak_live_bytes: 0,
            cumulative_bytes: 0,
            temp_bytes: 0,
            cache_bytes: 0,
            stats: CfgStats::default(),
        }
    }

    pub fn parent_mut(&mut self) -> &mut Budget {
        self.parent
    }

    pub fn parent_used_work(&self) -> u64 {
        self.parent.used().work
    }

    pub fn session_work(&self) -> u64 {
        self.session_work
    }

    pub fn flow_work(&self) -> u64 {
        self.flow_work
    }

    pub fn redecode_work(&self) -> u64 {
        self.redecode_work
    }

    pub fn live_bytes(&self) -> u64 {
        self.live_bytes
    }

    pub fn peak_live_bytes(&self) -> u64 {
        self.peak_live_bytes
    }

    pub fn cumulative_bytes(&self) -> u64 {
        self.cumulative_bytes
    }

    pub fn reset_flow_work(&mut self) {
        self.flow_work = 0;
    }

    fn touch_live(&mut self) {
        self.peak_live_bytes = self.peak_live_bytes.max(self.live_bytes);
    }

    pub fn ensure_decode_budget(&self) -> Result<(), CfgStop> {
        self.check_work(DECODE_WORK, WorkKind::InitialDecode)
    }

    pub fn observe_decoder_work(&mut self, before: u64, kind: WorkKind) -> Result<(), CfgStop> {
        let after = self.parent.used().work;
        let units = after.saturating_sub(before);
        self.record_work(units, kind)
    }

    pub fn charge_work(&mut self, units: u64, kind: WorkKind) -> Result<(), CfgStop> {
        self.check_work(units, kind)?;
        self.parent.work(units).map_err(CfgStop::Budget)?;
        self.record_work(units, kind)
    }

    fn check_work(&self, units: u64, kind: WorkKind) -> Result<(), CfgStop> {
        if units > self.limits.flow_work.saturating_sub(self.flow_work) {
            return Err(CfgStop::Resource(CfgResource::FlowWork));
        }
        if units > self.limits.session_work.saturating_sub(self.session_work) {
            return Err(CfgStop::Resource(CfgResource::SessionWork));
        }
        if matches!(
            kind,
            WorkKind::Reconstruction | WorkKind::BoundaryQuery | WorkKind::SemanticRedecode
        ) && units > self.limits.redecode_work.saturating_sub(self.redecode_work)
        {
            return Err(CfgStop::Resource(CfgResource::Redecode));
        }
        Ok(())
    }

    fn record_work(&mut self, units: u64, kind: WorkKind) -> Result<(), CfgStop> {
        self.session_work = self.session_work.saturating_add(units);
        self.flow_work = self.flow_work.saturating_add(units);
        if matches!(
            kind,
            WorkKind::Reconstruction | WorkKind::BoundaryQuery | WorkKind::SemanticRedecode
        ) {
            self.redecode_work = self.redecode_work.saturating_add(units);
        }
        match kind {
            WorkKind::InitialDecode => self.stats.initial_decodes += 1,
            WorkKind::Reconstruction => self.stats.reconstructions += 1,
            WorkKind::BoundaryQuery => self.stats.boundary_queries += 1,
            WorkKind::SemanticRedecode => self.stats.semantic_redecodes += 1,
            WorkKind::Query => self.stats.query_work += units,
            WorkKind::Construction => self.stats.construction_work += units,
        }
        if self.session_work > self.limits.session_work {
            return Err(CfgStop::Resource(CfgResource::SessionWork));
        }
        if self.flow_work > self.limits.flow_work {
            return Err(CfgStop::Resource(CfgResource::FlowWork));
        }
        if self.redecode_work > self.limits.redecode_work {
            return Err(CfgStop::Resource(CfgResource::Redecode));
        }
        Ok(())
    }

    pub fn reserve_temp(&mut self, bytes: u64) -> Result<(), CfgStop> {
        self.reserve_bytes(bytes, true)
    }

    pub fn release_temp(&mut self, bytes: u64) {
        self.temp_bytes = self.temp_bytes.saturating_sub(bytes);
        self.live_bytes = self.live_bytes.saturating_sub(bytes);
    }

    pub fn reserve_cache(&mut self, bytes: u64) -> Result<(), CfgStop> {
        if bytes
            > self
                .limits
                .cache_live_bytes
                .saturating_sub(self.cache_bytes)
        {
            return Err(CfgStop::Resource(CfgResource::CacheMemory));
        }
        self.reserve_bytes(bytes, false)
    }

    pub fn release_cache(&mut self, bytes: u64) {
        self.cache_bytes = self.cache_bytes.saturating_sub(bytes);
        self.live_bytes = self.live_bytes.saturating_sub(bytes);
    }

    fn reserve_bytes(&mut self, bytes: u64, temp: bool) -> Result<(), CfgStop> {
        if bytes > u64::from(u32::MAX) {
            return Err(CfgStop::Resource(CfgResource::LiveMemory));
        }
        self.parent.reserve(bytes).map_err(CfgStop::Budget)?;
        self.cumulative_bytes = self.cumulative_bytes.saturating_add(bytes);
        if temp {
            self.temp_bytes = self.temp_bytes.saturating_add(bytes);
        } else {
            self.cache_bytes = self.cache_bytes.saturating_add(bytes);
        }
        self.live_bytes = self.temp_bytes.saturating_add(self.cache_bytes);
        self.touch_live();
        Ok(())
    }
}
