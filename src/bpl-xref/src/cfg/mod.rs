//! Bounded, on-demand control-flow graphs.
//!
//! Blocks and edges are kept compactly. Instructions are re-decoded from the
//! original `PeView` when a query needs them; the complete [`Instruction`] IR is
//! never retained by the CFG.

mod budget;
mod build;
mod cache;
mod redecode;

pub use budget::{
    BuildKind, CfgBudget, CfgError, CfgLimits, CfgResource, CfgStats, CfgStop, FlowLease, WorkKind,
};
pub(crate) use build::build_flow_accounted;
pub use cache::{CacheStats, FlowCache};
pub use redecode::{BlockWalk, InstructionAt, RangeWalk, RedecodeKind, Visit};

use crate::{ImageId, Rva, Va};

pub const FLOW_LIMIT: u32 = 0x40000;
pub const FLOW_CACHE_ENTRIES: usize = 32;
pub const MAX_FLOW_INSTRUCTIONS: u32 = 65_536;
pub const MAX_FLOW_BLOCKS: u32 = 32_768;
pub const MAX_FLOW_EDGES: u32 = 65_536;
pub const MAX_BLOCK_BYTES: u32 = u16::MAX as u32;
pub const MAX_BLOCK_INSTRUCTIONS: u32 = 4_096;

const DECODE_WORK: u64 = 64;
const DECODE_TEMP_MARGIN: u64 = 512;
const BLOCK_WORK: u64 = 32;
const EDGE_WORK: u64 = 8;
const CALL_WORK: u64 = 8;
const QUERY_WORK: u64 = 4;
const TEMP_INSTRUCTION_BYTES: u64 = 64;
const RECENT_EVICTIONS: usize = 128;
const QUEUE_BYTES: u64 = 48;
const TEMP_LEADER_BYTES: u64 = 48;
/// Failed and rejected candidates are kept in ordered sets.
const FAILED_BYTES: u64 = 48;
const REJECTED_BYTES: u64 = 48;
/// One reachability pass of overlap resolution, per candidate.
const RESOLVE_WORK: u64 = 2;
/// Index arrays of overlap resolution (key, record, three flags, cover and stack).
const RESOLVE_TEMP_PER_CANDIDATE: u64 = 32;
const FINISH_WORK_PER_INSTRUCTION: u64 = 96;
const FINISH_TEMP_PER_INSTRUCTION: u64 = 256;
const SINGLE_FLOW_PER_INSTRUCTION: u64 = 12;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct FlowOptions {
    pub max_span: u32,
    pub max_instructions: u32,
    pub max_blocks: u32,
    pub max_edges: u32,
    pub confirm_calls: bool,
    pub include_exceptions: bool,
    pub include_jump_tables: bool,
}

impl Default for FlowOptions {
    fn default() -> Self {
        Self {
            max_span: FLOW_LIMIT,
            max_instructions: MAX_FLOW_INSTRUCTIONS,
            max_blocks: MAX_FLOW_BLOCKS,
            max_edges: MAX_FLOW_EDGES,
            confirm_calls: true,
            include_exceptions: false,
            include_jump_tables: false,
        }
    }
}

impl FlowOptions {
    /// Profile shared by every location query (`decoded_at`, `owner_of` and
    /// `describe`), so they reuse the same cached flows. It equals the
    /// default options while exception handlers and jump tables are not
    /// recovered.
    pub const LOCATE: Self = Self {
        max_span: FLOW_LIMIT,
        max_instructions: MAX_FLOW_INSTRUCTIONS,
        max_blocks: MAX_FLOW_BLOCKS,
        max_edges: MAX_FLOW_EDGES,
        confirm_calls: true,
        include_exceptions: false,
        include_jump_tables: false,
    };
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct FlowKey {
    pub image_id: ImageId,
    pub start: Va,
    pub options: FlowOptions,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PartialReason {
    Resource(CfgResource),
    InvalidInstruction,
    StructuralConflict,
    UnresolvedTarget,
    CacheThrash,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FlowFailure {
    ImageMismatch,
    InvalidStart,
    Internal,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FlowStatus {
    Complete,
    Partial(PartialReason),
    Failed(FlowFailure),
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct FlowMetrics {
    pub instructions: u32,
    pub decoded_bytes: u32,
    pub initial_decode_work: u64,
    pub reconstruction_work: u64,
    pub construction_work: u64,
    pub overlap_conflicts: u32,
    pub unresolved_targets: u32,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BasicBlock {
    pub start_rva: u32,
    pub len: u16,
    pub flags: u8,
    pub instruction_count: u16,
    pub edge_first: u32,
    pub edge_count: u16,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Edge {
    pub target_rva: u32,
    pub kind: u8,
    pub condition: u8,
    pub flags: u16,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CallKind {
    Local,
    ImportUnambiguous,
    ImportAmbiguous,
    Unresolved(UnresolvedReason),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CallRef {
    pub site_rva: u32,
    pub target_rva: u32,
    pub target_known: bool,
    pub kind: CallKind,
}

impl CallRef {
    pub fn target(&self) -> Option<u32> {
        self.target_known.then_some(self.target_rva)
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum UnresolvedReason {
    OutsideCode,
    Unbacked,
    OutsideSpan,
    InsideInstruction,
    /// Rejected by overlap resolution without lying inside a kept
    /// instruction. Its own bytes cover a kept instruction that it depends on.
    Overlap,
    TargetFunction,
    Near16,
    Indirect,
    IndirectBranch,
    InvalidInstruction,
    FarBranch,
    Deferred,
    Malformed,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct UnresolvedEdge {
    pub site_rva: u32,
    pub target_rva: u32,
    pub target_known: bool,
    pub reason: UnresolvedReason,
}

impl UnresolvedEdge {
    pub fn target(&self) -> Option<u32> {
        self.target_known.then_some(self.target_rva)
    }
}

pub const EDGE_NEXT: u8 = 1;
pub const EDGE_UNCONDITIONAL: u8 = 2;
pub const EDGE_CONDITIONAL_TRUE: u8 = 3;
pub const EDGE_CONDITIONAL_FALSE: u8 = 4;

#[derive(Debug)]
pub struct Flow {
    pub key: FlowKey,
    pub status: FlowStatus,
    pub blocks: Vec<BasicBlock>,
    pub edges: Vec<Edge>,
    pub calls: Vec<CallRef>,
    pub unresolved: Vec<UnresolvedEdge>,
    block_index: Vec<u32>,
    pub live_bytes: u64,
    pub metrics: FlowMetrics,
}

impl Flow {
    pub fn block_at(&self, rva: Rva) -> Option<&BasicBlock> {
        let index = self.block_index.partition_point(|&start| start <= rva.0);
        let index = index.checked_sub(1)?;
        let block = &self.blocks[index];
        (rva.0 < block.start_rva + u32::from(block.len)).then_some(block)
    }

    pub fn block_starts(&self) -> &[u32] {
        &self.block_index
    }

    /// Whether the absence of an address from this flow is an answer, that
    /// is, whether recovery from the entry left no successor pending under
    /// the enabled options. It would require a `Complete` status, exception
    /// handlers and jump tables both recovered, and no `IndirectBranch`,
    /// `Deferred` or `OutsideSpan` reference. Construction recovers neither
    /// handlers nor tables, so no flow is exhaustive. Even an exhaustive flow
    /// would not prove that an absent address is data or that it belongs to
    /// no other function.
    pub fn exhaustive(&self) -> bool {
        false
    }

    pub(crate) fn empty(key: FlowKey, status: FlowStatus) -> Self {
        Self {
            key,
            status,
            blocks: Vec::new(),
            edges: Vec::new(),
            calls: Vec::new(),
            unresolved: Vec::new(),
            block_index: Vec::new(),
            live_bytes: 0,
            metrics: FlowMetrics::default(),
        }
    }
}
