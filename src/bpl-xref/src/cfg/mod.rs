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

/// Recovery rounds of structural recognition (jump tables) per flow.
pub const MAX_RECOVERY_ROUNDS: u32 = 16;
/// Largest jump table accepted, in entries. It is an initial value to
/// validate on wider corpora, not evidence that a table is genuine.
pub const MAX_TABLE_ENTRIES: u32 = 4_096;
/// Longest chain of kept instructions between a bound check and its jump.
pub const MAX_BOUND_CHAIN: u32 = 32;
/// Recognizer scan, per kept instruction and round.
const STRUCTURE_SCAN_WORK: u64 = 1;
/// Reading and validating one table entry (bytes, relocation, code class).
const TABLE_ENTRY_WORK: u64 = 4;
/// Reading one index-table byte costs one unit per this many bytes.
const INDEX_BYTES_PER_WORK: u64 = 16;
/// Comparing one structure between consecutive rounds.
const STATE_COMPARE_WORK: u64 = 1;
/// Finish work kept aside per recognized table and per table target.
const FINISH_WORK_PER_TABLE: u64 = 64;
/// Finish bytes kept aside per recognized table and per table target.
const FINISH_TEMP_PER_TABLE: u64 = 128;
const FINISH_TEMP_PER_TABLE_TARGET: u64 = 32;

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
    /// Whether structural recovery rounds run for this flow.
    pub(crate) fn recovers_structures(&self) -> bool {
        self.include_jump_tables
    }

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
    /// Kept `jmp [index*4+disp32]` sites, counted with or without
    /// `include_jump_tables`, so a complete flow shows what its scope left out.
    pub table_sites: u32,
    /// Jump tables that contribute edges to the flow.
    pub jump_tables: u32,
    /// Recovery rounds run, 0 when structural recovery is off.
    pub recovery_rounds: u32,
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
    /// A `jmp [index*4+disp32]` whose chain holds no evidence of a bound
    /// (no conditional branch, comparison, test or mask of the selector).
    JumpTableNoBound,
    /// The chain holds evidence of a bound, but it depends on a junction, a
    /// signed or reversed comparison, a transformed selector, an unsupported
    /// mask or a narrow comparison.
    JumpTableAmbiguousBound,
    /// The table is not wholly in file-backed bytes of the jump's section.
    JumpTableUnbacked,
    /// The table extends past its file-backed region.
    JumpTableTruncated,
    /// The image has relocations, but the table address or an entry is not
    /// relocated, or the relocation directory is damaged.
    JumpTableUnrelocated,
    /// An entry points outside executable code, at a failed decode, inside a
    /// kept instruction or inside table data.
    JumpTableTargetInvalid,
    /// The bound exceeds `MAX_TABLE_ENTRIES`.
    JumpTableTooLarge,
    /// The table bytes conflict with kept instructions, with the jump's own
    /// bound chain or with another table.
    JumpTableOverlap,
    /// A structure that recovery rounds did not settle within their limit.
    StructureUnsettled,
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
/// From a jump-table site to one distinct case target.
pub const EDGE_TABLE_CASE: u8 = 5;

/// Kind of table data inside an executable section.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum DataKind {
    AddressTable,
    IndexTable,
}

/// Bytes of a confirmed table. Instructions never overlap them.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct DataRange {
    pub start_rva: u32,
    pub len: u32,
    pub kind: DataKind,
}

/// Descriptor of a confirmed jump table. The value-to-target map is not
/// stored; it is read again from the image when a consumer needs it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct JumpTable {
    pub site_rva: u32,
    pub table_rva: u32,
    /// Index (byte) table of a two-level table, 0 when there is none.
    pub index_table_rva: u32,
    /// Selector values covered by the bound, `0..bound`.
    pub bound: u32,
    /// Entries of the address table.
    pub entries: u32,
    /// Target of the bound check, 0 for a mask bound.
    pub default_rva: u32,
}

#[derive(Debug)]
pub struct Flow {
    pub key: FlowKey,
    pub status: FlowStatus,
    pub blocks: Vec<BasicBlock>,
    pub edges: Vec<Edge>,
    pub calls: Vec<CallRef>,
    pub unresolved: Vec<UnresolvedEdge>,
    block_index: Vec<u32>,
    /// Confirmed jump tables, ordered by site.
    pub jump_tables: Vec<JumpTable>,
    /// Table bytes of `jump_tables`, ordered by start.
    pub data_ranges: Vec<DataRange>,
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
            jump_tables: Vec::new(),
            data_ranges: Vec::new(),
            live_bytes: 0,
            metrics: FlowMetrics::default(),
        }
    }
}
