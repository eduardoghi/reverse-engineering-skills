//! Bounded, on-demand control-flow graphs.
//!
//! Blocks and edges are kept compactly. Instructions are re-decoded from the
//! original `PeView` when a query needs them; the complete [`Instruction`] IR is
//! never retained by the CFG.

#[cfg(test)]
mod accounting_tests;
mod budget;
mod build;
mod cache;
mod redecode;

pub(crate) use budget::CfgSessionHandle;
pub use budget::{
    AccountingFault, AccountingMonitor, BuildKind, CfgBudget, CfgError, CfgLimits, CfgResource,
    CfgStats, CfgStop, FaultPool, FaultSite, FlowLease, QuotaKind, WorkKind,
};
pub(crate) use build::{
    RelocationIndex, RunBound, build_flow_accounted, run_bound, run_table, table_form,
};
pub(crate) use build::{closes_a_frame, never_returns, routine_at};
pub(crate) use build::{
    finally_body, goes_on, is_finally_stub, is_trap, opening_handler, starts_a_function,
};
pub use cache::{CacheStats, ExtensionStats, FlowCache};
pub use redecode::{BlockWalk, InstructionAt, RangeWalk, RedecodeKind, Visit};

use std::cmp::{Ordering, Reverse};

use crate::claim::fixed_limit;
use crate::{ImageId, Rva, Va};

pub const FLOW_LIMIT: u32 = 0x40000;
pub const FLOW_CACHE_ENTRIES: usize = 32;
pub const MAX_FLOW_INSTRUCTIONS: u32 = 65_536;
pub const MAX_FLOW_BLOCKS: u32 = 32_768;
pub const MAX_FLOW_EDGES: u32 = 65_536;
pub const MAX_BLOCK_BYTES: u32 = u16::MAX as u32;
pub const MAX_BLOCK_INSTRUCTIONS: u32 = 4_096;

pub(crate) const DECODE_WORK: u64 = 64;
const BLOCK_WORK: u64 = 32;
const EDGE_WORK: u64 = 8;
const CALL_WORK: u64 = 8;
const QUERY_WORK: u64 = 4;
const RECENT_EVICTIONS: usize = 128;
/// One reachability pass of overlap resolution, per candidate.
const RESOLVE_WORK: u64 = 2;
/// Finish work kept aside per decoded instruction. It covers the linear
/// part of `finish`, including the detection of overlaps, the first pass of
/// their resolution and two searches of the kept instructions for each one that
/// holds an address, to find what is there and to mark it. The rest of the
/// resolution grows with candidates times conflicts, so no reserve per
/// instruction bounds it, and it may only use the work above the reserve.
const FINISH_WORK_PER_INSTRUCTION: u64 = 96;
/// Finish work kept aside per candidate for the greedy fallback while the
/// candidates fit in 17 bits, and the least per candidate at any size.
const FINISH_WORK_PER_OVERLAPPING_INSTRUCTION: u64 = 117;
/// Bits of a candidate count that `FINISH_WORK_PER_OVERLAPPING_INSTRUCTION`
/// covers.
const FALLBACK_BASE_BITS: u64 = 17;
const _: () = assert!(MAX_FLOW_INSTRUCTIONS < 1 << FALLBACK_BASE_BITS);

/// Finish work kept aside for the greedy fallback of `count` decoded
/// candidates, per candidate and once more, from the first time two of them
/// overlap. The overlap resolution of `finish` cannot take it, and the
/// fallback is charged the same amount.
///
/// With `s = search_work(count)`, the queue holds at most `count` entries,
/// so its levels below the root are at most `s - 2`. Per candidate the
/// fallback makes at most `3 (s - 2)` comparisons in the queue (one level
/// each to push, two to pop), `s` in the binary search of a branch target,
/// 30 window steps and 14 more for its arrays, marks and map operations,
/// `4 s + 38` in all. Once per flow, the search of the entry and its push
/// take `s + 1`. Each bit above 17 adds 4 to the 117 units, which keeps
/// them at least 7 above that bound at every size.
pub(crate) fn fallback_work(count: usize) -> u64 {
    let extra_bits = search_work(count).saturating_sub(FALLBACK_BASE_BITS + 1);
    FINISH_WORK_PER_OVERLAPPING_INSTRUCTION
        .saturating_add(4 * extra_bits)
        .saturating_mul((count as u64).saturating_add(1))
}

/// Finish bytes kept aside per decoded instruction, the bound below rounded
/// up to 16 bytes.
const FINISH_TEMP_PER_INSTRUCTION: u64 = finish_bytes_per_instruction().next_multiple_of(16);
/// Finish bytes kept aside once per flow, with its first decoded
/// instruction. The first growth of each of the five vectors that grow per
/// instruction allocates four elements, whatever the flow size.
const FINISH_TEMP_PER_FLOW: u64 = 4
    * (size_of::<BasicBlock>()
        + size_of::<u32>()
        + size_of::<Edge>()
        + size_of::<CallRef>()
        + size_of::<UnresolvedEdge>()) as u64;
const SINGLE_FLOW_PER_INSTRUCTION: u64 = 12;

/// Largest number of bytes that `finish` holds at once per decoded
/// instruction, from the element sizes. One instruction ends at most one
/// block, with its index entry, and adds at most one call reference and two
/// unresolved references, one for the address that it holds, as the target of
/// a call or of a jump, and one for the instruction after it. Edges between
/// local blocks are at most two per block, which the two unresolved references
/// cover. A vector's capacity reaches twice its length, and the vector that
/// grows keeps its old buffer until the new one is filled, which adds at most
/// two unresolved references more. Table and frame edges are covered per
/// target.
const fn finish_bytes_per_instruction() -> u64 {
    let per_instruction = size_of::<BasicBlock>()
        + size_of::<u32>()
        + size_of::<CallRef>()
        + 2 * size_of::<UnresolvedEdge>();
    (2 * per_instruction + 2 * size_of::<UnresolvedEdge>()) as u64
}

/// Finish bytes kept aside per distinct target of a table or a frame. A
/// target outside the span is one unresolved reference, live in the old and
/// the doubled buffer while its vector grows, and a target inside it adds one
/// edge. The sum is rounded up to 16 bytes.
const FINISH_TEMP_PER_STRUCTURE_TARGET: u64 =
    ((3 * size_of::<UnresolvedEdge>() + size_of::<Edge>()) as u64).next_multiple_of(16);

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
const FINISH_TEMP_PER_TABLE_TARGET: u64 = FINISH_TEMP_PER_STRUCTURE_TARGET;
/// Deepest nesting of exception frames accepted in one flow. The deepest
/// nesting measured in Delphi binaries is 9.
pub const MAX_FRAME_DEPTH: u32 = 32;
/// Largest `on` table accepted, in entries. The largest measured has 9.
pub const MAX_ON_ENTRIES: u32 = 64;
/// Opening, stub and RTL identity of one exception frame.
const FRAME_RECOGNITION_WORK: u64 = 32;
/// Reading and validating one `on` entry (two fields, relocation, target).
const ON_ENTRY_WORK: u64 = 4;
/// Work per push candidate read for the continuation of a finally body.
const CONTINUATION_PROBE_WORK: u64 = 4;
/// Identity of the routine behind one call target.
const RTL_CALL_WORK: u64 = 8;
/// Finish work kept aside per recognized frame and per frame target.
const FINISH_WORK_PER_FRAME: u64 = 64;
/// Finish bytes kept aside per recognized frame and per frame target.
const FINISH_TEMP_PER_FRAME: u64 = 128;
const FINISH_TEMP_PER_FRAME_TARGET: u64 = FINISH_TEMP_PER_STRUCTURE_TARGET;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct FlowOptions {
    pub max_span: u32,
    pub max_instructions: u32,
    pub max_blocks: u32,
    pub max_edges: u32,
    pub confirm_calls: bool,
    pub include_exceptions: bool,
    pub include_jump_tables: bool,
    /// The recovery goes on from its settled state with the bounds that every
    /// path into a jump gives, all or nothing. A flow asked without a place for
    /// them ([`FlowCache::get_extended`]) is the one without the extension.
    pub extend: bool,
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
            extend: false,
        }
    }
}

impl FlowOptions {
    /// Whether structural recovery rounds run for this flow.
    pub(crate) fn recovers_structures(&self) -> bool {
        self.include_jump_tables || self.include_exceptions
    }

    /// Profile shared by every location query (`decoded_at`, `owner_of` and
    /// `describe`), so they reuse the same cached flows. It has the default
    /// limits and recovers exception handlers and jump tables, the only
    /// options under which a flow can be exhaustive.
    pub const LOCATE: Self = Self {
        max_span: FLOW_LIMIT,
        max_instructions: MAX_FLOW_INSTRUCTIONS,
        max_blocks: MAX_FLOW_BLOCKS,
        max_edges: MAX_FLOW_EDGES,
        confirm_calls: true,
        include_exceptions: true,
        include_jump_tables: true,
        extend: false,
    };

    /// [`FlowOptions::LOCATE`] with the extension.
    pub const EXTENDED: Self = Self {
        extend: true,
        ..Self::LOCATE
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

/// What a flow has and does not follow, though the program may go on there and
/// come back to it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Unfollowed {
    /// The code after an instruction that [`FlowMetrics::traps`] counts.
    Trap,
    /// The handler of a frame that [`FlowMetrics::frame_orphans`] shows.
    Frame,
    /// Where an unresolved reference that is no call and no jump to another
    /// function leads.
    Reference(UnresolvedReason),
    /// Another function that a direct jump of the flow goes to.
    OtherFunction,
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
    /// Kept `push ebp` instructions that start the byte form of an exception
    /// frame opening, counted with or without `include_exceptions`.
    pub frame_sites: u32,
    /// Exception frames recognized in the flow.
    pub exception_frames: u32,
    /// Kept instructions, counted with `include_exceptions`, that link or
    /// unlink an exception frame the flow does not hold. They are writes
    /// through `fs` that are neither the link of a recognized frame nor a
    /// closing write (`mov fs:[r1], r2` or `pop fs:[0]`) between the opening
    /// and the stub of one, `ret` instructions before a `HandleFinally` stub
    /// that are not the terminal of a recognized frame, and calls to
    /// `TryFinallyExit` outside every recognized finally frame. A flow whose
    /// entry lies inside a protected region, or that holds a frame of another
    /// form, has some. So has a Delphi constructor that unlinks the frame
    /// `ClassCreate` opened.
    pub frame_orphans: u16,
    /// Kept interrupt and trap instructions (`int`, `int3`, `ud2` and the
    /// like) and transaction starts (`xbegin`), whose successor is not
    /// modeled.
    pub traps: u16,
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
    /// The target is `TryFinallyExit`, which runs the innermost finally body
    /// of the function and returns. The call has the flag of its block
    /// (`BLOCK_TRY_FINALLY_EXIT`) for itself, only with
    /// `include_exceptions`, as that flag.
    pub runs_finally: bool,
    pub kind: CallKind,
}

impl CallRef {
    pub fn target(&self) -> Option<u32> {
        self.target_known.then_some(self.target_rva)
    }

    /// Whether it is a `call rel32` to the instruction after it, by which code
    /// gets its own address.
    pub(crate) fn goes_to_the_next(&self) -> bool {
        self.kind == CallKind::Local && self.target() == Some(self.site_rva.wrapping_add(5))
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum UnresolvedReason {
    OutsideCode,
    Unbacked,
    OutsideSpan,
    /// The target of a branch, or an address that another kind of instruction
    /// holds, is inside a kept instruction. The code that starts there is not
    /// in the flow.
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
    /// mask, a mask that a test before it may bound further, a narrow
    /// comparison or the width of a narrow register.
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
    /// The stub of an exception frame does not jump to an identified RTL
    /// handler, or its form does not match the identified handler.
    ExceptionStub,
    /// An `on` table has an implausible count, an invalid or unrelocated
    /// entry, or bytes that conflict with kept instructions.
    ExceptionTable,
    /// The normal continuation of a finally frame is missing or ambiguous.
    FinallyContinuation,
    /// The frame is nested deeper than `MAX_FRAME_DEPTH`.
    ExceptionDepth,
    /// A frame opening starts at a kept `push ebp`, but another of its
    /// instructions is not kept.
    ExceptionOpening,
}

impl UnresolvedReason {
    /// Whether it is a jump through a table that the chain does not bound,
    /// which the paths into the jump may still do.
    pub(crate) fn lacks_bound(self) -> bool {
        matches!(self, Self::JumpTableNoBound | Self::JumpTableAmbiguousBound)
    }

    /// The limit that no budget changes that gives this reason.
    pub(crate) fn limit(self) -> Option<CfgResource> {
        match self {
            Self::JumpTableTooLarge => Some(CfgResource::TableEntries),
            Self::StructureUnsettled => Some(CfgResource::RecoveryRounds),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct UnresolvedEdge {
    pub site_rva: u32,
    pub target_rva: u32,
    pub target_known: bool,
    pub reason: UnresolvedReason,
    /// The limit that no budget changes that ended the reference there. A higher
    /// one could follow it.
    pub limit: Option<CfgResource>,
}

impl UnresolvedEdge {
    /// Whether it is a direct jump out of the flow that no limit kept from being followed. What
    /// is there is another routine, or a part of this one that others share.
    pub(crate) fn is_jump_out(&self) -> bool {
        match self.reason {
            UnresolvedReason::TargetFunction => true,
            UnresolvedReason::OutsideSpan => self.target_known && self.limit.is_none(),
            _ => false,
        }
    }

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
/// Exceptional summary edge from the block that opens an exception frame to a
/// handler body (finally body, except body, `on` handler or safecall body).
/// It stands for every instruction of the protected region, which the CFG
/// does not resolve. It never satisfies a normal successor.
pub const EDGE_EXC_HANDLER: u8 = 6;
/// Normal exit of a finally body, from its terminal to the continuation
/// pushed before the body. The exceptional exit returns into the RTL and has
/// no edge.
pub const EDGE_EXC_RETURN: u8 = 7;
/// Flag of an `EDGE_EXC_HANDLER` edge, which summarizes the protected region.
pub const EDGE_FLAG_REGION_SUMMARY: u16 = 1;

/// Block flag. The block ends with the opening of an exception frame and
/// carries its `EDGE_EXC_HANDLER` edges.
pub const BLOCK_FRAME_OPEN: u8 = 0x01;
/// Block flag. Start of an except, `on` or safecall handler body.
pub const BLOCK_HANDLER_ENTRY: u8 = 0x02;
/// Block flag. Start of a finally body.
pub const BLOCK_FINALLY_ENTRY: u8 = 0x04;
/// Block flag. The block ends with the terminal of a finally body, which
/// returns into the RTL on the exceptional path.
pub const BLOCK_FINALLY_RETURN: u8 = 0x08;
/// Block flag. The block ends with a call to `RaiseExcept` or `RaiseAgain`.
/// Its fallthrough is dead and is not a successor.
pub const BLOCK_NORETURN_CALL: u8 = 0x10;
/// Block flag. The block calls `DoneExcept`, which ends an except or `on`
/// handler and returns.
pub const BLOCK_DONE_EXCEPT: u8 = 0x20;
/// Block flag. The block calls `TryFinallyExit`, which runs the innermost
/// finally body and returns.
pub const BLOCK_TRY_FINALLY_EXIT: u8 = 0x40;

/// Frame flag, always set. The protected region and the parent frame are
/// approximated from addresses. They are not dataflow facts.
pub const FRAME_REGION_APPROX: u8 = 0x01;
/// Frame flag. The RTL handler was identified by an export or import name.
pub const FRAME_STUB_BY_NAME: u8 = 0x02;
/// Frame flag. The RTL handler was identified by a byte signature.
pub const FRAME_STUB_BY_SIGNATURE: u8 = 0x04;
/// Frame flag. The finally body ends with `pop reg; jmp reg`.
pub const FRAME_INDIRECT_TERMINAL: u8 = 0x08;
/// Frame flag. The last `on` entry is an `else` handler.
pub const FRAME_HAS_ELSE: u8 = 0x10;
/// Frame flag. The normal exit of the finally frame is not in the flow, so
/// `cont_rva` is not a successor.
pub const FRAME_CONT_UNREACHED: u8 = 0x20;
/// Frame flag. The finally stub leads back to the body with a short `jmp`, so
/// it has 7 bytes and not 10.
pub const FRAME_SHORT_BACK: u8 = 0x40;
/// `ExceptionFrame::parent` of an outermost frame.
pub const NO_PARENT: u16 = u16::MAX;

/// RTL handler of an exception frame.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum FrameKind {
    /// try/finally, `HandleFinally`.
    Finally,
    /// try/except without `on`, `HandleAnyException`.
    Except,
    /// try/except with `on` clauses, `HandleOnException`.
    On,
    /// Safecall wrapper, `HandleAutoException`.
    SafeCall,
}

/// One recognized Delphi exception frame. Addresses are RVAs, 0 when absent.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExceptionFrame {
    /// `push ebp` of the opening.
    pub open_rva: u32,
    /// The stub `jmp` to the RTL handler.
    pub handler_rva: u32,
    /// Finally body, except or safecall body, or the `on` table.
    pub body_rva: u32,
    /// Finally continuation, or the end of an except or `on` construct.
    pub cont_rva: u32,
    /// Terminal of a finally body.
    pub terminal_rva: u32,
    /// Approximate protected region, `region_start..region_end`.
    pub region_start: u32,
    pub region_end: u32,
    /// `on` entries, `on_entries[entries_first..entries_first + entries_len]`.
    pub entries_first: u32,
    /// Index of the enclosing frame in `Flow::exception_frames`, or
    /// `NO_PARENT`. Approximate, from the regions.
    pub parent: u16,
    pub entries_len: u16,
    pub kind: FrameKind,
    pub flags: u8,
}

/// One `on` clause. A zero cell is the `else` clause.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OnEntry {
    /// Cell that holds the class reference (a VMT pointer or an import slot).
    pub class_cell_rva: u32,
    pub handler_rva: u32,
}

/// Kind of table data inside an executable section.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum DataKind {
    AddressTable,
    IndexTable,
    /// Count and entries of an `on` table after its stub.
    ExceptionTable,
}

/// Bytes of a confirmed table or of a recognized `on` table. Instructions
/// never overlap them.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct DataRange {
    pub start_rva: u32,
    pub len: u32,
    pub kind: DataKind,
}

/// By address and kind, the longest first.
impl Ord for DataRange {
    fn cmp(&self, other: &Self) -> Ordering {
        let key = |range: &Self| (range.start_rva, range.kind as u8, Reverse(range.len));
        key(self).cmp(&key(other))
    }
}

impl PartialOrd for DataRange {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// What the paths into the jump of a table prove of its selector, which takes
/// the values from `low` on. The first entry of the table is the one of `low`.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct RegionBound {
    pub site_rva: u32,
    pub low: i32,
    /// The two lowest addresses where a path leaves the region without the
    /// jump, 0 for none.
    pub exits: [u32; 2],
    pub more_exits: bool,
    /// Where code that goes in from outside of the region may bring the jump
    /// another value, as ranges in order that do not meet.
    pub stretch: Vec<(u32, u32)>,
}

impl RegionBound {
    /// The bytes that it holds apart from itself.
    pub(crate) fn held_bytes(&self) -> u64 {
        self.stretch.capacity() as u64 * size_of::<(u32, u32)>() as u64
    }
}

/// How the extension of a flow ended.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) enum Ended {
    /// No table lacked a bound, so the flow is the one without the extension.
    #[default]
    Same,
    Accepted,
    /// By its rules, or by a limit that no budget changes. The flow has the
    /// bounds found until then and proves nothing, or is empty without any.
    Refused,
    /// By a quota, in any phase.
    Stopped,
}

/// What the extension of a flow did. It stays outside [`Flow`], so that the
/// flows without one keep their size.
#[derive(Debug, Default)]
pub(crate) struct Extension {
    pub ended: Ended,
    /// The first limit that no budget changes that left one of its tables
    /// without a bound, or that ended its rounds.
    pub limit: Option<CfgResource>,
    /// By site, for the tables that no chain bounds.
    pub bounds: Vec<RegionBound>,
    /// The jumps that only a limit of their region left without a bound, by site,
    /// when it is refused without a flow. Its bytes are retained.
    pub limits: Vec<(u32, CfgResource)>,
}

impl Extension {
    pub fn limit_bytes(limits: &Vec<(u32, CfgResource)>) -> u64 {
        (limits.capacity() * size_of::<(u32, CfgResource)>()) as u64
    }
}

/// Descriptor of a confirmed jump table. The value-to-target map is not
/// stored; it is read again from the image when a consumer needs it. In an
/// extended flow, the values of a table with a [`RegionBound`] start at its
/// `low`, its chain is the jump alone, and its default is 0.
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
    /// First instruction of the bound chain, the comparison of the selector
    /// or, for a mask bound, the `and`. The chain from there to the site
    /// dominates the jump within the flow.
    pub chain_rva: u32,
    /// Register that the comparison or the mask bounds, as written there
    /// (`cl` for `cmp cl, n` widened before the jump).
    pub selector: crate::x86::Register,
}

/// How the final overlap resolution of a flow chose its instructions.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub enum OverlapResolution {
    /// The exact resolution chose them, or no candidates overlapped.
    #[default]
    Exact,
    /// The exact resolution ran out of work, and the greedy fallback kept a
    /// coherent subset of lower addresses first. The subset is free of
    /// overlaps, but it is not the subset of the exact resolution, so the
    /// flow is evidence of what it holds and never of what it left out. Such
    /// a flow is always `Partial`.
    Greedy,
}

#[derive(Debug)]
pub struct Flow {
    pub key: FlowKey,
    pub status: FlowStatus,
    /// The first limit of a single flow that no budget changes that ended this one, as
    /// the one of its blocks. `status` has only the first reason of any kind. The limit
    /// that ended one reference is in [`UnresolvedEdge::limit`].
    pub limit: Option<CfgResource>,
    pub blocks: Vec<BasicBlock>,
    pub edges: Vec<Edge>,
    pub calls: Vec<CallRef>,
    pub unresolved: Vec<UnresolvedEdge>,
    block_index: Vec<u32>,
    /// Confirmed jump tables, ordered by site.
    pub jump_tables: Vec<JumpTable>,
    /// Table bytes of `jump_tables` and of the `on` tables of
    /// `exception_frames`, ordered by start.
    pub data_ranges: Vec<DataRange>,
    /// Recognized exception frames, ordered by opening.
    pub exception_frames: Vec<ExceptionFrame>,
    /// `on` entries of `exception_frames`, in frame and table order.
    pub on_entries: Vec<OnEntry>,
    pub live_bytes: u64,
    pub metrics: FlowMetrics,
    /// Whether the instructions come from the exact overlap resolution or
    /// from its greedy fallback.
    pub overlap_resolution: OverlapResolution,
}

/// Upper bound of the comparisons of one binary search over `len` items.
/// The standard library halves the remaining size rounding up, which takes
/// `ceil(log2(len))` comparisons, and compares once more at the end. The bit
/// length of `len` plus one bounds that for every `len`, zero included.
pub(crate) fn search_work(len: usize) -> u64 {
    u64::from(usize::BITS - len.leading_zeros()) + 1
}

/// Comparisons of an unstable sort of `entries` keys.
pub(crate) fn sort_work(entries: usize) -> u64 {
    let levels = u64::from(entries.max(1).ilog2() + 1);
    (entries as u64).saturating_mul(levels)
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

    /// Whether recovery from the entry of this flow left no successor
    /// pending, under the hypotheses the CFG models. Then an address the
    /// flow does not hold is not reached from this entry by the modeled
    /// transfers. It does not prove that the address is data, that no other
    /// function holds it, that every function of the image was recovered, or
    /// that exceptional execution is fully described.
    ///
    /// It requires both structure families (`include_exceptions` and
    /// `include_jump_tables`), a `Complete` status, no frame transition of a
    /// frame the flow does not hold (`FlowMetrics::frame_orphans`), no trap
    /// (`FlowMetrics::traps`), and no unresolved reference other than an
    /// unresolved call or a direct jump to another function
    /// (`UnresolvedReason::TargetFunction`). Any other unresolved reference
    /// (an indirect or far branch, a target outside the span or the code, a
    /// deferred or overlapping target, a rejected jump table or exception
    /// frame) leaves a successor unknown.
    ///
    /// The hypotheses are that calls return unless they call `RaiseExcept`
    /// or `RaiseAgain`, that a direct jump to a start with strong metadata
    /// leaves the function, that the exceptional exit of a finally body and
    /// the propagation of an exception leave the function through the RTL,
    /// and that the entry is not inside the protected region of a frame
    /// opened before it. That last one is checked only through the frame
    /// transitions the flow reaches, so a flow whose paths never leave such a
    /// region normally is not told apart. A frame opened by a called routine
    /// counts as one the flow does not hold where the function unlinks it
    /// outside of the recognized frames, so a Delphi constructor that unlinks
    /// the frame of `ClassCreate` is never exhaustive. The flow does not show
    /// the handler of a frame that is linked without a write through `fs`, of
    /// one that is linked inside a recognized frame, where the write looks
    /// like its unlinking, of one whose handler is replaced after it is
    /// linked, nor of one that a called routine opens, unless the function
    /// unlinks it outside of the recognized frames.
    ///
    /// The bound of a jump table supposes more of the execution, and the flow
    /// may have no sign of it when it is false. The bytes of the code and of
    /// the tables do not change, the decoder names every register that an
    /// instruction writes, the execution starts at the entry and a call to one
    /// of the two routines above never returns. No handler of another function
    /// resumes the execution in the middle of the flow. A `ret` or an indirect
    /// call that comes back into the flow goes to an address that the flow
    /// shows, and the code outside of the flow neither jumps nor falls into the
    /// middle of it.
    pub fn exhaustive(&self) -> bool {
        let options = self.key.options;
        options.include_exceptions
            && options.include_jump_tables
            && self.status == FlowStatus::Complete
            && matches!(self.unfollowed(), None | Some(Unfollowed::OtherFunction))
    }

    /// The first thing that the flow does not follow, in the order of
    /// [`Unfollowed`]. `OtherFunction` means that there is nothing else, and
    /// does not prevent the flow from being exhaustive, which also depends on
    /// its status and its options.
    pub fn unfollowed(&self) -> Option<Unfollowed> {
        if self.metrics.traps > 0 {
            return Some(Unfollowed::Trap);
        }
        if self.metrics.frame_orphans > 0 {
            return Some(Unfollowed::Frame);
        }
        let mut other_function = None;
        for edge in &self.unresolved {
            if edge.reason == UnresolvedReason::TargetFunction {
                other_function = Some(Unfollowed::OtherFunction);
            } else if !self
                .calls
                .binary_search_by_key(&edge.site_rva, |call| call.site_rva)
                .is_ok_and(|at| self.calls[at].kind == CallKind::Unresolved(edge.reason))
            {
                return Some(Unfollowed::Reference(edge.reason));
            }
        }
        other_function
    }

    /// Whether a jump or a return of the flow goes to another code segment
    /// (`UnresolvedReason::FarBranch`), whose code no flow shows.
    pub(crate) fn leaves_the_segment(&self) -> bool {
        self.unresolved.iter().any(|edge| {
            edge.reason == UnresolvedReason::FarBranch
                && self
                    .calls
                    .binary_search_by_key(&edge.site_rva, |call| call.site_rva)
                    .is_err()
        })
    }

    /// Upper bound of the work of `exhaustive` and of `unfollowed`, one binary
    /// search over the calls for every unresolved reference, charged before
    /// each one runs.
    pub fn exhaustive_work(&self) -> u64 {
        (self.unresolved.len() as u64).saturating_mul(search_work(self.calls.len()))
    }

    /// The first limit that no budget changes that left something out, [`Flow::limit`]
    /// or the one of a reference. A flow with one is never exact. Reads each reference
    /// once.
    pub fn first_limit(&self) -> Option<CfgResource> {
        let of_references = || self.unresolved.iter().find_map(|edge| edge.limit);
        self.limit.or_else(of_references)
    }

    pub(crate) fn empty(key: FlowKey, status: FlowStatus) -> Self {
        Self {
            key,
            status,
            limit: fixed_limit(status),
            blocks: Vec::new(),
            edges: Vec::new(),
            calls: Vec::new(),
            unresolved: Vec::new(),
            block_index: Vec::new(),
            jump_tables: Vec::new(),
            data_ranges: Vec::new(),
            exception_frames: Vec::new(),
            on_entries: Vec::new(),
            live_bytes: 0,
            metrics: FlowMetrics::default(),
            overlap_resolution: OverlapResolution::Exact,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        CfgResource, FINISH_WORK_PER_OVERLAPPING_INSTRUCTION, UnresolvedReason, fallback_work,
        search_work,
    };
    use std::cell::Cell;

    /// Most comparator and predicate calls of `binary_search_by_key` and
    /// `partition_point` over `len` sorted items, for every key below, at and
    /// above each item.
    fn most_comparisons(len: usize) -> u64 {
        let items: Vec<u64> = (0..len as u64).map(|item| 2 * item + 1).collect();
        let calls = Cell::new(0u64);
        let mut most = 0;
        for key in 0..=2 * len as u64 + 1 {
            calls.set(0);
            let _ = items.binary_search_by_key(&key, |&item| {
                calls.set(calls.get() + 1);
                item
            });
            most = most.max(calls.get());
            calls.set(0);
            let _ = items.partition_point(|&item| {
                calls.set(calls.get() + 1);
                item <= key
            });
            most = most.max(calls.get());
        }
        most
    }

    /// `OverlapResolution` sits in the padding of `Flow`, so the slot that
    /// the cache charges per entry did not grow with it.
    #[cfg(target_pointer_width = "64")]
    #[test]
    fn the_overlap_resolution_keeps_the_size_of_a_flow() {
        assert_eq!(size_of::<super::Flow>(), 344);
    }

    /// The chain and the selector of a jump table add 8 bytes to its
    /// descriptor, and the selector fits the padding of the round record.
    #[test]
    fn the_bound_chain_grows_a_table_descriptor_by_eight_bytes() {
        assert_eq!(size_of::<crate::x86::Register>(), 1);
        assert_eq!(size_of::<super::JumpTable>(), 32);
        assert_eq!(super::build::table_record_size(), 40);
    }

    #[test]
    fn only_a_reason_that_a_limit_gives_names_it() {
        for (reason, limit) in [
            (
                UnresolvedReason::JumpTableTooLarge,
                Some(CfgResource::TableEntries),
            ),
            (
                UnresolvedReason::StructureUnsettled,
                Some(CfgResource::RecoveryRounds),
            ),
            (UnresolvedReason::JumpTableNoBound, None),
            (UnresolvedReason::JumpTableUnrelocated, None),
        ] {
            assert_eq!(reason.limit(), limit, "{reason:?}");
        }
    }

    #[test]
    fn search_work_bounds_the_comparisons_of_the_standard_searches() {
        let sizes = [
            0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 63, 64, 65, 127, 1000, 1025,
        ];
        for len in sizes.into_iter().chain(0..300) {
            let most = most_comparisons(len);
            assert!(most <= search_work(len), "{len} items, {most} comparisons");
        }
        // Sizes that are not powers of two need one comparison more than the
        // bit length, which the bound covers.
        for len in [3, 5, 7, 9, 63, 65] {
            assert_eq!(
                most_comparisons(len),
                u64::from(usize::BITS - len.leading_zeros()) + 1
            );
        }
        assert!(most_comparisons(0) <= search_work(0));
        assert_eq!(search_work(usize::MAX), u64::from(usize::BITS) + 1);
    }

    /// Below 131,072 candidates the reserve of the fallback is 117 units per
    /// candidate and once more. From there each bit of the count adds 4 units
    /// per candidate, so the increase for one candidate more is the whole
    /// difference at a power of two. Per candidate it stays above the bound
    /// of the fallback, `4 s + 38`, and above the `s + 1` paid once per flow,
    /// and it saturates instead of overflowing.
    #[test]
    fn the_fallback_reserve_grows_with_the_bits_of_the_candidate_count() {
        for count in 0..1 << 17 {
            assert_eq!(fallback_work(count), 117 * (count as u64 + 1), "{count}");
        }
        assert_eq!(FINISH_WORK_PER_OVERLAPPING_INSTRUCTION, 117);
        let per = |count: usize| fallback_work(count) / (count as u64 + 1);
        assert_eq!(per(131_071), 117);
        assert_eq!(per(131_072), 121);
        assert_eq!(per(131_073), 121);
        assert_eq!(fallback_work(131_072) - fallback_work(131_071), 524_409);
        assert_eq!(fallback_work(131_073) - fallback_work(131_072), 121);
        assert_eq!(per(262_143), 121);
        assert_eq!(per(262_144), 125);
        assert_eq!(per(1 << 20), 133);
        let largest = u32::MAX as usize;
        assert_eq!(per(largest), 117 + 4 * 15);
        assert_eq!(fallback_work(largest), 177 * (1 << 32));
        assert_eq!(fallback_work(usize::MAX), u64::MAX);
        let mut sizes: Vec<usize> = (0..usize::BITS)
            .flat_map(|bit| {
                let power = 1usize << bit;
                [power - 1, power, power + 1]
            })
            .collect();
        sizes.push(usize::MAX - 1);
        sizes.sort_unstable();
        for pair in sizes.windows(2) {
            assert!(fallback_work(pair[0]) <= fallback_work(pair[1]), "{pair:?}");
        }
        for count in sizes.into_iter().filter(|&count| count <= largest) {
            let search = search_work(count);
            assert!(per(count) >= 4 * search + 38, "{count}");
            assert!(per(count) > search, "{count}");
            if search >= 18 {
                assert_eq!(per(count), 4 * search + 38 + 7, "{count}");
            }
        }
    }
}
