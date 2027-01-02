//! Flow construction with exploration, overlap resolution, blocks, edges and calls.
//!
//! Construction has two phases. Exploration decodes every candidate address
//! reachable from the entry through fallthroughs and followed branch targets.
//! Decoding one address does not depend on any other, so the explored set is
//! the same for every queue order unless a quota stops exploration. Resolution
//! then picks the consistent instruction set from those candidates, and blocks,
//! edges, calls and unresolved references are derived only from that set.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::mem::size_of;

use iced_x86::{ConditionCode, FlowControl, Mnemonic};

use super::budget::{FaultSite, LoanError, parent_resource};
use super::*;
use crate::claim::{budget_cause, fixed_limit};
use crate::code_index::{CodeIndex, StartEvidence};
use crate::symbols::{ImportSlot, ImportTable};
use crate::x86::{
    BranchKind, CodeSize, DecodeError, Decoder, Instruction, MemorySize, OpAccess, OperandKind,
    Register,
};
use crate::{PeView, Rva, Va};

mod address_map;
mod bound;
mod exceptions;
mod overlap;
#[cfg(test)]
pub(crate) use overlap::{take_meter, with_ceiling};
mod paths;
mod region;
mod rounds;
mod rtl;
mod tables;
#[cfg(test)]
mod work_tests;

use address_map::AddressMap;
use exceptions::{FramePoints, PointRole};
pub(crate) use exceptions::{closes_a_frame, finally_body, is_finally_stub, opening_handler};
use rounds::{Candidates, StructureState};
use rtl::Mark;
pub(crate) use rtl::routine_at;
#[cfg(test)]
pub(crate) use tables::table_record_size;
pub(crate) use tables::{RelocationIndex, RunBound, run_bound, run_table, table_form};

const STRONG_TRANSFER_EVIDENCE: u8 =
    StartEvidence::EXPORT | StartEvidence::PUBLISHED_METHOD | StartEvidence::VMT_SLOT;

/// Rounds in which resolution may restore candidates rejected by an
/// instruction that later became unreachable.
const MAX_REPAIR_ROUNDS: u32 = 16;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum CallClass {
    None,
    Local,
    ImportUnambiguous,
    ImportAmbiguous,
    Unresolved,
}

#[derive(Clone, Copy, Debug)]
struct Decoded {
    len: u8,
    flow: FlowControl,
    condition: ConditionCode,
    /// Direct branch target, call target for calls, table displacement of a
    /// `jmp [index*4+disp32]`, or the address that any other instruction
    /// holds.
    target: Option<u32>,
    /// Why a branch target is not followed, or why a call is unresolved.
    issue: Option<UnresolvedReason>,
    call: CallClass,
    /// Index register of a `jmp [index*4+disp32]`, `Register::None` otherwise.
    table_index: Register,
    /// Role of the instruction in exception handling, set only with
    /// `include_exceptions`.
    mark: Mark,
    /// The address that the instruction holds ([`Decoded::other_entry`]) is
    /// inside a kept instruction. Set by `finish`.
    inside: bool,
}

impl Decoded {
    fn end(&self, start: u32) -> u32 {
        start.saturating_add(u32::from(self.len))
    }

    /// Whether the next instruction is a normal successor. A call that does
    /// not return has a dead fallthrough.
    fn falls_through(&self) -> bool {
        self.mark != Mark::NoReturn && goes_on(self.flow)
    }

    /// Branch target that exploration follows.
    fn followed_branch(&self) -> Option<u32> {
        if matches!(
            self.flow,
            FlowControl::ConditionalBranch | FlowControl::UnconditionalBranch
        ) && self.issue.is_none()
        {
            self.target
        } else {
            None
        }
    }

    /// Whether it is a direct jump that exploration follows.
    fn jumps(&self) -> bool {
        self.flow == FlowControl::UnconditionalBranch && self.followed_branch().is_some()
    }

    /// Address that the instruction holds and that is no edge of the flow,
    /// which is the target of a jump or call that leaves for another function
    /// or goes through a far pointer, the one of an `xbegin`, or a constant,
    /// which a `ret` or an indirect call may go to. When it is an instruction
    /// of this flow, the flow may be entered there.
    fn other_entry(&self) -> Option<u32> {
        if self.table_index == Register::None && self.followed_branch().is_none() {
            self.target
        } else {
            None
        }
    }

    /// Address where the flow may be entered because of the instruction.
    fn way_in(&self) -> Option<u32> {
        self.followed_branch().or_else(|| self.other_entry())
    }

    /// Target that an unresolved reference shows. The one of a far pointer
    /// depends on its segment too.
    fn shown_target(&self) -> Option<u32> {
        self.target
            .filter(|_| self.issue != Some(UnresolvedReason::FarBranch))
    }

    /// Intraprocedural successors inside the span.
    fn successors(&self, start: u32, end_rva: u32) -> [Option<u32>; 2] {
        let next = self.end(start);
        [
            self.followed_branch(),
            (self.falls_through() && next < end_rva).then_some(next),
        ]
    }

    fn table(&self) -> Option<tables::TableForm> {
        (self.table_index != Register::None)
            .then(|| tables::TableForm::new(self.table_index, self.target.unwrap_or(0)))
    }

    fn call_kind(&self) -> Option<CallKind> {
        match self.call {
            CallClass::None => None,
            CallClass::Local => Some(CallKind::Local),
            CallClass::ImportUnambiguous => Some(CallKind::ImportUnambiguous),
            CallClass::ImportAmbiguous => Some(CallKind::ImportAmbiguous),
            CallClass::Unresolved => Some(CallKind::Unresolved(
                self.issue.unwrap_or(UnresolvedReason::Indirect),
            )),
        }
    }
}

/// A candidate address whose decoding failed. It ends that path only.
#[derive(Clone, Copy, Debug)]
enum Failure {
    Invalid,
    /// The instruction crosses the span or section end.
    Crosses,
}

/// Why `finish` lost decoded instructions of a flow, emptying it or
/// stopping its blocks early. Only `Reserve` means that the bytes held for
/// `finish` did not cover it. The other kinds are quotas that `finish`
/// checks on purpose.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum FinishLoss {
    /// Temporary, live or parent memory refused while finishing.
    Reserve,
    /// The finished flow does not fit the retained quota.
    Retained,
    /// The finished flow exceeds `single_flow_bytes`.
    SingleFlow,
    /// Flow, session or parent work, which the work reserve does not bound.
    Work,
    /// Count quotas such as blocks and edges, and structural conflicts.
    Quota,
}

#[cfg(test)]
impl FinishLoss {
    fn of(reason: PartialReason) -> Self {
        match reason {
            PartialReason::Resource(
                CfgResource::TempMemory | CfgResource::LiveMemory | CfgResource::ParentMemory,
            ) => Self::Reserve,
            PartialReason::Resource(CfgResource::RetainedMemory) => Self::Retained,
            PartialReason::Resource(CfgResource::SingleFlow) => Self::SingleFlow,
            PartialReason::Resource(
                CfgResource::FlowWork
                | CfgResource::SessionWork
                | CfgResource::ParentWork
                | CfgResource::Redecode,
            ) => Self::Work,
            _ => Self::Quota,
        }
    }
}

#[cfg(test)]
thread_local! {
    /// Flows whose decoded instructions `finish` lost, by kind of loss.
    pub(crate) static FINISH_LOSSES: std::cell::Cell<[u64; 5]> =
        const { std::cell::Cell::new([0; 5]) };
}

#[cfg(test)]
fn note_finish_loss(reason: PartialReason) {
    FINISH_LOSSES.with(|losses| {
        let mut counts = losses.get();
        counts[FinishLoss::of(reason) as usize] += 1;
        losses.set(counts);
    });
}

/// Heap bound of one node of a standard library B-tree with keys `K` and
/// values `V`. A leaf holds a parent pointer, its index in the parent, its
/// length and up to 11 keys and 11 values. An internal node adds 12 child
/// pointers. The layout is not public, so `btree_bounds_cover_the_heap`
/// checks this bound against the allocator.
const fn btree_node_bytes<K, V>() -> u64 {
    let pointer = size_of::<usize>();
    let align = max_usize(
        align_of::<usize>(),
        max_usize(align_of::<K>(), align_of::<V>()),
    );
    let leaf =
        (pointer + 2 + 2 + 11 * size_of::<K>() + 11 * size_of::<V>()).next_multiple_of(align);
    (leaf + 12 * pointer) as u64
}

const fn max_usize(a: usize, b: usize) -> usize {
    if a > b { a } else { b }
}

/// Charge per entry of a B-tree. Every node except the root holds at least
/// 5 entries after any insertion or removal, so a tree of `n` entries has
/// at most `1 + (n - 1) / 5` nodes. A fifth of a node per entry, plus the
/// root charged once while the tree exists, covers it at every allocation.
const fn btree_entry_bytes<K, V>() -> u64 {
    btree_node_bytes::<K, V>().div_ceil(5)
}

/// Decoded instructions, by start.
const TEMP_INSTRUCTION_BYTES: u64 = btree_entry_bytes::<u32, Decoded>();
/// Pending addresses, and leaders and rejected candidates.
const QUEUE_BYTES: u64 = btree_entry_bytes::<u32, ()>();
const TEMP_LEADER_BYTES: u64 = btree_entry_bytes::<u32, ()>();
const REJECTED_BYTES: u64 = btree_entry_bytes::<u32, ()>();
const FAILED_BYTES: u64 = btree_entry_bytes::<u32, Failure>();
/// Roots of the decoded, failed, rejected and pending trees, charged before
/// the first entry and kept until the trees are dropped.
const FLOW_TREE_BYTES: u64 = btree_node_bytes::<u32, Decoded>()
    + btree_node_bytes::<u32, Failure>()
    + 2 * btree_node_bytes::<u32, ()>();
/// Root of the leader tree of `finish`.
const LEADER_TREE_BYTES: u64 = btree_node_bytes::<u32, ()>();

/// Asked by `finish` when the transfer of a flow of the given status and size
/// to the retained pool is refused. It may evict cached flows and returns
/// whether the flow fits the retained quota now.
pub(crate) type MakeRoom<'r> =
    &'r mut dyn for<'q> FnMut(&mut CfgBudget<'q>, FlowStatus, u64) -> bool;

struct Builder<'a, 'b, 'c> {
    image: &'a PeView<'a>,
    index: &'a CodeIndex<'a>,
    imports: &'a ImportTable<'a>,
    options: FlowOptions,
    start_rva: u32,
    end_rva: u32,
    /// The end comes from `max_span`, not from the section end.
    span_limited: bool,
    /// The end of the section, which no larger span gets past.
    section_end: u32,
    decoded: BTreeMap<u32, Decoded>,
    failed: BTreeMap<u32, Failure>,
    rejected: BTreeSet<u32>,
    pending: BTreeSet<u32>,
    stop: Option<PartialReason>,
    metrics: FlowMetrics,
    temp_bytes: u64,
    finish_work: u64,
    finish_temp: u64,
    /// Two decoded candidates overlap, so `finish_work` holds
    /// `fallback_work` of the candidates.
    overlap_seen: bool,
    /// Structures of the settled recovery state.
    structures: StructureState,
    /// Finish work and bytes kept aside for the structures of the current state.
    structure_finish: (u64, u64),
    /// Recovery did not settle every recognized structure.
    unsettled: bool,
    /// Recovery already applied the final resolution.
    resolved: bool,
    /// The final resolution fell back to the greedy one.
    greedy: bool,
    /// The repair rounds ended before the final resolution did.
    unrepaired: bool,
    /// Exploration started from a structure target, so the explored set may
    /// hold candidates that only an abandoned structure reaches.
    structural_roots: bool,
    /// The decoded instructions that a round reads.
    candidates: Candidates,
    /// Work that the regions of the flow may still do. Only the second phase
    /// of an extended flow has regions.
    region_work: Option<u64>,
    /// The first limit that the search for the bound of a table came to.
    table_limit: Option<CfgResource>,
    /// Why the second phase did not settle, which leaves the flow empty.
    withdrawn: Option<PartialReason>,
    /// Where an extended flow says how it ended and what its regions proved.
    extension: Option<&'b mut Extension>,
    #[cfg(test)]
    reverse_pending: bool,
    /// Push candidates examined for finally continuations.
    #[cfg(test)]
    continuation_probes: u64,
    /// What `finish` puts in [`Flow::limit`].
    limit: Option<CfgResource>,
    /// Asked to make room when the final transfer is refused.
    make_room: Option<MakeRoom<'b>>,
    budget: &'b mut CfgBudget<'c>,
}

/// Builds the flow of `start`. `make_room`, given by the cache, can evict
/// cached flows when the finished flow does not fit the retained quota. Only
/// options that ask for the extension use `extension`, whose bounds count in
/// the bytes of the flow.
#[allow(clippy::too_many_arguments)]
pub(crate) fn build_flow_accounted<'a, 'b, 'c>(
    image: &'a PeView<'a>,
    index: &'a CodeIndex<'a>,
    imports: &'a ImportTable<'a>,
    start: Va,
    options: FlowOptions,
    budget: &'b mut CfgBudget<'c>,
    build_kind: BuildKind,
    make_room: Option<MakeRoom<'b>>,
    extension: Option<&'b mut Extension>,
) -> Result<Flow, CfgError> {
    let decode_kind = WorkKind::from(build_kind);
    if image.id() != index.image_id() || image.id() != imports.image_id() {
        return Err(CfgError::ImageMismatch);
    }
    let key = FlowKey {
        image_id: image.id(),
        start,
        options,
    };
    let Some(start_rva) = image.va_to_rva(start) else {
        return Ok(Flow::empty(
            key,
            FlowStatus::Failed(FlowFailure::InvalidStart),
        ));
    };
    if !matches!(image.code_class(start), crate::CodeClass::Code) {
        return Ok(Flow::empty(
            key,
            FlowStatus::Failed(FlowFailure::InvalidStart),
        ));
    }
    let section_end = image
        .section_at(start_rva)
        .map(|section| section.rva.0.saturating_add(section.content_size()))
        .unwrap_or(start_rva.0);
    let span_end = start_rva.0.saturating_add(options.max_span);
    let end_rva = span_end.min(section_end);
    budget.reset_flow_work();
    let mut builder = Builder::new(image, index, imports, options, start_rva.0, end_rva, budget);
    builder.span_limited = span_end <= section_end;
    builder.section_end = section_end;
    builder.make_room = make_room;
    builder.extension = extension.filter(|_| options.extend);
    if let Err(stop) = builder.temp_reserve(FLOW_TREE_BYTES) {
        builder.stop(stop);
        return Ok(builder.finish(key));
    }
    builder.enqueue(start_rva.0);
    let mut decoder = match builder.budget.lend_decoder(image) {
        Ok(decoder) => decoder,
        Err(LoanError::Stop(stop)) => {
            builder.stop(stop);
            return Ok(builder.finish(key));
        }
        Err(LoanError::Image) => return Ok(builder.finish(key)),
    };
    let work_before = builder.budget.session_work();
    if options.recovers_structures() {
        builder.recover_structures(&mut decoder, decode_kind);
    } else {
        builder.decode(&mut decoder, decode_kind);
    }
    drop(decoder);
    let decode_work = builder.budget.session_work().saturating_sub(work_before);
    match build_kind {
        BuildKind::Reconstruction => builder.metrics.reconstruction_work = decode_work,
        BuildKind::InitialDecode => builder.metrics.initial_decode_work = decode_work,
    }
    Ok(builder.finish(key))
}

impl<'a, 'b, 'c> Builder<'a, 'b, 'c> {
    fn new(
        image: &'a PeView<'a>,
        index: &'a CodeIndex<'a>,
        imports: &'a ImportTable<'a>,
        options: FlowOptions,
        start_rva: u32,
        end_rva: u32,
        budget: &'b mut CfgBudget<'c>,
    ) -> Self {
        Self {
            image,
            index,
            imports,
            options,
            start_rva,
            end_rva,
            span_limited: false,
            section_end: end_rva,
            decoded: BTreeMap::new(),
            failed: BTreeMap::new(),
            rejected: BTreeSet::new(),
            pending: BTreeSet::new(),
            stop: None,
            metrics: FlowMetrics::default(),
            temp_bytes: 0,
            finish_work: 0,
            finish_temp: 0,
            overlap_seen: false,
            greedy: false,
            unrepaired: false,
            structures: StructureState::default(),
            structure_finish: (0, 0),
            unsettled: false,
            resolved: false,
            structural_roots: false,
            candidates: Candidates::default(),
            region_work: None,
            table_limit: None,
            withdrawn: None,
            extension: None,
            #[cfg(test)]
            reverse_pending: false,
            #[cfg(test)]
            continuation_probes: 0,
            limit: None,
            make_room: None,
            budget,
        }
    }

    fn stop(&mut self, stop: CfgStop) {
        self.stop_with(PartialReason::Resource(stop.resource()));
    }

    fn stop_with(&mut self, reason: PartialReason) {
        if self.stop.is_none() {
            self.stop = Some(reason);
        }
    }

    #[cfg_attr(test, track_caller)]
    fn temp_reserve(&mut self, bytes: u64) -> Result<(), CfgStop> {
        self.budget.reserve_temp(bytes)?;
        self.temp_bytes = self.temp_bytes.saturating_add(bytes);
        Ok(())
    }

    #[cfg_attr(test, track_caller)]
    fn temp_release(&mut self, bytes: u64) {
        release_temp_accounted(
            self.budget,
            &mut self.temp_bytes,
            bytes,
            FaultSite::BuilderTemp,
        );
    }

    fn sync_finish_reserve(&mut self) -> Result<(), CfgStop> {
        self.budget.set_finish_reserve(
            self.finish_work.saturating_add(self.structure_finish.0),
            self.finish_temp.saturating_add(self.structure_finish.1),
        )
    }

    fn enqueue(&mut self, target: u32) {
        if self.pending.contains(&target)
            || self.decoded.contains_key(&target)
            || self.failed.contains_key(&target)
        {
            return;
        }
        if let Err(stop) = self.temp_reserve(QUEUE_BYTES) {
            self.stop(stop);
            return;
        }
        self.pending.insert(target);
    }

    fn pop_pending(&mut self) -> Option<u32> {
        #[cfg(test)]
        let entry = if self.reverse_pending {
            self.pending.pop_last()?
        } else {
            self.pending.pop_first()?
        };
        #[cfg(not(test))]
        let entry = self.pending.pop_first()?;
        self.temp_release(QUEUE_BYTES);
        Some(entry)
    }

    fn mark_failed(&mut self, pc: u32, failure: Failure) {
        if let Err(stop) = self.temp_reserve(FAILED_BYTES) {
            self.stop(stop);
            return;
        }
        self.failed.insert(pc, failure);
    }

    /// Why a direct branch target is not followed. Strong metadata marks an
    /// exit to a separate function in either direction from the entry, before
    /// the span limit applies. Other targets outside the span stay
    /// `OutsideSpan`, so a backward jump is never presumed to be a tail call.
    fn branch_issue(&self, target: u32) -> Option<UnresolvedReason> {
        let va = Va(self.image.image_base().0 + u64::from(target));
        let class = self.image.code_class(va);
        if target != self.start_rva
            && matches!(class, crate::CodeClass::Code)
            && starts_a_function(self.index, va)
        {
            return Some(UnresolvedReason::TargetFunction);
        }
        if target < self.start_rva || target >= self.end_rva {
            return Some(UnresolvedReason::OutsideSpan);
        }
        match class {
            crate::CodeClass::Code => None,
            crate::CodeClass::Unbacked => Some(UnresolvedReason::Unbacked),
            crate::CodeClass::Outside => Some(UnresolvedReason::OutsideCode),
        }
    }

    fn record(&self, instruction: &Instruction) -> Decoded {
        let (target, issue, call) = match instruction.flow {
            FlowControl::Call | FlowControl::IndirectCall => {
                let (target, kind) = call_target(self.image, self.imports, instruction);
                let (call, issue) = match kind {
                    CallKind::Local => (CallClass::Local, None),
                    CallKind::ImportUnambiguous => (CallClass::ImportUnambiguous, None),
                    CallKind::ImportAmbiguous => (CallClass::ImportAmbiguous, None),
                    CallKind::Unresolved(reason) => (CallClass::Unresolved, Some(reason)),
                };
                (target, issue, call)
            }
            FlowControl::ConditionalBranch | FlowControl::UnconditionalBranch => {
                let (target, issue) = branch_target(self.image, instruction);
                let issue = issue.or_else(|| target.and_then(|target| self.branch_issue(target)));
                (target, issue, CallClass::None)
            }
            FlowControl::IndirectBranch => match table_form(instruction) {
                Some(form) => {
                    return Decoded {
                        len: instruction.len,
                        flow: instruction.flow,
                        condition: instruction.condition,
                        target: Some(form.disp()),
                        issue: None,
                        call: CallClass::None,
                        table_index: form.index(),
                        mark: Mark::None,
                        inside: false,
                    };
                }
                None => (None, None, CallClass::None),
            },
            // it goes where the code segment that it takes from the stack is
            FlowControl::Return if instruction.mnemonic != Mnemonic::Ret => {
                (None, Some(UnresolvedReason::FarBranch), CallClass::None)
            }
            _ => (self.held_address(instruction), None, CallClass::None),
        };
        let mut decoded = Decoded {
            len: instruction.len,
            flow: instruction.flow,
            condition: instruction.condition,
            target,
            issue,
            call,
            table_index: Register::None,
            mark: Mark::None,
            inside: false,
        };
        if self.options.include_exceptions {
            decoded.mark = self.mark(instruction, &decoded);
        }
        decoded
    }

    /// Address that an instruction which is no jump or call holds, its 32-bit
    /// immediate or else the displacement of an operand without registers. It
    /// is a constant that may become a code pointer, as in `push imm32`,
    /// `mov [m], imm32` and `lea reg, [disp32]`.
    fn held_address(&self, instruction: &Instruction) -> Option<u32> {
        // The immediate, when there is one, is the last operand.
        let held = instruction
            .operands()
            .iter()
            .rev()
            .find_map(|operand| match operand.kind {
                OperandKind::Immediate { value, size: 4, .. } => Some(value),
                OperandKind::NearBranch { target, .. } => Some(target),
                OperandKind::Memory(memory)
                    if memory.base == Register::None && memory.index == Register::None =>
                {
                    Some(memory.displacement)
                }
                _ => None,
            })?;
        self.image
            .va_to_rva(Va(u64::from(held)))
            .map(|address| address.0)
    }

    /// Role of an instruction in exception handling. A `push ebp` that
    /// starts the byte form of a frame opening, a call to an RTL routine with
    /// a known effect on the flow, a write through `fs` or a `ret` right
    /// before a `HandleFinally` stub.
    fn mark(&self, instruction: &Instruction, decoded: &Decoded) -> Mark {
        if writes_fs(instruction) {
            return Mark::FrameLink;
        }
        if instruction.flow == FlowControl::Return && instruction.len == 1 {
            let rva = instruction
                .address
                .0
                .wrapping_sub(self.image.image_base().0) as u32;
            return match rva
                .checked_add(1)
                .and_then(|stub| exceptions::direct_jump(self.bytes_at(stub), stub))
                .and_then(|target| rtl::identify(self.image, self.index, self.imports, target))
            {
                Some((rtl::Routine::HandleFinally, _)) => Mark::FinallyReturn,
                _ => Mark::None,
            };
        }
        match decoded.call_kind() {
            Some(kind) => {
                rtl::call_mark(self.image, self.index, self.imports, kind, decoded.target)
            }
            None if instruction.code == iced_x86::Code::Push_r32
                && instruction.len == 1
                && matches!(
                    instruction.operands().first().map(|operand| operand.kind),
                    Some(OperandKind::Register(Register::EBP))
                ) =>
            {
                let rva = instruction
                    .address
                    .0
                    .wrapping_sub(self.image.image_base().0) as u32;
                if exceptions::opening(self.image, rva).is_some() {
                    Mark::FrameOpen
                } else {
                    Mark::None
                }
            }
            None => Mark::None,
        }
    }

    /// Whether the instruction of `len` bytes at `pc` overlaps a decoded
    /// candidate. An instruction has at most 15 bytes, so only candidates
    /// that start up to 14 bytes before `pc` or inside it can overlap it.
    fn overlaps_decoded(&self, pc: u32, len: u32) -> bool {
        let end = pc.saturating_add(len);
        self.decoded
            .range(pc.saturating_sub(rounds::MAX_INSTRUCTION_BYTES - 1)..end)
            .any(|(&start, decoded)| start != pc && decoded.end(start) > pc)
    }

    /// Exploration. Every candidate is decoded on its own. A failed decode
    /// ends only its own path, and a quota stop ends exploration.
    fn decode(&mut self, decoder: &mut Decoder<'_>, kind: WorkKind) {
        while self.stop.is_none() {
            let Some(pc) = self.pop_pending() else {
                return;
            };
            if self.decoded.contains_key(&pc)
                || self.failed.contains_key(&pc)
                || pc < self.start_rva
                || pc >= self.end_rva
            {
                continue;
            }
            if self.decoded.len() >= self.options.max_instructions as usize {
                self.stop_with(PartialReason::Resource(CfgResource::Instructions));
                return;
            }
            if (self.decoded.len() as u64 + 1).saturating_mul(SINGLE_FLOW_PER_INSTRUCTION)
                > self.budget.limits.single_flow_bytes
            {
                self.stop_with(PartialReason::Resource(CfgResource::SingleFlow));
                return;
            }
            let previous = (self.finish_work, self.finish_temp, self.overlap_seen);
            let per_flow = if self.decoded.is_empty() {
                FINISH_TEMP_PER_FLOW
            } else {
                0
            };
            // The share per candidate grows with the bits of the count, so
            // the increase is the whole difference.
            let candidates = self.decoded.len();
            let overlapping = if self.overlap_seen {
                fallback_work(candidates + 1).saturating_sub(fallback_work(candidates))
            } else {
                0
            };
            self.finish_work = self
                .finish_work
                .saturating_add(FINISH_WORK_PER_INSTRUCTION)
                .saturating_add(overlapping);
            self.finish_temp = self
                .finish_temp
                .saturating_add(FINISH_TEMP_PER_INSTRUCTION)
                .saturating_add(per_flow);
            // Restoring a smaller reserve only releases bytes.
            let restore = |builder: &mut Self| {
                (
                    builder.finish_work,
                    builder.finish_temp,
                    builder.overlap_seen,
                ) = previous;
                let restored = builder.sync_finish_reserve();
                debug_assert!(restored.is_ok());
            };
            if let Err(stop) = self.sync_finish_reserve() {
                restore(self);
                self.stop(stop);
                return;
            }
            if let Err(stop) = self.budget.ensure_decode_budget(kind) {
                restore(self);
                self.stop(stop);
                return;
            }
            let before = self.budget.parent_used_work();
            let decoded = decoder.decode(
                Va(self.image.image_base().0 + u64::from(pc)),
                self.budget.parent_mut(),
            );
            if let Err(stop) = self.budget.observe_decoder_work(before, kind) {
                restore(self);
                self.stop(stop);
                return;
            }
            let instruction = match decoded {
                Ok(instruction) => instruction,
                Err(DecodeError::Budget(error)) => {
                    restore(self);
                    self.stop_with(PartialReason::Resource(parent_resource(&error)));
                    return;
                }
                Err(_) => {
                    restore(self);
                    self.mark_failed(pc, Failure::Invalid);
                    continue;
                }
            };
            let len = u32::from(instruction.len);
            if len == 0 {
                restore(self);
                self.mark_failed(pc, Failure::Invalid);
                continue;
            }
            if pc.saturating_add(len) > self.end_rva {
                restore(self);
                self.mark_failed(pc, Failure::Crosses);
                continue;
            }
            // The first overlap keeps aside its share for every candidate,
            // this one included, and once more per flow. The increase is
            // checked against what is left of the quotas.
            if !self.overlap_seen && self.overlaps_decoded(pc, len) {
                self.overlap_seen = true;
                self.finish_work = self
                    .finish_work
                    .saturating_add(fallback_work(self.decoded.len() + 1));
                if let Err(stop) = self.sync_finish_reserve() {
                    restore(self);
                    self.stop(stop);
                    return;
                }
            }
            // The identity of a call target, or of the stub after a `ret`,
            // is read before the record.
            if self.options.include_exceptions
                && matches!(
                    instruction.flow,
                    FlowControl::Call | FlowControl::IndirectCall | FlowControl::Return
                )
                && let Err(stop) = self.budget.charge_reserved_work(RTL_CALL_WORK)
            {
                restore(self);
                self.stop(stop);
                return;
            }
            if let Err(stop) = self.temp_reserve(TEMP_INSTRUCTION_BYTES) {
                restore(self);
                self.stop(stop);
                return;
            }
            let record = self.record(&instruction);
            self.candidates.add(&record, self.options);
            self.decoded.insert(pc, record);
            for successor in record.successors(pc, self.end_rva).into_iter().flatten() {
                self.enqueue(successor);
            }
        }
    }

    /// Resolution. Keeps the instructions reachable from the entry without
    /// overlap, independently of the exploration order.
    ///
    /// When two reachable candidates overlap, the lower start wins and the
    /// higher one is rejected. Reachability is then recomputed without the
    /// rejected candidate, so everything that depended only on it disappears,
    /// including targets it queued. Conflicts are settled one at a time in
    /// address order. A rejected candidate that is reached again but is no
    /// longer covered by a kept instruction is restored in a bounded number of
    /// repair rounds.
    fn resolve_overlaps(&mut self) -> Result<(), CfgStop> {
        let count = self.decoded.len();
        if count == 0 {
            return Ok(());
        }
        self.budget
            .charge_work(count as u64 * RESOLVE_WORK, WorkKind::Construction)?;
        let mut max_end = 0u32;
        let mut overlap = false;
        for (&start, decoded) in &self.decoded {
            if start < max_end {
                overlap = true;
                break;
            }
            max_end = max_end.max(decoded.end(start));
        }
        if !overlap {
            // Every candidate was queued by another candidate, so all of
            // them are reachable when nothing is rejected.
            return Ok(());
        }
        let bytes = overlap::temp_bytes(count as u64, 0);
        self.temp_reserve(bytes)?;
        let result = self.resolve_with_arrays(count);
        self.temp_release(bytes);
        result
    }

    fn resolve_with_arrays(&mut self, count: usize) -> Result<(), CfgStop> {
        let keys: Vec<u32> = self.decoded.keys().copied().collect();
        let records: Vec<Decoded> = self.decoded.values().copied().collect();
        let input = overlap::Input {
            keys: &keys,
            records: &records,
            end_rva: self.end_rva,
            start: keys.binary_search(&self.start_rva).ok(),
            structural: &[],
            ranges: &[],
        };
        let mut excluded = vec![false; count];
        let mut reach = vec![false; count];
        let mut host = ResolveHost {
            budget: self.budget,
            temp_bytes: &mut self.temp_bytes,
        };
        let resolved = overlap::resolve(&input, &mut excluded, &mut reach, &mut host)?;
        self.unrepaired = resolved == overlap::Resolved::Unrepaired;
        let rejected = excluded.iter().filter(|&&value| value).count() as u64;
        self.temp_reserve(rejected.saturating_mul(REJECTED_BYTES))?;
        for index in 0..count {
            if excluded[index] {
                self.rejected.insert(keys[index]);
            }
            if !reach[index] {
                self.decoded.remove(&keys[index]);
            }
        }
        self.metrics.overlap_conflicts = u32::try_from(rejected).unwrap_or(u32::MAX);
        Ok(())
    }

    /// Whether a kept instruction holds the byte at `address` past its first
    /// one.
    fn inside_kept(&self, address: u32) -> bool {
        self.decoded
            .range(..address)
            .next_back()
            .is_some_and(|(&start, decoded)| address < decoded.end(start))
    }

    /// Marks the kept instructions that hold an address inside a kept one
    /// ([`Decoded::inside`]). The code that starts there is not in the flow.
    ///
    /// The addresses are listed in one pass, part of the linear work of
    /// `finish` ([`super::FINISH_WORK_PER_INSTRUCTION`]). Each one is searched
    /// in the kept instructions, or read from a map of the bytes past their
    /// first one when building it takes less work, and each instruction to mark
    /// is searched. A map of 16 words per instruction or more is not built, so
    /// it and the list hold fewer bytes than decoding holds for the lists of
    /// `finish`, which starts them later.
    fn mark_inside(&mut self) -> Result<(), CfgStop> {
        let Some((&last, decoded)) = self.decoded.last_key_value() else {
            return Ok(());
        };
        let span = self.start_rva..decoded.end(last);
        let mut holders: Vec<(u32, u32)> = Vec::new();
        for (&start, decoded) in &self.decoded {
            if let Some(held) = decoded.other_entry().filter(|held| span.contains(held)) {
                push_accounted(
                    &mut holders,
                    (start, held),
                    self.budget,
                    &mut self.temp_bytes,
                )?;
            }
        }
        if holders.is_empty() {
            return Ok(());
        }
        let count = self.decoded.len();
        let held = holders.len() as u64;
        let search = search_work(count);
        let searches = held.saturating_mul(search);
        let words = AddressMap::words(span.start, span.end);
        let mapped = words.saturating_add(count as u64).saturating_add(held);
        let by_map = mapped < searches && words < 16 * count as u64;
        let work = if by_map { mapped } else { searches };
        self.budget.charge_work(work, WorkKind::Construction)?;
        if by_map {
            let bytes = AddressMap::bytes(words);
            self.temp_reserve(bytes)?;
            let mut interior = AddressMap::new(span.start, words);
            for (&start, decoded) in &self.decoded {
                interior.insert_run(start + 1, u32::from(decoded.len) - 1);
            }
            holders.retain(|&(_, held)| interior.contains(held));
            drop(interior);
            self.temp_release(bytes);
        } else {
            holders.retain(|&(_, held)| self.inside_kept(held));
        }
        let marks = (holders.len() as u64).saturating_mul(search);
        self.budget.charge_work(marks, WorkKind::Construction)?;
        for (start, _) in &holders {
            if let Some(decoded) = self.decoded.get_mut(start) {
                decoded.inside = true;
            }
        }
        let bytes = (holders.capacity() * size_of::<(u32, u32)>()) as u64;
        drop(holders);
        self.temp_release(bytes);
        Ok(())
    }

    /// Classifies a required successor that is not a block start, with the limit
    /// that keeps the flow from it.
    fn missing_successor(
        &self,
        target: u32,
    ) -> (UnresolvedReason, PartialReason, Option<CfgResource>) {
        let (reason, partial) = self.why_missing(target);
        (reason, partial, self.span_limit(target, reason))
    }

    /// The span, when a longer one could follow `target`, which `reason` leaves
    /// out. No span goes past the section or before the start.
    fn span_limit(&self, target: u32, reason: UnresolvedReason) -> Option<CfgResource> {
        let past = match reason {
            UnresolvedReason::OutsideSpan => (self.end_rva..self.section_end).contains(&target),
            UnresolvedReason::InvalidInstruction => {
                self.end_rva < self.section_end
                    && matches!(self.failed.get(&target), Some(Failure::Crosses))
            }
            _ => false,
        };
        past.then_some(CfgResource::Span)
    }

    fn why_missing(&self, target: u32) -> (UnresolvedReason, PartialReason) {
        if target < self.start_rva || target >= self.end_rva {
            let reason = if self.span_limited {
                PartialReason::Resource(CfgResource::Span)
            } else {
                PartialReason::UnresolvedTarget
            };
            return (UnresolvedReason::OutsideSpan, reason);
        }
        if let Some(failure) = self.failed.get(&target) {
            let reason = match failure {
                Failure::Crosses if self.span_limited => PartialReason::Resource(CfgResource::Span),
                Failure::Invalid | Failure::Crosses => PartialReason::InvalidInstruction,
            };
            return (UnresolvedReason::InvalidInstruction, reason);
        }
        if self.inside_kept(target) {
            return (
                UnresolvedReason::InsideInstruction,
                PartialReason::StructuralConflict,
            );
        }
        if self.rejected.contains(&target) {
            // Rejected because its bytes cover a kept instruction that is
            // reached only through it, or left unsettled after the repair
            // rounds. No kept instruction covers it.
            return (UnresolvedReason::Overlap, PartialReason::StructuralConflict);
        }
        // Decoded but left out of the block list by a block quota, or never
        // decoded because exploration stopped on a quota.
        let stopped = if self.decoded.contains_key(&target) {
            PartialReason::Resource(CfgResource::Blocks)
        } else {
            self.stop.unwrap_or(PartialReason::UnresolvedTarget)
        };
        (UnresolvedReason::Deferred, stopped)
    }

    /// An empty flow reports the reason that emptied it, which replaces an
    /// earlier partial reason.
    fn empty_result(mut self, key: FlowKey, reason: PartialReason) -> Flow {
        #[cfg(test)]
        if !self.decoded.is_empty() {
            note_finish_loss(reason);
        }
        let mut flow = Flow::empty(key, FlowStatus::Partial(reason));
        flow.limit = self.limit.or(flow.limit);
        flow.metrics = self.metrics;
        flow.overlap_resolution = self.overlap_resolution();
        self.decoded = BTreeMap::new();
        self.failed = BTreeMap::new();
        self.rejected = BTreeSet::new();
        self.structures = StructureState::default();
        if let Some(extension) = self.extension.as_mut()
            && !extension.limits.is_empty()
        {
            let bytes = Extension::limit_bytes(&extension.limits);
            match self.budget.transfer_temp_to_retained(bytes) {
                Ok(()) => self.temp_bytes -= bytes,
                // Without them the refusal would blame the code.
                Err(stop) => {
                    extension.limits = Vec::new();
                    flow.status = FlowStatus::Partial(resource_reason(stop));
                }
            }
        }
        self.temp_release(self.temp_bytes);
        self.budget.end_finish();
        flow
    }

    /// Keeps the first reason in `status`, and the first limit that no budget changes
    /// in [`Flow::limit`], also behind another reason.
    fn mark_partial(&mut self, status: &mut FlowStatus, reason: PartialReason) {
        let reason = FlowStatus::Partial(reason);
        self.limit = self.limit.or(fixed_limit(reason));
        if *status == FlowStatus::Complete {
            *status = reason;
        }
    }

    fn finish(mut self, key: FlowKey) -> Flow {
        self.budget.begin_finish();
        let construction_before = self.budget.stats().construction_work;
        let pending_bytes = QUEUE_BYTES.saturating_mul(self.pending.len() as u64);
        self.pending = BTreeSet::new();
        self.temp_release(pending_bytes);
        if let Some(reason) = self.withdrawn {
            self.decoded = BTreeMap::new();
            return self.empty_result(key, reason);
        }
        #[cfg(test)]
        if !self.decoded.is_empty() {
            self.budget.arm_finish_probe(self.decoded.len());
        }
        let mut status = match self.stop {
            Some(reason) => FlowStatus::Partial(reason),
            None => FlowStatus::Complete,
        };
        self.limit = fixed_limit(status);
        let resolved = self.resolve_final();
        self.budget.release_work_reserve();
        match resolved {
            Ok(Some(reason)) => self.mark_partial(&mut status, reason),
            Ok(None) => {}
            Err(stop) => return self.empty_result(key, resource_reason(stop)),
        }
        #[cfg(test)]
        KEPT.with(|kept| {
            if let Some(kept) = kept.borrow_mut().as_mut() {
                kept.clear();
                kept.extend(self.decoded.keys());
            }
        });
        // The rounds that were left could have kept more instructions, whatever
        // else the flow lacks.
        if self.unrepaired {
            let limit = CfgResource::OverlapRepairs;
            self.mark_partial(&mut status, PartialReason::Resource(limit));
        }
        if self.unsettled {
            self.mark_partial(
                &mut status,
                PartialReason::Resource(CfgResource::RecoveryRounds),
            );
        }

        if let Err(stop) = self.mark_inside() {
            return self.empty_result(key, resource_reason(stop));
        }

        // Leaders are derived directly from the resolved, ordered map.
        // A missing leader would merge blocks across a branch target, so a
        // failed leader reserve empties the flow.
        let mut leaders: BTreeSet<u32> = BTreeSet::new();
        let mut leaders_bytes = 0u64;
        let mut leader_failure = None;
        let first_leader = LEADER_TREE_BYTES + TEMP_LEADER_BYTES;
        match reserve_temp_accounted(self.budget, &mut self.temp_bytes, first_leader) {
            Ok(()) => {
                leaders.insert(self.start_rva);
                leaders_bytes += first_leader;
            }
            Err(stop) => leader_failure = Some(resource_reason(stop)),
        }
        for (&start, decoded) in &self.decoded {
            if leader_failure.is_some() {
                break;
            }
            let mut add_leader = |leader: u32, leaders: &mut BTreeSet<u32>, bytes: &mut u64| {
                if leaders.contains(&leader) || leader_failure.is_some() {
                    return;
                }
                match reserve_temp_accounted(self.budget, &mut self.temp_bytes, TEMP_LEADER_BYTES) {
                    Ok(()) => {
                        leaders.insert(leader);
                        *bytes += TEMP_LEADER_BYTES;
                    }
                    Err(stop) => leader_failure = Some(resource_reason(stop)),
                }
            };
            if let Some(target) = decoded.followed_branch()
                && self.decoded.contains_key(&target)
            {
                add_leader(target, &mut leaders, &mut leaders_bytes);
            }
            if decoded.table().is_some() {
                self.metrics.table_sites = self.metrics.table_sites.saturating_add(1);
            }
            if decoded.table().is_some()
                && let Some(record) = self.structures.tables.record(start)
                && record.reason.is_none()
            {
                for &target in self.structures.tables.targets(record) {
                    if self.decoded.contains_key(&target) {
                        add_leader(target, &mut leaders, &mut leaders_bytes);
                    }
                }
            }
            if !decoded.falls_through() || decoded.flow == FlowControl::ConditionalBranch {
                let next = decoded.end(start);
                if self.decoded.contains_key(&next) {
                    add_leader(next, &mut leaders, &mut leaders_bytes);
                }
            }
            if decoded.len == 1 && exceptions::opening(self.image, start).is_some() {
                self.metrics.frame_sites = self.metrics.frame_sites.saturating_add(1);
            }
            // The opening ends its block, and every handler body and normal
            // continuation starts one.
            if decoded.mark == Mark::FrameOpen
                && let Some(record) = self.structures.frames.record(start)
                && record.reason.is_none()
            {
                let continuation = record.continuation().map(|(_, cont)| cont);
                let leaders_of_frame = self
                    .structures
                    .frames
                    .targets(record)
                    .iter()
                    .copied()
                    .chain([record.link_end])
                    .chain(continuation);
                for leader in leaders_of_frame {
                    if self.decoded.contains_key(&leader) {
                        add_leader(leader, &mut leaders, &mut leaders_bytes);
                    }
                }
            }
        }
        if let Some(reason) = leader_failure {
            drop(leaders);
            return self.empty_result(key, reason);
        }

        let mut blocks: Vec<BasicBlock> = Vec::new();
        let mut block_index: Vec<u32> = Vec::new();
        let mut current: Option<(u32, u32, u32)> = None;
        let mut truncated_blocks = false;
        let mut block_failure = None;
        // Cursor iteration copies each record, so the map is not borrowed
        // while blocks are charged.
        let mut cursor = Some(self.start_rva);
        while let Some(from) = cursor
            && let Some((start, decoded)) = self
                .decoded
                .range(from..)
                .next()
                .map(|(&key, &value)| (key, value))
        {
            cursor = start.checked_add(1);
            let instruction_end = decoded.end(start);
            let split = current.is_some_and(|(block_start, block_end, count)| {
                leaders.contains(&start)
                    || start != block_end
                    || instruction_end.saturating_sub(block_start) > MAX_BLOCK_BYTES
                    || count >= MAX_BLOCK_INSTRUCTIONS
            });
            if split
                && let Some(block) = current.take()
                && let Err(reason) = self.push_block(block, &mut blocks, &mut block_index)
            {
                truncated_blocks = true;
                block_failure = Some(reason);
                break;
            }
            if current.is_none() {
                current = Some((start, start, 0));
            }
            if let Some((block_start, _, count)) = current {
                current = Some((block_start, instruction_end, count.saturating_add(1)));
            }
        }
        if let Some(block) = current
            && !truncated_blocks
            && let Err(reason) = self.push_block(block, &mut blocks, &mut block_index)
        {
            truncated_blocks = true;
            block_failure = Some(reason);
        }
        #[cfg(test)]
        if let Some(reason) = block_failure {
            note_finish_loss(reason);
        }
        if truncated_blocks {
            self.mark_partial(
                &mut status,
                block_failure.unwrap_or(PartialReason::Resource(CfgResource::Blocks)),
            );
        }
        drop(leaders);
        self.temp_release(leaders_bytes);
        let points = match self.frame_points() {
            Ok(points) => points,
            Err(stop) => {
                drop((blocks, block_index));
                return self.empty_result(key, resource_reason(stop));
            }
        };

        // The blocks and the points are both in the order of their addresses.
        let mut reached = 0;
        let mut out_edges: Vec<Edge> = Vec::new();
        let mut calls: Vec<CallRef> = Vec::new();
        let mut unresolved: Vec<UnresolvedEdge> = Vec::new();
        let mut edge_failure = None;
        'blocks: for block in blocks.iter_mut() {
            let start = block.start_rva;
            let end = start.saturating_add(u32::from(block.len));
            let entry_points = points.seek(&mut reached, start);
            let mut last = None;
            let mut cursor = Some(start);
            while let Some(from) = cursor
                && let Some((site, decoded)) = self
                    .decoded
                    .range(from..end)
                    .next()
                    .map(|(&key, &value)| (key, value))
            {
                cursor = site.checked_add(1);
                last = Some((site, decoded));
                // This reference stands for the one that says why the site is
                // not followed.
                if decoded.inside
                    && let Some(target) = decoded.target
                {
                    let edge = UnresolvedEdge {
                        site_rva: site,
                        target_rva: target,
                        target_known: true,
                        reason: UnresolvedReason::InsideInstruction,
                        limit: None,
                    };
                    if let Err(stop) = self.push_unresolved(&mut unresolved, edge) {
                        edge_failure = Some(resource_reason(stop));
                        break 'blocks;
                    }
                    self.mark_partial(&mut status, PartialReason::StructuralConflict);
                }
                if let Some(kind) = decoded.call_kind() {
                    if let Err(stop) = self.budget.charge_work(CALL_WORK, WorkKind::Construction) {
                        edge_failure = Some(resource_reason(stop));
                        break 'blocks;
                    }
                    let call = CallRef {
                        site_rva: site,
                        target_rva: decoded.shown_target().unwrap_or(0),
                        target_known: decoded.shown_target().is_some(),
                        runs_finally: decoded.mark == Mark::TryFinallyExit,
                        kind,
                    };
                    if let Err(stop) =
                        push_accounted(&mut calls, call, self.budget, &mut self.temp_bytes)
                    {
                        edge_failure = Some(resource_reason(stop));
                        break 'blocks;
                    }
                    if let CallKind::Unresolved(reason) = kind
                        && !decoded.inside
                    {
                        let edge = UnresolvedEdge {
                            site_rva: site,
                            target_rva: decoded.shown_target().unwrap_or(0),
                            target_known: decoded.shown_target().is_some(),
                            reason,
                            limit: None,
                        };
                        if let Err(stop) = self.push_unresolved(&mut unresolved, edge) {
                            edge_failure = Some(resource_reason(stop));
                            break 'blocks;
                        }
                    }
                }
                if is_trap(decoded.flow) {
                    self.metrics.traps = self.metrics.traps.saturating_add(1);
                }
                if matches!(
                    decoded.mark,
                    Mark::FrameLink | Mark::FinallyReturn | Mark::TryFinallyExit
                ) {
                    match self.frame_holds(site, decoded.mark, &points) {
                        Ok(true) => {}
                        Ok(false) => {
                            self.metrics.frame_orphans =
                                self.metrics.frame_orphans.saturating_add(1);
                        }
                        Err(stop) => {
                            edge_failure = Some(resource_reason(stop));
                            break 'blocks;
                        }
                    }
                }
                match decoded.mark {
                    Mark::DoneExcept => block.flags |= BLOCK_DONE_EXCEPT,
                    Mark::TryFinallyExit => block.flags |= BLOCK_TRY_FINALLY_EXIT,
                    Mark::FrameOpen => {
                        if let Some((edge, partial)) = self.frame_issue(site) {
                            if let Err(stop) = self.push_unresolved(&mut unresolved, edge) {
                                edge_failure = Some(resource_reason(stop));
                                break 'blocks;
                            }
                            self.mark_partial(&mut status, partial);
                        }
                    }
                    Mark::NoReturn | Mark::FrameLink | Mark::FinallyReturn | Mark::None => {}
                }
                if let (FlowControl::Return, Some(reason)) = (decoded.flow, decoded.issue) {
                    let edge = UnresolvedEdge {
                        site_rva: site,
                        target_rva: 0,
                        target_known: false,
                        reason,
                        limit: None,
                    };
                    if let Err(stop) = self.push_unresolved(&mut unresolved, edge) {
                        edge_failure = Some(resource_reason(stop));
                        break 'blocks;
                    }
                }
                if decoded.flow == FlowControl::IndirectBranch {
                    let terminal = points
                        .seek(&mut reached, site)
                        .iter()
                        .any(|&(_, role, _)| role == PointRole::Terminal);
                    let reason = self.indirect_reason(site, &decoded, terminal);
                    if let Some((reason, partial)) = reason {
                        let edge = UnresolvedEdge {
                            site_rva: site,
                            target_rva: 0,
                            target_known: false,
                            reason,
                            limit: self.table_limit(site, reason),
                        };
                        if let Err(stop) = self.push_unresolved(&mut unresolved, edge) {
                            edge_failure = Some(resource_reason(stop));
                            break 'blocks;
                        }
                        if let Some(partial) = partial {
                            self.mark_partial(&mut status, partial);
                        }
                    }
                }
            }
            let Some((last_start, last)) = last else {
                continue;
            };
            let mut specs = [(0u32, 0u8, 0u8); 2];
            let mut spec_count = 0usize;
            let mut add_spec = |target: u32, kind: u8, condition: u8| {
                if spec_count < specs.len() {
                    specs[spec_count] = (target, kind, condition);
                    spec_count += 1;
                }
            };
            let next = last.end(last_start);
            match last.flow {
                FlowControl::ConditionalBranch | FlowControl::UnconditionalBranch => {
                    let kind = if last.flow == FlowControl::ConditionalBranch {
                        EDGE_CONDITIONAL_TRUE
                    } else {
                        EDGE_UNCONDITIONAL
                    };
                    let condition = if kind == EDGE_CONDITIONAL_TRUE {
                        last.condition as u8
                    } else {
                        0
                    };
                    if last.inside {
                        // Its reference is already there.
                    } else if let Some(reason) = last.issue {
                        let target = last.shown_target();
                        let edge = UnresolvedEdge {
                            site_rva: last_start,
                            target_rva: target.unwrap_or(0),
                            target_known: target.is_some(),
                            reason,
                            limit: target.and_then(|target| self.span_limit(target, reason)),
                        };
                        if let Err(stop) = self.push_unresolved(&mut unresolved, edge) {
                            edge_failure = Some(resource_reason(stop));
                            break;
                        }
                        if !matches!(
                            reason,
                            UnresolvedReason::TargetFunction | UnresolvedReason::FarBranch
                        ) {
                            self.mark_partial(&mut status, PartialReason::UnresolvedTarget);
                        }
                    } else if let Some(target) = last.target {
                        add_spec(target, kind, condition);
                    }
                    if last.flow == FlowControl::ConditionalBranch {
                        add_spec(next, EDGE_CONDITIONAL_FALSE, last.condition as u8);
                    }
                }
                FlowControl::Call
                | FlowControl::IndirectCall
                | FlowControl::Next
                | FlowControl::XbeginXabortXend => {
                    if last.falls_through() {
                        add_spec(next, EDGE_NEXT, 0);
                    }
                }
                FlowControl::Return
                | FlowControl::IndirectBranch
                | FlowControl::Interrupt
                | FlowControl::Exception => {}
            }
            let mut local_edges = [Edge {
                target_rva: 0,
                kind: 0,
                condition: 0,
                flags: 0,
            }; 2];
            let mut local_edge_count = 0usize;
            for &(target, kind, condition) in &specs[..spec_count] {
                if block_index.binary_search(&target).is_ok() {
                    if !local_edges[..local_edge_count]
                        .iter()
                        .any(|edge: &Edge| edge.target_rva == target && edge.kind == kind)
                    {
                        local_edges[local_edge_count] = Edge {
                            target_rva: target,
                            kind,
                            condition,
                            flags: 0,
                        };
                        local_edge_count += 1;
                    }
                    continue;
                }
                let (reason, partial, limit) = self.missing_successor(target);
                let edge = UnresolvedEdge {
                    site_rva: last_start,
                    target_rva: target,
                    target_known: true,
                    reason,
                    limit,
                };
                if let Err(stop) = self.push_unresolved(&mut unresolved, edge) {
                    edge_failure = Some(resource_reason(stop));
                    break 'blocks;
                }
                self.mark_partial(&mut status, partial);
            }
            let local_edges = &local_edges[..local_edge_count];
            let table_targets = self.table_targets(last_start, &last);
            let mut table_edges = 0usize;
            for position in table_targets.clone() {
                let target = self.structures.tables.targets[position];
                if block_index.binary_search(&target).is_ok() {
                    table_edges += 1;
                    continue;
                }
                let (reason, partial, limit) = self.missing_successor(target);
                let edge = UnresolvedEdge {
                    site_rva: last_start,
                    target_rva: target,
                    target_known: true,
                    reason,
                    limit,
                };
                if let Err(stop) = self.push_unresolved(&mut unresolved, edge) {
                    edge_failure = Some(resource_reason(stop));
                    break 'blocks;
                }
                self.mark_partial(&mut status, partial);
            }
            if last.mark == Mark::NoReturn {
                block.flags |= BLOCK_NORETURN_CALL;
            }
            for &(_, role, _) in entry_points {
                block.flags |= match role {
                    PointRole::FinallyEntry => BLOCK_FINALLY_ENTRY,
                    PointRole::HandlerEntry => BLOCK_HANDLER_ENTRY,
                    PointRole::Link | PointRole::Terminal => 0,
                };
            }
            // Exceptional edges of an opening and the normal exit of a
            // finally terminal. Targets that are not blocks are unresolved.
            let mut frame_edges = 0usize;
            let exit_points = points.seek(&mut reached, last_start);
            for &(_, role, position) in exit_points {
                let record = self.structures.frames.records[position as usize];
                let (first, count) = match role {
                    PointRole::Link => {
                        block.flags |= BLOCK_FRAME_OPEN;
                        (record.first as usize, record.count as usize)
                    }
                    PointRole::Terminal => {
                        block.flags |= BLOCK_FINALLY_RETURN;
                        (0, 0)
                    }
                    PointRole::FinallyEntry | PointRole::HandlerEntry => continue,
                };
                let continuation = (role == PointRole::Terminal)
                    .then(|| record.continuation().map(|(_, cont)| cont))
                    .flatten();
                for offset in 0..=count {
                    let target = if offset < count {
                        self.structures.frames.targets[first + offset]
                    } else if let Some(cont) = continuation {
                        cont
                    } else {
                        continue;
                    };
                    if block_index.binary_search(&target).is_ok() {
                        frame_edges += 1;
                        continue;
                    }
                    let (reason, partial, limit) = self.missing_successor(target);
                    let edge = UnresolvedEdge {
                        site_rva: last_start,
                        target_rva: target,
                        target_known: true,
                        reason,
                        limit,
                    };
                    if let Err(stop) = self.push_unresolved(&mut unresolved, edge) {
                        edge_failure = Some(resource_reason(stop));
                        break 'blocks;
                    }
                    self.mark_partial(&mut status, partial);
                }
            }
            let all_edges = local_edges
                .len()
                .saturating_add(table_edges)
                .saturating_add(frame_edges);
            if out_edges.len().saturating_add(all_edges) > self.options.max_edges as usize {
                edge_failure = Some(PartialReason::Resource(CfgResource::Edges));
                break;
            }
            let edge_work = EDGE_WORK.saturating_mul(all_edges as u64);
            if let Err(stop) = self.budget.charge_work(edge_work, WorkKind::Construction) {
                edge_failure = Some(resource_reason(stop));
                break;
            }
            let (Ok(edge_first), Ok(edge_count)) =
                (u32::try_from(out_edges.len()), u16::try_from(all_edges))
            else {
                edge_failure = Some(PartialReason::StructuralConflict);
                break;
            };
            for edge in local_edges.iter().copied() {
                if let Err(stop) =
                    push_accounted(&mut out_edges, edge, self.budget, &mut self.temp_bytes)
                {
                    edge_failure = Some(resource_reason(stop));
                    break 'blocks;
                }
            }
            for position in table_targets {
                let target = self.structures.tables.targets[position];
                if block_index.binary_search(&target).is_err() {
                    continue;
                }
                let edge = Edge {
                    target_rva: target,
                    kind: EDGE_TABLE_CASE,
                    condition: 0,
                    flags: 0,
                };
                if let Err(stop) =
                    push_accounted(&mut out_edges, edge, self.budget, &mut self.temp_bytes)
                {
                    edge_failure = Some(resource_reason(stop));
                    break 'blocks;
                }
            }
            for &(_, role, position) in exit_points {
                let record = self.structures.frames.records[position as usize];
                let (kind, flags, first, count) = match role {
                    PointRole::Link => (
                        EDGE_EXC_HANDLER,
                        EDGE_FLAG_REGION_SUMMARY,
                        record.first as usize,
                        record.count as usize,
                    ),
                    PointRole::Terminal => (EDGE_EXC_RETURN, 0, 0, 0),
                    PointRole::FinallyEntry | PointRole::HandlerEntry => continue,
                };
                let continuation = (role == PointRole::Terminal)
                    .then(|| record.continuation().map(|(_, cont)| cont))
                    .flatten();
                for offset in 0..=count {
                    let target = if offset < count {
                        self.structures.frames.targets[first + offset]
                    } else if let Some(cont) = continuation {
                        cont
                    } else {
                        continue;
                    };
                    if block_index.binary_search(&target).is_err() {
                        continue;
                    }
                    let edge = Edge {
                        target_rva: target,
                        kind,
                        condition: 0,
                        flags,
                    };
                    if let Err(stop) =
                        push_accounted(&mut out_edges, edge, self.budget, &mut self.temp_bytes)
                    {
                        edge_failure = Some(resource_reason(stop));
                        break 'blocks;
                    }
                }
            }
            block.edge_first = edge_first;
            block.edge_count = edge_count;
        }
        self.release_points(points);
        if let Some(reason) = edge_failure {
            // Blocks after the failure point have no successors recorded, so
            // no block list is coherent. The flow is returned empty.
            drop((blocks, block_index, out_edges, calls, unresolved));
            return self.empty_result(key, reason);
        }
        if blocks.is_empty() && status == FlowStatus::Complete {
            status = FlowStatus::Partial(PartialReason::InvalidInstruction);
        }

        let normalize_work = (blocks.len() as u64).saturating_mul(2);
        let normalize_budget = if normalize_work > 0 {
            self.budget
                .charge_work(normalize_work, WorkKind::Construction)
        } else {
            Ok(())
        };
        let normalized = normalize_budget.and_then(|()| {
            normalize_flow_in_place(
                &mut blocks,
                &mut block_index,
                &mut out_edges,
                &mut calls,
                &mut unresolved,
                &self.decoded,
                self.start_rva,
                self.budget,
                &mut self.temp_bytes,
            )
        });
        let normalized = match normalized {
            Ok(normalized) => normalized,
            Err(stop) => {
                drop((blocks, block_index, out_edges, calls, unresolved));
                return self.empty_result(key, resource_reason(stop));
            }
        };
        if normalized.dropped && status == FlowStatus::Complete {
            status = FlowStatus::Partial(PartialReason::StructuralConflict);
        }
        if normalized.deferred {
            self.mark_partial(&mut status, PartialReason::Resource(CfgResource::Blocks));
        }

        let descriptors = self.table_descriptors(&blocks, &block_index).and_then(
            |(jump_tables, mut data_ranges)| {
                let frames = self.frame_descriptors(&blocks, &block_index, &mut data_ranges);
                Ok((jump_tables, data_ranges, frames?))
            },
        );
        let (jump_tables, mut data_ranges, (exception_frames, on_entries)) = match descriptors {
            Ok(descriptors) => descriptors,
            Err(stop) => {
                drop((blocks, block_index, out_edges, calls, unresolved));
                return self.empty_result(key, resource_reason(stop));
            }
        };
        // A table shared by several sites keeps one range with every entry that
        // they reach. Only the sites of regions start at different entries.
        if let Err(stop) = self.sort_counted(&mut data_ranges) {
            drop((blocks, block_index, out_edges, calls, unresolved));
            return self.empty_result(key, resource_reason(stop));
        }
        data_ranges.dedup_by(|next, kept| {
            let meets = next.kind == kept.kind && next.start_rva < kept.start_rva + kept.len;
            if meets {
                kept.len = kept.len.max(next.start_rva + next.len - kept.start_rva);
            }
            meets
        });
        let mut flow = Flow {
            key,
            status,
            limit: self.limit,
            blocks,
            edges: out_edges,
            calls,
            unresolved,
            block_index,
            jump_tables,
            data_ranges,
            exception_frames,
            on_entries,
            live_bytes: 0,
            metrics: self.metrics,
            overlap_resolution: self.overlap_resolution(),
        };
        let mut bounds = std::mem::take(&mut self.structures.tables.bounds);
        if flow.blocks.is_empty() {
            clear_to_empty_vectors(&mut flow);
        } else if retained_with(&flow, &mut bounds) > self.budget.limits.single_flow_bytes {
            #[cfg(test)]
            note_finish_loss(PartialReason::Resource(CfgResource::SingleFlow));
            clear_to_empty(&mut flow, PartialReason::Resource(CfgResource::SingleFlow));
        } else {
            self.check_extended(&mut flow);
        }
        let final_live = retained_with(&flow, &mut bounds);
        if final_live > self.temp_bytes {
            let extra = final_live - self.temp_bytes;
            match self.budget.reserve_temp(extra) {
                Ok(()) => self.temp_bytes = self.temp_bytes.saturating_add(extra),
                Err(stop) => {
                    let reason = resource_reason(stop);
                    #[cfg(test)]
                    note_finish_loss(reason);
                    clear_to_empty(&mut flow, reason);
                }
            }
        }
        let final_live = retained_with(&flow, &mut bounds);
        let mut transferred = self.budget.transfer_temp_to_retained(final_live);
        if matches!(
            transferred,
            Err(CfgStop::Resource(CfgResource::RetainedMemory))
        ) && let Some(make_room) = self.make_room.as_mut()
            && make_room(&mut *self.budget, flow.status, final_live)
        {
            transferred = self.budget.transfer_temp_to_retained(final_live);
        }
        if let Err(stop) = transferred {
            let reason = resource_reason(stop);
            #[cfg(test)]
            note_finish_loss(reason);
            clear_to_empty(&mut flow, reason);
        } else {
            // The transferred bytes are no longer temporary for this builder.
            self.temp_bytes -= final_live.min(self.temp_bytes);
        }
        flow.live_bytes = retained_with(&flow, &mut bounds);
        if let Some(extension) = self.extension.as_mut() {
            extension.bounds = bounds;
        }
        flow.metrics.instructions = flow
            .blocks
            .iter()
            .map(|block| u32::from(block.instruction_count))
            .sum();
        flow.metrics.decoded_bytes = flow.blocks.iter().map(|block| u32::from(block.len)).sum();
        flow.metrics.unresolved_targets = u32::try_from(flow.unresolved.len()).unwrap_or(u32::MAX);
        flow.metrics.jump_tables = u32::try_from(flow.jump_tables.len()).unwrap_or(u32::MAX);
        flow.metrics.exception_frames =
            u32::try_from(flow.exception_frames.len()).unwrap_or(u32::MAX);
        flow.metrics.construction_work = self
            .budget
            .stats()
            .construction_work
            .saturating_sub(construction_before);
        // Drop temporary structures before releasing their accounting.
        self.decoded = BTreeMap::new();
        self.failed = BTreeMap::new();
        self.rejected = BTreeSet::new();
        self.structures = StructureState::default();
        self.temp_release(self.temp_bytes);
        self.budget.end_finish();
        flow
    }

    /// Refuses an extended flow that is not exhaustive. The one that a quota
    /// stopped is no refusal, since it says nothing of what more of the quota
    /// would give.
    fn check_extended(&mut self, flow: &mut Flow) {
        let accepted = |extension: &&mut Extension| extension.ended == Ended::Accepted;
        if !self.extension.as_ref().is_some_and(accepted)
            || budget_cause(flow.status, flow.overlap_resolution).is_some()
        {
            return;
        }
        let work = flow.exhaustive_work();
        if let Err(stop) = self.budget.charge_work(work, WorkKind::Construction) {
            let reason = resource_reason(stop);
            #[cfg(test)]
            note_finish_loss(reason);
            clear_to_empty(flow, reason);
        } else if !flow.exhaustive() {
            self.end_extension(Ended::Refused);
        }
    }

    /// Keeps the first limit that no budget changes that the search for the bound
    /// of a table comes to, for its record, and that the extension does.
    fn come_to(&mut self, limit: CfgResource) {
        self.table_limit.get_or_insert(limit);
        if let Some(extension) = self.extension.as_mut() {
            extension.limit.get_or_insert(limit);
        }
    }

    fn end_extension(&mut self, ended: Ended) {
        if let Some(extension) = self.extension.as_mut() {
            extension.ended = ended;
        }
    }

    /// Final resolution, unless recovery already applied it. While exploration
    /// started only from the entry, it is the resolution without structures.
    /// Otherwise the explored set may hold candidates reached only through
    /// structures that did not settle, so reachability is always computed.
    ///
    /// The exact resolution only uses the work above the reserve. When it is
    /// refused for lack of work, the reserve pays for the greedy fallback,
    /// whose reason is returned for the status.
    fn resolve_final(&mut self) -> Result<Option<PartialReason>, CfgStop> {
        if self.resolved {
            return Ok(None);
        }
        // A conflict needs two overlapping candidates, and decoding kept the
        // overlap share of the reserve at the first of them.
        #[cfg(test)]
        {
            let mut max_end = 0u32;
            let overlap = self.decoded.iter().any(|(&start, decoded)| {
                let inside = start < max_end;
                max_end = max_end.max(decoded.end(start));
                inside
            });
            assert!(
                !overlap || self.overlap_seen,
                "overlap not seen while decoding"
            );
        }
        #[cfg(test)]
        let exact = if SKIP_EXACT.with(std::cell::Cell::get) {
            Err(CfgStop::Resource(CfgResource::FlowWork))
        } else {
            self.resolve_exact()
        };
        #[cfg(not(test))]
        let exact = self.resolve_exact();
        match exact {
            Ok(()) => Ok(None),
            // Without an overlap the first pass ends the resolution and is
            // paid by the linear reserve, so this refusal needs one.
            Err(stop) if self.overlap_seen && is_work_stop(&stop) => {
                self.budget.release_work_reserve();
                self.resolve_greedy()?;
                Ok(Some(resource_reason(stop)))
            }
            Err(stop) => Err(stop),
        }
    }

    fn resolve_exact(&mut self) -> Result<(), CfgStop> {
        if !self.structural_roots {
            return self.resolve_overlaps();
        }
        let structure = self.structure(&StructureState::default())?;
        let resolution = self.resolve_kept(&structure);
        self.release_structure(structure);
        self.apply_resolution(resolution?)
    }

    /// Fallback of the final resolution, paid by the overlap share of the
    /// reserve, `fallback_work` of the candidates, before it runs. It starts
    /// from the decoded set, not from the state of the refused resolution,
    /// whose arrays are already gone.
    ///
    /// Like the exact resolution of `finish`, which resolves against
    /// `StructureState::default()`, it has no structural successors and no
    /// data ranges.
    fn resolve_greedy(&mut self) -> Result<(), CfgStop> {
        let count = self.decoded.len();
        if count == 0 {
            return Ok(());
        }
        let units = fallback_work(count);
        self.budget.charge_work(units, WorkKind::Construction)?;
        let bytes = overlap::greedy_bytes(count as u64);
        self.temp_reserve(bytes)?;
        let result = self.greedy_with_arrays(count, units);
        self.temp_release(bytes);
        self.greedy = result.is_ok();
        result
    }

    fn overlap_resolution(&self) -> OverlapResolution {
        if self.greedy {
            OverlapResolution::Greedy
        } else {
            OverlapResolution::Exact
        }
    }

    fn greedy_with_arrays(&mut self, count: usize, _units: u64) -> Result<(), CfgStop> {
        let keys: Vec<u32> = self.decoded.keys().copied().collect();
        let records: Vec<Decoded> = self.decoded.values().copied().collect();
        let mut kept = vec![false; count];
        let mut rejected = vec![false; count];
        let mut queued = vec![false; count];
        let mut queue = std::collections::BinaryHeap::with_capacity(count);
        // Building the five arrays.
        let mut operations = 5 * count as u64;
        let mut comparisons = 0u64;
        let start = keys
            .binary_search_by(|key| {
                comparisons += 1;
                key.cmp(&self.start_rva)
            })
            .ok();
        operations += comparisons;
        let input = overlap::Input {
            keys: &keys,
            records: &records,
            end_rva: self.end_rva,
            start,
            structural: &[],
            ranges: &[],
        };
        operations += overlap::greedy(
            &input,
            overlap::Greedy {
                kept: &mut kept,
                rejected: &mut rejected,
                queued: &mut queued,
                queue: &mut queue,
            },
        );
        debug_assert_eq!(queue.capacity(), count);
        let count_rejected = rejected.iter().filter(|&&value| value).count() as u64;
        self.temp_reserve(count_rejected.saturating_mul(REJECTED_BYTES))?;
        // Counting the rejected, the scan, and one map operation for each
        // rejected candidate and each one left out.
        operations += 2 * count as u64;
        for index in 0..count {
            if rejected[index] {
                self.rejected.insert(keys[index]);
                operations += 1;
            }
            if !kept[index] {
                self.decoded.remove(&keys[index]);
                operations += 1;
            }
        }
        self.metrics.overlap_conflicts = u32::try_from(count_rejected).unwrap_or(u32::MAX);
        #[cfg(test)]
        {
            assert!(
                operations <= _units,
                "the fallback ran {operations} operations with {_units} units paid"
            );
            FALLBACK.with(|meter| {
                let mut value = meter.get();
                value.runs += 1;
                value.candidates += count as u64;
                value.operations += operations;
                value.paid += _units;
                value.worst = value.worst.max(operations.div_ceil(count as u64 + 1));
                meter.set(value);
            });
        }
        let _ = operations;
        Ok(())
    }

    /// Whether a kept frame transition at `site` belongs to an active frame
    /// of the flow. A write through `fs` must be the link of a frame or a
    /// closing write between the opening and the stub of a frame, a `ret`
    /// before a `HandleFinally` stub must be the terminal of a frame, and a
    /// call to `TryFinallyExit` must lie between the opening and the stub of
    /// a finally frame. Anything else belongs to a frame opened outside the
    /// flow or of another form.
    fn frame_holds(
        &mut self,
        site: u32,
        mark: Mark,
        points: &FramePoints,
    ) -> Result<bool, CfgStop> {
        // Two binary searches over the frame points and spans.
        let work = 2 * search_work(points.len());
        self.budget.charge_work(work, WorkKind::Construction)?;
        Ok(match mark {
            Mark::FinallyReturn => points.has(site, PointRole::Terminal),
            Mark::FrameLink => {
                points.has(site, PointRole::Link)
                    || (exceptions::closing_write(self.bytes_at(site))
                        && points.inside_frame(site, false))
            }
            Mark::TryFinallyExit => points.inside_frame(site, true),
            _ => true,
        })
    }

    /// Why a kept indirect jump has no successor, and the flow status it
    /// implies. A confirmed table returns `None`.
    fn indirect_reason(
        &self,
        site: u32,
        decoded: &Decoded,
        terminal: bool,
    ) -> Option<(UnresolvedReason, Option<PartialReason>)> {
        if terminal {
            return None;
        }
        if decoded.table().is_none() || !self.options.include_jump_tables {
            return Some((UnresolvedReason::IndirectBranch, None));
        }
        match self.structures.tables.record(site) {
            Some(record) => match record.reason {
                None => None,
                Some(UnresolvedReason::JumpTableOverlap) => Some((
                    UnresolvedReason::JumpTableOverlap,
                    Some(PartialReason::StructuralConflict),
                )),
                Some(reason) => Some((reason, Some(PartialReason::UnresolvedTarget))),
            },
            None if self.unsettled => Some((
                UnresolvedReason::StructureUnsettled,
                Some(PartialReason::Resource(CfgResource::RecoveryRounds)),
            )),
            None => Some((
                UnresolvedReason::IndirectBranch,
                Some(self.stop.unwrap_or(PartialReason::UnresolvedTarget)),
            )),
        }
    }

    /// The limit that left the table of `site` without a bound, or that gives
    /// `reason`.
    fn table_limit(&self, site: u32, reason: UnresolvedReason) -> Option<CfgResource> {
        let record = self.structures.tables.record(site);
        record.and_then(|of| of.limit).or(reason.limit())
    }

    /// Positions of the table targets of `site` in `self.structures.tables.targets`.
    fn table_targets(&self, site: u32, decoded: &Decoded) -> std::ops::Range<usize> {
        if decoded.flow != FlowControl::IndirectBranch || decoded.table().is_none() {
            return 0..0;
        }
        match self.structures.tables.record(site) {
            Some(record) if record.reason.is_none() => {
                let first = record.first as usize;
                first..first + record.count as usize
            }
            _ => 0..0,
        }
    }

    /// Descriptors and table bytes of the confirmed tables whose site
    /// survived normalization. The ranges are sorted and merged by `finish`.
    fn table_descriptors(
        &mut self,
        blocks: &[BasicBlock],
        block_index: &[u32],
    ) -> Result<(Vec<JumpTable>, Vec<DataRange>), CfgStop> {
        let mut jump_tables = Vec::new();
        let mut data_ranges: Vec<DataRange> = Vec::new();
        for position in 0..self.structures.tables.records.len() {
            let record = self.structures.tables.records[position];
            if record.reason.is_some() {
                continue;
            }
            let site = record.site;
            let kept = self.decoded.contains_key(&site)
                && site_in_block(block_index, site).is_some_and(|index| {
                    let block = blocks[index];
                    site < block.start_rva + u32::from(block.len)
                });
            if !kept {
                continue;
            }
            let table = JumpTable {
                site_rva: site,
                table_rva: record.table_rva,
                index_table_rva: record.index_rva,
                bound: record.bound,
                entries: record.entries,
                default_rva: record.default_rva,
                chain_rva: record.chain_rva,
                selector: record.selector,
            };
            push_accounted(&mut jump_tables, table, self.budget, &mut self.temp_bytes)?;
            let ranges = [
                (
                    record.table_rva,
                    record.entries.saturating_mul(4),
                    DataKind::AddressTable,
                ),
                (record.index_rva, record.bound, DataKind::IndexTable),
            ];
            for (start_rva, len, kind) in ranges {
                if start_rva == 0 || len == 0 {
                    continue;
                }
                let range = DataRange {
                    start_rva,
                    len,
                    kind,
                };
                push_accounted(&mut data_ranges, range, self.budget, &mut self.temp_bytes)?;
            }
        }
        Ok((jump_tables, data_ranges))
    }

    fn push_block(
        &mut self,
        (block_start, block_end, count): (u32, u32, u32),
        blocks: &mut Vec<BasicBlock>,
        block_index: &mut Vec<u32>,
    ) -> Result<(), PartialReason> {
        if blocks.len() >= self.options.max_blocks as usize {
            return Err(PartialReason::Resource(CfgResource::Blocks));
        }
        self.budget
            .charge_work(BLOCK_WORK, WorkKind::Construction)
            .map_err(resource_reason)?;
        let (Ok(len), Ok(count)) = (
            u16::try_from(block_end.saturating_sub(block_start)),
            u16::try_from(count),
        ) else {
            return Err(PartialReason::StructuralConflict);
        };
        let block = BasicBlock {
            start_rva: block_start,
            len,
            flags: 0,
            instruction_count: count,
            edge_first: 0,
            edge_count: 0,
        };
        push_accounted(blocks, block, self.budget, &mut self.temp_bytes)
            .map_err(resource_reason)?;
        // A block without its index entry would be invisible to lookups.
        push_accounted(block_index, block_start, self.budget, &mut self.temp_bytes).map_err(
            |stop| {
                blocks.pop();
                resource_reason(stop)
            },
        )
    }

    /// Records one unresolved reference. References of one site are
    /// contiguous, so duplicates are found among the last entries.
    fn push_unresolved(
        &mut self,
        unresolved: &mut Vec<UnresolvedEdge>,
        edge: UnresolvedEdge,
    ) -> Result<(), CfgStop> {
        if unresolved
            .iter()
            .rev()
            .take_while(|existing| existing.site_rva == edge.site_rva)
            .any(|existing| *existing == edge)
        {
            return Ok(());
        }
        push_accounted(unresolved, edge, self.budget, &mut self.temp_bytes)
    }
}

/// Charges and reservations of one overlap resolution. In `finish`, the
/// first pass is part of the linear work held for it and draws on the
/// reserve. The rest, and every pass of the recovery rounds, keeps the
/// reserve aside.
struct ResolveHost<'x, 'c> {
    budget: &'x mut CfgBudget<'c>,
    temp_bytes: &'x mut u64,
}

impl overlap::Host for ResolveHost<'_, '_> {
    fn pay(&mut self, units: u64, charge: overlap::Charge) -> Result<(), CfgStop> {
        #[cfg(test)]
        if self.budget.finishing() {
            let (refuse, resource, payments) = REFUSE_PAYMENT.with(std::cell::Cell::get);
            REFUSE_PAYMENT.with(|cell| cell.set((refuse, resource, payments + 1)));
            if refuse == Some(payments + 1) {
                return Err(CfgStop::Resource(resource));
            }
        }
        if charge == overlap::Charge::Linear && self.budget.finishing() {
            self.budget.charge_work(units, WorkKind::Construction)
        } else {
            self.budget.charge_reserved_work(units)
        }
    }

    fn reserve(&mut self, bytes: u64) -> Result<(), CfgStop> {
        reserve_temp_accounted(self.budget, self.temp_bytes, bytes)
    }

    fn release(&mut self, bytes: u64) {
        release_temp_accounted(self.budget, self.temp_bytes, bytes, FaultSite::BuilderTemp);
    }
}

/// A refusal for lack of work, which the reserve of `finish` answers.
fn is_work_stop(stop: &CfgStop) -> bool {
    matches!(
        stop.resource(),
        CfgResource::FlowWork | CfgResource::SessionWork | CfgResource::ParentWork
    )
}

/// Operations and paid units of the greedy fallback, for the tests.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct FallbackMeter {
    pub runs: u64,
    pub candidates: u64,
    pub operations: u64,
    pub paid: u64,
    /// Most operations per paid share, rounded up, of one run.
    pub worst: u64,
}

#[cfg(test)]
thread_local! {
    pub(crate) static FALLBACK: std::cell::Cell<FallbackMeter> =
        std::cell::Cell::new(FallbackMeter::default());
    /// Starts of the instructions that the resolution kept, recorded only
    /// when it is `Some`.
    pub(crate) static KEPT: std::cell::RefCell<Option<Vec<u32>>> =
        const { std::cell::RefCell::new(None) };
    /// `finish` goes to the fallback without running the exact resolution.
    pub(crate) static SKIP_EXACT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Refuses the payment of the final resolution with this number, by this
    /// resource, and counts the payments.
    pub(crate) static REFUSE_PAYMENT: std::cell::Cell<(Option<u64>, CfgResource, u64)> =
        const { std::cell::Cell::new((None, CfgResource::FlowWork, 0)) };
}

fn resource_reason(stop: CfgStop) -> PartialReason {
    PartialReason::Resource(stop.resource())
}

#[cfg_attr(test, track_caller)]
fn reserve_temp_accounted(
    budget: &mut CfgBudget<'_>,
    temp_bytes: &mut u64,
    bytes: u64,
) -> Result<(), CfgStop> {
    budget.reserve_temp(bytes)?;
    *temp_bytes = temp_bytes.saturating_add(bytes);
    Ok(())
}

/// Bytes of the buffer of `grown`. Tests can add a pretended excess, to
/// exercise the refusal of its charge.
fn grown_bytes<T>(grown: &Vec<T>) -> u64 {
    let bytes = grown.capacity() as u64 * size_of::<T>() as u64;
    #[cfg(test)]
    let bytes = bytes + PRETENDED_EXCESS.with(std::cell::Cell::get);
    bytes
}

#[cfg(test)]
thread_local! {
    /// Capacity excess that `grown_bytes` reports on top of the real one.
    pub(crate) static PRETENDED_EXCESS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Vectors grown by `push_accounted`, with old and new buffer live.
    pub(crate) static GROWTHS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Element types of the vectors that `push_accounted` grew from a
    /// nonzero capacity while `finish` ran, in first-growth order. A fixed
    /// array, so recording allocates nothing under the counting allocator.
    pub(crate) static FINISH_GROWN: std::cell::Cell<[Option<&'static str>; 16]> =
        const { std::cell::Cell::new([None; 16]) };
}

/// Releases `bytes` of the temporary memory that a builder holds, after the
/// memory they covered was destroyed. More than it holds is an accounting
/// defect, and only what it holds is released.
#[cfg_attr(test, track_caller)]
fn release_temp_accounted(
    budget: &mut CfgBudget<'_>,
    temp_bytes: &mut u64,
    bytes: u64,
    site: FaultSite,
) {
    let released = bytes.min(*temp_bytes);
    if released < bytes {
        budget.note_inconsistency(site, bytes, *temp_bytes);
    }
    budget.release_temp(released, site);
    *temp_bytes -= released;
}

/// Lets the accounting tests reach the builder's release.
#[cfg(test)]
pub(crate) fn release_temp_accounted_for_tests(
    budget: &mut CfgBudget<'_>,
    temp_bytes: &mut u64,
    bytes: u64,
) {
    release_temp_accounted(budget, temp_bytes, bytes, FaultSite::BuilderTemp);
}

/// Charges the capacity growth of `vec` before the push. The elements move to
/// a new buffer while the old one is still live, so the old capacity is
/// charged too until it is freed.
#[cfg_attr(test, track_caller)]
fn push_accounted<T>(
    vec: &mut Vec<T>,
    value: T,
    budget: &mut CfgBudget<'_>,
    temp_bytes: &mut u64,
) -> Result<(), CfgStop> {
    if vec.len() < vec.capacity() {
        vec.push(value);
        return Ok(());
    }
    let current = vec.capacity();
    let min_cap = if size_of::<T>() == 1 {
        8
    } else if size_of::<T>() <= 1024 {
        4
    } else {
        1
    };
    let new_cap = if current == 0 {
        min_cap
    } else {
        current.saturating_mul(2).max(current + 1)
    };
    let extra = new_cap.saturating_sub(current) as u64 * size_of::<T>() as u64;
    let old = current as u64 * size_of::<T>() as u64;
    let transient = extra.saturating_add(old);
    budget.reserve_temp(transient)?;
    // The new buffer is allocated apart from `vec`, so a refusal below only
    // drops it, and `vec` keeps its buffer untouched.
    let mut grown: Vec<T> = Vec::new();
    if grown.try_reserve_exact(new_cap).is_err() {
        budget.release_temp(transient, FaultSite::GrowthRefused);
        return Err(CfgStop::Resource(CfgResource::TempMemory));
    }
    // `try_reserve_exact` may give more capacity than asked. The excess is
    // charged before the buffer is used, or the new buffer is dropped.
    let real = grown_bytes(&grown);
    let mut added = extra;
    if real > transient {
        if let Err(stop) = budget.reserve_temp(real - transient) {
            drop(grown);
            budget.release_temp(transient, FaultSite::GrowthExcessRefused);
            return Err(stop);
        }
        added = real - old;
    }
    #[cfg(test)]
    GROWTHS.with(|growths| growths.set(growths.get() + 1));
    #[cfg(test)]
    if current > 0 && budget.finishing() {
        let name = std::any::type_name::<T>();
        FINISH_GROWN.with(|grown| {
            let mut names = grown.get();
            if !names.contains(&Some(name))
                && let Some(slot) = names.iter_mut().find(|slot| slot.is_none())
            {
                *slot = Some(name);
            }
            grown.set(names);
        });
    }
    grown.append(vec);
    grown.push(value);
    // The old buffer, now empty, is freed before its bytes are released.
    *vec = grown;
    budget.release_temp(old, FaultSite::GrowthOldBuffer);
    *temp_bytes = temp_bytes.saturating_add(added);
    Ok(())
}

fn flow_retained_bytes(flow: &Flow) -> u64 {
    flow.blocks.capacity() as u64 * size_of::<BasicBlock>() as u64
        + flow.edges.capacity() as u64 * size_of::<Edge>() as u64
        + flow.calls.capacity() as u64 * size_of::<CallRef>() as u64
        + flow.unresolved.capacity() as u64 * size_of::<UnresolvedEdge>() as u64
        + flow.block_index.capacity() as u64 * size_of::<u32>() as u64
        + flow.jump_tables.capacity() as u64 * size_of::<JumpTable>() as u64
        + flow.data_ranges.capacity() as u64 * size_of::<DataRange>() as u64
        + flow.exception_frames.capacity() as u64 * size_of::<ExceptionFrame>() as u64
        + flow.on_entries.capacity() as u64 * size_of::<OnEntry>() as u64
}

/// The bytes of `flow` with the ones of what its regions proved, which an
/// emptied flow drops.
fn retained_with(flow: &Flow, bounds: &mut Vec<RegionBound>) -> u64 {
    if flow.blocks.is_empty() {
        *bounds = Vec::new();
    }
    flow_retained_bytes(flow)
        + bounds.capacity() as u64 * size_of::<RegionBound>() as u64
        + bounds.iter().map(RegionBound::held_bytes).sum::<u64>()
}

fn block_index_find(block_index: &[u32], target: u32) -> Option<usize> {
    block_index.binary_search(&target).ok()
}

fn site_in_block(block_index: &[u32], site: u32) -> Option<usize> {
    let position = block_index.partition_point(|&start| start <= site);
    let index = position.checked_sub(1)?;
    Some(index)
}

#[allow(clippy::too_many_arguments)]
fn normalize_flow_in_place(
    blocks: &mut Vec<BasicBlock>,
    block_index: &mut Vec<u32>,
    edges: &mut Vec<Edge>,
    calls: &mut Vec<CallRef>,
    unresolved: &mut Vec<UnresolvedEdge>,
    decoded: &BTreeMap<u32, Decoded>,
    start_rva: u32,
    budget: &mut CfgBudget<'_>,
    temp_bytes: &mut u64,
) -> Result<Normalized, CfgStop> {
    let count = blocks.len();
    if count == 0 {
        calls.clear();
        unresolved.clear();
        return Ok(Normalized::default());
    }
    // One flag per block plus the queue. The queue never holds more than
    // `count` entries, and it is allocated once with that capacity.
    let reachable_bytes = (count as u64).saturating_mul(size_of::<bool>() as u64 + 4);
    reserve_temp_accounted(budget, temp_bytes, reachable_bytes)?;
    let mut reachable = vec![false; count];
    let mut queue: VecDeque<u32> = VecDeque::with_capacity(count);
    if let Some(start_position) = block_index_find(block_index, start_rva) {
        reachable[start_position] = true;
        queue.push_back(start_rva);
    }
    while let Some(start) = queue.pop_front() {
        let Some(position) = block_index_find(block_index, start) else {
            continue;
        };
        let block = &blocks[position];
        let first = block.edge_first as usize;
        let end = (first + usize::from(block.edge_count)).min(edges.len());
        for edge in &edges[first..end] {
            if let Some(target) = block_index_find(block_index, edge.target_rva)
                && !reachable[target]
            {
                reachable[target] = true;
                queue.push_back(edge.target_rva);
            }
        }
    }
    drop(queue);
    let dropped = reachable.iter().any(|&value| !value);
    if dropped {
        let mut write_block = 0usize;
        let mut write_edge = 0usize;
        for read_block in 0..count {
            if !reachable[read_block] {
                continue;
            }
            let block = blocks[read_block];
            let first = block.edge_first as usize;
            let end = (first + usize::from(block.edge_count)).min(edges.len());
            let edge_first = write_edge as u32;
            let mut edge_count = 0u16;
            for edge_index in first..end {
                let edge = edges[edge_index];
                if block_index_find(block_index, edge.target_rva)
                    .is_some_and(|target| reachable[target])
                {
                    edges[write_edge] = edge;
                    write_edge += 1;
                    edge_count += 1;
                }
            }
            blocks[write_block] = BasicBlock {
                edge_first,
                edge_count,
                ..block
            };
            write_block += 1;
        }
        blocks.truncate(write_block);
        edges.truncate(write_edge);
        let mut write_index = 0usize;
        for read_index in 0..count {
            if reachable[read_index] {
                block_index[write_index] = block_index[read_index];
                write_index += 1;
            }
        }
        block_index.truncate(write_index);
    }
    // Every reference must start at a kept instruction inside a kept block.
    let surviving = |site: u32| {
        decoded.contains_key(&site)
            && site_in_block(block_index, site).is_some_and(|index| {
                let block = blocks[index];
                site < block.start_rva + u32::from(block.len)
            })
    };
    calls.retain(|call| surviving(call.site_rva));
    unresolved.retain(|edge| surviving(edge.site_rva));
    // A target inside an instruction left out of every block (block quota)
    // cannot be checked against the flow, so it is reported as deferred.
    let mut deferred = false;
    for edge in unresolved.iter_mut() {
        if edge.reason == UnresolvedReason::InsideInstruction
            && !decoded
                .range(..edge.target_rva)
                .next_back()
                .is_some_and(|(&start, _)| surviving(start))
        {
            edge.reason = UnresolvedReason::Deferred;
            deferred = true;
        }
    }
    drop(reachable);
    release_temp_accounted(
        budget,
        temp_bytes,
        reachable_bytes,
        FaultSite::BuilderReachable,
    );
    Ok(Normalized { dropped, deferred })
}

/// What normalization removed or reclassified.
#[derive(Clone, Copy, Default)]
struct Normalized {
    /// Blocks unreachable from the entry were removed.
    dropped: bool,
    /// An `InsideInstruction` target lost its covering instruction.
    deferred: bool,
}

fn clear_to_empty_vectors(flow: &mut Flow) {
    flow.blocks = Vec::new();
    flow.edges = Vec::new();
    flow.calls = Vec::new();
    flow.unresolved = Vec::new();
    flow.block_index = Vec::new();
    flow.jump_tables = Vec::new();
    flow.data_ranges = Vec::new();
    flow.exception_frames = Vec::new();
    flow.on_entries = Vec::new();
}

/// Empties a finished flow. Its status becomes the reason that emptied it.
fn clear_to_empty(flow: &mut Flow, reason: PartialReason) {
    clear_to_empty_vectors(flow);
    flow.live_bytes = 0;
    flow.status = FlowStatus::Partial(reason);
}

/// Whether a function starts at `va` by evidence that makes a direct branch there leave the
/// routine of the branch.
pub(crate) fn starts_a_function(index: &CodeIndex<'_>, va: Va) -> bool {
    index
        .start(va)
        .is_some_and(|start| start.evidence.contains(STRONG_TRANSFER_EVIDENCE))
}

/// Whether an instruction writes memory through the `fs` segment.
fn writes_fs(instruction: &Instruction) -> bool {
    instruction.operands().iter().any(|operand| {
        matches!(operand.kind, OperandKind::Memory(memory) if memory.segment == Register::FS)
            && matches!(
                operand.access,
                OpAccess::Write
                    | OpAccess::ReadWrite
                    | OpAccess::CondWrite
                    | OpAccess::ReadCondWrite
            )
    })
}

/// Whether an instruction of the kind `flow` has a successor that no flow models.
pub(crate) fn is_trap(flow: FlowControl) -> bool {
    matches!(
        flow,
        FlowControl::Interrupt | FlowControl::Exception | FlowControl::XbeginXabortXend
    )
}

/// Whether a flow goes on to the next instruction after one of the kind `flow`, unless it is a
/// call that does not return.
pub(crate) fn goes_on(flow: FlowControl) -> bool {
    matches!(
        flow,
        FlowControl::ConditionalBranch
            | FlowControl::Call
            | FlowControl::IndirectCall
            | FlowControl::Next
            | FlowControl::XbeginXabortXend
    )
}

/// Whether `call` goes to a routine of the RTL that does not return, after which a flow does not
/// go on.
pub(crate) fn never_returns(
    image: &PeView<'_>,
    index: &CodeIndex<'_>,
    imports: &ImportTable<'_>,
    call: &Instruction,
) -> bool {
    let (target, kind) = call_target(image, imports, call);
    rtl::call_mark(image, index, imports, kind, target) == Mark::NoReturn
}

fn branch_target(
    image: &PeView<'_>,
    instruction: &Instruction,
) -> (Option<u32>, Option<UnresolvedReason>) {
    for operand in instruction.operands() {
        match operand.kind {
            OperandKind::NearBranch { target, kind } => {
                let mapped = image.va_to_rva(Va(u64::from(target)));
                return match mapped {
                    Some(rva) => (Some(rva.0), None),
                    None if kind == BranchKind::Near16 => (None, Some(UnresolvedReason::Near16)),
                    None => (None, Some(UnresolvedReason::OutsideCode)),
                };
            }
            OperandKind::FarBranch { offset, .. } => {
                let mapped = image.va_to_rva(Va(u64::from(offset)));
                return (mapped.map(|rva| rva.0), Some(UnresolvedReason::FarBranch));
            }
            _ => {}
        }
    }
    (None, None)
}

fn classify_import_slot(imports: &ImportTable<'_>, rva: Rva) -> Option<CallKind> {
    match imports.slot_at(rva) {
        ImportSlot::Ambiguous => Some(CallKind::ImportAmbiguous),
        ImportSlot::Unambiguous(_, _) => Some(match imports.by_slot(rva) {
            Some(_) => CallKind::ImportUnambiguous,
            None => CallKind::ImportAmbiguous,
        }),
        ImportSlot::NotImport => None,
    }
}

fn call_target(
    image: &PeView<'_>,
    imports: &ImportTable<'_>,
    instruction: &Instruction,
) -> (Option<u32>, CallKind) {
    if instruction.flow == FlowControl::IndirectCall {
        let first = instruction.operands().first().map(|operand| operand.kind);
        if let Some(OperandKind::Memory(memory)) = first
            && memory.base == Register::None
            && memory.index == Register::None
            && memory.segment_prefix == Register::None
            && memory.address_size == CodeSize::Code32
            && matches!(
                memory.size,
                MemorySize::UInt32 | MemorySize::Int32 | MemorySize::DwordOffset
            )
            && let Some(rva) = image.va_to_rva(Va(u64::from(memory.displacement)))
            && let Some(kind) = classify_import_slot(imports, rva)
        {
            return (Some(rva.0), kind);
        }
        return (None, CallKind::Unresolved(UnresolvedReason::Indirect));
    }
    for operand in instruction.operands() {
        match operand.kind {
            OperandKind::NearBranch { target, kind } => {
                if kind == BranchKind::Near16 {
                    if let Some(rva) = image.va_to_rva(Va(u64::from(target))) {
                        return classify_direct(image, rva, target);
                    }
                    return (None, CallKind::Unresolved(UnresolvedReason::Near16));
                }
                return match image.va_to_rva(Va(u64::from(target))) {
                    Some(rva) => classify_direct(image, rva, target),
                    None => (None, CallKind::Unresolved(UnresolvedReason::OutsideCode)),
                };
            }
            OperandKind::FarBranch { offset, .. } => {
                let mapped = image.va_to_rva(Va(u64::from(offset)));
                return (
                    mapped.map(|rva| rva.0),
                    CallKind::Unresolved(UnresolvedReason::FarBranch),
                );
            }
            _ => {}
        }
    }
    (None, CallKind::Unresolved(UnresolvedReason::Indirect))
}

fn classify_direct(image: &PeView<'_>, rva: Rva, target_va: u32) -> (Option<u32>, CallKind) {
    match image.code_class(Va(u64::from(target_va))) {
        crate::CodeClass::Code => (Some(rva.0), CallKind::Local),
        crate::CodeClass::Unbacked => (
            Some(rva.0),
            CallKind::Unresolved(UnresolvedReason::Unbacked),
        ),
        crate::CodeClass::Outside => (
            Some(rva.0),
            CallKind::Unresolved(UnresolvedReason::OutsideCode),
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Checks `btree_node_bytes` and `btree_entry_bytes` with the counting
    /// allocator. One root per tree and one entry charge per live entry cover
    /// every node allocation, for ascending, descending and scattered
    /// insertions followed by removals from both ends and the middle.
    fn check_btree_bound<V: Copy>(value: V) {
        let root = btree_node_bytes::<u32, V>() as i64;
        let entry = btree_entry_bytes::<u32, V>() as i64;
        for order in 0..3u32 {
            let count = 3000u32;
            crate::test_alloc::start();
            crate::test_alloc::charge(root);
            let mut map = BTreeMap::new();
            for step in 0..count {
                let key = match order {
                    0 => step,
                    1 => count - step,
                    _ => step.wrapping_mul(7919) % (count * 3),
                };
                if let std::collections::btree_map::Entry::Vacant(slot) = map.entry(key) {
                    crate::test_alloc::charge(entry);
                    slot.insert(value);
                }
            }
            let mut turn = 0u32;
            while !map.is_empty() {
                let removed = match turn % 3 {
                    0 => map.pop_first().is_some(),
                    1 => map.pop_last().is_some(),
                    _ => {
                        let middle = *map.keys().nth(map.len() / 2).unwrap();
                        map.remove(&middle).is_some()
                    }
                };
                assert!(removed);
                crate::test_alloc::charge(-entry);
                turn += 1;
                // Refill now and then, so nodes split again after merges.
                if turn.is_multiple_of(50) {
                    for key in turn * 1000..turn * 1000 + 20 {
                        crate::test_alloc::charge(entry);
                        map.insert(key, value);
                    }
                }
            }
            drop(map);
            let report = crate::test_alloc::stop();
            crate::test_alloc::charge(-root);
            assert!(report.events > 0);
            assert!(
                report.worst_excess <= 0,
                "order {order}: {report:?}, node bound {root}, entry {entry}"
            );
        }
    }

    /// A refused charge for the capacity excess of a growing vector drops
    /// the new buffer, keeps the old one and its elements, and leaves the
    /// counters as they were. An accepted one charges the excess.
    #[test]
    fn a_refused_capacity_excess_keeps_the_old_buffer() {
        use crate::Budget;
        let mut parent = Budget::default();
        let limits = CfgLimits {
            temp_live_bytes: 64,
            ..CfgLimits::default()
        };
        let mut budget = CfgBudget::new(&mut parent, limits);
        let mut held = 0u64;
        let mut vec: Vec<u32> = Vec::new();
        for value in 0..4 {
            push_accounted(&mut vec, value, &mut budget, &mut held).unwrap();
        }
        assert_eq!((vec.capacity(), held, budget.temp_bytes()), (4, 16, 16));
        // Growing to 8 needs 16 more bytes and keeps the old 16 live, so 48
        // fit the 64-byte quota, but a pretended excess of 100 does not.
        PRETENDED_EXCESS.with(|excess| excess.set(100));
        crate::test_alloc::start();
        let refused = push_accounted(&mut vec, 4, &mut budget, &mut held);
        let report = crate::test_alloc::stop();
        assert!(matches!(
            refused,
            Err(CfgStop::Resource(CfgResource::TempMemory))
        ));
        assert_eq!(vec, [0, 1, 2, 3]);
        assert_eq!((vec.capacity(), held, budget.temp_bytes()), (4, 16, 16));
        assert!(report.worst_excess <= 0, "{report:?}");
        assert!(budget.accounting_consistent());
        // With room for it, the excess is charged with the growth.
        PRETENDED_EXCESS.with(|excess| excess.set(8));
        crate::test_alloc::start();
        push_accounted(&mut vec, 4, &mut budget, &mut held).unwrap();
        let report = crate::test_alloc::stop();
        PRETENDED_EXCESS.with(|excess| excess.set(0));
        assert_eq!(vec, [0, 1, 2, 3, 4]);
        assert_eq!((vec.capacity(), held, budget.temp_bytes()), (8, 40, 40));
        assert!(report.worst_excess <= 0, "{report:?}");
        // The growth allocates a new buffer and never reallocates the old one.
        assert_eq!(report.reallocs, 0);
    }

    /// The README quotes these values for 64-bit targets.
    #[test]
    #[cfg(target_pointer_width = "64")]
    fn estimates_follow_the_layouts() {
        assert_eq!(size_of::<Decoded>(), 16);
        assert_eq!(TEMP_INSTRUCTION_BYTES, 66);
        assert_eq!(QUEUE_BYTES, 31);
        assert_eq!(FAILED_BYTES, 34);
        assert_eq!(FLOW_TREE_BYTES, 800);
        assert_eq!(overlap::temp_bytes(1, 0), 31);
        assert_eq!(overlap::tree_bytes(1, 2) - overlap::tree_bytes(0, 0), 37);
    }

    /// `finish` resolves overlaps before it builds blocks, so the bytes held
    /// per instruction also cover the resolution. With the tree algorithm it
    /// holds the classic arrays and its own, with at most two edges per
    /// candidate, and then the rejected entries with the classic arrays.
    #[test]
    fn the_held_bytes_cover_the_resolution_of_finish() {
        for count in [1u64, 2, 3, 15, 16, 100, 4_097, 65_536] {
            let tree = overlap::temp_bytes(count, 0) + overlap::tree_bytes(count, 2 * count);
            let apply = overlap::temp_bytes(count, 0) + count * REJECTED_BYTES;
            let held = count * FINISH_TEMP_PER_INSTRUCTION + FINISH_TEMP_PER_FLOW;
            assert!(tree.max(apply) <= held, "{count}: {tree} {apply} {held}");
        }
    }

    #[test]
    fn btree_bounds_cover_the_heap() {
        check_btree_bound(());
        check_btree_bound(Failure::Invalid);
        check_btree_bound(Decoded {
            len: 1,
            flow: FlowControl::Next,
            condition: ConditionCode::None,
            target: None,
            issue: None,
            call: CallClass::None,
            table_index: Register::None,
            mark: rtl::Mark::None,
            inside: false,
        });
        // A set has the layout of a map with unit values.
        crate::test_alloc::start();
        crate::test_alloc::charge(btree_node_bytes::<u32, ()>() as i64);
        let mut set = BTreeSet::new();
        for key in 0..2000u32 {
            crate::test_alloc::charge(btree_entry_bytes::<u32, ()>() as i64);
            set.insert(key.wrapping_mul(7919));
        }
        drop(set);
        let report = crate::test_alloc::stop();
        assert!(report.worst_excess <= 0, "{report:?}");
    }
    use crate::{Budget, ClassIndex, ExportTable, ImportTable};
    use exceptions::FrameSet;

    fn put16(data: &mut [u8], offset: usize, value: u16) {
        data[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
    }

    fn put32(data: &mut [u8], offset: usize, value: u32) {
        data[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
    }

    pub(super) fn fixture(text: &[u8]) -> Vec<u8> {
        let headers = 0x400usize;
        let raw = text.len().next_multiple_of(0x200).max(0x200);
        let mut data = vec![0u8; headers + raw];
        data[..2].copy_from_slice(b"MZ");
        put32(&mut data, 0x3c, 0x80);
        data[0x80..0x84].copy_from_slice(b"PE\0\0");
        put16(&mut data, 0x84, 0x14c);
        put16(&mut data, 0x86, 1);
        let optional = 0x98usize;
        let table = optional + 96 + 16 * 8;
        put16(&mut data, 0x94, (table - optional) as u16);
        put16(&mut data, optional, 0x10b);
        put32(&mut data, optional + 28, 0x40_0000);
        put32(&mut data, optional + 32, 0x1000);
        put32(&mut data, optional + 36, 0x200);
        put32(&mut data, optional + 56, 0x2000);
        put32(&mut data, optional + 60, headers as u32);
        put32(&mut data, optional + 92, 16);
        data[table..table + 5].copy_from_slice(b".text");
        put32(&mut data, table + 8, raw as u32);
        put32(&mut data, table + 12, 0x1000);
        put32(&mut data, table + 16, raw as u32);
        put32(&mut data, table + 20, headers as u32);
        put32(&mut data, table + 36, 0x6000_0020);
        data[headers..headers + text.len()].copy_from_slice(text);
        data
    }

    fn build_with_order(text: &[u8], reverse: bool) -> Flow {
        build_with_order_limit(text, reverse, None)
    }

    fn build_with_order_limit(text: &[u8], reverse: bool, temp_limit: Option<u64>) -> Flow {
        build_with_order_options(text, reverse, temp_limit, FlowOptions::default())
    }

    fn build_with_order_options(
        text: &[u8],
        reverse: bool,
        temp_limit: Option<u64>,
        options: FlowOptions,
    ) -> Flow {
        let data = fixture(text);
        let mut parent = Budget::default();
        let view = PeView::parse(&data, &mut parent).unwrap();
        let exports = ExportTable::parse(&view, &mut parent).unwrap();
        let imports = ImportTable::parse(&view, &mut parent).unwrap();
        let classes = ClassIndex::discover(&view, &mut parent).unwrap();
        let index = CodeIndex::build(&view, &exports, &imports, &classes, &mut parent).unwrap();
        let mut limits = CfgLimits::for_budget(&parent, 0x200);
        if let Some(temp_limit) = temp_limit {
            limits.temp_live_bytes = temp_limit;
            // The decoder scratch is session memory, outside the temporary pool.
            limits.total_live_bytes = temp_limit
                .saturating_mul(2)
                .saturating_add(Decoder::factory_bytes() as u64);
        }
        let mut budget = CfgBudget::new(&mut parent, limits);
        budget.reset_flow_work();
        let mut builder = Builder::new(
            &view,
            &index,
            &imports,
            options,
            0x1000,
            0x1200,
            &mut budget,
        );
        builder.reverse_pending = reverse;
        builder.enqueue(0x1000);
        let Ok(mut decoder) = builder.budget.lend_decoder(&view) else {
            panic!("the decoder is lent");
        };
        if options.recovers_structures() {
            builder.recover_structures(&mut decoder, WorkKind::InitialDecode);
        } else {
            builder.decode(&mut decoder, WorkKind::InitialDecode);
        }
        drop(decoder);
        let key = FlowKey {
            image_id: view.id(),
            start: Va(0x40_1000),
            options,
        };
        builder.finish(key)
    }

    #[test]
    fn normalize_compacts_without_mutating_lookup_index_early() {
        let mut parent = Budget::default();
        let limits = CfgLimits::for_budget(&parent, 0x1000);
        let mut budget = CfgBudget::new(&mut parent, limits);
        let mut temp_bytes = 0u64;
        let decoded = BTreeMap::from([
            (
                0x1000,
                Decoded {
                    len: 1,
                    flow: FlowControl::Return,
                    condition: ConditionCode::None,
                    target: None,
                    issue: None,
                    call: CallClass::None,
                    table_index: Register::None,
                    mark: Mark::None,
                    inside: false,
                },
            ),
            (
                0x1010,
                Decoded {
                    len: 1,
                    flow: FlowControl::Return,
                    condition: ConditionCode::None,
                    target: None,
                    issue: None,
                    call: CallClass::None,
                    table_index: Register::None,
                    mark: Mark::None,
                    inside: false,
                },
            ),
            (
                0x1020,
                Decoded {
                    len: 1,
                    flow: FlowControl::Return,
                    condition: ConditionCode::None,
                    target: None,
                    issue: None,
                    call: CallClass::None,
                    table_index: Register::None,
                    mark: Mark::None,
                    inside: false,
                },
            ),
            (
                0x1030,
                Decoded {
                    len: 1,
                    flow: FlowControl::Return,
                    condition: ConditionCode::None,
                    target: None,
                    issue: None,
                    call: CallClass::None,
                    table_index: Register::None,
                    mark: Mark::None,
                    inside: false,
                },
            ),
        ]);
        let mut blocks = vec![
            BasicBlock {
                start_rva: 0x1000,
                len: 1,
                flags: 0,
                instruction_count: 1,
                edge_first: 0,
                edge_count: 1,
            },
            BasicBlock {
                start_rva: 0x1010,
                len: 1,
                flags: 0,
                instruction_count: 1,
                edge_first: 1,
                edge_count: 0,
            },
            BasicBlock {
                start_rva: 0x1020,
                len: 1,
                flags: 0,
                instruction_count: 1,
                edge_first: 1,
                edge_count: 1,
            },
            BasicBlock {
                start_rva: 0x1030,
                len: 1,
                flags: 0,
                instruction_count: 1,
                edge_first: 2,
                edge_count: 0,
            },
        ];
        let mut block_index = vec![0x1000, 0x1010, 0x1020, 0x1030];
        let mut edges = vec![
            Edge {
                target_rva: 0x1020,
                kind: EDGE_UNCONDITIONAL,
                condition: 0,
                flags: 0,
            },
            Edge {
                target_rva: 0x1030,
                kind: EDGE_UNCONDITIONAL,
                condition: 0,
                flags: 0,
            },
        ];
        let mut calls = Vec::new();
        let mut unresolved = Vec::new();
        let normalized = normalize_flow_in_place(
            &mut blocks,
            &mut block_index,
            &mut edges,
            &mut calls,
            &mut unresolved,
            &decoded,
            0x1000,
            &mut budget,
            &mut temp_bytes,
        )
        .unwrap();
        assert!(normalized.dropped);
        assert_eq!(block_index, vec![0x1000, 0x1020, 0x1030]);
        assert_eq!(blocks.len(), 3);
        assert_eq!(blocks[0].edge_first, 0);
        assert_eq!(blocks[0].edge_count, 1);
        assert_eq!(edges[0].target_rva, 0x1020);
        assert_eq!(blocks[1].edge_first, 1);
        assert_eq!(blocks[1].edge_count, 1);
        assert_eq!(edges[1].target_rva, 0x1030);
        assert_eq!(blocks[2].edge_count, 0);
    }

    #[test]
    fn normalize_failure_is_reported_before_allocation() {
        let mut parent = Budget::default();
        let limits = CfgLimits {
            temp_live_bytes: 0,
            ..CfgLimits::for_budget(&parent, 0x1000)
        };
        let mut budget = CfgBudget::new(&mut parent, limits);
        let mut temp_bytes = 0u64;
        let decoded = BTreeMap::from([(
            0x1000,
            Decoded {
                len: 1,
                flow: FlowControl::Return,
                condition: ConditionCode::None,
                target: None,
                issue: None,
                call: CallClass::None,
                table_index: Register::None,
                mark: Mark::None,
                inside: false,
            },
        )]);
        let mut blocks = vec![BasicBlock {
            start_rva: 0x1000,
            len: 1,
            flags: 0,
            instruction_count: 1,
            edge_first: 0,
            edge_count: 0,
        }];
        let mut block_index = vec![0x1000];
        let mut edges = Vec::new();
        let mut calls = Vec::new();
        let mut unresolved = Vec::new();
        assert!(
            normalize_flow_in_place(
                &mut blocks,
                &mut block_index,
                &mut edges,
                &mut calls,
                &mut unresolved,
                &decoded,
                0x1000,
                &mut budget,
                &mut temp_bytes,
            )
            .is_err()
        );
    }

    #[test]
    fn finish_clears_vectors_when_a_finish_reserve_fails() {
        // Sweep the temporary limit so that some construction step fails in
        // finish. Every failure must leave a coherent empty flow.
        let mut failures = 0;
        for limit in 0..2_048u64 {
            let flow = build_with_order_limit(&[0x90, 0x74, 0x00, 0xc3], false, Some(limit));
            if flow.status == FlowStatus::Complete {
                continue;
            }
            assert!(matches!(
                flow.status,
                FlowStatus::Partial(PartialReason::Resource(CfgResource::TempMemory))
            ));
            if flow.blocks.is_empty() {
                failures += 1;
                assert!(flow.edges.is_empty());
                assert!(flow.calls.is_empty());
                assert!(flow.unresolved.is_empty());
                assert_eq!(flow.block_starts(), &[] as &[u32]);
                assert_eq!(flow.live_bytes, 0);
            }
        }
        assert!(failures > 0);
    }

    #[test]
    fn constructor_is_independent_of_effective_discovery_order() {
        let text = [0x74, 0x03, 0xb8, 0x00, 0x00, 0xc3, 0x00, 0xc3];
        let forward = build_with_order(&text, false);
        let reverse = build_with_order(&text, true);
        assert_eq!(forward.status, reverse.status);
        assert_eq!(forward.block_starts(), reverse.block_starts());
        assert_eq!(forward.edges, reverse.edges);
        assert_eq!(
            forward.status,
            FlowStatus::Partial(PartialReason::StructuralConflict)
        );
        assert_eq!(forward.block_starts(), &[0x1000, 0x1002]);
    }

    /// Generates code dense in short jumps, calls, invalid bytes and
    /// instructions whose immediates look like other instructions.
    fn generated_text(state: &mut u64) -> Vec<u8> {
        let mut next = || {
            *state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (*state >> 33) as u32
        };
        let mut text = Vec::with_capacity(0x200);
        while text.len() < 0x1f0 {
            match next() % 12 {
                0 => text.push(0x90),
                1 => text.push(0xc3),
                2 => text.extend_from_slice(&[0xeb, (next() % 64) as u8 ^ 0xe0]),
                3 | 4 => text
                    .extend_from_slice(&[0x70 + (next() % 16) as u8, (next() % 48) as u8 ^ 0xf0]),
                5 => text.extend_from_slice(&[0xb8, next() as u8, next() as u8, 0, 0]),
                6 => text.extend_from_slice(&[0xe8, (next() % 32) as u8, 0, 0, 0]),
                7 => text.extend_from_slice(&[0xff, 0xff]),
                8 => text.extend_from_slice(&[0xff, 0xd0]),
                9 => text.extend_from_slice(&[0x0f, 0x84, (next() % 128) as u8, 0, 0, 0]),
                _ => text.push(next() as u8),
            }
        }
        text.truncate(0x1f0);
        text
    }

    /// Generated code with bounded table jumps whose entries point anywhere in
    /// the text, including inside instructions and inside other tables.
    fn generated_text_with_tables(state: &mut u64) -> Vec<u8> {
        let mut next = || {
            *state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (*state >> 33) as u32
        };
        let mut text = Vec::with_capacity(0x200);
        while text.len() < 0x1c0 {
            match next() % 10 {
                0 | 1 => {
                    let entries = 1 + next() % 6;
                    let site = 0x1000 + text.len() as u32;
                    // cmp eax, entries-1; ja +k; jmp [eax*4+table]
                    let table = site + 3 + 2 + 7;
                    text.extend_from_slice(&[0x83, 0xf8, (entries - 1) as u8]);
                    text.extend_from_slice(&[0x77, (next() % 40) as u8]);
                    text.extend_from_slice(&[0xff, 0x24, 0x85]);
                    text.extend_from_slice(&(0x40_0000 + table).to_le_bytes());
                    for _ in 0..entries {
                        let target = 0x1000 + next() % 0x1f0;
                        text.extend_from_slice(&(0x40_0000 + target).to_le_bytes());
                    }
                }
                2 => {
                    // and eax, 1; jmp [eax*4+table] with an earlier table
                    let base = 0x1000 + next() % 0x1e0;
                    text.extend_from_slice(&[0x83, 0xe0, 0x01, 0xff, 0x24, 0x85]);
                    text.extend_from_slice(&(0x40_0000 + base).to_le_bytes());
                }
                3 => text.push(0xc3),
                4 => text.extend_from_slice(&[0xeb, (next() % 64) as u8 ^ 0xe0]),
                5 | 6 => text
                    .extend_from_slice(&[0x70 + (next() % 16) as u8, (next() % 48) as u8 ^ 0xf0]),
                7 => text.extend_from_slice(&[0xb8, next() as u8, next() as u8, 0, 0]),
                _ => text.push(next() as u8),
            }
        }
        text.truncate(0x1f0);
        text
    }

    #[test]
    fn table_recovery_is_independent_of_discovery_order() {
        let options = FlowOptions {
            include_jump_tables: true,
            ..FlowOptions::default()
        };
        let mut state = 0x007a_b1e5_u64;
        let mut compared = 0;
        let mut with_tables = 0;
        let mut unsettled = 0;
        for _ in 0..3_000 {
            let text = generated_text_with_tables(&mut state);
            let forward = build_with_order_options(&text, false, None, options);
            let reverse = build_with_order_options(&text, true, None, options);
            compared += 1;
            if !forward.jump_tables.is_empty() {
                with_tables += 1;
            }
            if forward.status
                == FlowStatus::Partial(PartialReason::Resource(CfgResource::RecoveryRounds))
            {
                unsettled += 1;
            }
            assert!(
                same_result(&forward, &reverse)
                    && forward.jump_tables == reverse.jump_tables
                    && forward.data_ranges == reverse.data_ranges
                    && forward.metrics.recovery_rounds == reverse.metrics.recovery_rounds,
                "order dependence for {text:02x?}\nforward {forward:?}\nreverse {reverse:?}"
            );
            for range in &forward.data_ranges {
                let end = range.start_rva + range.len;
                assert!(
                    forward.blocks.iter().all(|block| {
                        let block_end = block.start_rva + u32::from(block.len);
                        !(block.start_rva < end && range.start_rva < block_end)
                    }),
                    "block inside {range:?} for {text:02x?}"
                );
            }
        }
        eprintln!(
            "table order check {compared} flows, {with_tables} with tables, {unsettled} unsettled"
        );
        assert!(with_tables > 300, "only {with_tables} flows with tables");
    }

    /// Code with exception frames of every kind, raises and noise, followed by
    /// the RTL routines at `RTL`. Some frames get one corrupted byte.
    fn generated_text_with_frames(state: &mut u64) -> Vec<u8> {
        const RTL: u32 = 0x1600;
        let mut next = || {
            *state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (*state >> 33) as u32
        };
        let routine = |routine: rtl::Routine| RTL + 0x40 * routine as u32;
        let rel32 = |from: u32, to: u32| to.wrapping_sub(from + 5).to_le_bytes();
        let mut text: Vec<u8> = Vec::with_capacity(0x1000);
        let pc = |text: &Vec<u8>| 0x1000 + text.len() as u32;
        while text.len() < 0x1a0 {
            match next() % 12 {
                0..=2 => {
                    // try/finally or try/except, with a short protected body.
                    let finally = next() % 2 == 0;
                    let open = text.len();
                    text.extend_from_slice(&[0x55, 0x68, 0, 0, 0, 0, 0x64, 0xff, 0x30]);
                    text.extend_from_slice(&[0x64, 0x89, 0x20]);
                    for _ in 0..next() % 3 {
                        match next() % 4 {
                            0 => {
                                let site = pc(&text);
                                text.push(0xe8);
                                text.extend_from_slice(&rel32(
                                    site,
                                    routine(rtl::Routine::RaiseExcept),
                                ));
                            }
                            1 => text.extend_from_slice(&[0x74, (next() % 24) as u8]),
                            _ => text.push(0x90),
                        }
                    }
                    text.extend_from_slice(&[0x33, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10]);
                    let handler;
                    if finally {
                        let push = pc(&text);
                        let l = push + 5;
                        let indirect = next() % 2 == 0;
                        handler = l + 1 + if indirect { 3 } else { 1 };
                        let cont = handler + 7;
                        text.push(0x68);
                        text.extend_from_slice(&(0x40_0000 + cont).to_le_bytes());
                        text.push(0x90);
                        if indirect {
                            text.extend_from_slice(&[0x58, 0xff, 0xe0]);
                        } else {
                            text.push(0xc3);
                        }
                        text.push(0xe9);
                        text.extend_from_slice(&rel32(
                            handler,
                            routine(rtl::Routine::HandleFinally),
                        ));
                        text.extend_from_slice(&[0xeb, (l.wrapping_sub(handler + 7)) as u8]);
                    } else if next() % 2 == 0 {
                        // `on` with one or two clauses, the last one possibly
                        // `else`. A handler may jump back into the table.
                        let jump = pc(&text);
                        handler = jump + 5;
                        let entries = 1 + next() % 2;
                        let table = handler + 5;
                        let table_end = table + 4 + 8 * entries;
                        let done = table_end + 2 * entries;
                        text.push(0xe9);
                        text.extend_from_slice(&rel32(jump, done + 5));
                        text.push(0xe9);
                        text.extend_from_slice(&rel32(
                            handler,
                            routine(rtl::Routine::HandleOnException),
                        ));
                        text.extend_from_slice(&entries.to_le_bytes());
                        for entry in 0..entries {
                            let cell = if entry + 1 == entries && next() % 2 == 0 {
                                0
                            } else {
                                0x40_1600
                            };
                            text.extend_from_slice(&u32::to_le_bytes(cell));
                            text.extend_from_slice(
                                &(0x40_0000 + table_end + 2 * entry).to_le_bytes(),
                            );
                        }
                        for entry in 0..entries {
                            if next() % 4 == 0 {
                                let from = table_end + 2 * entry + 2;
                                let back = table + next() % (4 + 8 * entries);
                                text.extend_from_slice(&[0xeb, back.wrapping_sub(from) as u8]);
                            } else {
                                text.extend_from_slice(&[0x90, 0x90]);
                            }
                        }
                        text.push(0xe8);
                        text.extend_from_slice(&rel32(done, routine(rtl::Routine::DoneExcept)));
                    } else {
                        let jump = pc(&text);
                        handler = jump + 5;
                        let end = handler + 5 + 1 + 5;
                        text.push(0xe9);
                        text.extend_from_slice(&rel32(jump, end));
                        text.push(0xe9);
                        text.extend_from_slice(&rel32(
                            handler,
                            routine(rtl::Routine::HandleAnyException),
                        ));
                        text.push(0x90);
                        let done = pc(&text);
                        text.push(0xe8);
                        text.extend_from_slice(&rel32(done, routine(rtl::Routine::DoneExcept)));
                    }
                    text[open + 2..open + 6].copy_from_slice(&(0x40_0000 + handler).to_le_bytes());
                    if next() % 8 == 0 {
                        let position = open + (next() as usize % (text.len() - open));
                        text[position] = next() as u8;
                    }
                }
                3 => text.push(0xc3),
                4 => text.extend_from_slice(&[0xeb, (next() % 64) as u8 ^ 0xe0]),
                5 | 6 => text
                    .extend_from_slice(&[0x70 + (next() % 16) as u8, (next() % 48) as u8 ^ 0xf0]),
                7 => {
                    let site = pc(&text);
                    text.push(0xe8);
                    text.extend_from_slice(&rel32(site, routine(rtl::Routine::RaiseAgain)));
                }
                8 => text.extend_from_slice(&[0xb8, next() as u8, next() as u8, 0, 0]),
                _ => text.push(next() as u8),
            }
        }
        text.truncate(0x1f0);
        text.resize(0x1000, 0xcc);
        for (routine, bytes) in rtl::signatures() {
            let start = (routine - 0x1000) as usize;
            text[start..start + bytes.len()].copy_from_slice(bytes);
        }
        text
    }

    #[test]
    fn frame_recovery_is_independent_of_discovery_order() {
        let options = FlowOptions {
            include_exceptions: true,
            ..FlowOptions::default()
        };
        let both = FlowOptions {
            include_jump_tables: true,
            ..options
        };
        let mut state = 0x00e5_ce97_u64;
        let mut with_frames = 0;
        let mut with_on = 0;
        let mut rejected = 0;
        let mut exhaustive = 0;
        for round in 0..3_000 {
            let text = generated_text_with_frames(&mut state);
            let options = if round % 3 == 0 { both } else { options };
            let forward = build_with_order_options(&text, false, None, options);
            let reverse = build_with_order_options(&text, true, None, options);
            if !forward.exception_frames.is_empty() {
                with_frames += 1;
            }
            if !forward.on_entries.is_empty() {
                with_on += 1;
            }
            if forward
                .unresolved
                .iter()
                .any(|edge| edge.reason == UnresolvedReason::ExceptionStub)
            {
                rejected += 1;
            }
            assert!(
                same_result(&forward, &reverse)
                    && forward.exception_frames == reverse.exception_frames
                    && forward.on_entries == reverse.on_entries
                    && forward.metrics.recovery_rounds == reverse.metrics.recovery_rounds
                    && forward.metrics.frame_orphans == reverse.metrics.frame_orphans
                    && forward.metrics.traps == reverse.metrics.traps
                    && forward.exhaustive() == reverse.exhaustive(),
                "order dependence for {text:02x?}\nforward {forward:?}\nreverse {reverse:?}"
            );
            if forward.exhaustive() {
                exhaustive += 1;
                assert_eq!(forward.status, FlowStatus::Complete);
                assert!(options == both);
            }
            for frame in &forward.exception_frames {
                assert!(forward.block_at(Rva(frame.open_rva)).is_some());
            }
            for range in &forward.data_ranges {
                let end = range.start_rva + range.len;
                assert!(
                    forward.blocks.iter().all(|block| {
                        let block_end = block.start_rva + u32::from(block.len);
                        !(block.start_rva < end && range.start_rva < block_end)
                    }),
                    "block inside {range:?} for {text:02x?}"
                );
            }
        }
        eprintln!(
            "frame order check 3000 flows, {with_frames} with frames, {with_on} with on tables, {rejected} with a rejected stub, {exhaustive} exhaustive"
        );
        assert!(exhaustive > 100, "only {exhaustive} exhaustive flows");
        assert!(with_frames > 1_000, "only {with_frames} flows with frames");
        assert!(with_on > 300, "only {with_on} flows with on tables");
        assert!(rejected > 50, "only {rejected} flows with a rejected stub");
    }

    /// `frames` finally openings that share `bodies` bodies of one byte, and
    /// `jumps` kept jumps to them, from the last body to the first, each behind
    /// a `jz` over it. Every stub is `jmp HandleFinally` and a jump to its
    /// body, with 32-bit displacements.
    fn shared_finally_text(frames: u32, jumps: u32, bodies: u32) -> Vec<u8> {
        let mut text = Vec::new();
        let rel32 = |from: u32, to: u32| to.wrapping_sub(from + 5).to_le_bytes();
        let body = 0x1000 + 12 * frames + 7 * jumps;
        let stubs = body + bodies;
        for frame in 0..frames {
            text.extend_from_slice(&[0x55, 0x68]);
            text.extend_from_slice(&(0x40_0000 + stubs + 10 * frame).to_le_bytes());
            text.extend_from_slice(&[0x64, 0xff, 0x30, 0x64, 0x89, 0x20]);
        }
        for index in 0..jumps {
            let jump = 0x1000 + text.len() as u32 + 2;
            text.extend_from_slice(&[0x74, 0x05, 0xe9]);
            text.extend_from_slice(&rel32(jump, body + bodies - 1 - index % bodies));
        }
        text.resize(text.len() + bodies as usize, 0xc3);
        for frame in 0..frames {
            let stub = 0x1000 + text.len() as u32;
            text.push(0xe9);
            text.extend_from_slice(&rel32(
                stub,
                0x1600 + 0x40 * rtl::Routine::HandleFinally as u32,
            ));
            text.push(0xe9);
            text.extend_from_slice(&rel32(stub + 5, body + frame % bodies));
        }
        assert!(text.len() <= 0x600);
        text.resize(0x1000, 0xcc);
        for (routine, bytes) in rtl::signatures() {
            let start = (routine - 0x1000) as usize;
            text[start..start + bytes.len()].copy_from_slice(bytes);
        }
        text
    }

    /// Push candidates examined for finally continuations.
    fn continuation_probes(text: &[u8]) -> (u64, Flow) {
        let data = fixture(text);
        let mut parent = Budget::default();
        let view = PeView::parse(&data, &mut parent).unwrap();
        let exports = ExportTable::parse(&view, &mut parent).unwrap();
        let imports = ImportTable::parse(&view, &mut parent).unwrap();
        let classes = ClassIndex::discover(&view, &mut parent).unwrap();
        let index = CodeIndex::build(&view, &exports, &imports, &classes, &mut parent).unwrap();
        let limits = CfgLimits::for_budget(&parent, 0x1000);
        let mut budget = CfgBudget::new(&mut parent, limits);
        budget.reset_flow_work();
        let options = FlowOptions {
            include_exceptions: true,
            ..FlowOptions::default()
        };
        let mut builder = Builder::new(
            &view,
            &index,
            &imports,
            options,
            0x1000,
            0x2000,
            &mut budget,
        );
        builder.enqueue(0x1000);
        let Ok(mut decoder) = builder.budget.lend_decoder(&view) else {
            panic!("the decoder is lent");
        };
        builder.recover_structures(&mut decoder, WorkKind::InitialDecode);
        drop(decoder);
        let probes = builder.continuation_probes;
        let key = FlowKey {
            image_id: view.id(),
            start: Va(0x40_1000),
            options,
        };
        (probes, builder.finish(key))
    }

    #[test]
    fn finally_continuations_are_read_once_per_body() {
        for (frames, jumps, bodies) in [
            (8u32, 20u32, 1u32),
            (16, 40, 1),
            (32, 80, 1),
            (8, 20, 4),
            (3, 20, 4),
        ] {
            let text = shared_finally_text(frames, jumps, bodies);
            let (probes, flow) = continuation_probes(&text);
            assert_eq!(flow.exception_frames.len(), frames as usize, "{flow:?}");
            // The bytes before each body of a frame and before each jump to
            // it, once per round for all the frames of the body.
            let rounds = u64::from(flow.metrics.recovery_rounds);
            let read = frames.min(bodies) * (1 + jumps / bodies);
            assert_eq!(
                probes,
                rounds * u64::from(read),
                "{frames} frames, {jumps} jumps and {bodies} bodies"
            );
        }
    }

    #[test]
    fn kept_opening_with_a_lost_instruction_has_a_reason() {
        // xor eax, eax; push ebp; push H; push fs:[eax]; mov fs:[eax], esp; ret
        let mut text = vec![0x31, 0xc0, 0x55, 0x68, 0x40, 0x10, 0x40, 0x00];
        text.extend_from_slice(&[0x64, 0xff, 0x30, 0x64, 0x89, 0x20, 0xc3]);
        let data = fixture(&text);
        let mut parent = Budget::default();
        let view = PeView::parse(&data, &mut parent).unwrap();
        let exports = ExportTable::parse(&view, &mut parent).unwrap();
        let imports = ImportTable::parse(&view, &mut parent).unwrap();
        let classes = ClassIndex::discover(&view, &mut parent).unwrap();
        let index = CodeIndex::build(&view, &exports, &imports, &classes, &mut parent).unwrap();
        let limits = CfgLimits::for_budget(&parent, 0x200);
        let mut budget = CfgBudget::new(&mut parent, limits);
        budget.reset_flow_work();
        let options = FlowOptions {
            include_exceptions: true,
            ..FlowOptions::default()
        };
        let mut builder = Builder::new(
            &view,
            &index,
            &imports,
            options,
            0x1000,
            0x1200,
            &mut budget,
        );
        builder.enqueue(0x1000);
        let Ok(mut decoder) = builder.budget.lend_decoder(&view) else {
            panic!("the decoder is lent");
        };
        builder.decode(&mut decoder, WorkKind::InitialDecode);
        drop(decoder);
        let structure = builder.structure(&StructureState::default()).unwrap();
        let mut resolution = builder.resolve_kept(&structure).unwrap();
        builder.release_structure(structure);
        // The `push H` lost an overlap, the other three instructions stay.
        let push = resolution.keys.binary_search(&0x1003).unwrap();
        resolution.kept[push] = false;
        let mut scan = builder
            .scan_kept(&resolution, &StructureState::default())
            .unwrap();
        let set = builder
            .recognize_frames(&resolution, &FrameSet::default(), &mut scan)
            .unwrap();
        let record = set.record(0x1002).copied();
        builder.drop_frame_set(set);
        builder.drop_scan(scan);
        builder.release_resolution(resolution);
        let record = record.expect("a record for the kept push ebp");
        assert_eq!(record.reason, Some(UnresolvedReason::ExceptionOpening));
        assert_eq!(record.handler, 0x1040);
        assert_eq!(record.kind, None);
    }

    fn same_result(left: &Flow, right: &Flow) -> bool {
        left.status == right.status
            && left.blocks == right.blocks
            && left.edges == right.edges
            && left.calls == right.calls
            && left.unresolved == right.unresolved
            && left.block_starts() == right.block_starts()
            && left.metrics.instructions == right.metrics.instructions
            && left.metrics.overlap_conflicts == right.metrics.overlap_conflicts
    }

    fn same_flow(left: &Flow, right: &Flow) -> bool {
        same_result(left, right)
            && left.jump_tables == right.jump_tables
            && left.data_ranges == right.data_ranges
            && left.exception_frames == right.exception_frames
            && left.on_entries == right.on_entries
            && left.metrics.recovery_rounds == right.metrics.recovery_rounds
    }

    /// The classic loop alone, the tree algorithm from the start and the
    /// hybrid build the same flows, without structures, with tables and with
    /// frames and tables. The tree algorithm checks at every operation that
    /// it was paid before.
    #[test]
    fn the_tree_resolution_builds_the_same_flows_as_the_classic_loop() {
        let tables = FlowOptions {
            include_jump_tables: true,
            ..FlowOptions::default()
        };
        let both = FlowOptions {
            include_jump_tables: true,
            include_exceptions: true,
            ..FlowOptions::default()
        };
        let mut states = [0x5eed_0002u64, 0x007a_b1e6, 0x00e5_ce98];
        let mut switched = [0u64; 3];
        let mut rejected = [0u64; 3];
        for _ in 0..1_000 {
            let cases = [
                (generated_text(&mut states[0]), FlowOptions::default()),
                (generated_text_with_tables(&mut states[1]), tables),
                (generated_text_with_frames(&mut states[2]), both),
            ];
            for (kind, (text, options)) in cases.into_iter().enumerate() {
                let build = |ceiling| {
                    overlap::with_ceiling(ceiling, || {
                        build_with_order_options(&text, false, None, options)
                    })
                };
                let classic = build(Some(u64::MAX));
                overlap::take_meter();
                let tree = build(Some(0));
                let meter = overlap::take_meter();
                let hybrid = build(None);
                assert!(
                    same_flow(&classic, &tree) && same_flow(&classic, &hybrid),
                    "{text:02x?}\nclassic {classic:?}\ntree {tree:?}\nhybrid {hybrid:?}"
                );
                assert!(meter.touched <= meter.paid);
                switched[kind] += meter.switches;
                rejected[kind] += u64::from(classic.metrics.overlap_conflicts > 0);
            }
        }
        eprintln!("tree check, {switched:?} tree runs, {rejected:?} flows with rejections");
        assert!(switched.iter().all(|&runs| runs > 150), "{switched:?}");
        assert!(rejected.iter().all(|&flows| flows > 100), "{rejected:?}");
    }

    /// [`generated_text_with_frames`] that starts with a jump table of four
    /// entries into it.
    fn frames_after_a_table(state: &mut u64) -> Vec<u8> {
        let mut text = generated_text_with_frames(state);
        // cmp eax, 3; ja; jmp [eax*4 + table]
        let mut table = vec![
            0x83,
            0xf8,
            0x03,
            0x77,
            *state as u8 % 0x70,
            0xff,
            0x24,
            0x85,
        ];
        table.extend_from_slice(&0x40_100cu32.to_le_bytes());
        for entry in 0..4 {
            let target = 0x40_1020 + (*state >> (8 * entry + 8)) as u32 % 0x100;
            table.extend_from_slice(&target.to_le_bytes());
        }
        text[..table.len()].copy_from_slice(&table);
        text
    }

    /// Every scan on the maps, every scan on the marks and the choice between
    /// them build the same flows.
    #[test]
    fn the_marks_of_a_scan_build_the_same_flows_as_its_maps() {
        let tables = FlowOptions {
            include_jump_tables: true,
            ..FlowOptions::default()
        };
        let both = FlowOptions {
            include_exceptions: true,
            ..tables
        };
        let mut states = [0x7ab1_e003u64, 0x00e5_ce99];
        let mut found = [[0u32; 2]; 2];
        let mut framed = 0;
        for _ in 0..2_000 {
            let cases = [
                (generated_text_with_tables(&mut states[0]), tables),
                (frames_after_a_table(&mut states[1]), both),
            ];
            for (kind, (text, options)) in cases.into_iter().enumerate() {
                let build = || build_with_order_options(&text, false, None, options);
                let maps = rounds::with_maps(true, build);
                let marks = rounds::with_maps(false, build);
                assert!(
                    same_flow(&maps, &marks) && same_flow(&maps, &build()),
                    "{text:02x?}\nmaps {maps:?}\nmarks {marks:?}"
                );
                found[kind][0] += u32::from(!maps.jump_tables.is_empty());
                let refused =
                    |edge: &UnresolvedEdge| edge.reason == UnresolvedReason::JumpTableTargetInvalid;
                found[kind][1] += u32::from(maps.unresolved.iter().any(refused));
                framed += u32::from(!maps.exception_frames.is_empty());
            }
        }
        eprintln!(
            "scan forms, {found:?} flows with a table and with a refused target, {framed} with frames"
        );
        assert!(found.iter().flatten().all(|&flows| flows > 50), "{found:?}");
        assert!(framed > 50, "{framed}");
    }

    #[test]
    fn construction_is_independent_of_discovery_order_on_generated_code() {
        let mut state = 0x5eed_0001u64;
        let mut compared = 0;
        let mut with_conflicts = 0;
        for _ in 0..3_000 {
            let text = generated_text(&mut state);
            let forward = build_with_order(&text, false);
            let reverse = build_with_order(&text, true);
            if matches!(
                forward.status,
                FlowStatus::Partial(PartialReason::Resource(_))
            ) || matches!(
                reverse.status,
                FlowStatus::Partial(PartialReason::Resource(_))
            ) {
                continue;
            }
            compared += 1;
            if forward.metrics.overlap_conflicts > 0 {
                with_conflicts += 1;
            }
            assert!(
                same_result(&forward, &reverse),
                "order dependence for {text:02x?}\nforward {forward:?}\nreverse {reverse:?}"
            );
        }
        eprintln!("order check compared {compared} flows, {with_conflicts} with overlaps");
        assert!(compared > 2_500, "compared {compared}");
        assert!(
            with_conflicts > 100,
            "only {with_conflicts} cases with overlaps"
        );
    }

    /// The fallback of the final resolution depends only on the decoded
    /// set, like the exact resolution.
    #[test]
    fn the_fallback_is_independent_of_discovery_order_on_generated_code() {
        let mut state = 0x5eed_0002u64;
        let mut fallbacks = 0;
        SKIP_EXACT.with(|skip| skip.set(true));
        for _ in 0..6_000 {
            let text = generated_text(&mut state);
            FALLBACK.with(|meter| meter.take());
            let forward = build_with_order(&text, false);
            let reverse = build_with_order(&text, true);
            let runs = FALLBACK.with(|meter| meter.take()).runs;
            assert!(
                same_result(&forward, &reverse),
                "order dependence for {text:02x?}\nforward {forward:?}\nreverse {reverse:?}"
            );
            if runs == 2 {
                fallbacks += 1;
            }
        }
        SKIP_EXACT.with(|skip| skip.set(false));
        eprintln!("order check compared {fallbacks} fallbacks");
        assert!(fallbacks > 800, "only {fallbacks} fallbacks");
    }

    #[test]
    fn stale_pending_target_of_a_rejected_instruction_does_not_block_reachable_code() {
        // jz 0x1020; jmp 0x1006; L = mov eax, imm32 at 0x1005 covers H = jmp
        // 0x1030 at 0x1006. H queues 0x1030, whose instruction covers the
        // reachable ret at 0x1031.
        let mut text = vec![0u8; 0x40];
        text[0x00..0x02].copy_from_slice(&[0x74, 0x1e]);
        text[0x02..0x04].copy_from_slice(&[0xeb, 0x02]);
        text[0x05] = 0xb8;
        text[0x06..0x08].copy_from_slice(&[0xeb, 0x28]);
        text[0x0a..0x0c].copy_from_slice(&[0xeb, 0x25]);
        text[0x20..0x22].copy_from_slice(&[0xeb, 0xe3]);
        text[0x30..0x32].copy_from_slice(&[0xb0, 0xc3]);
        text[0x32] = 0xc3;
        for reverse in [false, true] {
            let flow = build_with_order(&text, reverse);
            assert_eq!(
                flow.block_starts(),
                &[0x1000, 0x1002, 0x1005, 0x1020, 0x1031]
            );
            assert!(flow.edges.iter().any(|edge| edge.target_rva == 0x1031));
            assert_eq!(
                flow.status,
                FlowStatus::Partial(PartialReason::StructuralConflict)
            );
            assert_eq!(flow.unresolved.len(), 1);
            assert_eq!(flow.unresolved[0].target(), Some(0x1006));
            assert_eq!(
                flow.unresolved[0].reason,
                UnresolvedReason::InsideInstruction
            );
        }
    }

    #[test]
    fn lower_candidate_reached_only_through_the_higher_one_is_rejected() {
        // 0x1000 jmp 0x1004; 0x1004 nop; 0x1005 jmp 0x1003. The candidate at
        // 0x1003 (mov al, imm8) covers 0x1004 but is reached only through it,
        // so 0x1003 is rejected and 0x1004 stays.
        let mut text = vec![0u8; 0x10];
        text[0x00..0x02].copy_from_slice(&[0xeb, 0x02]);
        text[0x03] = 0xb0;
        text[0x04] = 0x90;
        text[0x05..0x07].copy_from_slice(&[0xeb, 0xfc]);
        for reverse in [false, true] {
            let flow = build_with_order(&text, reverse);
            assert_eq!(flow.block_starts(), &[0x1000, 0x1004]);
            assert_eq!(
                flow.status,
                FlowStatus::Partial(PartialReason::StructuralConflict)
            );
            assert_eq!(flow.unresolved.len(), 1);
            assert_eq!(flow.unresolved[0].site_rva, 0x1005);
            assert_eq!(flow.unresolved[0].target(), Some(0x1003));
            assert_eq!(flow.unresolved[0].reason, UnresolvedReason::Overlap);
        }
    }
}
