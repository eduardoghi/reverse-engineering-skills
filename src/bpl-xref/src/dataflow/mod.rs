//! Local dataflow over the registers and the stack positions of one flow.
//!
//! The analysis consumes a [`Flow`] that the CFG already built, after its
//! recovery rounds and never inside them. It decodes each block once into
//! micro-operations, charged as a semantic re-decode, and computes the least
//! fixed point of the register values, the stack positions, the escape of a
//! frame address and the hypotheses of memory at the entry of every block,
//! in two phases. The first, without positions, finds the offsets that the
//! accesses through a frame address name (`solve::find_keys`), and the
//! second solves with them, unless there are none. The domain and the
//! transfer rules are in `domain`, `state` and `transfer`, the iteration in
//! `solve`. A pass apart (`defs`) says which instruction left the value of a register, only when
//! a query asks, and gives nothing back to this analysis.
//!
//! # Evidence
//!
//! The result is [`DataflowResult::Exact`] only when the flow is exact under
//! the rule of every claim (`claim::flow_doubt` finds no doubt), it was built
//! with exception frames and jump tables, it has no frame transition of a
//! frame it does not hold (`frame_orphans`), since a handler without a
//! modeled edge is a path the dataflow cannot see, and no trap, and when the
//! final states have no stack conflict. The one exception is the frame of a
//! class constructor, whose unlink is the only orphan of its flow and whose
//! link is a call that the caller of the analysis found
//! ([`ConstructorFrame`]). The solution then says what it supposes
//! ([`Solution::program`]).
//!
//! - A flow weakened or refused by a quota (`claim::budget_cause`, or a
//!   shared quota that stopped it) gives [`DataflowResult::Incomplete`] with
//!   the quota, never `Degraded`.
//! - Any other weak flow gives [`DataflowResult::Degraded`] with its cause.
//!   The analysis then runs only when [`DataflowOptions::diagnostics`] asks
//!   for it, and its states are a diagnostic, never evidence.
//! - A quota that stops the analysis itself gives `Incomplete` with no state
//!   at all, so an iteration that did not reach its fixed point is never
//!   read.
//!
//! # Hypotheses
//!
//! Every value carries the hypotheses its derivation used, united by the
//! join and by every transfer, `NoAlias` included when a store through a
//! pointer that is not a frame address keeps an incoming argument. A call keeps EBX, ESI, EDI and EBP only as the
//! [`CallEffects`] implementation says, and a kept value gains the
//! hypothesis of that evidence ([`Preservation::hypotheses`]). The union over
//! every point of the solution is [`Solution::hypotheses`].
//!
//! A call that may not return adds no hypothesis to values, since a value at
//! a point holds for the executions that reach it. It marks the points that
//! are reached only if such a call returns ([`State::needs_return`]), and a
//! claim that such a point is reached depends on [`Hypothesis::Returns`]
//! ([`StateView::reach_hypotheses`]).
//!
//! # Quotas
//!
//! The work of the analysis (transfer steps, join comparisons, ordering and
//! checks) of both phases is charged before it is done, to the session work
//! of the CFG budget and to one ceiling of the flow, `72 * instructions +
//! 4096` units ([`work_ceiling`]). The entry states, the final stack
//! pointers, the positions and the sets must fit `96 * instructions + 4096`
//! bytes ([`memory_ceiling`]), and every temporary byte is reserved before it
//! is allocated. Either ceiling gives `Incomplete(Cfg(CfgResource::Dataflow))`.

mod census;
mod defs;
mod domain;
mod effects;
pub(crate) mod frame;
mod hypotheses;
mod left;
pub(crate) mod may;
mod places;
pub(crate) mod points;
mod records;
mod shown;
mod solve;
mod state;
mod strays;
mod transfer;

#[cfg(test)]
mod tests;

pub use census::Census;

pub use defs::{
    Arguments, DEFINITION_WORK_PER_FLOW, DEFINITION_WORK_PER_INSTRUCTION, DEFINITIONS, DefSite,
    DefSites, DefinitionStats, Definitions, Origin, PlaceBy, Reached, ReachedValue, Reaching,
    Reader, TableSource, Unfollowed, Written, WrittenValue, definition_ceiling,
};
pub(crate) use defs::{
    Asked, Closing, Defined, DefinitionBuffers, FirstDwords, Listing, Past, Positions, Wants,
    most_loads,
};
#[cfg(test)]
pub(crate) use defs::{LISTED_FRAME, LOST_AS_LOADS, REACHED_WORK};
pub use domain::{
    EAX, EBP, EBX, ECX, EDI, EDX, ESI, ESP, GPRS, Gpr, Kind, OriginKind, Part, SET_ATOMS, SetId,
    Sets, VALUE_HEIGHT, Value,
};
pub use effects::{
    CallEffects, CallFlow, CallSummary, ClassTables, ConservativeEffects, GivesBack, Preservation,
    StackDelta,
};
pub use hypotheses::{Hypothesis, HypothesisSet};
pub use left::{Left, MOST_LEFT, Put, Received, Write};
use may::Changed;
pub(crate) use may::{MayLeave, MayWrite, Writes};
pub use solve::{Counts, PhaseCounts, STATE_HEIGHT, StackCheck, VisitOrder, state_height};
pub use state::{MAX_KEYS, State, StateView};

use crate::abi::ConstructorFrame;
use crate::cfg::{
    BLOCK_FINALLY_RETURN, CallRef, CfgBudget, CfgError, CfgResource, CfgSessionHandle,
    EDGE_EXC_HANDLER, FaultSite, Flow, FlowKey, FlowStatus, PartialReason, RedecodeKind, Visit,
    WorkKind, search_work, sort_work,
};
use crate::claim::{self, FlowDoubt, Weakness};
use crate::locate::Exhaustion;
use crate::program::{ProgramSet, Supposition};
use crate::x86::{Instruction, OperandKind};
use crate::{PeView, Rva, Va};
use domain::Arena;
#[cfg(test)]
pub(crate) use domain::with_test_sets;
pub(crate) use shown::Known;
pub(crate) use solve::Program;
#[cfg(test)]
pub(crate) use solve::STEP_WORK;
#[cfg(test)]
pub(crate) use solve::xorshift;
pub(crate) use solve::{Pointed, Through};
/// Work that the replays for the points charged for the positions so far in this thread.
#[cfg(test)]
pub(crate) fn replayed() -> u64 {
    solve::REPLAYED.with(std::cell::Cell::get)
}
use solve::{Block, Meter, Succ};
use transfer::{Cx, NO_SUMMARY, Op, Src, View};

/// Work units of the flow ceiling per instruction, and once per flow. The steps on the stack
/// positions pay each search, copy, shift and rebuild of the list, proportional to the
/// positions. With 72, the least of the measured values that does it, at most 0.1% of the
/// flows that would be exact pass the ceilings. It bounds one flow only, and every unit is
/// still charged to the session before it runs.
pub const WORK_PER_INSTRUCTION: u64 = 72;
pub const WORK_PER_FLOW: u64 = 4096;
/// State bytes of the flow ceiling per instruction, and once per flow.
pub const STATE_BYTES_PER_INSTRUCTION: u64 = 96;
pub const STATE_BYTES_PER_FLOW: u64 = 4096;
/// Work of reading one unresolved reference for the verdict of the flow,
/// of building one block or asking the effect of one call.
const SETUP_WORK: u64 = 1;

/// Ceiling of the dataflow work of a flow with `instructions` instructions.
pub fn work_ceiling(instructions: u64) -> u64 {
    instructions
        .saturating_mul(WORK_PER_INSTRUCTION)
        .saturating_add(WORK_PER_FLOW)
}

/// Ceiling of the state bytes of a flow with `instructions` instructions.
pub fn memory_ceiling(instructions: u64) -> u64 {
    instructions
        .saturating_mul(STATE_BYTES_PER_INSTRUCTION)
        .saturating_add(STATE_BYTES_PER_FLOW)
}

/// Why the result of a flow is not exact.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DegradeCause {
    /// The flow is weak under the rule of every claim.
    Flow(Weakness),
    /// The flow was built without exception frames or without jump tables.
    Profile,
    /// The flow links or unlinks an exception frame it does not hold, so a
    /// handler may run on a path without a modeled edge.
    FrameOrphans,
    /// A routine that the function calls returns with an exception frame that
    /// it links, or no flow shows that it does not, so the handler of that
    /// frame may come back into the function. Or the dataflow refuses that
    /// routine for one of the four causes below.
    FrameLinkedByCall,
    /// The flow holds a trap, whose successor is not modeled.
    Traps,
    /// The flow holds a jump or a return to another code segment, whose code
    /// may come back to it.
    FarBranch,
    /// A return or a join of the final states has two different known stack
    /// pointers.
    StackConflict,
    /// A return finds a known address that is not the one that the function
    /// received, so it does not go on after the call, or a routine that the
    /// function calls receives an address below its stack pointer and may
    /// change where it returns.
    ReturnsElsewhere,
    /// The function puts the address that it returns to out of its stack, or calls a routine that
    /// does, so other code may go there again.
    ReturnKept,
    /// The function makes an address of its frame by a calculation that is no sum, or takes one
    /// back from a variable, so its writes may reach any place of its stack.
    FrameLost,
    /// The function calls a routine by an address that it put in a register, and that routine was
    /// not read. The dataflow itself tells it apart ([`Whole::calls_known`]), since what the
    /// registers have at that call is still known.
    CalledByRegister,
    /// The function writes another handler over the one of an exception record that it linked, so a
    /// handler runs without an edge. The address of the write rests on these hypotheses.
    HandlerReplaced(HypothesisSet),
}

/// What the flow alone allows the dataflow to state.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FlowEvidence {
    Exact,
    Degraded(DegradeCause),
    Incomplete(Exhaustion),
}

/// The evidence of `flow` for the dataflow, before any analysis.
pub fn flow_evidence(flow: &Flow) -> FlowEvidence {
    if let Some(cause) = claim::budget_cause(flow.status, flow.overlap_resolution) {
        return FlowEvidence::Incomplete(cause);
    }
    match claim::flow_doubt(flow) {
        Some(FlowDoubt::Budget(resource)) => {
            return FlowEvidence::Incomplete(Exhaustion::Cfg(resource));
        }
        Some(FlowDoubt::Weak(weakness)) => {
            return FlowEvidence::Degraded(DegradeCause::Flow(weakness));
        }
        None => {}
    }
    let options = flow.key.options;
    if !options.include_exceptions || !options.include_jump_tables {
        FlowEvidence::Degraded(DegradeCause::Profile)
    } else if flow.metrics.frame_orphans > 0 {
        FlowEvidence::Degraded(DegradeCause::FrameOrphans)
    } else if flow.metrics.traps > 0 {
        FlowEvidence::Degraded(DegradeCause::Traps)
    } else if flow.leaves_the_segment() {
        FlowEvidence::Degraded(DegradeCause::FarBranch)
    } else {
        FlowEvidence::Exact
    }
}

/// [`flow_evidence`], where the jumps to code out of the flow and the writes by `fs` of no frame of it
/// are no doubt. It says nothing of that code nor of a handler, so it is only for what the flow does
/// before the jumps and its returns.
pub(crate) fn evidence_before_jumps(flow: &Flow) -> FlowEvidence {
    let evidence = flow_evidence(flow);
    let FlowEvidence::Degraded(DegradeCause::Flow(_) | DegradeCause::FrameOrphans) = evidence
    else {
        return evidence;
    };
    // The status keeps the first cause only, and each reference has its own.
    let followed = matches!(
        flow.status,
        FlowStatus::Complete
            | FlowStatus::Partial(
                PartialReason::UnresolvedTarget | PartialReason::Resource(CfgResource::Span)
            )
    );
    let is_call = |site: &u32| {
        flow.calls
            .binary_search_by_key(site, |call| call.site_rva)
            .is_ok()
    };
    let mut others = flow.unresolved.iter().filter(|edge| !edge.is_jump_out());
    let metrics = &flow.metrics;
    if followed && metrics.traps == 0 && others.all(|edge| is_call(&edge.site_rva)) {
        FlowEvidence::Exact
    } else {
        evidence
    }
}

/// [`flow_evidence`], where the orphan of the constructor of `frame` is no
/// doubt.
pub(crate) fn evidence_with(flow: &Flow, frame: Option<ConstructorFrame>) -> FlowEvidence {
    match flow_evidence(flow) {
        FlowEvidence::Degraded(DegradeCause::FrameOrphans)
            if frame.is_some_and(|frame| frame.call_in(flow).is_some()) =>
        {
            FlowEvidence::Exact
        }
        evidence => evidence,
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct DataflowOptions {
    /// Analyse a degraded flow too, for a diagnostic.
    pub diagnostics: bool,
    pub order: VisitOrder,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct DataflowMetrics {
    pub instructions: u64,
    pub blocks: u64,
    pub edges: u64,
    /// Counts of phase 2, the fixed point with the stack positions. A flow
    /// without positions does not run it and has the counts of phase 1.
    pub counts: Counts,
    /// Phase 1, the positions and the sets.
    pub phases: PhaseCounts,
    pub stack: StackCheck,
    /// Dataflow work charged, which is also the work done, without `record_work`.
    pub work: u64,
    /// Work of the search of what the code shows, which has a ceiling of its own.
    pub record_work: u64,
    /// Re-decode work of the micro-operations.
    pub decode_work: u64,
    /// Bytes of the entry states and final stack pointers, and the most that
    /// the positions and the sets held.
    pub state_bytes: u64,
    /// Temporary bytes reserved for the whole analysis.
    pub temp_bytes: u64,
    pub unreached_blocks: u64,
    /// Reached blocks whose entry is reached only if a call that may not
    /// return returns.
    pub needs_return_blocks: u64,
}

/// The fixed point of one flow. Its memory stays charged to the session as
/// retained memory until it is dropped. A solution of a degraded flow is a
/// diagnostic, which `is_exact` and every view it gives tell apart.
pub struct Solution {
    key: FlowKey,
    exact: bool,
    /// Whether the call that links the frame of a class constructor gives it its
    /// object, as [`Origin::Created`] says.
    makes_self: bool,
    program: ProgramSet,
    states: Vec<State>,
    summaries: Vec<CallSummary>,
    /// What the routines called may write, by [`CallSummary::may`].
    writes: Vec<MayWrite>,
    /// The parts of the frame that the calls may change by `writes`, once for each call.
    changed: u32,
    /// Whether some callee leaves values in what it received ([`Left`]).
    leaves: bool,
    /// [`solve::Fixpoint::given`].
    given: Vec<Pointed>,
    changes: solve::Changes,
    /// What the function writes from the addresses that it receives.
    through: Through,
    /// The registers with an address of the frame that the values do not have, by the operation.
    shown: Vec<Known>,
    /// [`Solved::unframed`].
    unframed: bool,
    keys: Vec<i32>,
    sets: Sets,
    hypotheses: HypothesisSet,
    metrics: DataflowMetrics,
    retained: u64,
    session: Option<CfgSessionHandle>,
}

impl std::fmt::Debug for Solution {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Solution")
            .field("key", &self.key)
            .field("exact", &self.exact)
            .field("program", &self.program)
            .field("hypotheses", &self.hypotheses)
            .field("metrics", &self.metrics)
            .finish_non_exhaustive()
    }
}

impl Drop for Solution {
    /// The vectors are destroyed before their bytes are released.
    fn drop(&mut self) {
        drop(std::mem::take(&mut self.states));
        drop(std::mem::take(&mut self.summaries));
        drop(std::mem::take(&mut self.writes));
        drop(std::mem::take(&mut self.given));
        drop(std::mem::take(&mut self.changes));
        drop(std::mem::take(&mut self.shown));
        drop(std::mem::take(&mut self.keys));
        drop(std::mem::take(&mut self.sets));
        if let Some(session) = self.session.take() {
            session.release_retained(self.retained, FaultSite::DataflowDropped);
        }
    }
}

/// Why [`Solution::state_before`] has no state.
#[derive(Debug)]
pub enum PointError {
    /// The flow is not the one the solution was computed for.
    OtherFlow,
    /// No instruction of the flow starts at the address.
    NotInstruction,
    Exhausted(Exhaustion),
    Cfg(CfgError),
}

/// What a function does that the values at its points do not say.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct Whole {
    /// The lowest RVA of an instruction that writes at a known address inside one of the tables of
    /// the effects ([`CallEffects::tables`]).
    pub over_table: Option<u32>,
    /// It calls by a register that has a known address, and nobody read that routine.
    pub calls_known: bool,
}

impl Solution {
    pub fn key(&self) -> FlowKey {
        self.key
    }

    /// Bytes of the solution charged as retained memory of the session.
    pub fn retained_bytes(&self) -> u64 {
        self.retained
    }

    pub(crate) fn session_id(&self) -> Option<u64> {
        self.session.as_ref().map(CfgSessionHandle::session_id)
    }

    /// Whether the solution comes from an `Exact` result, so its values are
    /// facts. A diagnostic of a degraded flow is not.
    pub fn is_exact(&self) -> bool {
        self.exact
    }

    /// What everything that the solution says supposes about the program,
    /// [`Supposition::ConstructorFrame`] for a constructor analysed with its
    /// frame.
    pub fn program(&self) -> ProgramSet {
        self.program
    }

    /// Union of the hypotheses of the values at every point of the solution,
    /// before and after each instruction of each reached block. The reach
    /// hypothesis `Returns` is not among them.
    pub fn hypotheses(&self) -> HypothesisSet {
        self.hypotheses
    }

    /// What the function does that no value of it says.
    pub(crate) fn whole(&self) -> Whole {
        let stack = &self.metrics.stack;
        Whole {
            over_table: stack.over_table,
            calls_known: stack.strays.calls_known(),
        }
    }

    pub fn metrics(&self) -> &DataflowMetrics {
        &self.metrics
    }

    /// The stack positions of the flow, offsets from the entry ESP.
    pub fn keys(&self) -> &[i32] {
        &self.keys
    }

    /// The sets that the values of the solution name.
    pub fn sets(&self) -> &Sets {
        &self.sets
    }

    pub(crate) fn summaries(&self) -> &[CallSummary] {
        &self.summaries
    }

    /// The summary of the call at `index` of `Flow::calls`, the effect that
    /// the analysis applied there.
    pub(crate) fn summary(&self, index: usize) -> Option<&CallSummary> {
        self.summaries.get(index)
    }

    /// The arguments whose address the callee of the call at `site` of `flow` receives.
    pub(crate) fn given_at(&self, flow: &Flow, site: u32) -> Pointed {
        let call = flow.calls.binary_search_by_key(&site, |call| call.site_rva);
        call.map_or(Pointed::default(), |at| self.given[at])
    }

    /// The entry states, in the order of `Flow::blocks`, for the tests. A
    /// consumer reads an entry through `entry_view`, which tells whether it
    /// is a fact.
    #[cfg(test)]
    pub(crate) fn entry_states(&self) -> &[State] {
        &self.states
    }

    /// The registers at the entry of the block at `index` of `Flow::blocks`,
    /// with the reach mark and whether they are facts. `None` past the last
    /// block.
    pub fn entry_view(&self, index: usize) -> Option<StateView> {
        self.states.get(index).map(|state| StateView {
            state: state.clone(),
            exact: self.exact,
        })
    }

    /// The registers before the instruction at `va`. The block is decoded
    /// again and its operations up to `va` replayed from its entry state.
    /// The decoding is charged as a semantic re-decode and the steps as
    /// dataflow work of the session, both before they run.
    pub fn state_before(
        &self,
        budget: &mut CfgBudget<'_>,
        image: &PeView<'_>,
        flow: &Flow,
        va: Va,
    ) -> Result<StateView, PointError> {
        if flow.key != self.key || flow.blocks.len() != self.states.len() {
            return Err(PointError::OtherFlow);
        }
        let rva = image.va_to_rva(va).ok_or(PointError::NotInstruction)?;
        let at = flow
            .block_starts()
            .partition_point(|&start| start <= rva.0)
            .checked_sub(1)
            .ok_or(PointError::NotInstruction)?;
        let block = flow.blocks[at];
        if rva.0 >= block.start_rva + u32::from(block.len) {
            return Err(PointError::NotInstruction);
        }
        let bytes = u64::from(block.instruction_count)
            * (size_of::<Op>() + size_of::<u32>()) as u64
            + (self.keys.len() * size_of::<(u8, Value)>()) as u64;
        budget
            .reserve_temp(bytes)
            .map_err(|stop| PointError::Exhausted(Exhaustion::Cfg(stop.resource())))?;
        let mut ops = Vec::with_capacity(usize::from(block.instruction_count));
        let mut found = false;
        let base = image.image_base().0;
        let walk = budget.visit_block(image, flow, &block, RedecodeKind::Semantic, |instruction| {
            if instruction.address == va {
                found = true;
                return Visit::Stop;
            }
            ops.push((
                transfer::lower(instruction, || {
                    summary_index(flow, base, instruction.address)
                }),
                site_of(base, instruction.address),
            ));
            Visit::Continue
        });
        let view = match walk {
            Err(CfgError::Exhausted(resource)) => {
                Err(PointError::Exhausted(Exhaustion::Cfg(resource)))
            }
            Err(error) => Err(PointError::Cfg(error)),
            Ok(_) if !found => Err(PointError::NotInstruction),
            Ok(_) => budget
                .charge_work(ops.len() as u64 * solve::STEP_WORK, WorkKind::Dataflow)
                .map_err(|stop| PointError::Exhausted(Exhaustion::Cfg(stop.resource())))
                .and_then(|()| {
                    let mut pay = |units| solve::charge_replay(budget, units);
                    let mut cx = Cx {
                        summaries: &self.summaries,
                        writes: &self.writes,
                        changed: 0,
                        keys: &self.keys,
                        changes: &self.changes,
                        arena: Arena::Reading(&self.sets),
                        pay: &mut pay,
                        ranks: None,
                    };
                    let mut replay = || {
                        let mut state = transfer::start(&self.states[at], &mut cx)?;
                        if state.reached() {
                            for (op, site) in &ops {
                                transfer::apply(&mut state, op, *site, &mut cx)?;
                            }
                        }
                        Ok(state)
                    };
                    replay()
                        .map_err(PointError::Exhausted)
                        .map(|state| StateView {
                            state,
                            exact: self.exact,
                        })
                }),
        };
        drop(ops);
        budget.release_temp(bytes, FaultSite::DataflowTemp);
        view
    }
}

/// The result of the dataflow of one flow.
#[derive(Debug)]
pub enum DataflowResult {
    /// The flow is exact and the final states have no stack conflict.
    Exact(Solution),
    /// The flow is weak or the final states conflict. The solution is a
    /// diagnostic, present only when asked for.
    Degraded {
        cause: DegradeCause,
        diagnostic: Option<Solution>,
    },
    /// A quota stopped the flow or the analysis. There is no state.
    Incomplete(Exhaustion),
}

impl DataflowResult {
    /// The solution that a consumer may state facts from.
    pub fn facts(&self) -> Option<&Solution> {
        match self {
            DataflowResult::Exact(solution) => Some(solution),
            _ => None,
        }
    }

    /// Any solution, exact or diagnostic.
    pub fn solution(&self) -> Option<&Solution> {
        match self {
            DataflowResult::Exact(solution) => Some(solution),
            DataflowResult::Degraded { diagnostic, .. } => diagnostic.as_ref(),
            DataflowResult::Incomplete(_) => None,
        }
    }
}

/// Charges the session and the ceiling of one flow.
struct FlowMeter<'b, 'p> {
    budget: &'b mut CfgBudget<'p>,
    ceiling: u64,
    spent: u64,
    /// Bytes that the positions and the sets of one fixed point may hold.
    memory: u64,
}

impl Meter for FlowMeter<'_, '_> {
    fn charge(&mut self, units: u64) -> Result<(), Exhaustion> {
        if units > self.ceiling - self.spent {
            return Err(Exhaustion::Cfg(CfgResource::Dataflow));
        }
        self.budget
            .charge_work(units, WorkKind::Dataflow)
            .map_err(|stop| Exhaustion::Cfg(stop.resource()))?;
        self.spent += units;
        Ok(())
    }

    fn memory(&self) -> u64 {
        self.memory
    }

    fn hold(&mut self, bytes: u64) -> Result<(), Exhaustion> {
        if bytes > self.memory {
            return Err(Exhaustion::Cfg(CfgResource::Dataflow));
        }
        Ok(())
    }
}

/// The part `part` of `value`, zero-extended, with the hypotheses of the
/// value, as a read of that part of a register gives it.
pub(crate) fn read_part(value: Value, part: Part, sets: &Sets) -> Value {
    Value::new(
        domain::read_part(domain::flat(value, sets), part),
        value.hypotheses(),
    )
}

/// RVA of the instruction at `address`.
fn site_of(base: u64, address: Va) -> u32 {
    address.0.saturating_sub(base) as u32
}

enum Stop {
    Exhausted(Exhaustion),
    Error(CfgError),
}

impl From<Exhaustion> for Stop {
    fn from(exhaustion: Exhaustion) -> Self {
        Stop::Exhausted(exhaustion)
    }
}

fn summary_index(flow: &Flow, base: u64, address: Va) -> u32 {
    let Some(site) = address
        .0
        .checked_sub(base)
        .and_then(|rva| u32::try_from(rva).ok())
    else {
        return NO_SUMMARY;
    };
    flow.calls
        .binary_search_by_key(&site, |call| call.site_rva)
        .ok()
        .and_then(|index| u32::try_from(index).ok())
        .unwrap_or(NO_SUMMARY)
}

/// An index of the program, which the limits of the flow keep within `u32`.
fn index(len: usize) -> Result<u32, Stop> {
    u32::try_from(len).map_err(|_| Stop::Error(CfgError::Internal("dataflow index above u32")))
}

/// Temporary bytes of the analysis of `flow`, an upper bound reserved
/// before anything is allocated.
fn temp_bytes(flow: &Flow, instructions: u64) -> u64 {
    program_bytes(flow, instructions)
        .saturating_add(memory_ceiling(instructions))
        .saturating_add(solve::solver_bytes(flow.blocks.len() as u64))
}

/// Bytes of the program of `flow`.
fn program_bytes(flow: &Flow, instructions: u64) -> u64 {
    let blocks = flow.blocks.len() as u64;
    let edges = flow.edges.len() as u64;
    let calls = flow.calls.len() as u64;
    instructions
        .saturating_mul((size_of::<Op>() + size_of::<u32>()) as u64)
        .saturating_add(blocks.saturating_mul(size_of::<Block>() as u64))
        .saturating_add(edges.saturating_mul(size_of::<Succ>() as u64))
        .saturating_add(calls.saturating_mul(
            (size_of::<CallSummary>() + size_of::<solve::Pointed>() + size_of::<Gpr>()) as u64,
        ))
}

/// What the building of the program of `flow` is charged besides the decoding.
fn setup_work(flow: &Flow) -> u64 {
    let jumps = flow.unresolved.iter().filter(|edge| edge.is_jump_out());
    let searches = (flow.edges.len() + jumps.count()) as u64;
    SETUP_WORK * (flow.blocks.len() + flow.calls.len()) as u64
        + searches.saturating_mul(search_work(flow.blocks.len()))
}

/// The part of `all` that `summaries` need, each list once, where they find it from now on. Its bytes
/// are added to `temp` with the ones of what a call may change in the frame.
fn lists(
    meter: &mut FlowMeter<'_, '_>,
    summaries: &mut [CallSummary],
    all: &[MayWrite],
    temp: &mut u64,
) -> Result<Vec<MayWrite>, Stop> {
    let count = summaries.iter().filter(|one| one.may.count != 0).count();
    if count == 0 {
        return Ok(Vec::new());
    }
    meter.charge(2 * sort_work(count))?;
    let mut hold = |meter: &mut FlowMeter<'_, '_>, bytes: usize| {
        let held = meter.budget.reserve_temp(bytes as u64);
        held.map_err(|stop| Exhaustion::Cfg(stop.resource()))?;
        *temp += bytes as u64;
        Ok::<_, Exhaustion>(())
    };
    hold(meter, count * size_of::<(MayLeave, u32)>())?;
    let mut lists: Vec<(MayLeave, u32)> = Vec::with_capacity(count);
    let own = summaries.iter().filter(|one| one.may.count != 0);
    lists.extend(own.map(|one| (one.may, 0)));
    lists.sort_unstable();
    lists.dedup();
    let mut total = 0;
    for (list, first) in &mut lists {
        *first = total;
        total += list.count;
    }
    // Each list is copied once, and read once for each call ([`FirstDwords::note`]). A long one says
    // nothing of how large the flow is.
    let read: u64 = summaries.iter().map(|one| u64::from(one.may.count)).sum();
    let work = u64::from(total) + read;
    let paid = meter.budget.charge_work(work, WorkKind::Dataflow);
    paid.map_err(|stop| Exhaustion::Cfg(stop.resource()))?;
    hold(
        meter,
        total as usize * size_of::<MayWrite>() + changed_bytes(summaries),
    )?;
    let mut out = Vec::with_capacity(total as usize);
    for (list, _) in &lists {
        out.extend_from_slice(list.of(all));
    }
    for one in summaries.iter_mut().filter(|one| one.may.count != 0) {
        if let Ok(at) = lists.binary_search_by_key(&one.may, |&(list, _)| list) {
            one.may.first = lists[at].1;
        }
    }
    Ok(out)
}

/// Bytes of the most that one call of `summaries` may change in the frame, which each replay of it
/// holds.
fn changed_bytes(summaries: &[CallSummary]) -> usize {
    let most = summaries.iter().map(|one| one.may.count).max().unwrap_or(0);
    2 * most as usize * size_of::<Changed>()
}

/// Decodes the blocks of `flow` into a program, charging the decoding as a
/// semantic re-decode and the setup to `meter`. The bytes that depend on the calls are added to
/// `temp`.
fn program(
    meter: &mut FlowMeter<'_, '_>,
    image: &PeView<'_>,
    flow: &Flow,
    effects: &dyn CallEffects,
    instructions: u64,
    observer: &mut dyn Observe,
    temp: &mut u64,
) -> Result<Program, Stop> {
    meter.charge(setup_work(flow))?;
    let mut program = Program {
        blocks: Vec::with_capacity(flow.blocks.len()),
        ops: Vec::with_capacity(instructions as usize),
        sites: Vec::with_capacity(instructions as usize),
        succs: Vec::with_capacity(flow.edges.len()),
        entry: 0,
        summaries: Vec::with_capacity(flow.calls.len()),
        writes: Vec::new(),
        first_dwords: FirstDwords::default(),
        changes: solve::Changes::new(),
        by: vec![transfer::NO_REG; flow.calls.len()],
        tables: effects.tables(),
    };
    program
        .summaries
        .extend(flow.calls.iter().map(|call| effects.effect(call).at(call)));
    program.writes = lists(meter, &mut program.summaries, effects.writes(), temp)?;
    let base = image.image_base().0;
    let starts = flow.block_starts();
    for (at, block) in flow.blocks.iter().enumerate() {
        let first_op = index(program.ops.len())?;
        let ops = &mut program.ops;
        let first_dwords = &mut program.first_dwords;
        let (sites, summaries) = (&mut program.sites, &program.summaries);
        let writes = &program.writes;
        first_dwords.enter();
        let by = &mut program.by;
        let walk =
            meter
                .budget
                .visit_block(image, flow, block, RedecodeKind::Semantic, |instruction| {
                    observer.instruction(at, instruction);
                    let op = transfer::lower(instruction, || {
                        summary_index(flow, base, instruction.address)
                    });
                    first_dwords.note(ops.len() as u32, &op, summaries, writes);
                    first_dwords.note_test(ops.len() as u32, &op, instruction);
                    if let Op::Call { summary } = op
                        && let Some(by) = by.get_mut(summary as usize)
                    {
                        *by = called_by(instruction);
                    }
                    ops.push(op);
                    sites.push(site_of(base, instruction.address));
                    Visit::Continue
                });
        match walk {
            Ok(_) => {}
            Err(CfgError::Exhausted(resource)) => {
                return Err(Stop::Exhausted(Exhaustion::Cfg(resource)));
            }
            Err(error) => return Err(Stop::Error(error)),
        }
        let first_succ = index(program.succs.len())?;
        let first = block.edge_first as usize;
        let mut saves_ebp = None;
        for edge in &flow.edges[first..first + usize::from(block.edge_count)] {
            let target = starts
                .binary_search(&edge.target_rva)
                .map_err(|_| Stop::Error(CfgError::Internal("edge to no block start")))?;
            let exceptional = edge.kind == EDGE_EXC_HANDLER;
            if exceptional && saves_ebp.is_none() {
                saves_ebp = Some(handler_ebp(flow, effects, &program, first_op));
            }
            program.succs.push(Succ {
                target: index(target)?,
                exceptional,
            });
        }
        let op_count = index(program.ops.len())? - first_op;
        let return_pop = match program.ops.last() {
            Some(Op::Ret { pop }) if op_count > 0 && block.flags & BLOCK_FINALLY_RETURN == 0 => {
                Some(*pop)
            }
            _ => None,
        };
        program.blocks.push(Block {
            first_op,
            ops: op_count,
            first_succ,
            succs: index(program.succs.len())? - first_succ,
            return_pop,
            jumps_out: false,
            is_finally_end: block.flags & BLOCK_FINALLY_RETURN != 0,
            saves_ebp: saves_ebp.flatten(),
        });
    }
    for edge in flow.unresolved.iter().filter(|edge| edge.is_jump_out()) {
        let after = starts.partition_point(|&start| start <= edge.site_rva);
        if let Some(block) = after
            .checked_sub(1)
            .and_then(|at| program.blocks.get_mut(at))
        {
            block.jumps_out = true;
        }
    }
    let entry = image
        .va_to_rva(flow.key.start)
        .and_then(|Rva(rva)| starts.binary_search(&rva).ok())
        .ok_or(Stop::Error(CfgError::Internal(
            "flow entry is no block start",
        )))?;
    program.entry = index(entry)?;
    Ok(program)
}

/// The operation of the block from `first_op`, the last one lowered, that
/// pushes the frame pointer of the exception frame that the block opens, when
/// `effects` has the evidence of `EbpHandler` for the routine of its stub.
/// The block ends as it links the frame, so its handler edges are all of that
/// frame, and a handler of more than one frame joins what each of them saved.
fn handler_ebp(
    flow: &Flow,
    effects: &dyn CallEffects,
    program: &Program,
    first_op: u32,
) -> Option<u32> {
    let sites = &program.sites[first_op as usize..];
    let (&start, &link) = (sites.first()?, sites.last()?);
    let frames = &flow.exception_frames;
    let after = frames.partition_point(|frame| frame.open_rva <= link);
    let frame = frames[..after]
        .last()
        .filter(|frame| frame.open_rva >= start)?;
    if !effects.handler_ebp(flow, frame) {
        return None;
    }
    let first = first_op as usize;
    program.sites[first..]
        .iter()
        .zip(&program.ops[first..])
        .position(|(&site, op)| {
            site == frame.open_rva
                && *op
                    == Op::Push {
                        delta: -4,
                        src: Some(Src::Reg(View {
                            reg: EBP,
                            part: Part::Full,
                        })),
                    }
        })
        .and_then(|at| u32::try_from(at).ok())
}

/// Analyses `flow`. `effects` gives the effect of each call. Errors other
/// than quotas are inconsistencies between the flow and the image.
pub fn analyse(
    budget: &mut CfgBudget<'_>,
    image: &PeView<'_>,
    flow: &Flow,
    effects: &dyn CallEffects,
    options: DataflowOptions,
) -> Result<DataflowResult, CfgError> {
    analyse_with(
        budget,
        image,
        flow,
        None,
        effects,
        options,
        &mut Unobserved,
        |_, _, _, _| (),
    )
    .map(|(result, _)| result)
}

/// [`analyse`] and the [`Census`] of an exact solution, for the probes. The
/// census is `None` for a result without facts or when the session has no
/// room for its temporary memory.
pub fn analyse_census(
    budget: &mut CfgBudget<'_>,
    image: &PeView<'_>,
    flow: &Flow,
    effects: &dyn CallEffects,
    options: DataflowOptions,
) -> Result<(DataflowResult, Option<Census>), CfgError> {
    analyse_with(
        budget,
        image,
        flow,
        None,
        effects,
        options,
        &mut Unobserved,
        |budget, program, solution, _| census::census(budget, program, solution),
    )
    .map(|(result, census)| (result, census.flatten()))
}

/// What the dataflow of a body shows about ESP, EBX, ESI, EDI and EBP at
/// its normal returns, every call of the body under the effects of [`kept_at_returns`].
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct KeptAtReturns {
    /// Normal returns that some path reaches.
    pub reached: u32,
    /// EBX, ESI, EDI and EBP in that order. The hypotheses under which every
    /// reached normal return holds the entry value of the register, `None`
    /// when one may hold another.
    pub kept: [Option<HypothesisSet>; 4],
    /// The ones that some reached return has with another value ([`is_lost`]),
    /// bit `n` for the register `n` of `kept`.
    pub lost: u8,
    /// What every reached return leaves for certain, when it was asked.
    pub left: Left,
    /// The hypotheses under which every reached normal return finds its
    /// return address where the call left it, `None` when ESP may be
    /// elsewhere.
    pub stack: Option<HypothesisSet>,
    /// A return finds an address that is not the one of the caller, or the
    /// body does something else that may change what its caller has
    /// (`strays`), and the other fields say nothing.
    pub elsewhere: bool,
    /// What every reached return has in EAX, when it is what the function received there, under any
    /// hypothesis, or one number.
    pub gives_eax: GivesBack,
    /// Some instruction takes ESP from an EBP that is not shown to be an address of the stack of the
    /// call, when it was asked.
    pub switches: bool,
}

/// What to find of a body besides the registers that it keeps.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct Asks {
    /// [`KeptAtReturns::left`].
    pub leaves: bool,
    /// [`KeptAtReturns::switches`].
    pub switches: bool,
    /// Whether a value that the dataflow does not follow counts as `Received` in
    /// [`KeptAtReturns::gives_eax`]. In a constructor with its frame the object is one, since the ways
    /// with a new one and with a received one meet right after the call that makes it.
    pub constructs: bool,
}

/// What every return of `flow` has in EAX, as [`GivesBack`] says. The flow is one that is not exact
/// only for its jumps to other code, which are not returns, or for the frame of the constructor that
/// it is. The constructor gives `Unknown` unless a return shows something else than its object, and
/// then `Unshown`. The work is the one of [`kept_at_returns`].
pub(crate) fn given_at_returns(
    budget: &mut CfgBudget<'_>,
    image: &PeView<'_>,
    flow: &Flow,
    frame: Option<ConstructorFrame>,
) -> Result<Result<GivesBack, Exhaustion>, CfgError> {
    let judge = |flow: &Flow| match frame {
        Some(_) => evidence_with(flow, frame),
        None => evidence_before_jumps(flow),
    };
    match judge(flow) {
        FlowEvidence::Exact => {}
        FlowEvidence::Degraded(_) => return Ok(Ok(GivesBack::Unshown)),
        FlowEvidence::Incomplete(exhaustion) => return Ok(Err(exhaustion)),
    }
    let asks = Asks {
        constructs: frame.is_some(),
        ..Asks::default()
    };
    let (result, found) = analyse_under(
        judge,
        budget,
        image,
        flow,
        frame,
        &ConservativeEffects,
        DataflowOptions::default(),
        &mut Unobserved,
        |budget, program, solution, _| {
            if solution.whole().calls_known {
                return Ok(KeptAtReturns::ELSEWHERE);
            }
            returns_kept(
                budget,
                program,
                &solution.states,
                &solution.keys,
                &solution.sets,
                &solution.summaries,
                asks,
                &mut Writes::default(),
            )
        },
    )?;
    let gives = match (result, found) {
        (DataflowResult::Incomplete(exhaustion), _) => return Ok(Err(exhaustion)),
        (_, None) => GivesBack::Unknown,
        (_, Some(found)) => match found {
            Ok(found) => found.gives_eax,
            Err(exhaustion) => return Ok(Err(exhaustion)),
        },
    };
    Ok(Ok(match (frame, gives) {
        (Some(_), GivesBack::Received) => GivesBack::Unknown,
        (None, gives) if gives != GivesBack::Unknown => gives,
        _ => GivesBack::Unshown,
    }))
}

/// [`KeptAtReturns`] of `flow`, `None` when a return or a join of its paths
/// has two known stack pointers. The
/// calls of the body keep the callee-saved registers only under the
/// convention, and `removed` gives the bytes that the routine called by one takes out of the
/// stack, when its returns tell. No other fact depends on another
/// routine. The analysis is charged as [`analyse`] is, and the replay of
/// the blocks that return as dataflow work before it runs.
pub(crate) fn kept_at_returns(
    budget: &mut CfgBudget<'_>,
    image: &PeView<'_>,
    flow: &Flow,
    removed: &dyn Fn(&CallRef) -> Option<u16>,
    asks: Asks,
    list: &mut Writes,
) -> Result<Result<Option<KeptAtReturns>, Exhaustion>, CfgError> {
    let (result, replay) = analyse_under(
        evidence_before_jumps,
        budget,
        image,
        flow,
        None,
        &Removing(removed),
        DataflowOptions {
            diagnostics: false,
            order: VisitOrder::ReversePostorder,
        },
        &mut Unobserved,
        |budget, program, solution, _| {
            if solution.whole().calls_known {
                return Ok(KeptAtReturns::ELSEWHERE);
            }
            returns_kept(
                budget,
                program,
                &solution.states,
                &solution.keys,
                &solution.sets,
                &solution.summaries,
                asks,
                list,
            )
        },
    )?;
    Ok(match (result, replay) {
        (DataflowResult::Exact(_), Some(replay)) => replay.map(Some),
        (DataflowResult::Exact(_), None) => {
            return Err(CfgError::Internal("an exact result without its returns"));
        }
        (
            DataflowResult::Degraded {
                cause:
                    cause @ (DegradeCause::StackConflict
                    | DegradeCause::ReturnsElsewhere
                    | DegradeCause::ReturnKept
                    | DegradeCause::FrameLost
                    | DegradeCause::HandlerReplaced(_)),
                ..
            },
            _,
        ) => Ok(nothing_kept(cause)),
        (DataflowResult::Degraded { .. }, _) => {
            return Err(CfgError::Internal("a proof of a flow that is not exact"));
        }
        (DataflowResult::Incomplete(exhaustion), _) => Err(exhaustion),
    })
}

/// The conservative effect of every call, but for the bytes that it removes when they are known.
struct Removing<'r>(&'r dyn Fn(&CallRef) -> Option<u16>);

impl CallEffects for Removing<'_> {
    fn effect(&self, site: &CallRef) -> CallSummary {
        let Some(bytes) = (self.0)(site) else {
            return ConservativeEffects::SUMMARY;
        };
        CallSummary {
            stack: StackDelta::CalleePops(bytes),
            stack_hypotheses: HypothesisSet::of(Hypothesis::AbiAssumed),
            ..ConservativeEffects::SUMMARY
        }
    }
}

impl KeptAtReturns {
    /// Of a body that may change what its caller has.
    const ELSEWHERE: Self = Self {
        reached: 0,
        kept: [None; 4],
        lost: 0,
        left: Left::NOTHING,
        stack: None,
        elsewhere: true,
        gives_eax: GivesBack::Unknown,
        switches: false,
    };
}

/// [`kept_at_returns`] of the exact `flow` on `program`, which an exact
/// analysis of it decoded and solved as `solution`, so only the returns are replayed. `None` for a
/// flow with calls or with a handler that has the frame pointer of `EbpHandler`, which that
/// analysis solves with more than [`kept_at_returns`] supposes.
pub(crate) fn kept_in_program(
    budget: &mut CfgBudget<'_>,
    flow: &Flow,
    program: &Program,
    solution: &Solution,
    asks: Asks,
    list: &mut Writes,
) -> Option<Result<KeptAtReturns, Exhaustion>> {
    let handlers =
        solution.unframed || program.blocks.iter().any(|block| block.saves_ebp.is_some());
    (flow.calls.is_empty() && !handlers).then(|| {
        returns_kept(
            budget,
            program,
            &solution.states,
            &solution.keys,
            &solution.sets,
            &solution.summaries,
            asks,
            list,
        )
    })
}

/// [`kept_at_returns`] of a flow that `cause` refuses once it is solved.
fn nothing_kept(cause: DegradeCause) -> Option<KeptAtReturns> {
    let strays = matches!(
        cause,
        DegradeCause::ReturnsElsewhere | DegradeCause::ReturnKept | DegradeCause::FrameLost
    );
    strays.then_some(KeptAtReturns::ELSEWHERE)
}

/// The registers that every reached normal return of `program` gives back,
/// and the ones that one of them loses, from the entry states of its fixed point.
/// The replay of each block that returns is charged as dataflow work before it
/// runs.
#[allow(clippy::too_many_arguments)]
fn returns_kept(
    budget: &mut CfgBudget<'_>,
    program: &Program,
    states: &[State],
    keys: &[i32],
    sets: &Sets,
    summaries: &[CallSummary],
    asks: Asks,
    list: &mut Writes,
) -> Result<KeptAtReturns, Exhaustion> {
    let mut out = KeptAtReturns {
        reached: 0,
        kept: [Some(HypothesisSet::EMPTY); 4],
        lost: 0,
        left: Left::NOTHING,
        stack: Some(HypothesisSet::EMPTY),
        elsewhere: false,
        gives_eax: GivesBack::Unknown,
        switches: false,
    };
    for (at, block) in program.blocks.iter().enumerate() {
        let entry = &states[at];
        let Some(pop) = block.return_pop.filter(|_| entry.reached()) else {
            continue;
        };
        budget
            .charge_work(u64::from(block.ops) * solve::STEP_WORK, WorkKind::Dataflow)
            .map_err(|stop| Exhaustion::Cfg(stop.resource()))?;
        let mut pay = |units| solve::charge_budget(budget, units);
        let mut cx = Cx {
            summaries,
            writes: &[],
            changed: 0,
            keys,
            changes: &program.changes,
            arena: Arena::Reading(sets),
            pay: &mut pay,
            ranks: None,
        };
        let mut state = transfer::start(entry, &mut cx)?;
        let mut put = None;
        for (op, site) in program.ops(block).iter().zip(program.sites(block)) {
            if left::touches(op) {
                put = put_by(&state, op, put, sets);
            }
            transfer::apply(&mut state, op, *site, &mut cx)?;
        }
        // A routine called may write in its stack arguments, so what is read from the stack after a
        // call, which rests on both, may be something else.
        let is_told = |value: Value| !left::SHARED.is_subset(value.hypotheses());
        let gives = |value: Value| match value.kind() {
            Kind::Entry { reg: EAX, delta: 0 } if asks.constructs || is_told(value) => {
                GivesBack::Received
            }
            Kind::Byte | Kind::Top | Kind::TopF if asks.constructs => GivesBack::Received,
            Kind::Const(at) => match put {
                Some((place, table)) if place == at => GivesBack::Object(table),
                _ => GivesBack::Number(at),
            },
            _ => GivesBack::Unknown,
        };
        let eax = state.reg(EAX);
        let gives = match eax.kind() {
            Kind::Set(set) => {
                let atoms = sets.atoms(set).iter().map(|&atom| gives(atom));
                atoms.reduce(GivesBack::join).unwrap_or_default()
            }
            _ => gives(eax),
        };
        out.gives_eax = match out.reached {
            0 => gives,
            _ => out.gives_eax.join(gives),
        };
        out.reached += 1;
        // the return itself removes its address and `pop` bytes
        let esp = state.reg(ESP);
        let left = Kind::Entry {
            reg: ESP,
            delta: 4 + i32::from(pop),
        };
        out.stack = out
            .stack
            .filter(|_| esp.kind() == left)
            .map(|hypotheses| hypotheses.union(esp.hypotheses()));
        for (which, (kept, reg)) in out.kept.iter_mut().zip(KEPT).enumerate() {
            let value = state.reg(reg);
            let lost = is_lost(value, reg, sets);
            out.lost |= u8::from(lost) << which;
            *kept = match (*kept, value.kind()) {
                (
                    Some(hypotheses),
                    Kind::Entry {
                        reg: entry,
                        delta: 0,
                    },
                ) if entry == reg => Some(hypotheses.union(value.hypotheses())),
                _ => None,
            };
        }
    }
    let mut jumps = program.blocks.iter().zip(states);
    if asks.switches {
        out.switches = switches_stack(budget, program, states, keys, sets, summaries)?;
    }
    if asks.leaves
        && (out.reached != 0 || jumps.any(|(block, state)| block.jumps_out && state.reached()))
    {
        out.left = left::left(budget, program, states, keys, sets, summaries, list)?;
    }
    Ok(out)
}

/// The registers that a routine gives back by the convention.
const KEPT: [Gpr; 4] = [EBX, ESI, EDI, EBP];

/// Whether a return with `value` in `reg` does not give the register back, by what the code of the
/// body puts there. That is a number, what the body received elsewhere, what it loads from out of
/// its frame, the result of a routine that it calls or a calculation.
///
/// A value that rests on a hypothesis denies nothing, but for that result, which is of the routine
/// whatever it leaves. Nor does one that may be of the frame, which may be the saved one.
fn is_lost(value: Value, reg: Gpr, sets: &Sets) -> bool {
    let sure = value.hypotheses().is_empty();
    let one = |kind: Kind| match kind {
        Kind::Entry { reg: of, delta: 0 } if of == reg => false,
        Kind::Const(_) | Kind::Entry { .. } | Kind::Arg { .. } | Kind::Top | Kind::Bits { .. } => {
            sure
        }
        Kind::Origin {
            kind: OriginKind::CallResult,
            ..
        } => true,
        Kind::Origin { frame: false, .. } => sure,
        _ => false,
    };
    match value.kind() {
        // The atoms of a set are few enough for the weight of the return.
        Kind::Set(set) => sets.atoms(set).iter().any(|atom| one(atom.kind())),
        kind => one(kind),
    }
}

/// The last number that a block put in a dword at a fixed address, with the address first, after
/// `op`, which may write in memory. `before` is the one before it.
fn put_by(state: &State, op: &Op, before: Option<(u32, u32)>, sets: &Sets) -> Option<(u32, u32)> {
    let fixed = |value: Value| match value.kind() {
        Kind::Const(number) if value.hypotheses().is_empty() => Some(number),
        _ => None,
    };
    if let Op::Store { mem, src } = *op
        && mem.size == 4
        && let Some((Kind::Const(at), HypothesisSet::EMPTY)) = transfer::address(state, mem, sets)
    {
        let number = match src {
            Src::Imm(number) => Some(number),
            Src::Reg(view) if view.part == Part::Full => fixed(state.reg(view.reg)),
            _ => None,
        };
        return number.map(|number| (at, number));
    }
    let is_own = |mem| transfer::is_own(state, mem, sets);
    before.filter(|_| transfer::stored(op).is_some_and(is_own))
}

/// Whether `op` gives `to` the value of `from`, or a constant distance of it, for ESP and EBP.
fn takes_from(op: &Op, to: Gpr, from: Gpr) -> bool {
    match *op {
        Op::Leave => (to, from) == (ESP, EBP),
        Op::Move {
            dst,
            src: Src::Reg(src),
        } => (dst.reg, src.reg) == (to, from),
        Op::Lea {
            dst, base, index, ..
        } => (dst, base, index) == (to, from, transfer::NO_REG),
        _ => false,
    }
}

/// Whether some instruction of `program` takes ESP from an EBP that is not shown to be an address of
/// the stack of the call, as one that the body takes from the stack after a loop that moves ESP.
/// The replay of each block is charged as the ones of [`returns_kept`].
fn switches_stack(
    budget: &mut CfgBudget<'_>,
    program: &Program,
    states: &[State],
    keys: &[i32],
    sets: &Sets,
    summaries: &[CallSummary],
) -> Result<bool, Exhaustion> {
    for (block, entry) in program.blocks.iter().zip(states) {
        if !entry.reached() {
            continue;
        }
        budget
            .charge_work(u64::from(block.ops) * solve::STEP_WORK, WorkKind::Dataflow)
            .map_err(|stop| Exhaustion::Cfg(stop.resource()))?;
        let mut pay = |units| solve::charge_budget(budget, units);
        let mut cx = Cx {
            summaries,
            writes: &[],
            changed: 0,
            keys,
            changes: &program.changes,
            arena: Arena::Reading(sets),
            pay: &mut pay,
            ranks: None,
        };
        let mut state = transfer::start(entry, &mut cx)?;
        // EBP has what this block took from ESP, so it is of the same stack wherever that is
        let mut own = false;
        for (op, site) in program.ops(block).iter().zip(program.sites(block)) {
            transfer::apply(&mut state, op, *site, &mut cx)?;
            let known = match state.reg(ESP).kind() {
                Kind::Entry { reg: ESP, .. } => true,
                Kind::TopF => own,
                _ => false,
            };
            if takes_from(op, ESP, EBP) && !known {
                return Ok(true);
            }
            let kept = !matches!(op, Op::Call { .. }) && op.written() >> EBP & 1 == 0;
            own = takes_from(op, EBP, ESP) || own && kept;
        }
    }
    Ok(false)
}

/// Sees each instruction that the analysis decodes for its program, with the
/// index of its block in `Flow::blocks`, in the order of the blocks.
pub(crate) trait Observe {
    fn instruction(&mut self, block: usize, instruction: &Instruction);
}

pub(crate) struct Unobserved;

impl Observe for Unobserved {
    fn instruction(&mut self, _block: usize, _instruction: &Instruction) {}
}

/// [`analyse`], which also shows `observer` every instruction it decodes,
/// and calls `then` with the program, the solution of an exact result and
/// the observer, before the temporary memory of the program is released.
/// Nothing reads the program after it, so it may change it.
/// What `then` does it charges itself. The decoding and the work of the
/// analysis are the same as without them. A constructor is analysed with the
/// `frame` found in its flow, and its solution supposes what `frame` does.
#[allow(clippy::too_many_arguments)]
pub(crate) fn analyse_with<'p, O: Observe, R>(
    budget: &mut CfgBudget<'p>,
    image: &PeView<'_>,
    flow: &Flow,
    frame: Option<ConstructorFrame>,
    effects: &dyn CallEffects,
    options: DataflowOptions,
    observer: &mut O,
    then: impl FnOnce(&mut CfgBudget<'p>, &mut Program, &Solution, &mut O) -> R,
) -> Result<(DataflowResult, Option<R>), CfgError> {
    let judge = |flow: &Flow| evidence_with(flow, frame);
    analyse_under(
        judge, budget, image, flow, frame, effects, options, observer, then,
    )
}

/// [`analyse_with`], with what `judge` says of the flow.
#[allow(clippy::too_many_arguments)]
fn analyse_under<'p, O: Observe, R>(
    judge: impl FnOnce(&Flow) -> FlowEvidence,
    budget: &mut CfgBudget<'p>,
    image: &PeView<'_>,
    flow: &Flow,
    frame: Option<ConstructorFrame>,
    effects: &dyn CallEffects,
    options: DataflowOptions,
    observer: &mut O,
    then: impl FnOnce(&mut CfgBudget<'p>, &mut Program, &Solution, &mut O) -> R,
) -> Result<(DataflowResult, Option<R>), CfgError> {
    if flow.key.image_id != image.id() {
        return Err(CfgError::ImageMismatch);
    }
    let instructions: u64 = flow
        .blocks
        .iter()
        .map(|block| u64::from(block.instruction_count))
        .sum();
    let blocks = flow.blocks.len() as u64;
    let mut meter = FlowMeter {
        budget,
        ceiling: work_ceiling(instructions),
        spent: 0,
        memory: memory_ceiling(instructions).saturating_sub(solve::state_bytes(blocks)),
    };
    // The verdict reads every unresolved reference once.
    if let Err(exhaustion) = meter.charge(SETUP_WORK * (flow.unresolved.len() as u64 + 1)) {
        return Ok((DataflowResult::Incomplete(exhaustion), None));
    }
    let degraded = match judge(flow) {
        FlowEvidence::Incomplete(exhaustion) => {
            return Ok((DataflowResult::Incomplete(exhaustion), None));
        }
        FlowEvidence::Degraded(cause) if !options.diagnostics || flow.blocks.is_empty() => {
            return Ok((
                DataflowResult::Degraded {
                    cause,
                    diagnostic: None,
                },
                None,
            ));
        }
        FlowEvidence::Degraded(cause) => Some(cause),
        FlowEvidence::Exact if flow.blocks.is_empty() => {
            return Err(CfgError::Internal("an exact flow without blocks"));
        }
        FlowEvidence::Exact => None,
    };
    let state_bytes = solve::state_bytes(blocks);
    if state_bytes > memory_ceiling(instructions) {
        return Ok((
            DataflowResult::Incomplete(Exhaustion::Cfg(CfgResource::Dataflow)),
            None,
        ));
    }
    let mut temp = temp_bytes(flow, instructions);
    if let Err(stop) = meter.budget.reserve_temp(temp) {
        return Ok((
            DataflowResult::Incomplete(Exhaustion::Cfg(stop.resource())),
            None,
        ));
    }
    let redecode_before = meter.budget.redecode_work();
    let mut sets = Sets::default();
    let run = (|| -> Result<_, Stop> {
        let mut program = program(
            &mut meter,
            image,
            flow,
            effects,
            instructions,
            observer,
            &mut temp,
        )?;
        if let Some(call) = frame.and_then(|frame| frame.call_in(flow)) {
            // The frame stays in the stack, whatever `effects` says of the call.
            let summary = &mut program.summaries[call];
            summary.stack = StackDelta::LinksFrame;
            summary.stack_hypotheses = HypothesisSet::EMPTY;
        }
        let created = frame.and_then(|frame| frame.call_in(flow));
        let created = created.and_then(|call| {
            let site = flow.calls[call].site_rva;
            program.sites.binary_search(&site).ok().map(|at| at as u32)
        });
        let order = options.order;
        let solved = solve_whole(&mut meter, flow, &mut program, created, order, &mut sets)?;
        Ok((program, solved))
    })();
    let decode_work = meter.budget.redecode_work() - redecode_before;
    let (mut program, solved) = match run {
        Ok(run) => run,
        Err(stop) => {
            meter.budget.release_temp(temp, FaultSite::DataflowTemp);
            return match stop {
                Stop::Exhausted(exhaustion) => Ok((DataflowResult::Incomplete(exhaustion), None)),
                Stop::Error(error) => Err(error),
            };
        }
    };
    let Solved {
        fixpoint,
        stack,
        shown,
        record_work,
        unframed,
    } = solved;
    let summaries = std::mem::take(&mut program.summaries);
    let writes = std::mem::take(&mut program.writes);
    let cause = degraded.or(stack.conflict());
    let solve::Fixpoint {
        entry: states,
        exit_esp,
        notes,
        given,
        counts,
        phases,
        hypotheses,
        keys,
    } = fixpoint;
    let through = notes
        .iter()
        .fold(Through::default(), |all, noted| all.union(noted.through));
    let changed = notes.iter().map(|noted| noted.changed).sum();
    drop((exit_esp, notes));
    let changes = program.changes.clone();
    if let (Some(cause), false) = (cause, options.diagnostics) {
        drop((states, summaries, writes, program, keys, sets));
        meter.budget.release_temp(temp, FaultSite::DataflowTemp);
        return Ok((
            DataflowResult::Degraded {
                cause,
                diagnostic: None,
            },
            None,
        ));
    }
    // The vectors may hold more than they were asked for, so the bytes kept
    // are their capacities, reserved first when they pass the reservation.
    let retained = (states.capacity() * size_of::<State>()
        + summaries.capacity() * size_of::<CallSummary>()
        + writes.capacity() * size_of::<MayWrite>()
        + changed_bytes(&summaries)
        + given.capacity() * size_of::<Pointed>()
        + changes.capacity() * size_of::<(u32, u32)>()
        + shown.capacity() * size_of::<Known>()
        + keys.capacity() * size_of::<i32>()) as u64
        + states.iter().map(State::heap_bytes).sum::<u64>()
        + sets.bytes();
    let mut held = temp;
    if retained > held {
        if let Err(stop) = meter.budget.reserve_temp(retained - held) {
            drop((states, summaries, writes, program, keys, sets));
            meter.budget.release_temp(held, FaultSite::DataflowTemp);
            return Ok((
                DataflowResult::Incomplete(Exhaustion::Cfg(stop.resource())),
                None,
            ));
        }
        held = retained;
    }
    if let Err(stop) = meter.budget.transfer_temp_to_retained(retained) {
        drop((states, summaries, writes, program, keys, sets));
        meter.budget.release_temp(held, FaultSite::DataflowTemp);
        return Ok((
            DataflowResult::Incomplete(Exhaustion::Cfg(stop.resource())),
            None,
        ));
    }
    let unreached_blocks = states.iter().filter(|state| !state.reached()).count() as u64;
    let needs_return_blocks = states
        .iter()
        .filter(|state| state.reached() && state.needs_return())
        .count() as u64;
    let leaves = summaries.iter().any(|one| !one.left.is_empty());
    let solution = Solution {
        key: flow.key,
        exact: cause.is_none(),
        makes_self: frame.is_some_and(|frame| frame.keeps_self),
        program: frame.map_or(ProgramSet::EMPTY, |_| {
            ProgramSet::of(Supposition::ConstructorFrame)
        }),
        states,
        summaries,
        writes,
        changed,
        leaves,
        given,
        changes,
        through,
        shown,
        unframed,
        keys,
        sets,
        hypotheses,
        metrics: DataflowMetrics {
            instructions,
            blocks,
            edges: flow.edges.len() as u64,
            counts,
            phases,
            stack,
            work: meter.spent,
            record_work,
            decode_work,
            state_bytes: state_bytes + phases.peak_bytes,
            temp_bytes: temp,
            unreached_blocks,
            needs_return_blocks,
        },
        retained,
        session: Some(meter.budget.session_handle()),
    };
    // The program stays in its temporary bytes until `then` returns.
    let after = match cause {
        None => Some(then(meter.budget, &mut program, &solution, observer)),
        Some(_) => None,
    };
    drop(program);
    meter
        .budget
        .release_temp(held.saturating_sub(retained), FaultSite::DataflowTemp);
    Ok((
        match cause {
            None => DataflowResult::Exact(solution),
            Some(cause) => DataflowResult::Degraded {
                cause,
                diagnostic: Some(solution),
            },
        },
        after,
    ))
}

/// What [`solve_whole`] finds of a program.
struct Solved {
    fixpoint: solve::Fixpoint,
    stack: StackCheck,
    /// The registers with an address of the frame that the values do not have.
    shown: Vec<Known>,
    /// The work of the search of the records.
    record_work: u64,
    /// Some handler lost the frame pointer that the first fixed point gave it.
    unframed: bool,
}

/// The fixed point of `program`, which is the one of `flow`, with what its code says of the stack.
/// The program is solved again when it changes the EBP that a record has or one of its own arguments
/// through a call to itself. `created` is the call that links the record of a constructor.
///
/// Each analysis goes through here, so the same calls give the same answer and meet the same
/// ceilings whatever the function was asked for before.
fn solve_whole(
    meter: &mut FlowMeter<'_, '_>,
    flow: &Flow,
    program: &mut Program,
    created: Option<u32>,
    order: VisitOrder,
    sets: &mut Sets,
) -> Result<Solved, Exhaustion> {
    let fixpoint = solve::solve(program, order, meter, sets)?;
    let stack = solve::check_stack(program, &fixpoint, meter)?;
    let mut solved = Solved {
        fixpoint,
        stack,
        shown: Vec::new(),
        record_work: 0,
        unframed: false,
    };
    if stack.conflict().is_some() {
        return Ok(solved);
    }
    let mut apart = FlowMeter {
        budget: &mut *meter.budget,
        ceiling: records::record_ceiling(program.ops.len() as u64),
        spent: 0,
        memory: meter.memory,
    };
    let found = records::search(program, created, &solved.fixpoint, sets, &mut apart)?;
    solved.record_work = apart.spent;
    solved.shown = found.registers;
    solved.stack.handler_replaced = found.handler;
    solved.stack.returns_elsewhere += u32::from(found.below);
    let code = shown::Code {
        program,
        fixpoint: &solved.fixpoint,
        sets,
    };
    let start = Some(flow.blocks[program.entry as usize].start_rva);
    let own = flow.calls.iter().enumerate();
    let own = own.filter(|(_, call)| call.target() == start);
    let changes = solve::changes(code, own.map(|(at, _)| at), meter)?;
    let again = !found.frames.is_empty() || !changes.is_empty();
    if solved.stack.conflict().is_none() && again {
        for &block in &found.frames {
            let saved = program.blocks[block as usize].saves_ebp.take();
            solved.unframed |= saved.is_some();
        }
        // The program has one copy and the solution another one.
        let bytes = 2 * changes.capacity() * size_of::<(u32, u32)>();
        meter.memory = meter.memory.saturating_sub(bytes as u64);
        program.changes = changes;
        *sets = Sets::default();
        solved.fixpoint = solve::solve(program, order, meter, sets)?;
        solved.stack = solve::check_stack(program, &solved.fixpoint, meter)?;
    }
    if solved.stack.conflict().is_none() && solved.stack.strays.may_take_back() {
        solved.stack.strays = strays::with_variables(
            shown::Code {
                program,
                fixpoint: &solved.fixpoint,
                sets,
            },
            solved.stack.strays,
            meter,
        )?;
    }
    Ok(solved)
}

/// The register that the call of `instruction` goes by, `NO_REG` for one that goes by no register.
fn called_by(instruction: &Instruction) -> Gpr {
    match instruction.operands() {
        [operand] => match operand.kind {
            OperandKind::Register(register) => {
                crate::semantics::ops::gpr(register).unwrap_or(transfer::NO_REG)
            }
            _ => transfer::NO_REG,
        },
        _ => transfer::NO_REG,
    }
}

/// Properties of the fixed point of one flow, checked on the real flow.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Audit {
    /// Other visit orders compared with the reverse postorder.
    pub orders: u32,
    /// Orders whose entry states differ from the reverse postorder.
    pub order_divergences: u32,
    /// Whether one more pass over the fixed point changed nothing.
    pub idempotent: bool,
    /// States compared step by step against a less precise one.
    pub monotone_checks: u64,
    /// Steps where the less precise input gave a more precise output.
    pub monotone_violations: u64,
    /// Counts of the reverse postorder without any ceiling.
    pub counts: Counts,
}

/// Checks the order independence, the idempotence and the monotonicity of
/// the transfer on `flow`, for measurements. It solves the flow four times
/// and replays every reached block four more, all charged before they run
/// to the dataflow work of the session, with its temporary memory reserved.
/// It has no ceiling of its own, so it measures flows that `analyse` stops,
/// and it is `None` when a quota of the session stops it.
pub fn audit(
    budget: &mut CfgBudget<'_>,
    image: &PeView<'_>,
    flow: &Flow,
    effects: &dyn CallEffects,
    seed: u64,
) -> Result<Option<Audit>, CfgError> {
    if flow.blocks.is_empty() {
        return Ok(None);
    }
    let instructions: u64 = flow
        .blocks
        .iter()
        .map(|block| u64::from(block.instruction_count))
        .sum();
    // The program and two solutions at once, the reference and the one
    // compared with it.
    let mut temp = temp_bytes(flow, instructions)
        .saturating_add(solve::solver_bytes(flow.blocks.len() as u64))
        .saturating_add(memory_ceiling(instructions));
    if budget.reserve_temp(temp).is_err() {
        return Ok(None);
    }
    let mut meter = FlowMeter {
        budget,
        ceiling: u64::MAX,
        spent: 0,
        memory: memory_ceiling(instructions),
    };
    let result = match program(
        &mut meter,
        image,
        flow,
        effects,
        instructions,
        &mut Unobserved,
        &mut temp,
    ) {
        Ok(program) => Ok(audit_program(&program, seed, &mut meter).ok()),
        Err(Stop::Exhausted(_)) => Ok(None),
        Err(Stop::Error(error)) => Err(error),
    };
    meter.budget.release_temp(temp, FaultSite::DataflowTemp);
    result
}

/// Work of one successor in the audit, charged before it runs. The copy of the entry and the
/// comparison with it visit each register and key once, the join at most what
/// [`State::join_paid`] charges with both lists full on its longest path, and `α` what
/// [`State::alpha_work`] charges with every key listed.
fn audit_join_work(keys: usize) -> u64 {
    let keys = keys as u64;
    let copies = 2 * (GPRS as u64 + keys);
    let join = GPRS as u64 + 2 * keys + 2 + (3 * 2 * keys + 6) + (4 * keys + 1);
    let alpha = GPRS as u64 + 2 * keys;
    copies + join + alpha
}

pub(crate) fn audit_program(
    program: &Program,
    seed: u64,
    meter: &mut dyn Meter,
) -> Result<Audit, Exhaustion> {
    // Each solution has its own arena, so that each one has the memory of a
    // solution. The numbers of equal sets change with the order.
    let mut sets = Sets::default();
    let reference = solve::solve(program, VisitOrder::ReversePostorder, meter, &mut sets)?;
    let mut audit = Audit {
        counts: reference.counts,
        ..Audit::default()
    };
    for order in [
        VisitOrder::Postorder,
        VisitOrder::Shuffled(seed),
        VisitOrder::Shuffled(seed.rotate_left(17) ^ 0x9e37_79b9_7f4a_7c15),
    ] {
        let mut others = Sets::default();
        let other = solve::solve(program, order, meter, &mut others)?;
        audit.orders += 1;
        let mut entries = other.entry.iter().zip(&reference.entry);
        let same =
            other.keys == reference.keys && entries.all(|(one, two)| one.same(&others, two, &sets));
        audit.order_divergences += u32::from(!same);
    }
    let keys = &reference.keys;
    let heads = solve::loop_heads(program);
    audit.idempotent = true;
    for (at, block) in program.blocks.iter().enumerate() {
        let entry = &reference.entry[at];
        if !entry.reached() {
            continue;
        }
        meter.charge(
            solve::STEP_WORK * u64::from(block.ops)
                + solve::JOIN_WORK * audit_join_work(keys.len()) * u64::from(block.succs),
        )?;
        let mut seen = HypothesisSet::EMPTY;
        let (exit, saved) = {
            let mut pay = |units| meter.charge(units);
            let mut cx = Cx {
                summaries: &program.summaries,
                writes: &program.writes,
                changed: 0,
                keys,
                changes: &program.changes,
                arena: Arena::Building(&mut sets),
                pay: &mut pay,
                ranks: None,
            };
            program.exit_seen(
                block,
                entry,
                &mut cx,
                &mut seen,
                &mut solve::Noted::default(),
                &mut [],
            )?
        };
        for succ in program.succs(block) {
            let incoming = if succ.exceptional {
                State::havoc(exit.needs_return(), saved, keys)
            } else {
                exit.clone()
            };
            let target = succ.target as usize;
            let mut joined = reference.entry[target].clone();
            let mut arena = Arena::Building(&mut sets);
            joined.join_from(&incoming, keys, &mut arena);
            if heads[target] {
                joined.abstract_loop(keys);
            }
            audit.idempotent &= joined == reference.entry[target];
        }
    }
    let mut random = seed | 1;
    for (at, block) in program.blocks.iter().enumerate() {
        let entry = &reference.entry[at];
        if !entry.reached() {
            continue;
        }
        meter.charge(3 * 2 * solve::STEP_WORK * u64::from(block.ops))?;
        for _ in 0..3 {
            let mut low = entry.clone();
            let mut high = {
                let mut arena = Arena::Building(&mut sets);
                sample::degrade(entry, keys, &mut arena, &mut random)
            };
            audit.monotone_checks += 1;
            for (op, &site) in program.ops(block).iter().zip(program.sites(block)) {
                let mut pay = |units| meter.charge(units);
                let mut cx = Cx {
                    summaries: &program.summaries,
                    writes: &program.writes,
                    changed: 0,
                    keys,
                    changes: &program.changes,
                    arena: Arena::Building(&mut sets),
                    pay: &mut pay,
                    ranks: None,
                };
                transfer::apply(&mut low, op, site, &mut cx)?;
                transfer::apply(&mut high, op, site, &mut cx)?;
                if !low.leq(&high, keys, &sets) {
                    audit.monotone_violations += 1;
                    break;
                }
            }
        }
    }
    Ok(audit)
}

/// Random states for the audits and the tests.
pub(crate) mod sample {
    use super::domain::{self, Arena, GPRS, Gpr, Kind, OriginKind, Value};
    use super::hypotheses::HypothesisSet;
    use super::solve::xorshift;
    use super::state::{Keys, State};

    /// A random reached atom or value. Sets come from joins.
    pub(crate) fn value(random: &mut u64) -> Value {
        let hypotheses = HypothesisSet::from_bits((xorshift(random) >> 7) as u8 & 0x3f);
        let small = (xorshift(random) % 6) as u32;
        let kind = match xorshift(random) % 10 {
            0 => Kind::Top,
            9 => Kind::Byte,
            1 => Kind::TopF,
            2 => Kind::Const(small << (8 * (xorshift(random) % 4))),
            3 => Kind::Entry {
                reg: (xorshift(random) % GPRS as u64) as Gpr,
                delta: 4 * small as i32 - 8,
            },
            4 => Kind::Bits {
                mask: (xorshift(random) as u32) & (xorshift(random) as u32),
                value: xorshift(random) as u32,
            },
            5 => Kind::Const(xorshift(random) as u32),
            6 => Kind::Origin {
                site: 0x1000 + small,
                kind: if xorshift(random).is_multiple_of(2) {
                    OriginKind::Load
                } else {
                    OriginKind::CallResult
                },
                frame: xorshift(random).is_multiple_of(3),
            },
            7 => Kind::Arg {
                offset: 4 * small as i32,
                delta: 0,
            },
            _ => Kind::Const(small),
        };
        Value::new(kind, hypotheses)
    }

    /// [`degrade`] in the arena of the tests.
    #[cfg(test)]
    pub(crate) fn degrade_test(state: &State, keys: &Keys, random: &mut u64) -> State {
        domain::with_test_sets(|sets| degrade(state, keys, &mut Arena::Building(sets), random))
    }

    /// `state` joined with random values in some locations, so at least as
    /// high.
    pub(crate) fn degrade(
        state: &State,
        keys: &Keys,
        arena: &mut Arena<'_>,
        random: &mut u64,
    ) -> State {
        let mut high = state.clone();
        if xorshift(random).is_multiple_of(4) {
            high.needs_return = false;
        }
        if xorshift(random).is_multiple_of(5) {
            high.escaped = true;
        }
        for reg in 0..GPRS {
            if xorshift(random).is_multiple_of(3) {
                high.regs[reg] = domain::join(high.regs[reg], value(random), arena);
            }
        }
        for index in 0..keys.len() {
            if xorshift(random).is_multiple_of(3) {
                let old = high.slot(index, keys);
                let new = domain::join(old, value(random), arena);
                high.set_slot(index, new, keys);
            }
        }
        high
    }
}
