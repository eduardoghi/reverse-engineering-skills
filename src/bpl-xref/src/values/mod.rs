//! Values of registers and stack positions at points of functions.
//!
//! A query names a function by its start, a point of its flow (before or
//! after an instruction, or after a call) and a location, a register, part of
//! one, or a stack position from the entry stack pointer or from EBP
//! ([`ValueQuery`]). The answer comes from the local dataflow of the
//! `FlowOptions::LOCATE` flow of the function, with the effects of its calls
//! from the session's [`EffectCache`], and its evidence follows the flow
//! ([`Evidence`]). Only a `Proven` answer may be stated
//! ([`ValueAnswer::assert`]).
//!
//! The flow of a class constructor is exact only under a supposition about
//! the program ([`Supposition::ConstructorFrame`]), which every value given of
//! it carries ([`ValueAnswer::program`]). A session that does not accept it
//! ([`crate::analysis::Analysis::supposing`]) never looks for the frame, and
//! the function stays `Degraded`.
//!
//! [`crate::analysis::Analysis::values`] asks the queries in batches, each
//! function once with all its queries. Per function, the flow comes from the
//! session's flow cache, the targets of its calls are prepared with that
//! cache and session, and the analysis decodes the flow once. That decoding
//! also places the points and reads the body of the function itself, which
//! the cache of effects keeps so that a later caller needs neither its flow
//! nor another reading. The solution stays with its flow in the flow cache,
//! so a later query of the function decodes only the blocks of its points.
//!
//! A quota that refuses the effect of one of the calls of a function, before
//! its target or while reading its body, makes every answer of the function
//! `Incomplete`, since with more budget that call could have another effect and
//! the value another proof. When the callee leaves more values than its summary
//! holds, only the answers that nothing else tells are. So a `Proven` answer
//! never changes with the budget. The answers of a function are formed before
//! the proof of the registers that its body keeps, which serves only later
//! callers, so that proof never takes the work that they need.
//!
//! A stack position is read during the replay of its point, a position of
//! the frame only where EBP is `Entry(ESP, c)` there, and its answer then
//! lists the hypotheses of EBP too. Each answer pays, before it is formed, for
//! the classification of its numbers by the image and the search of the
//! result register of its calls ([`answer::present_work`]).

mod answer;
mod definition;
#[cfg(test)]
pub(crate) mod local;
mod query;
#[cfg(test)]
mod tests;
mod trace;

pub use answer::{
    Atom, Atoms, Evidence, NotAnalyzed, Symbol, SymbolKind, TopCause, Value, ValueAnswer,
};
pub(crate) use answer::{Resolve, present, present_work};
pub use definition::{DefEvidence, DefinitionAnswer, DefinitionQuery, Load};
pub(crate) use definition::{TraceBuffers, answer_definitions, trace_function, unasked};
pub use query::{Location, Point, ValueQuery, Width};
pub use trace::{AskedValue, Refusal, Trace, TraceReader, Traced};

use crate::PeView;
use crate::Va;
use crate::abi::{BodyReader, ConstructorFrame, EffectCache, Owed, constructor_frame};
use crate::analysis::FlowTables;
use crate::cfg::{
    CallRef, CfgBudget, CfgError, CfgStop, Flow, FlowCache, FlowFailure, FlowKey, FlowOptions,
    FlowStatus, FrameKind, WorkKind, search_work as searched,
};
use crate::dataflow::frame::LocalStats;
pub(crate) use crate::dataflow::points::Buffers;
use crate::dataflow::points::{self, Finder, Located, Position, Read, Reads, Wanted};
use crate::dataflow::{
    self, DataflowOptions, DataflowResult, DefinitionStats, DegradeCause, EBP, FlowEvidence, Gpr,
    HypothesisSet, KeptAtReturns, Observe, Part, Positions, SET_ATOMS, Solution, VisitOrder,
    Writes,
};
use crate::locate::Exhaustion;
use crate::program::{ProgramSet, Supposition};
use crate::x86::{FlowControl, Instruction};
use crate::{ExportTable, ImportTable};
use std::collections::BTreeMap;

/// Distinct queries of a batch. Fixed, since the query where a quota stops
/// the batches depends on it.
pub const VALUE_BATCH: usize = 128;

/// Passes over the calls of a function, each a search among the effects.
const CALL_PASSES: u64 = 3;

const OPTIONS: DataflowOptions = DataflowOptions {
    diagnostics: false,
    order: VisitOrder::ReversePostorder,
};

/// Counters of the value queries of a session.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ValueStats {
    /// Batches asked, and the functions asked in them.
    pub batches: u64,
    pub functions: u64,
    /// Distinct answers by evidence.
    pub proven: u64,
    pub degraded: u64,
    pub incomplete: u64,
    pub not_analyzed: u64,
    /// Dataflow analyses run.
    pub analyses: u64,
    /// Functions answered from a solution kept in the flow cache.
    pub facts_reused: u64,
    /// Solutions kept in the flow cache.
    pub facts_kept: u64,
    /// Flows of queried functions that the cache built again after the
    /// preparation of their calls.
    pub refetched: u64,
    /// Session work and semantic re-decode work, by phase. The flows of the
    /// functions, the preparation of their calls, the analysis with its
    /// points, and the points answered from a kept solution with the list of
    /// the stack positions that the queries read.
    pub flow_work: u64,
    pub prepare_work: u64,
    pub analysis_work: u64,
    pub point_work: u64,
    /// Session work of forming the answers, their numbers classified and
    /// their calls searched.
    pub answer_work: u64,
    pub analysis_redecode: u64,
    pub point_redecode: u64,
    /// Functions refused, by where the quota stopped them. The flow of the
    /// function, the effects of its calls, the decoding of the analysis, its
    /// fixed point, and the points (their buffers, their placement, their
    /// replay or their states from a kept solution).
    pub refused_flow: u64,
    pub refused_effects: u64,
    pub refused_decoding: u64,
    pub refused_fixpoint: u64,
    pub refused_points: u64,
    /// Functions refused while their answers were formed.
    pub refused_answers: u64,
    /// Refusals kept by the session, each given again to the later queries
    /// of its function.
    pub refusals_kept: u64,
}

/// What the value queries keep in a session.
pub(crate) struct ValueSession {
    pub(crate) effects: EffectCache,
    /// What the answers may suppose about the program.
    pub(crate) accepted: ProgramSet,
    /// The quota that refused each function, given again to every later
    /// query of that function.
    refused: BTreeMap<Va, Exhaustion>,
    /// Whether the parent already paid for the next entry of `refused`.
    slot: bool,
    pub(crate) stats: ValueStats,
    pub(crate) definitions: DefinitionStats,
    pub(crate) locals: LocalStats,
    /// What the pass over the frame found in each function that a list went past it in.
    positions: BTreeMap<Va, Positions>,
    /// The calls of a function that still need preparation.
    calls: Vec<CallRef>,
    /// The stubs of the exception frames of a function whose routine still
    /// has to show its bytes.
    stubs: Vec<(u32, FrameKind)>,
}

impl ValueSession {
    pub(crate) fn new() -> Self {
        Self {
            effects: EffectCache::new(),
            accepted: ProgramSet::of(Supposition::ConstructorFrame),
            refused: BTreeMap::new(),
            slot: false,
            stats: ValueStats::default(),
            definitions: DefinitionStats::default(),
            locals: LocalStats::default(),
            positions: BTreeMap::new(),
            calls: Vec::new(),
            stubs: Vec::new(),
        }
    }

    /// Work of one search among the refused functions, while `more` of them
    /// may still be added.
    pub(crate) fn search_work(&self, more: usize) -> u64 {
        search_work(self.refused.len().saturating_add(more))
    }
}

/// Bytes charged for one entry of the refused functions, as for the entries
/// of the effects.
const REFUSED_ENTRY: u64 = 2 * size_of::<(Va, Exhaustion)>() as u64;

/// Work of one search in an ordered map of `entries`, bounded as the
/// searches of the flows are.
pub(crate) fn search_work(entries: usize) -> u64 {
    crate::cfg::search_work(entries)
}

/// The decoding of the analysis, seen by the merge that places the points
/// and by the reader of the body, and whether the points were replayed.
struct Fused<'v, 'f> {
    finder: Finder<'v>,
    /// `None` for a constructor, whose body proves nothing to its callers.
    reader: Option<BodyReader<'f>>,
    replayed: bool,
    /// The proof of the registers the body keeps, on the program of the
    /// analysis, when the body needs its dataflow.
    proof: Option<Result<KeptAtReturns, Exhaustion>>,
    /// What the body may write in what it receives, found with the proof.
    writes: Writes,
}

impl Observe for Fused<'_, '_> {
    fn instruction(&mut self, block: usize, instruction: &Instruction) {
        self.finder.instruction(block, instruction);
        if let Some(reader) = &mut self.reader {
            reader.instruction(block, instruction);
        }
    }
}

/// The answer to `query` without a value, unless its location alone settles
/// it.
pub(crate) fn without(query: &ValueQuery, evidence: Evidence) -> ValueAnswer {
    if query.location.is_valid() {
        ValueAnswer::without(evidence)
    } else {
        ValueAnswer::without(Evidence::NotAnalyzed(NotAnalyzed::InvalidRegister))
    }
}

/// Answers `queries`, sorted, distinct and all of one function, into `out`.
/// Their points are in address order, since the queries sort by function
/// and then by the address of the point. A function that a quota refused
/// once is refused again with that quota, without any work. Once a
/// cumulative quota stopped the query (`stopped`), a refusal is answered but
/// not kept, as for the functions of the later batches, since the quota stays
/// spent, and the parent pays for no entry per function. Returns the
/// cumulative quota that refused the function now, if any, which ends the
/// later batches of the query.
#[allow(clippy::too_many_arguments)]
pub(crate) fn answer_function(
    session: &mut ValueSession,
    tables: &FlowTables<'_, '_>,
    cache: &mut FlowCache,
    cfg: &mut CfgBudget<'_>,
    queries: &[ValueQuery],
    buffers: &mut Buffers,
    out: &mut Vec<ValueAnswer>,
    stopped: bool,
) -> Result<Option<Exhaustion>, CfgError> {
    let Some(first) = queries.first() else {
        return Ok(None);
    };
    let function = first.function;
    let all = |out: &mut Vec<ValueAnswer>, evidence: Evidence| {
        out.extend(queries.iter().map(|query| without(query, evidence)));
    };
    if let Some(&exhaustion) = session.refused.get(&function) {
        all(out, Evidence::Incomplete(exhaustion));
        return Ok(None);
    }
    session.stats.functions += 1;
    // The entry of a refusal is paid for before any work, so a refusal is
    // always kept. Without room for it the function is refused, the same way
    // each time, since the memory of the parent only grows.
    if !stopped && !session.slot {
        if let Err(error) = cfg.parent_mut().reserve(REFUSED_ENTRY) {
            let exhaustion = Exhaustion::Cfg(CfgStop::Budget(error).resource());
            all(out, Evidence::Incomplete(exhaustion));
            return Ok(exhaustion.spent().then_some(exhaustion));
        }
        session.slot = true;
    }
    let start = out.len();
    let refused = answer(session, tables, cache, cfg, queries, buffers, out)?;
    let Some((exhaustion, phase)) = refused else {
        return Ok(None);
    };
    let stats = &mut session.stats;
    *match phase {
        Phase::Flow => &mut stats.refused_flow,
        Phase::Effects => &mut stats.refused_effects,
        Phase::Decoding => &mut stats.refused_decoding,
        Phase::Fixpoint => &mut stats.refused_fixpoint,
        Phase::Points => &mut stats.refused_points,
        Phase::Answers => &mut stats.refused_answers,
    } += 1;
    debug_assert!(out[start..].iter().all(|answer| answer.hint().is_none()));
    if !stopped {
        session.refused.insert(function, exhaustion);
        session.slot = false;
        session.stats.refusals_kept += 1;
    }
    Ok(exhaustion.spent().then_some(exhaustion))
}

/// Grows `vec` to hold `len` items, charged to the parent.
fn grow<T>(parent: &mut crate::Budget, vec: &mut Vec<T>, len: usize) -> crate::Result<()> {
    if len > vec.capacity() {
        parent.allocate(vec, len.max(vec.capacity().saturating_mul(2)))?;
    }
    Ok(())
}

/// Where a quota stopped the answers of a function.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Phase {
    /// Its flow, built or asked again.
    Flow,
    /// The effects of its calls.
    Effects,
    /// The decoding of the program of the dataflow.
    Decoding,
    /// The fixed point of the dataflow.
    Fixpoint,
    /// Its points, their buffers, placement and replay, or their states from
    /// a kept solution.
    Points,
    /// The forming of its answers.
    Answers,
}

/// What `flow` allows the answers to state, with the frame of the
/// constructor that it is when its orphan is explained by one and `accepted`
/// has the supposition that this needs. A quota that stops the search for the
/// frame is the evidence, and never the orphan.
fn evidence(
    accepted: ProgramSet,
    tables: &FlowTables<'_, '_>,
    cfg: &mut CfgBudget<'_>,
    flow: &Flow,
) -> Result<(FlowEvidence, Option<ConstructorFrame>), CfgError> {
    let evidence = dataflow::flow_evidence(flow);
    if evidence != FlowEvidence::Degraded(DegradeCause::FrameOrphans)
        || !accepted.contains(Supposition::ConstructorFrame)
    {
        return Ok((evidence, None));
    }
    match constructor_frame(cfg, tables.image, tables.index, tables.imports, flow) {
        Ok(frame) => Ok((dataflow::evidence_with(flow, frame), frame)),
        Err(CfgError::Exhausted(resource)) => {
            Ok((FlowEvidence::Incomplete(Exhaustion::Cfg(resource)), None))
        }
        Err(error) => Err(error),
    }
}

/// The answers of one function not refused before. Returns the quota that
/// refused all of them and where, if any.
fn answer(
    session: &mut ValueSession,
    tables: &FlowTables<'_, '_>,
    cache: &mut FlowCache,
    cfg: &mut CfgBudget<'_>,
    queries: &[ValueQuery],
    buffers: &mut Buffers,
    out: &mut Vec<ValueAnswer>,
) -> Result<Option<(Exhaustion, Phase)>, CfgError> {
    let all = |out: &mut Vec<ValueAnswer>, evidence: Evidence| {
        out.extend(queries.iter().map(|query| without(query, evidence)));
    };
    let refuse = |out: &mut Vec<ValueAnswer>,
                  exhaustion: Exhaustion,
                  phase: Phase|
     -> Result<Option<(Exhaustion, Phase)>, CfgError> {
        all(out, Evidence::Incomplete(exhaustion));
        Ok(Some((exhaustion, phase)))
    };
    let function = queries[0].function;
    let (image, index, imports) = (tables.image, tables.index, tables.imports);

    // The points, sorted and distinct, in buffers that grow with a charge,
    // and, in the same pass, the queries of stack positions.
    let (mut points, mut positions) = (1, 0);
    for (at, query) in queries.iter().enumerate() {
        points += usize::from(at > 0 && queries[at - 1].point.va() != query.point.va());
        positions += usize::from(position(query.location).is_some());
    }
    let parent = cfg.parent_mut();
    let grown = grow(parent, &mut buffers.vas, points)
        .and_then(|()| grow(parent, &mut buffers.located, points))
        .and_then(|()| grow(parent, &mut buffers.states, points))
        .and_then(|()| grow(parent, &mut buffers.scratch, points));
    if let Err(error) = grown {
        return refuse(
            out,
            Exhaustion::Cfg(CfgStop::Budget(error).resource()),
            Phase::Points,
        );
    }
    let vas = &mut buffers.vas;
    vas.clear();
    vas.extend(queries.iter().map(|query| query.point.va()));
    vas.dedup();
    buffers.located.clear();
    buffers.located.resize(buffers.vas.len(), Located::Absent);
    buffers.states.clear();
    buffers.states.resize(buffers.vas.len(), None);
    let work = cfg.session_work();
    let wanted = want(cfg, queries, buffers, positions);
    session.stats.point_work += cfg.session_work() - work;
    if let Err(exhaustion) = wanted {
        return refuse(out, exhaustion, Phase::Points);
    }

    let work = cfg.session_work();
    let got = cache.get_with_fact(image, index, imports, function, FlowOptions::LOCATE, cfg);
    session.stats.flow_work += cfg.session_work() - work;
    let (flow, fact) = match got {
        Ok(found) => found,
        Err(CfgError::Exhausted(resource)) => {
            return refuse(out, Exhaustion::Cfg(resource), Phase::Flow);
        }
        Err(CfgError::InvalidStart) => {
            all(out, Evidence::NotAnalyzed(NotAnalyzed::InvalidStart));
            return Ok(None);
        }
        Err(error) => return Err(error),
    };
    if flow.status == FlowStatus::Failed(FlowFailure::InvalidStart) {
        all(out, Evidence::NotAnalyzed(NotAnalyzed::InvalidStart));
        return Ok(None);
    }
    // A solution is kept only of a flow that allowed it.
    let fact = fact.filter(|solution| solution.program().is_subset(session.accepted));
    let (evidence, frame) = if fact.is_some() {
        (FlowEvidence::Exact, None)
    } else {
        let work = cfg.session_work();
        let found = evidence(session.accepted, tables, cfg, flow);
        session.stats.flow_work += cfg.session_work() - work;
        found?
    };
    match evidence {
        FlowEvidence::Exact => {}
        FlowEvidence::Degraded(cause) => {
            all(out, Evidence::Degraded(cause));
            return Ok(None);
        }
        FlowEvidence::Incomplete(exhaustion) => return refuse(out, exhaustion, Phase::Flow),
    }

    if let Some(solution) = fact {
        session.stats.facts_reused += 1;
        let (work, redecode) = (cfg.session_work(), cfg.redecode_work());
        let placed = solution.states_at(cfg, image, flow, buffers);
        session.stats.point_work += cfg.session_work() - work;
        session.stats.point_redecode += cfg.redecode_work() - redecode;
        if let Err(exhaustion) = placed? {
            return refuse(out, exhaustion, Phase::Points);
        }
        let resolve = Presenter::new(tables, flow, solution);
        let work = cfg.session_work();
        let formed = points_into(queries, Placed::of(buffers), &resolve, solution, cfg, out);
        session.stats.answer_work += cfg.session_work() - work;
        return match formed? {
            Ok(()) => Ok(None),
            Err(exhaustion) => refuse(out, exhaustion, Phase::Answers),
        };
    }

    // Three passes over the calls and the stubs of the exception frames, each
    // a search among the effects, two to list the targets not prepared yet
    // and one for the quota that their effects owe, after the preparation
    // adds at most one effect per call and one per stub.
    let calls = flow.calls.len();
    let stubs = EffectCache::handler_stubs(flow).count();
    let work = cfg.session_work();
    let scanned = cfg.charge_work(
        CALL_PASSES
            .saturating_mul(session.effects.search_work(calls + stubs))
            .saturating_mul((calls + stubs) as u64),
        WorkKind::Query,
    );
    session.stats.prepare_work += cfg.session_work() - work;
    if let Err(stop) = scanned {
        return refuse(out, Exhaustion::Cfg(stop.resource()), Phase::Effects);
    }
    let room = stubs.max(session.stubs.capacity() * 2);
    if stubs > session.stubs.capacity()
        && let Err(error) = cfg.parent_mut().allocate(&mut session.stubs, room)
    {
        return refuse(
            out,
            Exhaustion::Cfg(CfgStop::Budget(error).resource()),
            Phase::Effects,
        );
    }
    session.stubs.clear();
    session.stubs.extend(EffectCache::handler_stubs(flow));
    let needed = flow
        .calls
        .iter()
        .filter(|call| session.effects.needs(call))
        .count();
    let flow = if needed == 0
        && session.effects.image().is_some()
        && !session.effects.needs_stubs(&session.stubs)
    {
        flow
    } else {
        // The targets are prepared with the flow cache and the session of
        // the queries, which may evict the flow.
        let calls = &mut session.calls;
        calls.clear();
        if needed > calls.capacity()
            && let Err(error) = cfg
                .parent_mut()
                .allocate(calls, needed.max(calls.capacity() * 2))
        {
            return refuse(
                out,
                Exhaustion::Cfg(CfgStop::Budget(error).resource()),
                Phase::Effects,
            );
        }
        calls.extend(
            flow.calls
                .iter()
                .filter(|call| session.effects.needs(call))
                .copied(),
        );
        let work = cfg.session_work();
        let prepared = session
            .effects
            .prepare(
                image,
                index,
                tables.exports,
                imports,
                cache,
                cfg,
                &session.calls,
            )
            .and_then(|()| session.effects.prepare_handlers(image, cfg, &session.stubs));
        session.stats.prepare_work += cfg.session_work() - work;
        prepared?;
        let key = FlowKey {
            image_id: image.id(),
            start: function,
            options: FlowOptions::LOCATE,
        };
        session.stats.refetched += u64::from(!cache.holds(&key));
        let work = cfg.session_work();
        let got = cache.get_with_fact(image, index, imports, function, FlowOptions::LOCATE, cfg);
        session.stats.flow_work += cfg.session_work() - work;
        let flow = match got {
            Ok((flow, _)) => flow,
            Err(CfgError::Exhausted(resource)) => {
                return refuse(out, Exhaustion::Cfg(resource), Phase::Flow);
            }
            Err(error) => return Err(error),
        };
        match dataflow::evidence_with(flow, frame) {
            FlowEvidence::Exact => {}
            FlowEvidence::Degraded(_) => {
                return Err(CfgError::Internal("an exact flow built again is not exact"));
            }
            FlowEvidence::Incomplete(exhaustion) => return refuse(out, exhaustion, Phase::Flow),
        }
        flow
    };
    let explained = frame.and_then(|frame| frame.call_in(flow));
    match session.effects.owed(&flow.calls, explained)? {
        Some(Owed::LinkedFrame) => {
            all(out, Evidence::Degraded(DegradeCause::FrameLinkedByCall));
            return Ok(None);
        }
        Some(Owed::Quota(exhaustion)) => return refuse(out, exhaustion, Phase::Effects),
        None => {}
    }
    if let Some(exhaustion) = session.effects.handler_refusal(&session.stubs)? {
        return refuse(out, exhaustion, Phase::Effects);
    }

    let (work, redecode) = (cfg.session_work(), cfg.redecode_work());
    let mut answer_work = 0;
    let analysed = analyse(
        session,
        image,
        flow,
        frame,
        cfg,
        buffers,
        |cfg, placed, solution| {
            let work = cfg.session_work();
            let resolve = Presenter::new(tables, flow, solution);
            let formed = points_into(queries, placed, &resolve, solution, cfg, out);
            answer_work = cfg.session_work() - work;
            formed
        },
    );
    session.stats.analysis_work += cfg.session_work() - work - answer_work;
    session.stats.answer_work += answer_work;
    session.stats.analysis_redecode += cfg.redecode_work() - redecode;
    session.stats.analyses += 1;
    match analysed? {
        Ok((solution, formed)) => {
            session.stats.facts_kept += u64::from(cache.keep_fact(cfg, solution));
            match formed {
                Ok(()) => Ok(None),
                Err(exhaustion) => refuse(out, exhaustion, Phase::Answers),
            }
        }
        Err(Failed::Degraded(cause)) => {
            all(out, Evidence::Degraded(cause));
            Ok(None)
        }
        Err(Failed::Refused(exhaustion, phase)) => refuse(out, exhaustion, phase),
    }
}

/// Whether the answers of a function were formed, or the quota that refused
/// all of them.
type Formed = Result<(), Exhaustion>;

/// Why an analysis gives no solution.
pub(crate) enum Failed {
    Degraded(DegradeCause),
    Refused(Exhaustion, Phase),
}

/// The dataflow of the exact `flow`, with the states at the points of
/// `buffers`, what `form` makes of them, and the body of the function, which
/// the effects keep. The solution with what `form` gives, or why there is
/// none. The merge pays for every instruction of the flow before the
/// analysis, which decodes each once. The proof of the registers that the
/// body keeps, which serves only later callers, is paid after `form`, so it
/// never takes what the answers of this function need, and is not made when
/// a quota refused them. The body of a constructor, analysed with its
/// `frame`, is not read, since an effect has nowhere to say what that
/// supposes.
pub(crate) fn analyse(
    session: &mut ValueSession,
    image: &PeView<'_>,
    flow: &Flow,
    frame: Option<ConstructorFrame>,
    cfg: &mut CfgBudget<'_>,
    buffers: &mut Buffers,
    form: impl FnOnce(&mut CfgBudget<'_>, Placed<'_>, &Solution) -> Result<Formed, CfgError>,
) -> Result<Result<(Solution, Formed), Failed>, CfgError> {
    let Buffers {
        vas,
        located,
        states,
        scratch,
        wanted,
        first,
        reads,
    } = buffers;
    let instructions: u64 = flow
        .blocks
        .iter()
        .map(|block| u64::from(block.instruction_count))
        .sum();
    if let Err(stop) = cfg.charge_work(
        points::locate_work(instructions, vas.len()),
        WorkKind::Query,
    ) {
        let exhaustion = Exhaustion::Cfg(stop.resource());
        return Ok(Err(Failed::Refused(exhaustion, Phase::Points)));
    }
    let mut observer = Fused {
        finder: Finder::new(vas, located),
        reader: match frame {
            Some(_) => None,
            None => Some(BodyReader::new(cfg, image, flow)),
        },
        replayed: false,
        proof: None,
        writes: Writes::default(),
    };
    let analysed = session.effects.analyse_with(
        cfg,
        image,
        flow,
        frame,
        OPTIONS,
        &mut observer,
        |budget, program, solution, observer| -> Result<Result<Formed, Exhaustion>, CfgError> {
            observer.replayed = true;
            let mut reads = Reads {
                wanted: wanted.as_slice(),
                first: first.as_slice(),
                reads: reads.as_mut_slice(),
            };
            let replayed = points::replay(
                budget,
                program,
                solution,
                observer.finder.located(),
                states,
                scratch,
                &mut reads,
            );
            if let Err(exhaustion) = replayed {
                return Ok(Err(exhaustion));
            }
            let placed = Placed {
                vas,
                located: observer.finder.located(),
                states,
                reads: reads.reads,
            };
            let formed = form(budget, placed, solution)?;
            let reader = observer.reader.as_ref();
            if formed.is_ok()
                && let Some(reader) = reader.filter(|reader| reader.needs_dataflow())
            {
                let asks = reader.asks();
                observer.proof = dataflow::kept_in_program(
                    budget,
                    flow,
                    program,
                    solution,
                    asks,
                    &mut observer.writes,
                );
            }
            Ok(Ok(formed))
        },
    );
    // The body is read when the analysis decoded every block, whatever it
    // found after.
    let Fused {
        finder,
        reader,
        replayed,
        proof,
        writes,
    } = observer;
    if finder.instructions > instructions {
        return Err(CfgError::Internal(
            "the merge saw more instructions than it paid for",
        ));
    }
    // Every block is decoded before the fixed point starts.
    let refused = |exhaustion| {
        let phase = if replayed {
            Phase::Points
        } else if finder.instructions < instructions {
            Phase::Decoding
        } else {
            Phase::Fixpoint
        };
        Failed::Refused(exhaustion, phase)
    };
    // A body whose proof needs the dataflow is kept only with the proof that
    // the analysis made, and is read again for a call otherwise.
    match reader {
        Some(reader) if reader.complete() => {
            let needs_dataflow = reader.needs_dataflow();
            let facts = reader.finish(cfg)?;
            let found = proof.and_then(|proof| proof.ok());
            if let Ok(facts) = facts
                && (!needs_dataflow || found.is_some())
            {
                let facts = crate::abi::with_proof(flow, facts, found);
                session.effects.keep_body(image, flow, facts, &writes, cfg);
            }
        }
        Some(reader) => reader.discard(cfg),
        None => {}
    }
    Ok(match analysed? {
        (DataflowResult::Exact(solution), Some(formed)) => match formed? {
            Ok(formed) => Ok((solution, formed)),
            Err(exhaustion) => Err(refused(exhaustion)),
        },
        (DataflowResult::Exact(_), None) => {
            return Err(CfgError::Internal("an exact result without its points"));
        }
        (DataflowResult::Degraded { cause, .. }, _) => Err(Failed::Degraded(cause)),
        (DataflowResult::Incomplete(exhaustion), _) => Err(refused(exhaustion)),
    })
}

/// The stack position that a location reads, if it reads one.
fn position(location: Location) -> Option<Position> {
    match location {
        Location::Stack(offset) => Some(Position::Stack(offset)),
        Location::Frame(offset) => Some(Position::Frame(offset)),
        _ => None,
    }
}

/// Work of listing the `positions` that `queries` read at their `points`,
/// one unit per query, per point and for the end of the index.
fn want_work(queries: usize, points: usize) -> u64 {
    (queries as u64)
        .saturating_add(points as u64)
        .saturating_add(1)
}

/// Lists in `buffers` the `positions` stack positions that `queries` read,
/// in their order, with the first of each point among `buffers.vas`, the
/// buffers grown and the passes paid first. Nothing without positions.
fn want(
    cfg: &mut CfgBudget<'_>,
    queries: &[ValueQuery],
    buffers: &mut Buffers,
    positions: usize,
) -> Result<(), Exhaustion> {
    buffers.wanted.clear();
    buffers.first.clear();
    buffers.reads.clear();
    if positions == 0 {
        return Ok(());
    }
    let points = buffers.vas.len();
    cfg.charge_work(want_work(queries.len(), points), WorkKind::Query)
        .map_err(|stop| Exhaustion::Cfg(stop.resource()))?;
    let parent = cfg.parent_mut();
    grow(parent, &mut buffers.wanted, positions)
        .and_then(|()| grow(parent, &mut buffers.reads, positions))
        .and_then(|()| grow(parent, &mut buffers.first, points + 1))
        .map_err(|error| Exhaustion::Cfg(CfgStop::Budget(error).resource()))?;
    let mut point = 0usize;
    buffers.first.push(0);
    for query in queries {
        while buffers.vas[point] != query.point.va() {
            point += 1;
            buffers.first.push(buffers.wanted.len() as u32);
        }
        if let Some(position) = position(query.location) {
            buffers.wanted.push(Wanted {
                after: query.point.follows(),
                position,
            });
        }
    }
    while buffers.first.len() <= points {
        buffers.first.push(buffers.wanted.len() as u32);
    }
    buffers.reads.resize(positions, Read::Absent);
    Ok(())
}

/// What the answers of one flow read besides the states, the tables of its
/// image and the calls of the flow with their effects in the solution.
pub(crate) struct Presenter<'p, 'a> {
    image: &'a PeView<'a>,
    imports: &'p ImportTable<'a>,
    exports: &'p ExportTable<'a>,
    calls: &'p [CallRef],
    solution: &'p Solution,
    symbol_work: u64,
}

impl<'p, 'a> Presenter<'p, 'a> {
    pub(crate) fn new(tables: &FlowTables<'p, 'a>, flow: &'p Flow, solution: &'p Solution) -> Self {
        let (image, imports, exports) = (tables.image, tables.imports, tables.exports);
        Self {
            image,
            imports,
            exports,
            calls: &flow.calls,
            solution,
            symbol_work: symbol_work(image, imports, exports),
        }
    }
}

/// Work of classifying one number by `image`, two searches of the import
/// slots, one of the addresses of the exports and one of the sections, each
/// paid one unit above its comparisons, and four units more. Besides its
/// comparisons a classification looks up to five times (its RVA, the slots
/// before and after the one found, and that slot, or the first export and
/// the section when the slot found overlaps the next one). The units above
/// the searches pay four looks and the four units more the rest, a margin
/// kept on purpose that no count of the work can require.
pub(crate) fn symbol_work(
    image: &PeView<'_>,
    imports: &ImportTable<'_>,
    exports: &ExportTable<'_>,
) -> u64 {
    4 + 2 * searched(imports.slot_records())
        + searched(exports.address_records())
        + searched(image.sections().len())
}

/// Where `value` lands in `image`, an import slot, an export, or else the
/// code or the data of a section, at most [`symbol_work`].
pub(crate) fn classify(
    image: &PeView<'_>,
    imports: &ImportTable<'_>,
    exports: &ExportTable<'_>,
    value: u32,
) -> Option<Symbol> {
    let va = Va(u64::from(value));
    let rva = image.va_to_rva(va)?;
    let kind = if imports.by_slot(rva).is_some() {
        SymbolKind::Import
    } else if exports.ordinals_at(rva).next().is_some() {
        SymbolKind::Export
    } else if image.section_at(rva)?.executable {
        SymbolKind::Code
    } else {
        SymbolKind::Data
    };
    Some(Symbol { va, kind })
}

impl Resolve for Presenter<'_, '_> {
    fn base(&self) -> u64 {
        self.image.image_base().0
    }

    fn symbol_work(&self) -> u64 {
        self.symbol_work
    }

    /// A search of the calls and a look at the summary found.
    fn result_work(&self) -> u64 {
        1 + searched(self.calls.len())
    }

    fn symbol(&self, value: u32) -> Option<Symbol> {
        classify(self.image, self.imports, self.exports, value)
    }

    fn result(&self, site: u32) -> Option<Gpr> {
        let index = self
            .calls
            .binary_search_by_key(&site, |call| call.site_rva)
            .ok()?;
        let result = self.solution.summary(index)?.result.0;
        // The effects give EAX or no result register, so a summary with more
        // than one is not made, and no test can reach this guard. It keeps
        // such a summary from naming one of them.
        (result.count_ones() == 1).then(|| result.trailing_zeros() as Gpr)
    }
}

/// The value of `location`, a register or part of one, in the registers of a
/// point, with the atoms of its set.
fn register_value(
    registers: &points::Registers,
    location: Location,
    sets: &dataflow::Sets,
) -> (dataflow::Value, [dataflow::Value; SET_ATOMS]) {
    match location {
        Location::Reg(reg) => {
            let mut atoms = [dataflow::Value::BOT; SET_ATOMS];
            for (slot, &atom) in atoms.iter_mut().zip(registers.atoms(reg)) {
                *slot = atom;
            }
            (registers.reg(reg), atoms)
        }
        Location::SubReg { reg, width, high } => {
            let part = match (width, high) {
                (Width::Word, _) => Part::Low16,
                (Width::Byte, false) => Part::Low8,
                (Width::Byte, true) => Part::High8,
            };
            let value = registers.reg(reg);
            let read = dataflow::read_part(value, part, sets);
            (read, [dataflow::Value::BOT; SET_ATOMS])
        }
        _ => (dataflow::Value::BOT, [dataflow::Value::BOT; SET_ATOMS]),
    }
}

/// The value that a query reads at a point, before its presentation.
#[derive(Debug, PartialEq)]
struct Found {
    value: dataflow::Value,
    atoms: [dataflow::Value; SET_ATOMS],
    /// Hypotheses of the answer besides those of the value, those of EBP
    /// for a position of the frame.
    extra: HypothesisSet,
}

/// The value of `location` in the registers of a point or in what the read
/// of its position found there. `None` for a position of the frame where
/// EBP is no address of the frame.
fn found_at(
    location: Location,
    read: Option<Read>,
    registers: &points::Registers,
    sets: &dataflow::Sets,
) -> Result<Option<Found>, CfgError> {
    let found = |value, atoms, extra| {
        Ok(Some(Found {
            value,
            atoms,
            extra,
        }))
    };
    match (location, read) {
        (_, None) => {
            let (value, atoms) = register_value(registers, location, sets);
            found(value, atoms, HypothesisSet::EMPTY)
        }
        (_, Some(Read::NoFrame)) => Ok(None),
        (Location::Frame(_), Some(Read::Slot { value, atoms })) => {
            found(value, atoms, registers.reg(EBP).hypotheses())
        }
        (_, Some(Read::Slot { value, atoms })) => found(value, atoms, HypothesisSet::EMPTY),
        (_, Some(Read::Absent)) => {
            Err(CfgError::Internal("a position of a reached point not read"))
        }
    }
}

/// Work of a part of a register besides its presentation, the known bits of
/// a set, paid before they are read.
const PART_WORK: u64 = SET_ATOMS as u64;

/// The points of a function once replayed, by the fields of [`Buffers`].
#[derive(Clone, Copy)]
pub(crate) struct Placed<'b> {
    vas: &'b [Va],
    located: &'b [Located],
    states: &'b [Option<points::PointStates>],
    reads: &'b [Read],
}

impl<'b> Placed<'b> {
    fn of(buffers: &'b Buffers) -> Self {
        Self {
            vas: &buffers.vas,
            located: &buffers.located,
            states: &buffers.states,
            reads: &buffers.reads,
        }
    }
}

/// The answers of `queries` from the states at the located points and the
/// positions read there, each paid before it is formed. A refusal takes
/// back the answers of the function already formed.
fn points_into(
    queries: &[ValueQuery],
    points: Placed<'_>,
    resolve: &Presenter<'_, '_>,
    solution: &Solution,
    cfg: &mut CfgBudget<'_>,
    out: &mut Vec<ValueAnswer>,
) -> Result<Formed, CfgError> {
    let Placed {
        vas,
        located,
        states,
        reads,
    } = points;
    let program = solution.program();
    let start = out.len();
    if let Err(stop) = cfg.charge_work(solution.summaries().len() as u64, WorkKind::Query) {
        return Ok(Err(Exhaustion::Cfg(stop.resource())));
    }
    // Why a value is not known when a limit left out some of what a callee does.
    let cut = solution.summaries().iter().find_map(|one| one.left.cut());
    let mut next_read = 0usize;
    for query in queries {
        let at = vas
            .binary_search(&query.point.va())
            .map_err(|_| CfgError::Internal("a point that was not placed"))?;
        let read = match position(query.location) {
            Some(_) => {
                let read = reads
                    .get(next_read)
                    .copied()
                    .ok_or(CfgError::Internal("a position that was not listed"))?;
                next_read += 1;
                Some(read)
            }
            None => None,
        };
        let not = |cause| match settled(cause, program) {
            Ok(cause) => without(query, Evidence::NotAnalyzed(cause)),
            Err(cause) => without(query, Evidence::Degraded(cause)),
        };
        let Located::Start { control, .. } = located[at] else {
            out.push(match located[at] {
                Located::Inside => not(NotAnalyzed::InsideInstruction),
                _ => not(NotAnalyzed::NotInFlow),
            });
            continue;
        };
        let point = states[at].ok_or(CfgError::Internal("a placed point without state"))?;
        let side = follows(query.point, control);
        let registers = match side.map(|after| if after { point.after } else { point.before }) {
            _ if !query.location.is_valid() => {
                out.push(not(NotAnalyzed::InvalidRegister));
                continue;
            }
            Err(cause) => {
                out.push(not(cause));
                continue;
            }
            Ok(registers) if !registers.reached() => {
                out.push(not(NotAnalyzed::Unreached));
                continue;
            }
            Ok(registers) => registers,
        };
        // A part of a register reads the known bits of a set, paid first.
        if matches!(query.location, Location::SubReg { .. })
            && let Err(stop) = cfg.charge_work(PART_WORK, WorkKind::Query)
        {
            out.truncate(start);
            return Ok(Err(Exhaustion::Cfg(stop.resource())));
        }
        let ebp = registers.reg(EBP);
        let Found {
            value,
            atoms,
            extra,
        } = match found_at(query.location, read, &registers, solution.sets()) {
            Ok(Some(located)) => located,
            Ok(None) => {
                out.push(not(NotAnalyzed::NoFrame));
                continue;
            }
            Err(error) => return Err(error),
        };
        let count = atoms.iter().take_while(|atom| !atom.is_bot()).count();
        let work = present_work(value, &atoms[..count], resolve);
        if let Err(stop) = cfg.charge_work(work, WorkKind::Query) {
            out.truncate(start);
            return Ok(Err(Exhaustion::Cfg(stop.resource())));
        }
        let answer = match present(value, &atoms[..count], ebp, extra, resolve) {
            Some((found, hypotheses)) => match cut {
                Some(limit) if found == Value::Top(TopCause::Any) => {
                    without(query, Evidence::Incomplete(Exhaustion::Cfg(limit)))
                }
                _ => ValueAnswer::proven(found, hypotheses, registers.reach_hypotheses())
                    .supposing(program),
            },
            None => not(NotAnalyzed::Unreached),
        };
        out.push(answer);
    }
    Ok(Ok(()))
}

/// The doubt that `program` settles in the flow of a function analysed under it. An answer without
/// a value is read without what it supposes, so a constructor keeps the doubt where the reason
/// would say that no execution gets there.
pub(crate) fn doubt(program: ProgramSet) -> Option<DegradeCause> {
    (!program.is_empty()).then_some(DegradeCause::FrameOrphans)
}

/// Why a point has no answer in a flow analysed under `program`.
fn settled(cause: NotAnalyzed, program: ProgramSet) -> Result<NotAnalyzed, DegradeCause> {
    match doubt(program) {
        Some(doubt) if cause == NotAnalyzed::Unreached => Err(doubt),
        _ => Ok(cause),
    }
}

/// Whether `point` is the one after its instruction, which passes the control as `control` says,
/// or why the point does not exist.
fn follows(point: Point, control: FlowControl) -> Result<bool, NotAnalyzed> {
    match point {
        Point::Before(_) => Ok(false),
        Point::After(_) if continues(control) => Ok(true),
        Point::AfterCall(_) if calls(control) => Ok(true),
        Point::AfterCall(_) => Err(NotAnalyzed::NotCall),
        Point::After(_) => Err(NotAnalyzed::OnBranch),
    }
}

/// Whether the instruction is a call.
fn calls(control: FlowControl) -> bool {
    matches!(control, FlowControl::Call | FlowControl::IndirectCall)
}

/// Whether the instruction goes on to the next one, alone or past a call.
fn continues(control: FlowControl) -> bool {
    matches!(
        control,
        FlowControl::Next | FlowControl::Call | FlowControl::IndirectCall
    )
}
