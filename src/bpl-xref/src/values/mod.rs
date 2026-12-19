//! Values of registers at points of functions.
//!
//! A query names a function by its start, a point of its flow (before or
//! after an instruction) and a register ([`ValueQuery`]). The answer comes
//! from the local dataflow of the `FlowOptions::LOCATE` flow of the function,
//! with the effects of its calls from the session's [`EffectCache`], and its
//! evidence follows the flow ([`Evidence`]). Only a `Proven` answer may be
//! stated ([`ValueAnswer::assert`]).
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
//! `Incomplete`, since with more budget that call could have another effect
//! and the value another proof. So a `Proven` answer never changes with the
//! budget.

mod answer;
mod query;
#[cfg(test)]
mod tests;

pub use answer::{Atom, Atoms, Evidence, NotAnalyzed, TopCause, Value, ValueAnswer};
pub use query::{Location, Point, ValueQuery};

use crate::PeView;
use crate::Va;
use crate::abi::{BodyReader, EffectCache};
use crate::analysis::FlowTables;
use crate::cfg::{
    CallRef, CfgBudget, CfgError, CfgStop, Flow, FlowCache, FlowFailure, FlowKey, FlowOptions,
    FlowStatus, WorkKind,
};
pub(crate) use crate::dataflow::points::Buffers;
use crate::dataflow::points::{self, Finder, Located};
use crate::dataflow::{
    self, DataflowOptions, DataflowResult, DegradeCause, FlowEvidence, GPRS, KeptAtReturns,
    Observe, Solution, VisitOrder,
};
use crate::locate::Exhaustion;
use crate::x86::{FlowControl, Instruction};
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
    /// points and the points answered from a kept solution.
    pub flow_work: u64,
    pub prepare_work: u64,
    pub analysis_work: u64,
    pub point_work: u64,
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
    /// Refusals kept by the session, each given again to the later queries
    /// of its function.
    pub refusals_kept: u64,
}

/// What the value queries keep in a session.
pub(crate) struct ValueSession {
    pub(crate) effects: EffectCache,
    /// The quota that refused each function, given again to every later
    /// query of that function.
    refused: BTreeMap<Va, Exhaustion>,
    /// Whether the parent already paid for the next entry of `refused`.
    slot: bool,
    pub(crate) stats: ValueStats,
    /// The calls of a function that still need preparation.
    calls: Vec<CallRef>,
    /// The stubs of the try/finally frames of a function.
    stubs: Vec<u32>,
}

impl ValueSession {
    pub(crate) fn new() -> Self {
        Self {
            effects: EffectCache::new(),
            refused: BTreeMap::new(),
            slot: false,
            stats: ValueStats::default(),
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
    reader: BodyReader<'f>,
    replayed: bool,
    /// The proof of the registers the body keeps, on the program of the
    /// analysis, when the body needs its dataflow.
    proof: Option<Result<Option<KeptAtReturns>, Exhaustion>>,
}

impl Observe for Fused<'_, '_> {
    fn instruction(&mut self, block: usize, instruction: &Instruction) {
        self.finder.instruction(block, instruction);
        self.reader.instruction(block, instruction);
    }
}

/// The answer to `query` without a value, unless its location alone settles
/// it.
pub(crate) fn without(query: &ValueQuery, evidence: Evidence) -> ValueAnswer {
    match query.location {
        Location::Reg(reg) if usize::from(reg) >= GPRS => {
            ValueAnswer::without(Evidence::NotAnalyzed(NotAnalyzed::InvalidRegister))
        }
        _ => ValueAnswer::without(evidence),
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
    } += 1;
    debug_assert!(out[start..].iter().all(|answer| answer.assert().is_none()));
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

    // The points, sorted and distinct, in buffers that grow with a charge.
    let points = 1 + queries
        .windows(2)
        .filter(|pair| pair[0].point.va() != pair[1].point.va())
        .count();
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
    match dataflow::flow_evidence(flow) {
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
        return points_into(queries, buffers, image.image_base().0, out).map(|()| None);
    }

    // Three passes over the calls and the stubs of the try/finally frames,
    // each a search among the effects, two to list the targets not prepared
    // yet and one for the quota that their effects owe, after the
    // preparation adds at most one effect per call and two per stub.
    let calls = flow.calls.len();
    let stubs = EffectCache::finally_stubs(flow).count();
    let work = cfg.session_work();
    let scanned = cfg.charge_work(
        CALL_PASSES
            .saturating_mul(session.effects.search_work(calls + 2 * stubs))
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
    session.stubs.extend(EffectCache::finally_stubs(flow));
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
            .prepare(image, index, imports, cache, cfg, &session.calls)
            .and_then(|()| {
                session
                    .effects
                    .prepare_handlers(image, index, imports, cache, cfg, &session.stubs)
            });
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
        match dataflow::flow_evidence(flow) {
            FlowEvidence::Exact => {}
            FlowEvidence::Degraded(_) => {
                return Err(CfgError::Internal("an exact flow built again is not exact"));
            }
            FlowEvidence::Incomplete(exhaustion) => return refuse(out, exhaustion, Phase::Flow),
        }
        flow
    };
    if let Some(exhaustion) = session.effects.refusal_of(&flow.calls)? {
        return refuse(out, exhaustion, Phase::Effects);
    }
    if let Some(exhaustion) = session.effects.handler_refusal(&session.stubs)? {
        return refuse(out, exhaustion, Phase::Effects);
    }

    let (work, redecode) = (cfg.session_work(), cfg.redecode_work());
    let analysed = analyse(session, image, flow, cfg, buffers);
    let (verdict, kept) = match analysed {
        Ok(Ok(solution)) => (Ok(Ok(())), cache.keep_fact(cfg, solution)),
        Ok(Err(failed)) => (Ok(Err(failed)), false),
        Err(error) => (Err(error), false),
    };
    session.stats.analyses += 1;
    session.stats.facts_kept += u64::from(kept);
    session.stats.analysis_work += cfg.session_work() - work;
    session.stats.analysis_redecode += cfg.redecode_work() - redecode;
    match verdict? {
        Ok(()) => points_into(queries, buffers, image.image_base().0, out).map(|()| None),
        Err(Failed::Degraded(cause)) => {
            all(out, Evidence::Degraded(cause));
            Ok(None)
        }
        Err(Failed::Refused(exhaustion, phase)) => refuse(out, exhaustion, phase),
    }
}

/// Why an analysis gives no solution.
pub(crate) enum Failed {
    Degraded(DegradeCause),
    Refused(Exhaustion, Phase),
}

/// The dataflow of the exact `flow`, with the states at the points of
/// `buffers` and the body of the function, which the effects keep. The
/// solution, or why there is none. The merge pays for every instruction of
/// the flow before the analysis, which decodes each once.
pub(crate) fn analyse(
    session: &mut ValueSession,
    image: &PeView<'_>,
    flow: &Flow,
    cfg: &mut CfgBudget<'_>,
    buffers: &mut Buffers,
) -> Result<Result<Solution, Failed>, CfgError> {
    let Buffers {
        vas,
        located,
        states,
        scratch,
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
        reader: BodyReader::new(flow),
        replayed: false,
        proof: None,
    };
    let analysed = session.effects.analyse_with(
        cfg,
        image,
        flow,
        OPTIONS,
        &mut observer,
        |budget, program, solution, observer| {
            observer.replayed = true;
            let replayed = points::replay(
                budget,
                program,
                solution,
                observer.finder.located(),
                states,
                scratch,
            );
            if replayed.is_ok() && observer.reader.needs_dataflow() {
                observer.proof = dataflow::kept_in_program(budget, flow, program, solution);
            }
            replayed
        },
    );
    // The body is read when the analysis decoded every block, whatever it
    // found after.
    let Fused {
        finder,
        reader,
        replayed,
        proof,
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
    if reader.complete() {
        let needs_dataflow = reader.needs_dataflow();
        let facts = reader.finish()?;
        let found = match proof {
            Some(Ok(found)) => found,
            _ => None,
        };
        if !needs_dataflow || proof.is_some_and(|proof| proof.is_ok()) {
            let facts = crate::abi::with_proof(flow, facts, found);
            session.effects.keep_body(image, flow, facts, cfg);
        }
    }
    Ok(match analysed? {
        (DataflowResult::Exact(solution), Some(Ok(()))) => Ok(solution),
        (DataflowResult::Exact(_), Some(Err(exhaustion))) => Err(refused(exhaustion)),
        (DataflowResult::Exact(_), None) => {
            return Err(CfgError::Internal("an exact result without its points"));
        }
        (DataflowResult::Degraded { cause, .. }, _) => Err(Failed::Degraded(cause)),
        (DataflowResult::Incomplete(exhaustion), _) => Err(refused(exhaustion)),
    })
}

/// The answers of `queries` from the states at the located points.
fn points_into(
    queries: &[ValueQuery],
    points: &Buffers,
    base: u64,
    out: &mut Vec<ValueAnswer>,
) -> Result<(), CfgError> {
    let Buffers {
        vas,
        located,
        states,
        ..
    } = points;
    for query in queries {
        let at = vas
            .binary_search(&query.point.va())
            .map_err(|_| CfgError::Internal("a point that was not placed"))?;
        let not = |cause| without(query, Evidence::NotAnalyzed(cause));
        let answer = match located[at] {
            Located::Absent => not(NotAnalyzed::NotInFlow),
            Located::Inside => not(NotAnalyzed::InsideInstruction),
            Located::Start { control, .. } => {
                let point = states[at].ok_or(CfgError::Internal("a placed point without state"))?;
                let state = match query.point {
                    Point::Before(_) => Some(point.before),
                    Point::After(_) => continues(control).then_some(point.after),
                };
                match (state, query.location) {
                    (_, Location::Reg(reg)) if usize::from(reg) >= GPRS => {
                        not(NotAnalyzed::InvalidRegister)
                    }
                    (None, _) => not(NotAnalyzed::OnBranch),
                    (Some(state), _) if !state.reached() => not(NotAnalyzed::Unreached),
                    (Some(state), Location::Reg(reg)) => {
                        let value = state.reg(reg);
                        match Value::of(value.kind(), state.atoms(reg), base) {
                            Some(found) => ValueAnswer::proven(
                                found,
                                value.hypotheses(),
                                state.reach_hypotheses(),
                            ),
                            None => not(NotAnalyzed::Unreached),
                        }
                    }
                }
            }
        };
        out.push(answer);
    }
    Ok(())
}

/// Whether the instruction goes on to the next one, alone or past a call.
fn continues(control: FlowControl) -> bool {
    matches!(
        control,
        FlowControl::Next | FlowControl::Call | FlowControl::IndirectCall
    )
}
