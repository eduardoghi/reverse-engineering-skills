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

pub use answer::{Evidence, NotAnalyzed, TopCause, Value, ValueAnswer};
pub use query::{Location, Point, ValueQuery};

use crate::PeView;
use crate::abi::{BodyReader, EffectCache, shared};
use crate::analysis::FlowTables;
use crate::cfg::{
    CallRef, CfgBudget, CfgError, CfgStop, Flow, FlowCache, FlowKey, FlowOptions, WorkKind,
};
pub(crate) use crate::dataflow::points::Buffers;
use crate::dataflow::points::{self, Finder, Located};
use crate::dataflow::{
    self, DataflowOptions, DataflowResult, FlowEvidence, GPRS, Observe, Solution, VisitOrder,
};
use crate::locate::Exhaustion;
use crate::x86::{FlowControl, Instruction};

/// Distinct queries of a batch. Fixed, since the query where a quota stops
/// the batches depends on it.
pub const VALUE_BATCH: usize = 128;

/// Work per call of the three passes over the calls of a function.
const CALL_SCAN_WORK: u64 = 3;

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
}

/// What the value queries keep in a session.
pub(crate) struct ValueSession {
    pub(crate) effects: EffectCache,
    /// The quota of the session that ended the batches of a query. Every
    /// later query is answered with it.
    pub(crate) stop: Option<Exhaustion>,
    pub(crate) stats: ValueStats,
    /// The calls of a function that still need preparation.
    calls: Vec<CallRef>,
}

impl ValueSession {
    pub(crate) fn new() -> Self {
        Self {
            effects: EffectCache::new(),
            stop: None,
            stats: ValueStats::default(),
            calls: Vec::new(),
        }
    }
}

/// The decoding of the analysis, seen by the merge that places the points
/// and by the reader of the body.
struct Fused<'v, 'f> {
    finder: Finder<'v>,
    reader: BodyReader<'f>,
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
/// and then by the address of the point.
/// Returns the quota of the session that refused one of them, if any.
pub(crate) fn answer_function(
    session: &mut ValueSession,
    tables: &FlowTables<'_, '_>,
    cache: &mut FlowCache,
    cfg: &mut CfgBudget<'_>,
    queries: &[ValueQuery],
    buffers: &mut Buffers,
    out: &mut Vec<ValueAnswer>,
) -> Result<Option<Exhaustion>, CfgError> {
    let all = |out: &mut Vec<ValueAnswer>, evidence: Evidence| {
        out.extend(queries.iter().map(|query| without(query, evidence)));
    };
    let refuse = |out: &mut Vec<ValueAnswer>,
                  exhaustion: Exhaustion|
     -> Result<Option<Exhaustion>, CfgError> {
        all(out, Evidence::Incomplete(exhaustion));
        Ok(match exhaustion {
            Exhaustion::Cfg(resource) if shared(resource) => Some(exhaustion),
            _ => None,
        })
    };
    let Some(first) = queries.first() else {
        return Ok(None);
    };
    let function = first.function;
    let (image, index, imports) = (tables.image, tables.index, tables.imports);
    session.stats.functions += 1;

    // The points, sorted and distinct, in buffers that grow with a charge.
    let points = 1 + queries
        .windows(2)
        .filter(|pair| pair[0].point.va() != pair[1].point.va())
        .count();
    if points > buffers.vas.capacity() {
        let capacity = points.max(buffers.vas.capacity() * 2);
        let parent = cfg.parent_mut();
        let grown = parent
            .allocate(&mut buffers.vas, capacity)
            .and_then(|()| parent.allocate(&mut buffers.located, capacity))
            .and_then(|()| parent.allocate(&mut buffers.states, capacity))
            .and_then(|()| parent.allocate(&mut buffers.scratch, capacity));
        if let Err(error) = grown {
            return refuse(out, Exhaustion::Cfg(CfgStop::Budget(error).resource()));
        }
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
        Err(CfgError::Exhausted(resource)) => return refuse(out, Exhaustion::Cfg(resource)),
        Err(CfgError::InvalidStart) => {
            all(out, Evidence::NotAnalyzed(NotAnalyzed::InvalidStart));
            return Ok(None);
        }
        Err(error) => return Err(error),
    };
    match dataflow::flow_evidence(flow) {
        FlowEvidence::Exact => {}
        FlowEvidence::Degraded(cause) => {
            all(out, Evidence::Degraded(cause));
            return Ok(None);
        }
        FlowEvidence::Incomplete(exhaustion) => return refuse(out, exhaustion),
    }

    if let Some(solution) = fact {
        session.stats.facts_reused += 1;
        let (work, redecode) = (cfg.session_work(), cfg.redecode_work());
        let placed = solution.states_at(cfg, image, flow, buffers);
        session.stats.point_work += cfg.session_work() - work;
        session.stats.point_redecode += cfg.redecode_work() - redecode;
        if let Err(exhaustion) = placed? {
            return refuse(out, exhaustion);
        }
        return points_into(queries, buffers, out).map(|()| None);
    }

    // Three passes over the calls, two to list the targets not prepared yet
    // and one for the quota that their effects owe.
    let work = cfg.session_work();
    let scanned = cfg.charge_work(
        CALL_SCAN_WORK.saturating_mul(flow.calls.len() as u64),
        WorkKind::Query,
    );
    session.stats.prepare_work += cfg.session_work() - work;
    if let Err(stop) = scanned {
        return refuse(out, Exhaustion::Cfg(stop.resource()));
    }
    let needed = flow
        .calls
        .iter()
        .filter(|call| session.effects.needs(call))
        .count();
    let flow = if needed == 0 && session.effects.image().is_some() {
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
            return refuse(out, Exhaustion::Cfg(CfgStop::Budget(error).resource()));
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
            .prepare(image, index, imports, cache, cfg, &session.calls);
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
            Err(CfgError::Exhausted(resource)) => return refuse(out, Exhaustion::Cfg(resource)),
            Err(error) => return Err(error),
        };
        match dataflow::flow_evidence(flow) {
            FlowEvidence::Exact => {}
            FlowEvidence::Degraded(_) => {
                return Err(CfgError::Internal("an exact flow built again is not exact"));
            }
            FlowEvidence::Incomplete(exhaustion) => return refuse(out, exhaustion),
        }
        flow
    };
    if let Some(exhaustion) = session.effects.refusal_of(&flow.calls)? {
        return refuse(out, exhaustion);
    }

    let (work, redecode) = (cfg.session_work(), cfg.redecode_work());
    let analysed = analyse(session, image, flow, cfg, buffers);
    let (verdict, kept) = match analysed {
        Ok(Ok(solution)) => (Ok(Ok(())), cache.keep_fact(cfg, solution)),
        Ok(Err(evidence)) => (Ok(Err(evidence)), false),
        Err(error) => (Err(error), false),
    };
    session.stats.analyses += 1;
    session.stats.facts_kept += u64::from(kept);
    session.stats.analysis_work += cfg.session_work() - work;
    session.stats.analysis_redecode += cfg.redecode_work() - redecode;
    match verdict? {
        Ok(()) => points_into(queries, buffers, out).map(|()| None),
        Err(evidence @ Evidence::Degraded(_)) => {
            all(out, evidence);
            Ok(None)
        }
        Err(Evidence::Incomplete(exhaustion)) => refuse(out, exhaustion),
        Err(_) => Err(CfgError::Internal("an analysis without a verdict")),
    }
}

/// The dataflow of the exact `flow`, with the states at the points of
/// `buffers` and the body of the function, which the effects keep. The
/// solution, or the evidence of every answer when it has none.
fn analyse(
    session: &mut ValueSession,
    image: &PeView<'_>,
    flow: &Flow,
    cfg: &mut CfgBudget<'_>,
    buffers: &mut Buffers,
) -> Result<Result<Solution, Evidence>, CfgError> {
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
        return Ok(Err(Evidence::Incomplete(Exhaustion::Cfg(stop.resource()))));
    }
    let mut observer = Fused {
        finder: Finder::new(vas, located),
        reader: BodyReader::new(flow),
    };
    let analysed = session.effects.analyse_with(
        cfg,
        image,
        flow,
        OPTIONS,
        &mut observer,
        |budget, program, solution, observer| {
            points::replay(
                budget,
                program,
                solution,
                observer.finder.located(),
                states,
                scratch,
            )
        },
    );
    // The body is read when the analysis decoded every block, whatever it
    // found after.
    let Fused { reader, .. } = observer;
    if reader.complete() {
        let facts = reader.finish()?;
        session.effects.keep_body(image, flow, facts, cfg);
    }
    Ok(match analysed? {
        (DataflowResult::Exact(solution), Some(Ok(()))) => Ok(solution),
        (DataflowResult::Exact(_), Some(Err(exhaustion))) => Err(Evidence::Incomplete(exhaustion)),
        (DataflowResult::Exact(_), None) => {
            return Err(CfgError::Internal("an exact result without its points"));
        }
        (DataflowResult::Degraded { cause, .. }, _) => Err(Evidence::Degraded(cause)),
        (DataflowResult::Incomplete(exhaustion), _) => Err(Evidence::Incomplete(exhaustion)),
    })
}

/// The answers of `queries` from the states at the located points.
fn points_into(
    queries: &[ValueQuery],
    points: &Buffers,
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
                        match Value::of(value.kind()) {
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
