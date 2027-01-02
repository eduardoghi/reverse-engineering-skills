//! Which instruction left the value of a register at a point.
//!
//! [`crate::analysis::Analysis::definitions`] asks it apart from the values. The answer comes
//! from a pass of its own over the flow that the dataflow solved ([`crate::dataflow::DefSite`]
//! tells what a definition is), so it exists also where the value has no name, as one loaded
//! through an address that may be in the frame. A function without a kept solution is first
//! analysed as for a value of it, and refused as that value is. The pass changes no value and
//! no evidence, and a quota that stops it leaves no mark on the function.
//!
//! [`crate::analysis::Analysis::definitions_and_loads`] gives in the same pass the definitions of
//! the register that each load of the answers reads through ([`Load`]), such as the object that
//! a call through a table read the table from.

use super::trace::{AskedValue, Lists, Refusal, Trace};
use super::{
    Buffers, Location, NotAnalyzed, OPTIONS, Point, ValueQuery, ValueSession, answer_function,
    evidence, follows, grow, settled,
};
use crate::Va;
use crate::abi::managed_type;
use crate::analysis::FlowTables;
use crate::cfg::{
    CfgBudget, CfgError, CfgStop, Flow, FlowCache, FlowOptions, RelocationIndex, search_work,
};
use crate::dataflow::points::Located;
use crate::dataflow::{
    Asked, Closing, DataflowResult, Defined, DefinitionBuffers, Definitions, DegradeCause, EAX,
    FlowEvidence, GPRS, Gpr, Hypothesis, HypothesisSet, Listing, Past, Pointed, Positions,
    Reaching, Solution, Unobserved, Wants, most_loads,
};
use crate::locate::Exhaustion;
use crate::program::ProgramSet;

/// The definitions of `reg` at `point` of the function that starts at `function`, for the
/// executions that start there.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct DefinitionQuery {
    pub function: Va,
    pub point: Point,
    pub reg: Gpr,
}

impl Ord for DefinitionQuery {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (self.function, self.point.va(), self.point, self.reg).cmp(&(
            other.function,
            other.point.va(),
            other.point,
            other.reg,
        ))
    }
}

impl PartialOrd for DefinitionQuery {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// How far the definitions of an answer may be trusted.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DefEvidence {
    /// The flow is exact and some execution reaches the point.
    Proven {
        /// The hypotheses of the calls that kept the register since a definition of the
        /// answer. If one is false, the call may be the definition. None for an unknown
        /// definition.
        values: HypothesisSet,
        /// `Returns` when the point, and so what is defined there, is reached only if a call
        /// that may not return returns.
        reach: HypothesisSet,
        /// What the answer supposes about the program that will run. The registers of one flow
        /// suppose nothing, but in a class constructor
        /// ([`crate::program::Supposition::ConstructorFrame`]).
        program: ProgramSet,
    },
    /// The flow or its final states do not allow facts.
    Degraded(DegradeCause),
    /// A quota stopped the flow, the effects of its calls, the dataflow or the pass.
    Incomplete(Exhaustion),
    NotAnalyzed(NotAnalyzed),
}

/// The answer to one [`DefinitionQuery`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DefinitionAnswer {
    definitions: Option<Definitions>,
    evidence: DefEvidence,
}

impl DefinitionAnswer {
    /// What the pass found in a flow whose analysis supposes `program`.
    fn proven(found: &Defined, program: ProgramSet) -> Self {
        Self {
            definitions: Some(found.definitions),
            evidence: DefEvidence::Proven {
                values: found.values,
                reach: if found.needs_return {
                    HypothesisSet::of(Hypothesis::Returns)
                } else {
                    HypothesisSet::EMPTY
                },
                program,
            },
        }
    }

    /// What a list has of the register asked, or why it has nothing.
    pub(super) fn listed(&self) -> Result<AskedValue, Refusal> {
        match self.evidence {
            DefEvidence::Proven {
                values,
                reach,
                program,
            } => Ok(AskedValue {
                read: Reaching {
                    from: self.definitions.unwrap_or(Definitions::Unknown),
                    values,
                },
                reach,
                program,
            }),
            DefEvidence::Degraded(cause) => Err(Refusal::Degraded(cause)),
            DefEvidence::Incomplete(cause) => Err(Refusal::Incomplete(cause)),
            DefEvidence::NotAnalyzed(cause) => Err(Refusal::NotAnalyzed(cause)),
        }
    }

    pub(super) fn without(evidence: DefEvidence) -> Self {
        Self {
            definitions: None,
            evidence,
        }
    }

    pub fn evidence(&self) -> DefEvidence {
        self.evidence
    }

    /// The definitions, only when they are proven under no more than the hypotheses `values`
    /// and the suppositions `program`. Empty sets ask for a proof by the code alone, which still
    /// supposes what an exact flow does ([`crate::cfg::Flow::exhaustive`]). The reach of the
    /// point is apart, in the evidence.
    pub fn assert_under(&self, values: HypothesisSet, program: ProgramSet) -> Option<&Definitions> {
        match self.evidence {
            DefEvidence::Proven {
                values: needed,
                program: supposed,
                ..
            } if needed.is_subset(values) && supposed.is_subset(program) => {
                self.definitions.as_ref()
            }
            _ => None,
        }
    }
}

/// A definition of some answer that loads 32 bits from `[base+offset]`, `base` neither ESP nor
/// EBP.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Load {
    pub function: Va,
    /// The instruction, which the definition names.
    pub site: Va,
    pub base: Gpr,
    pub offset: i32,
    /// The answer to a query of `base` before the instruction.
    pub answer: DefinitionAnswer,
}

/// The answer to `query` without definitions, unless its register alone settles it.
fn without(query: &DefinitionQuery, evidence: DefEvidence) -> DefinitionAnswer {
    if usize::from(query.reg) < GPRS {
        DefinitionAnswer::without(evidence)
    } else {
        DefinitionAnswer::without(DefEvidence::NotAnalyzed(NotAnalyzed::InvalidRegister))
    }
}

/// The answer to `query` when a quota ended the queries before it.
pub(crate) fn unasked(query: &DefinitionQuery, cause: Exhaustion) -> DefinitionAnswer {
    without(query, DefEvidence::Incomplete(cause))
}

/// Answers `queries`, sorted, distinct and all of one function, into `out`, and with `loads`
/// follows the loads of the answers into it. Returns the cumulative quota that refused the
/// function now, if any.
#[allow(clippy::too_many_arguments)]
pub(crate) fn answer_definitions(
    session: &mut ValueSession,
    tables: &FlowTables<'_, '_>,
    cache: &mut FlowCache,
    cfg: &mut CfgBudget<'_>,
    queries: &[DefinitionQuery],
    buffers: &mut (Buffers, DefinitionBuffers),
    out: &mut Vec<DefinitionAnswer>,
    mut loads: Option<&mut Vec<Load>>,
) -> Result<Option<Exhaustion>, CfgError> {
    let Some(first) = queries.first() else {
        return Ok(None);
    };
    session.definitions.functions += 1;
    let (values, points) = buffers;
    points.follow = loads.is_some();
    let evidence = match solved(session, tables, cache, cfg, first.function, values)? {
        Ok(()) => match define(
            session, tables, cache, cfg, queries, points, &mut loads, None, None,
        )? {
            Ok(program) => {
                form(queries, points, program, out)?;
                return Ok(None);
            }
            Err(evidence) => {
                session.definitions.refused += 1;
                evidence
            }
        },
        Err(evidence) => evidence,
    };
    out.extend(queries.iter().map(|query| without(query, evidence)));
    Ok(match evidence {
        DefEvidence::Incomplete(exhaustion) if exhaustion.spent() => Some(exhaustion),
        _ => None,
    })
}

/// Bytes charged for one function whose places of the frame are kept, as for the entries of the
/// effects.
const POSITIONS_ENTRY: u64 = 2 * size_of::<(Va, Positions)>() as u64;

/// The buffers of the lists, kept from one function to the next.
pub(crate) struct TraceBuffers {
    points: (Buffers, DefinitionBuffers),
    closing: Closing,
    answers: Vec<DefinitionAnswer>,
    pub(crate) trace: Trace,
}

impl TraceBuffers {
    pub(crate) fn new() -> Self {
        Self {
            points: Default::default(),
            closing: Closing::default(),
            answers: Vec::new(),
            trace: Trace::empty(),
        }
    }
}

/// Puts in the trace of `buffers` the list of `queries`, sorted, distinct and all of one
/// function, or gives why there is none. With `past` it goes on through the places of the frame
/// that the dataflow lost, under those hypotheses and suppositions.
#[allow(clippy::too_many_arguments)]
pub(crate) fn trace_function(
    session: &mut ValueSession,
    tables: &FlowTables<'_, '_>,
    cache: &mut FlowCache,
    cfg: &mut CfgBudget<'_>,
    queries: &[DefinitionQuery],
    wants: &mut Wants<'_>,
    past: Option<(HypothesisSet, ProgramSet)>,
    buffers: &mut TraceBuffers,
) -> Result<Result<(), Refusal>, CfgError> {
    let Some(first) = queries.first() else {
        return Err(CfgError::Internal("a list without a question"));
    };
    session.definitions.functions += 1;
    let (values, points) = &mut buffers.points;
    points.follow = false;
    if let Err(evidence) = solved(session, tables, cache, cfg, first.function, values)? {
        return refused(evidence);
    }
    if past.is_some() {
        let work = search_work(session.positions.len());
        if let Err(error) = cfg.parent_mut().work(2 * work) {
            let cause = Exhaustion::Cfg(CfgStop::Budget(error).resource());
            return Ok(Err(Refusal::Incomplete(cause)));
        }
    }
    let relocations = match cfg.take_relocations(tables.image) {
        Ok(relocations) => relocations,
        Err(stop) => return Ok(Err(Refusal::Incomplete(Exhaustion::Cfg(stop.resource())))),
    };
    let list = Some((&mut buffers.closing, &relocations, wants));
    let mut positions = match past {
        Some(_) => session.positions.remove(&first.function),
        None => None,
    };
    let kept = positions.is_some();
    let found = positions.get_or_insert_default();
    let past = past.map(|(values, program)| (values, program, found));
    let run = define(
        session, tables, cache, cfg, queries, points, &mut None, list, past,
    );
    cfg.return_relocations(relocations);
    if let Some(positions) = positions.filter(|positions| !positions.is_empty()) {
        if !kept && let Err(error) = cfg.parent_mut().reserve(POSITIONS_ENTRY) {
            let cause = Exhaustion::Cfg(CfgStop::Budget(error).resource());
            return Ok(Err(Refusal::Incomplete(cause)));
        }
        session.positions.insert(first.function, positions);
    }
    let program = match run? {
        Ok(program) => program,
        Err(evidence) => {
            session.definitions.refused += 1;
            return refused(evidence);
        }
    };
    let answers = &mut buffers.answers;
    answers.clear();
    let budget = cfg.parent_mut();
    let mut run = grow(budget, answers, queries.len());
    if run.is_ok() {
        form(queries, points, program, answers)?;
        let asked = answers.iter().map(DefinitionAnswer::listed);
        let Closing {
            origins,
            written,
            sources,
            changers,
            reached,
            objects,
            is_cut,
            ..
        } = &mut buffers.closing;
        run = buffers.trace.refill(
            first.function,
            &points.given,
            points.whole,
            changers,
            asked,
            origins,
            Lists {
                written,
                sources,
                reached,
                objects,
                is_cut: *is_cut,
            },
            budget,
        );
    }
    Ok(
        run.map_err(|error| {
            Refusal::Incomplete(Exhaustion::Cfg(CfgStop::Budget(error).resource()))
        }),
    )
}

fn refused(evidence: DefEvidence) -> Result<Result<(), Refusal>, CfgError> {
    match evidence.refusal() {
        Some(refusal) => Ok(Err(refusal)),
        None => Err(CfgError::Internal("a proof that is a refusal")),
    }
}

/// Has the effects of the calls of `function` prepared and its dataflow proven exact, the
/// solution kept if the cache holds it. Otherwise what a value of the function has instead of a
/// proof.
pub(super) fn solved(
    session: &mut ValueSession,
    tables: &FlowTables<'_, '_>,
    cache: &mut FlowCache,
    cfg: &mut CfgBudget<'_>,
    function: Va,
    buffers: &mut Buffers,
) -> Result<Result<(), DefEvidence>, CfgError> {
    if let Some(&exhaustion) = session.refused.get(&function) {
        return Ok(Err(DefEvidence::Incomplete(exhaustion)));
    }
    let (image, index, imports) = (tables.image, tables.index, tables.imports);
    match cache.get_with_fact(image, index, imports, function, FlowOptions::LOCATE, cfg) {
        Ok((_, Some(solution))) if solution.program().is_subset(session.accepted) => {
            return Ok(Ok(()));
        }
        // The query below gives the same refusal with its evidence.
        Ok(_) | Err(CfgError::Exhausted(_) | CfgError::InvalidStart) => {}
        Err(error) => return Err(error),
    }
    let entry = ValueQuery {
        function,
        point: Point::Before(function),
        location: Location::Reg(EAX),
    };
    let mut answer = Vec::with_capacity(1);
    answer_function(
        session,
        tables,
        cache,
        cfg,
        &[entry],
        buffers,
        &mut answer,
        false,
    )?;
    let evidence = answer
        .first()
        .ok_or(CfgError::Internal("a query without an answer"))?
        .evidence();
    Ok(match evidence {
        super::Evidence::Proven { .. } => Ok(()),
        super::Evidence::Degraded(cause) => Err(DefEvidence::Degraded(cause)),
        super::Evidence::Incomplete(exhaustion) => Err(DefEvidence::Incomplete(exhaustion)),
        super::Evidence::NotAnalyzed(cause) => Err(DefEvidence::NotAnalyzed(cause)),
    })
}

/// Where a session counts the functions whose solution the cache could not keep.
pub(super) type Again = fn(&mut ValueSession) -> &mut u64;

/// The flow of `function`, already solved, with its solution, the one of the cache or one made
/// again in `again`.
#[allow(clippy::too_many_arguments)]
pub(super) fn solution_of<'c>(
    session: &mut ValueSession,
    tables: &FlowTables<'_, '_>,
    cache: &'c mut FlowCache,
    cfg: &mut CfgBudget<'_>,
    function: Va,
    count: Again,
    again: &'c mut Option<Solution>,
) -> Result<Result<(&'c Flow, &'c Solution), DefEvidence>, CfgError> {
    let refused = |exhaustion| Ok(Err(DefEvidence::Incomplete(exhaustion)));
    let (image, index, imports) = (tables.image, tables.index, tables.imports);
    let got = cache.get_with_fact(image, index, imports, function, FlowOptions::LOCATE, cfg);
    let (flow, kept) = match got {
        Ok(found) => found,
        Err(CfgError::Exhausted(resource)) => return refused(Exhaustion::Cfg(resource)),
        Err(error) => return Err(error),
    };
    if let Some(solution) = kept {
        return Ok(Ok((flow, solution)));
    }
    *count(session) += 1;
    // The frame of a constructor is not kept with its flow. Any other evidence is that of the
    // analysis below.
    let frame = match evidence(session.accepted, tables, cfg, flow)? {
        (FlowEvidence::Incomplete(exhaustion), _) => return refused(exhaustion),
        (_, frame) => frame,
    };
    let (result, _) = session.effects.analyse_with(
        cfg,
        image,
        flow,
        frame,
        OPTIONS,
        &mut Unobserved,
        |_, _, _, _| (),
    )?;
    match result {
        DataflowResult::Exact(solution) => Ok(Ok((flow, again.insert(solution)))),
        DataflowResult::Incomplete(exhaustion) => refused(exhaustion),
        DataflowResult::Degraded { .. } => Err(CfgError::Internal(
            "an exact flow solved again is not exact",
        )),
    }
}

/// Runs the pass for `queries` into `points`, over a function already solved, and gives what the
/// solution supposes about the program.
#[allow(clippy::too_many_arguments)]
fn define(
    session: &mut ValueSession,
    tables: &FlowTables<'_, '_>,
    cache: &mut FlowCache,
    cfg: &mut CfgBudget<'_>,
    queries: &[DefinitionQuery],
    points: &mut DefinitionBuffers,
    loads: &mut Option<&mut Vec<Load>>,
    list: Option<(&mut Closing, &RelocationIndex, &mut Wants<'_>)>,
    past: Option<(HypothesisSet, ProgramSet, &mut Positions)>,
) -> Result<Result<ProgramSet, DefEvidence>, CfgError> {
    let refused = |exhaustion| Ok(Err(DefEvidence::Incomplete(exhaustion)));
    if let Err(error) = place(cfg, queries, points) {
        return refused(Exhaustion::Cfg(CfgStop::Budget(error).resource()));
    }
    let mut again = None;
    let function = queries[0].function;
    let count: Again = |session| &mut session.definitions.analysed_again;
    let solved = solution_of(session, tables, cache, cfg, function, count, &mut again)?;
    let (flow, solution) = match solved {
        Ok(found) => found,
        Err(evidence) => return Ok(Err(evidence)),
    };
    let image = tables.image;
    let program = solution.program();
    points.given.clear();
    points.whole = solution.whole();
    if list.is_some() {
        let base = tables.image.image_base().0;
        let each = 1 + search_work(flow.calls.len());
        let paid = cfg.parent_mut().work(queries.len() as u64 * each);
        let grown = paid.and_then(|()| grow(cfg.parent_mut(), &mut points.given, queries.len()));
        if let Err(error) = grown {
            return refused(Exhaustion::Cfg(CfgStop::Budget(error).resource()));
        }
        points
            .given
            .extend(queries.iter().map(|query| match query.point {
                Point::Before(site) => solution.given_at(flow, (site.0 - base) as u32),
                _ => Pointed::default(),
            }));
    }
    let stats = &mut session.locals;
    let effects = &session.effects;
    let types = |at| managed_type(image, tables.imports, at);
    let past = past.map(|(values, program, positions)| Past {
        values,
        program,
        positions,
        stats,
        effects,
        types: &types,
    });
    let closing = list.map(|(closing, relocations, wants)| Listing {
        closing,
        relocations,
        wants,
        past,
    });
    let run =
        solution.definitions_at(cfg, image, flow, points, closing, &mut session.definitions)?;
    if let Err(exhaustion) = run {
        return refused(exhaustion);
    }
    let Some(loads) = loads else {
        return Ok(Ok(program));
    };
    let parent = cfg.parent_mut();
    if let Err(error) = parent
        .work(points.loads.len() as u64)
        .and_then(|()| grow(parent, loads, loads.len() + points.loads.len()))
    {
        return refused(Exhaustion::Cfg(CfgStop::Budget(error).resource()));
    }
    loads.extend(points.loads.iter().map(|load| Load {
        function,
        site: load.site,
        base: load.base,
        offset: load.offset,
        answer: DefinitionAnswer::proven(&load.found, program),
    }));
    Ok(Ok(program))
}

/// Lists in `points` the addresses and the registers of `queries`, the buffers grown and the
/// pass paid first.
fn place(
    cfg: &mut CfgBudget<'_>,
    queries: &[DefinitionQuery],
    points: &mut DefinitionBuffers,
) -> crate::Result<()> {
    let parent = cfg.parent_mut();
    let len = queries.len();
    parent.work(2 * len as u64)?;
    grow(parent, &mut points.vas, len)?;
    grow(parent, &mut points.located, len)?;
    grow(parent, &mut points.asked, len)?;
    grow(parent, &mut points.found, len)?;
    if points.follow {
        grow(parent, &mut points.loads, most_loads(len))?;
    }
    points.vas.clear();
    points.asked.clear();
    for query in queries {
        if points.vas.last() != Some(&query.point.va()) {
            points.vas.push(query.point.va());
        }
        // An invalid register reads nothing and is refused when the answer is formed.
        points.asked.push(Asked {
            point: points.vas.len() as u32 - 1,
            after: query.point.follows(),
            reg: query.reg.min(GPRS as Gpr - 1),
        });
    }
    points.located.clear();
    points.located.resize(points.vas.len(), Located::Absent);
    points.found.clear();
    points.found.resize(len, None);
    points.loads.clear();
    Ok(())
}

/// The answers of `queries` from what the pass found, whose forming the pass already charged, in a
/// flow whose analysis supposes `program`.
fn form(
    queries: &[DefinitionQuery],
    points: &DefinitionBuffers,
    program: ProgramSet,
    out: &mut Vec<DefinitionAnswer>,
) -> Result<(), CfgError> {
    for ((query, asked), found) in queries.iter().zip(&points.asked).zip(&points.found) {
        let not = |cause| match settled(cause, program) {
            Ok(cause) => without(query, DefEvidence::NotAnalyzed(cause)),
            Err(cause) => without(query, DefEvidence::Degraded(cause)),
        };
        out.push(match (points.located[asked.point as usize], found) {
            (Located::Inside, _) => not(NotAnalyzed::InsideInstruction),
            (Located::Absent, _) => not(NotAnalyzed::NotInFlow),
            _ if usize::from(query.reg) >= GPRS => not(NotAnalyzed::InvalidRegister),
            (Located::Start { control, .. }, found) => match (follows(query.point, control), found)
            {
                (Err(cause), _) => not(cause),
                (Ok(_), None) => not(NotAnalyzed::Unreached),
                (Ok(_), Some(found)) => DefinitionAnswer::proven(found, program),
            },
        });
    }
    Ok(())
}
