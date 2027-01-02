//! What last changed the stack position that a load reads, asked alone, for the tests.
//!
//! The answer comes from a pass of its own over the flow that the dataflow solved
//! ([`crate::dataflow::frame`]), so it exists also where the value is unknown. A function without a
//! kept solution is first analysed as for a value of it, and refused as that value is. The pass
//! changes no value and no evidence, and a quota that stops it leaves no mark on the function.

use super::definition::{Again, DefEvidence, solution_of, solved};
use super::{Buffers, NotAnalyzed, ValueSession, grow, settled};
use crate::Va;
use crate::abi::{EffectCache, managed_type};
use crate::analysis::FlowTables;
use crate::cfg::{CfgBudget, CfgError, CfgStop, FaultSite, Flow, FlowCache};
use crate::dataflow::frame::cleanup::{Managed, Managing};
use crate::dataflow::frame::{Few, Leaf, Local, LocalBuffers, LocalRead, LocalSite};
use crate::dataflow::points::Located;
use crate::dataflow::{Hypothesis, HypothesisSet};
use crate::locate::Exhaustion;
use crate::program::ProgramSet;

/// What the load of four bytes at `load` finds in the function that starts at `function`, for
/// the executions that start there.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct LocalQuery {
    pub function: Va,
    pub load: Va,
}

/// Why there is no answer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum LocalRefusal {
    /// The function or the place has none.
    Evidence(DefEvidence),
    /// The instruction reads no four bytes at a position that the dataflow knows.
    Unplaced,
    /// The function writes a segment register, so nothing is known of its frame.
    Segments,
}

/// The answer to one [`LocalQuery`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct LocalAnswer {
    found: Result<Local, LocalRefusal>,
    /// What the analysis of the function supposes.
    program: ProgramSet,
}

impl LocalAnswer {
    fn without(refusal: LocalRefusal) -> Self {
        LocalAnswer {
            found: Err(refusal),
            program: ProgramSet::EMPTY,
        }
    }

    /// The answer when a quota ended the queries before this one.
    pub(crate) fn unasked(cause: Exhaustion) -> Self {
        LocalAnswer::without(LocalRefusal::Evidence(DefEvidence::Incomplete(cause)))
    }

    pub(crate) fn refusal(&self) -> Option<LocalRefusal> {
        self.found.err()
    }

    /// The offset of the position from the entry stack pointer.
    pub(crate) fn position(&self) -> Option<i32> {
        self.found.ok().map(|found| found.position)
    }

    fn evidence_of<T>(&self, few: &Few<T>) -> DefEvidence {
        DefEvidence::Proven {
            values: few.rest.hypotheses,
            reach: match few.rest.needs_return {
                true => HypothesisSet::of(Hypothesis::Returns),
                false => HypothesisSet::EMPTY,
            },
            program: self.program.union(few.rest.program),
        }
    }

    /// What the definitions rest on.
    pub(crate) fn evidence(&self) -> DefEvidence {
        match &self.found {
            Ok(found) => self.evidence_of(&found.sites),
            Err(LocalRefusal::Evidence(evidence)) => *evidence,
            Err(LocalRefusal::Unplaced | LocalRefusal::Segments) => DefEvidence::Proven {
                values: HypothesisSet::EMPTY,
                reach: HypothesisSet::EMPTY,
                program: self.program,
            },
        }
    }

    /// What the leaves rest on, or the quota that stopped the search for them.
    pub(crate) fn leaves_evidence(&self) -> DefEvidence {
        match self.found.map(|found| found.leaves) {
            Ok(Ok(leaves)) => self.evidence_of(&leaves),
            Ok(Err(exhaustion)) => DefEvidence::Incomplete(exhaustion),
            Err(_) => self.evidence(),
        }
    }

    /// The definitions, only when they are proven under no more than the hypotheses `values` and
    /// the suppositions `program`. The reach of the load is apart, in the evidence.
    pub(crate) fn assert_under(
        &self,
        values: HypothesisSet,
        program: ProgramSet,
    ) -> Option<&Few<LocalSite>> {
        let found = self.found.as_ref().ok()?;
        self.accepts(&found.sites, values, program)
    }

    /// The same of where the value came from.
    pub(crate) fn leaves_under(
        &self,
        values: HypothesisSet,
        program: ProgramSet,
    ) -> Option<&Few<Leaf>> {
        let leaves = self.found.as_ref().ok()?.leaves.as_ref().ok()?;
        self.accepts(leaves, values, program)
    }

    fn accepts<'a, T>(
        &self,
        few: &'a Few<T>,
        values: HypothesisSet,
        program: ProgramSet,
    ) -> Option<&'a Few<T>> {
        let needed = self.program.union(few.rest.program);
        let accepted = few.rest.hypotheses.is_subset(values) && needed.is_subset(program);
        accepted.then_some(few)
    }
}

/// Answers `queries`, sorted, distinct and all of one function, into `out`. Returns the
/// cumulative quota that stopped any of them, the search for the leaves included. Nothing means
/// that no such quota ended here, and an answer that a limit of the function alone stopped says so
/// in its evidence.
pub(crate) fn answer_locals(
    session: &mut ValueSession,
    tables: &FlowTables<'_, '_>,
    cache: &mut FlowCache,
    cfg: &mut CfgBudget<'_>,
    queries: &[LocalQuery],
    buffers: &mut (Buffers, LocalBuffers),
    out: &mut Vec<LocalAnswer>,
) -> Result<Option<Exhaustion>, CfgError> {
    let Some(first) = queries.first() else {
        return Ok(None);
    };
    session.locals.functions += 1;
    let (values, points) = buffers;
    let found = match solved(session, tables, cache, cfg, first.function, values)? {
        Ok(()) => find(session, tables, cache, cfg, queries, points)?,
        Err(evidence) => Err(evidence),
    };
    let evidence = match found {
        Ok((program, part)) => {
            for (located, found) in points.located.iter().zip(&points.found) {
                out.push(form(*located, *found, program));
            }
            return Ok(part.filter(|exhaustion| exhaustion.spent()));
        }
        Err(evidence) => evidence,
    };
    let refused = LocalAnswer::without(LocalRefusal::Evidence(evidence));
    out.extend(queries.iter().map(|_| refused));
    Ok(match evidence {
        DefEvidence::Incomplete(exhaustion) if exhaustion.spent() => Some(exhaustion),
        _ => None,
    })
}

/// Runs the pass for `queries` into `points`, over a function already solved, and gives what the
/// solution supposes about the program, with the quota that stopped part of the answers.
fn find(
    session: &mut ValueSession,
    tables: &FlowTables<'_, '_>,
    cache: &mut FlowCache,
    cfg: &mut CfgBudget<'_>,
    queries: &[LocalQuery],
    points: &mut LocalBuffers,
) -> Result<Result<(ProgramSet, Option<Exhaustion>), DefEvidence>, CfgError> {
    let refused = |exhaustion| Ok(Err(DefEvidence::Incomplete(exhaustion)));
    if let Err(error) = place(cfg, queries, points) {
        return refused(Exhaustion::Cfg(CfgStop::Budget(error).resource()));
    }
    let mut again = None;
    let count: Again = |session| &mut session.locals.analysed_again;
    let function = queries[0].function;
    let solved = solution_of(session, tables, cache, cfg, function, count, &mut again)?;
    let (flow, solution) = match solved {
        Ok(found) => found,
        Err(evidence) => return Ok(Err(evidence)),
    };
    let image = tables.image;
    let calls = match managed_calls(&session.effects, flow, cfg) {
        Ok(calls) => calls,
        Err(exhaustion) => {
            session.locals.refused += 1;
            return refused(exhaustion);
        }
    };
    let managing = Managing {
        calls: &calls,
        types: &|at| managed_type(image, tables.imports, at),
    };
    let run = solution.locals_at(cfg, image, flow, managing, points, &mut session.locals);
    let held = size_of_val(&*calls) as u64;
    drop(calls);
    cfg.release_temp(held, FaultSite::DataflowTemp);
    let run = run?;
    session.locals.refused += u64::from(!matches!(run, Ok(None)));
    match run {
        Ok(part) => Ok(Ok((solution.program(), part))),
        Err(exhaustion) => refused(exhaustion),
    }
}

/// The calls of `flow` to the routines of managed values. The caller releases their bytes.
pub(super) fn managed_calls(
    effects: &EffectCache,
    flow: &Flow,
    cfg: &mut CfgBudget<'_>,
) -> Result<Vec<(u32, Managed)>, Exhaustion> {
    let quota = |stop: CfgStop| Exhaustion::Cfg(stop.resource());
    let count = effects.count_managed(flow, cfg).map_err(quota)?;
    let bytes = count * size_of::<(u32, Managed)>();
    cfg.reserve_temp(bytes as u64).map_err(quota)?;
    let mut calls = Vec::with_capacity(count);
    calls.extend(effects.managed_calls(flow));
    Ok(calls)
}

fn place(
    cfg: &mut CfgBudget<'_>,
    queries: &[LocalQuery],
    points: &mut LocalBuffers,
) -> crate::Result<()> {
    let parent = cfg.parent_mut();
    let len = queries.len();
    parent.work(2 * len as u64)?;
    points.vas.clear();
    points.located.clear();
    points.found.clear();
    grow(parent, &mut points.vas, len)?;
    grow(parent, &mut points.located, len)?;
    grow(parent, &mut points.found, len)?;
    points.vas.extend(queries.iter().map(|query| query.load));
    points.located.resize(len, Located::Absent);
    points.found.resize(len, None);
    Ok(())
}

/// The answer of a load. That nothing reaches it rests on what the solution supposes, as the
/// other queries say it ([`settled`]).
pub(super) fn form(located: Located, found: Option<LocalRead>, program: ProgramSet) -> LocalAnswer {
    let not = |cause| Err(LocalRefusal::Evidence(DefEvidence::NotAnalyzed(cause)));
    let found = match (located, found) {
        (Located::Inside, _) => not(NotAnalyzed::InsideInstruction),
        (Located::Absent, _) => not(NotAnalyzed::NotInFlow),
        (Located::Start { .. }, None | Some(LocalRead::Unreached)) => {
            match settled(NotAnalyzed::Unreached, program) {
                Ok(cause) => not(cause),
                Err(doubt) => Err(LocalRefusal::Evidence(DefEvidence::Degraded(doubt))),
            }
        }
        (_, Some(LocalRead::Unplaced)) => Err(LocalRefusal::Unplaced),
        (_, Some(LocalRead::Segments)) => Err(LocalRefusal::Segments),
        (_, Some(LocalRead::Stopped(exhaustion))) => {
            Err(LocalRefusal::Evidence(DefEvidence::Incomplete(exhaustion)))
        }
        (_, Some(LocalRead::Found(local))) => Ok(local),
    };
    LocalAnswer { found, program }
}
