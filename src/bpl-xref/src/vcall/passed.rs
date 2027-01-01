//! Of what class is what the callers of a function pass to it.
//!
//! A function that nothing names does not say what it receives, and the
//! branches to it do ([`Analysis::callers`]). The type of what it receives is
//! the join of those of the register right before each branch. A caller that
//! only hands on what it received undeclared is asked the same way, once for
//! each register, so callers that call one another end.
//!
//! The answer rests on what a closed list of callers supposes ([`CLOSED`]).
//! When the list is open, the callers found say only what the function may
//! receive, and [`Missing::EveryCaller`] is missing. One value without a type
//! leaves the function without one, whatever the others are, and ends the
//! search for it.
//!
//! The callers also deny. A type that comes from an incoming argument supposes, under
//! [`Hypothesis::NoAlias`], that no write through a pointer that the function received changes it, and
//! says which addresses would ([`Basis::changers`]). When a caller gives one of them, whatever the
//! function was asked for, the value has no type. All the callers are read for that, apart from what
//! they pass in each register, so that no answer depends on what else was asked.
//!
//! [`Hypothesis::NoAlias`]: crate::dataflow::Hypothesis::NoAlias

use std::collections::BTreeMap;

use super::flows::{Flows, Open};
use crate::abi::Target;
use crate::analysis::{Analysis, AnalysisError};
use crate::callers::{CLOSED, Caller, CallerState, EdgeKind, Param};
use crate::cfg::{CfgResource, search_work};
use crate::dataflow::{EAX, ESP, Gpr, HypothesisSet, Pointed};
use crate::denial::Denial;
use crate::images::ImageVa;
use crate::locate::Exhaustion;
use crate::program::ProgramSet;
use crate::sorting::sort_by_key;
use crate::types::{
    Basis, Handed, Missing, ObjectReader, Passed, Through, Type, TypeAnswer, TypeEvidence, Unknown,
};
use crate::values::{DefinitionQuery, Point, Refusal, TraceReader, Traced};
use crate::{Budget, Result, Va};

/// Functions whose lists are read before the answers that already have a value
/// without a type leave the search.
const FUNCTION_LOT: usize = 8;

/// Bytes charged for one function and register visited, as for the entries of
/// the effects.
const SEEN_ENTRY: u64 = 2 * size_of::<((Va, Option<Param>), u32)>() as u64;

/// Why the name of a function does not give the interface that it receives.
const NOT_GIVEN: &str = ", and no file given has its type by the unit and the name";
const SEVERAL: &str = ", and the files given have more than one type of that unit and name";

const UNDECLARED: TypeAnswer = TypeAnswer::unknown(Unknown::NoSignature);

/// The evidence of what only a pass of its own reads ([`LAST`](super::trace::second::LAST)).
const INTERFACE: TypeEvidence = TypeEvidence::Unknown(Unknown::Interface);
const CREATED: TypeEvidence = TypeEvidence::Unknown(Unknown::Created);

/// What one function receives in one register.
#[derive(Clone, Copy, Eq, PartialEq)]
struct Pair {
    function: Va,
    /// `None` for the addresses of its arguments that its callers give it, in any register.
    param: Option<Param>,
    /// The join of what was read so far.
    found: TypeAnswer,
    /// The first quota that left a part of it out.
    stopped: Option<Exhaustion>,
    branches: u32,
    first: Option<Va>,
    /// The variables that part of what was read comes from.
    through: Option<Through>,
    /// [`Passed::given`].
    given: Pointed,
    /// Whether its callers were asked for.
    asked: bool,
}

impl Pair {
    /// Whether a value without a type is among those that it can be. Nothing
    /// read later changes that.
    fn is_settled(&self) -> bool {
        self.found.hint().is_none()
    }

    /// Whether every list on the way of what it can be is closed, so that a call that enters one
    /// of them still changes the answer.
    fn is_closed(&self) -> bool {
        let is_open = matches!(self.found.evidence(), TypeEvidence::Candidate { missing, .. }
            if missing.contains(Missing::EveryCaller));
        self.asked && !self.is_settled() && self.stopped.is_none() && !is_open
    }
}

/// The register of a caller right before its branch to the function of a pair.
#[derive(Clone, Copy)]
struct Edge {
    query: DefinitionQuery,
    pair: u32,
}

/// The register that stands for the addresses of the arguments among those of [`Passed`].
fn reg_of(param: Option<Param>) -> Gpr {
    param.map_or(ESP, Param::reg)
}

/// What a caller hands `on` has no type if the callers `of` that caller give it one of `changers`.
#[derive(Clone, Copy)]
struct Check {
    of: u32,
    on: u32,
    changers: Pointed,
}

/// `upper` is a function that hands what it received on to `lower`.
#[derive(Clone, Copy)]
struct Hand {
    upper: u32,
    lower: u32,
}

#[derive(Default)]
struct Search {
    pairs: Vec<Pair>,
    seen: BTreeMap<(Va, Option<Param>), u32>,
    hands: Vec<Hand>,
    checks: Vec<Check>,
}

impl Search {
    fn pair(&mut self, function: Va, param: Option<Param>, budget: &mut Budget) -> Result<u32> {
        budget.work(search_work(self.seen.len()))?;
        if let Some(&at) = self.seen.get(&(function, param)) {
            return Ok(at);
        }
        let at = self.pairs.len() as u32;
        let pair = Pair {
            function,
            param,
            found: TypeAnswer::nothing(),
            stopped: None,
            branches: 0,
            first: None,
            through: None,
            given: Pointed::NONE,
            asked: false,
        };
        budget.push(&mut self.pairs, pair)?;
        budget.reserve(SEEN_ENTRY)?;
        self.seen.insert((function, param), at);
        Ok(at)
    }

    /// Adds to `edges` the branches of `callers`, the ones found for the pair at
    /// `at`, whose list is as `state` says.
    fn ask(
        &mut self,
        at: u32,
        state: CallerState,
        callers: &[Caller],
        edges: &mut Vec<Edge>,
        budget: &mut Budget,
    ) -> Result<()> {
        let pair = &mut self.pairs[at as usize];
        let supposed = pair.found.under(Basis::on(CLOSED));
        pair.found = match state {
            CallerState::Closed => supposed,
            CallerState::Open(_) => supposed.lacking(Missing::EveryCaller),
            CallerState::Refused(cause) => {
                pair.stopped = Some(cause);
                return Ok(());
            }
        };
        pair.branches = callers.len() as u32;
        pair.first = callers.first().map(|caller| caller.site);
        let param = pair.param;
        budget.work(callers.len() as u64)?;
        // The branch takes one from the register after the value was read.
        let changed = |caller: &Caller| caller.kind == EdgeKind::Loop && param == Some(Param::Ecx);
        if callers.iter().any(changed) {
            pair.found = UNDECLARED;
        }
        if pair.is_settled() {
            return Ok(());
        }
        for caller in callers {
            let query = DefinitionQuery {
                function: caller.function,
                point: Point::Before(caller.site),
                // Any register will do for the addresses, which are of the point.
                reg: param.map_or(EAX, Param::reg),
            };
            budget.push(edges, Edge { query, pair: at })?;
        }
        Ok(())
    }

    /// Counts what the caller of `edge` has in the register.
    fn read(&mut self, edge: &Edge, read: &ReadPoint, budget: &mut Budget) -> Result<()> {
        let of = &mut self.pairs[edge.pair as usize];
        if of.param.is_none() {
            match (read.given, &read.passes) {
                (Some(given), _) => of.given = of.given.union(given),
                (None, Passes::Stopped(cause)) => of.stopped = of.stopped.or(Some(*cause)),
                (None, _) => {}
            }
            return Ok(());
        }
        let (found, through) = match &read.passes {
            Passes::Type(found, through) => (*found, *through),
            Passes::Handed(Handed { found, entries }, through) => {
                for param in entries.iter().filter_map(|&reg| Param::of(reg)) {
                    let upper = self.pair(edge.query.function, Some(param), budget)?;
                    let lower = edge.pair;
                    budget.push(&mut self.hands, Hand { upper, lower })?;
                }
                (*found, *through)
            }
            Passes::Unknown => (UNDECLARED, None),
            Passes::Stopped(cause) => {
                let stopped = &mut self.pairs[edge.pair as usize].stopped;
                stopped.get_or_insert(*cause);
                return Ok(());
            }
        };
        let changers = found.changers();
        if changers != Pointed::NONE {
            let of = self.pair(edge.query.function, None, budget)?;
            let on = edge.pair;
            budget.push(&mut self.checks, Check { of, on, changers })?;
        }
        let pair = &mut self.pairs[edge.pair as usize];
        pair.found = pair.found.join(found.past_the_call());
        pair.through = Through::join(pair.through, through);
        Ok(())
    }

    /// Marks in `marks` the pairs of `open`, which it empties, and those that got what they
    /// received from one of them, straight or through others. `hands` is in the order of who hands
    /// on.
    fn mark(&self, open: &mut Vec<u32>, marks: &mut Vec<bool>, budget: &mut Budget) -> Result<()> {
        budget.work(self.pairs.len() as u64)?;
        marks.clear();
        budget.allocate(marks, self.pairs.len())?;
        marks.resize(self.pairs.len(), false);
        while let Some(at) = open.pop() {
            budget.work(1)?;
            if std::mem::replace(&mut marks[at as usize], true) {
                continue;
            }
            budget.work(search_work(self.hands.len()))?;
            let first = self.hands.partition_point(|hand| hand.upper < at);
            let hands = self.hands[first..].iter();
            for hand in hands.take_while(|hand| hand.upper == at) {
                budget.push(open, hand.lower)?;
            }
        }
        Ok(())
    }

    /// Notes in the pairs of `both` that a call through a register enters a function that their
    /// class comes through, or the quota that left that open.
    fn deny(&mut self, both: &[u32], entered: std::result::Result<bool, Exhaustion>) {
        for &at in both {
            let pair = &mut self.pairs[at as usize];
            match entered {
                Ok(false) => {}
                Ok(true) => pair.found = pair.found.lacking(Missing::EveryCaller),
                Err(cause) => pair.stopped = pair.stopped.or(Some(cause)),
            }
        }
    }

    /// Joins what each function received to what those that it hands it on to
    /// did, until nothing changes. A function comes after the ones that it was
    /// found by, so the last ones go first and one pass is enough when no
    /// callers call one another.
    fn settle(&mut self, budget: &mut Budget) -> Result<()> {
        loop {
            let mut changed = false;
            budget.work(4 * self.hands.len() as u64 + 1)?;
            for at in (0..self.hands.len()).rev() {
                let Hand { upper, lower } = self.hands[at];
                let from = self.pairs[upper as usize];
                let pair = &mut self.pairs[lower as usize];
                let joined = Pair {
                    found: pair.found.join(from.found),
                    stopped: pair.stopped.or(from.stopped),
                    through: Through::join(pair.through, from.through),
                    ..*pair
                };
                changed |= joined != *pair;
                *pair = joined;
            }
            budget.work(self.checks.len() as u64)?;
            for &Check { of, on, changers } in &self.checks {
                let from = self.pairs[of as usize];
                let pair = &mut self.pairs[on as usize];
                let denied = match from.given.reaches(changers) {
                    true => Pair {
                        found: UNDECLARED,
                        ..*pair
                    },
                    false => Pair {
                        stopped: pair.stopped.or(from.stopped),
                        ..*pair
                    },
                };
                changed |= denied != *pair;
                *pair = denied;
            }
            if !changed {
                return Ok(());
            }
        }
    }
}

/// Reads what the callers of each of `wanted`, functions of the first image,
/// pass, or the addresses that they give without a register, and keeps it in `objects`. Gives the
/// quota that stands for the rest of
/// the session when one ends the work, and then nothing is kept.
pub(super) fn read(
    analysis: &mut Analysis<'_, '_>,
    objects: &mut ObjectReader<'_, '_, '_>,
    wanted: &[(Va, Option<Param>)],
) -> std::result::Result<Option<Exhaustion>, AnalysisError> {
    let mut search = Search::default();
    for &(function, param) in wanted {
        let code = code(function);
        let budget = analysis.budget();
        if objects.passed(code, reg_of(param), budget)?.is_none() {
            let at = search.pair(function, param, budget)?;
            search.pairs[at as usize].asked = true;
        }
    }
    let mut level: Vec<u32> = Vec::new();
    analysis.budget().allocate(&mut level, search.pairs.len())?;
    level.extend(0..search.pairs.len() as u32);
    let mut edges: Vec<Edge> = Vec::new();
    let mut callers: Vec<Caller> = Vec::new();
    while !level.is_empty() {
        edges.clear();
        for &at in &level {
            let budget = analysis.budget();
            budget.work(1)?;
            let Pair { function, .. } = search.pairs[at as usize];
            callers.clear();
            let state = analysis.copy_callers(function, &mut callers)?;
            if let CallerState::Refused(cause) = state
                && cause.spent()
            {
                return Ok(Some(cause));
            }
            search.ask(at, state, &callers, &mut edges, analysis.budget())?;
        }
        analysis.budget().sort(edges.len())?;
        sort_by_key(&mut edges, analysis.budget(), |edge| {
            (edge.query, edge.pair)
        })?;
        let mut rest = &edges[..];
        while !rest.is_empty() {
            let functions = rest.chunk_by(|one, next| one.query.function == next.query.function);
            let count = functions.take(FUNCTION_LOT).map(<[Edge]>::len).sum();
            let (lot, others) = rest.split_at(count);
            rest = others;
            if let Some(cause) = trace(analysis, objects, &mut search, lot)? {
                return Ok(Some(cause));
            }
        }
        search.settle(analysis.budget())?;
        // What a caller received counts only for a function that may still have
        // a type.
        level.clear();
        analysis
            .budget()
            .work((search.hands.len() + search.checks.len()) as u64)?;
        let hands = search.hands.iter().map(|hand| (hand.upper, hand.lower));
        let checks = search.checks.iter().map(|check| (check.of, check.on));
        for (upper, lower) in hands.chain(checks) {
            let needed = !search.pairs[lower as usize].is_settled();
            if needed && !search.pairs[upper as usize].asked {
                search.pairs[upper as usize].asked = true;
                analysis.budget().push(&mut level, upper)?;
            }
        }
    }
    if let Some(cause) = join_calls(analysis, &mut search)? {
        return Ok(Some(cause));
    }
    for pair in search.pairs.iter().filter(|pair| pair.asked) {
        let Pair { found, stopped, .. } = *pair;
        let answer = match (found.hint(), stopped) {
            (None, _) if matches!(found.evidence(), INTERFACE | CREATED) => found,
            (None, _) => UNDECLARED,
            (Some(_), Some(cause)) => TypeAnswer::incomplete(cause),
            // It has no callers, or they only call one another.
            (Some((found, _)), None) if *found == Type::NONE => UNDECLARED,
            (Some(_), None) => found,
        };
        let passed = Passed {
            answer,
            branches: pair.branches,
            first: pair.first,
            through: pair.through,
            given: pair.given,
        };
        let budget = analysis.budget();
        objects.keep_passed(code(pair.function), reg_of(pair.param), passed, budget)?;
    }
    Ok(None)
}

/// Counts for each list on the way of a class the calls through a register that were read for the
/// others. Only the pairs that rest on both lists are looked at, so what is asked together with a
/// function changes nothing for it. Gives the quota that ends the session.
fn join_calls(
    analysis: &mut Analysis<'_, '_>,
    search: &mut Search,
) -> std::result::Result<Option<Exhaustion>, AnalysisError> {
    if search.hands.is_empty() {
        return Ok(None);
    }
    let budget = analysis.budget();
    budget.sort(search.hands.len())?;
    sort_by_key(&mut search.hands, budget, |hand| hand.upper)?;
    let mut closed: Vec<u32> = Vec::new();
    let mut functions: Vec<Va> = Vec::new();
    budget.work(search.pairs.len() as u64)?;
    for (at, pair) in search.pairs.iter().enumerate() {
        if pair.is_closed() {
            budget.push(&mut closed, at as u32)?;
            budget.push(&mut functions, pair.function)?;
        }
    }
    let near = match analysis.calls_near(&functions)? {
        Ok(near) => near,
        Err(cause) if cause.spent() => return Ok(Some(cause)),
        Err(cause) => {
            search.deny(&closed, Err(cause));
            return Ok(None);
        }
    };
    let (mut open, mut both) = (Vec::new(), Vec::new());
    let (mut below, mut reading) = (Vec::new(), Vec::new());
    for ways in near.into.chunk_by(|one, next| one.0 == next.0) {
        let into = closed[ways[0].0 as usize];
        analysis.budget().push(&mut open, into)?;
        search.mark(&mut open, &mut below, analysis.budget())?;
        for &(_, aim) in ways {
            let budget = analysis.budget();
            budget.work(search_work(near.from.len()) + closed.len() as u64)?;
            let first = near.from.partition_point(|&(from, _)| from < aim);
            let from = near.from[first..].iter();
            for &(_, at) in from.take_while(|&&(from, _)| from == aim) {
                budget.push(&mut open, closed[at as usize])?;
            }
            search.mark(&mut open, &mut reading, budget)?;
            both.clear();
            for &at in &closed {
                if below[at as usize] && reading[at as usize] {
                    budget.push(&mut both, at)?;
                }
            }
            if both.is_empty() {
                continue;
            }
            budget.work(both.len() as u64)?;
            let function = search.pairs[into as usize].function;
            match analysis.is_entered_at(function, aim)? {
                Err(cause) if cause.spent() => return Ok(Some(cause)),
                entered => search.deny(&both, entered),
            }
        }
    }
    Ok(None)
}

/// What a caller has in a register right before its branch.
enum Passes {
    /// With the variables that it comes from.
    Type(TypeAnswer, Option<Through>),
    Handed(Handed, Option<Through>),
    Unknown,
    Stopped(Exhaustion),
}

/// What was read of a caller right before its branch.
struct ReadPoint {
    passes: Passes,
    /// The addresses of the arguments that it gives, `None` without a list.
    given: Option<Pointed>,
}

struct PassReader<'r, 'w, 's, 'a> {
    objects: &'r mut ObjectReader<'w, 's, 'a>,
    /// In the order of the queries.
    found: Vec<(DefinitionQuery, ReadPoint)>,
}

impl TraceReader for PassReader<'_, '_, '_, '_> {
    fn wants(&mut self, target: Target, budget: &mut Budget) -> Result<bool> {
        self.objects.wants(0, target, budget)
    }

    fn past(&self) -> Option<(HypothesisSet, ProgramSet)> {
        self.objects.past()
    }

    fn read(&mut self, traced: Traced<'_>, budget: &mut Budget) -> Result<()> {
        budget.work(traced.queries.len() as u64)?;
        let trace = match traced.list {
            Ok(trace) => trace,
            Err(refusal) => {
                for &query in traced.queries {
                    let passes = match refusal {
                        Refusal::Incomplete(cause) => Passes::Stopped(cause),
                        Refusal::Degraded(_) | Refusal::NotAnalyzed(_) => Passes::Unknown,
                    };
                    let read = ReadPoint {
                        passes,
                        given: None,
                    };
                    budget.push(&mut self.found, (query, read))?;
                }
                return Ok(());
            }
        };
        let objects = self.objects.read(0, trace, budget)?;
        for (at, (&query, asked)) in traced.queries.iter().zip(trace.asked()).enumerate() {
            let answer = objects.get(at);
            let from = query.function;
            let passes = match (answer.evidence(), asked) {
                (TypeEvidence::Incomplete(cause), _) => Passes::Stopped(cause),
                // No branch gets here. It is an instruction of the exact flow that has the caller,
                // and every block of a flow is on a path from its start, so the point has
                // definitions. A list with a refusal would say as little as no list at all.
                (_, Err(_)) => Passes::Unknown,
                (TypeEvidence::Proven(_) | TypeEvidence::Candidate { .. }, Ok(asked)) => {
                    let through = objects.through(trace, from, asked, answer, budget)?;
                    Passes::Type(*answer, through)
                }
                (INTERFACE | CREATED, Ok(_)) => Passes::Type(*answer, None),
                (_, Ok(asked)) => match objects.handed(trace, asked, budget)? {
                    Some(handed) => {
                        let found = &handed.found;
                        let through = objects.through(trace, from, asked, found, budget)?;
                        Passes::Handed(handed, through)
                    }
                    None if objects.is_by_limit(at, budget)? => {
                        Passes::Stopped(Exhaustion::Cfg(CfgResource::AddressSearch))
                    }
                    None => Passes::Unknown,
                },
            };
            let given = Some(trace.given(at));
            budget.push(&mut self.found, (query, ReadPoint { passes, given }))?;
        }
        Ok(())
    }
}

/// Reads the registers of `edges`, in order, for the pairs that may still have
/// a type. Gives the quota that stands for the rest of the session.
fn trace(
    analysis: &mut Analysis<'_, '_>,
    objects: &mut ObjectReader<'_, '_, '_>,
    search: &mut Search,
    edges: &[Edge],
) -> std::result::Result<Option<Exhaustion>, AnalysisError> {
    let open = |search: &Search, edge: &Edge| !search.pairs[edge.pair as usize].is_settled();
    let mut queries: Vec<DefinitionQuery> = Vec::new();
    let budget = analysis.budget();
    budget.work(2 * edges.len() as u64)?;
    budget.allocate(&mut queries, edges.len())?;
    let asked = edges.iter().filter(|edge| open(search, edge));
    queries.extend(asked.map(|edge| edge.query));
    let mut reader = PassReader {
        objects,
        found: Vec::new(),
    };
    analysis.traces(&queries, &mut reader)?;
    let mut found = reader.found.iter().peekable();
    for edge in edges {
        // The list has each query once, in the order of the edges.
        while found.next_if(|(query, _)| *query < edge.query).is_some() {}
        let Some((query, read)) = found.peek() else {
            break;
        };
        if *query != edge.query {
            continue;
        }
        if let Passes::Stopped(cause) = &read.passes
            && cause.spent()
        {
            return Ok(Some(*cause));
        }
        search.read(edge, read, analysis.budget())?;
    }
    Ok(None)
}

/// Takes the type from each register of `flows` that a caller denies. Gives the quota that stands
/// for the rest of the session.
pub(super) fn deny(
    analysis: &mut Analysis<'_, '_>,
    objects: &mut ObjectReader<'_, '_, '_>,
    flows: &mut Flows<'_>,
) -> std::result::Result<Option<Exhaustion>, AnalysisError> {
    if flows.doubted.is_empty() {
        return Ok(None);
    }
    let doubted = std::mem::take(&mut flows.doubted);
    let mut wanted: Vec<(Va, Option<Param>)> = Vec::new();
    analysis.budget().allocate(&mut wanted, doubted.len())?;
    // Those of one function are together.
    wanted.extend(doubted.iter().map(|doubt| (doubt.function, None)));
    wanted.dedup();
    let spent = read(analysis, objects, &wanted)?;
    for doubt in &doubted {
        let passed = objects.passed(code(doubt.function), ESP, analysis.budget())?;
        let given = passed.map_or(Pointed::NONE, |passed| passed.given);
        let stopped = passed.and_then(|passed| match passed.answer.evidence() {
            TypeEvidence::Incomplete(cause) => Some(cause),
            _ => None,
        });
        match (given.reaches(doubt.changers), stopped.or(spent)) {
            (true, _) => flows.untype(doubt.at),
            (false, Some(cause)) => flows.stop(doubt.at, cause),
            (false, None) => {}
        }
    }
    Ok(spent)
}

/// What [`read`] found of a value that a function received.
pub(super) enum Said {
    Type,
    /// The callers leave it without one.
    Nothing,
    /// One of them passes this, which has a pass of its own.
    Later(Open),
    /// The quota that ended what it needs.
    Stopped(Exhaustion),
}

/// What the callers of `function` say of a value that is what it received in
/// one of `params`.
pub(super) fn say(
    objects: &ObjectReader<'_, '_, '_>,
    function: Va,
    params: Params,
    budget: &mut Budget,
) -> Result<Said> {
    let mut said = Said::Nothing;
    for param in params.iter() {
        let passed = objects.passed(code(function), param.reg(), budget)?;
        let evidence = passed.map_or(UNDECLARED.evidence(), |passed| passed.answer.evidence());
        said = match (said, evidence) {
            _ if evidence == UNDECLARED.evidence() => return Ok(Said::Nothing),
            (Said::Stopped(cause), _) | (_, TypeEvidence::Incomplete(cause)) => {
                Said::Stopped(cause)
            }
            (_, CREATED) => Said::Later(Open::Created),
            (Said::Later(open), _) => Said::Later(open),
            (_, INTERFACE) => Said::Later(Open::Interface),
            _ => Said::Type,
        };
    }
    Ok(said)
}

/// The registers of [`Param`] that a function received.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) struct Params([bool; Param::ALL.len()]);

impl Params {
    pub fn iter(self) -> impl Iterator<Item = Param> {
        let all = Param::ALL.into_iter();
        all.filter(move |&param| self.0[param as usize])
    }
}

/// What a value that a function received needs to have a type.
#[derive(Clone, Copy)]
pub(super) enum Needs {
    /// What the callers pass in these registers, in none of them when that is
    /// not all.
    Callers(Params),
    /// Nothing, since the callers were read for another value or the calls
    /// that use a variable say it.
    Nothing,
    /// The calls that use the variable of this cell are not of one class, so
    /// nothing gives it one.
    Divided(ImageVa),
    /// The interface that the function says to receive, which the files do not
    /// give for this reason.
    Interface(&'static str),
    /// Nothing gives it one, since the callee of the call at the address left another value in the
    /// place of the frame that it came from, if the hypotheses hold.
    Left(Va, Option<HypothesisSet>),
    /// Nothing gives it one, since the code shows this against the one that it had.
    Denied(Denial),
    /// This, which has a pass of its own.
    Later(Open),
    /// A quota left it unread.
    Stopped(Exhaustion),
}

impl Needs {
    /// Of a value that nothing can give a type.
    pub const NONE: Self = Needs::Callers(Params([false; Param::ALL.len()]));
}

/// Reads what values need.
struct NeedReader<'r, 'w, 's, 'a> {
    objects: &'r mut ObjectReader<'w, 's, 'a>,
    /// In the order of the queries.
    found: Vec<Needs>,
}

impl TraceReader for NeedReader<'_, '_, '_, '_> {
    fn wants(&mut self, target: Target, budget: &mut Budget) -> Result<bool> {
        self.objects.wants(0, target, budget)
    }

    fn past(&self) -> Option<(HypothesisSet, ProgramSet)> {
        self.objects.past()
    }

    fn read(&mut self, traced: Traced<'_>, budget: &mut Budget) -> Result<()> {
        budget.work(traced.queries.len() as u64)?;
        let trace = match traced.list {
            Ok(trace) => trace,
            Err(refusal) => {
                let found = match refusal {
                    Refusal::Incomplete(cause) => Needs::Stopped(cause),
                    Refusal::Degraded(_) | Refusal::NotAnalyzed(_) => Needs::NONE,
                };
                let each = traced.queries.iter().map(|_| found);
                self.found.extend(each);
                return Ok(());
            }
        };
        let objects = self.objects.read(0, trace, budget)?;
        for at in 0..traced.queries.len() {
            let mut params = Params::default();
            for reg in objects.undeclared(trace, at, budget)? {
                if let Some(param) = Param::of(reg) {
                    params.0[param as usize] = true;
                }
            }
            let divided = objects.divided(trace, at, budget)?;
            let changed = objects.changed(trace, at, budget)?;
            if let Some(denial) = objects.denial(trace, at, budget)? {
                self.found.push(Needs::Denied(denial));
                continue;
            }
            self.found
                .push(match (objects.get(at).evidence(), divided) {
                    (TypeEvidence::Proven(_) | TypeEvidence::Candidate { .. }, _) => Needs::Nothing,
                    (TypeEvidence::Incomplete(cause), _) => Needs::Stopped(cause),
                    (INTERFACE, _) => Needs::Later(Open::Interface),
                    (CREATED, _) => Needs::Later(Open::Created),
                    (TypeEvidence::Unknown(Unknown::InterfaceNotGiven), _) => {
                        Needs::Interface(NOT_GIVEN)
                    }
                    (TypeEvidence::Unknown(Unknown::SeveralInterfaces), _) => {
                        Needs::Interface(SEVERAL)
                    }
                    (_, Some(cell)) => Needs::Divided(cell),
                    (_, None) => changed.map_or(Needs::Callers(params), |(call, rests)| {
                        Needs::Left(call, rests)
                    }),
                });
        }
        Ok(())
    }
}

/// What each of `values` needs to have a type. They are registers of a function
/// right before an instruction, distinct and in ascending order.
pub(super) fn needs(
    analysis: &mut Analysis<'_, '_>,
    objects: &mut ObjectReader<'_, '_, '_>,
    values: impl ExactSizeIterator<Item = (Va, Va, Gpr)>,
) -> std::result::Result<Vec<Needs>, AnalysisError> {
    let mut queries: Vec<DefinitionQuery> = Vec::new();
    let mut found = Vec::new();
    analysis.budget().allocate(&mut queries, values.len())?;
    analysis.budget().allocate(&mut found, values.len())?;
    queries.extend(values.map(|(function, at, reg)| DefinitionQuery {
        function,
        point: Point::Before(at),
        reg,
    }));
    let mut reader = NeedReader { objects, found };
    analysis.traces(&queries, &mut reader)?;
    if reader.found.len() != queries.len() {
        return Err(crate::Error::Malformed("a register without an answer").into());
    }
    Ok(reader.found)
}

pub(super) fn code(function: Va) -> ImageVa {
    ImageVa {
        image: 0,
        va: function,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cfg::CfgResource;

    /// The pairs that rest on both lists get what was found, and a quota that left it open is kept
    /// apart from a call that does not enter.
    #[test]
    fn a_call_changes_only_what_rests_on_both_lists() {
        let cause = Exhaustion::Cfg(CfgResource::LiveMemory);
        for (entered, is_open, stopped) in [
            (Ok(false), false, None),
            (Ok(true), true, None),
            (Err(cause), false, Some(cause)),
        ] {
            let mut budget = Budget::default();
            let mut search = Search::default();
            for at in 0..6 {
                search.pair(Va(at), Some(Param::Eax), &mut budget).unwrap();
            }
            // 3 hands on to 1 and 2, which hand on to 0 and to each other, and 5 to 4.
            search.hands = [(1, 0), (1, 2), (2, 0), (2, 1), (3, 1), (3, 2), (5, 4)]
                .map(|(upper, lower)| Hand { upper, lower })
                .to_vec();
            let mut marks = Vec::new();
            for (from, expected) in [
                (3, [true, true, true, true, false, false]),
                (1, [true, true, true, false, false, false]),
                (5, [false, false, false, false, true, true]),
            ] {
                search
                    .mark(&mut vec![from], &mut marks, &mut budget)
                    .unwrap();
                assert_eq!(marks, expected, "{from}");
            }
            search.deny(&[1, 2], entered);
            for (at, pair) in search.pairs.iter().enumerate() {
                let (is_open, stopped) = match at {
                    1 | 2 => (is_open, stopped),
                    _ => (false, None),
                };
                assert_eq!(pair.stopped, stopped, "{at}");
                assert_eq!(pair.found != TypeAnswer::nothing(), is_open, "{at}");
            }
        }
    }
}
