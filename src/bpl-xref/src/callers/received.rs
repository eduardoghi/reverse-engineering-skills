//! What a function receives in a register, by what its callers pass.
//!
//! [`Analysis::received`] asks the value of the register before each branch
//! of a closed list of callers. A caller that only hands on what it received
//! is asked the same way, once for each register, so callers that call one
//! another end. Each part of the answer stays in the terms of its caller,
//! since an entry, a load or a frame means something only there.
//!
//! The answer rests on everything that was read to give it, also on the
//! callers that only handed the register on.

use std::collections::BTreeSet;

use super::{CLOSED, CallerState, EdgeKind, OpenCause, Stop};
use crate::analysis::{Analysis, AnalysisError};
use crate::cfg::search_work;
use crate::dataflow::{EAX, ECX, EDX, ESP, Gpr, HypothesisSet};
use crate::locate::Exhaustion;
use crate::program::ProgramSet;
use crate::sorting::sort_by_key;
use crate::values::{Atom, Evidence, Location, Point, VALUE_BATCH, Value, ValueAnswer, ValueQuery};
use crate::{Budget, Va};

/// A register that carries a parameter in the `register` convention.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Param {
    Eax,
    Edx,
    Ecx,
}

impl Param {
    pub const ALL: [Param; 3] = [Param::Eax, Param::Edx, Param::Ecx];

    pub fn reg(self) -> Gpr {
        match self {
            Self::Eax => EAX,
            Self::Edx => EDX,
            Self::Ecx => ECX,
        }
    }

    pub fn of(reg: Gpr) -> Option<Self> {
        Self::ALL.into_iter().find(|param| param.reg() == reg)
    }
}

/// What one caller passes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Part {
    /// The function that the branch enters. It is the one asked, or one that
    /// hands the register on to it.
    pub callee: Va,
    pub param: Param,
    pub caller: Va,
    pub site: Va,
    /// The register before the branch, in the terms of `caller`. An atom of a
    /// set that is the entry of a [`Param`], unchanged, stands for what the
    /// other parts say of the caller.
    pub answer: ValueAnswer,
}

/// What a function with an open list of callers receives and hands on. No
/// part says what it is.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Passed {
    pub function: Va,
    pub param: Param,
    pub cause: OpenCause,
}

/// Whether the parts are all that the function receives.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReceivedState {
    /// They are, with what [`Passed`] names.
    Every,
    /// The function asked may have other callers.
    Open(OpenCause),
    /// The value before the branch at `site` has no name.
    Unnamed { site: Va },
    /// The known callers only call one another and hand on what they received,
    /// so nothing enters them. One in code that no execution reaches is
    /// [`ReceivedState::Unnamed`].
    Nothing,
    /// A quota stopped the search.
    Refused(Exhaustion),
}

/// The answer of [`Analysis::received`].
#[derive(Clone, Debug)]
pub struct Received {
    state: ReceivedState,
    parts: Vec<Part>,
    passed: Vec<Passed>,
    values: HypothesisSet,
    reach: HypothesisSet,
    program: ProgramSet,
}

impl Received {
    pub fn state(&self) -> ReceivedState {
        self.state
    }

    /// Everything that the function receives, when that is known and rests
    /// on no more than `values` and `program`, which has to have [`CLOSED`]
    /// and [`Received::program`]. What the second list names is not in the
    /// first. [`Received::reach`] is not asked for, since without it a caller
    /// may only be none and the answer has more than there is.
    pub fn every(
        &self,
        values: HypothesisSet,
        program: ProgramSet,
    ) -> Option<(&[Part], &[Passed])> {
        let known = self.state == ReceivedState::Every
            && self.values.is_subset(values)
            && CLOSED.union(self.program).is_subset(program);
        known.then_some((&self.parts, &self.passed))
    }

    /// The parts found. Some caller passes each one, and others may exist.
    pub fn known(&self) -> &[Part] {
        &self.parts
    }

    /// The hypotheses of every value read, those of the callers that only
    /// handed the register on included.
    pub fn values(&self) -> HypothesisSet {
        self.values
    }

    /// `Returns` when some branch is reached only if a call returns.
    pub fn reach(&self) -> HypothesisSet {
        self.reach
    }

    /// What every value read supposes about the program, those of the callers
    /// that only handed the register on included.
    pub fn program(&self) -> ProgramSet {
        self.program
    }
}

/// A question to the caller of `callee`.
#[derive(Clone, Copy)]
struct Asked {
    query: ValueQuery,
    callee: Va,
    param: Param,
    kind: EdgeKind,
}

/// Bytes charged for one function and register visited, as for the entries
/// of the effects.
const SEEN_ENTRY: u64 = 2 * size_of::<(Va, Param)>() as u64;

#[derive(Default)]
struct Search {
    parts: Vec<Part>,
    passed: Vec<Passed>,
    values: HypothesisSet,
    reach: HypothesisSet,
    program: ProgramSet,
    /// What the session accepts.
    accepted: ProgramSet,
    seen: BTreeSet<(Va, Param)>,
    next: Vec<(Va, Param)>,
}

/// What the value before a branch leaves to do.
enum Named {
    /// It is a part.
    Part,
    /// Only what the caller received.
    HandedOn(Param),
    Unnamed,
}

impl Search {
    /// Asks also for what `function` receives, once.
    fn climb(&mut self, function: Va, param: Param, budget: &mut Budget) -> Result<(), Stop> {
        budget.work(search_work(self.seen.len()))?;
        if !self.seen.contains(&(function, param)) {
            budget.reserve(SEEN_ENTRY)?;
            self.seen.insert((function, param));
            budget.push(&mut self.next, (function, param))?;
        }
        Ok(())
    }

    fn part(
        &mut self,
        asked: &Asked,
        answer: &ValueAnswer,
        budget: &mut Budget,
    ) -> Result<(), Stop> {
        let part = Part {
            callee: asked.callee,
            param: asked.param,
            caller: asked.query.function,
            site: asked.query.point.va(),
            answer: *answer,
        };
        Ok(budget.push(&mut self.parts, part)?)
    }

    /// Counts the answer to `asked`, `false` when it has no name. `up` is
    /// whether what the caller received is asked too.
    fn read(
        &mut self,
        asked: &Asked,
        answer: &ValueAnswer,
        up: bool,
        budget: &mut Budget,
    ) -> Result<bool, Stop> {
        let (hypotheses, reach) = match answer.evidence() {
            Evidence::Proven { hypotheses, reach } => (hypotheses, reach),
            Evidence::Incomplete(cause) => return Err(Stop::Quota(cause)),
            Evidence::Degraded(_) | Evidence::NotAnalyzed(_) => return Ok(false),
        };
        // The branch takes one from the register after the value was read.
        if asked.kind == EdgeKind::Loop && asked.param == Param::Ecx {
            return Ok(false);
        }
        let Some(value) = answer.assert_under(self.accepted) else {
            return Ok(false);
        };
        self.values = self.values.union(hypotheses);
        self.reach = self.reach.union(reach);
        self.program = self.program.union(answer.program());
        match name(value) {
            Named::Unnamed => return Ok(false),
            Named::HandedOn(param) if up => {
                self.climb(asked.query.function, param, budget)?;
                return Ok(true);
            }
            Named::HandedOn(_) | Named::Part => {}
        }
        if let Value::Set(atoms) = value
            && up
        {
            for atom in atoms.as_slice() {
                if let Atom::Entry { reg, .. } = *atom
                    && let Some(param) = Param::of(reg)
                {
                    self.climb(asked.query.function, param, budget)?;
                }
            }
        }
        self.part(asked, answer, budget)?;
        Ok(true)
    }
}

/// An entry that changed on the way is not followed, since callers that call
/// one another could change it any number of times.
fn name(value: &Value) -> Named {
    let handed = |reg, delta| Param::of(reg).filter(|_| delta == 0);
    match *value {
        Value::Entry { reg: ESP, .. } => Named::Part,
        Value::Entry { reg, delta } => handed(reg, delta).map_or(Named::Unnamed, Named::HandedOn),
        Value::Set(atoms) => {
            let named = |atom: &Atom| match *atom {
                Atom::Entry { reg, delta } => handed(reg, delta).is_some(),
                _ => true,
            };
            if atoms.as_slice().iter().all(named) {
                Named::Part
            } else {
                Named::Unnamed
            }
        }
        Value::Const(_)
        | Value::Symbol(_)
        | Value::Arg { .. }
        | Value::FrameAddr { .. }
        | Value::LoadOf { .. }
        | Value::CallResult { .. }
        | Value::Top(crate::values::TopCause::Load { .. })
        | Value::Top(crate::values::TopCause::CallResult { .. }) => Named::Part,
        Value::Bits { .. } | Value::Top(_) => Named::Unnamed,
    }
}

impl Analysis<'_, '_> {
    /// What the function that starts at `function` receives in `param`.
    pub fn received(&mut self, function: Va, param: Param) -> Result<Received, AnalysisError> {
        let mut search = Search {
            accepted: self.accepted(),
            ..Search::default()
        };
        let state = match self.search_received(&mut search, function, param) {
            Ok(state) => state,
            Err(Stop::Quota(cause)) => ReceivedState::Refused(cause),
            Err(Stop::Failed(error)) => return Err(error),
        };
        Ok(Received {
            state,
            parts: search.parts,
            passed: search.passed,
            values: search.values,
            reach: search.reach,
            program: search.program,
        })
    }

    fn search_received(
        &mut self,
        search: &mut Search,
        function: Va,
        param: Param,
    ) -> Result<ReceivedState, Stop> {
        let mut open = None;
        let mut level: Vec<(Va, Param)> = Vec::new();
        let mut asked: Vec<Asked> = Vec::new();
        let mut queries: Vec<ValueQuery> = Vec::new();
        search.climb(function, param, self.budget())?;
        while !search.next.is_empty() {
            level.clear();
            std::mem::swap(&mut level, &mut search.next);
            self.budget().sort(level.len())?;
            sort_by_key(&mut level, self.budget(), |&item| item)?;
            asked.clear();
            for &(callee, param) in &level {
                let first = search.seen.len() == 1;
                let cause = self.ask_callers(&mut asked, callee, param, first)?;
                match cause {
                    Some(cause) if first => open = Some(cause),
                    Some(cause) => {
                        let function = callee;
                        let passed = Passed {
                            function,
                            param,
                            cause,
                        };
                        self.budget().push(&mut search.passed, passed)?;
                    }
                    None => {}
                }
            }
            self.budget().sort(asked.len())?;
            sort_by_key(&mut asked, self.budget(), |one| {
                (one.query, one.callee, one.param)
            })?;
            let mut from = 0;
            while from < asked.len() {
                // A function is analysed once for all its questions.
                let mut to = asked.len().min(from + VALUE_BATCH);
                while to < asked.len() && asked[to].query.function == asked[to - 1].query.function {
                    to += 1;
                }
                let batch = &asked[from..to];
                queries.clear();
                self.budget().work(batch.len() as u64)?;
                self.budget().allocate(&mut queries, batch.len())?;
                queries.extend(batch.iter().map(|one| one.query));
                let values = self.values(&queries)?;
                for (one, answer) in batch.iter().zip(&values.answers) {
                    let named = search.read(one, answer, open.is_none(), self.budget())?;
                    if !named && open.is_none() {
                        let site = one.query.point.va();
                        return Ok(ReceivedState::Unnamed { site });
                    }
                }
                from = to;
            }
        }
        Ok(match open {
            Some(cause) => ReceivedState::Open(cause),
            None if search.parts.is_empty() && search.passed.is_empty() => ReceivedState::Nothing,
            None => ReceivedState::Every,
        })
    }

    /// Adds the question of `param` to each caller of `callee`, and gives the
    /// reason of a list that is open, whose callers are asked only when
    /// `known` wants them.
    fn ask_callers(
        &mut self,
        asked: &mut Vec<Asked>,
        callee: Va,
        param: Param,
        known: bool,
    ) -> Result<Option<OpenCause>, Stop> {
        let mut session = std::mem::take(&mut self.callers);
        let added = self.callers_in(&mut session, callee).map_err(Stop::Failed);
        let added = added.and_then(|set| {
            let open = match set.state {
                CallerState::Closed => None,
                CallerState::Open(cause) => Some(cause),
                CallerState::Refused(cause) => return Err(Stop::Quota(cause)),
            };
            if open.is_some() && !known {
                return Ok(open);
            }
            let budget = self.budget();
            budget.work(set.len as u64)?;
            for caller in &session.callers[set.first..set.first + set.len] {
                let query = ValueQuery {
                    function: caller.function,
                    point: Point::Before(caller.site),
                    location: Location::Reg(param.reg()),
                };
                let one = Asked {
                    query,
                    callee,
                    param,
                    kind: caller.kind,
                };
                budget.push(asked, one)?;
            }
            Ok(open)
        });
        self.callers = session;
        added
    }
}
