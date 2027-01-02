//! The methods that a virtual or interface call can reach.
//!
//! The answer for `call [reg+offset]` has two parts. The flow of the function
//! says how the register got its value ([`trace`]), and the tables of the
//! images say what they have at the offset ([`lists`]). The list is that of the
//! class of the object when something declares it. Without that, the table may
//! be of any class or interface.
//!
//! # Levels
//!
//! Every answer has one [`Level`], and what it supposes ([`Assumptions`])
//! beside it. Only a `proven` or a `conditional` answer has targets, and it
//! proves the class of the table. Whether the list has every class that the
//! object can be of is another matter, which `open` says, so the call is sure
//! to go to one of the targets only when nothing opens the list. A `candidate`
//! answer lists what the call may reach, without a proof that it reaches any
//! of it. A supposition is shown with the claim that needs it, the
//! answer or the table that its object was read from.
//!
//! Three things of an answer are not suppositions. It speaks of every execution
//! that goes through the call, read from the start of the function that it
//! names, and `reach` says when a call that may not return comes before. It
//! takes the tables and the code as the files have them, so a program that
//! writes over them is outside of it. Only a write that the function of the
//! call makes at a known address inside the table of a class of its image is
//! seen, and the answer then lacks the slot.
//!
//! The words for the function are those of `case`. When another function may
//! have the call too, the answer says why beside the level, which stays, since
//! it was read from the start of the function named. When two of them are known
//! to have it, none is named and the answer is `unknown`.
//!
//! A caller may refuse suppositions ([`VcallOptions::accepted`]). What rests
//! on a refused one is taken away and named as missing, so refusing only
//! lowers an answer.
//!
//! # Order and quotas
//!
//! The sites are traced in lots, those of the functions with fewer bytes for
//! each site asked first, by the distance between the starts around it. So a
//! large function with few sites spends the quotas after the others have their
//! answers. Each list is read once for all the sites that need it. An answer
//! does not depend on the order or the repetition of the sites, nor on the
//! size of the lots while no quota runs out. Once one does, every site still
//! to answer is `incomplete`, and which ones they are does not depend on the
//! order or the repetition either.
//!
//! The callers of a function ([`passed`]), the calls that use a variable
//! ([`crate::types::Variable`]) and the type info of an interface that the name
//! of a function gives can only narrow the answer of a call, so they are read
//! when every site has its answer and its text is paid for ([`second`]). A
//! quota that ends there leaves the first answer as it is, and the answer names
//! the quota. The type info comes after all the rest, and after it the object of
//! a constructor that the first reading did not get to ([`second::LAST`]).
//!
//! The second examination of an address comes last, under `called-start`, for
//! the sites without an owner ([`gained`]). What it answers goes through all of
//! the above. A quota that ends there leaves such a site incomplete, since an
//! owner may be hidden.
//!
//! What the file shows of the ways to a call past the start of its function is
//! read after everything else, for the answers that name targets ([`entered`]).
//! One that is certain takes the targets away. A quota that ends there leaves
//! the answer, which then rests on `indexed-owners` and names the quota.

use std::io::{self, Write};

use crate::analysis::{Analysis, AnalysisError};
use crate::callers::Entry;
use crate::cfg::{CfgLimits, search_work};
use crate::claim::is_fixed;
use crate::classes::{ClassWorld, OpenCause, OpenSet};
use crate::dataflow::{ClassTables, Hypothesis, HypothesisSet};
use crate::denial::Denial;
use crate::images::ImageSet;
use crate::interfaces::Interfaces;
use crate::listed::listed;
use crate::locate::Exhaustion;
use crate::methods::MethodWorld;
use crate::program::{ProgramSet, Supposition};
use crate::sites::parent_exhaustion;
use crate::sorting::sort_by_key;
use crate::strings::safe_bytes;
use crate::types::{self, MissingSet, ObjectReader};
use crate::{Budget, Error, FileTables, ImportTarget, PeView, Va};

mod denied;
mod entered;
mod flows;
mod lists;
mod passed;
#[cfg(test)]
mod tests;
mod trace;
mod write;

use denied::{Denials, Denied};
use flows::Open;
use lists::{List, Lists, Moves};
use trace::gained::{self, Gained};
use trace::second::{self, LAST, Outcome, Pass, Second};
use trace::{Facts, Form, Trace, Typing};

/// Functions traced together. The owner of a site and the definitions of its
/// registers read the same flow, which the cache still has inside a lot.
pub const FUNCTION_LOT: usize = 8;

pub struct VcallOptions {
    /// What an answer may suppose.
    pub accepted: Assumptions,
    pub json: bool,
    /// Functions traced together, at least one.
    pub lot: usize,
    pub session_limits: Option<CfgLimits>,
}

impl Default for VcallOptions {
    fn default() -> Self {
        Self {
            accepted: Assumptions::ALL,
            json: false,
            lot: FUNCTION_LOT,
            session_limits: None,
        }
    }
}

listed! {
    /// How far an answer may be trusted. No two of them share a word.
    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    pub enum Level {
        /// The files alone say of what class the table is, and the targets are what
        /// it has. Others may exist when the list is open.
        Proven = "proven",
        /// The same if what the answer assumes holds.
        Conditional = "conditional",
        /// The call may go to any of the candidates, or to none.
        Candidate = "candidate",
        /// The analysis has no table for the call, or the one of a known class,
        /// which has no such slot.
        Unknown = "unknown",
        /// A quota ended the work before the answer.
        Incomplete = "incomplete",
    }
}

impl Level {
    /// Whether the methods listed are where the call goes, and not only where
    /// it may go.
    pub fn has_targets(self) -> bool {
        matches!(self, Level::Proven | Level::Conditional)
    }
}

/// The hypotheses of the values and the suppositions about the program that a
/// claim needs, under one name each.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Assumptions {
    pub values: HypothesisSet,
    pub program: ProgramSet,
}

impl Assumptions {
    pub const NONE: Assumptions = Assumptions {
        values: HypothesisSet::EMPTY,
        program: ProgramSet::EMPTY,
    };
    pub const ALL: Assumptions = Assumptions {
        values: HypothesisSet::ALL,
        program: ProgramSet::ALL,
    };

    fn program(program: ProgramSet) -> Self {
        Self {
            program,
            ..Self::NONE
        }
    }

    pub fn union(self, other: Self) -> Self {
        Self {
            values: self.values.union(other.values),
            program: self.program.union(other.program),
        }
    }

    pub fn is_empty(self) -> bool {
        self == Self::NONE
    }

    pub fn is_subset(self, other: Self) -> bool {
        self.values.is_subset(other.values) && self.program.is_subset(other.program)
    }

    /// Those that `other` does not have.
    pub fn without(self, other: Self) -> Self {
        let values = self
            .values
            .iter()
            .filter(|&one| !other.values.contains(one))
            .fold(HypothesisSet::EMPTY, HypothesisSet::with);
        let program = self
            .program
            .iter()
            .filter(|&one| !other.program.contains(one))
            .fold(ProgramSet::EMPTY, |set, one| set.union(ProgramSet::of(one)));
        Self { values, program }
    }

    /// Each name once. [`Hypothesis::PrivateFrame`] and [`Supposition::PrivateLocals`] have the
    /// same one, which comes in the place of the second.
    pub fn names(self) -> impl Iterator<Item = &'static str> {
        let private = ProgramSet::of(Supposition::PrivateLocals);
        let program = match self.values.contains(Hypothesis::PrivateFrame) {
            true => self.program.union(private),
            false => self.program,
        };
        let values = self.values.iter();
        values
            .filter(|&one| one != Hypothesis::PrivateFrame)
            .map(Hypothesis::as_str)
            .chain(program.iter().map(Supposition::as_str))
    }

    /// All that has this name.
    pub fn named(name: &str) -> Option<Self> {
        let values = Hypothesis::ALL.into_iter();
        let values = values.filter(|one| one.as_str() == name);
        let program = Supposition::ALL.into_iter();
        let program = program.filter(|one| one.as_str() == name);
        let found = Self {
            values: values.fold(HypothesisSet::EMPTY, HypothesisSet::with),
            program: program.fold(ProgramSet::EMPTY, |set, one| set.union(ProgramSet::of(one))),
        };
        (!found.is_empty()).then_some(found)
    }
}

listed! {
    /// What an answer lacks to be a better one, besides the suppositions that the
    /// caller refused and what the type of the object lacks to be a proof.
    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    enum Missing {
        /// The class or the interface of the object.
        ObjectType = "object-type",
        /// The class whose reference the register holds.
        ClassValue = "class-value",
        /// Whether any of the entries that the rows are of is one of the interface.
        EntryType = "entry-type",
        /// Which instructions give the register its value.
        BaseDefinition = "base-definition",
        /// What the memory that the call reads holds, which is no table of a class.
        PointerValue = "pointer-value",
        /// An exact flow of the function that reaches the call.
        ExactFlow = "exact-flow",
        /// Code in the slot. The table of the class ends before it, or the file
        /// does not have what it holds.
        Slot = "slot",
        /// Where the table of the class ends, which may be before the slot.
        TableEnd = "table-end",
        /// A relocation of the slot, whose address may not be the one of the method
        /// where the image is loaded.
        SlotRelocation = "slot-relocation",
        /// The quota that ran out.
        Budget = "budget",
    }
}

impl Missing {
    const fn bit(self) -> u16 {
        1 << self as u16
    }
}

// Each reason has a bit of its own in the set.
const _: () = assert!(Missing::ALL.len() <= u16::BITS as usize);

/// Everything that an answer lacks.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct Lacks {
    refused: Assumptions,
    own: u16,
    types: MissingSet,
}

impl Lacks {
    fn with(self, one: Missing) -> Self {
        Self {
            own: self.own | one.bit(),
            ..self
        }
    }

    fn with_type(self, missing: MissingSet) -> Self {
        Self {
            types: self.types.union(missing),
            ..self
        }
    }

    fn refusing(self, refused: Assumptions) -> Self {
        Self {
            refused: self.refused.union(refused),
            ..self
        }
    }

    fn names(self) -> impl Iterator<Item = &'static str> {
        let own = Missing::ALL
            .into_iter()
            .filter(move |&one| self.own & one.bit() != 0)
            .map(Missing::as_str);
        let types = self.types.iter().map(types::Missing::as_str);
        self.refused.names().chain(own).chain(types)
    }
}

/// What a run answered.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct VcallReport {
    pub distinct: u64,
    /// Functions whose flow was asked, one asked twice counted twice.
    pub functions: u64,
    /// The sites that a quota left without an answer.
    pub incomplete: Cut,
    /// Those with one that what was left unread could have narrowed.
    pub unread: Cut,
    /// Those with one whose function may be entered past its start, since the
    /// search for that did not end.
    pub unentered: Cut,
    /// Those that depend on a flow that a limit of its own cut short. It is the one of
    /// the site, or the one of code that may be a caller or enter the function past its
    /// start. Fewer sites would not give them more.
    pub limited: Cut,
    /// The tables of every image, or none when a quota ended before them.
    pub tables: FileTables,
    /// The images that do not go with the others and were not used.
    pub mismatches: Vec<Unused>,
}

/// Two images that were given and do not go together
/// ([`crate::images::Mismatch`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Unused {
    /// The positions in the images given.
    pub module: usize,
    pub importer: usize,
    /// The one of the two that this does not leave out, if any.
    pub kept: Option<usize>,
    pub lacking: u32,
    /// The first symbol, without the characters that a terminal obeys.
    pub first: String,
}

/// The distinct sites that the quotas cut something of.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Cut {
    pub sites: u64,
    /// The one with the lowest address, not the first that stopped, and its
    /// quota.
    pub lowest: Option<(Va, Exhaustion)>,
    /// How many each quota cut.
    pub quotas: Vec<(Exhaustion, u64)>,
}

impl Cut {
    /// Counts `site`, given in ascending order.
    fn add(&mut self, site: Va, cause: Exhaustion) {
        self.sites += 1;
        self.lowest.get_or_insert((site, cause));
        match self.quotas.iter_mut().find(|(other, _)| *other == cause) {
            Some((_, sites)) => *sites += 1,
            None => self.quotas.push((cause, 1)),
        }
    }
}

#[derive(Debug)]
pub enum VcallError {
    Analysis(AnalysisError),
    Io(io::Error),
}

impl From<AnalysisError> for VcallError {
    fn from(error: AnalysisError) -> Self {
        Self::Analysis(error)
    }
}

impl From<Error> for VcallError {
    fn from(error: Error) -> Self {
        Self::Analysis(AnalysisError::Index(error))
    }
}

impl From<io::Error> for VcallError {
    fn from(error: io::Error) -> Self {
        Self::Io(error)
    }
}

impl std::fmt::Display for VcallError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Analysis(error) => error.fmt(f),
            Self::Io(error) => error.fmt(f),
        }
    }
}

impl std::error::Error for VcallError {}

/// The quota behind `error`, or the error when it is another one.
fn quota(error: Error) -> Result<Exhaustion, Error> {
    parent_exhaustion(&error).ok_or(error)
}

fn analysis_quota(error: AnalysisError) -> Result<Exhaustion, AnalysisError> {
    match error {
        AnalysisError::Index(error) => Ok(quota(error)?),
        AnalysisError::Flow(_) => Err(error),
    }
}

/// What `result` has, or `None` when a quota refused it, which `stop` then
/// has unless one was there before.
fn unless_spent<T>(
    stop: &mut Option<Exhaustion>,
    result: Result<T, Error>,
) -> Result<Option<T>, Error> {
    match result {
        Ok(found) => Ok(Some(found)),
        Err(error) => {
            stop.get_or_insert(quota(error)?);
            Ok(None)
        }
    }
}

/// The sites asked, in the ways that the answers need them.
struct Asked {
    /// Each one once, in ascending order.
    distinct: Vec<Va>,
    /// The position there of each one, in the order that they were asked.
    places: Vec<usize>,
    /// The same positions in ascending order.
    ascending: Vec<usize>,
}

impl Asked {
    fn of(sites: &[Va], budget: &mut Budget) -> Result<Self, Error> {
        // One sort, a pass to drop the repeated ones, a search for each site
        // and another sort of their places.
        budget.sort(sites.len())?;
        budget.sort(sites.len())?;
        budget.sort(sites.len())?;
        let mut distinct: Vec<Va> = Vec::new();
        budget.allocate(&mut distinct, sites.len())?;
        distinct.extend_from_slice(sites);
        sort_by_key(&mut distinct, budget, |&item| item)?;
        distinct.dedup();
        let mut places: Vec<usize> = Vec::new();
        budget.allocate(&mut places, sites.len())?;
        places.extend(
            sites
                .iter()
                .filter_map(|site| distinct.binary_search(site).ok()),
        );
        let mut ascending: Vec<usize> = Vec::new();
        budget.allocate(&mut ascending, sites.len())?;
        ascending.extend_from_slice(&places);
        sort_by_key(&mut ascending, budget, |&item| item)?;
        Ok(Self {
            distinct,
            places,
            ascending,
        })
    }
}

/// What is said of one call, from its flow and from the tables.
struct Answer<'t> {
    level: Level,
    assumed: Assumptions,
    lacks: Lacks,
    lists: Vec<&'t List>,
    stopped: Option<Exhaustion>,
}

impl<'t> Answer<'t> {
    /// Why the lists may lack methods.
    fn open(&self) -> OpenSet {
        let causes = self.lists.iter().map(|list| list.open);
        causes.fold(OpenSet::CLOSED, OpenSet::union)
    }

    fn lacking(&self) -> usize {
        self.lists.iter().map(|list| list.lacking).sum()
    }

    /// The one of `place`, whose facts are `facts`.
    fn of(place: &Place<'t, '_, '_>, facts: &'t Facts) -> Self {
        let &Place {
            traced, lists, at, ..
        } = place;
        let mut answer = Answer {
            level: Level::Unknown,
            assumed: facts.assumed,
            lacks: facts.lacks,
            lists: Vec::new(),
            stopped: None,
        };
        match lists.of(traced, at, facts) {
            Ok(found) => {
                answer.lists.extend(found);
                // One for each table of a call, at most 17, which is what
                // `write::site_bytes` pays for.
                answer.lists.sort_unstable_by_key(|list| list.tables);
            }
            Err(stop) => {
                answer.level = Level::Incomplete;
                answer.lacks = answer.lacks.with(Missing::Budget);
                answer.stopped = Some(stop);
                return answer;
            }
        }
        for list in &answer.lists {
            answer.assumed = answer.assumed.union(Assumptions::program(list.program));
            answer.lacks = answer.lacks.refusing(Assumptions::program(list.refused));
        }
        let known = match facts.form {
            Form::ClassTable => true,
            Form::Object | Form::ClassReference => facts.typing != Typing::Unknown,
            Form::MethodPointer | Form::Pointer | Form::Mixed | Form::Unknown => return answer,
        };
        answer.level = if known {
            // A class without the slot may be that of the object, and then the
            // call goes to none of the others.
            let lacks_slot = |list: &&&List| {
                list.lacking > 0 || (lists.rows(list).is_empty() && !list.is_outside())
            };
            let without = answer.lists.iter().filter(lacks_slot).count();
            let no_end = [OpenCause::TableEndUnknown, OpenCause::UnreadSlot];
            let open = answer.open();
            if without > 0 {
                answer.lacks = answer.lacks.with(Missing::Slot);
            } else if no_end.iter().any(|&cause| open.contains(cause)) {
                answer.lacks = answer.lacks.with(Missing::TableEnd);
            }
            if answer.lists.iter().any(|list| list.only_untied) {
                answer.lacks = answer.lacks.with(Missing::EntryType);
            }
            if answer.lists.iter().any(|list| list.moves) {
                answer.lacks = answer.lacks.with(Missing::SlotRelocation);
            }
            let empty = answer.lists.iter().all(|list| lists.rows(list).is_empty());
            match answer.lacks == Lacks::default() {
                _ if answer.lists.is_empty() || (empty && without > 0) => Level::Unknown,
                false => Level::Candidate,
                true if answer.assumed.is_empty() => Level::Proven,
                true => Level::Conditional,
            }
        } else {
            Level::Candidate
        };
        if answer.level.has_targets() {
            answer.enter(place);
        }
        if answer.level.has_targets() && place.lacks != Lacks::default() {
            answer.level = Level::Candidate;
            answer.lacks = place.lacks;
        }
        answer
    }

    /// Takes in what the file shows of the ways to the call past the start of
    /// the function.
    fn enter(&mut self, place: &Place<'_, '_, '_>) {
        let owners = Assumptions::program(ProgramSet::of(Supposition::IndexedOwners));
        match place.entry {
            None | Some(Entry::Closed) => {}
            Some(Entry::Unexamined | Entry::Unread(_)) => {
                let refused = owners.without(place.accepted);
                self.assumed = self.assumed.union(owners.without(refused));
                self.lacks = self.lacks.refusing(refused);
            }
            Some(Entry::Open(_)) => self.lacks = self.lacks.with(Missing::BaseDefinition),
        }
        self.level = match self.lacks == Lacks::default() {
            false => Level::Candidate,
            true if self.assumed.is_empty() => Level::Proven,
            true => Level::Conditional,
        };
    }
}

/// Where an answer is written from.
#[derive(Clone, Copy)]
struct Place<'t, 's, 'a> {
    traced: &'t Trace,
    lists: &'t Lists<'s, 'a>,
    at: usize,
    /// What the second trace says besides, one step more.
    told: Option<&'t str>,
    /// The quota that left what may narrow the answer unread.
    unread: Option<Exhaustion>,
    /// What was found of the ways to the call past the start of its function,
    /// once that was looked for, in an answer with targets.
    entry: Option<Entry>,
    accepted: Assumptions,
    /// What the code shows against it.
    denials: Denials<'t>,
    /// What keeps it from naming targets whatever its trace says, nothing when nothing does.
    lacks: Lacks,
}

/// The answers of a run.
struct Solved<'s, 'a> {
    traced: Trace,
    lists: Lists<'s, 'a>,
    /// Those that what was read later narrowed, with their lists.
    second: Option<(Second, Lists<'s, 'a>)>,
    /// Those that each of [`LAST`] did, after everything else.
    last: [Option<(Second, Lists<'s, 'a>)>; LAST.len()],
    gained: Option<Owned<'s, 'a>>,
    /// The ways to each site of the first trace past the start of its function,
    /// none while they were not looked for ([`entered`]).
    entries: Vec<Option<Entry>>,
    accepted: Assumptions,
    /// What the code shows against them, by the sites of the first trace.
    denied: Denied,
    /// Those that rest on something that the caller refused, asked again without it.
    refused: Option<Refused<'s, 'a>>,
}

/// The answers without what the caller refused.
struct Refused<'s, 'a> {
    /// Their positions in the first trace, each with what the answer lacks with nothing refused,
    /// when that has no targets.
    sites: Vec<(usize, Lacks)>,
    solved: Box<Solved<'s, 'a>>,
}

/// The answers of the sites that only the second examination gives an owner, or
/// that a quota kept from it.
struct Owned<'s, 'a> {
    /// Their positions in the first trace.
    sites: Vec<usize>,
    /// The position in `sites` of each one, as many times as it was asked.
    asked: Vec<usize>,
    solved: Box<Solved<'s, 'a>>,
}

impl<'s, 'a> Solved<'s, 'a> {
    /// The answer for the site at `at` of the first trace, without what the
    /// caller refused.
    fn place<'t>(&'t self, at: usize) -> Place<'t, 's, 'a> {
        let whole = self.whole(at);
        let Some(refused) = &self.refused else {
            return whole;
        };
        let Ok(here) = refused.sites.binary_search_by_key(&at, |&(site, _)| site) else {
            return whole;
        };
        let lacks = match whole.lacks == Lacks::default() {
            true => refused.sites[here].1,
            false => whole.lacks,
        };
        Place {
            entry: whole.entry,
            denials: whole.denials,
            lacks,
            ..refused.solved.found(here)
        }
    }

    /// The best answer for that site with nothing refused.
    fn whole<'t>(&'t self, at: usize) -> Place<'t, 's, 'a> {
        self.with(at, self.denied.of(at))
    }

    /// The same when the code shows `denials` against it.
    fn with<'t>(&'t self, at: usize, denials: Denials<'t>) -> Place<'t, 's, 'a> {
        let entry = self.entries.get(at).copied().flatten();
        let missing = denials.shown().map(denied::missing);
        Place {
            entry,
            denials,
            lacks: missing.fold(Lacks::default(), Lacks::with),
            ..self.found(at)
        }
    }

    /// Gives `then` what the code shows against each answer in every trace, with
    /// the position of its site in the first one.
    fn each_denial(
        &self,
        budget: &mut Budget,
        then: &mut dyn FnMut(usize, Denial, &mut Budget) -> Result<(), Error>,
    ) -> Result<(), Error> {
        budget.work(self.traced.denied.len() as u64)?;
        for &(at, denial) in &self.traced.denied {
            then(at, denial, budget)?;
        }
        for (second, _) in self.second.iter().chain(self.last.iter().flatten()) {
            budget.work(second.trace.denied.len() as u64)?;
            for &(here, denial) in &second.trace.denied {
                then(second.first(here), denial, budget)?;
            }
        }
        if let Some(Owned { sites, solved, .. }) = &self.gained {
            let mut then =
                |here: usize, denial, budget: &mut Budget| then(sites[here], denial, budget);
            solved.each_denial(budget, &mut then)?;
        }
        Ok(())
    }

    /// [`Solved::whole`] without the ways to the site and what the code shows against it.
    fn found<'t>(&'t self, at: usize) -> Place<'t, 's, 'a> {
        if let Some(gained) = &self.gained
            && let Some(here) = gained::find(&gained.sites, at)
        {
            return gained.solved.found(here);
        }
        let first = Place {
            traced: &self.traced,
            lists: &self.lists,
            at,
            told: None,
            unread: None,
            entry: None,
            accepted: self.accepted,
            denials: Denials::default(),
            lacks: Lacks::default(),
        };
        let Some(open) = self.traced.sites[at]
            .1
            .facts
            .ok()
            .and_then(|facts| facts.open)
        else {
            return first;
        };
        if first.stopped().is_some() {
            return first;
        }
        // One search of each pass, since `Second::better` pays for no more.
        let search = |open: Open| {
            let last = LAST.iter().position(|&last| last == open);
            let pass = last.map_or(&self.second, |last| &self.last[last]);
            let (second, lists) = pass.as_ref()?;
            Some((second, lists, second.outcome(at)))
        };
        let mut found = search(open);
        if let Some((.., (_, Outcome::Later(last)))) = found {
            found = search(last);
        }
        let Some((second, lists, outcome)) = found else {
            return first;
        };
        let unread = match outcome {
            (_, Outcome::Waiting | Outcome::Same | Outcome::Later(_)) => None,
            (_, Outcome::Told(step)) => {
                let told = Some(second.trace.text(step));
                return Place { told, ..first };
            }
            (_, Outcome::Unread(cause)) => Some(cause),
            (here, Outcome::Better) => {
                let better = Place {
                    traced: &second.trace,
                    lists,
                    at: here,
                    ..first
                };
                match better.stopped() {
                    None => return better,
                    cause => cause,
                }
            }
        };
        Place { unread, ..first }
    }

    /// How many functions were asked, one asked twice counted twice.
    fn functions(&self) -> u64 {
        let again = self.second.iter().chain(self.last.iter().flatten());
        let again: u64 = again.map(|(second, _)| second.trace.functions).sum();
        let gained = self.gained.as_ref().map_or(0, |one| one.solved.functions());
        let refused = self
            .refused
            .as_ref()
            .map_or(0, |one| one.solved.functions());
        self.traced.functions + again + gained + refused
    }

    /// The bytes paid for.
    #[cfg(test)]
    fn paid(&self) -> u64 {
        let again = self.second.iter().chain(self.last.iter().flatten());
        let again: u64 = again.map(|(_, lists)| lists.paid).sum();
        let gained = self.gained.as_ref().map_or(0, |one| one.solved.paid());
        let refused = self.refused.as_ref().map_or(0, |one| one.solved.paid());
        self.lists.paid + again + gained + refused + self.denied.paid
    }
}

impl Place<'_, '_, '_> {
    /// All that its text says that it rests on. One without a function may have
    /// one that only [`Supposition::CalledStart`] gives, which it then tells of.
    fn rests(&self) -> Assumptions {
        let Ok(facts) = &self.traced.sites[self.at].1.facts else {
            return Assumptions::program(ProgramSet::of(Supposition::CalledStart));
        };
        let reach = Assumptions {
            values: facts.reach,
            ..Assumptions::NONE
        };
        let ways = self.traced.alternatives(facts).iter();
        let ways = ways.map(|way| way.origin);
        ways.fold(
            Answer::of(self, facts).assumed.union(reach),
            Assumptions::union,
        )
    }

    /// What keeps it from having targets, nothing when it has some.
    fn lacking(&self) -> Lacks {
        let Ok(facts) = &self.traced.sites[self.at].1.facts else {
            return Lacks::default();
        };
        let answer = Answer::of(self, facts);
        match answer.level.has_targets() {
            true => Lacks::default(),
            false if answer.lacks == Lacks::default() => answer.lacks.with(Missing::ObjectType),
            false => answer.lacks,
        }
    }

    /// The quota that left it without an answer.
    fn stopped(&self) -> Option<Exhaustion> {
        let facts = self.traced.sites[self.at].1.facts.as_ref().ok()?;
        self.lists.of(self.traced, self.at, facts).err()
    }

    /// The limit that cut the flow that could say more of it, or the search that left it without
    /// a class.
    fn limit(&self) -> Option<Exhaustion> {
        let limit = match &self.traced.sites[self.at].1.facts {
            Ok(facts) => facts.limit,
            Err(limit) => *limit,
        };
        limit.or(self.denials.limit())
    }
}

/// Writes the answer for each of `sites`, calls of the first of `views`, in
/// their order. The classes of every view count.
pub fn run_vcall<W: Write>(
    out: &mut W,
    views: &[&PeView<'_>],
    sites: &[Va],
    options: &VcallOptions,
    budget: &mut Budget,
) -> Result<VcallReport, VcallError> {
    solve(views, sites, options, budget, |report, solved, places| {
        write::write(out, solved, places, options.json)?;
        Ok(report)
    })
}

/// What every question of a run reads the types with.
#[derive(Clone, Copy)]
struct World<'w, 's, 'a> {
    classes: &'w ClassWorld<'s, 'a>,
    interfaces: &'w Interfaces<'a>,
    moves: &'w Moves,
    /// `None` when a quota ended before them.
    methods: Option<&'w MethodWorld<'a>>,
    options: &'w VcallOptions,
}

impl<'w, 's, 'a> World<'w, 's, 'a> {
    /// A reader of its own for some of the answers, since the lists of the others
    /// still use theirs.
    fn reader(&self, budget: &mut Budget) -> Result<ObjectReader<'w, 's, 'a>, Error> {
        let Some(methods) = self.methods else {
            return Err(Error::Malformed("types without the methods"));
        };
        ObjectReader::new(self.classes, methods, budget)
    }

    /// Asks again the calls of `traced` that `pass` takes, whose sites were asked
    /// as `ascending` has them, and reads the lists of the better answers. `stop`
    /// is the quota that ended before this, and takes the one that ends here.
    fn ask_again<'l>(
        &self,
        analysis: &mut Analysis<'a, '_>,
        slot: &'l mut Option<ObjectReader<'w, 's, 'a>>,
        traced: &Trace,
        pass: Pass<'_>,
        ascending: &[usize],
        stop: &mut Option<Exhaustion>,
    ) -> Result<Option<(Second, Lists<'l, 'a>)>, AnalysisError>
    where
        'w: 'l,
    {
        let reads = |last| matches!(pass, Pass::Last(open, _) if open == last);
        let refused = matches!(pass, Pass::Last(open, _) if !second::may_read(open, self.options));
        if refused || !pass.is_wanted(traced) {
            return Ok(None);
        }
        let objects = match *stop {
            None => {
                let objects = self.reader(analysis.budget());
                unless_spent(stop, objects)?
            }
            Some(_) => None,
        };
        let mut second = match (objects, *stop) {
            (Some(objects), None) => {
                let accepted = self.options.accepted;
                let past = second::may_read(Open::Place, self.options)
                    .then_some((accepted.values, accepted.program));
                let wanted = second::may_read(Open::Variable, self.options);
                let interfaces = reads(Open::Interface).then_some(self.interfaces);
                let objects = objects.with_variables(wanted).with_places(past);
                let objects = objects.with_interfaces(interfaces);
                let objects = slot.insert(objects.with_created(reads(Open::Created)));
                second::ask(analysis, self.classes, objects, traced, pass, self.options)?
            }
            (_, cause) => Second::stopped(cause.unwrap_or(Exhaustion::BatchFlows)),
        };
        let budget = analysis.budget();
        let better = match second.better(ascending, budget) {
            Ok(better) => better,
            Err(error) => {
                // None of them has a text to be written.
                second = Second::stopped(quota(error)?);
                Vec::new()
            }
        };
        let symbols = slot.as_ref().map(|objects| objects.entries().symbols());
        let accepted = self.options.accepted;
        let lists = lists::read(
            self.classes,
            symbols,
            self.interfaces,
            &second.trace,
            &better,
            accepted,
            self.moves,
            budget,
        )?;
        *stop = stop.or(second.stop).or(lists.stop());
        Ok(Some((second, lists)))
    }

    /// The [`Owned`] answers of `traced`. The rest is as in
    /// [`World::ask_again`].
    fn gain<'l>(
        &self,
        analysis: &mut Analysis<'a, '_>,
        [slot, again]: [&'l mut Option<ObjectReader<'w, 's, 'a>>; 2],
        traced: &mut Trace,
        ascending: &[usize],
        stop: &mut Option<Exhaustion>,
    ) -> Result<Option<Owned<'l, 'a>>, AnalysisError>
    where
        'w: 'l,
    {
        let found = gained::ask(
            analysis,
            self.classes,
            |budget| Ok(slot.insert(self.reader(budget)?)),
            traced,
            self.options,
            *stop,
        )?;
        let Some(Gained { sites, trace }) = found else {
            return Ok(None);
        };
        *stop = stop.or(trace.stop);
        // Each site as many times as it was asked, by its position in `sites`.
        let mut asked: Vec<usize> = Vec::new();
        let budget = analysis.budget();
        // One search of each here, one to be counted and one to be written.
        let search = ascending.len() as u64 * search_work(sites.len());
        let paid = budget
            .work(3 * search)
            .and_then(|()| budget.allocate(&mut asked, ascending.len()));
        let ready = unless_spent(stop, paid)?.is_some();
        if !ready {
            // Saying that the quota ended takes work of its own.
            Budget::default().work(2 * search)?;
        }
        let symbols = slot.as_ref().map(|objects| objects.entries().symbols());
        let lists = if ready {
            asked.extend(ascending.iter().filter_map(|&at| gained::find(&sites, at)));
            let accepted = self.options.accepted;
            let interfaces = self.interfaces;
            lists::read(
                self.classes,
                symbols,
                interfaces,
                &trace,
                &asked,
                accepted,
                self.moves,
                budget,
            )?
        } else {
            Lists::unread(self.classes, symbols, self.interfaces, *stop)
        };
        *stop = stop.or(lists.stop());
        let mut solved = Solved {
            traced: trace,
            lists,
            second: None,
            last: [None, None],
            gained: None,
            entries: Vec::new(),
            accepted: self.options.accepted,
            denied: Denied::default(),
            refused: None,
        };
        solved.second =
            self.ask_again(analysis, again, &solved.traced, Pass::Others, &asked, stop)?;
        Ok(Some(Owned {
            sites,
            asked,
            solved: Box::new(solved),
        }))
    }
}

/// The readers of the types that the answers of a run use.
#[derive(Default)]
struct Readers<'w, 's, 'a> {
    first: Option<ObjectReader<'w, 's, 'a>>,
    again: Option<ObjectReader<'w, 's, 'a>>,
    owned: Option<ObjectReader<'w, 's, 'a>>,
    owned_again: Option<ObjectReader<'w, 's, 'a>>,
    lasts: [[Option<ObjectReader<'w, 's, 'a>>; 2]; LAST.len()],
}

impl<'w, 's, 'a> World<'w, 's, 'a> {
    /// The answers for `distinct`, in ascending order, by every pass. `ascending`
    /// has the position there of each site as many times as it was asked. `stop`
    /// is as in [`World::ask_again`].
    fn answer<'l>(
        &self,
        analysis: &mut Analysis<'a, '_>,
        readers: &'l mut Readers<'w, 's, 'a>,
        distinct: &[Va],
        ascending: &[usize],
        stop: &mut Option<Exhaustion>,
    ) -> Result<Solved<'l, 'a>, AnalysisError>
    where
        'w: 'l,
    {
        let Readers {
            first: objects,
            again,
            owned,
            owned_again,
            lasts,
        } = readers;
        // A refused supposition is not looked for, so its functions keep the
        // answer of a flow that is not exact.
        analysis.suppose(self.options.accepted.program);
        if stop.is_none() {
            *objects = unless_spent(stop, self.reader(analysis.budget()))?;
        }
        let traced = trace::trace(
            analysis,
            self.classes,
            objects.as_mut(),
            distinct,
            self.options,
            *stop,
        )?;
        let lists = lists::read(
            self.classes,
            objects.as_ref().map(|objects| objects.entries().symbols()),
            self.interfaces,
            &traced,
            ascending,
            self.options.accepted,
            self.moves,
            analysis.budget(),
        )?;
        let mut solved = Solved {
            traced,
            lists,
            second: None,
            last: [None, None],
            gained: None,
            entries: Vec::new(),
            accepted: self.options.accepted,
            denied: Denied::default(),
            refused: None,
        };
        *stop = solved.traced.stop.or(solved.lists.stop());
        let traced = &solved.traced;
        solved.second = self.ask_again(analysis, again, traced, Pass::Others, ascending, stop)?;
        // What the second examination of an address adds comes after everything
        // that needs only the first one, which it takes nothing from.
        if gained::is_accepted(self.options) {
            solved.gained = self.gain(
                analysis,
                [owned, owned_again],
                &mut solved.traced,
                ascending,
                stop,
            )?;
        }
        // Reading the types can take most of a quota and only narrows an answer. By
        // now every answer that needs no interface has its text paid for, so a quota
        // that ends here takes none of them away. Those of the interfaces have theirs
        // before the object of a constructor is asked about.
        for (at, [last, owned]) in lasts.iter_mut().enumerate() {
            let before = solved.second.as_ref().map(|(second, _)| second);
            let pass = Pass::Last(LAST[at], before);
            let traced = &solved.traced;
            solved.last[at] = self.ask_again(analysis, last, traced, pass, ascending, stop)?;
            if let Some(Owned { asked, solved, .. }) = &mut solved.gained {
                let before = solved.second.as_ref().map(|(second, _)| second);
                let pass = Pass::Last(LAST[at], before);
                let traced = &solved.traced;
                solved.last[at] = self.ask_again(analysis, owned, traced, pass, asked, stop)?;
            }
        }
        Ok(solved)
    }

    /// Asks again the sites whose answer in `whole`, with nothing refused, rests
    /// on something that the caller refused, of those asked as `asked` has them.
    /// The others keep their answer.
    fn refuse<'l>(
        &self,
        analysis: &mut Analysis<'a, '_>,
        readers: &'l mut Readers<'w, 's, 'a>,
        whole: &Solved<'_, '_>,
        asked: &Asked,
        stop: &mut Option<Exhaustion>,
    ) -> Result<Option<Refused<'l, 'a>>, AnalysisError>
    where
        'w: 'l,
    {
        let mut again = Again::default();
        let filled = again.fill(whole, asked, self.options.accepted, analysis.budget());
        if unless_spent(stop, filled)?.is_none() {
            // Saying that the quota ended takes work of its own, which the sites
            // bound.
            again = Again::default();
            let mut own = Budget::default();
            again.fill(whole, asked, self.options.accepted, &mut own)?;
        }
        let Again {
            sites,
            distinct,
            ascending,
        } = again;
        if sites.is_empty() {
            return Ok(None);
        }
        let solved = self.answer(analysis, readers, &distinct, &ascending, stop)?;
        let solved = Box::new(solved);
        Ok(Some(Refused { sites, solved }))
    }
}

/// The sites to ask again without what the caller refused.
#[derive(Default)]
struct Again {
    /// [`Refused::sites`].
    sites: Vec<(usize, Lacks)>,
    distinct: Vec<Va>,
    /// The position in `distinct` of each one, as many times as it was asked, in
    /// ascending order.
    ascending: Vec<usize>,
}

impl Again {
    fn fill(
        &mut self,
        whole: &Solved<'_, '_>,
        asked: &Asked,
        accepted: Assumptions,
        budget: &mut Budget,
    ) -> Result<(), Error> {
        entered::pay_for_levels(whole, budget)?;
        for (at, &site) in asked.distinct.iter().enumerate() {
            let place = whole.whole(at);
            if !place.rests().is_subset(accepted) {
                budget.push(&mut self.sites, (at, place.lacking()))?;
                budget.push(&mut self.distinct, site)?;
            }
        }
        // One search of each time that a site was asked here, and one of each to be
        // counted and to be written.
        let asks = (3 * asked.ascending.len() + asked.distinct.len()) as u64;
        budget.work(asks * search_work(self.sites.len()))?;
        budget.allocate(&mut self.ascending, asked.ascending.len())?;
        let find = |at: &usize| self.sites.binary_search_by_key(at, |&(site, _)| site).ok();
        self.ascending
            .extend(asked.ascending.iter().filter_map(find));
        Ok(())
    }
}

#[cfg(test)]
thread_local!(static DIRECT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) });

/// While it lives the sites are only read without what is refused, so that a test sees what a
/// reading costs by a run that refuses it.
#[cfg(test)]
struct Direct(());

#[cfg(test)]
impl Direct {
    fn new() -> Self {
        DIRECT.set(true);
        Self(())
    }
}

#[cfg(test)]
impl Drop for Direct {
    fn drop(&mut self) {
        DIRECT.set(false);
    }
}

/// Where the table at `vmt` starts and ends. One without a known end has its first slot.
fn table_range(vmt: Va, end: Option<Va>) -> (u32, u32) {
    // An address of a PE32 has 32 bits.
    let start = vmt.0 as u32;
    let least = start.saturating_add(4);
    (start, end.map_or(least, |end| least.max(end.0 as u32)))
}

/// Where the table of each class of the image of the calls starts and ends, in order.
fn class_tables(set: &ImageSet<'_>, budget: &mut Budget) -> Result<ClassTables, Error> {
    let mut tables = Vec::new();
    if let Some(first) = set.images().first() {
        let index = first.classes();
        let classes = index.classes();
        budget.allocate(&mut tables, classes.len())?;
        budget.work(classes.len() as u64 * (1 + search_work(index.mark_count())))?;
        let range = |vmt| table_range(vmt, index.vmt_end(vmt));
        tables.extend(classes.iter().map(|class| range(class.vmt)));
        sort_by_key(&mut tables, budget, |&table| table)?;
    }
    Ok(ClassTables::new(tables))
}

/// Traces the calls and reads the tables, and gives `then` the answers, with
/// the position in the first trace of each site asked.
fn solve<T>(
    views: &[&PeView<'_>],
    sites: &[Va],
    options: &VcallOptions,
    budget: &mut Budget,
    then: impl FnOnce(VcallReport, &Solved<'_, '_>, &[usize]) -> Result<T, VcallError>,
) -> Result<T, VcallError> {
    let Some(&image) = views.first() else {
        return Err(Error::Malformed("no image").into());
    };
    // A quota that ends before any answer leaves every site incomplete. What
    // it takes to say so has a budget of its own, of a size that the sites
    // bound.
    let mut stop = None;
    let mut own = Budget::default();
    let asked = match unless_spent(&mut stop, Asked::of(sites, budget))? {
        Some(asked) => asked,
        None => Asked::of(sites, &mut own)?,
    };
    let none = ImageSet::build(&[], &mut own)?;
    let set = match stop {
        None => unless_spent(&mut stop, ImageSet::build(views, budget))?,
        Some(_) => None,
    };
    let classes = match &set {
        Some(set) => unless_spent(&mut stop, ClassWorld::build(set, budget))?,
        None => None,
    };
    let classes = match classes {
        Some(classes) => classes,
        None => ClassWorld::build(&none, &mut own)?,
    };
    let methods = match stop {
        None => unless_spent(&mut stop, MethodWorld::build(&classes, budget))?,
        Some(_) => None,
    };
    let mut analysis = match options.session_limits {
        Some(limits) => Analysis::with_session_limits(image, budget, limits),
        None => Analysis::new(image, budget),
    };
    if stop.is_none()
        && let Some(set) = &set
        && let Some(tables) = unless_spent(&mut stop, class_tables(set, analysis.budget()))?
    {
        analysis.watch_tables(tables);
    }
    let interfaces = Interfaces::default();
    let moves = Moves::new(classes.set());
    // What the code shows against an answer is looked for with nothing refused,
    // so that no refusal hides it.
    let whole = VcallOptions {
        accepted: Assumptions::ALL,
        ..*options
    };
    let whole = &whole;
    #[cfg(test)]
    let whole = if DIRECT.get() { options } else { whole };
    let world = World {
        classes: &classes,
        interfaces: &interfaces,
        moves: &moves,
        methods: methods.as_ref(),
        options: whole,
    };
    let mut readers = Readers::default();
    let (distinct, sites) = (&asked.distinct, &asked.ascending);
    let mut solved = world.answer(&mut analysis, &mut readers, distinct, sites, &mut stop)?;
    solved.entries = entered::ask(&mut analysis, &solved, sites)?;
    solved.denied = Denied::gather(&solved, sites, analysis.budget())?;
    let mut others = Readers::default();
    if options.accepted != whole.accepted {
        let world = World { options, ..world };
        solved.refused = world.refuse(&mut analysis, &mut others, &solved, &asked, &mut stop)?;
    }
    drop(analysis);
    let mut report = VcallReport {
        distinct: asked.distinct.len() as u64,
        functions: solved.functions(),
        ..VcallReport::default()
    };
    for (at, &(site, _)) in solved.traced.sites.iter().enumerate() {
        let place = solved.place(at);
        let fixed = |cause: &Exhaustion| is_fixed(*cause);
        if let Some(cause) = place.stopped().filter(|cause| !fixed(cause)) {
            report.incomplete.add(site, cause);
        }
        if let Some(cause) = place.unread.filter(|cause| !fixed(cause)) {
            report.unread.add(site, cause);
        }
        let entry = entered::unread(place.entry);
        if let Some(cause) = entry.filter(|cause| !fixed(cause)) {
            report.unentered.add(site, cause);
        }
        let causes = [place.stopped(), place.unread, entry];
        let limit = || causes.into_iter().flatten().find(fixed);
        if let Some(cause) = place.limit().or_else(limit) {
            report.limited.add(site, cause);
        }
    }
    for image in set.iter().flat_map(ImageSet::images) {
        report.tables.add_exports(image.exports());
        report.tables.add_imports(image.imports());
        report.tables.add_relocations(image.classes());
    }
    for one in set.iter().flat_map(ImageSet::mismatches) {
        // No more than the pairs of files of a command line.
        report.mismatches.push(Unused {
            module: one.module,
            importer: one.importer,
            kept: one.kept,
            lacking: one.lacking,
            first: match one.first {
                ImportTarget::Name { name, .. } => safe_bytes(name),
                ImportTarget::Ordinal(ordinal) => format!("#{ordinal}"),
            },
        });
    }
    then(report, &solved, &asked.places)
}
