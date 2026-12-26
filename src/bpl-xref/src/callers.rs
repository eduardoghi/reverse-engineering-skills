//! Who enters a function.
//!
//! [`Analysis::callers`] lists the direct branches to the start of a function
//! that some exact flow holds, each with the start of that flow, and says
//! whether they are all of them. The list is closed only when nothing in the
//! file gives another way in, and an answer that needs every caller asks
//! [`CallerSet::every`], under what a file cannot say ([`CLOSED`]). Otherwise
//! the first reason found leaves it open ([`OpenCause`]), and its callers are
//! some of them.
//!
//! The reasons are looked for from the cheapest to the dearest, and the first
//! one ends the search, since most functions of a package are exported or
//! have their address taken, and some have thousands of callers. So an open
//! list may have no callers at all, which does not say that there are none.
//!
//! A quota gives [`CallerState::Refused`], also when it only weakened a flow
//! that could be exact under a larger one, and never an open list or a
//! shorter one called closed. An answer is kept for the session, but not one
//! that another quota than those of a single flow refused.

use std::collections::BTreeMap;

use crate::analysis::{Analysis, AnalysisError, CLAIM_BATCH};
use crate::cfg::{CfgError, CfgStop, QuotaKind, search_work};
use crate::claim::{AddressClaim, HolderQuery, Holders, Reading};
use crate::locate::{Coverage, Exhaustion};
use crate::program::{ProgramSet, Supposition};
use crate::rtti::read_u32_at;
use crate::sites::{BranchForm, EntrySite, parent_exhaustion};
use crate::symbols::TableState;
use crate::xref::ReferenceSource;
use crate::{Budget, Error, PeView, Rva, Va};

mod received;
pub use received::{Param, Part, Passed, Received, ReceivedState};

/// What a closed list of callers supposes.
pub const CLOSED: ProgramSet =
    ProgramSet::of(Supposition::KnownAddresses).union(ProgramSet::of(Supposition::IndexedOwners));

/// How a caller enters the function.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum EdgeKind {
    Call,
    /// A jump, which leaves the registers as they were.
    Tail,
    /// `loop`, `loope` or `loopne`, which takes one from ECX before it jumps.
    Loop,
}

/// A direct branch to the function, in the exact flow of `function`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Caller {
    pub function: Va,
    /// Where the instruction starts, at its first prefix.
    pub site: Va,
    pub kind: EdgeKind,
}

/// Why there may be another way into a function, in the order in which they
/// are looked for.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum OpenCause {
    /// The address is not a start of the code index, so no branch to it was
    /// looked for.
    NotAStart,
    /// The export table is damaged, so it may have the function.
    ExportsUnknown,
    /// The image exports the function, by name or only by ordinal.
    Exported,
    /// The TLS directory cannot be read, so a callback may be the function.
    LoaderUnknown,
    /// The loader calls it, as the entry point or a TLS callback.
    LoaderEntry,
    /// No relocations tell which numbers of the image are addresses, or
    /// their table is damaged.
    PointersUnknown,
    /// A relocated dword of the image has the address of the function.
    Pointed,
    /// The flow of another start holds the first instruction of the function,
    /// by a jump or by running into it.
    HeldElsewhere,
    /// The flow of a start before the function, or before one of the
    /// branches, may miss a path that leads there.
    NeighbourUnsettled,
    /// Bytes that encode a branch to the function are in no exact flow as an
    /// instruction, and nothing proves that they are not one.
    SiteUnverified,
    /// Nothing in the image enters the function.
    NoCaller,
}

impl OpenCause {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::NotAStart => "not-a-start",
            Self::ExportsUnknown => "exports-unknown",
            Self::Exported => "exported",
            Self::LoaderUnknown => "loader-unknown",
            Self::LoaderEntry => "loader-entry",
            Self::PointersUnknown => "pointers-unknown",
            Self::Pointed => "pointed",
            Self::HeldElsewhere => "held-elsewhere",
            Self::NeighbourUnsettled => "neighbour-unsettled",
            Self::SiteUnverified => "site-unverified",
            Self::NoCaller => "no-caller",
        }
    }
}

/// Whether a list has every caller.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CallerState {
    /// It has, under [`CLOSED`].
    Closed,
    Open(OpenCause),
    /// A quota stopped the search.
    Refused(Exhaustion),
}

/// The callers of one function.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CallerSet<'s> {
    state: CallerState,
    callers: &'s [Caller],
}

impl<'s> CallerSet<'s> {
    pub fn state(&self) -> CallerState {
        self.state
    }

    /// Every caller, when the list is closed and `allowed` has what that
    /// supposes.
    pub fn every(&self, allowed: ProgramSet) -> Option<&'s [Caller]> {
        (self.state == CallerState::Closed && CLOSED.is_subset(allowed)).then_some(self.callers)
    }

    /// The callers found, by the address of the branch. Each one is a caller,
    /// and others may exist.
    pub fn known(&self) -> &'s [Caller] {
        self.callers
    }
}

/// What the caller queries keep in a session.
#[derive(Default)]
pub(crate) struct CallerSession {
    sets: BTreeMap<Va, Stored>,
    /// The callers of every kept answer, and after them those of the last one
    /// when it was not kept.
    callers: Vec<Caller>,
    kept: usize,
    loader: Option<Loader>,
    keys: Vec<HolderQuery>,
    answers: Vec<AddressClaim<Holders>>,
}

#[derive(Clone, Copy)]
struct Stored {
    first: usize,
    len: usize,
    state: CallerState,
}

/// Bytes charged for one kept answer, as for the entries of the effects.
const STORED_ENTRY: u64 = 2 * size_of::<(Va, Stored)>() as u64;

/// What the loader calls by itself.
struct Loader {
    entries: Vec<Va>,
    /// Whether every one of them was read.
    known: bool,
}

/// Why a search ended without an answer.
enum Stop {
    Quota(Exhaustion),
    Failed(AnalysisError),
}

impl From<Error> for Stop {
    fn from(error: Error) -> Self {
        match parent_exhaustion(&error) {
            Some(cause) => Self::Quota(cause),
            None => Self::Failed(error.into()),
        }
    }
}

impl From<CfgError> for Stop {
    fn from(error: CfgError) -> Self {
        match error {
            CfgError::Exhausted(resource) => Self::Quota(Exhaustion::Cfg(resource)),
            error => Self::Failed(AnalysisError::Flow(error)),
        }
    }
}

impl From<AnalysisError> for Stop {
    fn from(error: AnalysisError) -> Self {
        match error {
            AnalysisError::Index(error) => error.into(),
            AnalysisError::Flow(error) => error.into(),
        }
    }
}

impl From<CfgStop> for Stop {
    fn from(stop: CfgStop) -> Self {
        Self::Quota(Exhaustion::Cfg(stop.resource()))
    }
}

/// What the readings of one address leave to say.
#[derive(Default)]
struct Doubts {
    open: Option<OpenCause>,
    stopped: Option<Exhaustion>,
}

impl Doubts {
    fn open(&mut self, cause: OpenCause) {
        self.open.get_or_insert(cause);
    }

    fn stop(&mut self, cause: Exhaustion) {
        self.stopped.get_or_insert(cause);
    }

    /// Counts a reading that proves nothing. `held` is the reason of a flow
    /// that has code there. A quota that weakened the flow is no reason, since
    /// a larger one may give another reading.
    fn doubt(&mut self, reading: Reading, weakened: Option<Exhaustion>, held: OpenCause) {
        let cause = match reading {
            Reading::Exact(_) | Reading::Absent => return,
            Reading::Refused(cause) => return self.stop(cause),
            Reading::Loose => held,
            Reading::Unsettled => OpenCause::NeighbourUnsettled,
        };
        match weakened {
            Some(quota) => self.stop(quota),
            None => self.open(cause),
        }
    }

    /// A reason that some flow proves stands whatever a quota left out.
    fn settle(self) -> Result<Option<CallerState>, Stop> {
        match (self.open, self.stopped) {
            (Some(cause), _) => Ok(Some(CallerState::Open(cause))),
            (None, Some(quota)) => Err(Stop::Quota(quota)),
            (None, None) => Ok(None),
        }
    }
}

impl Analysis<'_, '_> {
    /// The callers of the function that starts at `function`.
    pub fn callers(&mut self, function: Va) -> Result<CallerSet<'_>, AnalysisError> {
        let mut session = std::mem::take(&mut self.callers);
        let found = self.callers_in(&mut session, function);
        self.callers = session;
        let Stored { first, len, state } = found?;
        Ok(CallerSet {
            state,
            callers: &self.callers.callers[first..first + len],
        })
    }

    fn callers_in(
        &mut self,
        session: &mut CallerSession,
        function: Va,
    ) -> Result<Stored, AnalysisError> {
        let first = session.kept;
        session.callers.truncate(first);
        let search = search_work(session.sets.len());
        let state = match self.budget().work(search) {
            Ok(()) => {
                if let Some(&stored) = session.sets.get(&function) {
                    return Ok(stored);
                }
                self.find_callers(session, function)
            }
            Err(error) => Err(error.into()),
        };
        let state = match state {
            Ok(state) => state,
            Err(Stop::Quota(cause)) => CallerState::Refused(cause),
            Err(Stop::Failed(error)) => return Err(error),
        };
        let stored = Stored {
            first,
            len: session.callers.len() - first,
            state,
        };
        let stands = match state {
            CallerState::Refused(cause) => cause.kind() == QuotaKind::PerOperation,
            CallerState::Closed | CallerState::Open(_) => true,
        };
        if stands && self.budget().reserve(STORED_ENTRY).is_ok() {
            session.sets.insert(function, stored);
            session.kept = session.callers.len();
        }
        Ok(stored)
    }

    fn find_callers(
        &mut self,
        session: &mut CallerSession,
        function: Va,
    ) -> Result<CallerState, Stop> {
        let open = |cause| Ok(CallerState::Open(cause));
        if let Some(cause) = self.named_entry(session, function)? {
            return open(cause);
        }
        if let Some(cause) = self.taken_address(function)? {
            return open(cause);
        }
        let budget = self.budget();
        budget.allocate(&mut session.keys, CLAIM_BATCH)?;
        budget.allocate(&mut session.answers, CLAIM_BATCH)?;

        session.keys.clear();
        session.keys.push(HolderQuery(function));
        self.ask_holders(session)?;
        let mut doubts = Doubts::default();
        let holders = &session.answers[0].site;
        if let Some(cause) = holders.refused {
            doubts.stop(cause);
        }
        for holder in holders.iter().filter(|holder| holder.start != function) {
            if let Reading::Exact(_) = holder.reading {
                doubts.open(OpenCause::HeldElsewhere);
            }
            doubts.doubt(holder.reading, holder.weakened, OpenCause::HeldElsewhere);
        }
        if let Some(state) = doubts.settle()? {
            return Ok(state);
        }

        let search = 2 * search_work(self.branches()?.sites().len());
        self.budget().work(search)?;
        let count = self.branches()?.of(function).map_err(Stop::Quota)?.len();
        let first = session.callers.len();
        for from in (0..count).step_by(CLAIM_BATCH) {
            let to = count.min(from + CLAIM_BATCH);
            self.budget().work((to - from) as u64)?;
            let mut batch = [None; CLAIM_BATCH];
            let sites = self.branches()?.of(function).map_err(Stop::Quota)?;
            session.keys.clear();
            for (slot, site) in batch.iter_mut().zip(&sites[from..to]) {
                *slot = Some(*site);
                session.keys.push(HolderQuery(site.site()));
            }
            self.ask_holders(session)?;
            let image = self.image();
            let mut doubts = Doubts::default();
            for (site, answer) in batch.iter().flatten().zip(&session.answers) {
                let callers = &mut session.callers;
                let budget = self.budget();
                read_site(
                    image,
                    function,
                    site,
                    &answer.site,
                    &mut doubts,
                    callers,
                    budget,
                )?;
            }
            if let Some(state) = doubts.settle()? {
                return Ok(state);
            }
        }
        if session.callers.len() == first {
            return open(OpenCause::NoCaller);
        }
        Ok(CallerState::Closed)
    }

    /// Whether another module or the loader enters the function by itself.
    fn named_entry(
        &mut self,
        session: &mut CallerSession,
        function: Va,
    ) -> Result<Option<OpenCause>, Stop> {
        let starts = search_work(self.code_index()?.starts().len());
        self.budget().work(starts)?;
        let image = self.image();
        let rva = image.va_to_rva(function);
        let Some(rva) = rva.filter(|_| {
            self.code_index()
                .is_ok_and(|index| index.contains(function))
        }) else {
            return Ok(Some(OpenCause::NotAStart));
        };
        let (exports, budget) = self.exports_with_budget()?;
        match exports.status().state() {
            TableState::Absent | TableState::Complete => {}
            TableState::Partial | TableState::Invalid => {
                return Ok(Some(OpenCause::ExportsUnknown));
            }
        }
        budget.work(search_work(exports.address_records()))?;
        if exports.ordinals_at(rva).next().is_some() {
            return Ok(Some(OpenCause::Exported));
        }
        if session.loader.is_none() {
            session.loader = Some(Loader::read(image, budget)?);
        }
        let loader = session.loader.as_ref().expect("read above");
        budget.work(loader.entries.len() as u64)?;
        Ok(if loader.entries.contains(&function) {
            Some(OpenCause::LoaderEntry)
        } else if loader.known {
            None
        } else {
            Some(OpenCause::LoaderUnknown)
        })
    }

    /// Whether some dword of the image has the address of the function, or
    /// may have it.
    fn taken_address(&mut self, function: Va) -> Result<Option<OpenCause>, Stop> {
        let image = self.image();
        let (references, _) = self.references()?;
        // Without a table, the index would search the code for each function.
        let listed = references.source() == ReferenceSource::Relocation
            && references.status().state() == TableState::Complete;
        if !listed || !self.relocations_are_exact()? {
            return Ok(Some(OpenCause::PointersUnknown));
        }
        let (references, budget) = self.references()?;
        let pointed = !references
            .references(image, &[function], budget)?
            .is_empty();
        Ok(pointed.then_some(OpenCause::Pointed))
    }

    fn relocations_are_exact(&mut self) -> Result<bool, Stop> {
        let image = self.image();
        self.with_session(|cfg| {
            let relocations = cfg.take_relocations(image)?;
            let exact = relocations.is_exact();
            cfg.return_relocations(relocations);
            Ok(exact)
        })
    }

    /// Asks who holds each of `session.keys`, in the order of the keys.
    fn ask_holders(&mut self, session: &mut CallerSession) -> Result<(), Stop> {
        session.answers.clear();
        self.with_locator(|locator, cache, cfg| {
            locator.claims_into(cache, cfg, &session.keys, &mut session.answers)
        })??;
        Ok(())
    }
}

/// Reads who holds `entry`, a branch to `function`, adds the flows that have
/// it as an instruction to `callers`, and counts what keeps the list from
/// being whole.
fn read_site(
    image: &PeView<'_>,
    function: Va,
    entry: &EntrySite,
    holders: &Holders,
    doubts: &mut Doubts,
    callers: &mut Vec<Caller>,
    budget: &mut Budget,
) -> Result<(), Stop> {
    let site = entry.site();
    let kind = match entry.form {
        BranchForm::Call => EdgeKind::Call,
        BranchForm::Loop8 { .. } if !entry.is_jecxz() => EdgeKind::Loop,
        _ => EdgeKind::Tail,
    };
    if let Some(cause) = holders.refused {
        doubts.stop(cause);
        return Ok(());
    }
    let (mut branch, mut other) = (false, false);
    for holder in holders.iter() {
        doubts.doubt(holder.reading, holder.weakened, OpenCause::SiteUnverified);
        let Reading::Exact(coverage) = holder.reading else {
            continue;
        };
        let instruction = match coverage {
            Coverage::Start { len } => Some((site, len)),
            Coverage::Inside { start, len } => Some((start, len)),
            Coverage::Data { .. } => None,
        };
        let same = match instruction {
            Some((start, len)) => {
                budget.work(u64::from(len))?;
                bytes_between(image, start, site).is_some_and(|before| entry.is(before, len))
            }
            None => false,
        };
        if !same {
            other = true;
            continue;
        }
        branch = true;
        let from = instruction.map_or(site, |(start, _)| start);
        // A jump of a flow to its own start is a loop inside it. One of 16
        // bits leaves the flow, which does not follow it.
        if holder.start == function && kind != EdgeKind::Call && !entry.word {
            continue;
        }
        let caller = Caller {
            function: holder.start,
            site: from,
            kind,
        };
        budget.push(callers, caller)?;
    }
    if branch && other || !branch && !holders.omitted && doubts.stopped.is_none() {
        doubts.open(OpenCause::SiteUnverified);
    }
    Ok(())
}

fn bytes_between<'a>(image: &PeView<'a>, start: Va, end: Va) -> Option<&'a [u8]> {
    let (rva, bytes) = image.mapped_part(image.va_to_rva(start)?)?;
    let from = start
        .0
        .checked_sub(image.image_base().0 + u64::from(rva.0))?;
    bytes.get(from as usize..(from + end.0.checked_sub(start.0)?) as usize)
}

impl Loader {
    fn read(image: &PeView<'_>, budget: &mut Budget) -> crate::Result<Self> {
        let mut loader = Self {
            entries: Vec::new(),
            known: true,
        };
        if let Some(entry) = image.entry_point() {
            budget.push(&mut loader.entries, entry)?;
        }
        let directory = image.directory(object::pe::IMAGE_DIRECTORY_ENTRY_TLS);
        let Ok(Some(directory)) = directory else {
            loader.known = directory.is_ok();
            return Ok(loader);
        };
        // The fourth dword of the directory is the address of the list, which
        // ends at a zero.
        let list = image.rva_to_va(Rva(directory.rva.0.saturating_add(12)));
        let list = match list {
            Some(at) => read_u32_at(image, at, budget)?,
            None => None,
        };
        let Some(list) = list else {
            loader.known = false;
            return Ok(loader);
        };
        let mut at = Va(u64::from(list));
        while at.0 != 0 {
            match read_u32_at(image, at, budget)? {
                Some(0) => break,
                Some(callback) => {
                    budget.push(&mut loader.entries, Va(u64::from(callback)))?;
                    at.0 += 4;
                }
                None => {
                    loader.known = false;
                    break;
                }
            }
        }
        Ok(loader)
    }
}
