//! Who enters a function.
//!
//! [`Analysis::callers`] lists the direct branches to the start of a function
//! that some exact flow holds, each with the start of that flow, and says
//! whether they are all of them. The list is closed only when nothing in the
//! file gives another way in, neither to the function nor to the middle of a
//! caller, whose registers would then have other values than those read from
//! its start. An answer that needs every caller asks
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
use std::ops::Range;

use crate::analysis::{Analysis, AnalysisError, CLAIM_BATCH, FlowRefusal};
use crate::cfg::{CfgError, CfgStop, Flow, FrameKind, QuotaKind, search_work};
use crate::claim::{AddressClaim, FlowDoubt, HolderQuery, Holders, Reading};
use crate::locate::{Coverage, Exhaustion, MAX_CANDIDATES};
use crate::program::{ProgramSet, Supposition};
use crate::rtti::read_u32_at;
use crate::sites::{BranchForm, EntrySite, parent_exhaustion};
use crate::sorting::sort_by_key;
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
    /// Only a call or a jump says that the function starts there, so nothing
    /// shows that what comes before does not run into it.
    CalledOnly,
    /// The image exports an address in the middle of a caller, or publishes a
    /// method there.
    InsideNamed,
    /// The loader enters a caller in its middle, by the entry point or a TLS
    /// callback.
    InsideLoader,
    /// A relocated dword has an address in the middle of a caller, and it is
    /// not of a table nor of an exception frame of the caller.
    InsidePointed,
    /// A `call` goes to the middle of a caller.
    InsideCalled,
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
            Self::CalledOnly => "called-only",
            Self::InsideNamed => "inside-named",
            Self::InsideLoader => "inside-loader",
            Self::InsidePointed => "inside-pointed",
            Self::InsideCalled => "inside-called",
        }
    }
}

/// Whether a list has every caller.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CallerState {
    /// It has, under [`CLOSED`].
    Closed,
    /// It may lack some, for a reason that stands alone. There may be others,
    /// and with less work left another one may be found.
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
    /// The ways into the middle of each function asked, in `inside`.
    entered: BTreeMap<Va, (u32, u32)>,
    inside: Vec<Inside>,
    body: Body,
}

/// Something that enters a function at an instruction that is not its first.
#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
struct Inside {
    cause: OpenCause,
    at: Va,
}

/// What the flow of a function has at its addresses, as RVAs.
#[derive(Default)]
struct Body {
    /// Its instructions, without what is between them, in order.
    spans: Vec<(u32, u32)>,
    /// Its tables, in order.
    tables: Vec<(u32, u32)>,
    /// Where the RTL goes back to it from its exception frames.
    frames: Vec<u32>,
    /// The bytes of a call to its middle, by target.
    calls: Vec<EntrySite>,
}

impl Body {
    fn holds(spans: &[(u32, u32)], rva: u32) -> bool {
        let next = spans.partition_point(|&(start, _)| start <= rva);
        next.checked_sub(1).is_some_and(|at| rva < spans[at].1)
    }

    fn read(&mut self, flow: &Flow, budget: &mut Budget) -> crate::Result<()> {
        self.spans.clear();
        self.tables.clear();
        self.frames.clear();
        let (blocks, tables) = (flow.blocks.len(), flow.data_ranges.len());
        let frames = flow.exception_frames.len();
        budget.work((blocks + tables + frames) as u64)?;
        for block in &flow.blocks {
            let end = block.start_rva + u32::from(block.len);
            match self.spans.last_mut() {
                Some((_, last)) if *last == block.start_rva => *last = end,
                _ => budget.push(&mut self.spans, (block.start_rva, end))?,
            }
        }
        for table in &flow.data_ranges {
            let end = table.start_rva + table.len;
            budget.push(&mut self.tables, (table.start_rva, end))?;
        }
        for frame in &flow.exception_frames {
            budget.push(&mut self.frames, frame.handler_rva)?;
            if frame.kind == FrameKind::Finally {
                budget.push(&mut self.frames, frame.cont_rva)?;
            }
        }
        budget.sort(self.frames.len())?;
        sort_by_key(&mut self.frames, budget, |&item| item)?;
        Ok(())
    }

    /// Whether the dword at `site` with the address `target` is one that the
    /// flow follows, of one of its tables or of the code of a frame.
    fn follows(&self, site: u32, target: u32) -> bool {
        Self::holds(&self.tables, site)
            || self.frames.binary_search(&target).is_ok() && Self::holds(&self.spans, site)
    }
}

/// Bytes charged for one function whose ways in were looked for, as for a kept
/// answer.
const ENTERED_ENTRY: u64 = 2 * size_of::<(Va, (u32, u32))>() as u64;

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

    /// A reason that some flow proves stands whatever a quota left out, for an
    /// answer that has nothing else.
    fn reason(self) -> Result<Option<CallerState>, Stop> {
        match self.open {
            Some(cause) => Ok(Some(CallerState::Open(cause))),
            None => self.settle(),
        }
    }

    /// A quota comes before any reason, since a larger one may find more
    /// callers, or read a branch otherwise.
    fn settle(self) -> Result<Option<CallerState>, Stop> {
        match self.stopped {
            Some(quota) => Err(Stop::Quota(quota)),
            None => Ok(self.open.map(CallerState::Open)),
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

    /// Whether the list of the callers of `function` may be closed or have some
    /// of them, by the reasons that need no flow. `false` is what
    /// [`Analysis::callers`] says too, and costs little.
    pub(crate) fn may_know_callers(
        &mut self,
        function: Va,
    ) -> Result<Result<bool, Exhaustion>, AnalysisError> {
        let mut session = std::mem::take(&mut self.callers);
        let named = self.named_entry(&mut session, function);
        self.callers = session;
        let open = named.and_then(|open| match open {
            None => self.taken_address(function),
            some => Ok(some),
        });
        match open {
            Ok(open) => Ok(Ok(open.is_none())),
            Err(Stop::Quota(cause)) => Ok(Err(cause)),
            Err(Stop::Failed(error)) => Err(error),
        }
    }

    /// Adds the callers of `function` to `into`, and says how their list is.
    pub(crate) fn copy_callers(
        &mut self,
        function: Va,
        into: &mut Vec<Caller>,
    ) -> Result<CallerState, AnalysisError> {
        let mut session = std::mem::take(&mut self.callers);
        let copied = self.callers_in(&mut session, function).and_then(|set| {
            self.budget().work(set.len as u64)?;
            self.budget().allocate(into, set.len)?;
            into.extend_from_slice(&session.callers[set.first..set.first + set.len]);
            Ok(set.state)
        });
        self.callers = session;
        copied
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
        if let Some(state) = doubts.reason()? {
            return Ok(state);
        }

        let search = 2 * search_work(self.branches()?.sites().len());
        self.budget().work(search)?;
        let count = self.branches()?.of(function).map_err(Stop::Quota)?.len();
        let first = session.callers.len();
        let mut loops = false;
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
                loops |= read_site(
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
        let starts = search_work(self.code_index()?.starts().len());
        self.budget().work(starts)?;
        let start = self.code_index()?.start(function);
        if start.is_some_and(|start| start.needs_its_caller()) {
            return open(OpenCause::CalledOnly);
        }
        Ok(
            match self.entered_inside(session, function, first, loops)? {
                Some(cause) => CallerState::Open(cause),
                None => CallerState::Closed,
            },
        )
    }

    /// Whether something enters the middle of one of the callers from `first`
    /// on and goes on to its branch, whose registers may then have other
    /// values than those that they have for who entered at its start. An
    /// address that is another caller by the same branch counts as that one.
    /// The function itself is one of them when it `loops` back to its start.
    fn entered_inside(
        &mut self,
        session: &mut CallerSession,
        function: Va,
        first: usize,
        loops: bool,
    ) -> Result<Option<OpenCause>, Stop> {
        if loops {
            let ways = self.ways_inside(session, function)?;
            if let Some(cause) = self.leads_to(&session.inside[ways], function, function, &[])? {
                return Ok(Some(cause));
            }
        }
        let last = session.callers.len();
        for at in first..last {
            let caller = session.callers[at];
            let ways = self.ways_inside(session, caller.function)?;
            // Those of one branch are together, and are not more than these.
            self.budget().work(MAX_CANDIDATES as u64)?;
            let same = |other: &&Caller| other.site == caller.site;
            let before = session.callers[first..at].iter().rev().take_while(same);
            let after = session.callers[at..last].iter().take_while(same);
            let together = at - before.count()..at + after.count();
            let (ways, together) = (&session.inside[ways], &session.callers[together]);
            if let Some(cause) = self.leads_to(ways, caller.function, caller.site, together)? {
                return Ok(Some(cause));
            }
        }
        Ok(None)
    }

    /// The first of the `ways` into the middle of the function at `start` from
    /// which its exact flow goes on to `to`, without those that are a start of
    /// `others`.
    fn leads_to(
        &mut self,
        ways: &[Inside],
        start: Va,
        to: Va,
        others: &[Caller],
    ) -> Result<Option<OpenCause>, Stop> {
        self.budget()
            .work((ways.len() * others.len().max(1)) as u64)?;
        let own = |way: &&Inside| !others.iter().any(|other| other.function == way.at);
        if !ways.iter().any(|way| own(&way)) {
            return Ok(None);
        }
        let base = self.image().image_base().0;
        let rva = |va: Va| (va.0 - base) as u32;
        self.with_exact_flow(start, |_, flow, cfg| {
            let flow = exact(flow)?;
            let budget = cfg.parent_mut();
            let search = search_work(flow.blocks.len());
            budget.work(search + flow.blocks.len() as u64)?;
            let last = flow.block_starts().partition_point(|&one| one <= rva(to));
            let mut seen = Vec::new();
            budget.allocate(&mut seen, flow.blocks.len())?;
            seen.resize(flow.blocks.len(), false);
            let mut open = Vec::new();
            for way in ways.iter().filter(own) {
                budget.work(search)?;
                // Past the start of a block the bytes may be read otherwise.
                let Ok(at) = flow.block_starts().binary_search(&rva(way.at)) else {
                    return Ok(Some(way.cause));
                };
                if !std::mem::replace(&mut seen[at], true) {
                    budget.push(&mut open, at)?;
                }
                while let Some(at) = open.pop() {
                    if at + 1 == last {
                        return Ok(Some(way.cause));
                    }
                    let block = &flow.blocks[at];
                    let first = block.edge_first as usize;
                    let edges = &flow.edges[first..first + usize::from(block.edge_count)];
                    budget.work(edges.len() as u64 * search)?;
                    for edge in edges {
                        let next = flow.block_starts().binary_search(&edge.target_rva);
                        if let Ok(next) = next
                            && !std::mem::replace(&mut seen[next], true)
                        {
                            budget.push(&mut open, next)?;
                        }
                    }
                }
            }
            Ok(None)
        })?
    }

    /// Sorts the ways from `first` on, which the caller paid for, or drops them.
    fn order_inside<K: Ord>(
        &mut self,
        inside: &mut Vec<Inside>,
        first: usize,
        key: impl Fn(&Inside) -> K,
    ) -> Result<(), Stop> {
        sort_by_key(&mut inside[first..], self.budget(), key).map_err(|error| {
            inside.truncate(first);
            error.into()
        })
    }

    /// The ways into the middle of the function at `start`, whose flow is
    /// exact, as a part of `session.inside`.
    fn ways_inside(
        &mut self,
        session: &mut CallerSession,
        start: Va,
    ) -> Result<Range<usize>, Stop> {
        self.budget().work(search_work(session.entered.len()))?;
        if let Some(&(from, to)) = session.entered.get(&start) {
            return Ok(from as usize..to as usize);
        }
        let first = session.inside.len();
        let mut body = std::mem::take(&mut session.body);
        let found = self.find_inside(session, &mut body, start);
        session.body = body;
        let kept = found.and_then(|()| {
            let budget = self.budget();
            for _ in 0..2 {
                budget.sort(session.inside.len() - first)?;
            }
            Ok(budget.reserve(ENTERED_ENTRY)?)
        });
        if let Err(stop) = kept {
            session.inside.truncate(first);
            return Err(stop);
        }
        // Each address once, with the first of its causes.
        self.order_inside(&mut session.inside, first, |way| (way.at, way.cause))?;
        let mut last = first;
        for at in first..session.inside.len() {
            if at == first || session.inside[last - 1].at != session.inside[at].at {
                session.inside[last] = session.inside[at];
                last += 1;
            }
        }
        session.inside.truncate(last);
        self.order_inside(&mut session.inside, first, |&way| way)?;
        let kept = (first as u32, last as u32);
        session.entered.insert(start, kept);
        Ok(first..last)
    }

    fn find_inside(
        &mut self,
        session: &mut CallerSession,
        body: &mut Body,
        start: Va,
    ) -> Result<(), Stop> {
        let loader = session.loader.as_ref().expect("read for the function");
        let (entries, inside) = (&loader.entries, &mut session.inside);
        body.calls.clear();
        self.with_exact_flow(start, |_, flow, cfg| {
            exact(flow).and_then(|flow| Ok(body.read(flow, cfg.parent_mut())?))
        })??;
        let base = self.image().image_base().0;
        let va = |rva: u32| Va(base + u64::from(rva));
        let rva = |va: Va| (va.0 - base) as u32;
        let search = search_work(body.spans.len());
        self.budget().work(entries.len() as u64 * search)?;
        for &at in entries.iter().filter(|&&at| at != start) {
            let own = self.image().va_to_rva(at);
            if own.is_some_and(|rva| Body::holds(&body.spans, rva.0)) {
                let cause = OpenCause::InsideLoader;
                self.budget().push(inside, Inside { at, cause })?;
            }
        }
        for &(from, to) in &body.spans {
            let (from, to) = (va(from), va(to));
            let searches = search_work(self.code_index()?.starts().len());
            self.budget().work(2 * searches)?;
            let starts = self.code_index()?.starts();
            let first = starts.partition_point(|one| one.va < from);
            let last = starts.partition_point(|one| one.va < to);
            self.budget().work((last - first) as u64)?;
            for at in first..last {
                let one = self.code_index()?.starts()[at];
                if one.va != start && one.is_metadata() {
                    let cause = OpenCause::InsideNamed;
                    self.budget().push(inside, Inside { at: one.va, cause })?;
                }
            }
            let (references, budget) = self.references()?;
            let count = references.relocated_between(from, to, budget)?;
            for &(at, site) in count {
                let tables = search_work(body.tables.len()) + search_work(body.spans.len());
                budget.work(tables + search_work(body.frames.len()))?;
                if at != start && !body.follows(rva(site), rva(at)) {
                    let cause = OpenCause::InsidePointed;
                    budget.push(inside, Inside { at, cause })?;
                }
            }
            let (branches, budget) = self.branches_and_budget()?;
            budget.work(2 * search_work(branches.sites().len()))?;
            let sites = branches.between(from, to).map_err(Stop::Quota)?;
            budget.work(sites.len() as u64)?;
            for site in sites {
                if site.target() != start && site.form == BranchForm::Call {
                    budget.push(&mut body.calls, *site)?;
                }
            }
        }
        let mut called = None;
        for site in &body.calls {
            // One call to an address is enough.
            let (at, cause) = (site.target(), OpenCause::InsideCalled);
            if called != Some(at) && self.is_call(session, site)? {
                called = Some(at);
                self.budget()
                    .push(&mut session.inside, Inside { at, cause })?;
            }
        }
        Ok(())
    }

    /// Whether `entry` may be a call. It is not one when an exact flow has its
    /// bytes in something else and no flow has code there that is not known,
    /// since [`Supposition::IndexedOwners`] is that nothing begins to decode
    /// inside an instruction.
    fn is_call(&mut self, session: &mut CallerSession, entry: &EntrySite) -> Result<bool, Stop> {
        session.keys.clear();
        session.keys.push(HolderQuery(entry.site()));
        self.ask_holders(session)?;
        let (image, holders) = (self.image(), &session.answers[0].site);
        let (mut other, mut doubts) = (false, Doubts::default());
        if let Some(cause) = holders.refused {
            doubts.stop(cause);
        }
        for holder in holders.iter() {
            match holder.reading {
                Reading::Exact(coverage) => {
                    if instruction_of(image, entry, coverage, self.budget())?.is_some() {
                        return Ok(true);
                    }
                    other = true;
                }
                Reading::Absent | Reading::Unsettled => {}
                Reading::Loose | Reading::Refused(_) => {
                    doubts.doubt(holder.reading, holder.weakened, OpenCause::SiteUnverified);
                }
            }
        }
        Ok(doubts.settle()?.is_some() || !other)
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
        let (references, _) = self.references()?;
        // Without a table, the index would search the code for each function.
        let listed = references.source() == ReferenceSource::Relocation
            && references.status().state() == TableState::Complete;
        if !listed || !self.relocations_are_exact()? {
            return Ok(Some(OpenCause::PointersUnknown));
        }
        let (references, budget) = self.references()?;
        let pointed = references.is_relocated(function, budget)?;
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

/// The flow of a caller, which is exact unless a quota stops it.
fn exact(flow: Result<&Flow, FlowRefusal>) -> Result<&Flow, Stop> {
    match flow {
        Ok(flow) => Ok(flow),
        Err(FlowRefusal::Exhausted(resource) | FlowRefusal::Doubt(FlowDoubt::Budget(resource))) => {
            Err(Stop::Quota(Exhaustion::Cfg(resource)))
        }
        Err(FlowRefusal::Parent(error)) => Err(error.into()),
        Err(FlowRefusal::Doubt(FlowDoubt::Weak(_))) => {
            Err(Error::Malformed("a caller without an exact flow").into())
        }
    }
}

/// Reads who holds `entry`, a branch to `function`, adds the flows that have
/// it as an instruction to `callers`, and counts what keeps the list from
/// being whole. Gives whether it is a branch of the function to its own start,
/// which is no caller.
fn read_site(
    image: &PeView<'_>,
    function: Va,
    entry: &EntrySite,
    holders: &Holders,
    doubts: &mut Doubts,
    callers: &mut Vec<Caller>,
    budget: &mut Budget,
) -> Result<bool, Stop> {
    let kind = match entry.form {
        BranchForm::Call => EdgeKind::Call,
        BranchForm::Loop8 { .. } if !entry.is_jecxz() => EdgeKind::Loop,
        _ => EdgeKind::Tail,
    };
    if let Some(cause) = holders.refused {
        doubts.stop(cause);
        return Ok(false);
    }
    let (mut branch, mut other, mut loops) = (false, false, false);
    for holder in holders.iter() {
        doubts.doubt(holder.reading, holder.weakened, OpenCause::SiteUnverified);
        let Reading::Exact(coverage) = holder.reading else {
            continue;
        };
        let Some(from) = instruction_of(image, entry, coverage, budget)? else {
            other = true;
            continue;
        };
        branch = true;
        // A jump of a flow to its own start is a loop inside it. One of 16
        // bits leaves the flow, which does not follow it.
        if holder.start == function && kind != EdgeKind::Call && !entry.word {
            loops = true;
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
    Ok(loops)
}

/// Where the instruction starts that `coverage` has at `entry`, when it is
/// that branch.
fn instruction_of(
    image: &PeView<'_>,
    entry: &EntrySite,
    coverage: Coverage,
    budget: &mut Budget,
) -> crate::Result<Option<Va>> {
    let (start, len) = match coverage {
        Coverage::Start { len } => (entry.site(), len),
        Coverage::Inside { start, len } => (start, len),
        Coverage::Data { .. } => return Ok(None),
    };
    budget.work(u64::from(len))?;
    let before = bytes_between(image, start, entry.site());
    let same = before.is_some_and(|before| entry.is(before, len));
    Ok(same.then_some(start))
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_quota_hides_a_reason_only_where_callers_may_be_missing() {
        let quota = Exhaustion::BatchFlows;
        let doubts = |open, stopped| Doubts { open, stopped };
        let cause = Some(OpenCause::HeldElsewhere);
        let open = Some(CallerState::Open(OpenCause::HeldElsewhere));
        let refused =
            |found: Result<_, Stop>| matches!(found, Err(Stop::Quota(cause)) if cause == quota);
        assert_eq!(doubts(cause, Some(quota)).reason().ok(), Some(open));
        assert!(refused(doubts(cause, Some(quota)).settle()));
        for ask in [Doubts::reason, Doubts::settle] {
            assert!(refused(ask(doubts(None, Some(quota)))));
            assert_eq!(ask(doubts(cause, None)).ok(), Some(open));
            assert_eq!(ask(doubts(None, None)).ok(), Some(None));
        }
    }
}
