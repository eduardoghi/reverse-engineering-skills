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
//! A quota of a flow gives [`CallerState::Refused`], also when it only weakened
//! a flow that could be exact without it, and never an open list or a shorter one
//! called closed. A fixed limit does so only when nothing else opens the list, since
//! no budget would close it. An answer is kept for the session, but not one
//! that another quota than those of a single flow refused.

use std::collections::BTreeMap;
use std::ops::Range;

use crate::analysis::{Analysis, AnalysisError, CLAIM_BATCH, FlowRefusal};
use crate::cfg::{
    BasicBlock, CfgError, CfgStop, EDGE_CONDITIONAL_FALSE, EDGE_CONDITIONAL_TRUE, EDGE_NEXT,
    EDGE_UNCONDITIONAL, Edge, FLOW_LIMIT, Flow, FrameKind, QuotaKind, RedecodeKind,
    UnresolvedReason, search_work, starts_a_function,
};
use crate::claim::{
    AddressClaim, FlowDoubt, Holder, HolderQuery, Holders, Reading, Weakness, budget_cause,
    flow_doubt, is_fixed,
};
use crate::locate::{Coverage, Exhaustion, MAX_CANDIDATES};
use crate::program::{ProgramSet, Supposition};
use crate::rtti::read_u32_at;
use crate::sites::{BranchForm, EntrySite, parent_exhaustion, short_branches};
use crate::sorting::sort_by_key;
use crate::symbols::TableState;
use crate::x86::{FlowControl, Instruction};
use crate::xref::ReferenceSource;
use crate::{Budget, Error, PeView, Rva, Va};

mod received;
#[cfg(test)]
mod ways_tests;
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
    /// A jump that is certain to be an instruction goes to the middle of a caller
    /// from outside of it.
    InsideJumped,
    /// Something that is certain goes to the bytes before the function and runs into
    /// its start.
    EnteredBefore,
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
            Self::InsideJumped => "inside-jumped",
            Self::EnteredBefore => "entered-before",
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
    places: FlowPlaces,
    ways: Vec<WayIn>,
    /// The bytes of the branches into the stretch that is looked at, and what is
    /// known of each one.
    sites: Vec<EntrySite>,
    verdicts: Vec<Verdict>,
    /// An address in the stretch that each table of the function has.
    leads: Vec<Option<Va>>,
    dwords: Vec<Va>,
    /// The parts of the last search that code may fall into or not, by their start,
    /// and the quota or the limit that left it open.
    unsure: Vec<(Va, Exhaustion)>,
    /// The ones to ask about, as places in `sites`, and the flows around them
    /// that are not exact.
    asked: Vec<u32>,
    loose: Vec<Loose>,
    /// The calls that are in instructions of the flow that is looked at, in order, with
    /// their places in the list that they are of.
    own: Vec<(Va, u32)>,
}

/// Something that enters a function at an instruction that is not its first.
#[derive(Clone, Copy, Eq, PartialEq)]
struct Inside {
    cause: OpenCause,
    at: Va,
    /// As in [`WayIn::into`].
    into: Va,
    /// Where the jump is, `None` for the other causes, which need no one.
    from: Option<Va>,
    /// As in [`WayIn::cut`].
    cut: Option<Exhaustion>,
}

/// How something enters a function past its start.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum WayKind {
    /// The image exports the address or publishes a method there.
    Named,
    /// The entry point or a TLS callback.
    Loader,
    /// A relocated dword has the address, or the one of a table of the function that
    /// leads there. The second is not certain, since who reads a table may not jump
    /// by it.
    Pointed,
    Called,
    /// A `jmp`, one with a condition, `loop` or `jecxz`.
    Jumped,
}

impl WayKind {
    /// The reason of the list of callers that one of this kind opens.
    fn opens(self) -> OpenCause {
        match self {
            Self::Named => OpenCause::InsideNamed,
            Self::Loader => OpenCause::InsideLoader,
            Self::Pointed => OpenCause::InsidePointed,
            Self::Called => OpenCause::InsideCalled,
            Self::Jumped => OpenCause::InsideJumped,
        }
    }
}

/// Why what may be a way into a function may be none.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Doubt {
    /// The bytes of the branch are in another instruction of an exact flow, which may
    /// be of the function itself, or in a table of the function. Code that decodes
    /// them as a branch has to come from somewhere else first. So when they are in the
    /// stretch that was looked at, they add nothing to who goes into it.
    Inside,
    /// It goes to the bytes before a part, which may be data or may not run into it.
    /// Its `into` is the start of the part.
    Before,
}

/// What the file shows entering a function at `at`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct WayIn {
    pub at: Va,
    /// Where it gets to the part that was looked at. It is `at`, or past it when
    /// `at` is before the part and the code there runs into it.
    pub into: Va,
    pub kind: WayKind,
    /// The relocated dword or the opcode of the branch, `None` for a name and
    /// for the loader.
    pub from: Option<Va>,
    /// Whether it is certain that the file has it. The bytes of a branch may be
    /// no instruction. They are certain in an exact flow. Those of a jump are
    /// also certain in a flow that is not exact only for the paths that it leaves
    /// open, when the image itself tells of the start and some path of the flow
    /// gets to the jump past no call. Getting to the jump does not rest on what is
    /// left open.
    pub confirmed: bool,
    /// Why it may be no way in at all, for one that is not certain. Without it, the
    /// file shows the branch or the address, and only who runs it is not known.
    pub doubt: Option<Doubt>,
    /// The quota or the limit that left open whether it is a way in, for one that is
    /// not certain. A larger one may make it certain, or find something else there.
    pub cut: Option<Exhaustion>,
}

impl WayIn {
    /// One to `at`, of which nothing else is known.
    fn to(at: Va, kind: WayKind, from: Option<Va>) -> Self {
        Self {
            at,
            into: at,
            kind,
            from,
            confirmed: false,
            doubt: None,
            cut: None,
        }
    }

    /// The one by the bytes of a branch.
    fn by(site: &EntrySite) -> Self {
        let kind = match site.form {
            BranchForm::Call => WayKind::Called,
            _ => WayKind::Jumped,
        };
        Self::to(site.target(), kind, Some(site.site()))
    }
}

/// Whether the addresses that the image has were read. Without relocations, or
/// with a damaged table of them, nothing tells which numbers are addresses.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Pointers {
    Read,
    Unknown,
}

/// What a search for ways in looked at.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Searched {
    pub pointers: Pointers,
    /// Whether the exports and the list of the loader were read whole.
    pub tables: bool,
    /// Parts of the stretch that code which no exact flow shows may fall into.
    /// Such a part is not the start of the function, no code of the flow is right
    /// before it, and what is there, past any padding, is no `jmp` or `ret` of an
    /// exact flow, nor the handler of an exception frame of the function. A
    /// routine that does not return by its name counts, when the part comes right
    /// after the call.
    pub unguarded: u64,
    /// A quota or a limit that left open whether one of `unguarded` is such a part.
    pub cut: Option<Exhaustion>,
}

/// What the compilers put between two blocks to align the second one, the
/// longer ones first. The zeros and the traps are not run through, but tell as
/// little of what is before them.
const PADDING: [&[u8]; 22] = [
    &[0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0],
    &[0x0f, 0x1f, 0x80, 0, 0, 0, 0],
    &[0x8d, 0xa4, 0x24, 0, 0, 0, 0],
    &[0x8d, 0xb4, 0x26, 0, 0, 0, 0],
    &[0x8d, 0xbc, 0x27, 0, 0, 0, 0],
    &[0x8d, 0x80, 0, 0, 0, 0],
    &[0x8d, 0x9b, 0, 0, 0, 0],
    &[0x8d, 0xb6, 0, 0, 0, 0],
    &[0x8d, 0xbf, 0, 0, 0, 0],
    &[0x0f, 0x1f, 0x44, 0, 0],
    &[0x0f, 0x1f, 0x40, 0],
    &[0x8d, 0x44, 0x20, 0],
    &[0x8d, 0x64, 0x24, 0],
    &[0x8d, 0x74, 0x26, 0],
    &[0x0f, 0x1f, 0],
    &[0x8d, 0x40, 0],
    &[0x8d, 0x49, 0],
    &[0x8b, 0xc0],
    &[0x8b, 0xff],
    &[0x90],
    &[0xcc],
    &[0],
];

/// The sizes of a direct jump from its opcode on.
const JUMP_SIZES: [u32; 5] = [2, 3, 4, 5, 6];

/// The bytes before a part of a function that are looked at, for who goes there and
/// runs into the part and for the padding before it. Compilers leave a few before a
/// part that is apart, 5 at most in real files. A part with more of them before it
/// counts as one with nothing known there. Who goes farther back into the middle of an
/// instruction, and from there runs into the part, is not seen.
const MAX_PADDING: u64 = 64;

/// What is right before a part of a function.
#[derive(Clone, Copy, Eq, PartialEq)]
enum Before {
    /// A `jmp` or a `ret` of an exact flow.
    Away,
    /// Anything else that a flow has, or may have.
    Other,
    /// No flow has it.
    Nothing,
}

/// The most bytes of the two `jmp` of the handler of a frame.
const MAX_STUB: u32 = 10;

/// `push imm32`.
const PUSH: u8 = 0x68;

/// The most bytes of an instruction.
const LONGEST: u64 = 15;

/// Where code that starts before a part of a function gets to.
#[derive(Clone, Copy, Eq, PartialEq)]
enum Landing {
    NotRead,
    /// Not to the part by what comes next in the bytes, or through an instruction
    /// of the function, whose flow says who goes on from there.
    Never,
    /// This many bytes past the start of the part. It is `sure` when the code
    /// passes no call, which may not return, nor anything else that may stop it.
    Past {
        bytes: u8,
        sure: bool,
    },
}

/// What looking at the parts of a stretch adds.
struct Looked<'l> {
    /// For each table of the function that has the address of a place in them,
    /// the first one.
    leads: &'l mut Vec<Option<Va>>,
    /// The bytes of the branches to them.
    sites: &'l mut Vec<EntrySite>,
    /// The names and the addresses that enter them.
    found: &'l mut Vec<WayIn>,
    /// The relocated dwords with the address that is looked at.
    dwords: &'l mut Vec<Va>,
}

/// A part of a function and the bytes before it, from which code may run into it.
struct Approach {
    part: Range<Va>,
    /// The first of these bytes.
    from: Va,
    /// What was read of each one, the last one first.
    landings: [Landing; MAX_PADDING as usize],
    /// Whether the instructions of the function are among them.
    own: bool,
    /// The last of these bytes that was asked about, and whether an exact flow has code
    /// there.
    code: Option<(Va, Result<bool, Exhaustion>)>,
}

impl Approach {
    /// `at` is before the part.
    fn landing(&mut self, at: Va) -> &mut Landing {
        &mut self.landings[(self.part.start.0 - at.0 - 1) as usize]
    }

    /// Where who goes to `at` gets to one of the parts of `all`, which are in
    /// order. It was read before if it is not in a part.
    fn into(all: &[Self], at: Va) -> Va {
        let next = all.partition_point(|one| one.part.end <= at);
        let landing = all
            .get(next)
            .filter(|one| one.from <= at && at < one.part.start);
        match landing.map(|one| (one, one.landings[(one.part.start.0 - at.0 - 1) as usize])) {
            Some((one, Landing::Past { bytes, .. })) => Va(one.part.start.0 + u64::from(bytes)),
            _ => at,
        }
    }
}

/// What is known of the bytes of a branch.
#[derive(Clone, Copy, Eq, PartialEq)]
enum Verdict {
    NotAsked,
    /// They are that branch.
    Certain,
    /// They are something else.
    Other,
    Unknown,
    /// This quota or this limit left it open.
    Stopped(Exhaustion),
}

/// The flow of `start`, which is not exact and has code at the jump at `at` of
/// the sites.
#[derive(Clone, Copy)]
struct Loose {
    start: Va,
    at: u32,
    /// The quota that weakened the flow.
    weakened: Option<Exhaustion>,
}

/// The most bytes of an instruction.
const MAX_INSTRUCTION: u64 = 15;

/// The `push` of an address that an exception frame gives to the RTL.
#[derive(Clone, Copy)]
struct FrameAddress {
    at: u32,
    /// The operand of the `push` that opens the frame or comes right before the
    /// body of a `finally`, 0 for none.
    site: u32,
    /// The body of a `finally` for its continuation, which a `jmp` after the
    /// `push` may lead to, 0 for the handler.
    body: u32,
}

/// What the flow of a function has at its addresses, as RVAs.
#[derive(Default)]
pub(crate) struct FlowPlaces {
    /// Its instructions, without what is between them, in order.
    spans: Vec<(u32, u32)>,
    /// Its tables, in order.
    tables: Vec<(u32, u32)>,
    /// The start of each of its blocks, in order.
    starts: Vec<u32>,
    /// The addresses that its exception frames give to the RTL, in order.
    frames: Vec<FrameAddress>,
    /// The first `jmp` of the handler of each of its exception frames, in order.
    stubs: Vec<u32>,
    /// The end of each block that ends in a jump that the flow follows, and
    /// where the jump goes, in order.
    jumps: Vec<(u32, u32)>,
    /// The blocks that the flow does not go on from to the next instruction, by
    /// their start and their end, in order. They are the ones that end in a
    /// `jmp`, a `ret`, a trap or a call that does not return.
    stops: Vec<(u32, u32)>,
    /// The first instruction of the function.
    entry: u32,
}

impl FlowPlaces {
    fn holds(spans: &[(u32, u32)], rva: u32) -> bool {
        Self::index_of(spans, rva).is_some()
    }

    /// Whether an instruction of the flow has the byte at `rva`.
    pub(crate) fn has(&self, rva: u32) -> bool {
        Self::holds(&self.spans, rva)
    }

    fn index_of(spans: &[(u32, u32)], rva: u32) -> Option<usize> {
        let next = spans.partition_point(|&(start, _)| start <= rva);
        next.checked_sub(1).filter(|&at| rva < spans[at].1)
    }

    /// Leaves only the first instruction of the function, at `start`.
    fn clear(&mut self, image: &PeView<'_>, start: Va) {
        self.spans.clear();
        self.tables.clear();
        self.frames.clear();
        self.stubs.clear();
        self.jumps.clear();
        self.stops.clear();
        self.starts.clear();
        self.entry = (start.0 - image.image_base().0) as u32;
    }

    pub(crate) fn read(
        &mut self,
        image: &PeView<'_>,
        flow: &Flow,
        budget: &mut Budget,
    ) -> crate::Result<()> {
        self.clear(image, flow.key.start);
        let (blocks, tables) = (flow.blocks.len(), flow.data_ranges.len());
        let frames = flow.exception_frames.len();
        budget.work((blocks + tables + frames) as u64)?;
        for block in &flow.blocks {
            let end = block.start_rva + u32::from(block.len);
            budget.push(&mut self.starts, block.start_rva)?;
            match self.spans.last_mut() {
                Some((_, last)) if *last == block.start_rva => *last = end,
                _ => budget.push(&mut self.spans, (block.start_rva, end))?,
            }
            let first = block.edge_first as usize;
            let edges = &flow.edges[first..first + usize::from(block.edge_count)];
            budget.work(edges.len() as u64)?;
            for edge in edges {
                if matches!(edge.kind, EDGE_UNCONDITIONAL | EDGE_CONDITIONAL_TRUE) {
                    budget.push(&mut self.jumps, (end, edge.target_rva))?;
                }
            }
            let next = |edge: &Edge| matches!(edge.kind, EDGE_NEXT | EDGE_CONDITIONAL_FALSE);
            if !edges.iter().any(next) {
                budget.push(&mut self.stops, (block.start_rva, end))?;
            }
        }
        for table in &flow.data_ranges {
            let end = table.start_rva + table.len;
            budget.push(&mut self.tables, (table.start_rva, end))?;
        }
        for frame in &flow.exception_frames {
            budget.push(&mut self.stubs, frame.handler_rva)?;
            // `push ebp; push handler`.
            let opening = FrameAddress {
                at: frame.handler_rva,
                site: frame.open_rva + 2,
                body: 0,
            };
            budget.push(&mut self.frames, opening)?;
            if frame.kind == FrameKind::Finally {
                let push = Rva(frame.body_rva.saturating_sub(5));
                let pushed = image.loaded_byte(push) == Some(PUSH);
                let continuation = FrameAddress {
                    at: frame.cont_rva,
                    site: if pushed { push.0 + 1 } else { 0 },
                    body: frame.body_rva,
                };
                budget.push(&mut self.frames, continuation)?;
            }
        }
        budget.sort(self.frames.len())?;
        sort_by_key(&mut self.frames, budget, |item| {
            (item.at, item.site, item.body)
        })?;
        budget.sort(self.stubs.len())?;
        sort_by_key(&mut self.stubs, budget, |&item| item)?;
        Ok(())
    }

    /// Whether the dword at `site` with the address `target` is the operand of a
    /// `push` by which an exception frame of the flow gives it to the RTL. Another
    /// instruction with the same address may give it to someone else.
    fn frames_with(
        &self,
        image: &PeView<'_>,
        site: u32,
        target: u32,
        budget: &mut Budget,
    ) -> crate::Result<bool> {
        budget.work(4 * search_work(self.frames.len()))?;
        let place = |frame: &FrameAddress| (frame.at, frame.site);
        let next = self
            .frames
            .partition_point(|one| place(one) < (target, site));
        if self
            .frames
            .get(next)
            .is_some_and(|one| place(one) == (target, site))
        {
            return Ok(true);
        }
        if image.loaded_byte(Rva(site.saturating_sub(1))) != Some(PUSH) {
            return Ok(false);
        }
        let first = self.frames.partition_point(|frame| frame.at < target);
        let last = self.frames.partition_point(|frame| frame.at <= target);
        let search = JUMP_SIZES.len() as u64 * (search_work(self.jumps.len()) + 2);
        budget.work((last - first) as u64 * search)?;
        let same = &self.frames[first..last];
        Ok(same
            .iter()
            .any(|frame| frame.body != 0 && self.goes(site + 4, frame.body)))
    }

    /// Whether the bytes of `site`, which would be a jump, are in an instruction of
    /// the flow that is not that jump. Only a reading of the
    /// instruction tells it for a call.
    fn has_inside(&self, site: &EntrySite, base: u64) -> bool {
        let rva = |va: Va| (va.0 - base) as u32;
        let end = rva(site.site()) + u32::from(site.size());
        site.form != BranchForm::Call
            && Self::holds(&self.spans, rva(site.site()))
            && !self.jumps(end, rva(site.target()))
    }

    /// Adds to `found` the branch at `site`, which goes before the part at `start` and
    /// may not get to it.
    fn lead_before(
        &self,
        site: &EntrySite,
        start: Va,
        base: u64,
        budget: &mut Budget,
        found: &mut Vec<WayIn>,
    ) -> crate::Result<()> {
        budget.work(search_work(self.jumps.len()) + search_work(self.spans.len()) + 2)?;
        let inside = self.has_inside(site, base);
        let way = WayIn {
            into: start,
            doubt: Some(if inside { Doubt::Inside } else { Doubt::Before }),
            ..WayIn::by(site)
        };
        budget.push(found, way)
    }

    /// Whether the dword at `site` is the last thing of code that the flow does not
    /// go on from, as the operand of the `jmp` that reads a table.
    fn ends_with(&self, site: u32) -> bool {
        Self::index_of(&self.stops, site).is_some_and(|at| self.stops[at].1 == site + 4)
    }

    /// Whether a jump of the flow whose opcode is at `from` goes to `target`.
    pub(crate) fn goes(&self, from: u32, target: u32) -> bool {
        JUMP_SIZES
            .into_iter()
            .any(|size| self.jumps(from + size, target))
    }

    /// Whether the branch that ends at `end` and goes to `target` is an edge of
    /// the flow.
    fn jumps(&self, end: u32, target: u32) -> bool {
        let first = self.jumps.partition_point(|&(at, _)| at < end);
        let same = self.jumps[first..].iter().take_while(|&&(at, _)| at == end);
        same.into_iter().any(|&(_, to)| to == target)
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
pub(crate) enum Stop {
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

    /// Keeps the first quota, or the first fixed limit when there is none.
    fn stop(&mut self, cause: Exhaustion) {
        if self
            .stopped
            .is_none_or(|kept| is_fixed(kept) && !is_fixed(cause))
        {
            self.stopped = Some(cause);
        }
    }

    /// Counts a reading that proves nothing. `held` is the reason of a flow
    /// that has code there. A quota that weakened the flow is no reason, since
    /// a larger one may give another reading. Nor is a fixed limit, unless the code
    /// leaves the flow open as well.
    fn doubt(&mut self, holder: Holder, held: OpenCause) {
        let cause = match holder.reading {
            Reading::Exact(_) | Reading::Absent => return,
            Reading::Refused(cause) => return self.stop(cause),
            Reading::Loose => held,
            Reading::Unsettled => OpenCause::NeighbourUnsettled,
        };
        match holder.weakened {
            Some(quota) if !(is_fixed(quota) && holder.besides) => self.stop(quota),
            _ => self.open(cause),
        }
    }

    /// Counts a reading that is not exact, for who asks whether the address is
    /// certain. Any limit of the flow comes first, since it may have the address.
    fn unsure(&mut self, holder: Holder) {
        match (holder.weakened, holder.reading) {
            (Some(cause), _) | (None, Reading::Refused(cause)) => self.stop(cause),
            (None, Reading::Loose) => self.open(OpenCause::SiteUnverified),
            (None, _) => {}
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
            doubts.doubt(holder, OpenCause::HeldElsewhere);
        }
        self.fallen_into(session, function, &mut doubts)?;
        // Any other reason opens the list whatever a limit left out here.
        let mut limit = match doubts.reason() {
            Ok(None) => None,
            Ok(Some(state)) => return Ok(state),
            Err(Stop::Quota(cause)) if is_fixed(cause) => Some(cause),
            Err(error) => return Err(error),
        };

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
            match doubts.stopped.filter(|&cause| is_fixed(cause)) {
                // Any other reason opens the list whatever this limit left out.
                Some(cause) => {
                    if let Some(cause) = doubts.open {
                        return open(cause);
                    }
                    limit = limit.or(Some(cause));
                }
                None => {
                    if let Some(state) = doubts.settle()? {
                        return Ok(state);
                    }
                }
            }
        }
        let limited = |state| limit.map_or(Ok(state), |cause| Err(Stop::Quota(cause)));
        if session.callers.len() == first {
            return limited(CallerState::Open(OpenCause::NoCaller));
        }
        if self.needs_its_caller(function)? {
            return open(OpenCause::CalledOnly);
        }
        if let Some(cause) = self.entered_inside(session, function, first, loops)? {
            return open(cause);
        }
        match self.is_run_into(session, function)? {
            true => open(OpenCause::EnteredBefore),
            false => limited(CallerState::Closed),
        }
    }

    /// Whether something that is certain goes to the bytes before `function` and runs
    /// into its start. What is not certain is the supposition of
    /// [`Supposition::IndexedOwners`].
    fn is_run_into(&mut self, session: &mut CallerSession, function: Va) -> Result<bool, Stop> {
        let mut places = std::mem::take(&mut session.places);
        let mut ways = std::mem::take(&mut session.ways);
        ways.clear();
        let found = self.look_before(session, function, &mut places, &mut ways);
        session.places = places;
        let found = found.and_then(|()| {
            self.budget().work(ways.len() as u64)?;
            if ways.iter().any(|way| way.confirmed) {
                return Ok(true);
            }
            match ways.iter().find_map(|way| way.cut) {
                Some(cause) => Err(Stop::Quota(cause)),
                None => Ok(false),
            }
        });
        session.ways = ways;
        found
    }

    fn look_before(
        &mut self,
        session: &mut CallerSession,
        function: Va,
        places: &mut FlowPlaces,
        ways: &mut Vec<WayIn>,
    ) -> Result<(), Stop> {
        let image = self.image();
        self.with_exact_flow(function, |_, flow, cfg| match flow {
            Err(FlowRefusal::Doubt(FlowDoubt::Weak(_))) => {
                places.clear(image, function);
                Ok(())
            }
            flow => exact(flow).and_then(|flow| Ok(places.read(image, flow, cfg.parent_mut())?)),
        })??;
        let before = [function..function];
        self.ways_into(session, places, &before, ways)?;
        Ok(())
    }

    /// Whether nothing else may take in the last instruction before `end` of the flow
    /// of `start`. Code before a start that has no name may run into it, and one
    /// instruction later it is read in the same way only if it is long enough.
    fn is_read_so(&mut self, start: Va, end: Va) -> Result<bool, Stop> {
        if start.0 + LONGEST <= end.0 {
            return Ok(true);
        }
        let starts = search_work(self.code_index()?.starts().len());
        self.budget().work(starts)?;
        let start = self.code_index()?.start(start);
        Ok(start.is_some_and(|start| start.is_metadata()))
    }

    /// Whether only a call or a jump gives the start at `at`.
    fn needs_its_caller(&mut self, at: Va) -> Result<bool, Stop> {
        let starts = search_work(self.code_index()?.starts().len());
        self.budget().work(starts)?;
        let start = self.code_index()?.start(at);
        Ok(start.is_some_and(|start| start.needs_its_caller()))
    }

    /// Adds to `doubts` the code of another section that runs into the start of
    /// `function`, the first byte of its own, which no flow follows there.
    fn fallen_into(
        &mut self,
        session: &mut CallerSession,
        function: Va,
        doubts: &mut Doubts,
    ) -> Result<(), Stop> {
        let image = self.image();
        self.budget()
            .work(2 * search_work(image.sections().len()))?;
        let rva = (function.0 - image.image_base().0) as u32;
        let section = |rva| image.section_at(Rva(rva)).filter(|one| one.executable);
        let first = section(rva).is_some_and(|one| one.rva.0 == rva);
        if !first || section(rva.wrapping_sub(1)).is_none() {
            return Ok(());
        }
        session.keys.clear();
        session.keys.push(HolderQuery(Va(function.0 - 1)));
        self.ask_holders(session)?;
        let holders = session.answers[0].site;
        if let Some(cause) = holders.refused {
            doubts.stop(cause);
        }
        for holder in holders.iter() {
            let last = match holder.reading {
                Reading::Exact(Coverage::Start { .. }) => Va(function.0 - 1),
                Reading::Exact(Coverage::Inside { start, .. }) => start,
                // No code runs from there.
                Reading::Exact(Coverage::Data { .. }) => continue,
                _ => {
                    doubts.doubt(holder, OpenCause::NeighbourUnsettled);
                    continue;
                }
            };
            if !self.read_one(last)?.is_some_and(|last| goes_away(&last)) {
                doubts.open(OpenCause::NeighbourUnsettled);
            }
        }
        Ok(())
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
        // One that a quota left open is no reason, and another one may do without it.
        let mut stopped = None;
        let mut opens = |way: Inside| match way.cut {
            Some(cause) => {
                stopped.get_or_insert(cause);
                None
            }
            None => Some(way.cause),
        };
        if loops {
            let ways = self.ways_inside(session, function)?;
            let way = self.leads_to(&session.inside[ways], function, function, &[])?;
            if let Some(cause) = way.and_then(&mut opens) {
                return Ok(Some(cause));
            }
        }
        let last = session.callers.len();
        let mut left = Vec::new();
        for at in first..last {
            let caller = session.callers[at];
            let ways = self.ways_inside(session, caller.function)?;
            // Those of one branch are together, and are not more than these.
            self.budget().work(MAX_CANDIDATES as u64)?;
            let same = |other: &&Caller| other.site == caller.site;
            let before = session.callers[first..at].iter().rev().take_while(same);
            let after = session.callers[at..last].iter().take_while(same);
            let together = at - before.count()..at + after.count();
            let together = &session.callers[together];
            let ways = &session.inside[ways];
            let ways =
                match self.not_theirs(&mut session.places, ways, &caller, together, &mut left)? {
                    true => &left[..],
                    false => ways,
                };
            let way = self.leads_to(ways, caller.function, caller.site, together)?;
            if let Some(cause) = way.and_then(&mut opens) {
                return Ok(Some(cause));
            }
        }
        match stopped {
            Some(cause) => Err(Stop::Quota(cause)),
            None => Ok(None),
        }
    }

    /// Puts in `left` the `ways` into `caller` without the jumps that the flow of
    /// another of `others` follows, which are the callers by the same branch. That
    /// flow has the registers that such a jump brings. `false` when there is
    /// nothing to take out.
    fn not_theirs(
        &mut self,
        places: &mut FlowPlaces,
        ways: &[Inside],
        caller: &Caller,
        others: &[Caller],
        left: &mut Vec<Inside>,
    ) -> Result<bool, Stop> {
        self.budget().work((ways.len() + others.len()) as u64)?;
        if others.len() < 2 || ways.iter().all(|way| way.from.is_none()) {
            return Ok(false);
        }
        left.clear();
        room(left, ways.len(), self.budget())?;
        left.extend_from_slice(ways);
        let image = self.image();
        let base = image.image_base().0;
        let rva = |va: Va| (va.0 - base) as u32;
        for other in others
            .iter()
            .filter(|other| other.function != caller.function)
        {
            self.with_exact_flow(other.function, |_, flow, cfg| {
                exact(flow).and_then(|flow| Ok(places.read(image, flow, cfg.parent_mut())?))
            })??;
            let search = JUMP_SIZES.len() as u64 * (search_work(places.jumps.len()) + 2);
            self.budget().work(left.len() as u64 * search)?;
            left.retain(|way| {
                way.from
                    .is_none_or(|from| !places.goes(rva(from), rva(way.at)))
            });
        }
        Ok(true)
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
    ) -> Result<Option<Inside>, Stop> {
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
                let at = match flow.block_starts().binary_search(&rva(way.into)) {
                    Ok(at) => at,
                    Err(next) => {
                        let inside = next.checked_sub(1).is_some_and(|last| {
                            let block = &flow.blocks[last];
                            rva(way.into) < block.start_rva + u32::from(block.len)
                        });
                        // Past the start of a block the bytes may be read
                        // otherwise.
                        if inside || next == flow.blocks.len() {
                            return Ok(Some(*way));
                        }
                        next
                    }
                };
                if !std::mem::replace(&mut seen[at], true) {
                    budget.push(&mut open, at)?;
                }
                while let Some(at) = open.pop() {
                    if at + 1 == last {
                        return Ok(Some(*way));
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
        let found = self.find_inside(session, start);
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
        // Each address once, with the first of its causes, or with every jump to
        // it when there is nothing else. What a quota left open comes last.
        self.order_inside(&mut session.inside, first, |&way| {
            (way.at, way.cut.is_some(), way.cause, way.from)
        })?;
        let mut last = first;
        for at in first..session.inside.len() {
            let way = session.inside[at];
            let more = session.inside[first..last]
                .last()
                .is_none_or(|kept| kept.at != way.at || kept.from.is_some() && *kept != way);
            if more {
                session.inside[last] = session.inside[at];
                last += 1;
            }
        }
        session.inside.truncate(last);
        // What a quota left open comes last, since another one may do without it.
        self.order_inside(&mut session.inside, first, |&way| {
            (way.cut.is_some(), way.cause, way.at, way.into, way.from)
        })?;
        let kept = (first as u32, last as u32);
        session.entered.insert(start, kept);
        Ok(first..last)
    }

    fn find_inside(&mut self, session: &mut CallerSession, start: Va) -> Result<(), Stop> {
        let mut places = std::mem::take(&mut session.places);
        let mut ways = std::mem::take(&mut session.ways);
        ways.clear();
        let found = self.find_ways(session, &mut places, start, &mut ways);
        session.places = places;
        let added = found.and_then(|()| {
            self.budget().work(ways.len() as u64)?;
            // [`Supposition::IndexedOwners`] is that nothing runs what is in doubt.
            for way in ways.iter().filter(|way| way.doubt.is_none()) {
                let jump = way.confirmed || way.cut.is_some();
                // [`Supposition::IndexedOwners`] is that there is none. The address of a table
                // counts without being certain, since its reader may jump by it.
                if way.kind == WayKind::Jumped && !jump {
                    continue;
                }
                let cause = way.kind.opens();
                let from = way.from.filter(|_| cause == OpenCause::InsideJumped);
                let inside = Inside {
                    at: way.at,
                    into: way.into,
                    cause,
                    from,
                    cut: way.cut,
                };
                self.budget().push(&mut session.inside, inside)?;
            }
            // A flow that falls into a part has what comes after it too.
            self.budget().work(session.unsure.len() as u64)?;
            for &(at, cause) in &session.unsure {
                let inside = Inside {
                    at,
                    into: at,
                    cause: OpenCause::InsideJumped,
                    from: None,
                    cut: Some(cause),
                };
                self.budget().push(&mut session.inside, inside)?;
            }
            Ok(())
        });
        session.ways = ways;
        added
    }

    /// The ways into the function at `start` past its first byte. A quota may leave a
    /// part of them in `ways`.
    fn find_ways(
        &mut self,
        session: &mut CallerSession,
        places: &mut FlowPlaces,
        start: Va,
        ways: &mut Vec<WayIn>,
    ) -> Result<(), Stop> {
        let image = self.image();
        self.with_exact_flow(start, |_, flow, cfg| {
            exact(flow).and_then(|flow| Ok(places.read(image, flow, cfg.parent_mut())?))
        })??;
        let base = self.image().image_base().0;
        let mut stretch = Vec::new();
        self.budget().allocate(&mut stretch, places.spans.len())?;
        stretch.extend(places.spans.iter().map(|&(from, to)| {
            let from = Va(base + u64::from(from));
            Va(from.0 + u64::from(from == start))..Va(base + u64::from(to))
        }));
        self.ways_into(session, places, &stretch, ways)?;
        Ok(())
    }

    /// Whether the flow that `places` was read from has an instruction that starts at
    /// `at`. The quota that stopped it is given apart from any other failure.
    pub(crate) fn starts_at(
        &mut self,
        places: &FlowPlaces,
        at: Va,
    ) -> Result<Result<bool, Exhaustion>, AnalysisError> {
        match self.find_start(places, at) {
            Ok(starts) => Ok(Ok(starts)),
            Err(Stop::Quota(cause)) => Ok(Err(cause)),
            Err(Stop::Failed(error)) => Err(error),
        }
    }

    fn find_start(&mut self, places: &FlowPlaces, at: Va) -> Result<bool, Stop> {
        let mut starts = false;
        self.find_starts(places, &[(at, 0)], |_| starts = true)?;
        Ok(starts)
    }

    /// Gives to `found` the second part of each of `asked` whose address starts an
    /// instruction of the flow that `places` was read from. They are in order, so each
    /// block is read once.
    fn find_starts(
        &mut self,
        places: &FlowPlaces,
        asked: &[(Va, u32)],
        mut found: impl FnMut(u32),
    ) -> Result<(), Stop> {
        let base = self.image().image_base().0;
        let searches = search_work(places.spans.len()) + search_work(places.starts.len());
        self.budget()
            .work((asked.len() as u64).saturating_mul(searches))?;
        let mut read = None;
        for &(at, which) in asked {
            let rva = (at.0 - base) as u32;
            if !places.has(rva) {
                continue;
            }
            let next = places.starts.partition_point(|&start| start <= rva);
            let Some(block) = next.checked_sub(1) else {
                continue;
            };
            let mut here = match read {
                Some((of, here)) if of == block => here,
                _ => places.starts[block],
            };
            while here < rva {
                here = match self.read_one(Va(base + u64::from(here)))? {
                    Some(instruction) => here + u32::from(instruction.len),
                    None => u32::MAX,
                };
            }
            read = Some((block, here));
            if here == rva {
                found(which);
            }
        }
        Ok(())
    }

    /// [`Analysis::ways_into`] with what the callers keep in the session. The
    /// quota that stopped it is given apart from any other failure.
    pub(crate) fn ways_in_session(
        &mut self,
        places: &FlowPlaces,
        stretch: &[Range<Va>],
        found: &mut Vec<WayIn>,
    ) -> Result<Result<Searched, Exhaustion>, AnalysisError> {
        let mut session = std::mem::take(&mut self.callers);
        let searched = self.ways_into(&mut session, places, stretch, found);
        self.callers = session;
        match searched {
            Ok(searched) => Ok(Ok(searched)),
            Err(Stop::Quota(cause)) => Ok(Err(cause)),
            Err(Stop::Failed(error)) => Err(error),
        }
    }

    /// Whether the bytes of some near branch outside `stretch` go into it. A quota that
    /// stopped it is given apart from any other failure.
    pub(crate) fn is_branched_into(
        &mut self,
        stretch: &[Range<Va>],
    ) -> Result<Result<bool, Exhaustion>, AnalysisError> {
        let mut sites = std::mem::take(&mut self.callers.sites);
        let found = self.find_branch_into(stretch, &mut sites);
        self.callers.sites = sites;
        match found {
            Ok(found) => Ok(Ok(found)),
            Err(Stop::Quota(cause)) => Ok(Err(cause)),
            Err(Stop::Failed(error)) => Err(error),
        }
    }

    fn find_branch_into(
        &mut self,
        stretch: &[Range<Va>],
        sites: &mut Vec<EntrySite>,
    ) -> Result<bool, Stop> {
        let image = self.image();
        let comes = |site: &EntrySite| !stretch.iter().any(|one| one.contains(&site.site()));
        for range in stretch {
            let (branches, budget) = self.branches_and_budget()?;
            budget.work(2 * search_work(branches.sites().len()))?;
            let long = branches
                .between(range.start, range.end)
                .map_err(Stop::Quota)?;
            budget.work((long.len() as u64).saturating_mul(stretch.len() as u64))?;
            let wanted = |form: BranchForm| form == BranchForm::Call || form.is_long();
            if long.iter().any(|site| wanted(site.form) && comes(site)) {
                return Ok(true);
            }
            sites.clear();
            short_branches(image, range.start, range.end, sites, budget)?;
            budget.work((sites.len() as u64).saturating_mul(stretch.len() as u64))?;
            if sites.iter().any(comes) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Adds to `found` what the file shows entering `stretch` by no edge of the
    /// flow that `places` was read from, and says what was looked at. The
    /// stretch is a part of the code of that flow, as ranges in order that do
    /// not meet. An address inside an instruction counts too. One that a table
    /// or a recognized frame of the flow has does not, and one that another
    /// instruction of the flow holds does. Who goes to one of the [`MAX_PADDING`]
    /// bytes before a part enters it when the code there runs into it.
    ///
    /// A quota leaves in `found` the ways that are certain and were found until
    /// then, in the order that a larger one gives.
    pub(crate) fn ways_into(
        &mut self,
        session: &mut CallerSession,
        places: &FlowPlaces,
        stretch: &[Range<Va>],
        found: &mut Vec<WayIn>,
    ) -> Result<Searched, Stop> {
        let first = found.len();
        let searched = self.look_for_ways(session, places, stretch, found);
        if searched.is_err() {
            let mut at = 0;
            found.retain(|way| {
                at += 1;
                at <= first || way.confirmed
            });
        }
        searched
    }

    /// [`Analysis::ways_into`], which may leave in `found` what is not certain
    /// when a quota stops it.
    fn look_for_ways(
        &mut self,
        session: &mut CallerSession,
        places: &FlowPlaces,
        stretch: &[Range<Va>],
        found: &mut Vec<WayIn>,
    ) -> Result<Searched, Stop> {
        session.keys.clear();
        session.answers.clear();
        room(&mut session.keys, 1, self.budget())?;
        room(&mut session.answers, 1, self.budget())?;
        let mut unguarded = 0;
        session.unsure.clear();
        let mut parts: Vec<Approach> = Vec::new();
        self.budget().allocate(&mut parts, stretch.len())?;
        for range in stretch {
            let guarded = match self.guard(session, places, range.start) {
                Ok(guarded) => guarded,
                Err(Stop::Quota(cause)) => {
                    self.budget()
                        .push(&mut session.unsure, (range.start, cause))?;
                    false
                }
                Err(error) => return Err(error),
            };
            unguarded += u64::from(!guarded);
            let last = parts.last().map_or(0, |last| last.part.end.0);
            let from = range.start.0.saturating_sub(MAX_PADDING).max(last);
            parts.push(Approach {
                part: range.clone(),
                from: Va(from.min(range.start.0)),
                landings: [Landing::NotRead; MAX_PADDING as usize],
                own: false,
                code: None,
            });
        }
        self.read_loader(session)?;
        let known = session.loader.as_ref().is_some_and(|loader| loader.known);
        let named = self.exports()?.status().state();
        let mut searched = Searched {
            pointers: Pointers::Unknown,
            tables: known && matches!(named, TableState::Absent | TableState::Complete),
            unguarded,
            cut: session.unsure.first().map(|&(_, cause)| cause),
        };
        if self.pointers_are_known()? {
            searched.pointers = Pointers::Read;
        }
        let mut sites = std::mem::take(&mut session.sites);
        sites.clear();
        let mut leads = std::mem::take(&mut session.leads);
        let mut dwords = std::mem::take(&mut session.dwords);
        let loader = std::mem::take(&mut session.loader);
        let looked = self.look_around(
            session,
            places,
            &mut parts,
            loader.as_ref().map_or(&[], |loader| &loader.entries),
            searched.pointers,
            Looked {
                leads: &mut leads,
                sites: &mut sites,
                found,
                dwords: &mut dwords,
            },
        );
        session.loader = loader;
        session.leads = leads;
        session.dwords = dwords;
        let mut verdicts = std::mem::take(&mut session.verdicts);
        let looked = looked.and_then(|()| {
            self.keep_branches(places, &parts, &mut sites, found)?;
            self.judge(session, places, &parts, &sites, &mut verdicts, found)
        });
        session.verdicts = verdicts;
        session.sites = sites;
        looked?;
        Ok(searched)
    }

    /// Looks at each of `parts` ([`Analysis::look_at`]), and then for who
    /// else reads the tables of the function that lead there. A dword with the
    /// address of one, other than the operand of the jump of the function by it, is
    /// of someone that may jump by it, which is not certain. The function may give
    /// it to another one too.
    fn look_around(
        &mut self,
        session: &mut CallerSession,
        places: &FlowPlaces,
        parts: &mut [Approach],
        loader: &[Va],
        pointers: Pointers,
        mut looked: Looked<'_>,
    ) -> Result<(), Stop> {
        let count = places.tables.len();
        let leads = &mut *looked.leads;
        leads.clear();
        room(leads, count, self.budget())?;
        self.budget().work(2 * count as u64)?;
        leads.resize(count, None);
        for part in &mut *parts {
            self.budget().work(loader.len() as u64)?;
            let around = part.from..part.part.end;
            for &at in loader.iter().filter(|at| around.contains(at)) {
                let way = WayIn::to(at, WayKind::Loader, None);
                self.enter(session, places, part, way, looked.found)?;
            }
            self.look_at(session, places, part, pointers, &mut looked)?;
        }
        let base = self.image().image_base().0;
        let va = |rva: u32| Va(base + u64::from(rva));
        for (&(from, to), &lead) in places.tables.iter().zip(&*looked.leads) {
            let Some(at) = lead else { continue };
            let (references, budget) = self.references()?;
            for &(_, site) in references.relocated_between(va(from), va(to), budget)? {
                budget.work(search_work(places.stops.len()))?;
                if !places.ends_with((site.0 - base) as u32) {
                    let way = WayIn {
                        into: Approach::into(parts, at),
                        ..WayIn::to(at, WayKind::Pointed, Some(site))
                    };
                    budget.push(looked.found, way)?;
                }
            }
        }
        Ok(())
    }

    /// Whether an exact flow has an instruction that starts at `at`.
    fn has_code(&mut self, session: &mut CallerSession, at: Va) -> Result<bool, Stop> {
        session.keys.clear();
        session.keys.push(HolderQuery(at));
        self.ask_holders(session)?;
        let holders = session.answers[0].site;
        let starts = |reading| matches!(reading, Reading::Exact(Coverage::Start { .. }));
        if holders.iter().any(|holder| starts(holder.reading)) {
            return Ok(true);
        }
        // A larger quota may show one.
        let left_out = || {
            holders.iter().find_map(|holder| match holder.reading {
                Reading::Refused(cause) => Some(cause),
                _ => holder.weakened,
            })
        };
        match holders.refused.or_else(left_out) {
            Some(cause) => Err(Stop::Quota(cause)),
            None => Ok(false),
        }
    }

    /// Whether `at`, which has an export, has none with a name.
    fn has_only_an_ordinal(&mut self, at: Va) -> Result<bool, Stop> {
        let search = search_work(self.code_index()?.exports().len());
        self.budget().work(search)?;
        let named = self.code_index()?.exports();
        Ok(named.binary_search_by_key(&at, |one| one.va).is_err())
    }

    /// Whether an exact flow has `call [dword]` with the dword at `site`.
    fn is_called_by(&mut self, session: &mut CallerSession, site: Va) -> Result<bool, Stop> {
        let mut readers: Vec<Va> = Vec::new();
        let (references, budget) = self.references()?;
        let of = references.relocated_between(site, Va(site.0 + 1), budget)?;
        budget.allocate(&mut readers, of.len())?;
        readers.extend(
            of.iter()
                .map(|&(_, operand)| Va(operand.0.saturating_sub(2))),
        );
        let image = self.image();
        for at in readers {
            let rva = Rva((at.0.saturating_sub(image.image_base().0)) as u32);
            let opcode = [rva, Rva(rva.0 + 1)].map(|rva| image.loaded_byte(rva));
            let calls = matches!(opcode, [Some(0xff), Some(0x15)]);
            if calls && self.has_code(session, at)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Leaves in `sites` the bytes that may be a branch which the function does
    /// not have, and moves to `found` the ones that it has in another instruction.
    fn keep_branches(
        &mut self,
        places: &FlowPlaces,
        parts: &[Approach],
        sites: &mut Vec<EntrySite>,
        found: &mut Vec<WayIn>,
    ) -> Result<(), Stop> {
        let base = self.image().image_base().0;
        let rva = |va: Va| (va.0 - base) as u32;
        let searches = search_work(places.jumps.len()) + search_work(places.spans.len()) + 2;
        let search = search_work(parts.len());
        let budget = self.budget();
        budget.work((sites.len() as u64).saturating_mul(searches))?;
        let mut kept = 0;
        for next in 0..sites.len() {
            let site = sites[next];
            let end = rva(site.site()) + u32::from(site.size());
            if site.form != BranchForm::Call && places.jumps(end, rva(site.target())) {
                continue;
            }
            if places.has_inside(&site, base) {
                budget.work(search)?;
                let way = WayIn {
                    into: Approach::into(parts, site.target()),
                    doubt: Some(Doubt::Inside),
                    ..WayIn::by(&site)
                };
                budget.push(found, way)?;
                continue;
            }
            sites[kept] = site;
            kept += 1;
        }
        sites.truncate(kept);
        Ok(())
    }

    /// Adds to `found` the branches of `sites`, also the ones that are something
    /// else. All the jumps are asked about at once, since a caller may know one
    /// for its own and so each of them counts. An address needs one call that is
    /// certain, so its calls are asked about a few at a time, twice as many each
    /// time. A flow that is not exact is built again whenever it is asked for,
    /// and so it is built once for all the jumps that it has.
    fn judge(
        &mut self,
        session: &mut CallerSession,
        places: &FlowPlaces,
        parts: &[Approach],
        sites: &[EntrySite],
        verdicts: &mut Vec<Verdict>,
        found: &mut Vec<WayIn>,
    ) -> Result<(), Stop> {
        let base = self.image().image_base().0;
        let count = sites.len();
        let search = search_work(parts.len());
        verdicts.clear();
        room(verdicts, count, self.budget())?;
        self.budget().work(2 * count as u64)?;
        verdicts.resize(count, Verdict::NotAsked);
        let called = |site: &EntrySite| site.form == BranchForm::Call;
        session.asked.clear();
        room(&mut session.asked, count, self.budget())?;
        let jumps = (0..count).filter(|&at| !called(&sites[at]));
        session.asked.extend(jumps.map(|at| at as u32));
        self.ask_about(session, sites, verdicts)?;
        // The flow of the function says so of its own calls.
        let mut own = std::mem::take(&mut session.own);
        let calls = (0..count).filter(|&at| called(&sites[at]));
        let marked = self.find_own(places, sites, calls, &mut own);
        let marked = marked.and_then(|()| {
            self.find_starts(places, &own, |at| verdicts[at as usize] = Verdict::Certain)
        });
        session.own = own;
        marked?;
        let (mut last, mut run) = (None, (None, 1));
        for (at, site) in sites.iter().enumerate() {
            let target = site.target();
            if called(site) && last == Some(target) {
                continue;
            }
            if verdicts[at] == Verdict::NotAsked {
                let width = if run.0 == Some(target) { 2 * run.1 } else { 1 };
                run = (Some(target), width);
                session.asked.clear();
                for (next, other) in sites.iter().enumerate().skip(at) {
                    self.budget().work(1)?;
                    if other.target() != target || session.asked.len() == width {
                        break;
                    }
                    if called(other) && verdicts[next] == Verdict::NotAsked {
                        session.asked.push(next as u32);
                    }
                }
                self.ask_about(session, sites, verdicts)?;
            }
            let ask = match verdicts[at] {
                Verdict::Unknown => true,
                Verdict::Stopped(cause) => cause.kind() == QuotaKind::PerOperation,
                _ => false,
            };
            if ask {
                self.budget().work(search_work(places.tables.len()))?;
                if !FlowPlaces::holds(&places.tables, (site.site().0 - base) as u32) {
                    let called = self.ask_the_called(session, places, site)?;
                    if verdicts[at] == Verdict::Unknown || called == Verdict::Certain {
                        verdicts[at] = called;
                    }
                }
            }
            let mut cut = None;
            let (confirmed, doubt) = match verdicts[at] {
                Verdict::Certain => (true, None),
                // The bytes of a table of the function are no code of it, and only
                // an exact flow that has them as a branch says that they run.
                Verdict::Unknown
                    if {
                        self.budget().work(search_work(places.tables.len()))?;
                        FlowPlaces::holds(&places.tables, (site.site().0 - base) as u32)
                    } =>
                {
                    (false, Some(Doubt::Inside))
                }
                Verdict::Unknown => (false, None),
                Verdict::Stopped(cause) => {
                    cut = Some(cause);
                    (false, None)
                }
                Verdict::Other => (false, Some(Doubt::Inside)),
                Verdict::NotAsked => unreachable!("every site is asked about before"),
            };
            // A call to what comes right after it tells nothing of who else goes there.
            let next = site.site().0 + u64::from(site.size());
            if confirmed && called(site) && target.0 != next {
                last = Some(target);
            }
            self.budget().work(search)?;
            let way = WayIn {
                into: Approach::into(parts, target),
                confirmed,
                doubt,
                cut,
                ..WayIn::by(site)
            };
            self.budget().push(found, way)?;
        }
        Ok(())
    }

    /// Leaves in `own` the `calls` of `sites` that are in instructions of the flow that
    /// `places` was read from, by their address.
    fn find_own(
        &mut self,
        places: &FlowPlaces,
        sites: &[EntrySite],
        calls: impl Iterator<Item = usize>,
        own: &mut Vec<(Va, u32)>,
    ) -> Result<(), Stop> {
        let base = self.image().image_base().0;
        let search = search_work(places.spans.len());
        own.clear();
        for at in calls {
            let site = sites[at].site();
            self.budget().work(search)?;
            if places.has((site.0 - base) as u32) {
                self.budget().push(own, (site, at as u32))?;
            }
        }
        self.budget().sort(own.len())?;
        Ok(sort_by_key(own, self.budget(), |&one| one)?)
    }

    /// What is known of `site`, which no flow that its address was asked of settles.
    /// It is certain in the flow of an address that a certain call goes to. Such a
    /// routine may have no other sign of being one, and then its address is not asked
    /// of that flow. The [`MAX_CANDIDATES`] nearest addresses before the site that some
    /// bytes of a call go to are looked at.
    fn ask_the_called(
        &mut self,
        session: &mut CallerSession,
        places: &FlowPlaces,
        site: &EntrySite,
    ) -> Result<Verdict, Stop> {
        let image = self.image();
        let mut starts = [None; MAX_CANDIDATES];
        let mut count = 0;
        let (branches, budget) = self.branches_and_budget()?;
        let sites = branches.sites();
        budget.work(search_work(sites.len()))?;
        let last = sites.partition_point(|one| one.target() <= site.site());
        for one in sites[..last].iter().rev() {
            budget.work(1)?;
            let to = one.target();
            if count == starts.len() || to.0 + u64::from(FLOW_LIMIT) <= site.site().0 {
                break;
            }
            let known = count > 0 && starts[count - 1] == Some(to);
            if one.form == BranchForm::Call && !known {
                starts[count] = Some(to);
                count += 1;
            }
        }
        let mut stopped = None;
        for start in starts.into_iter().flatten() {
            let read = self.with_flows(|flows, cache, cfg| {
                let flow = flows.get(cache, cfg, start)?;
                let budget = cfg.parent_mut();
                let has = has_branch(image, flow, site, budget).and_then(|has| {
                    if has {
                        return Ok((true, None));
                    }
                    budget.work(flow.unresolved.len() as u64)?;
                    let cut = budget_cause(flow.status, flow.overlap_resolution);
                    let limit = || flow.first_limit().map(Exhaustion::Cfg);
                    Ok((false, cut.or_else(limit)))
                });
                Ok::<_, CfgError>(has)
            })?;
            let read = match read {
                Ok(read) => read.map_err(Stop::from),
                Err(error) => Err(Stop::from(error)),
            };
            let cut = match read {
                Ok((true, _)) => None,
                Ok((false, None)) => continue,
                Ok((false, cut)) => cut,
                Err(Stop::Quota(cause)) => Some(cause),
                Err(error) => return Err(error),
            };
            match (self.is_called(session, places, start)?, cut) {
                (Verdict::Certain, None) => return Ok(Verdict::Certain),
                (Verdict::Certain, Some(cause)) | (Verdict::Stopped(cause), _) => {
                    stopped.get_or_insert(cause);
                }
                _ => {}
            }
        }
        Ok(stopped.map_or(Verdict::Unknown, Verdict::Stopped))
    }

    /// Whether a call that is certain goes to `start`. They are asked about a few at a
    /// time, twice as many each time.
    fn is_called(
        &mut self,
        session: &mut CallerSession,
        places: &FlowPlaces,
        start: Va,
    ) -> Result<Verdict, Stop> {
        let search = 2 * search_work(self.branches()?.sites().len());
        self.budget().work(search)?;
        let count = self.branches()?.of(start).map_err(Stop::Quota)?.len();
        let (mut calls, mut verdicts, mut asked) = (Vec::new(), Vec::new(), Vec::new());
        let (mut from, mut width, mut stopped) = (0, 1, None);
        while from < count {
            let to = count.min(from + width);
            calls.clear();
            verdicts.clear();
            let (branches, budget) = self.branches_and_budget()?;
            budget.work(2 * (to - from) as u64)?;
            room(&mut calls, to - from, budget)?;
            room(&mut verdicts, to - from, budget)?;
            room(&mut asked, to - from, budget)?;
            let sites = branches.of(start).map_err(Stop::Quota)?[from..to].iter();
            calls.extend(sites.filter(|one| one.form == BranchForm::Call).copied());
            verdicts.resize(calls.len(), Verdict::NotAsked);
            asked.extend(0..calls.len() as u32);
            let mut own = std::mem::take(&mut session.own);
            let mut called = false;
            let read = self
                .find_own(places, &calls, 0..calls.len(), &mut own)
                .and_then(|()| self.find_starts(places, &own, |_| called = true));
            session.own = own;
            read?;
            if called {
                return Ok(Verdict::Certain);
            }
            self.ask_all(session, &calls, &mut verdicts, &mut asked)?;
            for verdict in &verdicts {
                match verdict {
                    Verdict::Certain => return Ok(Verdict::Certain),
                    Verdict::Stopped(cause) => {
                        stopped.get_or_insert(*cause);
                    }
                    _ => {}
                }
            }
            (from, width) = (to, 2 * width);
        }
        Ok(stopped.map_or(Verdict::Unknown, Verdict::Stopped))
    }

    /// Writes in `verdicts` what is known of each of the sites in
    /// `session.asked`, which it empties. Each flow around them is built once,
    /// and once more when it is not exact.
    fn ask_about(
        &mut self,
        session: &mut CallerSession,
        sites: &[EntrySite],
        verdicts: &mut [Verdict],
    ) -> Result<(), Stop> {
        let mut asked = std::mem::take(&mut session.asked);
        session.loose.clear();
        let done = self.ask_all(session, sites, verdicts, &mut asked);
        session.asked = asked;
        done?;
        self.ask_the_loose(session, sites, verdicts)
    }

    fn ask_all(
        &mut self,
        session: &mut CallerSession,
        sites: &[EntrySite],
        verdicts: &mut [Verdict],
        asked: &mut Vec<u32>,
    ) -> Result<(), Stop> {
        while !asked.is_empty() {
            session.keys.clear();
            session.answers.clear();
            room(&mut session.keys, asked.len(), self.budget())?;
            room(&mut session.answers, asked.len(), self.budget())?;
            self.budget().work(asked.len() as u64)?;
            let query = |&at: &u32| HolderQuery(sites[at as usize].site());
            session.keys.extend(asked.iter().map(query));
            self.ask_holders(session)?;
            // The first one never needs more flows than a batch may have.
            let mut left = 0;
            for next in 0..asked.len() {
                let at = asked[next];
                let holders = session.answers[next].site;
                if next > 0 && holders.refused == Some(Exhaustion::BatchFlows) {
                    asked[left] = at;
                    left += 1;
                    continue;
                }
                let site = &sites[at as usize];
                verdicts[at as usize] = match self.held(site, &holders) {
                    Ok(verdict) => verdict,
                    Err(Stop::Quota(cause)) => Verdict::Stopped(cause),
                    Err(error) => return Err(error),
                };
                // A flow that is not exact may still make the jump certain.
                let open = matches!(
                    verdicts[at as usize],
                    Verdict::Unknown | Verdict::Stopped(_)
                );
                if !open || site.form == BranchForm::Call {
                    continue;
                }
                let loose = holders.iter().filter(|of| of.reading == Reading::Loose);
                for holder in loose {
                    let of = Loose {
                        start: holder.start,
                        at,
                        weakened: holder.weakened,
                    };
                    self.budget().push(&mut session.loose, of)?;
                }
            }
            asked.truncate(left);
        }
        Ok(())
    }

    /// Makes certain the jumps by which a flow around them leaves its span, from
    /// a start that the image itself tells of. That leaves a path open, so the
    /// flow is not exact. That the function gets to the jump does not rest on
    /// what is left open. Under a larger quota a flow that one cut short may be
    /// another one that says yes.
    fn ask_the_loose(
        &mut self,
        session: &mut CallerSession,
        sites: &[EntrySite],
        verdicts: &mut [Verdict],
    ) -> Result<(), Stop> {
        let mut loose = std::mem::take(&mut session.loose);
        let done = self.read_the_loose(session, sites, verdicts, &mut loose);
        session.loose = loose;
        done
    }

    fn read_the_loose(
        &mut self,
        session: &CallerSession,
        sites: &[EntrySite],
        verdicts: &mut [Verdict],
        loose: &mut [Loose],
    ) -> Result<(), Stop> {
        let image = self.image();
        self.budget().sort(loose.len())?;
        self.budget().work(2 * loose.len() as u64)?;
        let site = |of: &Loose| sites[of.at as usize].site();
        sort_by_key(loose, self.budget(), |of| (of.start, site(of)))?;
        let loader = session.loader.as_ref().map_or(0, |of| of.entries.len());
        let entries = loader as u64 + search_work(self.code_index()?.starts().len());
        for group in loose.chunk_by(|one, other| one.start == other.start) {
            let start = group[0].start;
            self.budget().work(entries)?;
            let loader = session.loader.as_ref().map_or(&[][..], |of| &of.entries);
            if !starts_a_function(self.code_index()?, start) && !loader.contains(&start) {
                continue;
            }
            if group.iter().all(|of| of.weakened.is_some()) {
                stop_the_weakened(group, verdicts, None);
                continue;
            }
            let read = self.with_flows(|flows, cache, cfg| {
                let flow = flows.get(cache, cfg, start)?;
                if let Some(cause) = budget_cause(flow.status, flow.overlap_resolution) {
                    return Ok(Err(Stop::Quota(cause)));
                }
                let budget = cfg.parent_mut();
                let left = ways_out(image, flow, sites, group, verdicts, budget);
                Ok::<_, CfgError>(left.map_err(Stop::from))
            });
            let read = match read {
                Ok(Ok(read)) => read,
                Ok(Err(error)) => Err(Stop::from(error)),
                Err(error) => Err(Stop::from(error)),
            };
            match read {
                Ok(()) => stop_the_weakened(group, verdicts, None),
                Err(Stop::Quota(cause)) => stop_the_weakened(group, verdicts, Some(cause)),
                Err(error) => return Err(error),
            }
        }
        Ok(())
    }

    /// Whether only a way in gets to the part of the function that starts at `from`,
    /// as [`Searched::unguarded`] says.
    fn guard(
        &mut self,
        session: &mut CallerSession,
        places: &FlowPlaces,
        from: Va,
    ) -> Result<bool, Stop> {
        let image = self.image();
        let base = image.image_base().0;
        let mut at = from;
        loop {
            let end = (at.0 - base) as u32;
            let searches = search_work(places.tables.len())
                + search_work(places.spans.len())
                + search_work(places.stops.len());
            self.budget().work(2 * searches + PADDING.len() as u64)?;
            if end == places.entry {
                return Ok(true);
            }
            // Another section may end there, or the zeros after its bytes.
            let last = Rva(end.saturating_sub(1));
            let code = image.section_at(last).is_some_and(|one| one.executable);
            let Some((first, bytes)) = image.mapped_part(last).filter(|_| code) else {
                return Ok(true);
            };
            let Some(bytes) = bytes.get(..(end - first.0) as usize) else {
                return Ok(false);
            };
            if FlowPlaces::holds(&places.tables, end - 1) {
                return Ok(true);
            }
            if FlowPlaces::holds(&places.spans, end - 1) {
                // The flow says who goes on into its next instruction.
                return Ok(at == from || self.stops_at(places, end)?);
            }
            if self.leaves_a_frame(places, end)? {
                return Ok(true);
            }
            match self.before(session, at)? {
                Before::Away => return Ok(true),
                Before::Other => return Ok(false),
                Before::Nothing if from.0 - at.0 >= MAX_PADDING => return Ok(false),
                Before::Nothing => {}
            }
            let fills = |padding: &&&[u8]| {
                bytes.ends_with(padding)
                    && !FlowPlaces::holds(&places.spans, end - padding.len() as u32)
            };
            let Some(padding) = PADDING.iter().find(fills) else {
                return Ok(false);
            };
            at = Va(at.0 - padding.len() as u64);
        }
    }

    /// Whether the block of the function that ends at `end` ends in a `jmp` or a
    /// `ret`.
    fn stops_at(&mut self, places: &FlowPlaces, end: u32) -> Result<bool, Stop> {
        let next = places.stops.partition_point(|&(_, to)| to < end);
        let Some(&(start, _)) = places.stops.get(next).filter(|&&(_, to)| to == end) else {
            return Ok(false);
        };
        let base = self.image().image_base().0;
        let (mut at, end) = (base + u64::from(start), base + u64::from(end));
        while at < end {
            let Some(instruction) = self.read_one(Va(at))? else {
                break;
            };
            let next = at + u64::from(instruction.len);
            if next == end {
                return Ok(goes_away(&instruction));
            }
            at = next;
        }
        Ok(false)
    }

    /// Whether the handler of an exception frame of the function ends at `end`. It
    /// is a `jmp` to the RTL, and in a `finally` another one back to the body. The
    /// flow knows the frame by them and does not have them as code of its own.
    fn leaves_a_frame(&mut self, places: &FlowPlaces, end: u32) -> Result<bool, Stop> {
        self.budget().work(search_work(places.stubs.len()))?;
        let base = self.image().image_base().0;
        let first = places
            .stubs
            .partition_point(|&stub| stub.saturating_add(MAX_STUB) < end);
        for &stub in places.stubs[first..].iter().take_while(|&&stub| stub < end) {
            let (mut at, end) = (base + u64::from(stub), base + u64::from(end));
            while at < end {
                let read = self.read_one(Va(at))?;
                let Some(jump) = read.filter(|read| read.flow == FlowControl::UnconditionalBranch)
                else {
                    break;
                };
                at += u64::from(jump.len);
            }
            if at == end {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// What the flows have right before `at`.
    fn before(&mut self, session: &mut CallerSession, at: Va) -> Result<Before, Stop> {
        session.keys.clear();
        session.keys.push(HolderQuery(Va(at.0 - 1)));
        self.ask_holders(session)?;
        let holders = session.answers[0].site;
        let (mut before, mut doubts) = (Before::Nothing, Doubts::default());
        if let Some(cause) = holders.refused {
            doubts.stop(cause);
        }
        for holder in holders.iter() {
            match holder.reading {
                Reading::Exact(coverage) => {
                    let start = match coverage {
                        Coverage::Start { len } => Some((Va(at.0 - 1), len)),
                        Coverage::Inside { start, len } => Some((start, len)),
                        Coverage::Data { .. } => None,
                    };
                    let last = start.filter(|(start, len)| start.0 + u64::from(*len) == at.0);
                    let one = match last {
                        Some((start, _)) if self.is_read_so(holder.start, at)? => {
                            match self.read_one(start)? {
                                Some(last) if goes_away(&last) => Before::Away,
                                _ => Before::Other,
                            }
                        }
                        _ => Before::Other,
                    };
                    before = match before {
                        Before::Nothing => one,
                        before if before == one => one,
                        _ => Before::Other,
                    };
                }
                Reading::Absent => {}
                _ => doubts.unsure(holder),
            }
        }
        Ok(match doubts.settle()? {
            Some(_) => Before::Other,
            None => before,
        })
    }

    fn read_one(&mut self, at: Va) -> Result<Option<Instruction>, Stop> {
        let image = self.image();
        Ok(self.with_session(|cfg| cfg.decode_one(image, at, RedecodeKind::Semantic))?)
    }

    /// Adds to `found` the names and the addresses that enter `part`, and to
    /// `sites` the bytes of the branches to it. Keeps in `leads`, for each table of
    /// the function that has such an address, the first one. Who goes to the bytes
    /// before the part enters it when the code there runs into it
    /// ([`Analysis::lands`]). Gives how many go there and may not get to the part.
    fn look_at(
        &mut self,
        session: &mut CallerSession,
        places: &FlowPlaces,
        part: &mut Approach,
        pointers: Pointers,
        looked: &mut Looked<'_>,
    ) -> Result<(), Stop> {
        let Looked {
            leads,
            sites,
            found,
            dwords,
        } = looked;
        let (from, start, to) = (part.from, part.part.start, part.part.end);
        let image = self.image();
        let base = image.image_base().0;
        let rva = |va: Va| (va.0 - base) as u32;
        // The index has no start for an export without a name or with one of data.
        let first = found.len();
        let (exports, budget) = self.exports_with_budget()?;
        budget.work(2 * search_work(exports.address_records()))?;
        let count = exports
            .addresses_between(Rva(rva(from)), Rva(rva(to)))
            .len();
        budget.work(count as u64)?;
        let mut last = None;
        for next in 0..count {
            let exports = self.exports()?;
            let exported = exports.addresses_between(Rva(rva(from)), Rva(rva(to)))[next].0;
            let at = Va(base + u64::from(exported.0));
            if last.replace(at) != Some(at) {
                let way = WayIn::to(at, WayKind::Named, None);
                self.enter(session, places, part, way, found)?;
            }
        }
        let exported = first..found.len();
        let searches = search_work(self.code_index()?.starts().len());
        self.budget().work(2 * searches)?;
        let starts = self.code_index()?.starts();
        let first = starts.partition_point(|one| one.va < from);
        let last = starts.partition_point(|one| one.va < to);
        self.budget().work(last.saturating_sub(first) as u64)?;
        for next in first..last {
            let one = self.code_index()?.starts()[next];
            if one.is_metadata() {
                self.budget().work(search_work(exported.len()))?;
                let known = found[exported.clone()].binary_search_by_key(&one.va, |way| way.at);
                if known.is_err() {
                    let way = WayIn::to(one.va, WayKind::Named, None);
                    self.enter(session, places, part, way, found)?;
                }
            }
        }
        let mut at = from;
        while pointers == Pointers::Read && at < to {
            let (references, budget) = self.references()?;
            let Some(next) = references
                .next_relocated(at, budget)?
                .filter(|&next| next < to)
            else {
                break;
            };
            at = Va(next.0 + 1);
            if next < start && self.lands(places, part, next)?.is_none() {
                continue;
            }
            dwords.clear();
            let (references, budget) = self.references()?;
            let of = references.relocated_between(next, at, budget)?;
            room(dwords, of.len(), budget)?;
            dwords.extend(of.iter().map(|&(_, site)| site));
            for &site in dwords.iter() {
                let budget = self.budget();
                budget.work(search_work(places.tables.len()) + search_work(places.spans.len()))?;
                if let Some(of) = FlowPlaces::index_of(&places.tables, rva(site)) {
                    leads[of].get_or_insert(next);
                } else if !FlowPlaces::holds(&places.spans, rva(site))
                    || !places.frames_with(image, rva(site), rva(next), budget)?
                {
                    let way = WayIn::to(next, WayKind::Pointed, Some(site));
                    self.enter(session, places, part, way, found)?;
                }
            }
        }
        // Many branches may go to one of the bytes before the part.
        let mut at = from;
        while at < to {
            let (branches, budget) = self.branches_and_budget()?;
            budget.work(search_work(branches.sites().len()))?;
            let next = branches.next_target(at).map_err(Stop::Quota)?;
            let Some(next) = next.filter(|&next| next < to) else {
                break;
            };
            let end = if next < start { Va(next.0 + 1) } else { to };
            at = end;
            let lands = self.lands(places, part, next)?;
            if lands.is_none() {
                continue;
            }
            let (branches, budget) = self.branches_and_budget()?;
            budget.work(2 * search_work(branches.sites().len()))?;
            let long = branches.between(next, end).map_err(Stop::Quota)?;
            budget.work(long.len() as u64)?;
            let wanted = |form: BranchForm| form == BranchForm::Call || form.is_long();
            for site in long.iter().filter(|site| wanted(site.form)) {
                match lands {
                    Some((_, true)) => budget.push(sites, *site)?,
                    _ => places.lead_before(site, start, base, budget, found)?,
                }
            }
        }
        let first = sites.len();
        short_branches(image, from, to, sites, self.budget())?;
        self.budget().work((sites.len() - first) as u64)?;
        let mut kept = first;
        for next in first..sites.len() {
            let site = sites[next];
            match self.lands(places, part, site.target())? {
                Some((_, true)) => {
                    sites[kept] = site;
                    kept += 1;
                }
                Some(_) => places.lead_before(&site, start, base, self.budget(), found)?,
                None => {}
            }
        }
        sites.truncate(kept);
        Ok(())
    }

    /// Adds to `found` the way in of who goes to `at`, which is certain, if the code
    /// there gets to `part`. Gives 1 when it may not. What has a name or an address
    /// before the part may be data, as a string that ends right where the part starts,
    /// so it is code only when an exact flow has an instruction there or calls it by the
    /// dword with the address. No name tells that an export with only an ordinal is data.
    fn enter(
        &mut self,
        session: &mut CallerSession,
        places: &FlowPlaces,
        part: &mut Approach,
        way: WayIn,
        found: &mut Vec<WayIn>,
    ) -> Result<(), Stop> {
        let (at, kind) = (way.at, way.kind);
        let mut cut = None;
        let Some((into, mut sure)) = self.lands(places, part, at)? else {
            return Ok(());
        };
        if at < part.part.start && kind != WayKind::Loader {
            let rva = (at.0 - self.image().image_base().0) as u32;
            self.budget().work(search_work(places.tables.len()))?;
            if FlowPlaces::holds(&places.tables, rva) {
                return Ok(());
            }
            let code = match part.code.filter(|&(of, _)| of == at) {
                Some((_, code)) => code,
                None => match self.has_code(session, at) {
                    Ok(code) => Ok(code),
                    Err(Stop::Quota(cause)) => Err(cause),
                    Err(error) => return Err(error),
                },
            };
            part.code = Some((at, code));
            let runs = match (kind, way.from) {
                _ if !sure || code == Ok(true) => Ok(false),
                (WayKind::Named, _) => self.has_only_an_ordinal(at),
                (WayKind::Pointed, Some(site)) => self.is_called_by(session, site),
                _ => Ok(false),
            };
            let code = match runs {
                Ok(true) => Ok(true),
                Ok(false) => code,
                Err(Stop::Quota(cause)) => code.and(Err(cause)),
                Err(error) => return Err(error),
            };
            match code {
                Ok(code) => sure &= code,
                Err(cause) => cut = sure.then_some(cause),
            }
        }
        let way = if sure {
            WayIn {
                into,
                confirmed: cut.is_none(),
                cut,
                ..way
            }
        } else {
            WayIn {
                into: part.part.start,
                doubt: Some(Doubt::Before),
                ..way
            }
        };
        self.budget().push(found, way)?;
        Ok(())
    }

    /// Where who goes to `at` gets to `part`, and whether it is sure to. From before
    /// the part the bytes are read as code until one of them is in it. A `jmp` or a
    /// `ret` leads away, and so does an instruction of the function, since its flow
    /// says who goes on from there.
    fn lands(
        &mut self,
        places: &FlowPlaces,
        part: &mut Approach,
        at: Va,
    ) -> Result<Option<(Va, bool)>, Stop> {
        let start = part.part.start;
        self.budget().work(1)?;
        if at >= start {
            return Ok(Some((at, true)));
        }
        let image = self.image();
        let mut path = [(Va(0), true); MAX_PADDING as usize];
        let (mut read, mut here) = (0, at);
        let mut landing = loop {
            if here >= start {
                break Landing::Past {
                    bytes: (here.0 - start.0) as u8,
                    // The part may be in the middle of the last instruction, or have
                    // nothing, which stands for the code from there on.
                    sure: here == start || here < part.part.end,
                };
            }
            if *part.landing(here) == Landing::NotRead {
                self.read_own(places, part, here)?;
            }
            let known = *part.landing(here);
            if known != Landing::NotRead {
                break known;
            }
            let rva = Rva((here.0 - image.image_base().0) as u32);
            if !image
                .section_at(rva)
                .is_some_and(|section| section.executable)
            {
                break Landing::Never;
            }
            let Some(instruction) = self.read_one(here)? else {
                let whole = image.mapped_part(rva).is_some_and(|(first, bytes)| {
                    u64::from(rva.0 - first.0) + LONGEST <= bytes.len() as u64
                });
                break match whole {
                    true => Landing::Never,
                    // The rest of it is past the end of the section.
                    false => Landing::Past {
                        bytes: 0,
                        sure: false,
                    },
                };
            };
            if goes_away(&instruction) || instruction.flow == FlowControl::Exception {
                break Landing::Never;
            }
            let goes_on = matches!(
                instruction.flow,
                FlowControl::Next | FlowControl::ConditionalBranch
            );
            path[read] = (here, goes_on);
            read += 1;
            here = Va(here.0 + u64::from(instruction.len));
        };
        self.budget().work(read as u64)?;
        for &(here, goes_on) in path[..read].iter().rev() {
            if let Landing::Past { sure, .. } = &mut landing {
                *sure &= goes_on;
            }
            *part.landing(here) = landing;
        }
        if read == 0 {
            *part.landing(at) = landing;
        }
        Ok(match landing {
            Landing::Past { bytes, sure } => Some((Va(start.0 + u64::from(bytes)), sure)),
            _ => None,
        })
    }

    /// Notes in `part` the instructions of the function among the bytes before it,
    /// when one of them may start at `at`.
    fn read_own(&mut self, places: &FlowPlaces, part: &mut Approach, at: Va) -> Result<(), Stop> {
        let base = self.image().image_base().0;
        let rva = |va: Va| (va.0 - base) as u32;
        let searches = search_work(places.spans.len()) + search_work(places.starts.len());
        self.budget().work(2 * searches)?;
        if part.own || !FlowPlaces::holds(&places.spans, rva(at)) {
            return Ok(());
        }
        if places.starts.binary_search(&rva(at)).is_ok() {
            *part.landing(at) = Landing::Never;
            return Ok(());
        }
        part.own = true;
        let next = places
            .starts
            .partition_point(|&start| start <= rva(part.from));
        let first = next.saturating_sub(1);
        for (which, &start) in places.starts.iter().enumerate().skip(first) {
            if start >= rva(part.part.start) {
                break;
            }
            let Some(span) = FlowPlaces::index_of(&places.spans, start) else {
                continue;
            };
            let next = places.starts.get(which + 1).map_or(u32::MAX, |&next| next);
            let end = next.min(places.spans[span].1).min(rva(part.part.start));
            let mut here = start;
            while here < end {
                let va = Va(base + u64::from(here));
                if va >= part.from {
                    *part.landing(va) = Landing::Never;
                }
                let Some(instruction) = self.read_one(va)? else {
                    break;
                };
                here += u32::from(instruction.len);
            }
        }
        Ok(())
    }

    /// Who has the bytes of `entry`. They are no branch when an exact flow has
    /// them in something else and no flow has code there that is not known,
    /// since [`Supposition::IndexedOwners`] is that nothing begins to decode
    /// inside an instruction.
    fn held(&mut self, entry: &EntrySite, holders: &Holders) -> Result<Verdict, Stop> {
        let image = self.image();
        let (mut other, mut doubts) = (false, Doubts::default());
        if let Some(cause) = holders.refused {
            doubts.stop(cause);
        }
        for holder in holders.iter() {
            match holder.reading {
                Reading::Exact(coverage) => {
                    if instruction_of(image, entry, coverage, self.budget())?.is_some() {
                        return Ok(Verdict::Certain);
                    }
                    other = true;
                }
                Reading::Absent => {}
                // Without the limit this flow would leave the call as open as its bytes do.
                _ if entry.form == BranchForm::Call
                    && holder.besides
                    && holder.weakened.is_some_and(is_fixed) => {}
                _ => doubts.unsure(holder),
            }
        }
        let open = doubts.settle()?.is_some();
        Ok(match open || !other {
            true => Verdict::Unknown,
            false => Verdict::Other,
        })
    }

    /// Reads what the loader calls, once for the session.
    fn read_loader(&mut self, session: &mut CallerSession) -> Result<(), Stop> {
        if session.loader.is_none() {
            let image = self.image();
            session.loader = Some(Loader::read(image, self.budget())?);
        }
        Ok(())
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
        self.read_loader(session)?;
        let loader = session.loader.as_ref().expect("read above");
        self.budget().work(loader.entries.len() as u64)?;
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
        if !self.pointers_are_known()? {
            return Ok(Some(OpenCause::PointersUnknown));
        }
        let (references, budget) = self.references()?;
        let pointed = references.is_relocated(function, budget)?;
        Ok(pointed.then_some(OpenCause::Pointed))
    }

    /// Whether the relocations tell every address that the image has.
    fn pointers_are_known(&mut self) -> Result<bool, Stop> {
        let (references, _) = self.references()?;
        // Without a table, the index would search the code for each function.
        let listed = references.source() == ReferenceSource::Relocation
            && references.status().state() == TableState::Complete;
        Ok(listed && self.relocations_are_exact()?)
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

/// Whether what comes after `instruction` in the bytes does not run after it.
fn goes_away(instruction: &Instruction) -> bool {
    matches!(
        instruction.flow,
        FlowControl::UnconditionalBranch | FlowControl::IndirectBranch | FlowControl::Return
    )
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
        doubts.doubt(holder, OpenCause::SiteUnverified);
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

/// Gives `vec`, which is empty, room for `count` items, for twice what it had
/// when that is not enough.
fn room<T>(vec: &mut Vec<T>, count: usize, budget: &mut Budget) -> crate::Result<()> {
    if count <= vec.capacity() {
        return Ok(());
    }
    budget.allocate(vec, count.max(2 * vec.capacity()))
}

/// Says of the jumps of `group` that a flow may still make certain that a quota
/// stopped the search, `cause` or the one that weakened the flow.
fn stop_the_weakened(group: &[Loose], verdicts: &mut [Verdict], cause: Option<Exhaustion>) {
    for of in group {
        let verdict = &mut verdicts[of.at as usize];
        if let Some(cause) = cause
            .or(of.weakened)
            .filter(|_| *verdict == Verdict::Unknown)
        {
            *verdict = Verdict::Stopped(cause);
        }
    }
}

/// Whether `flow` has `site` as the instruction of that branch and is exact, or would
/// be if it left no path open and gets to it as [`ways_out`] says.
fn has_branch(
    image: &PeView<'_>,
    flow: &Flow,
    site: &EntrySite,
    budget: &mut Budget,
) -> crate::Result<bool> {
    let rva = |va: Va| (va.0 - image.image_base().0) as u32;
    if site.form != BranchForm::Call {
        let group = [Loose {
            start: flow.key.start,
            at: 0,
            weakened: None,
        }];
        let mut verdicts = [Verdict::Unknown];
        let sites = std::slice::from_ref(site);
        ways_out(image, flow, sites, &group, &mut verdicts, budget)?;
        return Ok(verdicts[0] == Verdict::Certain);
    }
    let search = search_work(flow.calls.len()) + search_work(flow.blocks.len());
    budget.work(search + flow.unresolved.len() as u64 + 1)?;
    let at = rva(site.site());
    let called = flow.calls.binary_search_by_key(&at, |call| call.site_rva);
    let target = Some(rva(site.target()));
    if !called.is_ok_and(|call| flow.calls[call].target() == target) {
        return Ok(false);
    }
    match flow_doubt(flow) {
        None => Ok(true),
        Some(FlowDoubt::Weak(Weakness::OpenPath { .. })) => {
            let reached = reached_without_a_call(flow, budget, image.image_base().0)?;
            let next = flow.block_starts().partition_point(|&start| start <= at);
            Ok(next.checked_sub(1).is_some_and(|block| {
                reached[block] && first_call(flow, &flow.blocks[block]) == Some(at)
            }))
        }
        Some(_) => Ok(false),
    }
}

/// Makes certain the jumps of `group`, by their address, that `flow` follows or by
/// which it leaves its span, in a flow that is exact, or would be if it left no path
/// open and some path gets there without a call, which may not return.
fn ways_out(
    image: &PeView<'_>,
    flow: &Flow,
    sites: &[EntrySite],
    group: &[Loose],
    verdicts: &mut [Verdict],
    budget: &mut Budget,
) -> crate::Result<()> {
    // The doubt and the search read each reference once.
    let searches = search_work(group.len()).saturating_add(2);
    budget.work((flow.unresolved.len() as u64).saturating_mul(searches) + 1)?;
    let open = |doubt| matches!(doubt, FlowDoubt::Weak(Weakness::OpenPath { .. }));
    let doubt = flow_doubt(flow);
    if doubt.is_some_and(|doubt| !open(doubt)) {
        return Ok(());
    }
    let exact = doubt.is_none();
    let base = image.image_base().0;
    let site = |of: &Loose| &sites[of.at as usize];
    let mut reached: Option<Vec<bool>> = None;
    // The jumps that the flow follows, each one at the end of a block.
    let starts = flow.block_starts();
    budget.work((group.len() as u64).saturating_mul(search_work(starts.len()) + 2))?;
    for of in group.iter().filter(|of| of.weakened.is_none()) {
        let jump = site(of);
        let rva = |va: Va| (va.0 - base) as u32;
        let next = starts.partition_point(|&start| start <= rva(jump.site()));
        let Some(block) = next.checked_sub(1).map(|at| &flow.blocks[at]) else {
            continue;
        };
        let end = rva(jump.site()) + u32::from(jump.size());
        if block.start_rva + u32::from(block.len) != end {
            continue;
        }
        let first = block.edge_first as usize;
        let edges = &flow.edges[first..first + usize::from(block.edge_count)];
        budget.work(edges.len() as u64)?;
        let follows = |edge: &Edge| {
            matches!(edge.kind, EDGE_UNCONDITIONAL | EDGE_CONDITIONAL_TRUE)
                && edge.target_rva == rva(jump.target())
        };
        if !edges.iter().any(follows) {
            continue;
        }
        if reached.is_none() {
            reached = Some(reached_without_a_call(flow, budget, base)?);
        }
        let reached = reached.as_ref().expect("read above");
        if exact || is_before_a_call(flow, reached, rva(jump.site()), budget)? {
            verdicts[of.at as usize] = Verdict::Certain;
        }
    }
    for edge in &flow.unresolved {
        if edge.reason != UnresolvedReason::OutsideSpan {
            continue;
        }
        let start = Va(base + u64::from(edge.site_rva));
        let first = group.partition_point(|of| site(of).site() < start);
        for of in &group[first..] {
            budget.work(1)?;
            let jump = site(of);
            let len = jump.site().0 + u64::from(jump.size()) - start.0;
            if jump.site().0 - start.0 >= MAX_INSTRUCTION {
                break;
            }
            let to = (jump.target().0 - base) as u32;
            if len > MAX_INSTRUCTION || edge.target() != Some(to) || of.weakened.is_some() {
                continue;
            }
            let coverage = Coverage::Inside {
                start,
                len: len as u8,
            };
            if instruction_of(image, jump, coverage, budget)?.is_none() {
                continue;
            }
            if reached.is_none() {
                reached = Some(reached_without_a_call(flow, budget, base)?);
            }
            let reached = reached.as_ref().expect("read above");
            if exact || is_before_a_call(flow, reached, edge.site_rva, budget)? {
                verdicts[of.at as usize] = Verdict::Certain;
            }
        }
    }
    Ok(())
}

/// The blocks of `flow` that some path from its start gets to past no call.
fn reached_without_a_call(flow: &Flow, budget: &mut Budget, base: u64) -> crate::Result<Vec<bool>> {
    let starts = flow.block_starts();
    budget.work(2 * starts.len() as u64 + search_work(starts.len()))?;
    let mut seen: Vec<bool> = Vec::new();
    budget.allocate(&mut seen, starts.len())?;
    seen.resize(starts.len(), false);
    let mut pending: Vec<usize> = Vec::new();
    budget.allocate(&mut pending, starts.len())?;
    // Each block is taken once, and all their edges are read once.
    let reach = |rva: u32, seen: &mut Vec<bool>, pending: &mut Vec<usize>| {
        if let Ok(at) = starts.binary_search(&rva)
            && !std::mem::replace(&mut seen[at], true)
        {
            pending.push(at);
        }
    };
    reach((flow.key.start.0 - base) as u32, &mut seen, &mut pending);
    while let Some(at) = pending.pop() {
        let block = &flow.blocks[at];
        let edges = usize::from(block.edge_count);
        let searches = (edges as u64).saturating_mul(search_work(starts.len()));
        budget.work(searches + search_work(flow.calls.len()))?;
        if first_call(flow, block).is_some() {
            continue;
        }
        let first = block.edge_first as usize;
        for edge in &flow.edges[first..first + edges] {
            reach(edge.target_rva, &mut seen, &mut pending);
        }
    }
    Ok(seen)
}

/// The first call of `block`.
fn first_call(flow: &Flow, block: &BasicBlock) -> Option<u32> {
    let calls = &flow.calls;
    let first = calls.partition_point(|call| call.site_rva < block.start_rva);
    let call = calls.get(first)?.site_rva;
    (call < block.start_rva + u32::from(block.len)).then_some(call)
}

/// Whether the instruction at `site` is in a block of `reached`, before any call
/// of the block.
fn is_before_a_call(
    flow: &Flow,
    reached: &[bool],
    site: u32,
    budget: &mut Budget,
) -> crate::Result<bool> {
    let starts = flow.block_starts();
    budget.work(search_work(starts.len()) + search_work(flow.calls.len()))?;
    let next = starts.partition_point(|&start| start <= site);
    let Some(at) = next.checked_sub(1).filter(|&at| reached[at]) else {
        return Ok(false);
    };
    let block = &flow.blocks[at];
    let end = block.start_rva + u32::from(block.len);
    Ok(site < first_call(flow, block).unwrap_or(end))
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
