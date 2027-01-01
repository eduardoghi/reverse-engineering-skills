//! Location queries over on-demand flows.
//!
//! [`Locator`] groups the indexes of one image, checked once to come from the
//! same image, and answers where an address lies ([`Locator::place`]), which
//! exports surround it, which symbols sit at it, which function holds it
//! ([`Locator::owner_of`]) and whether an instruction starts at it
//! ([`Locator::decoded_at`]).
//!
//! Only file-backed code reaches the flows. Every other address, and an
//! address of the executable extent that metadata proves to be data, is
//! answered by `place` without building a flow. For code, the candidates are
//! at most [`MAX_CANDIDATES`] index starts at or before the address, in the
//! same section and less than `FlowOptions::LOCATE.max_span` bytes before it,
//! leaving out those that only a call or a jump gives
//! (`FunctionStart::needs_its_caller`). An address that none of their flows
//! holds gets a second examination with as many of the nearest starts left
//! out. It only adds an owner: it never denies what the address was asked
//! about, and never answers over a start that needs its caller and holds the
//! address (`only_adds`). Such a start that does not exclude the address
//! keeps another owner from being exclusive. It comes after the first
//! examination of every address of the batch, and in a session after every
//! batch ([`crate::analysis`]).
//! Each candidate flow is built with `FlowOptions::LOCATE`, which recovers
//! exception handlers and jump tables, and the block that covers the address
//! is decoded again under the CFG budget. An address in the table data that a
//! flow recognized is covered as data by that flow. Every candidate is
//! examined, so the answer for an address depends only on the address, never
//! on the cache, on the order of a batch or on the other addresses of a
//! batch. A batch shares flows and block walks between addresses and so only
//! reduces work. When a quota stops any part of the first examination of an
//! address, the answer is `Budget` for that address and never another
//! interpretation. The
//! only failure of a query or batch for lack of resources is the parent budget
//! refusing the answers themselves and the placement of the addresses, which
//! are charged before any other work.
//!
//! A flow answers for its instructions only as far as its status allows. A
//! flow that is `Complete` or partial only by `UnresolvedTarget` is reliable.
//! A flow stopped by a quota of its own (instructions, blocks, edges, span,
//! flow work, single-flow memory, recovery rounds or exception nesting) is
//! reliable only when its start has strong metadata (an exported function
//! name or a published method). A flow with an invalid instruction or a
//! structural conflict, in its status or in any of its unresolved
//! references, is never reliable alone. A flow stopped by a quota shared with
//! the rest of the session (session or parent work, parent, temporary,
//! retained or live memory, or the re-decode quota) depends on the work done
//! before it, so it turns the answer into `Budget`. Strong metadata at the
//! start does not make every boundary of a flow reliable. The status and the
//! references of the flow decide.
//!
//! A negative answer is about the examined flows only. `DecodedAt::Absent`
//! needs the candidates to be every index start of the section within the
//! span that needs no caller, every candidate to be reliable and exhaustive and none of them to
//! leave the address in code it knows of but does not explore, the gap after
//! a call that does not return, an unreached finally continuation or the
//! stub of a recognized frame, which only the RTL enters. Even then it does
//! not prove that the address is data, that a function whose start is not a
//! candidate does not hold it, or that it is dead, and `owner_of` never names
//! an owner from it.

use std::borrow::Cow;
use std::mem::size_of;

use crate::cfg::{
    BLOCK_NORETURN_CALL, BasicBlock, CfgBudget, CfgError, CfgResource, CfgStop, DataKind,
    ExceptionFrame, FRAME_CONT_UNREACHED, FRAME_SHORT_BACK, FaultSite, Flow, FlowCache, FlowKey,
    FlowOptions, FlowStatus, InstructionAt, OverlapResolution, PartialReason, RedecodeKind,
    UnresolvedEdge, UnresolvedReason, WorkKind, search_work, sort_work,
};
use crate::claim::{
    self, AddressClaim, BranchSite, Candidate, ClaimQuery, Encoded, Evidence, OperandClaim,
    OperandField, OperandSite, OwnerClaim, Says, StubStart,
};
use crate::code_index::{CodeIndex, ExportFunction, FunctionStart, StartEvidence};
use crate::rtti::ClassEntry;
use crate::sorting::sort_with;
use crate::symbols::{ExportKind, ExportTable, ImportSlot, ImportTable, ImportTarget, TableState};
use crate::{Budget, ClassIndex, CodeClass, Error, PeView, Result, Rva, Va};

/// Index starts examined for one address, nearest first.
pub const MAX_CANDIDATES: usize = 4;
/// Distinct candidate flows that one batch may need. In ascending address
/// order, an address whose new candidate flows would pass the ceiling is
/// answered with `Exhaustion::BatchFlows` before any flow is built.
pub const MAX_BATCH_FLOWS: usize = 1024;

/// Placing one address and searching its candidates (a few binary searches).
pub(crate) const PLAN_WORK: u64 = 16;
/// Length of `FF 25 imm32`.
const THUNK_BYTES: u32 = 6;
/// Placing one address (a few binary searches over sections, exports, starts,
/// VMTs and import slots), prepaid twice per address of a batch, once to plan
/// it and once to answer it from its place alone.
pub(crate) const PLACE_WORK: u64 = 16;
/// The price of one `has_left_out`, which places an address and then searches
/// the starts around it.
pub(crate) const LEFT_OUT_WORK: u64 = 2 * PLACE_WORK;
/// Least work of finding the block of one address in a flow, before the
/// binary search over its blocks counts.
const MEMBER_WORK: u64 = 4;

/// Where an address lies in the image, without building any flow.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Place {
    /// Outside the image.
    OutsideImage,
    /// In the PE headers.
    Headers,
    /// Inside the image size but in no section.
    Unmapped,
    /// In a section, outside its executable extent (data, or the tail of an
    /// executable section beyond its content).
    Data { section: usize, name: [u8; 8] },
    /// In the executable extent of a section. `backed` is false where the
    /// file has no byte for the address.
    Code {
        section: usize,
        name: [u8; 8],
        backed: bool,
    },
    /// In the executable extent of a section, at an address that metadata
    /// proves to be data and that no code evidence claims.
    KnownData {
        section: usize,
        name: [u8; 8],
        evidence: DataEvidence,
    },
}

/// Metadata that proves an address of the executable extent to be data. Each
/// proof covers only what the metadata delimits. An export or a VMT proves
/// its own address, never an extent after it, and an import slot proves the
/// bytes of the slot.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DataEvidence {
    /// Every export at the address is classified as data by its name.
    DataExport,
    /// A class VMT starts at the address.
    Vmt,
    /// The address lies in one or more import slots.
    ImportSlot,
}

impl Place {
    /// Whether the address is file-backed code, the only place where flows
    /// are built.
    pub fn is_backed_code(&self) -> bool {
        matches!(self, Place::Code { backed: true, .. })
    }
}

/// Nearest exports around an address that may name code, excluding exports
/// classified as data and exports outside the executable extent. Aliases at
/// one address keep the (address, name) order of `CodeIndex::exports`, so
/// `prev` is the last name at the greatest address at or before the address
/// and `next` the first name at the smallest address after it.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ExportNeighbors<'a> {
    pub prev: Option<ExportFunction<'a>>,
    pub next: Option<ExportFunction<'a>>,
}

/// A symbol that sits exactly at an address.
#[derive(Clone, Copy, Debug)]
pub enum Symbol<'a> {
    /// An export at the address, of any kind.
    Export(ExportFunction<'a>),
    /// `jmp dword [slot]` at the address, with an unambiguous import slot.
    ImportThunk {
        slot: Va,
        module: &'a [u8],
        target: ImportTarget<'a>,
    },
    /// The address lies in the import slot that starts at `slot`.
    ImportSlot {
        slot: Va,
        module: &'a [u8],
        target: ImportTarget<'a>,
    },
    /// The address lies in more than one import slot.
    AmbiguousImportSlot,
    /// A class VMT starts at the address.
    Vmt(&'a ClassEntry),
    /// A function start of the index, with its evidence.
    Start(FunctionStart),
}

/// Strength of the evidence of a start, used to rank owners.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Strength {
    /// Only a call or a jump to a prologue that has no boundary pattern before
    /// it.
    Caller,
    /// A raw call target, prologue or section start.
    Weak,
    /// A VMT slot or an export whose name does not classify it.
    Medium,
    /// An exported function name or a published method.
    Strong,
}

impl Strength {
    pub fn of(evidence: StartEvidence) -> Self {
        if evidence.contains(StartEvidence::EXPORT | StartEvidence::PUBLISHED_METHOD) {
            Strength::Strong
        } else if evidence.contains(StartEvidence::VMT_SLOT | StartEvidence::EXPORT_UNKNOWN) {
            Strength::Medium
        } else if evidence.contains(StartEvidence::BRANCH_WITHOUT_BOUNDARY) {
            Strength::Caller
        } else {
            Strength::Weak
        }
    }
}

/// The flow behind an answer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Via {
    pub flow: FlowKey,
    pub evidence: StartEvidence,
    pub status: FlowStatus,
    pub exhaustive: bool,
    /// Whether the greedy fallback chose the instructions of the flow.
    pub overlap_resolution: OverlapResolution,
}

/// How one flow covers an address.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Coverage {
    /// An instruction of the flow starts at the address.
    Start { len: u8 },
    /// The address lies inside the instruction of the flow that starts at
    /// `start`.
    Inside { start: Va, len: u8 },
    /// The address lies in table data that the flow recognized, a jump table,
    /// the index table of a two-level jump table or an `on` table, which
    /// starts at `start` and has `len` bytes.
    Data { start: Va, len: u32, kind: DataKind },
}

/// One flow that covers an address, and how.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Observation {
    pub via: Via,
    pub coverage: Coverage,
}

/// The limit that stopped the work for an address.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Exhaustion {
    /// A CFG quota or the parent budget.
    Cfg(CfgResource),
    /// The address needs a flow beyond `MAX_BATCH_FLOWS` distinct flows of its
    /// batch.
    BatchFlows,
}

impl Exhaustion {
    /// How the quota behaves once it refused a charge
    /// ([`crate::cfg::QuotaKind`]).
    pub const fn kind(self) -> crate::cfg::QuotaKind {
        match self {
            Self::Cfg(resource) => resource.kind(),
            Self::BatchFlows => crate::cfg::QuotaKind::PerOperation,
        }
    }

    /// Whether a refusal of the quota stands for the rest of the session,
    /// since its count only grows. Such a refusal ends the preparation of
    /// effects and the later batches of a value query.
    pub const fn spent(self) -> bool {
        matches!(self.kind(), crate::cfg::QuotaKind::Cumulative)
    }

    /// Whether what is asked together shares the quota, so asking for less leaves more of it to
    /// each. The others count again for each flow.
    pub const fn is_shared(self) -> bool {
        matches!(self, Self::BatchFlows)
            || !matches!(self.kind(), crate::cfg::QuotaKind::PerOperation)
    }
}

/// Whether an instruction starts at an address.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DecodedAt {
    /// A reliable flow has an instruction that starts at the address, and no
    /// candidate flow disagrees.
    Start { len: u8, via: Via },
    /// The address lies inside an instruction of a reliable flow, and no
    /// candidate flow disagrees.
    Inside { start: Va, len: u8, via: Via },
    /// The address lies in table data recognized by a reliable flow, and no
    /// candidate flow disagrees. It is data for that flow only, not a proof
    /// like `Place::KnownData`.
    Data {
        start: Va,
        len: u32,
        kind: DataKind,
        via: Via,
    },
    /// No candidate flow covers the address, every one is reliable and
    /// exhaustive, and in none of them the address lies after a call that
    /// does not return, at an unreached finally continuation or in the stub of
    /// a recognized frame. No index start of the section within the span was
    /// left out of the candidates. `via` is the nearest candidate. It is an answer about the examined flows only. It
    /// does not prove that the address is data, that a function whose start
    /// is not a candidate does not hold it, or that the address is dead.
    Absent { via: Via },
    /// No candidate flow covers the address, and the candidates do not
    /// allow `Absent`. `candidates` is the number of starts examined, zero
    /// when no start precedes the address within the span of its section.
    NotRecovered { candidates: u8 },
    /// Only flows that are not reliable cover the address, and they agree.
    Insufficient(Observation),
    /// Two candidate flows disagree about the instruction at the address, or
    /// one holds it as table data and another as an instruction.
    Conflict {
        first: Observation,
        second: Observation,
    },
    /// A quota stopped the work for the address.
    Budget(Exhaustion),
    /// The address is not file-backed code and builds no flow.
    NotCode(Place),
}

/// The function that holds an address.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Owner {
    /// A reliable flow covers the address with an instruction or with table
    /// data it recognized. Among reliable covering flows, the strongest
    /// evidence wins before distance, so a weak start never beats a stronger
    /// one that covers the address. Within the winning strength, the nearest
    /// start wins when all agree.
    Verified { via: Via },
    /// Two reliable flows of the winning strength cover the address and
    /// disagree about its instruction or about whether it is table data.
    Ambiguous {
        first: Observation,
        second: Observation,
    },
    /// Only flows that are not reliable cover the address. The nearest one is
    /// given.
    Insufficient(Observation),
    /// No candidate flow covers the address, even when every candidate is
    /// exhaustive. `nearest` is the nearest candidate start, not checked to
    /// reach the address.
    NotRecovered { nearest: Option<FunctionStart> },
    /// A quota stopped the work for the address.
    Budget(Exhaustion),
    /// The address is not file-backed code and builds no flow.
    NotCode(Place),
}

/// Typed description of an address, with its place, its owner and the
/// surrounding exports.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Description<'a> {
    pub place: Place,
    pub owner: Owner,
    pub exports: ExportNeighbors<'a>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Reliability {
    Reliable,
    Unreliable,
}

/// What the second examination of an address found.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Again<S> {
    /// It adds an owner to the claim of the first one
    /// ([`AddressClaim::adds_an_owner`]).
    Owner(AddressClaim<S>),
    /// It adds none, and had nothing left to look at or nothing to find.
    /// `extendable` when some flow that it read refused a table for its bound,
    /// `limit` is the first one that no budget changes that cut one short and `cut` is
    /// [`AddressClaim::cut`].
    Nothing {
        extendable: bool,
        limit: Option<Exhaustion>,
        cut: Option<Exhaustion>,
    },
    /// A quota kept it from being made whole, so an owner may be hidden.
    Cut(Exhaustion),
}

/// What the second examination of an address says besides its owner.
enum Told {
    Cut(Exhaustion),
    /// It gives no owner. Whether some flow that it read refused a table for its
    /// bound, the first limit that cut one short ([`Seen::limit`]) and
    /// [`AddressClaim::cut`].
    Nothing(bool, Option<Exhaustion>, Option<Exhaustion>),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Fact {
    Pending,
    Covered(Coverage),
    NotCovered,
    /// Not covered, in code the flow knows of but does not explore, the gap
    /// after a call that does not return or an unreached finally
    /// continuation.
    Unreached,
    /// Not covered, in the stub of a frame that the flow recognized, which
    /// starts at the RVA `handler` and which only the RTL enters. At the stub
    /// start, `start` is the instruction decoded there.
    Stub {
        handler: u32,
        start: StubStart,
    },
    Exhausted(CfgResource),
}

#[derive(Clone, Copy, Debug)]
struct Seen {
    start: FunctionStart,
    via: Option<Via>,
    reliability: Reliability,
    /// Reason of the first reference of the flow that leaves a path open,
    /// for the claims.
    open: Option<UnresolvedReason>,
    /// The flow refused a table for its bound, and no quota weakened it, so
    /// its extension may bound the table.
    extendable: bool,
    /// The refused extension of the flow holds the jump at the address.
    contested: bool,
    /// The refused extension bounded the jump at the address.
    bounded: bool,
    /// The limit that ended the search for the bound of the jump at the address.
    of_the_jump: Option<CfgResource>,
    /// It, or the first limit that no budget changes that cut the flow short or
    /// refused its extension, when what is past that one could change what the
    /// flow says of the address ([`Seen::may_change`]).
    limit: Option<CfgResource>,
    /// [`Flow::first_limit`].
    cut: Option<CfgResource>,
    /// Something in the code leaves a path of the flow open whatever the limits are.
    besides: bool,
    fact: Fact,
    /// The operand field that starts at the address inside the instruction
    /// that holds it, for the claims of operand sites.
    operand: Option<Encoded>,
}

impl Seen {
    /// Whether what the flow does not follow could change what it says of the
    /// address. More ways into a jump only take a bound from it, so one that the
    /// flow holds without a bound stays without it.
    fn may_change(&self) -> bool {
        let held = matches!(self.fact, Fact::Covered(Coverage::Start { .. }));
        self.bounded || !(self.contested || held)
    }
}

fn unseen() -> Seen {
    Seen {
        start: FunctionStart {
            va: Va(0),
            evidence: StartEvidence::empty(),
            boundary: false,
        },
        via: None,
        reliability: Reliability::Unreliable,
        open: None,
        extendable: false,
        contested: false,
        bounded: false,
        of_the_jump: None,
        limit: None,
        cut: None,
        besides: false,
        fact: Fact::Pending,
        operand: None,
    }
}

/// What a batch learned about one distinct address.
#[derive(Clone, Copy, Debug)]
struct Planned {
    va: Va,
    place: Place,
    refused: Option<Exhaustion>,
    count: u8,
    /// Another index start of the section lies within the span before the
    /// candidates, so the window left a possible owner out.
    cut: bool,
    seen: [Seen; MAX_CANDIDATES],
}

impl Planned {
    fn new(va: Va) -> Self {
        Self {
            va,
            place: Place::OutsideImage,
            refused: None,
            count: 0,
            cut: false,
            seen: [unseen(); MAX_CANDIDATES],
        }
    }

    /// Whether a candidate holds the address, or was stopped before it could
    /// tell.
    fn taken(&self) -> bool {
        self.seen().iter().any(|seen| {
            matches!(
                seen.fact,
                Fact::Covered(_) | Fact::Stub { .. } | Fact::Exhausted(_)
            )
        })
    }

    /// The quota that stopped or weakened a flow of a candidate, `stopped`
    /// being the one that ended the observation before some flows were seen.
    fn quota_cut(&self, stopped: Option<CfgResource>) -> Option<Exhaustion> {
        let waiting = || Exhaustion::Cfg(stopped.unwrap_or(CfgResource::ParentWork));
        self.seen().iter().find_map(|seen| {
            let Some(via) = seen.via else {
                return Some(waiting());
            };
            claim::budget_cause(via.status, via.overlap_resolution).or(match seen.fact {
                Fact::Pending => Some(waiting()),
                Fact::Exhausted(resource)
                | Fact::Stub {
                    start: StubStart::Undecoded(resource),
                    ..
                } => Some(Exhaustion::Cfg(resource)),
                _ => None,
            })
        })
    }

    /// Whether the second examination of the address, `self`, is an answer.
    /// One of its flows holds the address, and no quota stopped or weakened
    /// any of them.
    fn answers_for_itself(&self) -> bool {
        let mut holds = false;
        for seen in self.seen() {
            let Some(via) = seen.via else { return false };
            if claim::budget_cause(via.status, via.overlap_resolution).is_some() {
                return false;
            }
            match seen.fact {
                Fact::Pending
                | Fact::Exhausted(_)
                | Fact::Stub {
                    start: StubStart::Undecoded(_),
                    ..
                } => return false,
                Fact::Covered(_) | Fact::Stub { .. } => holds = true,
                Fact::NotCovered | Fact::Unreached => {}
            }
        }
        holds
    }

    fn seen(&self) -> &[Seen] {
        &self.seen[..usize::from(self.count)]
    }

    fn examined(&self) -> Examined<'_> {
        Examined {
            va: self.va,
            place: self.place,
            refused: self.refused,
            cut: self.cut,
            limit: None,
            seen: self.seen(),
        }
    }
}

/// The first examination of each distinct address of a batch, the second one
/// of those it answered, and the planned entry of each address asked.
type Observed = (Vec<Planned>, Vec<Planned>, Vec<u32>);

/// What the decisions read about one address, the candidates nearest first.
#[derive(Clone, Copy)]
struct Examined<'p> {
    va: Va,
    place: Place,
    refused: Option<Exhaustion>,
    cut: bool,
    /// The farthest candidate of the examination that left starts out, when
    /// it is not the farthest of `seen`.
    limit: Option<Va>,
    seen: &'p [Seen],
}

/// The candidates of both examinations of one address, nearest first. Each
/// list is in that order and no start is in both.
fn joined<'p>(
    first: &Planned,
    second: &Planned,
    room: &'p mut [Seen; 2 * MAX_CANDIDATES],
) -> Examined<'p> {
    let (mut one, mut other) = (first.seen(), second.seen());
    let mut count = 0;
    loop {
        let from = match (one.first(), other.first()) {
            (Some(a), Some(b)) if a.start.va > b.start.va => &mut one,
            (Some(_), None) => &mut one,
            (_, Some(_)) => &mut other,
            (None, None) => break,
        };
        room[count] = from[0];
        *from = &from[1..];
        count += 1;
    }
    Examined {
        // The second examination takes the nearest starts that the first one
        // left out, so every start from its farthest one was examined.
        cut: second.cut,
        limit: second.seen().last().map(|seen| seen.start.va),
        seen: &room[..count],
        ..first.examined()
    }
}

/// One candidate of one address, grouped by start position.
#[derive(Clone, Copy)]
struct Member {
    position: u32,
    planned: u32,
    slot: u8,
}

pub struct Locator<'a> {
    image: &'a PeView<'a>,
    imports: &'a ImportTable<'a>,
    classes: &'a ClassIndex,
    index: &'a CodeIndex<'a>,
    tables: Cow<'a, LocatorTables>,
    /// The options of its flows, `FlowOptions::LOCATE` or `EXTENDED`.
    profile: FlowOptions,
}

/// What a [`Locator`] derives once from the exports of an image. A session
/// that keeps it builds a `Locator` again with [`Locator::from_tables`]
/// without deriving it twice.
#[derive(Clone, Debug)]
pub struct LocatorTables {
    image_id: crate::ImageId,
    /// Positions in `CodeIndex::exports` of the exports that may name code.
    neighbors: Vec<u32>,
    /// Addresses whose exports are all classified as data, ascending.
    data_exports: Vec<Va>,
}

impl LocatorTables {
    /// Derives the list of exports used by `exports_around` and the
    /// addresses whose exports are all data, charged to `budget`. The indexes
    /// must all come from `image`, otherwise `Error::Malformed("image
    /// identity mismatch")`.
    pub fn build(
        image: &PeView<'_>,
        exports: &ExportTable<'_>,
        imports: &ImportTable<'_>,
        classes: &ClassIndex,
        index: &CodeIndex<'_>,
        budget: &mut Budget,
    ) -> Result<Self> {
        let id = image.id();
        if exports.image_id() != id
            || imports.image_id() != id
            || classes.image_id() != id
            || index.image_id() != id
        {
            return Err(Error::Malformed("image identity mismatch"));
        }
        let all = index.exports();
        budget.work(all.len() as u64)?;
        let mut neighbors = Vec::new();
        for (position, export) in all.iter().enumerate() {
            if export.kind != ExportKind::Data && image.code_class(export.va) != CodeClass::Outside
            {
                let position = u32::try_from(position).map_err(|_| Error::Limit("exports"))?;
                budget.push(&mut neighbors, position)?;
            }
        }
        // Exports are ordered by address, so the aliases of one address are
        // adjacent.
        let mut data_exports = Vec::new();
        for group in all.chunk_by(|first, second| first.va == second.va) {
            if group.iter().all(|export| export.kind == ExportKind::Data) {
                budget.push(&mut data_exports, group[0].va)?;
            }
        }
        Ok(Self {
            image_id: id,
            neighbors,
            data_exports,
        })
    }
}

impl<'a> Locator<'a> {
    /// Groups the indexes of one image. They must all come from `image`,
    /// otherwise `Error::Malformed("image identity mismatch")`. The list of
    /// exports used by `exports_around` and the addresses whose exports are
    /// all data are derived once and charged to `budget`.
    pub fn new(
        image: &'a PeView<'a>,
        exports: &ExportTable<'a>,
        imports: &'a ImportTable<'a>,
        classes: &'a ClassIndex,
        index: &'a CodeIndex<'a>,
        budget: &mut Budget,
    ) -> Result<Self> {
        let tables = LocatorTables::build(image, exports, imports, classes, index, budget)?;
        Ok(Self {
            image,
            imports,
            classes,
            index,
            tables: Cow::Owned(tables),
            profile: FlowOptions::LOCATE,
        })
    }

    /// Groups the indexes of one image with tables already derived for it,
    /// without work. Fails with `Error::Malformed("image identity mismatch")`
    /// when any of them comes from another image.
    pub fn from_tables(
        image: &'a PeView<'a>,
        imports: &'a ImportTable<'a>,
        classes: &'a ClassIndex,
        index: &'a CodeIndex<'a>,
        tables: &'a LocatorTables,
    ) -> Result<Self> {
        let id = image.id();
        if imports.image_id() != id
            || classes.image_id() != id
            || index.image_id() != id
            || tables.image_id != id
        {
            return Err(Error::Malformed("image identity mismatch"));
        }
        Ok(Self {
            image,
            imports,
            classes,
            index,
            tables: Cow::Borrowed(tables),
            profile: FlowOptions::LOCATE,
        })
    }

    /// The same Locator over the flows of `profile`.
    pub(crate) fn with_profile(self, profile: FlowOptions) -> Self {
        Self { profile, ..self }
    }

    pub fn image_id(&self) -> crate::ImageId {
        self.image.id()
    }

    /// Classifies an address with a few binary searches and no flow.
    pub fn place(&self, va: Va) -> Place {
        let Some(rva) = self.image.va_to_rva(va) else {
            return Place::OutsideImage;
        };
        if rva.0 < self.image.headers_size() {
            return Place::Headers;
        }
        let sections = self.image.sections();
        let Some(section) = self.image.section_at(rva) else {
            return Place::Unmapped;
        };
        let index = sections
            .partition_point(|candidate| candidate.rva <= rva)
            .saturating_sub(1);
        let name = section.name;
        let backed = match self.image.code_class(va) {
            CodeClass::Code => true,
            CodeClass::Unbacked => false,
            CodeClass::Outside => {
                return Place::Data {
                    section: index,
                    name,
                };
            }
        };
        match self.data_evidence(va, rva) {
            Some(evidence) => Place::KnownData {
                section: index,
                name,
                evidence,
            },
            None => Place::Code {
                section: index,
                name,
                backed,
            },
        }
    }

    /// Data proof for an address of the executable extent. Any code evidence
    /// at the address (an index start or an export not classified as data)
    /// conflicts with it, and the address stays code for the flows to
    /// answer.
    fn data_evidence(&self, va: Va, rva: Rva) -> Option<DataEvidence> {
        // A call or a jump in the raw bytes does not outweigh what names the
        // address data.
        if self
            .index
            .start(va)
            .is_some_and(|start| !start.needs_its_caller())
        {
            return None;
        }
        if !self.exports_at(va).is_empty() {
            // Any export not classified as data keeps the address out of
            // `data_exports` and conflicts with the proof.
            return self
                .tables
                .data_exports
                .binary_search(&va)
                .is_ok()
                .then_some(DataEvidence::DataExport);
        }
        if self.classes.class(va).is_some() {
            return Some(DataEvidence::Vmt);
        }
        match self.imports.slot_at(rva) {
            ImportSlot::NotImport => None,
            ImportSlot::Unambiguous(..) | ImportSlot::Ambiguous => Some(DataEvidence::ImportSlot),
        }
    }

    /// Nearest exports around `va` that may name code.
    pub fn exports_around(&self, va: Va) -> ExportNeighbors<'a> {
        let exports = self.index.exports();
        let neighbors = &self.tables.neighbors;
        let split = neighbors.partition_point(|&position| exports[position as usize].va <= va);
        ExportNeighbors {
            prev: split
                .checked_sub(1)
                .map(|at| exports[neighbors[at] as usize]),
            next: neighbors
                .get(split)
                .map(|&position| exports[position as usize]),
        }
    }

    /// Visits every symbol that sits exactly at `va`, which covers exports
    /// of any kind, the index start, a VMT, the import slot that holds the
    /// address and an import thunk read at the address.
    pub fn symbols_at(
        &self,
        va: Va,
        budget: &mut Budget,
        mut visit: impl FnMut(Symbol<'a>),
    ) -> Result<()> {
        budget.work(PLAN_WORK)?;
        for export in self.exports_at(va) {
            budget.work(1)?;
            visit(Symbol::Export(*export));
        }
        if let Some(start) = self.index.start(va) {
            visit(Symbol::Start(*start));
        }
        if let Some(class) = self.classes.class(va) {
            visit(Symbol::Vmt(class));
        }
        if let Some(rva) = self.image.va_to_rva(va) {
            match self.imports.slot_at(rva) {
                ImportSlot::NotImport => {}
                ImportSlot::Unambiguous(module, import) => {
                    if let Some(slot) = self.image.rva_to_va(import.slot) {
                        visit(Symbol::ImportSlot {
                            slot,
                            module,
                            target: import.target,
                        });
                    }
                }
                ImportSlot::Ambiguous => visit(Symbol::AmbiguousImportSlot),
            }
        }
        if let Some(thunk) = self.import_thunk(va, budget)? {
            visit(thunk);
        }
        Ok(())
    }

    /// Name of a call or jump target. The first export at the address, of
    /// any kind, wins over an import thunk at the address.
    pub fn call_target_name(&self, target: Va, budget: &mut Budget) -> Result<Option<Symbol<'a>>> {
        budget.work(PLAN_WORK)?;
        if let Some(export) = self.exports_at(target).first() {
            return Ok(Some(Symbol::Export(*export)));
        }
        self.import_thunk(target, budget)
    }

    fn exports_at(&self, va: Va) -> &'a [ExportFunction<'a>] {
        let exports = self.index.exports();
        let first = exports.partition_point(|export| export.va < va);
        let last = exports.partition_point(|export| export.va <= va);
        &exports[first..last]
    }

    /// `FF 25 imm32` at `va` whose absolute slot is an unambiguous import.
    fn import_thunk(&self, va: Va, budget: &mut Budget) -> Result<Option<Symbol<'a>>> {
        if self.image.code_class(va) != CodeClass::Code {
            return Ok(None);
        }
        let Some(rva) = self.image.va_to_rva(va) else {
            return Ok(None);
        };
        let bytes = match self.image.read(rva, THUNK_BYTES, budget) {
            Ok(bytes) => bytes,
            // The file does not have the six bytes.
            Err(Error::Malformed(_)) => return Ok(None),
            Err(refusal) => return Err(refusal),
        };
        if bytes[..2] != [0xff, 0x25] {
            return Ok(None);
        }
        let slot = Va(u64::from(u32::from_le_bytes([
            bytes[2], bytes[3], bytes[4], bytes[5],
        ])));
        let Some(slot_rva) = self.image.va_to_rva(slot) else {
            return Ok(None);
        };
        Ok(self
            .imports
            .by_slot(slot_rva)
            .map(|(module, import)| Symbol::ImportThunk {
                slot,
                module,
                target: import.target,
            }))
    }

    /// Whether an instruction starts at `va`. Equivalent to a batch of one
    /// address.
    pub fn decoded_at(
        &self,
        cache: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        va: Va,
    ) -> std::result::Result<DecodedAt, CfgError> {
        self.decoded_at_many(cache, budget, &[va])?
            .pop()
            .ok_or(CfgError::Internal("missing answer"))
    }

    /// Answers `decoded_at` for every address of `vas`, in the same order.
    /// Each answer equals the answer of a query of that address alone, except
    /// that a quota may stop the work at a different point and turn other
    /// addresses into `Budget`. Each distinct candidate flow is fetched once
    /// and each block is decoded once per flow for all the addresses it
    /// covers.
    ///
    /// The answers belong to the caller. Their memory and the placement of
    /// every address are charged to the parent budget before any other work,
    /// and when they do not fit the batch fails with
    /// `CfgError::Exhausted(ParentMemory)` or `Exhausted(ParentWork)` without
    /// answering. Past that point quotas never fail the batch. When its
    /// working memory or its sorting work does not fit, every code address is
    /// answered `Budget` and every other address `NotCode`.
    pub fn decoded_at_many(
        &self,
        cache: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        vas: &[Va],
    ) -> std::result::Result<Vec<DecodedAt>, CfgError> {
        let decide = |examined: &Examined<'_>, _: &Va| decide(examined);
        self.answer_many(
            cache,
            budget,
            vas,
            |&va| va,
            |examined, va| self.only_adds(examined, va),
            decide,
            |place, resource| {
                if place.is_backed_code() {
                    DecodedAt::Budget(Exhaustion::Cfg(resource))
                } else {
                    DecodedAt::NotCode(place)
                }
            },
        )
    }

    /// The function that holds `va`. Equivalent to a batch of one address.
    pub fn owner_of(
        &self,
        cache: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        va: Va,
    ) -> std::result::Result<Owner, CfgError> {
        self.owner_of_many(cache, budget, &[va])?
            .pop()
            .ok_or(CfgError::Internal("missing answer"))
    }

    /// Answers `owner_of` for every address of `vas`, in the same order, with
    /// the batch behavior of `decoded_at_many`.
    pub fn owner_of_many(
        &self,
        cache: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        vas: &[Va],
    ) -> std::result::Result<Vec<Owner>, CfgError> {
        let decide = |examined: &Examined<'_>, _: &Va| decide_owner(examined);
        self.answer_many(
            cache,
            budget,
            vas,
            |&va| va,
            |examined, va| self.only_adds(examined, va),
            decide,
            |place, resource| {
                if place.is_backed_code() {
                    Owner::Budget(Exhaustion::Cfg(resource))
                } else {
                    Owner::NotCode(place)
                }
            },
        )
    }

    /// The claims that a command may present about each address of `vas`,
    /// a site where an instruction must start and whose branch target, if
    /// any, is unknown, on both axes, in the same order, with the batch
    /// behavior of `decoded_at_many`. Each one applies the policy of
    /// [`crate::claim`] to what every candidate examined for the address
    /// says about it. At the start of an exception stub that a candidate
    /// recognized, the first instruction of the stub is decoded too, under
    /// the re-decode quota, and without a target to check it confirms
    /// nothing.
    pub fn claims_many(
        &self,
        cache: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        vas: &[Va],
    ) -> std::result::Result<Vec<AddressClaim>, CfgError> {
        self.claims_of(cache, budget, vas)
    }

    /// Like `claims_many`, for sites where a branch scan read a direct branch
    /// to `target`. A stub start confirms the site only when the branch
    /// decoded there goes to that target.
    pub fn branch_claims_many(
        &self,
        cache: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        sites: &[BranchSite],
    ) -> std::result::Result<Vec<AddressClaim>, CfgError> {
        self.claims_of(cache, budget, sites)
    }

    /// Like `claims_many`, for the operand sites of references to data, each
    /// with the target that its bytes encode. The operand axis confirms the
    /// instruction that holds the site and the field that encodes the target.
    pub fn operand_claims_many(
        &self,
        cache: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        sites: &[OperandSite],
    ) -> std::result::Result<Vec<AddressClaim<OperandClaim>>, CfgError> {
        self.claims_of(cache, budget, sites)
    }

    /// The claim of a query from what the candidates of its address say.
    fn decision<Q: ClaimQuery>(
        &self,
    ) -> impl Fn(&Examined<'_>, &Q) -> AddressClaim<Q::Site> + use<Q> {
        let base = self.image.image_base().0;
        let relocated = self.classes.relocation_state() != TableState::Absent;
        move |examined, query| {
            with_evidence(examined, base, relocated, |evidence| query.decide(evidence))
        }
    }

    fn claims_of<Q: ClaimQuery>(
        &self,
        cache: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        queries: &[Q],
    ) -> std::result::Result<Vec<AddressClaim<Q::Site>>, CfgError> {
        self.answer_many(
            cache,
            budget,
            queries,
            Q::va,
            |examined, query| self.only_adds(examined, query),
            self.decision(),
            refused_claim,
        )
    }

    /// The claims of `queries` into `answers`, a buffer that the caller
    /// owns, already paid for and keeps empty with room for every query
    /// (`answer_into`), so that a session asking many batches pays for one
    /// buffer. Only the first examination of each address is made, so that a
    /// session asks `claims_again` after all the work that comes from it.
    pub(crate) fn claims_into<Q: ClaimQuery>(
        &self,
        cache: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        queries: &[Q],
        answers: &mut Vec<AddressClaim<Q::Site>>,
    ) -> std::result::Result<(), CfgError> {
        self.answer_into(
            cache,
            budget,
            queries,
            Q::va,
            self.decision(),
            refused_claim,
            answers,
        )
    }

    /// The second examination of `queries`, distinct and in ascending order
    /// of address, whose first one, made by `claims_into`, gave no owner.
    /// `answers`, empty and with room for every query, takes what it found of
    /// each one ([`Again`]).
    pub(crate) fn claims_again<Q: ClaimQuery>(
        &self,
        cache: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        queries: &[Q],
        answers: &mut Vec<Again<Q::Site>>,
    ) -> std::result::Result<(), CfgError> {
        if !answers.is_empty() || answers.capacity() < queries.len() {
            return Err(CfgError::Internal("the answer buffer is too small"));
        }
        budget
            .parent_mut()
            .work(BatchCharges::of::<Q>(queries.len()).place_work)
            .map_err(|_| CfgError::Exhausted(CfgResource::ParentWork))?;
        let mut bytes = BatchCharges::distinct_bytes(queries.len());
        budget.reserve_temp(bytes)?;
        let result = self.observe_again(cache, budget, queries, answers, &mut bytes);
        budget.release_temp(bytes, FaultSite::LocatorBatch);
        result
    }

    /// The work of `claims_again` once its planning was reserved. The first
    /// candidates are observed again only for the addresses that a start left
    /// out holds, since only their claims can change.
    fn observe_again<Q: ClaimQuery>(
        &self,
        cache: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        queries: &[Q],
        answers: &mut Vec<Again<Q::Site>>,
        reserved: &mut u64,
    ) -> std::result::Result<(), CfgError> {
        let mut firsts: Vec<Planned> = Vec::with_capacity(queries.len());
        for query in queries {
            let mut item = Planned::new(query.va());
            item.place = self.place(item.va);
            firsts.push(item);
        }
        let mut members: Vec<Member> = Vec::with_capacity(queries.len() * MAX_CANDIDATES);
        let mut offsets: Vec<u32> = Vec::with_capacity(queries.len());
        answers.extend(queries.iter().map(|_| Again::Nothing {
            extendable: false,
            limit: None,
            cut: None,
        }));
        let again = self.second_examination(
            cache,
            budget,
            &firsts,
            &mut members,
            &mut offsets,
            reserved,
            &mut |at, told| {
                answers[at] = match told {
                    Told::Cut(cause) => Again::Cut(cause),
                    Told::Nothing(extendable, limit, cut) => Again::Nothing {
                        extendable,
                        limit,
                        cut,
                    },
                };
            },
        )?;
        members.clear();
        for (number, item) in firsts.iter_mut().enumerate() {
            let Place::Code { section, .. } = item.place else {
                continue;
            };
            if again
                .binary_search_by_key(&item.va, |other| other.va)
                .is_ok()
            {
                let (positions, count, cut) = self.candidates(item.va, section);
                let positions = &positions[..usize::from(count)];
                self.assign(item, number, positions, cut, &mut members);
            }
        }
        let stopped =
            match self.observe_members(cache, budget, &mut firsts, &mut members, &mut offsets) {
                Ok(()) => None,
                Err(CfgError::Exhausted(resource)) => Some(resource),
                Err(error) => return Err(error),
            };
        let decide = self.decision::<Q>();
        for ((query, first), answer) in queries.iter().zip(&firsts).zip(answers) {
            let Ok(at) = again.binary_search_by_key(&first.va, |other| other.va) else {
                continue;
            };
            if let Some(cause) = first.quota_cut(stopped) {
                *answer = Again::Cut(cause);
                continue;
            }
            let mut room = [unseen(); 2 * MAX_CANDIDATES];
            let both = joined(first, &again[at], &mut room);
            let claim = decide(&both, query);
            if self.only_adds(&both, query) {
                *answer = Again::Owner(claim);
            } else if let Some(cause) = claim.refusal.or(claim.weakened) {
                *answer = Again::Cut(cause);
            }
        }
        Ok(())
    }

    /// The place, owner and surrounding exports of `va`.
    pub fn describe(
        &self,
        cache: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        va: Va,
    ) -> std::result::Result<Description<'a>, CfgError> {
        let owner = self.owner_of(cache, budget, va)?;
        Ok(Description {
            place: self.place(va),
            owner,
            exports: self.exports_around(va),
        })
    }

    /// Candidate start positions of a code address, nearest first.
    /// The nearest index starts at or before `va` in its section and within
    /// the span, and whether a farther one that qualifies was left out. The
    /// starts that need their caller are passed over.
    fn candidates(&self, va: Va, section: usize) -> ([u32; MAX_CANDIDATES], u8, bool) {
        let starts = self.index.starts();
        let end = starts.partition_point(|start| start.va <= va);
        let mut positions = [0u32; MAX_CANDIDATES];
        let mut count = 0u8;
        let fits = |position: usize| self.reaches(position, va, section);
        let mut near = self.index.bounded_before(end);
        for position in near.by_ref().take(MAX_CANDIDATES) {
            if !fits(position) {
                break;
            }
            positions[usize::from(count)] = position as u32;
            count += 1;
        }
        let cut = usize::from(count) == MAX_CANDIDATES && near.next().is_some_and(fits);
        (positions, count, cut)
    }

    /// The nearest index starts of any kind that `first`, the positions of the
    /// candidates of the first examination, left out, and whether another one
    /// remains.
    fn left_out(&self, va: Va, section: usize, first: &[u32]) -> ([u32; MAX_CANDIDATES], u8, bool) {
        let starts = self.index.starts();
        let end = starts.partition_point(|start| start.va <= va);
        let mut positions = [0u32; MAX_CANDIDATES];
        let mut count = 0u8;
        let others = (0..end)
            .rev()
            .take_while(|&position| self.reaches(position, va, section))
            .filter(|&position| first.iter().all(|&taken| taken as usize != position));
        for position in others {
            if usize::from(count) == MAX_CANDIDATES {
                return (positions, count, true);
            }
            positions[usize::from(count)] = position as u32;
            count += 1;
        }
        (positions, count, false)
    }

    /// Whether the two examinations of an address, joined in `examined`, only
    /// add an owner to what the first one answers about `query`
    /// ([`AddressClaim::adds_an_owner`]). A start that needs its caller and
    /// holds the address is never passed over, so it has to be that owner.
    fn only_adds<Q: ClaimQuery>(&self, examined: &Examined<'_>, query: &Q) -> bool {
        let claim = self.decision::<Q>()(examined, query);
        let owner = match claim.owner {
            OwnerClaim::Exclusive { start, .. }
            | OwnerClaim::Reached { start, .. }
            | OwnerClaim::Probable { start, .. } => Some(start),
            _ => None,
        };
        claim.adds_an_owner()
            && !examined.seen.iter().any(|seen| {
                seen.start.needs_its_caller()
                    && matches!(seen.fact, Fact::Covered(_) | Fact::Stub { .. })
                    && owner != Some(seen.start.va)
            })
    }

    /// Whether a second examination of `va` has starts to look at, when no
    /// candidate of the first one holds it.
    pub(crate) fn has_left_out(&self, va: Va) -> bool {
        self.second_candidates(va).1 > 0
    }

    /// Whether the starts before `va` in its section are all out of the span.
    pub(crate) fn past_every_span(&self, va: Va) -> bool {
        let Place::Code { section, .. } = self.place(va) else {
            return false;
        };
        let section = self.image.sections().get(section);
        let first = section.and_then(|section| self.image.rva_to_va(section.rva));
        self.index.previous_start(va).is_some_and(|start| {
            first.is_some_and(|first| start.va >= first)
                && va.0 - start.va.0 >= u64::from(FlowOptions::LOCATE.max_span)
        })
    }

    /// Whether only a call or a jump gives one of those starts.
    pub(crate) fn leaves_a_called_start(&self, va: Va) -> bool {
        let (positions, count) = self.second_candidates(va);
        positions[..usize::from(count)]
            .iter()
            .any(|&position| self.index.starts()[position as usize].needs_its_caller())
    }

    /// The starts that only a second examination of `va` looks at.
    fn second_candidates(&self, va: Va) -> ([u32; MAX_CANDIDATES], u8) {
        let place = self.place(va);
        let Place::Code { section, .. } = place else {
            return ([0; MAX_CANDIDATES], 0);
        };
        if !place.is_backed_code() {
            return ([0; MAX_CANDIDATES], 0);
        }
        let (positions, count, _) = self.candidates(va, section);
        let first = &positions[..usize::from(count)];
        let (others, found, _) = self.left_out(va, section, first);
        (others, found)
    }

    /// Whether the start at `position` lies in the section of `va` and within
    /// the span before it.
    fn reaches(&self, position: usize, va: Va, section: usize) -> bool {
        let start = self.index.starts()[position].va;
        let section_start = self
            .image
            .sections()
            .get(section)
            .and_then(|section| self.image.rva_to_va(section.rva))
            .unwrap_or(va);
        start >= section_start && va.0 - start.0 < u64::from(FlowOptions::LOCATE.max_span)
    }

    /// Charges the answers to the parent, reserves the working memory of the
    /// batch, observes every address and answers each one while the
    /// reservations hold. Memory per requested address covers only its order
    /// and slot. Planning memory is reserved per distinct address, so a batch
    /// of repeated addresses plans each one once. Every working buffer is
    /// dropped before the reservation is released. When the reservation or
    /// the sorting work does not fit, each address is answered from its place
    /// alone, with the placement work already paid.
    #[allow(clippy::too_many_arguments)]
    fn answer_many<K, T>(
        &self,
        cache: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        keys: &[K],
        address: impl Fn(&K) -> Va,
        adds: impl Fn(&Examined<'_>, &K) -> bool,
        decide: impl Fn(&Examined<'_>, &K) -> T,
        refused: impl Fn(Place, CfgResource) -> T,
    ) -> std::result::Result<Vec<T>, CfgError> {
        let charges = BatchCharges::of::<T>(keys.len());
        let parent = budget.parent_mut();
        parent
            .work(charges.place_work)
            .map_err(|_| CfgError::Exhausted(CfgResource::ParentWork))?;
        parent
            .reserve(charges.answer_bytes)
            .map_err(|_| CfgError::Exhausted(CfgResource::ParentMemory))?;
        #[cfg(test)]
        crate::test_alloc::charge(charges.answer_bytes as i64);
        let mut answers = Vec::new();
        answers
            .try_reserve_exact(keys.len())
            .map_err(|_| CfgError::Internal("location answers could not be allocated"))?;
        // `try_reserve_exact` may give more capacity than asked, which is
        // charged before any answer is written, or released.
        let capacity = (answers.capacity() as u64).saturating_mul(size_of::<T>() as u64);
        if capacity > charges.answer_bytes {
            if budget
                .parent_mut()
                .reserve(capacity - charges.answer_bytes)
                .is_err()
            {
                return Err(CfgError::Exhausted(CfgResource::ParentMemory));
            }
            #[cfg(test)]
            crate::test_alloc::charge((capacity - charges.answer_bytes) as i64);
        }
        self.fill(
            cache,
            budget,
            keys,
            address,
            Some(adds),
            decide,
            refused,
            &mut answers,
        )?;
        Ok(answers)
    }

    /// Answers into `answers`, which the caller owns and already paid for,
    /// with the batch behavior of `answer_many` and the placement work
    /// charged the same way, from the first examination alone. It must be empty with room for every key, so
    /// it is never reallocated. A caller that asks many batches reuses one
    /// buffer instead of paying for the answers of every batch.
    #[allow(clippy::too_many_arguments)]
    fn answer_into<K, T>(
        &self,
        cache: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        keys: &[K],
        address: impl Fn(&K) -> Va,
        decide: impl Fn(&Examined<'_>, &K) -> T,
        refused: impl Fn(Place, CfgResource) -> T,
        answers: &mut Vec<T>,
    ) -> std::result::Result<(), CfgError> {
        if !answers.is_empty() || answers.capacity() < keys.len() {
            return Err(CfgError::Internal("the answer buffer is too small"));
        }
        let charges = BatchCharges::of::<T>(keys.len());
        budget
            .parent_mut()
            .work(charges.place_work)
            .map_err(|_| CfgError::Exhausted(CfgResource::ParentWork))?;
        let first_only = None::<fn(&Examined<'_>, &K) -> bool>;
        self.fill(
            cache, budget, keys, address, first_only, decide, refused, answers,
        )
    }

    /// Observes every key and writes its answer, the part of a batch after
    /// the answers were paid for. With `adds`, the addresses that no candidate
    /// holds are examined again, and the second examination counts for a key
    /// when `adds` accepts it.
    #[allow(clippy::too_many_arguments)]
    fn fill<K, T>(
        &self,
        cache: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        keys: &[K],
        address: impl Fn(&K) -> Va,
        adds: Option<impl Fn(&Examined<'_>, &K) -> bool>,
        decide: impl Fn(&Examined<'_>, &K) -> T,
        refused: impl Fn(Place, CfgResource) -> T,
        answers: &mut Vec<T>,
    ) -> std::result::Result<(), CfgError> {
        let charges = BatchCharges::of::<T>(keys.len());
        let refuse = |answers: &mut Vec<T>, resource| {
            answers.clear();
            answers.extend(
                keys.iter()
                    .map(|key| refused(self.place(address(key)), resource)),
            );
        };
        if let Err(stop) = budget.reserve_temp(charges.working_bytes) {
            refuse(answers, stop.resource());
            return Ok(());
        }
        let mut distinct_bytes = 0;
        let result = self
            .observe_reserved(
                cache,
                budget,
                keys.len(),
                |at| address(&keys[at]),
                &mut distinct_bytes,
                adds.is_some(),
            )
            .map(|(planned, more, slots)| {
                answers.extend(slots.iter().zip(keys).map(|(&slot, key)| {
                    let item = &planned[slot as usize];
                    let second = more.binary_search_by_key(&item.va, |other| other.va);
                    if let (Ok(at), Some(adds)) = (second, &adds) {
                        let mut room = [unseen(); 2 * MAX_CANDIDATES];
                        let both = joined(item, &more[at], &mut room);
                        if adds(&both, key) {
                            return decide(&both, key);
                        }
                    }
                    decide(&item.examined(), key)
                }));
            });
        budget.release_temp(
            charges.working_bytes.saturating_add(distinct_bytes),
            FaultSite::LocatorBatch,
        );
        match result {
            Ok(()) => Ok(()),
            Err(CfgError::Exhausted(resource)) => {
                refuse(answers, resource);
                Ok(())
            }
            Err(error) => Err(error),
        }
    }

    /// Plans and observes every distinct address of the `count` addresses
    /// that `va_at` gives. The planning memory it reserves is added to
    /// `distinct_bytes`, which the caller releases with the rest of the
    /// batch.
    fn observe_reserved(
        &self,
        cache: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        count: usize,
        va_at: impl Fn(usize) -> Va,
        distinct_bytes: &mut u64,
        second: bool,
    ) -> std::result::Result<Observed, CfgError> {
        let Ok(len) = u32::try_from(count) else {
            return Err(CfgError::Exhausted(CfgResource::TempMemory));
        };
        // Without the sorting work, every address is answered from its place.
        budget.charge_work(sort_work(count), WorkKind::Query)?;
        let mut order: Vec<u32> = (0..len).collect();
        sort_in_temp(&mut order, budget, |&at| va_at(at as usize).0)?;
        let addresses = usize::from(!order.is_empty())
            + order
                .windows(2)
                .filter(|pair| va_at(pair[0] as usize) != va_at(pair[1] as usize))
                .count();
        let bytes = BatchCharges::distinct_bytes(addresses);
        budget.reserve_temp(bytes)?;
        *distinct_bytes = bytes;
        let mut planned: Vec<Planned> = Vec::with_capacity(addresses);
        let mut slots = vec![0u32; count];
        for &at in &order {
            let at = at as usize;
            let va = va_at(at);
            if planned.last().is_none_or(|last| last.va != va) {
                planned.push(Planned::new(va));
            }
            slots[at] = (planned.len() - 1) as u32;
        }

        // Places and candidates, in ascending address order. The candidate
        // windows of ascending addresses never move back, so positions above
        // the highest one seen so far are the new distinct flows. An address
        // whose new flows do not fit under the ceiling is refused, and a later
        // address that needs fewer new flows, or none, still goes ahead.
        let mut distinct = 0usize;
        let mut highest: Option<u32> = None;
        drop(order);
        let mut members: Vec<Member> = Vec::with_capacity(addresses * MAX_CANDIDATES);
        for (number, item) in planned.iter_mut().enumerate() {
            item.place = self.place(item.va);
            if !item.place.is_backed_code() {
                continue;
            }
            if let Err(stop) = budget.charge_work(PLAN_WORK, WorkKind::Query) {
                item.refused = Some(Exhaustion::Cfg(stop.resource()));
                continue;
            }
            let Place::Code { section, .. } = item.place else {
                continue;
            };
            let (positions, count, cut) = self.candidates(item.va, section);
            let new = positions[..usize::from(count)]
                .iter()
                .filter(|&&position| highest.is_none_or(|highest| position > highest))
                .count();
            if distinct + new > MAX_BATCH_FLOWS {
                item.refused = Some(Exhaustion::BatchFlows);
                continue;
            }
            distinct += new;
            for &position in &positions[..usize::from(count)] {
                highest = Some(highest.map_or(position, |highest| highest.max(position)));
            }
            self.assign(
                item,
                number,
                &positions[..usize::from(count)],
                cut,
                &mut members,
            );
        }
        let mut offsets: Vec<u32> = Vec::with_capacity(addresses);
        self.observe_members(cache, budget, &mut planned, &mut members, &mut offsets)?;

        let more = if second {
            self.second_examination(
                cache,
                budget,
                &planned,
                &mut members,
                &mut offsets,
                distinct_bytes,
                &mut |_, _| {},
            )?
        } else {
            Vec::new()
        };
        if planned.iter().any(|item| {
            item.refused.is_none() && item.seen().iter().any(|seen| seen.fact == Fact::Pending)
        }) {
            return Err(CfgError::Internal("location left an address unanswered"));
        }
        Ok((planned, more, slots))
    }

    /// Examines again each address that no candidate of the first examination
    /// holds, with the nearest starts that it left out. It gives, in ascending
    /// address order, the observations that are answers. `told` hears, by its
    /// position in `planned`, of each address with a start left out that a
    /// quota or the batch ceiling kept from being examined whole, and why. It
    /// hears `None` of one examined whole of which some flow refused a table for
    /// its bound.
    /// `members` are those of the first examination.
    #[allow(clippy::too_many_arguments)]
    fn second_examination(
        &self,
        cache: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        planned: &[Planned],
        members: &mut Vec<Member>,
        offsets: &mut Vec<u32>,
        distinct_bytes: &mut u64,
        told: &mut dyn FnMut(usize, Told),
    ) -> std::result::Result<Vec<Planned>, CfgError> {
        let unowned = || {
            planned
                .iter()
                .enumerate()
                .filter(|(_, item)| item.refused.is_none() && !item.taken())
        };
        // Finding the starts that were left out searches the index, paid first.
        let count = unowned().count();
        let search = (count as u64).saturating_mul(LEFT_OUT_WORK);
        if count == 0 {
            return Ok(Vec::new());
        }
        if budget.parent_mut().work(search).is_err() {
            let cause = Exhaustion::Cfg(CfgResource::ParentWork);
            unowned().for_each(|(at, _)| told(at, Told::Cut(cause)));
            return Ok(Vec::new());
        }
        // The observations, and the positions that count against the ceiling.
        let bytes = (count as u64)
            .saturating_mul(size_of::<Planned>() as u64)
            .saturating_add((MAX_BATCH_FLOWS * size_of::<u32>()) as u64);
        if let Err(stop) = budget.reserve_temp(bytes) {
            let cause = Exhaustion::Cfg(stop.resource());
            unowned().for_each(|(at, _)| told(at, Told::Cut(cause)));
            return Ok(Vec::new());
        }
        *distinct_bytes = distinct_bytes.saturating_add(bytes);
        let mut again: Vec<Planned> = Vec::with_capacity(count);
        // The flows of the first examination, in ascending order of position,
        // as the sort of its members left them, and then the new ones.
        let mut counted: Vec<u32> = Vec::with_capacity(MAX_BATCH_FLOWS);
        for member in members.iter() {
            if counted.last() != Some(&member.position) {
                counted.push(member.position);
            }
        }
        members.clear();
        for (at, item) in unowned() {
            let Place::Code { section, .. } = item.place else {
                continue;
            };
            if !item.place.is_backed_code() {
                continue;
            }
            let (first, seen, _) = self.candidates(item.va, section);
            let (positions, found, cut) =
                self.left_out(item.va, section, &first[..usize::from(seen)]);
            if found == 0 {
                continue;
            }
            if let Err(stop) = budget.charge_work(PLAN_WORK, WorkKind::Query) {
                told(at, Told::Cut(Exhaustion::Cfg(stop.resource())));
                continue;
            }
            let positions = &positions[..usize::from(found)];
            let new = positions
                .iter()
                .filter(|position| counted.binary_search(position).is_err())
                .count();
            if counted.len() + new > MAX_BATCH_FLOWS {
                told(at, Told::Cut(Exhaustion::BatchFlows));
                continue;
            }
            for &position in positions {
                if let Err(at) = counted.binary_search(&position) {
                    counted.insert(at, position);
                }
            }
            let mut entry = Planned::new(item.va);
            entry.place = item.place;
            self.assign(&mut entry, again.len(), positions, cut, members);
            again.push(entry);
        }
        // A quota ends the observation, and the addresses that were seen
        // whole by then keep what was seen.
        let stopped = match self.observe_members(cache, budget, &mut again, members, offsets) {
            Ok(()) => None,
            Err(CfgError::Exhausted(resource)) => Some(resource),
            Err(error) => return Err(error),
        };
        for item in &again {
            let seen = || item.seen().iter();
            let says = match item.quota_cut(stopped) {
                Some(cause) => Told::Cut(cause),
                None => {
                    let limit = seen().find_map(|seen| seen.limit).map(Exhaustion::Cfg);
                    let cut = seen().find_map(|seen| seen.cut.filter(|_| !seen.besides));
                    let extendable = seen().any(|seen| seen.extendable);
                    Told::Nothing(extendable, limit, cut.map(Exhaustion::Cfg))
                }
            };
            if let Ok(at) = planned.binary_search_by_key(&item.va, |other| other.va) {
                told(at, says);
            }
        }
        again.retain(Planned::answers_for_itself);
        Ok(again)
    }

    /// Makes the starts at `positions` the candidates of `item`, the planned
    /// address of that number.
    fn assign(
        &self,
        item: &mut Planned,
        number: usize,
        positions: &[u32],
        cut: bool,
        members: &mut Vec<Member>,
    ) {
        item.count = positions.len() as u8;
        item.cut = cut;
        for (slot, &position) in positions.iter().enumerate() {
            item.seen[slot].start = self.index.starts()[position as usize];
            members.push(Member {
                position,
                planned: number as u32,
                slot: slot as u8,
            });
        }
    }

    /// Fetches each candidate flow once and records what it says about its
    /// addresses.
    fn observe_members(
        &self,
        cache: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        planned: &mut [Planned],
        members: &mut [Member],
        offsets: &mut Vec<u32>,
    ) -> std::result::Result<(), CfgError> {
        // Each address has distinct candidate positions, so the key is unique.
        budget.charge_work(sort_work(members.len()), WorkKind::Query)?;
        sort_in_temp(members, budget, |member| (member.position, member.planned))?;
        let mut group = 0usize;
        while group < members.len() {
            let position = members[group].position;
            let end = group
                + members[group..]
                    .iter()
                    .take_while(|member| member.position == position)
                    .count();
            self.observe_flow(cache, budget, planned, &members[group..end], offsets)?;
            if let Some(limit) = cache.extension_limit() {
                for member in &members[group..end] {
                    let item = &mut planned[member.planned as usize];
                    let seen = &mut item.seen[usize::from(member.slot)];
                    if seen.may_change() {
                        seen.limit.get_or_insert(limit);
                    }
                }
            }
            group = end;
        }
        Ok(())
    }

    /// Fetches the flow of one candidate start and records what it says
    /// about every address of `members`, which are in ascending address order.
    fn observe_flow(
        &self,
        cache: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        planned: &mut [Planned],
        members: &[Member],
        offsets: &mut Vec<u32>,
    ) -> std::result::Result<(), CfgError> {
        let start = self.index.starts()[members[0].position as usize];
        let base = self.image.image_base().0;
        let mut read = Ok(());
        // Every table jump of a flow is in one of the two lists.
        let contest = &mut |refused: &Flow, budget: &mut CfgBudget<'_>| {
            let tables = refused.jump_tables.iter();
            let tables = tables.map(|table| (table.site_rva, true, None));
            let others = refused.unresolved.iter();
            let others = others.map(|edge| (edge.site_rva, false, edge.limit));
            let count = (refused.jump_tables.len() + refused.unresolved.len()) as u64;
            let work = count.saturating_mul(search_work(members.len()));
            read = budget.charge_work(work, WorkKind::Query);
            for (site, bounded, limit) in tables.chain(others).filter(|_| read.is_ok()) {
                let rva = |member: &Member| (planned[member.planned as usize].va.0 - base) as u32;
                if let Ok(at) = members.binary_search_by_key(&site, rva) {
                    let item = &mut planned[members[at].planned as usize];
                    let seen = &mut item.seen[usize::from(members[at].slot)];
                    seen.contested = true;
                    seen.bounded |= bounded;
                    seen.of_the_jump = seen.of_the_jump.or(limit);
                }
            }
        };
        let (flow, _) = cache.get_extended(
            self.image,
            self.index,
            self.imports,
            start.va,
            self.profile,
            budget,
            contest,
        )?;
        // The reliability, the exhaustiveness and the block search of every
        // member are paid before any of them runs.
        let work = (flow.unresolved.len() as u64)
            .saturating_add(flow.exhaustive_work())
            .saturating_add((members.len() as u64).saturating_mul(member_work(flow)));
        let charged = read.and_then(|()| budget.charge_work(work, WorkKind::Query));
        // The paths into a jump may give the bound that its chain did not reach,
        // which only the extension reads.
        let ended = |edge: &UnresolvedEdge| {
            let counts =
                |&limit: &CfgResource| self.profile.extend || limit != CfgResource::BoundSearch;
            edge.limit.filter(counts)
        };
        let past = match charged {
            Ok(()) => flow.unresolved.iter().find_map(ended),
            Err(_) => None,
        };
        // The jumps of the references are looked for only when one has a limit.
        let searched = charged.and_then(|()| {
            if past.is_none() {
                return Ok(());
            }
            let search = search_work(members.len());
            let work = (flow.unresolved.len() as u64).saturating_mul(search);
            budget.charge_work(work, WorkKind::Query)?;
            for edge in &flow.unresolved {
                let Some(limit) = ended(edge) else { continue };
                let rva = |member: &Member| (planned[member.planned as usize].va.0 - base) as u32;
                if let Ok(at) = members.binary_search_by_key(&edge.site_rva, rva) {
                    let item = &mut planned[members[at].planned as usize];
                    let seen = &mut item.seen[usize::from(members[at].slot)];
                    seen.of_the_jump.get_or_insert(limit);
                }
            }
            Ok(())
        });
        let charged = searched.map_err(|stop| stop.resource());
        let via = Via {
            flow: flow.key,
            evidence: start.evidence,
            status: flow.status,
            exhaustive: charged.is_ok() && flow.exhaustive(),
            overlap_resolution: flow.overlap_resolution,
        };
        // Read with the references that the reliability already paid for.
        let mut open = None;
        let (mut lacks_bound, mut besides) = (false, false);
        let mut cut = flow.limit;
        if charged.is_ok() {
            for edge in &flow.unresolved {
                if claim::opens(edge.reason) {
                    open.get_or_insert(edge.reason);
                    besides |= !claim::left_by_a_limit(edge);
                }
                cut = cut.or(edge.limit);
                lacks_bound |= edge.reason.lacks_bound();
            }
        }
        // More rounds may settle any of its paths.
        let rounds = [CfgResource::RecoveryRounds, CfgResource::OverlapRepairs];
        besides &= !flow.limit.is_some_and(|limit| rounds.contains(&limit));
        let extendable =
            lacks_bound && claim::budget_cause(flow.status, flow.overlap_resolution).is_none();
        let record = |planned: &mut [Planned], member: &Member, reliability, fact, operand| {
            let seen = &mut planned[member.planned as usize].seen[usize::from(member.slot)];
            seen.via = Some(via);
            seen.reliability = reliability;
            seen.open = open;
            seen.extendable = extendable;
            seen.cut = cut;
            seen.besides = besides;
            seen.fact = fact;
            let past = past.filter(|_| seen.may_change());
            seen.limit = seen.of_the_jump.or(flow.limit).or(past);
            seen.operand = operand;
        };
        let reliability = match charged.and_then(|()| flow_reliability(flow, start.evidence)) {
            Ok(reliability) => reliability,
            Err(resource) => {
                for member in members {
                    record(
                        planned,
                        member,
                        Reliability::Unreliable,
                        Fact::Exhausted(resource),
                        None,
                    );
                }
                return Ok(());
            }
        };
        let mut at = 0usize;
        while at < members.len() {
            let va = planned[members[at].planned as usize].va;
            let rva = (va.0 - base) as u32;
            let Some(block) = flow.block_at(Rva(rva)).copied() else {
                let fact = match budget
                    .charge_work(outside_work(flow), WorkKind::Query)
                    .map_err(|stop| stop.resource())
                {
                    Ok(()) => match outside_blocks(flow, base, rva) {
                        Fact::Stub { handler, .. } if handler == rva => {
                            match budget.decode_one(self.image, va, RedecodeKind::Semantic) {
                                Ok(decoded) => Fact::Stub {
                                    handler,
                                    start: stub_start(decoded.as_ref()),
                                },
                                // The frame still holds the stub, so only the
                                // instruction stays unknown.
                                Err(CfgError::Exhausted(resource)) => Fact::Stub {
                                    handler,
                                    start: StubStart::Undecoded(resource),
                                },
                                Err(error) => return Err(error),
                            }
                        }
                        fact => fact,
                    },
                    Err(resource) => Fact::Exhausted(resource),
                };
                record(planned, &members[at], reliability, fact, None);
                at += 1;
                continue;
            };
            let end = at
                + members[at..]
                    .iter()
                    .take_while(|member| {
                        let va = planned[member.planned as usize].va;
                        block_covers(&block, (va.0 - base) as u32)
                    })
                    .count();
            offsets.clear();
            offsets.extend(members[at..end].iter().map(|member| {
                (planned[member.planned as usize].va.0 - base) as u32 - block.start_rva
            }));
            let walk = budget.locate_in_block(
                self.image,
                &block,
                offsets,
                RedecodeKind::Boundary,
                |index, found, instruction| {
                    let (coverage, operand) = match found {
                        InstructionAt::Start { len } => (Some(Coverage::Start { len }), None),
                        InstructionAt::Inside { start, len } => {
                            let va = planned[members[at + index].planned as usize].va;
                            let offset = (va.0 - start.0) as u8;
                            (
                                Some(Coverage::Inside { start, len }),
                                operand_at(instruction, offset),
                            )
                        }
                        InstructionAt::NotInBlock => (None, None),
                    };
                    let fact = coverage.map_or(Fact::NotCovered, Fact::Covered);
                    record(planned, &members[at + index], reliability, fact, operand);
                },
            );
            match walk {
                Ok(_) => {}
                Err(CfgError::Exhausted(resource)) => {
                    for member in &members[at..end] {
                        record(
                            planned,
                            member,
                            reliability,
                            Fact::Exhausted(resource),
                            None,
                        );
                    }
                }
                Err(error) => return Err(error),
            }
            at = end;
        }
        Ok(())
    }
}

/// What a batch of `len` addresses charges before any flow. Overflowing
/// products saturate, so they exceed every quota instead of wrapping.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct BatchCharges {
    /// The answers, charged to the parent memory and kept by the caller.
    answer_bytes: u64,
    /// Two placements per address, charged to the parent work.
    place_work: u64,
    /// The order and the slot of each address, reserved as temporary
    /// memory.
    working_bytes: u64,
}

impl BatchCharges {
    fn of<T>(len: usize) -> Self {
        let len = len as u64;
        Self {
            answer_bytes: len.saturating_mul(size_of::<T>() as u64),
            place_work: len.saturating_mul(2 * PLACE_WORK),
            working_bytes: len.saturating_mul(2 * size_of::<u32>() as u64),
        }
    }

    /// The planned entry, the candidates and the block offset of each
    /// distinct address, reserved as temporary memory once the batch is
    /// sorted.
    fn distinct_bytes(distinct: usize) -> u64 {
        let each = size_of::<Planned>() + MAX_CANDIDATES * size_of::<Member>() + size_of::<u32>();
        (distinct as u64).saturating_mul(each as u64)
    }
}

fn block_covers(block: &BasicBlock, rva: u32) -> bool {
    rva >= block.start_rva && rva - block.start_rva < u32::from(block.len)
}

/// Work of finding the block of one address in `flow`, one binary search over
/// its blocks.
fn member_work(flow: &Flow) -> u64 {
    MEMBER_WORK.max(search_work(flow.block_starts().len()))
}

/// Work of `outside_blocks`, one binary search over the data ranges, one over
/// the blocks and one pass over the exception frames.
fn outside_work(flow: &Flow) -> u64 {
    search_work(flow.data_ranges.len())
        .saturating_add(search_work(flow.block_starts().len()))
        .saturating_add(flow.exception_frames.len() as u64)
}

/// What `flow` says about an address that no block of it covers.
fn outside_blocks(flow: &Flow, base: u64, rva: u32) -> Fact {
    let ranges = &flow.data_ranges;
    let at = ranges.partition_point(|range| range.start_rva <= rva);
    if let Some(range) = at.checked_sub(1).map(|at| ranges[at])
        && rva - range.start_rva < range.len
    {
        return Fact::Covered(Coverage::Data {
            start: Va(base + u64::from(range.start_rva)),
            len: range.len,
            kind: range.kind,
        });
    }
    // The stub is known code of the frame, whatever precedes it.
    if let Some(frame) = flow
        .exception_frames
        .iter()
        .find(|frame| (frame.handler_rva..stub_end(frame)).contains(&rva))
    {
        return Fact::Stub {
            handler: frame.handler_rva,
            start: StubStart::NotStart,
        };
    }
    // The gap that holds the address starts after the last block before it.
    let starts = flow.block_starts();
    let previous = starts
        .partition_point(|&start| start <= rva)
        .checked_sub(1)
        .map(|at| flow.blocks[at]);
    if previous.is_some_and(|block| block.flags & BLOCK_NORETURN_CALL != 0) {
        return Fact::Unreached;
    }
    let gap = previous.map_or(0, |block| block.start_rva + u32::from(block.len));
    if flow.exception_frames.iter().any(|frame| {
        frame.flags & FRAME_CONT_UNREACHED != 0 && gap <= frame.cont_rva && frame.cont_rva <= rva
    }) {
        return Fact::Unreached;
    }
    Fact::NotCovered
}

/// The first instruction of a stub, a direct near `jmp` or `call` when the
/// stub is what the frame says it is.
fn stub_start(decoded: Option<&crate::x86::Instruction>) -> StubStart {
    use crate::x86::OperandKind;
    use iced_x86::FlowControl;
    let Some(instruction) = decoded else {
        return StubStart::Other;
    };
    let branch = matches!(
        instruction.flow,
        FlowControl::UnconditionalBranch | FlowControl::Call
    );
    match instruction.operands().first().map(|operand| operand.kind) {
        Some(OperandKind::NearBranch { target, .. }) if branch => StubStart::Branch {
            len: instruction.len,
            target,
        },
        _ => StubStart::Other,
    }
}

/// The operand field of `instruction` that starts `offset` bytes into it, a
/// 32-bit immediate or a 32-bit memory displacement, and the value it
/// encodes. The offset and size of each field are the ones the decoder read,
/// so a byte after the displacement that is not an immediate operand (the
/// 3DNow! suffix, the VEX `is4` register) and a shorter displacement never
/// move a field.
fn operand_at(instruction: &crate::x86::Instruction, offset: u8) -> Option<Encoded> {
    use crate::x86::OperandKind;
    let fields = &instruction.fields;
    if fields.immediate.size == 4 && fields.immediate.offset == offset {
        return instruction
            .operands()
            .iter()
            .find_map(|operand| match operand.kind {
                OperandKind::Immediate { value, size: 4, .. } => Some(Encoded {
                    field: OperandField::Immediate,
                    value,
                }),
                _ => None,
            });
    }
    if fields.displacement.size == 4 && fields.displacement.offset == offset {
        return instruction
            .operands()
            .iter()
            .find_map(|operand| match operand.kind {
                OperandKind::Memory(memory)
                    if memory.address_size == iced_x86::CodeSize::Code32 =>
                {
                    Some(Encoded {
                        field: OperandField::Displacement,
                        value: memory.displacement,
                    })
                }
                _ => None,
            });
    }
    None
}

/// End of the stub of a frame, `jmp` to the RTL handler and, for a finally
/// frame, the `jmp` back to its body. The body of an except or safecall frame
/// and the `on` table follow the stub. A finally stub ends with its second
/// jump, near or short.
fn stub_end(frame: &ExceptionFrame) -> u32 {
    if frame.body_rva > frame.handler_rva {
        frame.body_rva
    } else if frame.flags & FRAME_SHORT_BACK != 0 {
        frame.handler_rva.saturating_add(7)
    } else {
        frame.handler_rva.saturating_add(10)
    }
}

/// Quotas whose state depends on the work done before a flow was built.
fn shared_quota(resource: CfgResource) -> bool {
    match resource {
        CfgResource::SessionWork
        | CfgResource::ParentWork
        | CfgResource::ParentMemory
        | CfgResource::TempMemory
        | CfgResource::RetainedMemory
        | CfgResource::LiveMemory
        | CfgResource::Redecode => true,
        CfgResource::FlowWork
        | CfgResource::Instructions
        | CfgResource::Blocks
        | CfgResource::Edges
        | CfgResource::Span
        | CfgResource::SingleFlow
        | CfgResource::RecoveryRounds
        | CfgResource::ExceptionDepth
        | CfgResource::Dataflow
        | CfgResource::BoundSearch
        | CfgResource::TableEntries
        | CfgResource::OverlapRepairs
        | CfgResource::BlockInstructions
        | CfgResource::OnEntries
        | CfgResource::AddressSearch => false,
    }
}

/// Whether `flow` can answer alone for its own boundaries, whatever the
/// evidence of its start, or the shared quota that stopped it. A flow
/// stopped by a quota of its own is never reliable here, since only strong
/// metadata at the start would make it so.
pub(crate) fn reliable_alone(flow: &Flow) -> std::result::Result<bool, CfgResource> {
    flow_reliability(flow, StartEvidence::empty())
        .map(|reliability| reliability == Reliability::Reliable)
}

/// Whether the boundaries of `flow` can answer alone, or the shared quota
/// that stopped it.
fn flow_reliability(
    flow: &Flow,
    evidence: StartEvidence,
) -> std::result::Result<Reliability, CfgResource> {
    let own_quota = match flow.status {
        FlowStatus::Complete | FlowStatus::Partial(PartialReason::UnresolvedTarget) => false,
        FlowStatus::Partial(PartialReason::Resource(resource)) if shared_quota(resource) => {
            return Err(resource);
        }
        FlowStatus::Partial(PartialReason::Resource(_)) => true,
        FlowStatus::Partial(
            PartialReason::InvalidInstruction
            | PartialReason::StructuralConflict
            | PartialReason::CacheThrash,
        )
        | FlowStatus::Failed(_) => return Ok(Reliability::Unreliable),
    };
    // The status keeps only the first cause, so later structural causes are
    // read from the references.
    if flow.unresolved.iter().any(|edge| {
        matches!(
            edge.reason,
            UnresolvedReason::InsideInstruction
                | UnresolvedReason::Overlap
                | UnresolvedReason::InvalidInstruction
        )
    }) {
        return Ok(Reliability::Unreliable);
    }
    if own_quota && Strength::of(evidence) != Strength::Strong {
        return Ok(Reliability::Unreliable);
    }
    Ok(Reliability::Reliable)
}

/// Observations of the candidates that cover the address, nearest first.
fn covering<'p>(examined: &Examined<'p>) -> impl Iterator<Item = (Observation, Reliability)> + 'p {
    examined
        .seen
        .iter()
        .filter_map(|seen| match (seen.fact, seen.via) {
            (Fact::Covered(coverage), Some(via)) => {
                Some((Observation { via, coverage }, seen.reliability))
            }
            _ => None,
        })
}

/// The answer that applies before any flow is read, when the address is not
/// code, was refused, or one of its candidates was stopped by a quota.
fn settled(examined: &Examined<'_>) -> Option<std::result::Result<Place, Exhaustion>> {
    if !examined.place.is_backed_code() {
        return Some(Ok(examined.place));
    }
    if let Some(exhaustion) = examined.refused {
        return Some(Err(exhaustion));
    }
    // A refused stub start is a quota that stopped part of the work for the
    // address, so these answers turn it into `Budget`. The claims keep what
    // the frame says instead.
    examined.seen.iter().find_map(|seen| match seen.fact {
        Fact::Exhausted(resource)
        | Fact::Stub {
            start: StubStart::Undecoded(resource),
            ..
        } => Some(Err(Exhaustion::Cfg(resource))),
        _ => None,
    })
}

/// The first observation and the first later one that differs from it.
fn disagreement(
    mut observations: impl Iterator<Item = Observation>,
) -> Option<(Observation, Observation)> {
    let first = observations.next()?;
    observations
        .find(|other| other.coverage != first.coverage)
        .map(|second| (first, second))
}

fn decide(examined: &Examined<'_>) -> DecodedAt {
    match settled(examined) {
        Some(Ok(place)) => return DecodedAt::NotCode(place),
        Some(Err(exhaustion)) => return DecodedAt::Budget(exhaustion),
        None => {}
    }
    if let Some((first, second)) = disagreement(covering(examined).map(|(seen, _)| seen)) {
        return DecodedAt::Conflict { first, second };
    }
    if let Some((seen, _)) =
        covering(examined).find(|&(_, reliability)| reliability == Reliability::Reliable)
    {
        return match seen.coverage {
            Coverage::Start { len } => DecodedAt::Start { len, via: seen.via },
            Coverage::Inside { start, len } => DecodedAt::Inside {
                start,
                len,
                via: seen.via,
            },
            Coverage::Data { start, len, kind } => DecodedAt::Data {
                start,
                len,
                kind,
                via: seen.via,
            },
        };
    }
    if let Some((seen, _)) = covering(examined).next() {
        return DecodedAt::Insufficient(seen);
    }
    let seen = examined.seen;
    if let Some(nearest) = seen.first().and_then(|seen| seen.via)
        && !examined.cut
        && seen.iter().all(|seen| {
            seen.fact == Fact::NotCovered
                && seen.reliability == Reliability::Reliable
                && seen.via.is_some_and(|via| via.exhaustive)
        })
    {
        return DecodedAt::Absent { via: nearest };
    }
    DecodedAt::NotRecovered {
        candidates: seen.len() as u8,
    }
}

/// The claim of an address refused by `resource` before any flow.
fn refused_claim<S: claim::SiteAxis>(place: Place, resource: CfgResource) -> AddressClaim<S> {
    if place.is_backed_code() {
        AddressClaim::not_analyzed(Exhaustion::Cfg(resource))
    } else {
        AddressClaim::not_code(place)
    }
}

/// The claim that `decide` makes from what every examined candidate says
/// about an address.
fn with_evidence<T>(
    examined: &Examined<'_>,
    base: u64,
    relocated: bool,
    decide: impl Fn(&Evidence<'_>) -> T,
) -> T {
    let evidence = Evidence {
        va: examined.va,
        base,
        place: examined.place,
        refused: examined.refused,
        cut: examined.cut,
        limit: examined.limit,
        relocated,
        candidates: &[],
    };
    // Every examined candidate has a flow, and the slots past them are
    // never read.
    let Some(filler) = examined.seen.iter().find_map(|seen| seen.via) else {
        return decide(&evidence);
    };
    let mut candidates = [Candidate {
        start: unseen().start,
        via: filler,
        reliable: false,
        open: None,
        extendable: false,
        contested: false,
        limit: None,
        of_the_jump: false,
        cut: None,
        besides: false,
        says: Says::NotCovered,
        operand: None,
    }; 2 * MAX_CANDIDATES];
    let mut count = 0;
    for seen in examined.seen {
        let Some(via) = seen.via else { continue };
        let says = match seen.fact {
            Fact::Covered(coverage) => Says::Covered(coverage),
            Fact::Unreached => Says::Unreached,
            Fact::Stub { handler, start } => Says::Stub { handler, start },
            Fact::Exhausted(resource) => Says::Exhausted(resource),
            Fact::NotCovered | Fact::Pending => Says::NotCovered,
        };
        candidates[count] = Candidate {
            start: seen.start,
            via,
            reliable: seen.reliability == Reliability::Reliable,
            open: seen.open,
            extendable: seen.extendable,
            contested: seen.contested,
            limit: seen.limit,
            of_the_jump: seen.of_the_jump.is_some(),
            cut: seen.cut,
            besides: seen.besides,
            says,
            operand: seen.operand,
        };
        count += 1;
    }
    decide(&Evidence {
        candidates: &candidates[..count],
        ..evidence
    })
}

fn decide_owner(examined: &Examined<'_>) -> Owner {
    match settled(examined) {
        Some(Ok(place)) => return Owner::NotCode(place),
        Some(Err(exhaustion)) => return Owner::Budget(exhaustion),
        None => {}
    }
    let reliable = || {
        covering(examined)
            .filter(|&(_, reliability)| reliability == Reliability::Reliable)
            .map(|(seen, _)| seen)
    };
    // A weaker start never wins over a stronger one that covers the address,
    // even when the stronger flow is not reliable enough to answer alone.
    let strongest = covering(examined)
        .map(|(seen, _)| Strength::of(seen.via.evidence))
        .max();
    let strength = reliable().map(|seen| Strength::of(seen.via.evidence)).max();
    if let Some(top) = strongest
        && strength.is_none_or(|strength| strength < top)
        && let Some((seen, _)) =
            covering(examined).find(|(seen, _)| Strength::of(seen.via.evidence) == top)
    {
        return Owner::Insufficient(seen);
    }
    if let Some(strength) = strength {
        let winners = || reliable().filter(move |seen| Strength::of(seen.via.evidence) == strength);
        if let Some((first, second)) = disagreement(winners()) {
            return Owner::Ambiguous { first, second };
        }
        if let Some(seen) = winners().next() {
            return Owner::Verified { via: seen.via };
        }
    }
    if let Some((seen, _)) = covering(examined).next() {
        return Owner::Insufficient(seen);
    }
    Owner::NotRecovered {
        nearest: examined.seen.first().map(|seen| seen.start),
    }
}

/// Sorts `items` by `key`, which the caller paid with [`sort_work`], with the
/// room of the sort held while it lasts.
fn sort_in_temp<T: Copy, K: Ord>(
    items: &mut [T],
    budget: &mut CfgBudget<'_>,
    key: impl Fn(&T) -> K,
) -> std::result::Result<(), CfgStop> {
    let mut held = 0;
    let sorted = sort_with(
        items,
        |a, b| key(a) < key(b),
        |room, half| {
            let bytes = (half * size_of::<T>()) as u64;
            budget.reserve_temp(bytes)?;
            held = bytes;
            room.reserve_exact(half);
            Ok(())
        },
    );
    if held > 0 {
        budget.release_temp(held, FaultSite::LocatorBatch);
    }
    sorted
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ImageId;

    fn evidence(bits: u8) -> StartEvidence {
        let mut evidence = StartEvidence::empty();
        evidence.insert(bits);
        evidence
    }

    fn via(start: u64, bits: u8, status: FlowStatus, exhaustive: bool) -> Via {
        Via {
            flow: FlowKey {
                image_id: ImageId::of(b"locate"),
                start: Va(start),
                options: FlowOptions::LOCATE,
            },
            evidence: evidence(bits),
            status,
            exhaustive,
            overlap_resolution: OverlapResolution::Exact,
        }
    }

    fn decide_one(planned: &Planned) -> DecodedAt {
        decide(&planned.examined())
    }

    fn planned(seen: &[(Via, Reliability, Fact)]) -> Planned {
        let empty = Seen {
            start: FunctionStart {
                va: Va(0),
                evidence: StartEvidence::empty(),
                boundary: false,
            },
            via: None,
            reliability: Reliability::Unreliable,
            open: None,
            fact: Fact::Pending,
            operand: None,
            extendable: false,
            contested: false,
            bounded: false,
            of_the_jump: None,
            limit: None,
            cut: None,
            besides: false,
        };
        let mut item = Planned {
            va: Va(0x40_1010),
            place: Place::Code {
                section: 0,
                name: *b".text\0\0\0",
                backed: true,
            },
            refused: None,
            count: seen.len() as u8,
            cut: false,
            seen: [empty; MAX_CANDIDATES],
        };
        for (slot, &(via, reliability, fact)) in seen.iter().enumerate() {
            item.seen[slot] = Seen {
                start: FunctionStart {
                    va: via.flow.start,
                    evidence: via.evidence,
                    boundary: true,
                },
                via: Some(via),
                reliability,
                open: None,
                fact,
                operand: None,
                extendable: false,
                contested: false,
                bounded: false,
                of_the_jump: None,
                limit: None,
                cut: None,
                besides: false,
            };
        }
        item
    }

    const START: Fact = Fact::Covered(Coverage::Start { len: 2 });
    const INSIDE: Fact = Fact::Covered(Coverage::Inside {
        start: Va(0x40_100e),
        len: 5,
    });

    /// What keeps an address out of the second examination.
    #[test]
    fn a_flow_that_covers_a_stub_that_holds_or_a_refusal_takes_the_address() {
        let flow = via(
            0x40_1000,
            StartEvidence::PROLOGUE,
            FlowStatus::Complete,
            false,
        );
        let taken = |fact| planned(&[(flow, Reliability::Unreliable, fact)]).taken();
        let stub = Fact::Stub {
            handler: 0x1000,
            start: StubStart::NotStart,
        };
        let refused = Fact::Exhausted(CfgResource::Instructions);
        for fact in [START, INSIDE, stub, refused] {
            assert!(taken(fact), "{fact:?}");
        }
        for fact in [Fact::Pending, Fact::NotCovered, Fact::Unreached] {
            assert!(!taken(fact), "{fact:?}");
        }
    }

    /// The overlap resolution of `Via` fits in its padding, so the answers
    /// that the parent pays per address did not grow, and a claim costs no
    /// more than the answer it comes from.
    #[cfg(target_pointer_width = "64")]
    #[test]
    fn answers_keep_their_size_and_claims_are_not_larger() {
        assert_eq!(size_of::<Via>(), 56);
        assert_eq!(size_of::<Owner>(), 144);
        assert_eq!(size_of::<DecodedAt>(), 144);
        assert!(size_of::<AddressClaim>() <= size_of::<DecodedAt>());
        assert!(size_of::<AddressClaim<OperandClaim>>() <= size_of::<DecodedAt>());
        // The stub of a frame fits in the planning entry, and the operand
        // field adds one word per candidate.
        assert_eq!(size_of::<Seen>(), 112);
        assert_eq!(size_of::<Planned>(), 488);
    }

    #[test]
    fn batch_charges_grow_with_the_batch_and_saturate() {
        let one = BatchCharges::of::<DecodedAt>(1);
        assert_eq!(one.answer_bytes, size_of::<DecodedAt>() as u64);
        assert_eq!(one.place_work, 2 * PLACE_WORK);
        assert_eq!(one.working_bytes, 8);
        assert!(
            BatchCharges::distinct_bytes(1)
                >= (size_of::<Planned>() + 4 * size_of::<Member>()) as u64
        );
        let many = BatchCharges::of::<Owner>(1000);
        assert_eq!(many.answer_bytes, 1000 * size_of::<Owner>() as u64);
        assert_eq!(many.working_bytes, 1000 * one.working_bytes);
        if usize::BITS == 64 {
            let huge = BatchCharges::of::<Owner>(usize::MAX);
            assert_eq!(huge.answer_bytes, u64::MAX);
            assert_eq!(huge.place_work, u64::MAX);
            assert_eq!(huge.working_bytes, u64::MAX);
        }
        assert_eq!(BatchCharges::of::<DecodedAt>(0).answer_bytes, 0);
        assert_eq!(sort_work(0), 0);
        assert_eq!(sort_work(1), 1);
        assert_eq!(sort_work(1024), 1024 * 11);
        if usize::BITS == 64 {
            assert_eq!(sort_work(usize::MAX), u64::MAX);
        }
    }

    #[test]
    fn absent_needs_every_candidate_reliable_and_exhaustive() {
        use Reliability::*;
        let exhaustive = via(0x40_1000, StartEvidence::EXPORT, FlowStatus::Complete, true);
        let not = via(
            0x40_0f00,
            StartEvidence::EXPORT,
            FlowStatus::Complete,
            false,
        );
        assert_eq!(
            decide_one(&planned(&[(exhaustive, Reliable, Fact::NotCovered)])),
            DecodedAt::Absent { via: exhaustive }
        );
        assert_eq!(
            decide_one(&planned(&[
                (exhaustive, Reliable, Fact::NotCovered),
                (not, Reliable, Fact::NotCovered)
            ])),
            DecodedAt::NotRecovered { candidates: 2 }
        );
        assert_eq!(
            decide_one(&planned(&[(exhaustive, Unreliable, Fact::NotCovered)])),
            DecodedAt::NotRecovered { candidates: 1 }
        );
        assert_eq!(
            decide_one(&planned(&[])),
            DecodedAt::NotRecovered { candidates: 0 }
        );
    }

    #[test]
    fn exhausted_candidate_hides_every_other_answer() {
        use Reliability::*;
        let strong = via(
            0x40_1000,
            StartEvidence::EXPORT,
            FlowStatus::Complete,
            false,
        );
        let weak = via(
            0x40_0f00,
            StartEvidence::PROLOGUE,
            FlowStatus::Complete,
            false,
        );
        let item = planned(&[
            (strong, Reliable, START),
            (weak, Unreliable, Fact::Exhausted(CfgResource::ParentWork)),
        ]);
        assert_eq!(
            decide(&item.examined()),
            DecodedAt::Budget(Exhaustion::Cfg(CfgResource::ParentWork))
        );
        assert_eq!(
            decide_owner(&item.examined()),
            Owner::Budget(Exhaustion::Cfg(CfgResource::ParentWork))
        );
    }

    #[test]
    fn unreliable_flows_never_answer_alone_but_can_conflict() {
        use Reliability::*;
        let conflict = FlowStatus::Partial(PartialReason::StructuralConflict);
        let shaky = via(0x40_1008, StartEvidence::DIRECT_CALL, conflict, false);
        let solid = via(
            0x40_1000,
            StartEvidence::PROLOGUE,
            FlowStatus::Complete,
            false,
        );
        let alone = planned(&[(shaky, Unreliable, START)]);
        assert_eq!(
            decide(&alone.examined()),
            DecodedAt::Insufficient(Observation {
                via: shaky,
                coverage: Coverage::Start { len: 2 }
            })
        );
        assert!(matches!(
            decide_owner(&alone.examined()),
            Owner::Insufficient(_)
        ));
        let disputed = planned(&[(shaky, Unreliable, START), (solid, Reliable, INSIDE)]);
        assert!(matches!(
            decide(&disputed.examined()),
            DecodedAt::Conflict { .. }
        ));
        // The owner rests on reliable flows only.
        assert_eq!(
            decide_owner(&disputed.examined()),
            Owner::Verified { via: solid }
        );
        let agreed = planned(&[(shaky, Unreliable, INSIDE), (solid, Reliable, INSIDE)]);
        assert!(
            matches!(decide(&agreed.examined()), DecodedAt::Inside { via, .. } if via == solid)
        );
    }

    #[test]
    fn stronger_owner_wins_before_distance_and_equals_disagree() {
        use Reliability::*;
        let weak = via(
            0x40_1008,
            StartEvidence::PROLOGUE,
            FlowStatus::Complete,
            false,
        );
        let medium = via(
            0x40_1004,
            StartEvidence::VMT_SLOT,
            FlowStatus::Complete,
            false,
        );
        let strong = via(
            0x40_1000,
            StartEvidence::EXPORT,
            FlowStatus::Complete,
            false,
        );
        let other = via(
            0x40_0f00,
            StartEvidence::EXPORT,
            FlowStatus::Complete,
            false,
        );
        let item = planned(&[
            (weak, Reliable, START),
            (medium, Reliable, INSIDE),
            (strong, Reliable, INSIDE),
        ]);
        assert_eq!(
            decide_owner(&item.examined()),
            Owner::Verified { via: strong }
        );
        assert!(matches!(
            decide(&item.examined()),
            DecodedAt::Conflict { .. }
        ));
        let tie = planned(&[(strong, Reliable, START), (other, Reliable, INSIDE)]);
        assert!(
            matches!(decide_owner(&tie.examined()), Owner::Ambiguous { first, .. } if first.via == strong)
        );
        let same = planned(&[(strong, Reliable, INSIDE), (other, Reliable, INSIDE)]);
        assert_eq!(
            decide_owner(&same.examined()),
            Owner::Verified { via: strong }
        );
        // A stronger covering flow that is not reliable keeps a weaker
        // reliable one from owning the address.
        let shaky = via(
            0x40_0f00,
            StartEvidence::EXPORT,
            FlowStatus::Partial(PartialReason::StructuralConflict),
            false,
        );
        let item = planned(&[(weak, Reliable, START), (shaky, Unreliable, INSIDE)]);
        assert_eq!(
            decide_owner(&item.examined()),
            Owner::Insufficient(Observation {
                via: shaky,
                coverage: Coverage::Inside {
                    start: Va(0x40_100e),
                    len: 5,
                },
            })
        );
        let item = planned(&[(weak, Reliable, START), (medium, Unreliable, START)]);
        assert!(
            matches!(decide_owner(&item.examined()), Owner::Insufficient(seen) if seen.via == medium)
        );
    }

    #[test]
    fn own_quota_counts_only_with_strong_metadata_and_shared_quota_is_budget() {
        let mut flow = Flow::empty(
            FlowKey {
                image_id: ImageId::of(b"locate"),
                start: Va(0x40_1000),
                options: FlowOptions::LOCATE,
            },
            FlowStatus::Partial(PartialReason::Resource(CfgResource::Instructions)),
        );
        let strong = evidence(StartEvidence::EXPORT);
        let medium = evidence(StartEvidence::EXPORT_UNKNOWN);
        assert_eq!(flow_reliability(&flow, strong), Ok(Reliability::Reliable));
        assert_eq!(flow_reliability(&flow, medium), Ok(Reliability::Unreliable));
        flow.status = FlowStatus::Partial(PartialReason::Resource(CfgResource::LiveMemory));
        assert_eq!(
            flow_reliability(&flow, strong),
            Err(CfgResource::LiveMemory)
        );
        flow.status = FlowStatus::Partial(PartialReason::UnresolvedTarget);
        assert_eq!(flow_reliability(&flow, medium), Ok(Reliability::Reliable));
        // A later structural cause hides behind the first status.
        flow.unresolved.push(crate::cfg::UnresolvedEdge {
            site_rva: 0x1000,
            target_rva: 0x1003,
            target_known: true,
            reason: UnresolvedReason::InsideInstruction,
            limit: None,
        });
        assert_eq!(flow_reliability(&flow, strong), Ok(Reliability::Unreliable));
    }
    /// Real encodings and the offset of each 32-bit field that can hold an
    /// absolute address, written by hand from the encoding, apart from the
    /// decoder. Every other offset of the instruction must not confirm the
    /// value that its four bytes read as.
    #[test]
    fn operand_at_confirms_only_the_field_that_starts_at_the_site() {
        use crate::claim::OperandField::{Displacement, Immediate};
        const D: u32 = 0x0040_2010;
        let le = D.to_le_bytes();
        type Case = (&'static str, Vec<u8>, Vec<(u8, OperandField)>);
        let cases: Vec<Case> = vec![
            (
                "push imm32",
                [&[0x68][..], &le].concat(),
                vec![(1, Immediate)],
            ),
            (
                "mov eax, imm32",
                [&[0xb8][..], &le].concat(),
                vec![(1, Immediate)],
            ),
            (
                "mov eax, moffs32",
                [&[0xa1][..], &le].concat(),
                vec![(1, Displacement)],
            ),
            (
                "mov moffs32, eax",
                [&[0xa3][..], &le].concat(),
                vec![(1, Displacement)],
            ),
            (
                "fs: mov eax, moffs32",
                [&[0x64, 0xa1][..], &le].concat(),
                vec![(2, Displacement)],
            ),
            (
                "mov dword [disp32], imm32",
                [&[0xc7, 0x05][..], &le, &le].concat(),
                vec![(2, Displacement), (6, Immediate)],
            ),
            (
                "mov word [disp32], imm16",
                [&[0x66, 0xc7, 0x05][..], &le, &[0x34, 0x12]].concat(),
                vec![(3, Displacement)],
            ),
            (
                "mov dword [esp+8], imm32, SIB and disp8",
                [&[0xc7, 0x44, 0x24, 0x08][..], &le].concat(),
                vec![(4, Immediate)],
            ),
            (
                "mov dword [eax+0x10], imm32, disp8",
                [&[0xc7, 0x40, 0x10][..], &le].concat(),
                vec![(3, Immediate)],
            ),
            (
                "mov dword [esp+disp32], imm32, SIB",
                [&[0xc7, 0x84, 0x24][..], &le, &le].concat(),
                vec![(3, Displacement), (7, Immediate)],
            ),
            (
                "mov eax, [eax*4+disp32], SIB without base",
                [&[0x8b, 0x04, 0x85][..], &le].concat(),
                vec![(3, Displacement)],
            ),
            (
                "cmp dword [disp32], imm32",
                [&[0x81, 0x3d][..], &le, &le].concat(),
                vec![(2, Displacement), (6, Immediate)],
            ),
            (
                "cmp dword [disp32], imm8",
                [&[0x83, 0x3d][..], &le, &[0x05]].concat(),
                vec![(2, Displacement)],
            ),
            (
                "imul eax, [disp32], imm8",
                [&[0x6b, 0x05][..], &le, &[0x05]].concat(),
                vec![(2, Displacement)],
            ),
            (
                "imul eax, eax, imm32",
                [&[0x69, 0xc0][..], &le].concat(),
                vec![(2, Immediate)],
            ),
            (
                "lea eax, [eax+disp32]",
                [&[0x8d, 0x80][..], &le].concat(),
                vec![(2, Displacement)],
            ),
            (
                "movzx eax, byte [disp32]",
                [&[0x0f, 0xb6, 0x05][..], &le].concat(),
                vec![(3, Displacement)],
            ),
            (
                "ds: mov dword [disp32], imm32 with a segment prefix",
                [&[0x3e, 0xc7, 0x05][..], &le, &le].concat(),
                vec![(3, Displacement), (7, Immediate)],
            ),
            (
                "movdqa xmm0, [disp32]",
                [&[0x66, 0x0f, 0x6f, 0x05][..], &le].concat(),
                vec![(4, Displacement)],
            ),
            // A byte after the displacement that is not an immediate operand:
            // the 3DNow! opcode suffix (0x9a, pfsub) and the VEX is4 register
            // (0x30, xmm3). With every byte of the displacement equal to that
            // byte, the four bytes one past the field read the same value.
            (
                "pfsub mm0, [disp32], 3DNow! suffix",
                vec![0x0f, 0x0f, 0x05, 0x9a, 0x9a, 0x9a, 0x9a, 0x9a],
                vec![(3, Displacement)],
            ),
            (
                "vblendvps xmm0, xmm1, [disp32], xmm3, is4",
                vec![0xc4, 0xe3, 0x71, 0x4a, 0x05, 0x30, 0x30, 0x30, 0x30, 0x30],
                vec![(5, Displacement)],
            ),
        ];
        for (name, bytes, fields) in cases {
            let instruction = crate::x86::decode_bytes(&bytes, Va(0x0040_1000))
                .unwrap_or_else(|error| panic!("{name}: {error:?}"));
            assert_eq!(usize::from(instruction.len), bytes.len(), "{name}");
            for offset in 1..instruction.len {
                let at = usize::from(offset);
                let read = bytes
                    .get(at..at + 4)
                    .map(|four| u32::from_le_bytes(four.try_into().unwrap()));
                let confirmed = operand_at(&instruction, offset)
                    .filter(|encoded| Some(encoded.value) == read)
                    .map(|encoded| encoded.field);
                let expected = fields
                    .iter()
                    .find(|&&(field_offset, _)| field_offset == offset)
                    .map(|&(_, field)| field);
                assert_eq!(confirmed, expected, "{name}, offset {offset}");
            }
        }
    }
}
