//! Claims that a command may present about an address.
//!
//! This module is the only place that decides what the evidence of the
//! [`Locator`](crate::locate::Locator) allows a command to state. Every
//! consumer (`str`, `calls`, `case`) reads an [`AddressClaim`] and never the
//! raw `Owner` or `DecodedAt` to decide what to assert or to drop. A consumer
//! of whole flows, such as `fingerprint`, reads [`flow_doubt`], the same rule
//! applied to one flow without the evidence of a start.
//!
//! A claim has two independent axes. The site axis depends on what a scan
//! found at the address. For a branch or any other site where an instruction
//! must start, [`SiteClaim`] says whether one starts there, and lying inside
//! another instruction is what may drop the site. For the operand of a
//! reference to data, the address lies inside the instruction that reads it
//! by construction, so [`OperandClaim`] confirms that instruction (its start,
//! length and the field at the address that encodes the target) and never
//! drops the site. The owner axis ([`OwnerClaim`]) says which start holds the
//! address and how strongly that start is the function. A positive answer on
//! one axis never waits for the other, and not proving that an owner is
//! exclusive never erases the evidence that it reaches the address.
//!
//! # Evidence
//!
//! Only an exact flow gives positive evidence. A flow is exact when it is
//! `Complete`, its overlap resolution is `Exact`, the Locator holds it
//! reliable and it followed every path it took (no [`Unsettled`] cause). A
//! partial flow (a quota of its own, recovery rounds, cache thrash, a
//! structural conflict, an invalid instruction), a flow of the greedy
//! fallback, a failed flow and a flow with a path left open ([`opens`]) are
//! weak. A weak flow is evidence of what it holds and never proof, so it
//! never reaches an owner, confirms a site or drops one. It still counts
//! against a claim, as a conflict, as a contest or as a reason not to drop.
//!
//! The evidence of one address is what every examined candidate says about
//! it, gathered first and decided together. A candidate may hold the address
//! in a block (an instruction starts there, or it lies inside one), in table
//! data it recognized, or in the stub of an exception frame it recognized,
//! which the flow pushes as a handler address and does not decode. A stub is
//! structural evidence, not reach. The flow of the frame holds the stub as
//! part of its function ([`Link::FrameStub`]), and the stub start is an
//! instruction start, since the opening pushes it as code. A site at the stub
//! start is confirmed only when the instruction decoded there is a direct
//! near `jmp` or `call` whose target is the target that a branch scan read
//! at the site ([`SiteProof::FrameStub`] keeps it). The check compares the
//! decoding of the stub start with the target of the query. Since both read
//! the same bytes, it fails only when the query took its target from
//! elsewhere, and it proves that a direct branch to that target is the
//! instruction there, not that a path reaches it. A query without a target
//! confirms no stub start ([`StubCheck::TargetUnchecked`]). An exact flow
//! that starts an instruction at a branch site decoded the bytes that the
//! scan read, so that instruction needs no such check. Being in a stub
//! confirms no other address of it.
//!
//! # Exclusivity
//!
//! An owner is exclusive only relative to what the analysis knows. The
//! competitors are the starts of the `CodeIndex` before the address in its
//! section and within `FlowOptions::LOCATE.max_span` (256 KiB), the farthest
//! a flow reaches. A function whose start is not in the index is never
//! excluded. The Locator examines the nearest `MAX_CANDIDATES` of them, so a
//! start left out of that window keeps exclusivity unknown, whatever its
//! strength. Among the examined ones, only starts with evidence at least as
//! strong as the owner compete ([`Strength`]), and a competitor is excluded
//! only when its flow does not hold the address and is settled, reliable and
//! exhaustive (`Flow::exhaustive`, no trap, no frame transition of a frame it
//! does not hold and no branch left unresolved other than a call or a tail
//! jump), as `DecodedAt::Absent` requires, or when its start decodes no
//! instruction at all. A flow that knows of code at the address that it does
//! not explore does not exclude itself either. When
//! exclusivity is not proven, the owner stays [`OwnerClaim::Reached`] with the
//! first [`Gap`] that kept it unproven. So does the owner of an address in a
//! jump table whose entry carries no relocation ([`Gap::TableEnd`], below).
//!
//! # Omission
//!
//! Dropping a site found by a byte scan needs more than confirming one. A
//! site is dropped ([`SiteClaim::InsideInstruction`], [`SiteClaim::InsideData`])
//! only when an exact flow holds it inside an instruction or table, every
//! other examined candidate of any strength either holds it the same way
//! with an exact flow or is excluded as above (settled, reliable, exhaustive
//! and not holding it), every one was analyzed, no flow of any quality starts
//! an instruction
//! there, holds the address in a recognized stub or knows of code there that
//! it does not explore, and the window left no start out. The size of a jump
//! table comes from the nearest bound of the selector, which may admit entries
//! past its end. So its bytes drop a site only where each entry carries a
//! relocation, which no instruction starts in. The index table never does, nor
//! does the address table in an image without relocations ([`Gap::TableEnd`]).
//! The code that entries past the end reach is not told apart from the rest of
//! the flow, and with relocations they may be the entries of the table that
//! follows.
//! Any doubt keeps the site, marked as unverified with its reason.
//!
//! # Budget
//!
//! A quota that refused the address itself, or any of its candidates, is kept
//! in [`AddressClaim::refusal`], whatever the axes say, so the batches stop
//! there. Positive evidence that the address already had stays in the claim
//! with the refusal as the reason why nothing more is proven.
//!
//! A quota of the budget can also weaken the flow of a candidate without
//! refusing it. A per-flow quota (`flow_work`, `single_flow_bytes`) leaves
//! the flow partial, and a work quota during the overlap resolution leaves
//! it to the greedy fallback. That flow is weak as any other, but under a
//! larger budget it could be exact and say something else, so
//! [`AddressClaim::weakened`] keeps the first such quota. The structural
//! limits of a flow (instructions, blocks, edges, span, recovery rounds,
//! overlap repairs, exception depth) and of its tables do not depend on the budget
//! and do not count ([`budget_cause`]). The one that ended the search for the jump at
//! the address, cut short a flow or refused its extension is in
//! [`AddressClaim::limit`].

use crate::Va;
use crate::cfg::{
    CfgResource, DataKind, Flow, FlowFailure, FlowStatus, OverlapResolution, PartialReason,
    UnresolvedEdge, UnresolvedReason,
};
use crate::code_index::{FunctionStart, StartEvidence};
use crate::locate::{self, Coverage, Exhaustion, MAX_CANDIDATES, Place, Strength, Via};

mod holders;
pub(crate) use holders::HolderQuery;
pub use holders::{Holder, Holders, Reading};

/// Whether an unresolved reference leaves a path whose code the flow did
/// not follow. A tail jump to another function, a far branch, a target
/// outside file-backed code or outside the image (`Near16`) and an invalid
/// instruction end their path. The references also hold unresolved calls,
/// `Indirect` among them, which return to the next instruction. Every other
/// reason, an unknown or rejected target, may lead on.
pub fn opens(reason: UnresolvedReason) -> bool {
    !matches!(
        reason,
        UnresolvedReason::TargetFunction
            | UnresolvedReason::FarBranch
            | UnresolvedReason::OutsideCode
            | UnresolvedReason::Unbacked
            | UnresolvedReason::Near16
            | UnresolvedReason::Indirect
            | UnresolvedReason::InvalidInstruction
    )
}

/// Whether a limit that no budget changes left the path of `edge` open.
pub(crate) fn left_by_a_limit(edge: &UnresolvedEdge) -> bool {
    edge.limit.is_some() || edge.reason == UnresolvedReason::Deferred
}

/// The quota of the budget that weakened a flow with this status and
/// overlap resolution, `None` when the flow is exact or its weakness does
/// not depend on the budget. The greedy fallback runs when the exact
/// resolution runs out of work, which counts as the work of the flow.
pub fn budget_cause(status: FlowStatus, resolution: OverlapResolution) -> Option<Exhaustion> {
    match status {
        FlowStatus::Partial(PartialReason::Resource(resource)) if is_budget(resource) => {
            Some(Exhaustion::Cfg(resource))
        }
        FlowStatus::Partial(PartialReason::CacheThrash) => {
            Some(Exhaustion::Cfg(CfgResource::RetainedMemory))
        }
        _ if resolution == OverlapResolution::Greedy => {
            Some(Exhaustion::Cfg(CfgResource::FlowWork))
        }
        _ => None,
    }
}

/// The limit of a single flow that no budget changes that ended one with `status`.
/// The status names the span also for what is before the start or in another
/// section, where a longer one would not go, so the references say whether it
/// ended the flow ([`crate::cfg::UnresolvedEdge::limit`]).
pub(crate) fn fixed_limit(status: FlowStatus) -> Option<CfgResource> {
    match status {
        FlowStatus::Partial(PartialReason::Resource(resource))
            if !is_budget(resource) && resource != CfgResource::Span =>
        {
            Some(resource)
        }
        _ => None,
    }
}

/// Whether `cause` is a limit of a flow or of its tables that no budget changes.
pub fn is_fixed(cause: Exhaustion) -> bool {
    matches!(cause, Exhaustion::Cfg(resource) if !is_budget(resource))
}

/// Whether `resource` is a quota of the budget ([`crate::cfg::CfgLimits`] or
/// the parent budget) rather than a fixed structural limit of a flow.
fn is_budget(resource: CfgResource) -> bool {
    match resource {
        CfgResource::SessionWork
        | CfgResource::FlowWork
        | CfgResource::ParentWork
        | CfgResource::ParentMemory
        | CfgResource::TempMemory
        | CfgResource::RetainedMemory
        | CfgResource::LiveMemory
        | CfgResource::Redecode
        | CfgResource::SingleFlow
        | CfgResource::Dataflow => true,
        CfgResource::Instructions
        | CfgResource::Blocks
        | CfgResource::Edges
        | CfgResource::Span
        | CfgResource::RecoveryRounds
        | CfgResource::ExceptionDepth
        | CfgResource::BoundSearch
        | CfgResource::TableEntries
        | CfgResource::OverlapRepairs
        | CfgResource::BlockInstructions
        | CfgResource::OnEntries
        | CfgResource::AddressSearch => false,
    }
}

/// Why a flow did not settle what it would say about an address.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Unsettled {
    /// A quota of the flow stopped it.
    Quota(CfgResource),
    /// The exact overlap resolution ran out of work and the greedy fallback
    /// chose the instructions.
    Greedy,
    /// The flow cache evicted entries faster than they were used.
    CacheThrash,
    /// The flow left a path it did not follow. `edge` is the reason of its
    /// first open reference, `None` when only the status shows the path.
    OpenPath { edge: Option<UnresolvedReason> },
    /// The flow failed for a reason other than an invalid start.
    Failed(FlowFailure),
}

impl Unsettled {
    /// Whether the flow behind `via`, whose first open reference has the
    /// reason `open`, left the address undecided.
    pub fn of(via: &Via, open: Option<UnresolvedReason>) -> Option<Self> {
        if via.overlap_resolution == OverlapResolution::Greedy {
            return Some(Self::Greedy);
        }
        match via.status {
            FlowStatus::Partial(PartialReason::Resource(resource)) => Some(Self::Quota(resource)),
            FlowStatus::Partial(PartialReason::CacheThrash) => Some(Self::CacheThrash),
            // An invalid start decodes nothing, so its flow covers nothing.
            FlowStatus::Failed(FlowFailure::InvalidStart) => None,
            FlowStatus::Failed(failure) => Some(Self::Failed(failure)),
            // The status keeps only the first cause, so an open path may
            // show only in the references.
            FlowStatus::Partial(
                PartialReason::UnresolvedTarget | PartialReason::StructuralConflict,
            ) => Some(Self::OpenPath { edge: open }),
            FlowStatus::Complete | FlowStatus::Partial(PartialReason::InvalidInstruction) => {
                open.map(|edge| Self::OpenPath { edge: Some(edge) })
            }
        }
    }
}

/// Why the flow of a candidate is weak, so that it gives no positive
/// evidence.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Weakness {
    /// The greedy fallback chose its instructions.
    Greedy,
    /// It stopped before following every path, by a quota of its own,
    /// recovery rounds, cache thrash, a structural cause or a failure.
    Partial { status: FlowStatus },
    /// It left a path open. `edge` is the reason of its first open
    /// reference, `None` when only the status shows the path.
    OpenPath { edge: Option<UnresolvedReason> },
    /// It is complete and settled, but the Locator does not let it answer
    /// alone (an invalid instruction among its references).
    Unreliable { status: FlowStatus },
}

impl Weakness {
    /// The quota or the limit of a flow that the weakness comes from, `None`
    /// when it comes from the code.
    pub fn limit(&self) -> Option<Exhaustion> {
        match *self {
            Self::Greedy => Some(Exhaustion::Cfg(CfgResource::FlowWork)),
            Self::Partial {
                status: FlowStatus::Partial(PartialReason::Resource(resource)),
            } => Some(Exhaustion::Cfg(resource)),
            Self::Partial { status } => budget_cause(status, OverlapResolution::Exact),
            Self::OpenPath { .. } | Self::Unreliable { .. } => None,
        }
    }
}

/// Why the search for candidates of an address ended.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Stop {
    /// `MAX_CANDIDATES` starts were examined and another start of the
    /// section lies within the span before them.
    Window,
    /// Every start of the section within the span was examined.
    Span,
}

/// How an owner holds an address.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Link {
    /// A block or a table of its exact flow holds the address, reached by
    /// the CFG.
    Flow,
    /// The address lies in the stub of an exception frame that its exact
    /// flow recognized. The flow does not decode the stub, so this is a
    /// structural association with the frame, not reach. `handler` is where
    /// the stub starts.
    FrameStub { handler: Va },
}

/// How an exclusive owner was proven.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Exclusion {
    /// The window held every start within the span, and every competitor was
    /// settled without holding the address.
    Window,
    /// Reserved for an on-demand proof that builds the flows of the starts
    /// the window left out, with a quota of its own. No claim of this crate
    /// produces it yet, see [`ExclusionRequest`].
    OnDemand,
}

/// Why exclusivity, or the exclusion of every other reading of a site, is
/// not proven. Only the window, an unsettled competitor and a competitor
/// that a quota stopped can be closed by examining more flows. Every other
/// reason (`NotExhaustive`, `StrongerCovers`, `WeakCover`, `ExactCover`,
/// `Unexplored`, `TableEnd`) is known evidence against the claim, which no
/// exclusion can remove.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Gap {
    /// A quota stopped the work for a competing candidate, so what it says
    /// about the address is unknown.
    CompetitorNotAnalyzed { competitor: Va, cause: Exhaustion },
    /// The flow of a competing candidate was not settled, so it could hold
    /// the address too.
    UnsettledCompetitor { competitor: Va, cause: Unsettled },
    /// The window left out another start of the section within the span,
    /// whose flow could reach the address. `farthest` is where the window
    /// ends, every start from it up to the address being examined.
    Window { farthest: Va },
    /// The flow of a competing candidate is settled and does not hold the
    /// address, but it is not exhaustive (a trap, a frame transition of a
    /// frame it does not hold, a branch left unresolved other than a call or
    /// a tail jump, or a reference the Locator does not hold reliable), so a
    /// successor it did not model could reach the address.
    NotExhaustive { competitor: Va },
    /// A stronger candidate holds the address with a weak flow. Owners only.
    StrongerCovers { other: Va },
    /// Another candidate holds the site with a weak flow, or a jump with an
    /// extended flow that was refused. Sites and owners of jumps only.
    WeakCover { other: Va },
    /// Another start holds a jump with an exact flow. No claim gives it, since
    /// it is the doubt that a map of `case` keeps from the answer whose place
    /// it takes.
    ExactCover { other: Va },
    /// Another candidate knows of code at the address that it does not
    /// explore, after a call that does not return, at an unreached
    /// continuation or, for a site, in a recognized stub.
    Unexplored { other: Va },
    /// The address lies in the index or address table at `table` of a jump,
    /// and no relocation shows that the table reaches it.
    TableEnd { table: Va },
}

impl Gap {
    /// Whether an exclusion of more starts could close the gap.
    pub fn is_excludable(&self) -> bool {
        matches!(
            self,
            Gap::CompetitorNotAnalyzed { .. }
                | Gap::UnsettledCompetitor { .. }
                | Gap::Window { .. }
        )
    }
}

/// The function that holds an address, as a command may present it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OwnerClaim {
    /// `start` holds the address with exact evidence, and every start that
    /// could also hold it was excluded (see the module documentation).
    Exclusive {
        start: Va,
        strength: Strength,
        link: Link,
        by: Exclusion,
    },
    /// `start` holds the address with exact evidence, which says nothing
    /// about other starts. `gap` is why exclusivity is unknown.
    Reached {
        start: Va,
        strength: Strength,
        link: Link,
        gap: Gap,
    },
    /// Two examined candidates of the winning strength hold the address.
    /// `reached` counts how many of the two hold it with exact evidence,
    /// `first` being one of them when it is not zero.
    Conflict {
        first: Va,
        second: Va,
        strength: Strength,
        reached: u8,
    },
    /// Only weak flows hold the address. `start` is the strongest, nearest
    /// one, `examined` the candidates and `stop` why the search ended.
    Probable {
        start: Va,
        strength: Strength,
        weakness: Weakness,
        examined: u8,
        stop: Stop,
    },
    /// No examined candidate holds the address. `nearest` is the nearest
    /// candidate start, not checked to reach it, and `limit` the first limit
    /// that cut the flow of a candidate, which could hold it past the cut.
    NotRecovered {
        nearest: Option<Va>,
        limit: Option<Exhaustion>,
        examined: u8,
        stop: Stop,
    },
    /// A quota stopped the work for the address before any exact evidence.
    /// `covered_by` is a candidate whose weak flow held it before.
    NotAnalyzed {
        cause: Exhaustion,
        covered_by: Option<Va>,
    },
    /// The address is not file-backed code.
    NotCode(Place),
}

/// What an on-demand exclusion would have to examine to promote a claim.
/// Every start of the section within the span before `site`, other than
/// `winner`, with evidence at least `floor` (any strength when `None`), must
/// have a settled flow that does not hold the site.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExclusionRequest {
    pub site: Va,
    pub winner: Va,
    pub floor: Option<Strength>,
}

impl OwnerClaim {
    pub fn is_exclusive(&self) -> bool {
        matches!(self, Self::Exclusive { .. })
    }

    /// The start that exact evidence shows to hold the address, exclusive or
    /// not.
    pub fn reached(&self) -> Option<(Va, Link)> {
        match *self {
            Self::Exclusive { start, link, .. } | Self::Reached { start, link, .. } => {
                Some((start, link))
            }
            _ => None,
        }
    }

    /// The starts that the claim names as holding the address, and whether
    /// each one does with exact evidence.
    pub(crate) fn holders(&self) -> [Option<(Va, bool)>; 2] {
        match *self {
            Self::Exclusive { start, .. } | Self::Reached { start, .. } => {
                [Some((start, true)), None]
            }
            Self::Probable { start, .. } => [Some((start, false)), None],
            Self::Conflict {
                first,
                second,
                reached,
                ..
            } => [Some((first, reached > 0)), Some((second, reached > 1))],
            Self::NotRecovered { .. } | Self::NotAnalyzed { .. } | Self::NotCode(_) => [None; 2],
        }
    }

    /// The exclusion that would make a reached owner exclusive, when only
    /// unexamined or unsettled starts keep it unproven.
    pub fn exclusion_request(&self, site: Va) -> Option<ExclusionRequest> {
        match *self {
            Self::Reached {
                start,
                strength,
                gap,
                ..
            } if gap.is_excludable() => Some(ExclusionRequest {
                site,
                winner: start,
                floor: Some(strength),
            }),
            _ => None,
        }
    }
}

/// What confirms that an instruction starts at a site.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SiteProof {
    /// An instruction of the exact flow starts at the site.
    Flow,
    /// The site is `handler`, the start of an exception stub that the exact
    /// flow recognized, and a direct near `jmp` or `call` to `target`
    /// decodes there.
    FrameStub { handler: Va, target: Va },
}

/// Why a stub start does not confirm a site.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StubCheck {
    /// Only a weak flow recognized the frame.
    WeakFlow(Weakness),
    /// The site lies in the stub but not where it starts.
    NotStubStart,
    /// No direct near `jmp` or `call` decodes at the stub start.
    NotDirectBranch,
    /// A quota refused the decoding of the stub start, which the claim keeps
    /// in its refusal too.
    Undecoded(Exhaustion),
    /// The branch at the stub start goes to `target`, not to the target that
    /// the scan read.
    TargetMismatch { target: Va },
    /// A direct branch to `target` decodes at the stub start, but the query
    /// gave no target to check it against.
    TargetUnchecked { target: Va },
}

/// Why a site is kept but not confirmed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SiteDoubt {
    /// The exact flow of `by` holds the site inside `within`, an
    /// instruction (`Coverage::Inside`) or table data (`Coverage::Data`), and
    /// `gap` keeps the omission unproven.
    ProbablyInside { by: Va, within: Coverage, gap: Gap },
    /// The evidence disagrees. An instruction starts at the site in one
    /// reading (a flow or a stub start, of any quality) and an exact flow
    /// holds it inside an instruction or table, or two exact flows hold
    /// different instructions there.
    Conflict { first: Va, second: Va },
    /// Only weak flows hold the site. `start` tells whether one of them
    /// starts an instruction there.
    WeakOnly {
        by: Va,
        weakness: Weakness,
        start: bool,
    },
    /// The site lies in the stub of a frame that `by` recognized, which
    /// starts at `handler`, and the stub does not confirm it.
    Stub {
        handler: Va,
        by: Va,
        check: StubCheck,
    },
    /// No examined candidate holds the site.
    NoCoverage { examined: u8, stop: Stop },
}

/// Whether an instruction starts at a site found by a byte scan, as a command
/// may present it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SiteClaim {
    /// An instruction of `len` bytes starts at the site, by `proof` from the
    /// exact flow of `by`, and no exact flow disagrees. `contested_by` is a
    /// candidate whose weak flow disagrees.
    Confirmed {
        len: u8,
        by: Va,
        proof: SiteProof,
        contested_by: Option<Va>,
    },
    /// The site lies inside the instruction at `start` of the exact flow of
    /// `by`, and the omission is proven. A state that may drop the site.
    InsideInstruction { start: Va, len: u8, by: Va },
    /// The site lies in table data that the exact flow of `by` recognized,
    /// and the omission is proven. A state that may drop the site.
    InsideData {
        start: Va,
        len: u32,
        kind: DataKind,
        by: Va,
    },
    /// The site is kept and marked.
    Unverified(SiteDoubt),
    /// A quota stopped the work for the site before any exact evidence.
    /// `covered_by` is a candidate whose weak flow held it before.
    NotAnalyzed {
        cause: Exhaustion,
        covered_by: Option<Va>,
    },
    /// The site is not file-backed code.
    NotCode(Place),
}

impl SiteClaim {
    /// Whether the claim allows dropping the scan candidate.
    pub fn is_omitted(&self) -> bool {
        matches!(
            self,
            Self::InsideInstruction { .. } | Self::InsideData { .. }
        )
    }

    pub fn is_confirmed(&self) -> bool {
        matches!(self, Self::Confirmed { .. })
    }

    /// The exclusion that would prove the omission of a site that an exact
    /// flow holds inside an instruction, when only unexamined or unsettled
    /// starts keep it unproven.
    pub fn exclusion_request(&self, site: Va) -> Option<ExclusionRequest> {
        match *self {
            Self::Unverified(SiteDoubt::ProbablyInside { by, gap, .. }) if gap.is_excludable() => {
                Some(ExclusionRequest {
                    site,
                    winner: by,
                    floor: None,
                })
            }
            _ => None,
        }
    }
}

/// What an operand site holds, as a command may present it. An operand site
/// is the address of a field inside an instruction, such as the absolute
/// address of a literal that `mov eax, imm32` or `push imm32` loads, so
/// lying inside an instruction is what confirms it, and it is never dropped.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OperandClaim {
    /// The exact flow of `by` holds the instruction at `start`, of `len`
    /// bytes, whose `field` starts at the site and encodes the target of the
    /// query, and no exact flow reads the site otherwise. `contested_by` is
    /// a candidate whose weak flow reads it otherwise, or whose stub holds
    /// it.
    Confirmed {
        start: Va,
        len: u8,
        field: OperandField,
        by: Va,
        contested_by: Option<Va>,
    },
    /// The site is kept and marked.
    Unverified(OperandDoubt),
    /// A quota stopped the work for the site before any exact evidence.
    /// `covered_by` is a candidate whose weak flow held it before.
    NotAnalyzed {
        cause: Exhaustion,
        covered_by: Option<Va>,
    },
    /// The site is not file-backed code.
    NotCode(Place),
}

/// The operand field of an instruction that holds a 32-bit absolute value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OperandField {
    /// A 32-bit immediate, the last field of the encoding.
    Immediate,
    /// A 32-bit memory displacement, or the offset of a `moffs` form, which
    /// comes right before the immediates.
    Displacement,
}

/// Why an operand site is kept but not confirmed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OperandDoubt {
    /// The exact flow of `by` reads the site as `at`, an instruction that
    /// starts there, an instruction with no field at the site that encodes
    /// the target, or table data.
    NotEncoded { by: Va, at: Coverage },
    /// Two exact flows read the site differently, or an exact flow holds it
    /// inside an instruction and a stub of another frame starts there.
    Conflict { first: Va, second: Va },
    /// Only weak flows hold the site. `at` is how the strongest, nearest one
    /// reads it, and `encodes` whether its instruction has a field at the
    /// site that encodes the target.
    WeakOnly {
        by: Va,
        weakness: Weakness,
        at: Coverage,
        encodes: bool,
    },
    /// The site lies in the stub of a frame that `by` recognized, which
    /// starts at `handler` and which no flow decodes.
    Stub { handler: Va, by: Va },
    /// No examined candidate holds the site.
    NoCoverage { examined: u8, stop: Stop },
}

impl OperandClaim {
    pub fn is_confirmed(&self) -> bool {
        matches!(self, Self::Confirmed { .. })
    }
}

/// How a site claim counts in a summary.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SiteLevel {
    /// Confirmed. `by_stub` when only the stub start of a frame confirms it,
    /// a structural association rather than reach.
    Confirmed {
        by_stub: bool,
    },
    /// Proven inside another instruction or table, so it may be dropped.
    Omitted,
    Unverified,
    NotAnalyzed,
    NotCode,
}

/// The site axis of a claim, for an instruction start ([`SiteClaim`]) or an
/// operand ([`OperandClaim`]).
pub trait SiteAxis: Copy {
    /// A site that a quota stopped before any work.
    fn refused(cause: Exhaustion) -> Self;
    /// A site outside file-backed code.
    fn outside(place: Place) -> Self;
    fn level(&self) -> SiteLevel;
    /// Whether the claim denies or disputes that an instruction starts at
    /// the site. A second examination never answers with such a claim.
    fn denies(&self) -> bool;
    /// Whether all that the claim says is that no examined candidate holds
    /// the site, which a quota that cuts a second examination takes back.
    fn uncovered(&self) -> bool;
    /// The quota that kept the site from being analyzed.
    fn unread(&self) -> Option<Exhaustion>;
}

impl SiteAxis for SiteClaim {
    fn refused(cause: Exhaustion) -> Self {
        Self::NotAnalyzed {
            cause,
            covered_by: None,
        }
    }

    fn outside(place: Place) -> Self {
        Self::NotCode(place)
    }

    fn level(&self) -> SiteLevel {
        match self {
            Self::Confirmed { proof, .. } => SiteLevel::Confirmed {
                by_stub: matches!(proof, SiteProof::FrameStub { .. }),
            },
            Self::InsideInstruction { .. } | Self::InsideData { .. } => SiteLevel::Omitted,
            Self::Unverified(_) => SiteLevel::Unverified,
            Self::NotAnalyzed { .. } => SiteLevel::NotAnalyzed,
            Self::NotCode(_) => SiteLevel::NotCode,
        }
    }

    fn denies(&self) -> bool {
        match self {
            Self::InsideInstruction { .. } | Self::InsideData { .. } => true,
            Self::Unverified(doubt) => match doubt {
                SiteDoubt::ProbablyInside { .. } | SiteDoubt::Conflict { .. } => true,
                SiteDoubt::WeakOnly { start, .. } => !start,
                SiteDoubt::Stub { check, .. } => match check {
                    StubCheck::NotStubStart => true,
                    StubCheck::WeakFlow(_)
                    | StubCheck::NotDirectBranch
                    | StubCheck::Undecoded(_)
                    | StubCheck::TargetMismatch { .. }
                    | StubCheck::TargetUnchecked { .. } => false,
                },
                SiteDoubt::NoCoverage { .. } => false,
            },
            Self::Confirmed { .. } | Self::NotAnalyzed { .. } | Self::NotCode(_) => false,
        }
    }

    fn uncovered(&self) -> bool {
        matches!(self, Self::Unverified(SiteDoubt::NoCoverage { .. }))
    }

    fn unread(&self) -> Option<Exhaustion> {
        match *self {
            Self::NotAnalyzed { cause, .. } => Some(cause),
            _ => None,
        }
    }
}

impl SiteAxis for OperandClaim {
    fn refused(cause: Exhaustion) -> Self {
        Self::NotAnalyzed {
            cause,
            covered_by: None,
        }
    }

    fn outside(place: Place) -> Self {
        Self::NotCode(place)
    }

    fn level(&self) -> SiteLevel {
        match self {
            Self::Confirmed { .. } => SiteLevel::Confirmed { by_stub: false },
            Self::Unverified(_) => SiteLevel::Unverified,
            Self::NotAnalyzed { .. } => SiteLevel::NotAnalyzed,
            Self::NotCode(_) => SiteLevel::NotCode,
        }
    }

    /// A reference stays marked whatever the flows say of its operand, so a
    /// second examination denies nothing and only names the owner. Turning
    /// down a reading that does not encode the target would drop the right
    /// owner of the entries of a table in a real function.
    fn denies(&self) -> bool {
        false
    }

    fn uncovered(&self) -> bool {
        matches!(self, Self::Unverified(OperandDoubt::NoCoverage { .. }))
    }

    fn unread(&self) -> Option<Exhaustion> {
        match *self {
            Self::NotAnalyzed { cause, .. } => Some(cause),
            _ => None,
        }
    }
}

/// Both axes of one address, and the quota that refused any of its work.
/// The site axis is [`SiteClaim`] for a site where an instruction must
/// start, a branch found by a scan among them, and [`OperandClaim`] for the
/// operand of a reference to data.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AddressClaim<S = SiteClaim> {
    pub owner: OwnerClaim,
    pub site: S,
    /// The quota that refused the address or one of its candidates, even
    /// when the axes keep evidence obtained before it.
    pub refusal: Option<Exhaustion>,
    /// The first quota that weakened the flow of an examined candidate
    /// without refusing it ([`budget_cause`]). The axes are decided as for
    /// any weak flow, and a command that must not let the budget change its
    /// answer reads this.
    pub weakened: Option<Exhaustion>,
    /// The flow of some examined candidate refused a table for its bound. When
    /// none did, the claims over the extended flows are these ones. In a
    /// session, the candidates of the second examination count even when it
    /// gives no owner.
    pub extendable: bool,
    /// The limit that no budget changes ([`is_fixed`]) that ended the search for
    /// the bound of the jump at the address, or the first one that cut short the
    /// flow of an examined candidate or refused its extension. Under a higher
    /// one that flow could hold the address, even when this one does not. A flow
    /// that holds a jump that it finds no bound for keeps that whatever else it
    /// would follow, so there only the limit of that jump counts.
    pub limit: Option<Exhaustion>,
    /// The first limit of [`Flow::first_limit`] that is all that keeps the flow of an
    /// examined candidate from being exact.
    pub cut: Option<Exhaustion>,
}

impl<S: SiteAxis> AddressClaim<S> {
    /// Whether this claim, of a second examination, may take the place of one
    /// that gave no owner. It may when it gives one, no quota touched it and it denies
    /// nothing that was asked.
    pub(crate) fn adds_an_owner(&self) -> bool {
        matches!(
            self.owner,
            OwnerClaim::Exclusive { .. }
                | OwnerClaim::Reached { .. }
                | OwnerClaim::Conflict { .. }
                | OwnerClaim::Probable { .. }
        ) && self.refusal.is_none()
            && self.weakened.is_none()
            && !self.site.denies()
    }

    /// An address that a quota stopped before any work.
    pub fn not_analyzed(cause: Exhaustion) -> Self {
        Self {
            owner: OwnerClaim::NotAnalyzed {
                cause,
                covered_by: None,
            },
            site: S::refused(cause),
            refusal: Some(cause),
            weakened: None,
            extendable: false,
            limit: None,
            cut: None,
        }
    }

    pub fn not_code(place: Place) -> Self {
        Self {
            owner: OwnerClaim::NotCode(place),
            site: S::outside(place),
            refusal: None,
            weakened: None,
            extendable: false,
            limit: None,
            cut: None,
        }
    }
}

/// A claim, or its owner axis alone, as the second examination changes one
/// that has no owner.
pub(crate) trait Reclaimable: Copy {
    fn owner(&self) -> OwnerClaim;

    /// The claim once a quota kept the second examination of its address
    /// from being made whole, which no longer says that nothing covers it,
    /// on either axis.
    fn cut(self, cause: Exhaustion) -> Self;

    /// Whether the claim gives no owner and says of its site only that
    /// nothing covers it, so that a cut moves its site to not analyzed. An
    /// owner alone counts as such, since it keeps no site.
    fn uncovered(&self) -> bool;

    /// The claim once that examination gives it no owner. `extendable` when it
    /// read a flow that refused a table for its bound, `limit` is the first one that
    /// cut a flow short and `cut` is [`AddressClaim::cut`]. One that keeps none stays
    /// as it is.
    fn read(self, _extendable: bool, _limit: Option<Exhaustion>, _cut: Option<Exhaustion>) -> Self {
        self
    }
}

impl Reclaimable for OwnerClaim {
    fn owner(&self) -> OwnerClaim {
        *self
    }

    fn cut(self, cause: Exhaustion) -> Self {
        Self::NotAnalyzed {
            cause,
            covered_by: None,
        }
    }

    fn uncovered(&self) -> bool {
        matches!(self, Self::NotRecovered { .. })
    }
}

impl<S: SiteAxis> Reclaimable for AddressClaim<S> {
    fn owner(&self) -> OwnerClaim {
        self.owner
    }

    fn cut(mut self, cause: Exhaustion) -> Self {
        if self.uncovered() {
            self.site = S::refused(cause);
        }
        self.owner = self.owner.cut(cause);
        self.refusal = Some(cause);
        self
    }

    fn uncovered(&self) -> bool {
        matches!(self.owner, OwnerClaim::NotRecovered { .. }) && self.site.uncovered()
    }

    fn read(self, extendable: bool, limit: Option<Exhaustion>, cut: Option<Exhaustion>) -> Self {
        Self {
            extendable: self.extendable || extendable,
            limit: self.limit.or(limit),
            cut: self.cut.or(cut),
            ..self
        }
    }
}

/// A site found by a branch scan and the target that the scan read there.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct BranchSite {
    pub site: Va,
    pub target: Va,
}

/// A jump through a table, asked for every start that reaches it.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct JumpSite(pub Va);

/// The site axis of a jump, and which candidates start an instruction there.
/// The owner claim names one start, the strongest, and a bound that rests on
/// the ways into the jump needs all of them.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct JumpClaim {
    pub site: SiteClaim,
    /// The starts whose exact flows do, in the order of the candidates. Only the
    /// ones of one examination hold an address, so there is room for them all.
    pub exact: [Option<Va>; MAX_CANDIDATES],
    /// The first start of which only a weak flow does.
    pub weak: Option<Va>,
    /// The first start whose refused extension does. It is a doubt of the
    /// other starts, and gives no answer of its own.
    pub contested: Option<Va>,
}

impl SiteAxis for JumpClaim {
    fn refused(cause: Exhaustion) -> Self {
        Self {
            site: SiteClaim::refused(cause),
            exact: [None; MAX_CANDIDATES],
            weak: None,
            contested: None,
        }
    }

    fn outside(place: Place) -> Self {
        Self {
            site: SiteClaim::outside(place),
            exact: [None; MAX_CANDIDATES],
            weak: None,
            contested: None,
        }
    }

    fn level(&self) -> SiteLevel {
        self.site.level()
    }

    fn denies(&self) -> bool {
        self.site.denies()
    }

    fn uncovered(&self) -> bool {
        self.site.uncovered()
    }

    fn unread(&self) -> Option<Exhaustion> {
        self.site.unread()
    }
}

/// The address of an operand that a reference scan found, and the target
/// that its bytes encode.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct OperandSite {
    pub site: Va,
    pub target: Va,
}

/// A claim query, the address and what a scan read there, which picks the
/// site axis and how the evidence decides it.
pub(crate) trait ClaimQuery: Copy {
    type Site: SiteAxis;
    fn va(&self) -> Va;
    fn decide(&self, evidence: &Evidence<'_>) -> AddressClaim<Self::Site>;
}

/// A site where an instruction must start, with no branch target.
impl ClaimQuery for Va {
    type Site = SiteClaim;

    fn va(&self) -> Va {
        *self
    }

    fn decide(&self, evidence: &Evidence<'_>) -> AddressClaim {
        decide(evidence, None)
    }
}

impl ClaimQuery for BranchSite {
    type Site = SiteClaim;

    fn va(&self) -> Va {
        self.site
    }

    fn decide(&self, evidence: &Evidence<'_>) -> AddressClaim {
        decide(evidence, Some(self.target))
    }
}

impl ClaimQuery for JumpSite {
    type Site = JumpClaim;

    fn va(&self) -> Va {
        self.0
    }

    fn decide(&self, evidence: &Evidence<'_>) -> AddressClaim<JumpClaim> {
        decide_jump(evidence)
    }
}

impl ClaimQuery for OperandSite {
    type Site = OperandClaim;

    fn va(&self) -> Va {
        self.site
    }

    fn decide(&self, evidence: &Evidence<'_>) -> AddressClaim<OperandClaim> {
        decide_operand(evidence, self.target)
    }
}

/// The operand field of an instruction that starts at an address, and the
/// value it encodes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Encoded {
    pub field: OperandField,
    pub value: u32,
}

/// The first instruction of an exception stub, decoded for an address at
/// the stub start.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum StubStart {
    /// The address is not where the stub starts, so nothing was decoded.
    NotStart,
    /// A direct near `jmp` or `call` of `len` bytes to `target`.
    Branch { len: u8, target: u32 },
    /// No direct near `jmp` or `call` decodes at the stub start.
    Other,
    /// A quota refused the decoding of the stub start. The frame still holds
    /// the stub.
    Undecoded(CfgResource),
}

/// What the flow of one candidate says about an address.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Says {
    Covered(Coverage),
    NotCovered,
    /// Code the flow knows of but does not explore, after a call that does
    /// not return or at an unreached finally continuation.
    Unreached,
    /// In the stub of a frame that the flow recognized, which starts at the
    /// RVA `handler`.
    Stub {
        handler: u32,
        start: StubStart,
    },
    Exhausted(CfgResource),
}

/// One examined candidate of an address.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Candidate {
    pub start: FunctionStart,
    pub via: Via,
    pub reliable: bool,
    /// Reason of the first reference of its flow that leaves a path open.
    pub open: Option<UnresolvedReason>,
    /// Its flow refused a table for its bound.
    pub extendable: bool,
    /// The refused extension of its flow holds the jump at the address.
    pub contested: bool,
    /// The limit that cut its flow short or refused its extension, when a higher
    /// one could change what it says of the address.
    pub limit: Option<CfgResource>,
    /// The limit ended the search for the bound of the jump at the address.
    pub of_the_jump: bool,
    /// [`Flow::first_limit`], also behind another reason.
    pub cut: Option<CfgResource>,
    /// Something in the code leaves a path of its flow open whatever the limits are.
    pub besides: bool,
    pub says: Says,
    /// The operand field of the instruction that holds the address inside
    /// it (`Coverage::Inside`) when that field starts at the address.
    pub operand: Option<Encoded>,
}

/// Everything known about one address, the candidates nearest first.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Evidence<'c> {
    pub va: Va,
    pub base: u64,
    pub place: Place,
    /// A quota refused the address before any candidate.
    pub refused: Option<Exhaustion>,
    /// The window left another start of the section out within the span.
    pub cut: bool,
    /// Where the window ends, when not at the farthest candidate.
    pub limit: Option<Va>,
    /// The image has a relocation directory, so every entry of a recognized
    /// address table carries a relocation.
    pub relocated: bool,
    pub candidates: &'c [Candidate],
}

/// Why `candidate` gives no positive evidence, `None` when its flow is
/// exact.
fn weakness(candidate: &Candidate) -> Option<Weakness> {
    weakness_of(&candidate.via, candidate.open, candidate.reliable)
}

/// Why the flow behind `via`, with `open` the reason of its first reference
/// that leaves a path open and `reliable` what the Locator holds of it, gives
/// no positive evidence, `None` when it is exact.
fn weakness_of(via: &Via, open: Option<UnresolvedReason>, reliable: bool) -> Option<Weakness> {
    match Unsettled::of(via, open) {
        Some(Unsettled::Greedy) => Some(Weakness::Greedy),
        Some(Unsettled::OpenPath { edge }) => Some(Weakness::OpenPath { edge }),
        Some(Unsettled::Quota(_) | Unsettled::CacheThrash | Unsettled::Failed(_)) => {
            Some(Weakness::Partial { status: via.status })
        }
        None if via.status != FlowStatus::Complete => {
            Some(Weakness::Partial { status: via.status })
        }
        None if !reliable => Some(Weakness::Unreliable { status: via.status }),
        None => None,
    }
}

/// Why a whole flow, read alone, does not prove what it holds.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FlowDoubt {
    /// A quota shared with the rest of the session stopped the flow, so what
    /// it holds depends on the work done before it.
    Budget(CfgResource),
    /// The flow is weak under the rule of every claim.
    Weak(Weakness),
}

/// Whether `flow` proves its own instructions, for a consumer that reads a
/// whole flow rather than one address, such as a fingerprint. The rule is
/// the one of a candidate, so the flow is exact only when it is `Complete`,
/// its overlap resolution is `Exact`, the Locator would hold it reliable and
/// it followed every path it took. `None` when it is exact.
pub fn flow_doubt(flow: &Flow) -> Option<FlowDoubt> {
    let reliable = match locate::reliable_alone(flow) {
        Ok(reliable) => reliable,
        Err(resource) => return Some(FlowDoubt::Budget(resource)),
    };
    let via = Via {
        flow: flow.key,
        evidence: StartEvidence::empty(),
        status: flow.status,
        exhaustive: false,
        overlap_resolution: flow.overlap_resolution,
    };
    let open = flow
        .unresolved
        .iter()
        .map(|edge| edge.reason)
        .find(|&reason| opens(reason));
    weakness_of(&via, open, reliable).map(FlowDoubt::Weak)
}

fn exact(candidate: &Candidate) -> bool {
    weakness(candidate).is_none()
}

/// Whether `candidate` shows that no path it models from its start reaches
/// the address. It does not hold the address, and its flow is settled,
/// reliable and exhaustive, or its start decodes nothing.
fn excludes(candidate: &Candidate) -> bool {
    let via = &candidate.via;
    candidate.says == Says::NotCovered
        && (via.status == FlowStatus::Failed(FlowFailure::InvalidStart)
            || (via.exhaustive
                && candidate.reliable
                && Unsettled::of(via, candidate.open).is_none()))
}

/// The gap that a competitor which holds no reading of the address leaves,
/// when it does not exclude itself. A quota that stopped it is reported
/// apart.
fn open_competitor(candidate: &Candidate) -> Option<Gap> {
    let competitor = candidate.start.va;
    if let Some(cause) = Unsettled::of(&candidate.via, candidate.open) {
        return Some(Gap::UnsettledCompetitor { competitor, cause });
    }
    match candidate.says {
        Says::Unreached => Some(Gap::Unexplored { other: competitor }),
        Says::NotCovered if !excludes(candidate) => Some(Gap::NotExhaustive { competitor }),
        _ => None,
    }
}

fn strength(candidate: &Candidate) -> Strength {
    Strength::of(candidate.start.evidence)
}

impl Evidence<'_> {
    fn stop(&self) -> Stop {
        if self.cut { Stop::Window } else { Stop::Span }
    }

    fn examined(&self) -> u8 {
        self.candidates.len() as u8
    }

    fn handler(&self, rva: u32) -> Va {
        Va(self.base + u64::from(rva))
    }

    /// The first quota that stopped a candidate.
    fn exhausted(&self) -> Option<(Va, Exhaustion)> {
        self.candidates
            .iter()
            .find_map(|candidate| match candidate.says {
                Says::Exhausted(resource) => Some((candidate.start.va, Exhaustion::Cfg(resource))),
                _ => None,
            })
    }

    /// The quota that refused the decoding of a stub start, which leaves
    /// what the frame says about the address in place.
    fn undecoded(&self) -> Option<Exhaustion> {
        self.candidates
            .iter()
            .find_map(|candidate| match candidate.says {
                Says::Stub {
                    start: StubStart::Undecoded(resource),
                    ..
                } => Some(Exhaustion::Cfg(resource)),
                _ => None,
            })
    }

    fn refusal(&self) -> Option<Exhaustion> {
        self.refused
            .or_else(|| self.exhausted().map(|(_, cause)| cause))
            .or_else(|| self.undecoded())
    }

    /// The first quota that weakened the flow of a candidate.
    fn weakened(&self) -> Option<Exhaustion> {
        self.candidates.iter().find_map(|candidate| {
            budget_cause(candidate.via.status, candidate.via.overlap_resolution)
        })
    }

    fn extendable(&self) -> bool {
        self.candidates.iter().any(|candidate| candidate.extendable)
    }

    /// The limit of the jump at the address, or the first one that cut a candidate
    /// short.
    fn limit(&self) -> Option<Exhaustion> {
        let of_the_jump = |candidate: &&Candidate| candidate.of_the_jump;
        let jump = self.candidates.iter().find(of_the_jump);
        let mut candidates = jump.into_iter().chain(self.candidates);
        candidates
            .find_map(|candidate| candidate.limit)
            .map(Exhaustion::Cfg)
    }

    /// [`AddressClaim::cut`].
    fn cut_flow(&self) -> Option<Exhaustion> {
        let mut candidates = self.candidates.iter();
        candidates
            .find_map(|candidate| candidate.cut.filter(|_| !candidate.besides))
            .map(Exhaustion::Cfg)
    }

    /// The first start whose extended flow was refused and holds the jump.
    fn contested(&self) -> Option<Va> {
        let mut candidates = self.candidates.iter();
        let first = candidates.find(|candidate| candidate.contested)?;
        Some(first.start.va)
    }

    /// How `candidate` holds the address, when its flow is exact.
    fn link(&self, candidate: &Candidate) -> Option<Link> {
        if !exact(candidate) {
            return None;
        }
        match candidate.says {
            Says::Covered(_) => Some(Link::Flow),
            Says::Stub { handler, .. } => Some(Link::FrameStub {
                handler: self.handler(handler),
            }),
            _ => None,
        }
    }

    /// The first obstacle to the exclusion of every competitor of `winner`
    /// with evidence at least `floor`, or that needs its caller. The latter
    /// are only examined the second time, and compete whatever their
    /// evidence.
    fn gap(&self, winner: Va, floor: Strength) -> Option<Gap> {
        let competitors = self.candidates.iter().filter(|candidate| {
            candidate.start.va != winner
                && (strength(candidate) >= floor || candidate.start.needs_its_caller())
        });
        let mut open = None;
        for candidate in competitors {
            if let Says::Exhausted(resource) = candidate.says {
                return Some(Gap::CompetitorNotAnalyzed {
                    competitor: candidate.start.va,
                    cause: Exhaustion::Cfg(resource),
                });
            }
            if open.is_none() {
                open = open_competitor(candidate);
            }
        }
        open.or_else(|| self.window(winner))
    }

    fn window(&self, winner: Va) -> Option<Gap> {
        let farthest = self
            .limit
            .or_else(|| self.candidates.last().map(|candidate| candidate.start.va))
            .unwrap_or(winner);
        self.cut.then_some(Gap::Window { farthest })
    }

    fn owner(&self) -> OwnerClaim {
        if let Some(cause) = self.refused {
            return OwnerClaim::NotAnalyzed {
                cause,
                covered_by: None,
            };
        }
        let holds =
            |candidate: &Candidate| matches!(candidate.says, Says::Covered(_) | Says::Stub { .. });
        let reaching = || {
            self.candidates
                .iter()
                .filter_map(|candidate| self.link(candidate).map(|link| (candidate, link)))
        };
        if let Some(top) = reaching().map(|(candidate, _)| strength(candidate)).max() {
            let (winner, link) = reaching()
                .find(|(candidate, _)| strength(candidate) == top)
                .expect("the strongest reaching candidate");
            let start = winner.start.va;
            let others = || {
                self.candidates
                    .iter()
                    .filter(move |candidate| candidate.start.va != start && holds(candidate))
            };
            if let Some(other) = others().find(|candidate| strength(candidate) == top) {
                return OwnerClaim::Conflict {
                    first: start,
                    second: other.start.va,
                    strength: top,
                    reached: 1 + u8::from(self.link(other).is_some()),
                };
            }
            // Stronger candidates that hold the address have weak flows, or
            // they would have won.
            let gap = match others().find(|candidate| strength(candidate) > top) {
                Some(other) => Some(Gap::StrongerCovers {
                    other: other.start.va,
                }),
                None => (self.contested().map(|other| Gap::WeakCover { other }))
                    .or_else(|| self.gap(start, top))
                    .or_else(|| self.table_end(winner)),
            };
            return match gap {
                Some(gap) => OwnerClaim::Reached {
                    start,
                    strength: top,
                    link,
                    gap,
                },
                None => OwnerClaim::Exclusive {
                    start,
                    strength: top,
                    link,
                    by: Exclusion::Window,
                },
            };
        }
        let holding = || self.candidates.iter().filter(|candidate| holds(candidate));
        let top = holding().map(strength).max();
        let first = top.and_then(|top| holding().find(|candidate| strength(candidate) == top));
        if let Some((_, cause)) = self.exhausted() {
            return OwnerClaim::NotAnalyzed {
                cause,
                covered_by: first.map(|candidate| candidate.start.va),
            };
        }
        if let Some(first) = first {
            if let Some(second) = holding().find(|other| {
                other.start.va != first.start.va && strength(other) == strength(first)
            }) {
                return OwnerClaim::Conflict {
                    first: first.start.va,
                    second: second.start.va,
                    strength: strength(first),
                    reached: 0,
                };
            }
            return OwnerClaim::Probable {
                start: first.start.va,
                strength: strength(first),
                weakness: weakness(first).expect("only weak flows hold the address"),
                examined: self.examined(),
                stop: self.stop(),
            };
        }
        OwnerClaim::NotRecovered {
            nearest: self.candidates.first().map(|candidate| candidate.start.va),
            limit: (self.candidates.iter()).find_map(|candidate| weakness(candidate)?.limit()),
            examined: self.examined(),
            stop: self.stop(),
        }
    }

    /// The instruction that `candidate` starts at the site, with its proof,
    /// from any flow. A stub start proves one only when the branch decoded
    /// there goes to `target`, the target that a scan read at the site.
    fn start_at(&self, candidate: &Candidate, target: Option<Va>) -> Option<(u8, SiteProof)> {
        match candidate.says {
            Says::Covered(Coverage::Start { len }) => Some((len, SiteProof::Flow)),
            Says::Stub {
                handler,
                start:
                    StubStart::Branch {
                        len,
                        target: decoded,
                    },
            } if target == Some(Va(u64::from(decoded))) => Some((
                len,
                SiteProof::FrameStub {
                    handler: self.handler(handler),
                    target: Va(u64::from(decoded)),
                },
            )),
            _ => None,
        }
    }

    /// Whether `candidate` puts an instruction start at the site in any
    /// reading, including a stub start whose instruction did not check.
    fn any_start(&self, candidate: &Candidate) -> bool {
        match candidate.says {
            Says::Covered(Coverage::Start { .. }) => true,
            Says::Stub { handler, .. } => self.handler(handler) == self.va,
            _ => false,
        }
    }

    /// The instruction or table that holds the site inside it in the flow of
    /// `candidate`, as the claim that would drop the site.
    fn inside(candidate: &Candidate) -> Option<SiteClaim> {
        let by = candidate.start.va;
        match candidate.says {
            Says::Covered(Coverage::Inside { start, len }) => {
                Some(SiteClaim::InsideInstruction { start, len, by })
            }
            Says::Covered(Coverage::Data { start, len, kind }) => Some(SiteClaim::InsideData {
                start,
                len,
                kind,
                by,
            }),
            _ => None,
        }
    }

    /// The site axis of an address where an instruction must start, with
    /// `target`, when known, the branch target that a scan read there.
    fn site(&self, target: Option<Va>) -> SiteClaim {
        if let Some(cause) = self.refused {
            return SiteClaim::NotAnalyzed {
                cause,
                covered_by: None,
            };
        }
        let exact_starts = || {
            self.candidates
                .iter()
                .filter(|candidate| exact(candidate))
                .filter_map(|candidate| {
                    self.start_at(candidate, target)
                        .map(|found| (candidate, found))
                })
        };
        let exact_inside = || {
            self.candidates
                .iter()
                .filter(|candidate| exact(candidate))
                .filter_map(|candidate| Self::inside(candidate).map(|found| (candidate, found)))
        };
        // A start that an exact flow decodes is the best proof, before one
        // that only the stub shows.
        let best = exact_starts()
            .find(|(_, (_, proof))| *proof == SiteProof::Flow)
            .or_else(|| exact_starts().next());
        if let Some((first, (len, proof))) = best {
            let other = exact_inside()
                .map(|(candidate, _)| candidate)
                .chain(
                    exact_starts()
                        .filter(|(_, (other, _))| *other != len)
                        .map(|(candidate, _)| candidate),
                )
                .next();
            if let Some(other) = other {
                return SiteClaim::Unverified(SiteDoubt::Conflict {
                    first: first.start.va,
                    second: other.start.va,
                });
            }
            let contested_by = self
                .candidates
                .iter()
                .filter(|candidate| !exact(candidate))
                .find(|candidate| {
                    Self::inside(candidate).is_some()
                        || matches!(self.start_at(candidate, target), Some((other, _)) if other != len)
                })
                .map(|candidate| candidate.start.va);
            return SiteClaim::Confirmed {
                len,
                by: first.start.va,
                proof,
                contested_by,
            };
        }
        if let Some((first, dropped)) = exact_inside().next() {
            let same = |a: SiteClaim, b: SiteClaim| match (a, b) {
                (
                    SiteClaim::InsideInstruction { start, len, .. },
                    SiteClaim::InsideInstruction {
                        start: other,
                        len: other_len,
                        ..
                    },
                ) => start == other && len == other_len,
                (
                    SiteClaim::InsideData { start, len, .. },
                    SiteClaim::InsideData {
                        start: other,
                        len: other_len,
                        ..
                    },
                ) => start == other && len == other_len,
                _ => false,
            };
            let other = exact_inside()
                .find(|(_, other)| !same(dropped, *other))
                .map(|(candidate, _)| candidate)
                .or_else(|| {
                    self.candidates
                        .iter()
                        .find(|candidate| self.any_start(candidate))
                });
            if let Some(other) = other {
                return SiteClaim::Unverified(SiteDoubt::Conflict {
                    first: first.start.va,
                    second: other.start.va,
                });
            }
            let by = first.start.va;
            let Says::Covered(within) = first.says else {
                unreachable!("an inside reading is a coverage")
            };
            return match self.omission_gap(by).or_else(|| self.table_end(first)) {
                Some(gap) => SiteClaim::Unverified(SiteDoubt::ProbablyInside { by, within, gap }),
                None => dropped,
            };
        }
        let covering = self
            .candidates
            .iter()
            .find(|candidate| matches!(candidate.says, Says::Covered(_)));
        if let Some((_, cause)) = self.exhausted() {
            return SiteClaim::NotAnalyzed {
                cause,
                covered_by: covering.map(|candidate| candidate.start.va),
            };
        }
        let stub = |at_start: bool| {
            self.candidates
                .iter()
                .find_map(|candidate| match candidate.says {
                    Says::Stub { handler, start }
                        if (self.handler(handler) == self.va) == at_start =>
                    {
                        Some((candidate, self.handler(handler), start))
                    }
                    _ => None,
                })
        };
        if let Some((candidate, handler, start)) = stub(true) {
            // An exact flow whose stub start checked already confirmed the
            // site, so here the instruction did not.
            let check = match (weakness(candidate), start) {
                (Some(weakness), _) => StubCheck::WeakFlow(weakness),
                (None, StubStart::Undecoded(resource)) => {
                    StubCheck::Undecoded(Exhaustion::Cfg(resource))
                }
                (
                    None,
                    StubStart::Branch {
                        target: decoded, ..
                    },
                ) => {
                    let decoded = Va(u64::from(decoded));
                    match target {
                        None => StubCheck::TargetUnchecked { target: decoded },
                        Some(_) => StubCheck::TargetMismatch { target: decoded },
                    }
                }
                (None, StubStart::NotStart | StubStart::Other) => StubCheck::NotDirectBranch,
            };
            return SiteClaim::Unverified(SiteDoubt::Stub {
                handler,
                by: candidate.start.va,
                check,
            });
        }
        if let Some(candidate) = covering {
            return SiteClaim::Unverified(SiteDoubt::WeakOnly {
                by: candidate.start.va,
                weakness: weakness(candidate).expect("only weak flows hold the site"),
                start: self.candidates.iter().any(|candidate| {
                    matches!(candidate.says, Says::Covered(Coverage::Start { .. }))
                }),
            });
        }
        if let Some((candidate, handler, _)) = stub(false) {
            return SiteClaim::Unverified(SiteDoubt::Stub {
                handler,
                by: candidate.start.va,
                check: StubCheck::NotStubStart,
            });
        }
        SiteClaim::Unverified(SiteDoubt::NoCoverage {
            examined: self.examined(),
            stop: self.stop(),
        })
    }

    /// The operand axis of an address whose bytes encode `target`.
    fn operand(&self, target: Va) -> OperandClaim {
        if let Some(cause) = self.refused {
            return OperandClaim::NotAnalyzed {
                cause,
                covered_by: None,
            };
        }
        let encodes = |candidate: &Candidate| {
            matches!(candidate.says, Says::Covered(Coverage::Inside { .. }))
                && candidate
                    .operand
                    .is_some_and(|encoded| u64::from(encoded.value) == target.0)
        };
        let starts_here = |candidate: &Candidate| matches!(candidate.says, Says::Stub { handler, .. } if self.handler(handler) == self.va);
        let exact_readings = || {
            self.candidates
                .iter()
                .filter(|candidate| exact(candidate))
                .filter_map(|candidate| match candidate.says {
                    Says::Covered(at) => Some((candidate, at)),
                    _ => None,
                })
        };
        let best = exact_readings()
            .find(|(candidate, _)| encodes(candidate))
            .or_else(|| exact_readings().next());
        if let Some((first, at)) = best {
            let other = exact_readings()
                .find(|(_, other)| *other != at)
                .map(|(candidate, _)| candidate)
                .or_else(|| {
                    self.candidates
                        .iter()
                        .find(|candidate| exact(candidate) && starts_here(candidate))
                });
            if let Some(other) = other {
                return OperandClaim::Unverified(OperandDoubt::Conflict {
                    first: first.start.va,
                    second: other.start.va,
                });
            }
            let Coverage::Inside { start, len } = at else {
                return OperandClaim::Unverified(OperandDoubt::NotEncoded {
                    by: first.start.va,
                    at,
                });
            };
            let Some(field) = first.operand.filter(|_| encodes(first)) else {
                return OperandClaim::Unverified(OperandDoubt::NotEncoded {
                    by: first.start.va,
                    at,
                });
            };
            let contested_by = self
                .candidates
                .iter()
                .find(|candidate| match candidate.says {
                    Says::Covered(other) => !exact(candidate) && other != at,
                    Says::Stub { .. } => true,
                    _ => false,
                })
                .map(|candidate| candidate.start.va);
            return OperandClaim::Confirmed {
                start,
                len,
                field: field.field,
                by: first.start.va,
                contested_by,
            };
        }
        let covering = self
            .candidates
            .iter()
            .find_map(|candidate| match candidate.says {
                Says::Covered(at) => Some((candidate, at)),
                _ => None,
            });
        if let Some((_, cause)) = self.exhausted() {
            return OperandClaim::NotAnalyzed {
                cause,
                covered_by: covering.map(|(candidate, _)| candidate.start.va),
            };
        }
        if let Some((candidate, at)) = covering {
            return OperandClaim::Unverified(OperandDoubt::WeakOnly {
                by: candidate.start.va,
                weakness: weakness(candidate).expect("only weak flows hold the site"),
                at,
                encodes: encodes(candidate),
            });
        }
        if let Some((candidate, handler)) =
            self.candidates
                .iter()
                .find_map(|candidate| match candidate.says {
                    Says::Stub { handler, .. } => Some((candidate, self.handler(handler))),
                    _ => None,
                })
        {
            return OperandClaim::Unverified(OperandDoubt::Stub {
                handler,
                by: candidate.start.va,
            });
        }
        OperandClaim::Unverified(OperandDoubt::NoCoverage {
            examined: self.examined(),
            stop: self.stop(),
        })
    }

    /// The doubt about the end of a jump table that holds the address for
    /// `candidate`, `None` when something else holds it or a relocation marks
    /// the entry.
    fn table_end(&self, candidate: &Candidate) -> Option<Gap> {
        match candidate.says {
            Says::Covered(Coverage::Data { start, kind, .. })
                if kind == DataKind::IndexTable
                    || (kind == DataKind::AddressTable && !self.relocated) =>
            {
                Some(Gap::TableEnd { table: start })
            }
            _ => None,
        }
    }

    /// The first doubt that keeps the site held inside by the exact flow of
    /// `by` from being dropped. Every candidate of any strength counts.
    fn omission_gap(&self, by: Va) -> Option<Gap> {
        let others = || {
            self.candidates
                .iter()
                .filter(|candidate| candidate.start.va != by)
        };
        if let Some((competitor, cause)) = self.exhausted() {
            return Some(Gap::CompetitorNotAnalyzed { competitor, cause });
        }
        for candidate in others() {
            match candidate.says {
                Says::Covered(_) if !exact(candidate) => {
                    return Some(Gap::WeakCover {
                        other: candidate.start.va,
                    });
                }
                Says::Unreached | Says::Stub { .. } => {
                    return Some(Gap::Unexplored {
                        other: candidate.start.va,
                    });
                }
                _ => {}
            }
        }
        others()
            .find_map(open_competitor)
            .or_else(|| self.window(by))
    }
}

/// The claim that the evidence of one address allows, for a site where an
/// instruction must start. `target` is the branch target that a scan read
/// there, `None` when the query has none.
pub(crate) fn decide(evidence: &Evidence<'_>, target: Option<Va>) -> AddressClaim {
    if !evidence.place.is_backed_code() {
        return AddressClaim::not_code(evidence.place);
    }
    AddressClaim {
        owner: evidence.owner(),
        site: evidence.site(target),
        refusal: evidence.refusal(),
        weakened: evidence.weakened(),
        extendable: evidence.extendable(),
        limit: evidence.limit(),
        cut: evidence.cut_flow(),
    }
}

/// The claim of a jump, with every start that reaches it.
pub(crate) fn decide_jump(evidence: &Evidence<'_>) -> AddressClaim<JumpClaim> {
    let AddressClaim {
        owner,
        site,
        refusal,
        weakened,
        extendable,
        limit,
        cut,
    } = decide(evidence, None);
    let mut exact_starts = [None; MAX_CANDIDATES];
    let mut weak = None;
    if evidence.place.is_backed_code() {
        let holding = || {
            evidence
                .candidates
                .iter()
                .filter(|candidate| matches!(candidate.says, Says::Covered(Coverage::Start { .. })))
        };
        for (slot, candidate) in exact_starts
            .iter_mut()
            .zip(holding().filter(|candidate| exact(candidate)))
        {
            *slot = Some(candidate.start.va);
        }
        weak = holding()
            .find(|candidate| !exact(candidate))
            .map(|candidate| candidate.start.va);
    }
    AddressClaim {
        owner,
        site: JumpClaim {
            site,
            exact: exact_starts,
            weak,
            contested: evidence.contested(),
        },
        refusal,
        weakened,
        extendable,
        limit,
        cut,
    }
}

/// The claim that the evidence of one address allows, for the operand of a
/// reference whose bytes encode `target`.
pub(crate) fn decide_operand(evidence: &Evidence<'_>, target: Va) -> AddressClaim<OperandClaim> {
    if !evidence.place.is_backed_code() {
        return AddressClaim::not_code(evidence.place);
    }
    AddressClaim {
        owner: evidence.owner(),
        site: evidence.operand(target),
        refusal: evidence.refusal(),
        weakened: evidence.weakened(),
        extendable: evidence.extendable(),
        limit: evidence.limit(),
        cut: evidence.cut_flow(),
    }
}

#[cfg(test)]
mod tests;
