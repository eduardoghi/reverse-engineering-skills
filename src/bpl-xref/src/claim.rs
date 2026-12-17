//! Claims that a command may present about an address.
//!
//! This module is the only place that decides what the evidence of the
//! [`Locator`](crate::locate::Locator) allows a command to state. Every
//! consumer (`str`, `calls`, `case`) reads an [`AddressClaim`] and never the
//! raw `Owner` or `DecodedAt` to decide what to assert or to drop.
//!
//! A claim has two independent axes. The site axis ([`SiteClaim`]) says
//! whether an instruction starts at the address. The owner axis
//! ([`OwnerClaim`]) says which start holds it and how strongly that start is
//! the function. A positive answer on one axis never waits for the other, and
//! not proving that an owner is exclusive never erases the evidence that it
//! reaches the address.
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
//! near `jmp` or `call` ([`SiteProof::FrameStub`] keeps its target), and
//! [`AddressClaim::expect_branch`] also checks that target against the one
//! that a branch scan read. Being in a stub confirms no other address of it.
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
//! first [`Gap`] that kept it unproven.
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
//! it does not explore, and the window left no start out. Any doubt keeps
//! the site, marked as unverified with its reason.
//!
//! # Budget
//!
//! A quota that refused the address itself, or any of its candidates, is kept
//! in [`AddressClaim::refusal`], whatever the axes say, so the batches stop
//! there. Positive evidence that the address already had stays in the claim
//! with the refusal as the reason why nothing more is proven.

use crate::Va;
use crate::cfg::{
    CfgResource, DataKind, FlowFailure, FlowStatus, OverlapResolution, PartialReason,
    UnresolvedReason,
};
use crate::code_index::FunctionStart;
use crate::locate::{Coverage, Exhaustion, Place, Strength, Via};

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
/// reason (`NotExhaustive`, `StrongerCovers`, `WeakCover`, `Unexplored`) is
/// known evidence against the claim, which no exclusion can remove.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Gap {
    /// A quota stopped the work for a competing candidate, so what it says
    /// about the address is unknown.
    CompetitorNotAnalyzed { competitor: Va, cause: Exhaustion },
    /// The flow of a competing candidate was not settled, so it could hold
    /// the address too.
    UnsettledCompetitor { competitor: Va, cause: Unsettled },
    /// The window left out another start of the section within the span,
    /// whose flow could reach the address. `farthest` is the farthest
    /// examined candidate, where the window ends.
    Window { farthest: Va },
    /// The flow of a competing candidate is settled and does not hold the
    /// address, but it is not exhaustive (a trap, a frame transition of a
    /// frame it does not hold, a branch left unresolved other than a call or
    /// a tail jump, or a reference the Locator does not hold reliable), so a
    /// successor it did not model could reach the address.
    NotExhaustive { competitor: Va },
    /// A stronger candidate holds the address with a weak flow. Owners only.
    StrongerCovers { other: Va },
    /// Another candidate holds the site with a weak flow. Sites only.
    WeakCover { other: Va },
    /// Another candidate knows of code at the address that it does not
    /// explore, after a call that does not return, at an unreached
    /// continuation or, for a site, in a recognized stub.
    Unexplored { other: Va },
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
    Conflict { first: Va, second: Va, reached: u8 },
    /// Only weak flows hold the address. `start` is the strongest, nearest
    /// one, `examined` the candidates and `stop` why the search ended.
    Probable {
        start: Va,
        weakness: Weakness,
        examined: u8,
        stop: Stop,
    },
    /// No examined candidate holds the address. `nearest` is the nearest
    /// candidate start, not checked to reach it.
    NotRecovered {
        nearest: Option<Va>,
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
}

/// Why a site is kept but not confirmed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SiteDoubt {
    /// The exact flow of `by` holds the site inside an instruction or table,
    /// and `gap` keeps the omission unproven.
    ProbablyInside { by: Va, gap: Gap },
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
            Self::Unverified(SiteDoubt::ProbablyInside { by, gap }) if gap.is_excludable() => {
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

/// Both axes of one address, and the quota that refused any of its work.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AddressClaim {
    pub owner: OwnerClaim,
    pub site: SiteClaim,
    /// The quota that refused the address or one of its candidates, even
    /// when the axes keep evidence obtained before it.
    pub refusal: Option<Exhaustion>,
}

impl AddressClaim {
    /// An address that a quota stopped before any work.
    pub fn not_analyzed(cause: Exhaustion) -> Self {
        Self {
            owner: OwnerClaim::NotAnalyzed {
                cause,
                covered_by: None,
            },
            site: SiteClaim::NotAnalyzed {
                cause,
                covered_by: None,
            },
            refusal: Some(cause),
        }
    }

    pub fn not_code(place: Place) -> Self {
        Self {
            owner: OwnerClaim::NotCode(place),
            site: SiteClaim::NotCode(place),
            refusal: None,
        }
    }

    /// The claim of a site where a branch scan read a direct `jmp`, `call`
    /// or `jcc` to `target`. An exact flow that starts an instruction at the
    /// site decoded the same bytes as the scan, so only a site that the stub
    /// of a frame confirms has its branch target checked here, and a target
    /// other than `target` leaves the site unverified.
    pub fn expect_branch(self, target: Va) -> Self {
        let SiteClaim::Confirmed {
            by,
            proof:
                SiteProof::FrameStub {
                    handler,
                    target: decoded,
                },
            ..
        } = self.site
        else {
            return self;
        };
        if decoded == target {
            return self;
        }
        Self {
            site: SiteClaim::Unverified(SiteDoubt::Stub {
                handler,
                by,
                check: StubCheck::TargetMismatch { target: decoded },
            }),
            ..self
        }
    }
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
    pub says: Says,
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
    pub candidates: &'c [Candidate],
}

/// Why `candidate` gives no positive evidence, `None` when its flow is
/// exact.
fn weakness(candidate: &Candidate) -> Option<Weakness> {
    let via = &candidate.via;
    match Unsettled::of(via, candidate.open) {
        Some(Unsettled::Greedy) => Some(Weakness::Greedy),
        Some(Unsettled::OpenPath { edge }) => Some(Weakness::OpenPath { edge }),
        Some(Unsettled::Quota(_) | Unsettled::CacheThrash | Unsettled::Failed(_)) => {
            Some(Weakness::Partial { status: via.status })
        }
        None if via.status != FlowStatus::Complete => {
            Some(Weakness::Partial { status: via.status })
        }
        None if !candidate.reliable => Some(Weakness::Unreliable { status: via.status }),
        None => None,
    }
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
    /// with evidence at least `floor`.
    fn gap(&self, winner: Va, floor: Strength) -> Option<Gap> {
        let competitors = self
            .candidates
            .iter()
            .filter(|candidate| candidate.start.va != winner && strength(candidate) >= floor);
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
            .candidates
            .last()
            .map_or(winner, |candidate| candidate.start.va);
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
                    reached: 1 + u8::from(self.link(other).is_some()),
                };
            }
            // Stronger candidates that hold the address have weak flows, or
            // they would have won.
            let gap = match others().find(|candidate| strength(candidate) > top) {
                Some(other) => Some(Gap::StrongerCovers {
                    other: other.start.va,
                }),
                None => self.gap(start, top),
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
                    reached: 0,
                };
            }
            return OwnerClaim::Probable {
                start: first.start.va,
                weakness: weakness(first).expect("only weak flows hold the address"),
                examined: self.examined(),
                stop: self.stop(),
            };
        }
        OwnerClaim::NotRecovered {
            nearest: self.candidates.first().map(|candidate| candidate.start.va),
            examined: self.examined(),
            stop: self.stop(),
        }
    }

    /// The instruction that `candidate` starts at the site, with its proof,
    /// from any flow.
    fn start_at(&self, candidate: &Candidate) -> Option<(u8, SiteProof)> {
        match candidate.says {
            Says::Covered(Coverage::Start { len }) => Some((len, SiteProof::Flow)),
            Says::Stub {
                handler,
                start: StubStart::Branch { len, target },
            } => Some((
                len,
                SiteProof::FrameStub {
                    handler: self.handler(handler),
                    target: Va(u64::from(target)),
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

    fn site(&self) -> SiteClaim {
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
                .filter_map(|candidate| self.start_at(candidate).map(|found| (candidate, found)))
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
                        || matches!(self.start_at(candidate), Some((other, _)) if other != len)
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
            return match self.omission_gap(by) {
                Some(gap) => SiteClaim::Unverified(SiteDoubt::ProbablyInside { by, gap }),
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
                (None, _) => StubCheck::NotDirectBranch,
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

/// The claim that the evidence of one address allows.
pub(crate) fn decide(evidence: &Evidence<'_>) -> AddressClaim {
    if !evidence.place.is_backed_code() {
        return AddressClaim::not_code(evidence.place);
    }
    AddressClaim {
        owner: evidence.owner(),
        site: evidence.site(),
        refusal: evidence.refusal(),
    }
}

#[cfg(test)]
mod tests;
