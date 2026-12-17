//! Claims that a command may present about an address.
//!
//! [`OwnerClaim`] and [`SiteClaim`] translate the answers of the
//! [`Locator`](crate::locate::Locator) into disjoint states, and this module
//! is the only place that decides when an answer is shown as a fact. Every
//! consumer (`str`, `calls`, `case`) reads the claims and never the raw
//! `Owner` or `DecodedAt` to decide what to assert.
//!
//! An address is verified, or a site confirmed or omitted, only when all of
//! these hold.
//!
//! - The flow behind the answer is `Complete` and its overlap resolution is
//!   `Exact`. A partial flow, or one chosen by the greedy fallback, is
//!   evidence of what it holds, never proof.
//! - Every competing candidate that the Locator examined was settled. For an
//!   owner, the competitors are the other candidates whose start evidence is
//!   at least as strong as the winner's. For a site, they are all the other
//!   candidates, since any flow that reaches the address can disagree about
//!   its instruction. A competitor is settled only when its flow followed
//!   every path it took, so not reaching the address excludes it. A quota
//!   that stopped the flow, the greedy fallback, cache thrash, a failure
//!   other than an invalid start, or a path left open (an unresolved jump, a
//!   branch into another instruction, an unsettled structure, see
//!   [`opens`]) leaves it unsettled, since its full flow could reach the
//!   address.
//! - For an owner, no competitor of the same strength also covers the
//!   address, whatever the reliability of its flow. Its flow reaching the
//!   address too means that the evidence proves reachability, not which of
//!   the two starts is the function, and a broken flow that reaches it is
//!   no less a sign of another owner.
//! - The search window did not leave a start out. The Locator examines the
//!   nearest `MAX_CANDIDATES` starts. When another start of the section lies
//!   within the span beyond them, its flow could reach the address, and no
//!   cheap check proves that it does not, so the answer is heuristic. The
//!   window ends the same way whatever the strength of the starts it left
//!   out, which is stricter than the competitors of an owner require.
//!
//! A quota that stops the work for the address itself, or a batch that the
//! parent budget refuses, gives `NotAnalyzed`, never another state.

use crate::Va;
use crate::cfg::{
    CfgResource, DataKind, FlowFailure, FlowStatus, OverlapResolution, PartialReason,
    UnresolvedReason,
};
use crate::code_index::FunctionStart;
use crate::locate::{DecodedAt, Exhaustion, Owner, Place, Strength, Via};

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

/// Why a claim is heuristic, or a site unverified.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HeuristicReason {
    /// The flow that reaches the address is partial, or its status hides a
    /// later overlap, invalid instruction or target inside an instruction,
    /// which keeps it from answering alone.
    PartialFlow { status: FlowStatus },
    /// The flow that reaches the address comes from the greedy fallback of
    /// the overlap resolution.
    GreedyFlow,
    /// Another candidate covers the address too. For an owner it is at
    /// least as strong, whatever the reliability of its flow, and for a site
    /// its flow disagrees about the instruction or the data at the address.
    ConflictingCandidates { other: Va },
    /// The flow of a competing candidate was not settled, so it could cover
    /// the address too.
    UnsettledCompetitor { competitor: Va, cause: Unsettled },
    /// The search window left out another start of the section within the
    /// span, whose flow could reach the address. `farthest` is the farthest
    /// examined candidate, where the window ends.
    SearchWindow { farthest: Va },
    /// No candidate flow covers the address.
    NoCoverage,
}

/// The function that holds an address, as a command may present it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OwnerClaim {
    /// The complete, exact flow of `via.flow.start` holds the address, and
    /// no settled competitor of the same strength reaches it.
    Verified { via: Via },
    /// A start that may hold the address, not proven. `start` is the
    /// candidate that the reason concerns, or the nearest candidate start
    /// when no flow covers the address, and `None` when there is none.
    Heuristic {
        start: Option<Va>,
        reason: HeuristicReason,
    },
    /// A quota stopped the work for the address, or the address was not
    /// queried after a quota stopped the batches.
    NotAnalyzed(Exhaustion),
    /// The address is not file-backed code.
    NotCode(Place),
}

impl OwnerClaim {
    pub fn is_verified(&self) -> bool {
        matches!(self, Self::Verified { .. })
    }
}

/// Whether an instruction starts at a site found by a byte scan, as a
/// command may present it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SiteClaim {
    /// An instruction of the complete, exact flow `via` starts at the site,
    /// and no settled candidate disagrees.
    Confirmed { len: u8, via: Via },
    /// The site may hold an instruction, not proven. The scan candidate is
    /// kept and marked.
    Unverified { reason: HeuristicReason },
    /// The site lies inside the instruction at `start` of the complete,
    /// exact flow `via`, and no settled candidate disagrees. The only state
    /// that may drop a scan candidate.
    InsideInstruction { start: Va, len: u8, via: Via },
    /// The site lies in table data that the complete, exact flow `via`
    /// recognized, and no settled candidate disagrees.
    InsideData {
        start: Va,
        len: u32,
        kind: DataKind,
        via: Via,
    },
    /// A quota stopped the work for the site, or the site was not queried
    /// after a quota stopped the batches.
    NotAnalyzed(Exhaustion),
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
}

/// What the Locator learned from one examined candidate of an address.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Examined {
    pub start: FunctionStart,
    pub unsettled: Option<Unsettled>,
    pub covers: bool,
}

/// The candidates of one address, nearest first, and whether the window
/// left out another start of the section within the span.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Candidates<'c> {
    pub examined: &'c [Examined],
    pub cut: bool,
}

impl Candidates<'_> {
    /// The first obstacle among the competitors of `winner` that keeps an
    /// answer heuristic. `strength` limits the competitors to candidates at
    /// least that strong, and `covering_conflicts` makes a competitor that
    /// covers the address a conflict.
    fn obstacle(
        &self,
        winner: Va,
        strength: Option<Strength>,
        covering_conflicts: bool,
    ) -> Option<HeuristicReason> {
        let competitors = self.examined.iter().filter(|candidate| {
            candidate.start.va != winner
                && strength
                    .is_none_or(|strength| Strength::of(candidate.start.evidence) >= strength)
        });
        let mut unsettled = None;
        for candidate in competitors {
            if candidate.covers && covering_conflicts {
                return Some(HeuristicReason::ConflictingCandidates {
                    other: candidate.start.va,
                });
            }
            if let Some(cause) = candidate.unsettled {
                unsettled.get_or_insert(HeuristicReason::UnsettledCompetitor {
                    competitor: candidate.start.va,
                    cause,
                });
            }
        }
        if unsettled.is_some() {
            return unsettled;
        }
        // A start left out of the window could reach the address, whatever
        // the examined candidates say.
        let farthest = self.examined.last().map_or(winner, |far| far.start.va);
        self.cut
            .then_some(HeuristicReason::SearchWindow { farthest })
    }
}

/// Heuristic reason for an answer that rests on the flow `via`, when the
/// flow itself does not allow a fact.
fn flow_reason(via: &Via) -> Option<HeuristicReason> {
    if via.overlap_resolution == OverlapResolution::Greedy {
        return Some(HeuristicReason::GreedyFlow);
    }
    (via.status != FlowStatus::Complete)
        .then_some(HeuristicReason::PartialFlow { status: via.status })
}

/// Reason of an answer that only unreliable flows support.
fn unreliable_reason(via: &Via) -> HeuristicReason {
    flow_reason(via).unwrap_or(HeuristicReason::PartialFlow { status: via.status })
}

pub(crate) fn owner_claim(owner: Owner, candidates: Candidates<'_>) -> OwnerClaim {
    let heuristic = |start: Va, reason| OwnerClaim::Heuristic {
        start: Some(start),
        reason,
    };
    match owner {
        Owner::NotCode(place) => OwnerClaim::NotCode(place),
        Owner::Budget(exhaustion) => OwnerClaim::NotAnalyzed(exhaustion),
        Owner::NotRecovered { nearest } => OwnerClaim::Heuristic {
            start: nearest.map(|start| start.va),
            reason: HeuristicReason::NoCoverage,
        },
        Owner::Ambiguous { first, second } => heuristic(
            first.via.flow.start,
            HeuristicReason::ConflictingCandidates {
                other: second.via.flow.start,
            },
        ),
        Owner::Insufficient(seen) => heuristic(seen.via.flow.start, unreliable_reason(&seen.via)),
        Owner::Verified { via } => {
            let start = via.flow.start;
            if let Some(reason) = flow_reason(&via) {
                return heuristic(start, reason);
            }
            let strength = Strength::of(via.evidence);
            match candidates.obstacle(start, Some(strength), true) {
                Some(reason) => heuristic(start, reason),
                None => OwnerClaim::Verified { via },
            }
        }
    }
}

pub(crate) fn site_claim(answer: DecodedAt, candidates: Candidates<'_>) -> SiteClaim {
    let unverified = |reason| SiteClaim::Unverified { reason };
    let (via, claim) = match answer {
        DecodedAt::NotCode(place) => return SiteClaim::NotCode(place),
        DecodedAt::Budget(exhaustion) => return SiteClaim::NotAnalyzed(exhaustion),
        DecodedAt::Absent { .. } | DecodedAt::NotRecovered { .. } => {
            return unverified(HeuristicReason::NoCoverage);
        }
        DecodedAt::Conflict { second, .. } => {
            return unverified(HeuristicReason::ConflictingCandidates {
                other: second.via.flow.start,
            });
        }
        DecodedAt::Insufficient(seen) => return unverified(unreliable_reason(&seen.via)),
        DecodedAt::Start { len, via } => (via, SiteClaim::Confirmed { len, via }),
        DecodedAt::Inside { start, len, via } => {
            (via, SiteClaim::InsideInstruction { start, len, via })
        }
        DecodedAt::Data {
            start,
            len,
            kind,
            via,
        } => (
            via,
            SiteClaim::InsideData {
                start,
                len,
                kind,
                via,
            },
        ),
    };
    if let Some(reason) = flow_reason(&via) {
        return unverified(reason);
    }
    // `decoded_at` already turned every covering disagreement into a
    // conflict, so only unsettled competitors and the window remain.
    match candidates.obstacle(via.flow.start, None, false) {
        Some(reason) => unverified(reason),
        None => claim,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cfg::{FlowKey, FlowOptions};
    use crate::code_index::StartEvidence;
    use crate::locate::{Coverage, Observation};

    const SITE: u64 = 0x40_1010;

    fn via(start: u64, bits: u8, status: FlowStatus, resolution: OverlapResolution) -> Via {
        let mut evidence = StartEvidence::empty();
        evidence.insert(bits);
        Via {
            flow: FlowKey {
                image_id: crate::ImageId::of(b"claim"),
                start: Va(start),
                options: FlowOptions::LOCATE,
            },
            evidence,
            status,
            exhaustive: false,
            overlap_resolution: resolution,
        }
    }

    fn complete(start: u64, bits: u8) -> Via {
        via(start, bits, FlowStatus::Complete, OverlapResolution::Exact)
    }

    fn examined(via: Via, covers: bool) -> Examined {
        examined_open(via, None, covers)
    }

    /// A candidate whose first open reference has the reason `open`.
    fn examined_open(via: Via, open: Option<UnresolvedReason>, covers: bool) -> Examined {
        Examined {
            start: FunctionStart {
                va: via.flow.start,
                evidence: via.evidence,
                boundary: true,
            },
            unsettled: Unsettled::of(&via, open),
            covers,
        }
    }

    fn owner(winner: Via, others: &[Examined], cut: bool) -> OwnerClaim {
        let mut all = vec![examined(winner, true)];
        all.extend_from_slice(others);
        owner_claim(
            Owner::Verified { via: winner },
            Candidates {
                examined: &all,
                cut,
            },
        )
    }

    const WEAK: u8 = StartEvidence::PROLOGUE;
    const STRONG: u8 = StartEvidence::EXPORT;
    const MEDIUM: u8 = StartEvidence::VMT_SLOT;
    const FLOW_WORK: FlowStatus =
        FlowStatus::Partial(PartialReason::Resource(CfgResource::FlowWork));

    #[test]
    fn a_verified_owner_needs_a_complete_exact_flow() {
        let winner = complete(0x40_1000, WEAK);
        assert_eq!(
            owner(winner, &[], false),
            OwnerClaim::Verified { via: winner }
        );
        let partial = via(0x40_1000, STRONG, FLOW_WORK, OverlapResolution::Exact);
        assert_eq!(
            owner(partial, &[], false),
            OwnerClaim::Heuristic {
                start: Some(Va(0x40_1000)),
                reason: HeuristicReason::PartialFlow { status: FLOW_WORK },
            }
        );
        let unresolved = FlowStatus::Partial(PartialReason::UnresolvedTarget);
        let reliable = via(0x40_1000, WEAK, unresolved, OverlapResolution::Exact);
        assert!(matches!(
            owner(reliable, &[], false),
            OwnerClaim::Heuristic {
                reason: HeuristicReason::PartialFlow { .. },
                ..
            }
        ));
        // A strong start keeps a flow stopped by its own quota reliable for
        // the Locator, and the greedy fallback stays a heuristic.
        let greedy = via(0x40_1000, STRONG, FLOW_WORK, OverlapResolution::Greedy);
        assert_eq!(
            owner(greedy, &[], false),
            OwnerClaim::Heuristic {
                start: Some(Va(0x40_1000)),
                reason: HeuristicReason::GreedyFlow,
            }
        );
    }

    #[test]
    fn competitors_of_the_same_or_greater_strength_must_be_settled_and_not_cover() {
        let winner = complete(0x40_1008, WEAK);
        let same = complete(0x40_1000, WEAK);
        assert_eq!(
            owner(winner, &[examined(same, true)], false),
            OwnerClaim::Heuristic {
                start: Some(Va(0x40_1008)),
                reason: HeuristicReason::ConflictingCandidates {
                    other: Va(0x40_1000)
                },
            }
        );
        assert!(owner(winner, &[examined(same, false)], false).is_verified());
        // A broken flow that covers the address still names another owner.
        let broken = via(
            0x40_1000,
            WEAK,
            FlowStatus::Partial(PartialReason::InvalidInstruction),
            OverlapResolution::Exact,
        );
        let conflict = OwnerClaim::Heuristic {
            start: Some(Va(0x40_1008)),
            reason: HeuristicReason::ConflictingCandidates {
                other: Va(0x40_1000),
            },
        };
        assert_eq!(owner(winner, &[examined(broken, true)], false), conflict);
        // Its invalid paths end there, so without covering it is settled.
        assert!(owner(winner, &[examined(broken, false)], false).is_verified());
        // A path left open could lead to the address, whatever the status
        // that shows it.
        let unresolved = via(
            0x40_1000,
            WEAK,
            FlowStatus::Partial(PartialReason::UnresolvedTarget),
            OverlapResolution::Exact,
        );
        let structural = via(
            0x40_1000,
            WEAK,
            FlowStatus::Partial(PartialReason::StructuralConflict),
            OverlapResolution::Exact,
        );
        let open = |edge| OwnerClaim::Heuristic {
            start: Some(Va(0x40_1008)),
            reason: HeuristicReason::UnsettledCompetitor {
                competitor: Va(0x40_1000),
                cause: Unsettled::OpenPath { edge },
            },
        };
        let table = Some(UnresolvedReason::JumpTableNoBound);
        let inside = Some(UnresolvedReason::InsideInstruction);
        assert_eq!(
            owner(winner, &[examined_open(unresolved, table, false)], false),
            open(table)
        );
        assert_eq!(
            owner(winner, &[examined(unresolved, false)], false),
            open(None)
        );
        assert_eq!(
            owner(winner, &[examined_open(structural, inside, false)], false),
            open(inside)
        );
        assert_eq!(
            owner(winner, &[examined_open(broken, inside, false)], false),
            open(inside)
        );
        // Only references that end their path leave a complete flow settled.
        for closed in [
            UnresolvedReason::TargetFunction,
            UnresolvedReason::FarBranch,
            UnresolvedReason::OutsideCode,
            UnresolvedReason::Unbacked,
            UnresolvedReason::Near16,
            UnresolvedReason::Indirect,
            UnresolvedReason::InvalidInstruction,
        ] {
            assert!(!opens(closed));
        }
        assert_eq!(
            Unsettled::of(&same, Some(UnresolvedReason::IndirectBranch)),
            Some(Unsettled::OpenPath {
                edge: Some(UnresolvedReason::IndirectBranch)
            })
        );
        let invalid_start = via(
            0x40_1000,
            WEAK,
            FlowStatus::Failed(FlowFailure::InvalidStart),
            OverlapResolution::Exact,
        );
        assert!(owner(winner, &[examined(invalid_start, false)], false).is_verified());
        let internal = via(
            0x40_1000,
            WEAK,
            FlowStatus::Failed(FlowFailure::Internal),
            OverlapResolution::Exact,
        );
        assert!(!owner(winner, &[examined(internal, false)], false).is_verified());
        // Stopped by a quota of its own, it could cover the address, and a
        // covering one conflicts first.
        let stopped = via(0x40_1000, WEAK, FLOW_WORK, OverlapResolution::Exact);
        let budget = HeuristicReason::UnsettledCompetitor {
            competitor: Va(0x40_1000),
            cause: Unsettled::Quota(CfgResource::FlowWork),
        };
        assert_eq!(
            owner(winner, &[examined(stopped, false)], false),
            OwnerClaim::Heuristic {
                start: Some(Va(0x40_1008)),
                reason: budget,
            }
        );
        assert_eq!(owner(winner, &[examined(stopped, true)], false), conflict);
        let greedy = via(0x40_1000, MEDIUM, FLOW_WORK, OverlapResolution::Greedy);
        assert_eq!(
            owner(winner, &[examined(greedy, false)], false),
            OwnerClaim::Heuristic {
                start: Some(Va(0x40_1008)),
                reason: HeuristicReason::UnsettledCompetitor {
                    competitor: Va(0x40_1000),
                    cause: Unsettled::Greedy,
                },
            }
        );
        let thrash = via(
            0x40_1000,
            STRONG,
            FlowStatus::Partial(PartialReason::CacheThrash),
            OverlapResolution::Exact,
        );
        assert!(matches!(
            owner(winner, &[examined(thrash, false)], false),
            OwnerClaim::Heuristic {
                reason: HeuristicReason::UnsettledCompetitor {
                    cause: Unsettled::CacheThrash,
                    ..
                },
                ..
            }
        ));
        // A weaker competitor never competes, settled or not.
        let strong = complete(0x40_1008, STRONG);
        let weak_stopped = via(0x40_1000, WEAK, FLOW_WORK, OverlapResolution::Exact);
        let weak_covering = complete(0x40_1004, WEAK);
        assert!(
            owner(
                strong,
                &[examined(weak_covering, true), examined(weak_stopped, false)],
                false
            )
            .is_verified()
        );
        // A conflict is reported before an unsettled competitor.
        assert_eq!(
            owner(
                winner,
                &[examined(stopped, false), examined(same, true)],
                false
            ),
            OwnerClaim::Heuristic {
                start: Some(Va(0x40_1008)),
                reason: HeuristicReason::ConflictingCandidates {
                    other: Va(0x40_1000)
                },
            }
        );
    }

    #[test]
    fn a_window_that_left_a_start_out_keeps_the_claim_heuristic() {
        let winner = complete(0x40_100c, STRONG);
        let window = HeuristicReason::SearchWindow {
            farthest: Va(0x40_1000),
        };
        // Whether the farthest candidate covers the address, returns before
        // it or stopped, and whatever its strength.
        let covering = complete(0x40_1000, WEAK);
        let stopped = via(0x40_1000, WEAK, FLOW_WORK, OverlapResolution::Exact);
        for (farthest, covers) in [(covering, true), (covering, false), (stopped, false)] {
            assert_eq!(
                owner(winner, &[examined(farthest, covers)], true),
                OwnerClaim::Heuristic {
                    start: Some(Va(0x40_100c)),
                    reason: window,
                }
            );
        }
        assert!(owner(winner, &[examined(covering, false)], false).is_verified());
        let start = DecodedAt::Start {
            len: 1,
            via: winner,
        };
        assert_eq!(
            site(start, &[examined(covering, false)], true),
            SiteClaim::Unverified { reason: window }
        );
        // The winner alone at the edge of the window.
        let alone = complete(0x40_1000, WEAK);
        assert_eq!(
            owner(alone, &[], true),
            OwnerClaim::Heuristic {
                start: Some(Va(0x40_1000)),
                reason: window,
            }
        );
    }

    #[test]
    fn other_owner_answers_keep_their_state() {
        let none = Candidates {
            examined: &[],
            cut: false,
        };
        let place = Place::Data {
            section: 1,
            name: *b".data\0\0\0",
        };
        assert_eq!(
            owner_claim(Owner::NotCode(place), none),
            OwnerClaim::NotCode(place)
        );
        let exhaustion = Exhaustion::Cfg(CfgResource::Redecode);
        assert_eq!(
            owner_claim(Owner::Budget(exhaustion), none),
            OwnerClaim::NotAnalyzed(exhaustion)
        );
        assert_eq!(
            owner_claim(Owner::NotRecovered { nearest: None }, none),
            OwnerClaim::Heuristic {
                start: None,
                reason: HeuristicReason::NoCoverage,
            }
        );
        let first = Observation {
            via: complete(0x40_1008, WEAK),
            coverage: Coverage::Start { len: 1 },
        };
        let second = Observation {
            via: complete(0x40_1000, WEAK),
            coverage: Coverage::Inside {
                start: Va(SITE - 1),
                len: 2,
            },
        };
        assert_eq!(
            owner_claim(Owner::Ambiguous { first, second }, none),
            OwnerClaim::Heuristic {
                start: Some(Va(0x40_1008)),
                reason: HeuristicReason::ConflictingCandidates {
                    other: Va(0x40_1000)
                },
            }
        );
        let greedy = Observation {
            via: via(0x40_1000, WEAK, FLOW_WORK, OverlapResolution::Greedy),
            coverage: Coverage::Start { len: 1 },
        };
        assert_eq!(
            owner_claim(Owner::Insufficient(greedy), none),
            OwnerClaim::Heuristic {
                start: Some(Va(0x40_1000)),
                reason: HeuristicReason::GreedyFlow,
            }
        );
        // A complete flow that does not answer alone, for a later structural
        // cause, stays a partial flow with its status.
        let shaky = Observation {
            via: complete(0x40_1000, WEAK),
            coverage: Coverage::Start { len: 1 },
        };
        assert_eq!(
            owner_claim(Owner::Insufficient(shaky), none),
            OwnerClaim::Heuristic {
                start: Some(Va(0x40_1000)),
                reason: HeuristicReason::PartialFlow {
                    status: FlowStatus::Complete
                },
            }
        );
    }

    fn site(answer: DecodedAt, others: &[Examined], cut: bool) -> SiteClaim {
        let mut all = Vec::new();
        if let DecodedAt::Start { via, .. }
        | DecodedAt::Inside { via, .. }
        | DecodedAt::Data { via, .. } = answer
        {
            all.push(examined(via, true));
        }
        all.extend_from_slice(others);
        site_claim(
            answer,
            Candidates {
                examined: &all,
                cut,
            },
        )
    }

    #[test]
    fn a_site_is_confirmed_or_dropped_only_from_a_complete_exact_flow() {
        let exact = complete(0x40_1000, WEAK);
        let inside = DecodedAt::Inside {
            start: Va(SITE - 2),
            len: 5,
            via: exact,
        };
        assert_eq!(
            site(inside, &[], false),
            SiteClaim::InsideInstruction {
                start: Va(SITE - 2),
                len: 5,
                via: exact
            }
        );
        assert!(site(inside, &[], false).is_omitted());
        let data = DecodedAt::Data {
            start: Va(SITE),
            len: 16,
            kind: DataKind::AddressTable,
            via: exact,
        };
        assert!(site(data, &[], false).is_omitted());
        let start = DecodedAt::Start { len: 5, via: exact };
        assert_eq!(
            site(start, &[], false),
            SiteClaim::Confirmed { len: 5, via: exact }
        );
        // The greedy fallback never drops nor confirms a site.
        let greedy = via(0x40_1000, STRONG, FLOW_WORK, OverlapResolution::Greedy);
        for answer in [
            DecodedAt::Inside {
                start: Va(SITE - 2),
                len: 5,
                via: greedy,
            },
            DecodedAt::Start {
                len: 5,
                via: greedy,
            },
        ] {
            assert_eq!(
                site(answer, &[], false),
                SiteClaim::Unverified {
                    reason: HeuristicReason::GreedyFlow
                }
            );
        }
        let partial = via(0x40_1000, STRONG, FLOW_WORK, OverlapResolution::Exact);
        assert_eq!(
            site(
                DecodedAt::Inside {
                    start: Va(SITE - 2),
                    len: 5,
                    via: partial
                },
                &[],
                false
            ),
            SiteClaim::Unverified {
                reason: HeuristicReason::PartialFlow { status: FLOW_WORK }
            }
        );
        // Any unsettled candidate, even a weaker one, could disagree about
        // the instruction.
        let stopped = via(0x40_0f00, WEAK, FLOW_WORK, OverlapResolution::Exact);
        let strong = complete(0x40_1000, STRONG);
        assert_eq!(
            site(
                DecodedAt::Inside {
                    start: Va(SITE - 2),
                    len: 5,
                    via: strong
                },
                &[examined(stopped, false)],
                false
            ),
            SiteClaim::Unverified {
                reason: HeuristicReason::UnsettledCompetitor {
                    competitor: Va(0x40_0f00),
                    cause: Unsettled::Quota(CfgResource::FlowWork),
                }
            }
        );
    }

    #[test]
    fn unrecovered_and_disputed_sites_stay_candidates() {
        let none = Candidates {
            examined: &[],
            cut: false,
        };
        for answer in [
            DecodedAt::NotRecovered { candidates: 0 },
            DecodedAt::Absent {
                via: complete(0x40_1000, WEAK),
            },
        ] {
            assert_eq!(
                site_claim(answer, none),
                SiteClaim::Unverified {
                    reason: HeuristicReason::NoCoverage
                }
            );
        }
        let first = Observation {
            via: complete(0x40_1008, WEAK),
            coverage: Coverage::Start { len: 1 },
        };
        let second = Observation {
            via: complete(0x40_1000, STRONG),
            coverage: Coverage::Inside {
                start: Va(SITE - 1),
                len: 2,
            },
        };
        assert_eq!(
            site_claim(DecodedAt::Conflict { first, second }, none),
            SiteClaim::Unverified {
                reason: HeuristicReason::ConflictingCandidates {
                    other: Va(0x40_1000)
                }
            }
        );
        assert!(matches!(
            site_claim(DecodedAt::Insufficient(first), none),
            SiteClaim::Unverified {
                reason: HeuristicReason::PartialFlow { .. }
            }
        ));
        let exhaustion = Exhaustion::BatchFlows;
        assert_eq!(
            site_claim(DecodedAt::Budget(exhaustion), none),
            SiteClaim::NotAnalyzed(exhaustion)
        );
    }

    /// Every verified owner, confirmed site and dropped site rests on a
    /// complete, exact flow, and every settled competitor of the claim is
    /// accounted for, over generated combinations.
    #[test]
    fn facts_rest_on_complete_exact_flows_over_generated_candidates() {
        let mut state = 0x0c1a_1300u64;
        let mut next = |bound: u64| {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (state >> 33) % bound
        };
        let statuses = [
            FlowStatus::Complete,
            FlowStatus::Complete,
            FLOW_WORK,
            FlowStatus::Partial(PartialReason::UnresolvedTarget),
            FlowStatus::Partial(PartialReason::InvalidInstruction),
            FlowStatus::Partial(PartialReason::CacheThrash),
            FlowStatus::Partial(PartialReason::StructuralConflict),
        ];
        let strengths = [WEAK, MEDIUM, STRONG];
        let (mut verified, mut confirmed, mut omitted) = (0, 0, 0);
        for _ in 0..20_000 {
            let count = 1 + next(4) as usize;
            let (mut all, mut vias) = (Vec::new(), Vec::new());
            for slot in 0..count {
                let status = statuses[next(statuses.len() as u64) as usize];
                let resolution = if status == FLOW_WORK && next(2) == 0 {
                    OverlapResolution::Greedy
                } else {
                    OverlapResolution::Exact
                };
                let v = via(
                    0x40_1000 - 4 * slot as u64,
                    strengths[next(3) as usize],
                    status,
                    resolution,
                );
                let open = [
                    None,
                    None,
                    Some(UnresolvedReason::IndirectBranch),
                    Some(UnresolvedReason::TargetFunction),
                ][next(4) as usize]
                    .filter(|&edge| opens(edge));
                all.push(examined_open(v, open, next(2) == 0));
                vias.push(v);
            }
            let cut = next(2) == 0;
            let winner = vias[next(count as u64) as usize];
            let candidates = Candidates {
                examined: &all,
                cut,
            };
            let claim = owner_claim(Owner::Verified { via: winner }, candidates);
            if let OwnerClaim::Verified { via } = claim {
                verified += 1;
                assert_eq!(via.status, FlowStatus::Complete);
                assert_eq!(via.overlap_resolution, OverlapResolution::Exact);
                let strength = Strength::of(via.evidence);
                for other in all.iter().filter(|other| other.start.va != via.flow.start) {
                    if Strength::of(other.start.evidence) >= strength {
                        assert!(other.unsettled.is_none());
                        assert!(!other.covers);
                    }
                }
                assert!(!cut);
            }
            let answer = if next(2) == 0 {
                DecodedAt::Start {
                    len: 1,
                    via: winner,
                }
            } else {
                DecodedAt::Inside {
                    start: Va(SITE - 1),
                    len: 2,
                    via: winner,
                }
            };
            match site_claim(answer, candidates) {
                SiteClaim::Confirmed { via, .. } | SiteClaim::InsideInstruction { via, .. } => {
                    if matches!(answer, DecodedAt::Start { .. }) {
                        confirmed += 1;
                    } else {
                        omitted += 1;
                    }
                    assert_eq!(via.status, FlowStatus::Complete);
                    assert_eq!(via.overlap_resolution, OverlapResolution::Exact);
                    assert!(!cut);
                    for other in all.iter().filter(|other| other.start.va != via.flow.start) {
                        assert!(other.unsettled.is_none());
                    }
                }
                SiteClaim::Unverified { .. } => {}
                other => panic!("{other:?}"),
            }
        }
        assert!(verified > 500 && confirmed > 500 && omitted > 500);
    }
}
