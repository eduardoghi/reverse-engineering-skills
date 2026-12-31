//! The policy over fabricated evidence. The end-to-end cases, with real
//! flows, are in `tests/claim.rs`.

use super::*;
use crate::cfg::{FlowKey, FlowOptions};
use crate::code_index::StartEvidence;

const BASE: u64 = 0x40_0000;
const SITE: u64 = 0x40_1010;
const WEAK: u8 = StartEvidence::PROLOGUE;
const MEDIUM: u8 = StartEvidence::VMT_SLOT;
const STRONG: u8 = StartEvidence::EXPORT;
const FLOW_WORK: FlowStatus = FlowStatus::Partial(PartialReason::Resource(CfgResource::FlowWork));
const START: Says = Says::Covered(Coverage::Start { len: 5 });
const INSIDE_AT: Coverage = Coverage::Inside {
    start: Va(SITE - 1),
    len: 5,
};
const INSIDE: Says = Says::Covered(INSIDE_AT);
const CODE: Place = Place::Code {
    section: 0,
    name: *b".text\0\0\0",
    backed: true,
};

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
        exhaustive: true,
        overlap_resolution: resolution,
    }
}

fn candidate(via: Via, reliable: bool, open: Option<UnresolvedReason>, says: Says) -> Candidate {
    Candidate {
        start: FunctionStart {
            va: via.flow.start,
            evidence: via.evidence,
            boundary: true,
        },
        via,
        reliable,
        open,
        extendable: false,
        contested: false,
        limit: None,
        of_the_jump: false,
        cut: None,
        besides: false,
        says,
        operand: None,
    }
}

/// A complete, exact, reliable and settled flow.
fn exact(start: u64, bits: u8, says: Says) -> Candidate {
    let flow = via(start, bits, FlowStatus::Complete, OverlapResolution::Exact);
    candidate(flow, true, None, says)
}

fn stopped(start: u64, bits: u8, says: Says) -> Candidate {
    candidate(
        via(start, bits, FLOW_WORK, OverlapResolution::Exact),
        bits == STRONG,
        None,
        says,
    )
}

fn open(start: u64, bits: u8, says: Says) -> Candidate {
    let status = FlowStatus::Partial(PartialReason::UnresolvedTarget);
    let flow = via(start, bits, status, OverlapResolution::Exact);
    candidate(flow, true, Some(UnresolvedReason::IndirectBranch), says)
}

fn greedy(start: u64, bits: u8, says: Says) -> Candidate {
    let flow = via(start, bits, FLOW_WORK, OverlapResolution::Greedy);
    candidate(flow, true, None, says)
}

fn broken(start: u64, bits: u8, says: Says) -> Candidate {
    let status = FlowStatus::Partial(PartialReason::InvalidInstruction);
    candidate(
        via(start, bits, status, OverlapResolution::Exact),
        false,
        None,
        says,
    )
}

/// The target of the branch at the stub starts, which the branch queries
/// of these tests read at the site.
const TARGET: Va = Va(0x40_1c00);

fn evidence(va: u64, candidates: &[Candidate], cut: bool) -> Evidence<'_> {
    Evidence {
        va: Va(va),
        base: BASE,
        place: CODE,
        refused: None,
        cut,
        relocated: true,
        candidates,
        limit: None,
    }
}

/// The claim of a branch site at `va` whose scan read `TARGET`.
fn decide_at(va: u64, candidates: &[Candidate], cut: bool) -> AddressClaim {
    decide(&evidence(va, candidates, cut), Some(TARGET))
}

fn claim(candidates: &[Candidate], cut: bool) -> AddressClaim {
    decide_at(SITE, candidates, cut)
}

/// The site inside a table of `kind`.
fn table(kind: DataKind) -> Says {
    Says::Covered(Coverage::Data {
        start: Va(SITE - 8 * (1 + kind as u64)),
        len: 40,
        kind,
    })
}

/// The stub of a frame that starts at `handler`, as a flow sees it at the
/// site.
fn stub(handler: u64, start: StubStart) -> Says {
    Says::Stub {
        handler: (handler - BASE) as u32,
        start,
    }
}

const BRANCH: StubStart = StubStart::Branch {
    len: 5,
    target: 0x40_1c00,
};

#[test]
fn an_exact_flow_alone_with_every_start_examined_is_exclusive() {
    let winner = exact(0x40_1000, WEAK, START);
    let both = claim(&[winner], false);
    assert_eq!(
        both.owner,
        OwnerClaim::Exclusive {
            start: Va(0x40_1000),
            strength: Strength::Weak,
            link: Link::Flow,
            by: Exclusion::Window,
        }
    );
    assert_eq!(
        both.site,
        SiteClaim::Confirmed {
            len: 5,
            by: Va(0x40_1000),
            proof: SiteProof::Flow,
            contested_by: None,
        }
    );
    assert_eq!(both.refusal, None);
    let inside = claim(&[exact(0x40_1000, WEAK, INSIDE)], false);
    assert!(inside.site.is_omitted(), "{inside:?}");
}

/// A window cut, an unsettled competitor or an unexamined one keeps the
/// owner unproven but never erases its reach, and never the confirmation.
#[test]
fn not_proving_exclusivity_keeps_the_positive_reach() {
    let winner = exact(0x40_1008, WEAK, START);
    let reached = |gap| OwnerClaim::Reached {
        start: Va(0x40_1008),
        strength: Strength::Weak,
        link: Link::Flow,
        gap,
    };
    let farther = exact(0x40_1000, WEAK, Says::NotCovered);
    let cut = claim(&[winner, farther], true);
    assert_eq!(
        cut.owner,
        reached(Gap::Window {
            farthest: Va(0x40_1000)
        })
    );
    assert!(cut.site.is_confirmed());
    let unsettled = claim(&[winner, open(0x40_1000, WEAK, Says::NotCovered)], false);
    assert_eq!(
        unsettled.owner,
        reached(Gap::UnsettledCompetitor {
            competitor: Va(0x40_1000),
            cause: Unsettled::OpenPath {
                edge: Some(UnresolvedReason::IndirectBranch)
            },
        })
    );
    assert!(unsettled.site.is_confirmed());
    assert_eq!(
        claim(&[winner, stopped(0x40_1000, WEAK, Says::NotCovered)], false).owner,
        reached(Gap::UnsettledCompetitor {
            competitor: Va(0x40_1000),
            cause: Unsettled::Quota(CfgResource::FlowWork),
        })
    );
    let request = cut.owner.exclusion_request(Va(SITE)).unwrap();
    assert_eq!(
        request,
        ExclusionRequest {
            site: Va(SITE),
            winner: Va(0x40_1008),
            floor: Some(Strength::Weak),
        }
    );
}

/// A quota that stopped another candidate after the winner reached the
/// address keeps both the reach and the refusal.
#[test]
fn a_budget_refusal_after_positive_evidence_keeps_both() {
    let winner = exact(0x40_1008, WEAK, START);
    let refused = exact(0x40_1000, WEAK, Says::Exhausted(CfgResource::SessionWork));
    let cause = Exhaustion::Cfg(CfgResource::SessionWork);
    let both = claim(&[winner, refused], false);
    assert_eq!(
        both.owner,
        OwnerClaim::Reached {
            start: Va(0x40_1008),
            strength: Strength::Weak,
            link: Link::Flow,
            gap: Gap::CompetitorNotAnalyzed {
                competitor: Va(0x40_1000),
                cause,
            },
        }
    );
    assert!(both.site.is_confirmed());
    assert_eq!(both.refusal, Some(cause));
    // Inside, the refusal keeps the site.
    let inside = claim(&[exact(0x40_1008, WEAK, INSIDE), refused], false);
    assert_eq!(
        inside.site,
        SiteClaim::Unverified(SiteDoubt::ProbablyInside {
            by: Va(0x40_1008),
            within: INSIDE_AT,
            gap: Gap::CompetitorNotAnalyzed {
                competitor: Va(0x40_1000),
                cause,
            },
        })
    );
    assert_eq!(inside.refusal, Some(cause));
    // Without exact evidence, the weak flow that held the address is kept.
    let weak = claim(&[open(0x40_1008, WEAK, START), refused], false);
    assert_eq!(
        weak.owner,
        OwnerClaim::NotAnalyzed {
            cause,
            covered_by: Some(Va(0x40_1008)),
        }
    );
    assert_eq!(
        weak.site,
        SiteClaim::NotAnalyzed {
            cause,
            covered_by: Some(Va(0x40_1008)),
        }
    );
    // A refusal of a weaker candidate does not compete for the owner, but
    // it is kept.
    let strong = claim(&[exact(0x40_1008, STRONG, START), refused], false);
    assert!(strong.owner.is_exclusive(), "{strong:?}");
    assert_eq!(strong.refusal, Some(cause));
}

#[test]
fn greedy_partial_open_and_unreliable_flows_never_reach_confirm_or_drop() {
    for (weak, weakness) in [
        (greedy(0x40_1000, STRONG, START), Weakness::Greedy),
        (
            stopped(0x40_1000, STRONG, START),
            Weakness::Partial { status: FLOW_WORK },
        ),
        (
            open(0x40_1000, WEAK, START),
            Weakness::OpenPath {
                edge: Some(UnresolvedReason::IndirectBranch),
            },
        ),
        (
            broken(0x40_1000, WEAK, START),
            Weakness::Partial {
                status: FlowStatus::Partial(PartialReason::InvalidInstruction),
            },
        ),
    ] {
        let both = claim(&[weak], false);
        assert_eq!(
            both.owner,
            OwnerClaim::Probable {
                start: Va(0x40_1000),
                strength: Strength::of(weak.start.evidence),
                weakness,
                examined: 1,
                stop: Stop::Span,
            }
        );
        assert_eq!(
            both.site,
            SiteClaim::Unverified(SiteDoubt::WeakOnly {
                by: Va(0x40_1000),
                weakness,
                start: true,
            })
        );
        let inside = Candidate {
            says: INSIDE,
            ..weak
        };
        let dropped = claim(&[inside], false);
        assert!(!dropped.site.is_omitted(), "{dropped:?}");
        assert!(dropped.owner.reached().is_none());
    }
    // Complete and settled, but not reliable alone.
    let complete = via(
        0x40_1000,
        WEAK,
        FlowStatus::Complete,
        OverlapResolution::Exact,
    );
    let unreliable = candidate(complete, false, None, START);
    assert!(matches!(
        claim(&[unreliable], false).owner,
        OwnerClaim::Probable {
            weakness: Weakness::Unreliable { .. },
            ..
        }
    ));
}

#[test]
fn competitors_of_the_winning_strength_that_hold_the_address_conflict() {
    let winner = exact(0x40_1008, WEAK, START);
    let both = claim(&[winner, exact(0x40_1000, WEAK, START)], false);
    assert_eq!(
        both.owner,
        OwnerClaim::Conflict {
            first: Va(0x40_1008),
            second: Va(0x40_1000),
            strength: Strength::Weak,
            reached: 2,
        }
    );
    // Both flows start the same instruction there.
    assert!(both.site.is_confirmed());
    let weak = claim(&[winner, broken(0x40_1000, WEAK, START)], false);
    assert_eq!(
        weak.owner,
        OwnerClaim::Conflict {
            first: Va(0x40_1008),
            second: Va(0x40_1000),
            strength: Strength::Weak,
            reached: 1,
        }
    );
    // A stronger weak flow names the reason, a weaker one does not compete.
    let stronger = claim(&[winner, open(0x40_1000, MEDIUM, START)], false);
    assert!(matches!(
        stronger.owner,
        OwnerClaim::Reached {
            gap: Gap::StrongerCovers { .. },
            ..
        }
    ));
    assert_eq!(stronger.owner.exclusion_request(Va(SITE)), None);
    let weaker = claim(
        &[
            exact(0x40_1008, STRONG, START),
            exact(0x40_1000, WEAK, START),
        ],
        false,
    );
    assert!(weaker.owner.is_exclusive());
    // Only weak flows of one strength, both holding it.
    let weak_pair = claim(
        &[
            open(0x40_1008, WEAK, START),
            broken(0x40_1000, WEAK, INSIDE),
        ],
        false,
    );
    assert!(matches!(
        weak_pair.owner,
        OwnerClaim::Conflict { reached: 0, .. }
    ));
}

#[test]
fn exact_flows_that_disagree_about_the_site_keep_it() {
    let both = claim(
        &[
            exact(0x40_1008, WEAK, START),
            exact(0x40_1000, WEAK, INSIDE),
        ],
        false,
    );
    assert_eq!(
        both.site,
        SiteClaim::Unverified(SiteDoubt::Conflict {
            first: Va(0x40_1008),
            second: Va(0x40_1000),
        })
    );
    // A weak flow that starts an instruction there keeps an inside site.
    let weak_start = claim(
        &[exact(0x40_1008, WEAK, INSIDE), open(0x40_1000, WEAK, START)],
        false,
    );
    assert!(matches!(
        weak_start.site,
        SiteClaim::Unverified(SiteDoubt::Conflict { .. })
    ));
    // A weak flow that holds it inside another instruction contests a
    // confirmation.
    let contested = claim(
        &[exact(0x40_1008, WEAK, START), open(0x40_1000, WEAK, INSIDE)],
        false,
    );
    assert!(matches!(
        contested.site,
        SiteClaim::Confirmed {
            contested_by: Some(Va(0x40_1000)),
            ..
        }
    ));
}

/// Dropping needs every candidate of any strength settled, exact where it
/// holds the site, analyzed, without a start or unexplored code at the site,
/// and nothing left out of the window.
#[test]
fn a_site_is_dropped_only_under_the_strict_rule() {
    let inside = exact(0x40_1008, STRONG, INSIDE);
    let doubt = |others: &[Candidate], cut: bool| {
        let mut all = vec![inside];
        all.extend_from_slice(others);
        match claim(&all, cut).site {
            SiteClaim::Unverified(SiteDoubt::ProbablyInside { by, within, gap }) => {
                assert_eq!(within, INSIDE_AT);
                assert_eq!(by, Va(0x40_1008));
                Some(gap)
            }
            site if site.is_omitted() => None,
            other => panic!("{other:?}"),
        }
    };
    assert_eq!(
        doubt(&[exact(0x40_1000, WEAK, Says::NotCovered)], false),
        None
    );
    assert_eq!(
        doubt(&[exact(0x40_1000, WEAK, Says::NotCovered)], true),
        Some(Gap::Window {
            farthest: Va(0x40_1000)
        })
    );
    // Even a weaker unsettled candidate could start an instruction there.
    assert!(matches!(
        doubt(&[open(0x40_1000, WEAK, Says::NotCovered)], false),
        Some(Gap::UnsettledCompetitor { .. })
    ));
    assert_eq!(
        doubt(&[broken(0x40_1000, WEAK, INSIDE)], false),
        Some(Gap::WeakCover {
            other: Va(0x40_1000)
        })
    );
    assert_eq!(
        doubt(&[exact(0x40_1000, WEAK, Says::Unreached)], false),
        Some(Gap::Unexplored {
            other: Va(0x40_1000)
        })
    );
    // The site lies in a stub of another frame, past its start.
    assert_eq!(
        doubt(
            &[exact(0x40_1000, WEAK, stub(SITE - 5, StubStart::NotStart))],
            false
        ),
        Some(Gap::Unexplored {
            other: Va(0x40_1000)
        })
    );
    // An exact flow that holds another instruction there disagrees.
    let other = Says::Covered(Coverage::Inside {
        start: Va(SITE - 2),
        len: 3,
    });
    assert!(matches!(
        claim(&[inside, exact(0x40_1000, WEAK, other)], false).site,
        SiteClaim::Unverified(SiteDoubt::Conflict { .. })
    ));
}

/// The start of a stub that an exact flow recognized is confirmed when a
/// direct branch decodes there, and the frame holds the stub structurally.
/// A complete, settled and reliable flow that does not hold the site, and
/// is not exhaustive (a trap or a frame transition of a frame it does not
/// hold left a successor unmodeled).
fn unmodeled(start: u64, bits: u8) -> Candidate {
    let mut flow = via(start, bits, FlowStatus::Complete, OverlapResolution::Exact);
    flow.exhaustive = false;
    candidate(flow, true, None, Says::NotCovered)
}

/// A competitor excludes itself only as `DecodedAt::Absent` requires it,
/// exhaustive and reliable, so a trap or an orphan frame transition keeps
/// both the omission and the exclusivity unproven.
#[test]
fn a_competitor_that_is_not_exhaustive_excludes_nothing() {
    let inside = exact(0x40_1008, WEAK, INSIDE);
    let gap = Gap::NotExhaustive {
        competitor: Va(0x40_1000),
    };
    let both = claim(&[inside, unmodeled(0x40_1000, WEAK)], false);
    assert_eq!(
        both.site,
        SiteClaim::Unverified(SiteDoubt::ProbablyInside {
            by: Va(0x40_1008),
            within: INSIDE_AT,
            gap,
        })
    );
    assert_eq!(
        both.owner,
        OwnerClaim::Reached {
            start: Va(0x40_1008),
            strength: Strength::Weak,
            link: Link::Flow,
            gap,
        }
    );
    assert_eq!(both.owner.exclusion_request(Va(SITE)), None);
    assert_eq!(both.site.exclusion_request(Va(SITE)), None);
    // Unreliable without being partial, the same.
    let mut unreliable = exact(0x40_1000, WEAK, Says::NotCovered);
    unreliable.reliable = false;
    let both = claim(&[inside, unreliable], false);
    assert!(
        !both.site.is_omitted() && !both.owner.is_exclusive(),
        "{both:?}"
    );
    // A start that decodes nothing holds nothing and leads nowhere.
    let invalid = candidate(
        via(
            0x40_1000,
            WEAK,
            FlowStatus::Failed(FlowFailure::InvalidStart),
            OverlapResolution::Exact,
        ),
        false,
        None,
        Says::NotCovered,
    );
    let both = claim(&[inside, invalid], false);
    assert!(
        both.site.is_omitted() && both.owner.is_exclusive(),
        "{both:?}"
    );
    // A competitor that knows of code there without exploring it keeps the
    // owner unproven too.
    let both = claim(&[inside, exact(0x40_1000, WEAK, Says::Unreached)], false);
    assert_eq!(
        both.owner,
        OwnerClaim::Reached {
            start: Va(0x40_1008),
            strength: Strength::Weak,
            link: Link::Flow,
            gap: Gap::Unexplored {
                other: Va(0x40_1000)
            },
        }
    );
    // A weaker competitor does not compete for the owner, but still keeps
    // the site.
    let both = claim(
        &[exact(0x40_1008, STRONG, INSIDE), unmodeled(0x40_1000, WEAK)],
        false,
    );
    assert!(both.owner.is_exclusive(), "{both:?}");
    assert!(!both.site.is_omitted(), "{both:?}");
}

/// A refused extension that holds the jump is a doubt of any other start,
/// whatever its own strength, and no start that reaches the jump.
#[test]
fn a_refused_extension_that_holds_the_jump_is_only_a_doubt() {
    let winner = exact(0x40_1008, MEDIUM, START);
    let other = Va(0x40_1000);
    for bits in [WEAK, MEDIUM, STRONG] {
        // The flow without the extension does not get to the jump.
        let refused = Candidate {
            contested: true,
            ..open(other.0, bits, Says::NotCovered)
        };
        let claim = decide_jump(&evidence(SITE, &[winner, refused], false));
        assert_eq!(
            claim.owner,
            OwnerClaim::Reached {
                start: Va(0x40_1008),
                strength: Strength::Medium,
                link: Link::Flow,
                gap: Gap::WeakCover { other },
            }
        );
        let reaching: Vec<Va> = claim.site.exact.into_iter().flatten().collect();
        assert_eq!(reaching, [Va(0x40_1008)]);
        assert_eq!((claim.site.weak, claim.site.contested), (None, Some(other)));
    }
}

#[test]
fn a_checked_stub_start_confirms_the_site_and_links_the_frame() {
    let frame = exact(0x40_1000, WEAK, stub(SITE, BRANCH));
    let both = claim(&[frame], false);
    assert_eq!(
        both.site,
        SiteClaim::Confirmed {
            len: 5,
            by: Va(0x40_1000),
            proof: SiteProof::FrameStub {
                handler: Va(SITE),
                target: Va(0x40_1c00),
            },
            contested_by: None,
        }
    );
    assert_eq!(
        both.owner,
        OwnerClaim::Exclusive {
            start: Va(0x40_1000),
            strength: Strength::Weak,
            link: Link::FrameStub { handler: Va(SITE) },
            by: Exclusion::Window,
        }
    );
    // A scan that read another target, or a query without one, confirms
    // nothing, and the frame keeps the stub.
    let unchecked = |target: Option<Va>, check: StubCheck| {
        let other = decide(&evidence(SITE, &[frame], false), target);
        assert_eq!(other.owner, both.owner);
        assert_eq!(
            other.site,
            SiteClaim::Unverified(SiteDoubt::Stub {
                handler: Va(SITE),
                by: Va(0x40_1000),
                check,
            })
        );
    };
    unchecked(
        Some(Va(0x40_1d00)),
        StubCheck::TargetMismatch { target: TARGET },
    );
    unchecked(None, StubCheck::TargetUnchecked { target: TARGET });
    // The rest of the stub belongs to the frame, but no site there is
    // confirmed by it.
    let past = decide_at(
        SITE + 5,
        &[exact(0x40_1000, WEAK, stub(SITE, StubStart::NotStart))],
        false,
    );
    assert!(matches!(
        past.owner,
        OwnerClaim::Exclusive {
            link: Link::FrameStub { .. },
            ..
        }
    ));
    assert_eq!(
        past.site,
        SiteClaim::Unverified(SiteDoubt::Stub {
            handler: Va(SITE),
            by: Va(0x40_1000),
            check: StubCheck::NotStubStart,
        })
    );
    // No direct branch at the stub start.
    let other = claim(
        &[exact(0x40_1000, WEAK, stub(SITE, StubStart::Other))],
        false,
    );
    assert_eq!(
        other.site,
        SiteClaim::Unverified(SiteDoubt::Stub {
            handler: Va(SITE),
            by: Va(0x40_1000),
            check: StubCheck::NotDirectBranch,
        })
    );
}

/// A quota that refused the decoding of the stub start leaves the frame
/// holding the stub, so the owner keeps its link and the site its doubt,
/// with the refusal kept apart.
#[test]
fn a_refused_stub_start_keeps_the_frame_link() {
    let resource = CfgResource::Redecode;
    let frame = exact(0x40_1000, WEAK, stub(SITE, StubStart::Undecoded(resource)));
    let both = claim(&[frame], false);
    let link = Link::FrameStub { handler: Va(SITE) };
    assert_eq!(both.owner.reached(), Some((Va(0x40_1000), link)));
    assert!(both.owner.is_exclusive(), "{both:?}");
    let cause = Exhaustion::Cfg(resource);
    assert_eq!(
        both.site,
        SiteClaim::Unverified(SiteDoubt::Stub {
            handler: Va(SITE),
            by: Va(0x40_1000),
            check: StubCheck::Undecoded(cause),
        })
    );
    assert_eq!(both.refusal, Some(cause));
    // Against an exact reading inside an instruction, the start of the stub
    // still counts, so nothing is dropped.
    let both = claim(&[exact(0x40_1008, WEAK, INSIDE), frame], false);
    assert!(
        matches!(both.site, SiteClaim::Unverified(SiteDoubt::Conflict { .. })),
        "{both:?}"
    );
}

#[test]
fn a_stub_that_only_a_weak_flow_recognized_confirms_nothing() {
    let weak = open(0x40_1000, WEAK, stub(SITE, BRANCH));
    let both = claim(&[weak], false);
    assert!(matches!(
        both.site,
        SiteClaim::Unverified(SiteDoubt::Stub {
            check: StubCheck::WeakFlow(Weakness::OpenPath { .. }),
            ..
        })
    ));
    assert!(matches!(both.owner, OwnerClaim::Probable { .. }));
}

/// A flow that holds the address inside an instruction and another that
/// recognizes it as a stub start are evidence gathered together. Whatever
/// their order, quality or the check of the stub, the site is never dropped.
#[test]
fn a_stub_start_and_an_inside_reading_never_drop_the_site() {
    let inside_exact = exact(0x40_1008, WEAK, INSIDE);
    let inside_weak = open(0x40_1008, WEAK, INSIDE);
    let stubs = [
        exact(0x40_1000, WEAK, stub(SITE, BRANCH)),
        exact(0x40_1000, WEAK, stub(SITE, StubStart::Other)),
        open(0x40_1000, WEAK, stub(SITE, BRANCH)),
    ];
    for stub in stubs {
        for inside in [inside_exact, inside_weak] {
            for (candidates, cut) in [
                ([inside, stub], false),
                ([stub, inside], false),
                ([inside, stub], true),
            ] {
                let site = claim(&candidates, cut).site;
                assert!(!site.is_omitted(), "{candidates:?} {site:?}");
                let stub_exact = super::exact(&stub)
                    && matches!(
                        stub.says,
                        Says::Stub {
                            start: StubStart::Branch { .. },
                            ..
                        }
                    );
                let inside_is_exact = super::exact(&inside);
                match (stub_exact, inside_is_exact) {
                    // Two exact readings disagree.
                    (true, true) => assert!(
                        matches!(site, SiteClaim::Unverified(SiteDoubt::Conflict { .. })),
                        "{site:?}"
                    ),
                    // The checked stub confirms, contested by the weak flow.
                    (true, false) => assert!(
                        matches!(
                            site,
                            SiteClaim::Confirmed {
                                contested_by: Some(_),
                                ..
                            }
                        ),
                        "{site:?}"
                    ),
                    // An exact inside against any stub start.
                    (false, true) => assert!(
                        matches!(site, SiteClaim::Unverified(SiteDoubt::Conflict { .. })),
                        "{site:?}"
                    ),
                    (false, false) => assert!(matches!(site, SiteClaim::Unverified(_)), "{site:?}"),
                }
            }
        }
    }
}

#[test]
fn places_refusals_and_empty_windows_keep_their_states() {
    let data = Place::Data {
        section: 1,
        name: *b".data\0\0\0",
    };
    let not_code = decide(
        &Evidence {
            va: Va(SITE),
            base: BASE,
            place: data,
            refused: None,
            cut: false,
            relocated: true,
            candidates: &[],
            limit: None,
        },
        None,
    );
    assert_eq!(not_code, AddressClaim::not_code(data));
    let cause = Exhaustion::BatchFlows;
    let refused = decide(
        &Evidence {
            va: Va(SITE),
            base: BASE,
            place: CODE,
            refused: Some(cause),
            cut: false,
            relocated: true,
            candidates: &[],
            limit: None,
        },
        None,
    );
    assert_eq!(refused, AddressClaim::not_analyzed(cause));
    let none = claim(&[], false);
    assert_eq!(
        none.owner,
        OwnerClaim::NotRecovered {
            nearest: None,
            limit: None,
            examined: 0,
            stop: Stop::Span,
        }
    );
    assert_eq!(
        none.site,
        SiteClaim::Unverified(SiteDoubt::NoCoverage {
            examined: 0,
            stop: Stop::Span,
        })
    );
    let far = claim(&[exact(0x40_1000, WEAK, Says::NotCovered)], true);
    assert_eq!(
        far.owner,
        OwnerClaim::NotRecovered {
            nearest: Some(Va(0x40_1000)),
            limit: None,
            examined: 1,
            stop: Stop::Window,
        }
    );
}

/// Exactness as the module documentation defines it, written apart from
/// `Unsettled::of` and `exact`. Complete, an exact overlap resolution,
/// reliable for the Locator and no reference that leaves a path open.
fn spec_exact(candidate: &Candidate) -> bool {
    candidate.via.status == FlowStatus::Complete
        && candidate.via.overlap_resolution == OverlapResolution::Exact
        && candidate.reliable
        && candidate.open.is_none()
}

/// A competitor that shows that it does not reach the address, as
/// `DecodedAt::Absent` requires. It holds nothing there, and its flow is
/// exact and exhaustive, or its start decodes nothing.
fn spec_excludes(candidate: &Candidate) -> bool {
    candidate.says == Says::NotCovered
        && (candidate.via.status == FlowStatus::Failed(FlowFailure::InvalidStart)
            || (spec_exact(candidate) && candidate.via.exhaustive))
}

fn spec_holds(candidate: &Candidate) -> bool {
    matches!(candidate.says, Says::Covered(_) | Says::Stub { .. })
}

/// Whether the reading rests on where a jump table ends, which only a
/// relocated entry shows.
fn spec_table_end(says: Says, relocated: bool) -> bool {
    match says {
        Says::Covered(Coverage::Data { kind, .. }) => match kind {
            DataKind::AddressTable => !relocated,
            DataKind::IndexTable => true,
            DataKind::ExceptionTable => false,
        },
        _ => false,
    }
}

/// Whether the documented rules make the owner exclusive. The strongest
/// exact holder wins, every other candidate at least as strong excludes
/// itself, the window left no start out, and the reading of the winner does
/// not rest on where a jump table ends.
fn spec_exclusive(all: &[Candidate], cut: bool, relocated: bool) -> bool {
    let Some(top) = all
        .iter()
        .filter(|c| spec_exact(c) && spec_holds(c))
        .map(strength)
        .max()
    else {
        return false;
    };
    let winner = all
        .iter()
        .find(|c| spec_exact(c) && spec_holds(c) && strength(c) == top)
        .unwrap();
    !cut && all
        .iter()
        .filter(|c| c.start.va != winner.start.va && strength(c) >= top)
        .all(spec_excludes)
        && !spec_table_end(winner.says, relocated)
}

/// Whether the documented rules drop the site. One exact reading inside an
/// instruction or table, every other candidate the same exact reading or
/// excluded, the window left no start out, and the reading does not rest on
/// where a jump table ends.
fn spec_omitted(all: &[Candidate], cut: bool, relocated: bool) -> bool {
    let Some(inside) = all.iter().find_map(|c| match c.says {
        Says::Covered(at @ (Coverage::Inside { .. } | Coverage::Data { .. })) if spec_exact(c) => {
            Some(at)
        }
        _ => None,
    }) else {
        return false;
    };
    !cut && all
        .iter()
        .all(|c| (spec_exact(c) && c.says == Says::Covered(inside)) || spec_excludes(c))
        && !spec_table_end(Says::Covered(inside), relocated)
}

/// Over generated combinations, the claims agree with an oracle written
/// from the module documentation alone (`spec_exact`, `spec_excludes`), in
/// both directions for exclusivity and omission, and every positive claim
/// rests on exact evidence. The combinations include competitors that are
/// settled but not exhaustive, invalid starts, refused stub decodes and stub
/// starts whose branch goes elsewhere.
#[test]
fn claims_agree_with_an_independent_oracle_over_generated_candidates() {
    let mut state = 0x0c1a_1300u64;
    let mut next = |bound: u64| {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (state >> 33) % bound
    };
    let says = [
        START,
        INSIDE,
        Says::Covered(Coverage::Inside {
            start: Va(SITE - 2),
            len: 4,
        }),
        Says::NotCovered,
        Says::NotCovered,
        Says::NotCovered,
        Says::Unreached,
        stub(SITE, BRANCH),
        stub(
            SITE,
            StubStart::Branch {
                len: 5,
                target: 0x40_1d00,
            },
        ),
        stub(SITE, StubStart::Other),
        stub(SITE, StubStart::Undecoded(CfgResource::Redecode)),
        stub(SITE - 5, StubStart::NotStart),
        Says::Exhausted(CfgResource::Redecode),
        table(DataKind::AddressTable),
        table(DataKind::IndexTable),
        table(DataKind::ExceptionTable),
    ];
    let invalid = |start: u64, bits: u8, says: Says| {
        let flow = via(
            start,
            bits,
            FlowStatus::Failed(FlowFailure::InvalidStart),
            OverlapResolution::Exact,
        );
        candidate(flow, false, None, says)
    };
    let unexhausted = |start: u64, bits: u8, says: Says| {
        let mut flow = unmodeled(start, bits);
        flow.says = says;
        flow
    };
    let strengths = [WEAK, MEDIUM, STRONG];
    let (mut exclusive, mut reached, mut confirmed, mut omitted, mut by_stub) = (0, 0, 0, 0, 0);
    let (mut operands, mut kept_by_open) = (0, 0);
    let (mut owners_in_table, mut sites_in_table) = (0, 0);
    for _ in 0..120_000 {
        let count = next(5) as usize;
        let all: Vec<Candidate> = (0..count)
            .map(|slot| {
                let start = 0x40_1000 - 8 * slot as u64;
                let bits = strengths[next(3) as usize];
                let said = says[next(says.len() as u64) as usize];
                let mut made = match next(10) {
                    0 => broken(start, bits, said),
                    1 => stopped(start, bits, said),
                    2 => open(start, bits, said),
                    3 => greedy(start, bits, said),
                    4 => unexhausted(start, bits, said),
                    5 if said == Says::NotCovered => invalid(start, bits, said),
                    _ => exact(start, bits, said),
                };
                if next(2) == 0 {
                    made.operand = Some(Encoded {
                        field: OperandField::Displacement,
                        value: if next(4) == 0 {
                            0x40_1d00
                        } else {
                            TARGET.0 as u32
                        },
                    });
                }
                made
            })
            .collect();
        let cut = next(3) == 0;
        let relocated = next(2) == 0;
        let evidence = Evidence {
            relocated,
            ..evidence(SITE, &all, cut)
        };
        let both = decide(&evidence, Some(TARGET));
        let find = |start: Va| all.iter().find(|c| c.start.va == start).unwrap();
        let any_refused = all.iter().any(|c| {
            matches!(
                c.says,
                Says::Exhausted(_)
                    | Says::Stub {
                        start: StubStart::Undecoded(_),
                        ..
                    }
            )
        });
        assert_eq!(both.refusal.is_some(), any_refused, "{all:?}");
        assert_eq!(
            both.owner.is_exclusive(),
            spec_exclusive(&all, cut, relocated),
            "{all:?} {cut} {relocated} {both:?}"
        );
        assert_eq!(
            both.site.is_omitted(),
            spec_omitted(&all, cut, relocated),
            "{all:?} {cut} {relocated} {both:?}"
        );
        // The doubt about the table comes after every other one.
        if matches!(
            both.owner,
            OwnerClaim::Reached {
                gap: Gap::TableEnd { .. },
                ..
            }
        ) {
            assert!(!cut);
            // No other start settles where the table ends.
            assert_eq!(both.owner.exclusion_request(Va(SITE)), None);
            owners_in_table += 1;
        }
        if let SiteClaim::Unverified(SiteDoubt::ProbablyInside {
            within,
            gap: Gap::TableEnd { .. },
            ..
        }) = both.site
        {
            assert!(!cut && spec_table_end(Says::Covered(within), relocated));
            assert_eq!(both.site.exclusion_request(Va(SITE)), None);
            sites_in_table += 1;
        }
        if !both.site.is_omitted()
            && all
                .iter()
                .any(|c| c.says == Says::NotCovered && spec_exact(c) && !c.via.exhaustive)
        {
            kept_by_open += 1;
        }
        if let Some((start, link)) = both.owner.reached() {
            let winner = find(start);
            assert!(spec_exact(winner));
            match link {
                Link::Flow => assert!(matches!(winner.says, Says::Covered(_))),
                Link::FrameStub { .. } => assert!(matches!(winner.says, Says::Stub { .. })),
            }
            if both.owner.is_exclusive() {
                exclusive += 1;
            } else {
                reached += 1;
            }
        }
        match both.site {
            SiteClaim::Confirmed { by, proof, len, .. } => {
                confirmed += 1;
                let proven = find(by);
                assert!(spec_exact(proven));
                match proof {
                    SiteProof::Flow => {
                        assert_eq!(proven.says, Says::Covered(Coverage::Start { len }))
                    }
                    SiteProof::FrameStub { target, .. } => {
                        by_stub += 1;
                        assert_eq!(target, TARGET);
                        assert_eq!(proven.says, stub(SITE, BRANCH));
                    }
                }
                // No exact flow reads the site otherwise.
                for other in all.iter().filter(|c| spec_exact(c)) {
                    assert!(!matches!(
                        other.says,
                        Says::Covered(Coverage::Inside { .. } | Coverage::Data { .. })
                    ));
                    if let Says::Covered(Coverage::Start { len: other }) = other.says {
                        assert_eq!(other, len);
                    }
                }
            }
            site if site.is_omitted() => omitted += 1,
            _ => {}
        }
        // The operand axis never drops, and confirms only an exact field
        // that encodes the target, with no exact reading against it.
        let operand = decide_operand(&evidence, TARGET);
        assert_eq!(operand.owner, both.owner);
        if let OperandClaim::Confirmed { start, len, by, .. } = operand.site {
            operands += 1;
            let proven = find(by);
            assert!(spec_exact(proven));
            assert_eq!(proven.says, Says::Covered(Coverage::Inside { start, len }));
            assert_eq!(proven.operand.map(|o| u64::from(o.value)), Some(TARGET.0));
            for other in all.iter().filter(|c| spec_exact(c)) {
                match other.says {
                    Says::Covered(at) => assert_eq!(at, Coverage::Inside { start, len }),
                    Says::Stub { handler, .. } => {
                        assert_ne!(u64::from(handler) + BASE, SITE)
                    }
                    _ => {}
                }
            }
        }
    }
    assert!(
        exclusive > 500 && reached > 500 && confirmed > 500 && omitted > 100 && by_stub > 100,
        "{exclusive} {reached} {confirmed} {omitted} {by_stub}"
    );
    assert!(
        operands > 500 && kept_by_open > 100,
        "{operands} {kept_by_open}"
    );
    assert!(
        owners_in_table > 500 && sites_in_table > 100,
        "{owners_in_table} {sites_in_table}"
    );
}

/// The operand of `target` in the instruction `INSIDE_AT`.
fn operand(mut candidate: Candidate, value: u32) -> Candidate {
    candidate.operand = Some(Encoded {
        field: OperandField::Immediate,
        value,
    });
    candidate
}

fn operand_claim(candidates: &[Candidate]) -> AddressClaim<OperandClaim> {
    decide_operand(&evidence(SITE, candidates, true), TARGET)
}

/// The operand axis confirms the instruction and field that an exact flow
/// reads at the site, never drops it, and keeps every disagreement.
#[test]
fn operand_sites_need_an_exact_field_that_encodes_the_target() {
    let reader = operand(exact(0x40_1008, WEAK, INSIDE), TARGET.0 as u32);
    let confirmed = OperandClaim::Confirmed {
        start: Va(SITE - 1),
        len: 5,
        field: OperandField::Immediate,
        by: Va(0x40_1008),
        contested_by: None,
    };
    // The window does not matter for a positive reading.
    assert_eq!(operand_claim(&[reader]).site, confirmed);
    // Another value is not this reference.
    let wrong = operand(exact(0x40_1008, WEAK, INSIDE), 0x40_1d00);
    assert_eq!(
        operand_claim(&[wrong]).site,
        OperandClaim::Unverified(OperandDoubt::NotEncoded {
            by: Va(0x40_1008),
            at: INSIDE_AT,
        })
    );
    // An exact flow that reads the site otherwise, or a stub that starts
    // there, conflicts.
    for other in [
        exact(0x40_1000, WEAK, START),
        exact(0x40_1000, WEAK, stub(SITE, BRANCH)),
        exact(
            0x40_1000,
            WEAK,
            Says::Covered(Coverage::Inside {
                start: Va(SITE - 2),
                len: 4,
            }),
        ),
    ] {
        assert!(
            matches!(
                operand_claim(&[reader, other]).site,
                OperandClaim::Unverified(OperandDoubt::Conflict { .. })
            ),
            "{other:?}"
        );
    }
    // A weak reading, or a stub past its start, only contests it.
    for other in [
        open(0x40_1000, WEAK, START),
        exact(0x40_1000, WEAK, stub(SITE - 5, StubStart::NotStart)),
    ] {
        assert!(
            matches!(
                operand_claim(&[reader, other]).site,
                OperandClaim::Confirmed {
                    contested_by: Some(Va(0x40_1000)),
                    ..
                }
            ),
            "{other:?}"
        );
    }
    // A quota that refused a competitor keeps the confirmation and the
    // refusal.
    let refused = exact(0x40_1000, WEAK, Says::Exhausted(CfgResource::Redecode));
    let both = operand_claim(&[reader, refused]);
    assert_eq!(both.site, confirmed);
    assert_eq!(both.refusal, Some(Exhaustion::Cfg(CfgResource::Redecode)));
    // Only weak flows.
    let weak = operand(open(0x40_1008, WEAK, INSIDE), TARGET.0 as u32);
    assert!(matches!(
        operand_claim(&[weak]).site,
        OperandClaim::Unverified(OperandDoubt::WeakOnly { encodes: true, .. })
    ));
}

#[test]
fn a_weakness_that_comes_from_a_quota_or_a_limit_names_it() {
    let partial = |reason| Weakness::Partial {
        status: FlowStatus::Partial(reason),
    };
    for (weakness, limit) in [
        (Weakness::Greedy, Some(CfgResource::FlowWork)),
        (
            partial(PartialReason::Resource(CfgResource::Redecode)),
            Some(CfgResource::Redecode),
        ),
        (
            partial(PartialReason::Resource(CfgResource::Instructions)),
            Some(CfgResource::Instructions),
        ),
        (
            partial(PartialReason::CacheThrash),
            Some(CfgResource::RetainedMemory),
        ),
        (partial(PartialReason::InvalidInstruction), None),
        (partial(PartialReason::StructuralConflict), None),
        (partial(PartialReason::UnresolvedTarget), None),
        (Weakness::OpenPath { edge: None }, None),
        (
            Weakness::Unreliable {
                status: FlowStatus::Complete,
            },
            None,
        ),
    ] {
        assert_eq!(weakness.limit(), limit.map(Exhaustion::Cfg), "{weakness:?}");
    }
}

#[test]
fn a_flow_that_a_budget_weakened_marks_the_claim_and_a_structural_limit_does_not() {
    let winner = exact(0x40_1008, WEAK, START);
    let flow_work = Some(Exhaustion::Cfg(CfgResource::FlowWork));
    // A competitor that its own quota or the greedy fallback weakened marks
    // the claim, whether it holds the address or not, and the owner stays
    // reached.
    for other in [
        stopped(0x40_1000, WEAK, Says::NotCovered),
        stopped(0x40_1000, STRONG, INSIDE),
        greedy(0x40_1000, WEAK, Says::NotCovered),
    ] {
        let both = claim(&[winner, other], false);
        assert_eq!(both.weakened, flow_work, "{other:?}");
        assert_eq!(both.refusal, None);
        assert!(
            matches!(both.owner, OwnerClaim::Reached { .. }),
            "{other:?}"
        );
    }
    // The owner itself, when only its weak flow holds the address.
    let single = candidate(
        via(
            0x40_1000,
            WEAK,
            FlowStatus::Partial(PartialReason::Resource(CfgResource::SingleFlow)),
            OverlapResolution::Exact,
        ),
        false,
        None,
        START,
    );
    let alone = claim(&[single], false);
    assert!(matches!(alone.owner, OwnerClaim::Probable { .. }));
    assert_eq!(
        alone.weakened,
        Some(Exhaustion::Cfg(CfgResource::SingleFlow))
    );
    // A structural limit, an open path, an invalid instruction and an exact
    // flow do not depend on the budget.
    let rounds = candidate(
        via(
            0x40_1000,
            WEAK,
            FlowStatus::Partial(PartialReason::Resource(CfgResource::RecoveryRounds)),
            OverlapResolution::Exact,
        ),
        false,
        None,
        Says::NotCovered,
    );
    for other in [
        rounds,
        open(0x40_1000, WEAK, Says::NotCovered),
        broken(0x40_1000, WEAK, Says::NotCovered),
        exact(0x40_1000, WEAK, Says::NotCovered),
    ] {
        assert_eq!(claim(&[winner, other], false).weakened, None, "{other:?}");
    }
    assert_eq!(
        budget_cause(FlowStatus::Complete, OverlapResolution::Greedy),
        flow_work
    );
    assert_eq!(
        budget_cause(FlowStatus::Complete, OverlapResolution::Exact),
        None
    );
}

/// Which states of a site a second examination may not answer over a first
/// one. A jump through a table has the ones of its site, and a reference keeps
/// its mark, so none of its states is one.
#[test]
fn only_a_claim_that_denies_the_site_turns_a_second_examination_down() {
    let by = Va(0x40_1000);
    let status = Weakness::Partial {
        status: FlowStatus::Complete,
    };
    let weak = |start| {
        SiteClaim::Unverified(SiteDoubt::WeakOnly {
            by,
            weakness: status,
            start,
        })
    };
    let stub = |check| {
        SiteClaim::Unverified(SiteDoubt::Stub {
            handler: by,
            by,
            check,
        })
    };
    let inside = Coverage::Inside { start: by, len: 5 };
    let denying = [
        SiteClaim::InsideInstruction {
            start: by,
            len: 5,
            by,
        },
        SiteClaim::InsideData {
            start: by,
            len: 8,
            kind: DataKind::AddressTable,
            by,
        },
        SiteClaim::Unverified(SiteDoubt::ProbablyInside {
            by,
            within: inside,
            gap: Gap::StrongerCovers { other: by },
        }),
        SiteClaim::Unverified(SiteDoubt::Conflict {
            first: by,
            second: by,
        }),
        weak(false),
        stub(StubCheck::NotStubStart),
    ];
    let jump = |site| JumpClaim {
        site,
        exact: [None; MAX_CANDIDATES],
        weak: None,
        contested: Some(by),
    };
    for claim in denying {
        assert!(claim.denies() && jump(claim).denies(), "{claim:?}");
    }
    let keeping = [
        weak(true),
        stub(StubCheck::WeakFlow(status)),
        stub(StubCheck::NotDirectBranch),
        stub(StubCheck::TargetMismatch { target: by }),
        SiteClaim::Unverified(SiteDoubt::NoCoverage {
            examined: 4,
            stop: Stop::Window,
        }),
    ];
    for claim in keeping {
        assert!(!claim.denies() && !jump(claim).denies(), "{claim:?}");
    }

    let weak = |encodes| {
        OperandClaim::Unverified(OperandDoubt::WeakOnly {
            by,
            weakness: status,
            at: inside,
            encodes,
        })
    };
    let other = OperandClaim::Unverified(OperandDoubt::NotEncoded { by, at: inside });
    let disagrees = OperandClaim::Unverified(OperandDoubt::Conflict {
        first: by,
        second: by,
    });
    for claim in [other, disagrees, weak(false), weak(true)] {
        assert!(!claim.denies(), "{claim:?}");
    }
}
