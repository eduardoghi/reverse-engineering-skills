//! What the second pass charges for its sites, lists and sorts, and what it does
//! with the sites when the parent cannot pay for them.

use super::*;
use crate::case::Arithmetic;
use crate::cfg::{CfgResource, UnresolvedReason};
use crate::locate::Place;
use crate::x86::Register;
use crate::{Limits, PeView};

#[allow(clippy::duplicate_mod)]
#[path = "../../../tests/support/locate_images.rs"]
mod locate_images;

use locate_images::{BASE, Pe};

/// A map without entries.
fn empty_map(evidence: CaseEvidence) -> CaseMap {
    CaseMap {
        site: Va(BASE),
        selector: Register::EAX,
        bound: 0,
        default: None,
        table: Va(BASE),
        index_table: None,
        chain: Va(BASE),
        arithmetic: Arithmetic::Steps {
            steps: Vec::new(),
            checked: true,
        },
        label_offset: None,
        slots: Vec::new(),
        evidence,
        unfollowed: None,
    }
}

#[test]
fn a_parent_that_cannot_pay_for_the_list_cuts_the_sites_that_it_would_have() {
    let start = Va(BASE + 0x1000);
    let place = Place::OutsideImage;
    let refused = CaseOutcome::Refused {
        reason: UnresolvedReason::JumpTableAmbiguousBound,
        start,
        weakness: None,
    };
    let spent = Exhaustion::Cfg(CfgResource::SessionWork);
    let nearest = Some(start);
    let read = |why| CaseOutcome::Map(empty_map(CaseEvidence::Unanchored { why }));
    let (first, second) = (start, start);
    let no_map = FromBytes::NoMap {
        start,
        refusal: None,
        limit: None,
    };
    // Each kind of answer, and the turn of the second pass that may answer in
    // its place.
    let kinds = [
        (refused, Some(Turn::NoMap)),
        (CaseOutcome::NoBound, Some(Turn::NoMap)),
        (
            read(FromBytes::Uncovered { nearest }),
            Some(Turn::FromBytes),
        ),
        (read(no_map), Some(Turn::FromBytes)),
        (
            read(FromBytes::Disagree { first, second }),
            Some(Turn::FromBytes),
        ),
        (CaseOutcome::NotHeld { start }, Some(Turn::NoMap)),
        (
            CaseOutcome::OwnersDisagree { first, second },
            Some(Turn::NoMap),
        ),
        (CaseOutcome::NotRecovered { nearest }, Some(Turn::NoMap)),
        // A quota already kept the first one from an answer.
        (
            read(FromBytes::Cut {
                cause: spent,
                nearest,
            }),
            None,
        ),
        (
            CaseOutcome::Map(empty_map(CaseEvidence::Flow { start })),
            None,
        ),
        (CaseOutcome::NoJump, None),
        (
            CaseOutcome::NotThroughTable {
                jump: "jmp eax".to_owned(),
            },
            None,
        ),
        (
            CaseOutcome::Inside {
                start,
                at: start,
                data: false,
            },
            None,
        ),
        (CaseOutcome::SitesDisagree { first, second }, None),
        (CaseOutcome::NotAnalyzed(spent), None),
        (CaseOutcome::NotCode(place), None),
    ];
    // Every answer three times, with flows that refused no table for its bound,
    // with one that did, and with one that did where two of them disagree about
    // the site. The sites come in descending order.
    let group = |at: usize| at / kinds.len();
    let count = 3 * kinds.len();
    let order = Vec::from_iter((0..count).rev());
    let claims = Vec::from_iter((0..count).map(|at| {
        let mut claim = AddressClaim::not_code(place);
        claim.extendable = group(at) > 0;
        if group(at) == 2 {
            claim.site = SiteClaim::Unverified(SiteDoubt::Conflict { first, second });
        }
        claim
    }));
    let of = |at: usize| &kinds[at % kinds.len()];
    let first = Vec::from_iter(order.iter().map(|&at| Some(of(at).0.clone())));
    let turn = |at: usize| of(at).1.filter(|_| group(at) == 1);
    let passes = 2 * count as u64;
    let bytes = 8 * size_of::<u32>() as u64;
    let whole = Limits::default();
    for (work, memory_bytes, cause) in [
        (passes, bytes, None),
        (passes - 1, bytes, Some(CfgResource::ParentWork)),
        (0, bytes, Some(CfgResource::ParentWork)),
        (passes, bytes - 1, Some(CfgResource::ParentMemory)),
    ] {
        let mut budget = Budget::new(Limits {
            work,
            memory_bytes,
            ..whole
        });
        let mut distinct = first.clone();
        let mut unchecked = None;
        let turns =
            super::picked(&mut budget, &claims, &order, &mut distinct, &mut unchecked).unwrap();
        assert_eq!(
            turns.each_ref().map(|&(number, _)| number),
            [Turn::NoMap, Turn::FromBytes]
        );
        let Some(cause) = cause.map(Exhaustion::Cfg) else {
            for (number, list) in &turns {
                let expected = order.iter().filter(|&&at| turn(at) == Some(*number));
                assert!(list.iter().map(|&at| at as usize).eq(expected.copied()));
            }
            assert_eq!((&distinct, unchecked), (&first, None));
            assert_eq!(
                (budget.used().work, budget.used().memory_bytes),
                (passes, bytes)
            );
            continue;
        };
        assert!(turns.iter().all(|(_, list)| list.is_empty()));
        // Each map stays and is counted. The one that names no flow says that a
        // quota ended.
        assert_eq!(unchecked, Some((3, cause)));
        for ((&at, new), old) in order.iter().zip(&distinct).zip(&first) {
            let cut = match (turn(at), &of(at).0) {
                (Some(Turn::NoMap), _) => CaseOutcome::NotAnalyzed(cause),
                (Some(Turn::FromBytes), old) if *old == read(FromBytes::Uncovered { nearest }) => {
                    read(FromBytes::Cut { cause, nearest })
                }
                _ => old.clone().unwrap(),
            };
            assert_eq!(new, &Some(cut), "{at} {cause:?}");
        }
    }
}

#[test]
fn each_site_pays_for_the_steps_over_it() {
    let mut pe = Pe::new();
    pe.export("Plain", 0x1100).code(0x1100, &[0xc3]);
    let data = pe.build();
    // Addresses of no image, whose claims give no start to read.
    let count = 1_000;
    let sites = Vec::from_iter((0..count as u64).map(Va));
    let paid = |all: bool| {
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        analysis.prepare_locator().unwrap();
        let before = analysis.budget().used().work;
        if all {
            let positions = Vec::from_iter(0..count);
            let asked = Sites {
                sites: &sites,
                claims: &[],
                order: &positions,
                turn: Some(Turn::NoMap),
            };
            assert!(
                answers(&mut analysis, &asked, &positions)
                    .unwrap()
                    .is_empty()
            );
        } else {
            let jumps = Vec::from_iter(sites.iter().copied().map(JumpSite));
            analysis.jump_claims(&jumps).unwrap();
        }
        analysis.budget().used().work - before
    };
    assert_eq!(paid(true) - paid(false), count as u64 * SITE_WORK);
}

#[test]
fn the_readings_pay_for_their_sorts_and_searches() {
    let mut pe = Pe::new();
    pe.export("Plain", 0x1100).code(0x1100, &[0xc3]);
    let data = pe.build();
    let start = Va(BASE + 0x1100);
    // One flow without a table answers for as many sites.
    let paid = |count: usize| {
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        let jumps = vec![JumpSite(start); count];
        let mut pending = Vec::from_iter((0..count).map(|jump| (start, jump)));
        let read = analysis.with_flows(|flows, cache, cfg| {
            let before = cfg.stats().query_work;
            read_starts(flows, cache, cfg, &jumps, &mut pending, &mut Vec::new())?;
            Ok::<_, CfgError>(cfg.stats().query_work - before)
        });
        read.unwrap().unwrap()
    };
    // A sort before the flow and one after it, and a search for each site.
    let sorts = 2 * (sort_work(1_024) - sort_work(1));
    assert!(paid(1_024) - paid(1) >= sorts + 1_023 * search_work(0));
}
