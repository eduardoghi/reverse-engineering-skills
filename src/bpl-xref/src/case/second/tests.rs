//! What the second pass charges for its sites, lists and sorts, and what it does
//! with the sites when the parent cannot pay for them.

use super::super::{CaseOptions, case_maps, case_maps_with};
use super::*;
use crate::Limits;
use crate::cfg::{CfgLimits, CfgResource, UnresolvedReason};
use crate::claim::{Exclusion, Link, SiteAxis, SiteProof, Stop, Weakness};
use crate::locate::{Place, Strength};
use crate::program::ProgramSet;
use crate::x86::{Decoder, Register};

#[allow(clippy::duplicate_mod)]
#[path = "../../../tests/support/locate_images.rs"]
mod locate_images;

use locate_images::{BASE, Pe};

/// With the second pass or without it.
fn passes(again: bool) -> CaseOptions {
    CaseOptions {
        again,
        ..CaseOptions::default()
    }
}

/// `push ebp; mov ebp, esp; mov eax, [ebp+8]; cmp eax, last; jg X; test eax,
/// eax; jl X`, 15 bytes, with a return at X. Only a region sees both tests.
fn tested(pe: &mut Pe, start: u32, last: u8) {
    pe.code(start, &[0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08]);
    pe.code(start + 6, &[0x83, 0xf8, last]);
    pe.code(start + 9, &[0x7f, 0x25, 0x85, 0xc0, 0x7c, 0x21]);
    pe.code(start + 0x30, &[0x5d, 0xc3]);
}

/// `jmp near`, 5 bytes.
fn near(pe: &mut Pe, rva: u32, target: u32) {
    pe.code(rva, &[0xe9]);
    pe.code(rva + 1, &(target as i32 - (rva as i32 + 5)).to_le_bytes());
}

/// `jmp [eax*4+T]` with `entries`, each to a return of its own.
fn table_jump(pe: &mut Pe, rva: u32, table: u32, entries: u32) {
    pe.code(rva, &[0xff, 0x24, 0x85]).pointer(rva + 3, table);
    for entry in 0..entries {
        let case = table + 0x40 + 4 * entry;
        pe.pointer(table + 4 * entry, case).code(case, &[0xc3]);
    }
}

#[test]
fn the_second_pass_pays_for_the_memory_of_every_list_it_makes() {
    // Two functions enter the jump at 0x1407, one with zero and one with 0 to
    // 5. The jump at 0x150f has 0 to 2, and its site is asked twice.
    let mut pe = Pe::new();
    pe.export("@Unit@Zero$qqrv", 0x1100).export("Own", 0x1500);
    pe.code(0x1100, &[0x31, 0xc0]);
    near(&mut pe, 0x1102, 0x1407);
    tested(&mut pe, 0x1200, 5);
    near(&mut pe, 0x120f, 0x1407);
    table_jump(&mut pe, 0x1407, 0x1440, 6);
    tested(&mut pe, 0x1500, 2);
    table_jump(&mut pe, 0x150f, 0x1540, 3);
    let data = pe.build();
    let [shared, own] = [0x1407, 0x150f].map(|rva| Va(BASE + rva));
    let sites = [shared, own, own];

    // What a call pays with the second pass, or without it and with the claims
    // that the pass makes and the search for other ways into the jumps of the
    // maps that it gives.
    let paid = |again: bool, maps: &mut [Option<CaseOutcome>]| {
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        let report = case_maps_with(&mut analysis, &sites, passes(again)).unwrap();
        if again {
            let sizes = report.outcomes().map(|outcome| match outcome {
                CaseOutcome::Map(map) => (map.slots.len(), map.starts.len()),
                _ => panic!("no map in {outcome:?}"),
            });
            assert_eq!(sizes.collect::<Vec<_>>(), [(6, 2), (3, 0), (3, 0)]);
            for (map, outcome) in maps.iter_mut().zip(report.outcomes()) {
                *map = Some(outcome.clone());
            }
        } else {
            let distinct = [JumpSite(shared), JumpSite(own)];
            analysis.jump_claims(&distinct).unwrap();
            super::super::ways::search(&mut analysis, maps, ProgramSet::ALL, |_| None).unwrap();
        }
        analysis.budget().used().memory_bytes
    };

    // The list of the sites, and for each one its new answer, how many times
    // it was asked and where the reading of its map begins.
    let asked = size_of::<u32>()
        + size_of::<Option<CaseOutcome>>()
        + size_of::<usize>()
        + size_of::<(Va, Hold, usize)>();
    // Its position, its jump, the starts of its claim and its answer here.
    let own_lists = size_of::<usize>()
        + size_of::<JumpSite>()
        + MAX_CANDIDATES * size_of::<(Va, usize)>()
        + size_of::<Answer>();
    // Three readings, which are sorted by a list of their places, and the ones
    // of a site at a time.
    let places = 3 * size_of::<u32>();
    let readings = 3 + MAX_CANDIDATES;
    // The entries of each reading, and of the union before it drops the value
    // that both starts have.
    let slots = (1 + 6 + 3) + (1 + 6);
    // Two for each reading, and room for three of each one in the union.
    let exits = 3 * 2 + 2 * 3;
    // The parts of the code between the tests and the jump, two for each start of
    // the shared jump and one for the other.
    let parts = 5;
    // The decoder checks the readings of the new maps.
    let lists = Decoder::factory_bytes()
        + 2 * (asked + own_lists)
        + places
        + readings * size_of::<Reading>()
        + slots * size_of::<Slot>()
        + exits * size_of::<Va>()
        + parts * size_of::<(u32, u32)>()
        + 2 * size_of::<StartValues>();
    let mut maps = [None, None];
    let whole = paid(true, &mut maps);
    assert_eq!(whole - paid(false, &mut maps), lists as u64);
}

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
        region: None,
        starts: Vec::new(),
        ways: super::super::Ways::Unproven,
        place: crate::case::ways::Place::default(),
    }
}

#[test]
fn a_map_keeps_one_doubt_of_the_starts_that_the_first_claim_names() {
    let [start, low, high] = [0x1100, 0x1200, 0x1300].map(|rva| Va(BASE + rva));
    let strength = Strength::Weak;
    let probable = |start| OwnerClaim::Probable {
        start,
        strength,
        weakness: Weakness::Greedy,
        examined: 1,
        stop: Stop::Span,
    };
    let exclusive = |start| OwnerClaim::Exclusive {
        start,
        strength,
        link: Link::Flow,
        by: Exclusion::Window,
    };
    let conflict = |first, second, reached| OwnerClaim::Conflict {
        first,
        second,
        strength,
        reached,
    };
    let nobody = OwnerClaim::NotRecovered {
        nearest: Some(low),
        limit: None,
        examined: 1,
        stop: Stop::Span,
    };
    let weak = |other| Gap::WeakCover { other };
    let exact = |other| Gap::ExactCover { other };
    let flow = CaseEvidence::Flow { start };
    let not_exclusive = |gap| CaseEvidence::NotExclusive { start, gap };
    let united = |gap| CaseEvidence::United { gap };
    let window = Gap::Window { farthest: low };
    let stronger = Gap::StrongerCovers { other: low };
    for (evidence, starts, owner, kept) in [
        // Another start than the ones of the map.
        (flow, &[][..], probable(low), not_exclusive(weak(low))),
        (flow, &[], exclusive(low), not_exclusive(exact(low))),
        (
            not_exclusive(window),
            &[],
            probable(low),
            not_exclusive(weak(low)),
        ),
        (
            united(None),
            &[start, high],
            probable(low),
            united(Some(weak(low))),
        ),
        // It takes the place of the one that the claim of the map names.
        (
            not_exclusive(weak(low)),
            &[],
            probable(high),
            not_exclusive(weak(high)),
        ),
        // The lowest of two, as its flow is.
        (flow, &[], conflict(high, low, 0), not_exclusive(weak(low))),
        (flow, &[], conflict(high, low, 1), not_exclusive(weak(low))),
        (flow, &[], conflict(high, low, 2), not_exclusive(exact(low))),
        (flow, &[], conflict(low, high, 1), not_exclusive(exact(low))),
        (
            not_exclusive(weak(high)),
            &[],
            conflict(high, low, 0),
            not_exclusive(weak(low)),
        ),
        (
            united(Some(weak(high))),
            &[start],
            conflict(high, low, 2),
            united(Some(exact(low))),
        ),
        // The other one, when the map has the lowest.
        (
            flow,
            &[start, low],
            conflict(high, low, 1),
            not_exclusive(exact(high)),
        ),
        (
            flow,
            &[start, low],
            conflict(low, high, 1),
            not_exclusive(weak(high)),
        ),
        (
            flow,
            &[],
            conflict(start, low, 2),
            not_exclusive(exact(low)),
        ),
        // The claim of the map already says it, and may say more.
        (
            not_exclusive(stronger),
            &[],
            probable(low),
            not_exclusive(stronger),
        ),
        (
            united(Some(weak(low))),
            &[start],
            conflict(high, low, 2),
            united(Some(weak(low))),
        ),
        // Nothing to keep.
        (flow, &[], probable(start), flow),
        (
            not_exclusive(window),
            &[],
            probable(start),
            not_exclusive(window),
        ),
        (flow, &[start, low], probable(low), flow),
        (
            united(None),
            &[low, high],
            conflict(high, low, 2),
            united(None),
        ),
        (flow, &[], nobody, flow),
        (united(None), &[start], nobody, united(None)),
    ] {
        let mut map = empty_map(evidence);
        map.starts.extend(starts.iter().map(|&start| StartValues {
            start,
            low: 0,
            last: 0,
            unfollowed: None,
        }));
        keep_holder(&mut map, &owner);
        assert_eq!(map.evidence, kept, "{evidence:?} {starts:?} {owner:?}");
    }
}

/// A flow that reads the jump is never said to give no map there.
#[test]
fn two_flows_hold_a_jump_that_one_of_them_reads() {
    let [low, high] = [0x1100, 0x1200].map(|rva| Va(BASE + rva));
    let (strength, stop) = (Strength::Strong, Stop::Span);
    let reached = |start| OwnerClaim::Reached {
        start,
        strength,
        link: Link::Flow,
        gap: Gap::Window { farthest: low },
    };
    let both = OwnerClaim::Conflict {
        first: high,
        second: low,
        strength,
        reached: 2,
    };
    let nobody = OwnerClaim::NotRecovered {
        nearest: Some(low),
        limit: None,
        examined: 1,
        stop,
    };
    let read = SiteClaim::Confirmed {
        len: 7,
        by: low,
        proof: SiteProof::Flow,
        contested_by: None,
    };
    let conflict = SiteClaim::Unverified(SiteDoubt::Conflict {
        first: low,
        second: high,
    });
    let inside = SiteClaim::InsideInstruction {
        start: Va(BASE + 0x1300),
        len: 5,
        by: low,
    };
    let bytes = SiteClaim::Unverified(SiteDoubt::NoCoverage { examined: 1, stop });
    let disagree = |first, second| Some(CaseOutcome::OwnersDisagree { first, second });
    let none = |start| Some(CaseOutcome::NotHeld { start });
    for (readers, site, owner, answer) in [
        // Both read it, whatever the claim says.
        (&[low, high][..], read, both, disagree(low, high)),
        (&[low, high], read, reached(high), disagree(low, high)),
        // One does and the other one has it inside an instruction.
        (&[], conflict, reached(low), disagree(low, high)),
        (&[], conflict, both, disagree(low, high)),
        // One does and the other one has it in the stub of a frame.
        (&[low], read, both, disagree(high, low)),
        (&[low], read, reached(high), none(high)),
        // None does.
        (&[], inside, both, none(high)),
        (&[], inside, reached(low), none(low)),
        (&[], bytes, nobody, None),
    ] {
        let claim = AddressClaim {
            owner,
            site: JumpClaim {
                site,
                exact: [None; MAX_CANDIDATES],
                weak: None,
                contested: None,
            },
            refusal: None,
            weakened: None,
            extendable: false,
            limit: None,
            cut: None,
        };
        let readings = Vec::from_iter(readers.iter().map(|&start| Reading {
            jump: 0,
            start,
            map: empty_map(CaseEvidence::Flow { start }),
            since: None,
        }));
        let said = without_a_map(&claim, [readings.first(), readings.get(1)]);
        assert_eq!(said, answer, "{readers:?} {site:?} {owner:?}");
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
    // A sort before the flow and one after it, and two searches for each site.
    let sorts = 2 * (sort_work(1_024) - sort_work(1));
    assert!(paid(1_024) - paid(1) >= sorts + 1_023 * 2 * search_work(0));
}

/// The flow of each start is asked for once, in whatever order its jumps come.
#[test]
fn a_flow_answers_all_of_its_jumps_at_once() {
    let mut pe = Pe::new();
    let starts = [("One", 0x1100), ("Two", 0x1200)].map(|(name, rva)| {
        pe.export(name, rva).code(rva, &[0xc3]);
        Va(BASE + u64::from(rva))
    });
    let data = pe.build();
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let jumps = [JumpSite(starts[0]); 4];
    let mut pending = Vec::from_iter((0..4).map(|jump| (starts[jump % 2], jump)));
    let asked = analysis.with_flows(|flows, cache, cfg| {
        read_starts(flows, cache, cfg, &jumps, &mut pending, &mut Vec::new())?;
        Ok::<_, CfgError>(cache.stats.extensions.asked)
    });
    assert_eq!(asked.unwrap().unwrap(), 2);
}

/// A flow that a quota keeps from being read gives no reading, and its jumps
/// then say which quota ended.
#[test]
fn a_flow_that_a_quota_keeps_from_being_read_names_the_quota() {
    let mut pe = Pe::new();
    pe.export("Plain", 0x1100).code(0x1100, &[0xc3]);
    let data = pe.build();
    let start = Va(BASE + 0x1100);
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    // The two sorts of one reading and nothing more.
    let limits = CfgLimits {
        session_work: 2 * sort_work(1),
        ..CfgLimits::default()
    };
    let mut analysis = Analysis::with_session_limits(&view, &mut budget, limits);
    let quota = analysis.with_flows(|flows, cache, cfg| {
        let (jumps, mut pending) = ([JumpSite(start)], [(start, 0)]);
        read_starts(flows, cache, cfg, &jumps, &mut pending, &mut Vec::new())
    });
    let ended = Exhaustion::Cfg(CfgResource::SessionWork);
    assert_eq!(quota.unwrap().unwrap(), Some(ended));
}

#[test]
fn a_union_pays_for_the_sort_of_its_entries() {
    // Two functions enter the jump at 0x1407, the stronger one with 0 to 99
    // and the other with 0 to `last`. With the same values the map is the one
    // of the owner, and nothing is sorted.
    let paid = |last: u8| {
        let mut pe = Pe::new();
        pe.export("Owner", 0x1100);
        for (start, last) in [(0x1100, 99), (0x1200, last)] {
            tested(&mut pe, start, last);
            near(&mut pe, start + 15, 0x1407);
        }
        pe.code(0x1407, &[0xff, 0x24, 0x85]).pointer(0x140a, 0x1440);
        for entry in 0..100 {
            pe.pointer(0x1440 + 4 * entry, 0x1600);
        }
        pe.code(0x1600, &[0xc3]);
        let data = pe.build();
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        let site = Va(BASE + 0x1407);
        let report = case_maps(&mut analysis, &[site]).unwrap();
        let Some(CaseOutcome::Map(map)) = report.outcomes().next() else {
            panic!("{report:?}");
        };
        assert_eq!((map.slots.len(), map.starts.len()), (100, 2));
        analysis.session_budget().unwrap().stats().query_work
    };
    assert!(paid(98) >= paid(99) + sort_work(199));
}

#[test]
fn a_union_pays_for_each_pass_over_its_lists() {
    let [first, second] = [0x1100, 0x1200].map(|rva| Va(BASE + rva));
    let owner = OwnerClaim::Conflict {
        first,
        second,
        strength: Strength::Weak,
        reached: 2,
    };
    let claim = AddressClaim {
        owner,
        site: JumpClaim::outside(Place::OutsideImage),
        refusal: None,
        weakened: None,
        extendable: true,
        limit: None,
        cut: None,
    };
    for counts in [[1, 1], [6, 1], [99, 100]] {
        let mut readings = Vec::from_iter([first, second].into_iter().zip(counts).map(
            |(start, count): (Va, u32)| {
                let mut map = empty_map(CaseEvidence::Flow { start });
                map.region = Some(CaseRegion::default());
                map.slots.extend((0..count).map(|value| Slot {
                    value,
                    entry: value,
                    target: start,
                    outside_span: false,
                }));
                Reading {
                    jump: 0,
                    start,
                    map,
                    since: None,
                }
            },
        ));
        let mut budget = Budget::default();
        let limits = CfgLimits::for_budget(&budget, 0x1000);
        let mut cfg = CfgBudget::new(&mut budget, limits);
        let union = united(&mut cfg, &claim, &mut readings).unwrap().unwrap();
        assert_eq!(union.map.slots.len(), counts[0].max(counts[1]) as usize);
        // The entries are copied, lose the repeated ones and are numbered. The
        // exits, three of each start at most, are copied and lose them too.
        let entries = u64::from(counts[0] + counts[1]);
        let sorts = sort_work(entries as usize) + sort_work(6);
        let passes = 3 * entries + 2 * 6;
        assert_eq!(cfg.stats().query_work, sorts + passes, "{counts:?}");
    }
}
