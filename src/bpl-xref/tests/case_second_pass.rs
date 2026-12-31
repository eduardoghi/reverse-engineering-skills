#![forbid(unsafe_code)]

//! The second pass of `case`. A site without a map, whose claim read a table
//! refused for its bound, is asked again over extended flows. Only a map
//! replaces its first answer, no quota turns an answer into another, and the
//! map says which starts give its values and what they leave open.

use bpl_xref::analysis::Analysis;
use bpl_xref::callers::WayKind;
use bpl_xref::case::{
    CaseEvidence, CaseMap, CaseOptions, CaseOutcome, CaseReport, FromBytes, StartValues, Ways,
    case_maps_with, run_case, run_case_with,
};
use bpl_xref::cfg::{
    CfgBudget, CfgLimits, CfgResource, ExtensionStats, FlowCache, FlowOptions, FlowStatus,
    PartialReason, Unfollowed, UnresolvedReason,
};
use bpl_xref::claim::{Gap, JumpSite, OwnerClaim, Unsettled};
use bpl_xref::locate::Exhaustion;
use bpl_xref::{Budget, ClassIndex, CodeIndex, ExportTable, ImportTable, Limits, PeView, Va};

#[path = "support/locate_images.rs"]
mod locate_images;
#[path = "support/ways_answers.rs"]
mod ways_answers;
#[path = "support/ways_text.rs"]
mod ways_text;
use locate_images::*;
use ways_answers::as_searched;
use ways_text::without_ways;

/// With the second pass or without it.
fn passes(again: bool) -> CaseOptions {
    CaseOptions {
        again,
        ..CaseOptions::default()
    }
}

fn va(rva: u32) -> Va {
    Va(BASE + u64::from(rva))
}

fn short(pe: &mut Pe, rva: u32, opcode: u8, target: u32) {
    let delta = i64::from(target) - i64::from(rva + 2);
    pe.code(rva, &[opcode, i8::try_from(delta).unwrap() as u8]);
}

/// `jmp near`, 5 bytes.
fn near(pe: &mut Pe, rva: u32, target: u32) {
    pe.code(rva, &[0xe9]);
    pe.code(rva + 1, &(target as i32 - (rva as i32 + 5)).to_le_bytes());
}

/// `jmp [index*4 + table]`, 7 bytes. `sib` selects the index (0x85 eax, 0x8d
/// ecx, 0x95 edx).
fn table_jump(pe: &mut Pe, rva: u32, sib: u8, table: u32) {
    pe.code(rva, &[0xff, 0x24, sib]);
    pe.pointer(rva + 3, table);
}

fn table(pe: &mut Pe, rva: u32, targets: &[u32]) {
    for (position, &target) in targets.iter().enumerate() {
        pe.pointer(rva + 4 * position as u32, target);
    }
}

fn returns(pe: &mut Pe, targets: &[u32]) {
    for &target in targets {
        pe.code(target, &[0x5d, 0xc3]);
    }
}

/// The nine entries of [`guard`] for the table base `start + 0x40`.
const FILL_ENTRIES: u32 = 9;

/// `cmp ecx, 0x20; ja X; sub ecx, 8; jg Y; jmp [ecx*4+T]` at `at`, the shape
/// of `FillChar`, which only a region bounds, with the values -8 to 0. The
/// tables, the exits and the jump lie at fixed places after `base`. Returns
/// the jump.
fn guard(pe: &mut Pe, at: u32, base: u32, cases: &[u32]) -> u32 {
    pe.code(at, &[0x83, 0xf9, 0x20]);
    short(pe, at + 3, 0x77, base + 0x70);
    pe.code(at + 5, &[0x83, 0xe9, 0x08]);
    short(pe, at + 8, 0x7f, base + 0x72);
    table_jump(pe, at + 10, 0x8d, base + 0x40);
    let targets: Vec<u32> = (0..FILL_ENTRIES)
        .map(|entry| cases[entry as usize % cases.len()])
        .collect();
    table(pe, base + 0x20, &targets);
    returns(pe, &[base + 0x70, base + 0x72]);
    at + 10
}

/// A function at `start` with a prologue and [`guard`]. Returns the jump.
fn fill(pe: &mut Pe, start: u32, cases: &[u32]) -> u32 {
    pe.code(start, &[0x55, 0x8b, 0xec]);
    guard(pe, start + 3, start, cases)
}

/// The function of [`fill`] with two bodies of its own, exported.
fn exported_fill(pe: &mut Pe, name: &str, start: u32) -> u32 {
    pe.export(name, start);
    returns(pe, &[start + 0x50, start + 0x58]);
    fill(pe, start, &[start + 0x50, start + 0x58])
}

/// `push ebp; mov ebp, esp; mov eax, [ebp+8]; jmp dispatch`, 11 bytes.
fn caller(pe: &mut Pe, start: u32, dispatch: u32) {
    pe.code(start, &[0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08]);
    near(pe, start + 6, dispatch);
}

/// Leaves a call as all that tells of the start at `rva`, with bytes before it
/// that end no function and the call 0x80 bytes after it.
fn only_called(pe: &mut Pe, rva: u32) {
    pe.code(rva - 11, b"\x0aABCDEFGHIJ");
    pe.code(rva + 0x80, &[0xe8, 0x7b, 0xff, 0xff, 0xff, 0xc3]);
}

/// `cmp eax, 2; ja; jmp J` at `at`, with the jump through its three entries at
/// `J`, 0x100 bytes after, where the bytes right above it show no bound.
/// Returns the jump.
fn far_chain(pe: &mut Pe, at: u32) -> u32 {
    let jump = at + 0x100;
    pe.code(at, &[0x83, 0xf8, 0x02]);
    short(pe, at + 3, 0x77, at + 0x70);
    near(pe, at + 5, jump);
    table_jump(pe, jump, 0x85, jump + 0x40);
    table(pe, jump + 0x40, &[jump + 0x50, jump + 0x60, jump + 0x50]);
    returns(pe, &[jump + 0x50, jump + 0x60, at + 0x70]);
    jump
}

/// `cmp eax, 2; ja; jmp [eax*4+T]` at `at` with three entries. Returns the
/// jump.
fn chain(pe: &mut Pe, at: u32) -> u32 {
    pe.code(at, &[0x83, 0xf8, 0x02]);
    short(pe, at + 3, 0x77, at + 0x70);
    table_jump(pe, at + 5, 0x85, at + 0x40);
    table(pe, at + 0x40, &[at + 0x50, at + 0x60, at + 0x50]);
    returns(pe, &[at + 0x50, at + 0x60, at + 0x70]);
    at + 5
}

/// How one run is limited.
#[derive(Clone, Copy, Default)]
struct Under<'k> {
    session: Option<&'k dyn Fn(&mut CfgLimits)>,
    parent: Option<Limits>,
}

fn report(data: &[u8], sites: &[Va], again: bool, under: Under<'_>) -> Result<CaseReport, String> {
    let mut budget = Budget::new(under.parent.unwrap_or_default());
    let view = PeView::parse(data, &mut budget).map_err(|error| error.to_string())?;
    let mut limits = CfgLimits::for_budget(&budget, u64::from(view.image_size()));
    let mut analysis = match under.session {
        Some(set) => {
            set(&mut limits);
            Analysis::with_session_limits(&view, &mut budget, limits)
        }
        None => Analysis::new(&view, &mut budget),
    };
    let report =
        case_maps_with(&mut analysis, sites, passes(again)).map_err(|error| error.to_string())?;
    let mut missing: Vec<Va> = sites
        .iter()
        .zip(report.outcomes())
        .filter(|(_, outcome)| matches!(outcome, CaseOutcome::NotAnalyzed(_)))
        .map(|(&site, _)| site)
        .collect();
    missing.sort_unstable();
    missing.dedup();
    assert_eq!(missing.len() as u64, report.not_analyzed, "{report:?}");
    assert_eq!(
        !missing.is_empty(),
        report.stopped_at.is_some(),
        "{report:?}"
    );
    if let (Some(session), Some(cache)) = (analysis.session_budget(), analysis.flow_cache()) {
        assert!(session.accounting_consistent());
        assert_eq!(session.temp_bytes(), 0);
        assert_eq!(session.retained_bytes(), cache.retained_bytes());
    }
    Ok(report)
}

fn answers(report: &CaseReport) -> Vec<CaseOutcome> {
    report.outcomes().cloned().collect()
}

fn full(data: &[u8], sites: &[Va], again: bool) -> Vec<CaseOutcome> {
    answers(&report(data, sites, again, Under::default()).unwrap())
}

/// The answers of both passes, and what the extensions did.
fn extended(data: &[u8], sites: &[Va]) -> (Vec<CaseOutcome>, ExtensionStats) {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let report = case_maps_with(&mut analysis, sites, passes(true)).unwrap();
    let (_, cache) = analysis.session_stats().unwrap();
    (answers(&report), cache.extensions)
}

fn printed(data: &[u8], sites: &[Va]) -> String {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let named: Vec<(String, Va)> = sites
        .iter()
        .map(|&site| (format!("{:x}", site.0), site))
        .collect();
    let mut out = Vec::new();
    run_case(&mut out, &mut analysis, &named).unwrap();
    without_ways(&String::from_utf8(out).unwrap())
}

fn refused_bound(outcome: &CaseOutcome) -> bool {
    matches!(
        outcome,
        CaseOutcome::Refused {
            reason: UnresolvedReason::JumpTableNoBound | UnresolvedReason::JumpTableAmbiguousBound,
            ..
        }
    )
}

fn map(outcome: &CaseOutcome) -> &CaseMap {
    let CaseOutcome::Map(map) = outcome else {
        panic!("no map in {outcome:?}");
    };
    map
}

/// The values `low..=last` from the flow of `start`, which follows everything.
fn values_of(start: u32, low: i32, last: i32) -> StartValues {
    StartValues {
        start: va(start),
        low,
        last,
        unfollowed: None,
    }
}

#[test]
fn a_refused_site_is_asked_again_and_gets_the_map_of_its_region() {
    let mut pe = Pe::new();
    let site = va(exported_fill(&mut pe, "Fill", 0x1100));
    let data = pe.build();
    let first = full(&data, &[site], false);
    assert!(refused_bound(&first[0]), "{first:?}");
    let (second, extensions) = extended(&data, &[site]);
    let found = map(&second[0]);
    assert_eq!(found.evidence, CaseEvidence::Flow { start: va(0x1100) });
    assert_eq!((found.table, found.bound), (va(0x1120), FILL_ENTRIES));
    // The claim, the answer and the search for other ways in ask the flow, and
    // the cache keeps it.
    assert_eq!((extensions.asked, extensions.accepted), (3, 1));
}

#[test]
fn a_site_that_no_bound_would_answer_is_not_asked_again() {
    let mut pe = Pe::new();
    pe.export("F", 0x1100);
    caller(&mut pe, 0x1100, 0x1200);
    let site = va(chain(&mut pe, 0x1200));
    // The bound is proven, and the entry of the case 1 is the null address.
    pe.code(0x1244, &[0; 4]);
    let (outcomes, extensions) = extended(&pe.build(), &[site]);
    let reason = UnresolvedReason::JumpTableTargetInvalid;
    let refused =
        matches!(outcomes[0], CaseOutcome::Refused { reason: found, .. } if found == reason);
    assert!(refused, "{outcomes:?}");
    assert_eq!(extensions.asked, 0);
}

/// The second examination of a claim reads the starts that need their callers,
/// and only one whose flow refuses a table for its bound asks for the site.
#[test]
fn a_called_start_asks_again_only_when_its_flow_refuses_a_bound() {
    for refuses in [false, true] {
        let mut pe = Pe::new();
        only_called(&mut pe, 0x1100);
        // A call gives a start only at a prologue.
        pe.code(0x1100, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
        if refuses {
            returns(&mut pe, &[0x1150]);
            fill(&mut pe, 0x1100, &[0x1150]);
        }
        let site = va(chain(&mut pe, 0x1800));
        let (outcomes, extensions) = extended(&pe.build(), &[site]);
        assert!(unanchored(&outcomes[0]), "{outcomes:?}");
        assert_eq!(extensions.asked > 0, refuses, "{extensions:?}");
    }
}

/// `test eax, eax; je S` before the guard of `fill`, with `S` its `sub`. No
/// region closes on it, since `ecx` enters there with no test. Returns the
/// jump.
fn open_guard(pe: &mut Pe, base: u32) -> u32 {
    pe.code(base, &[0x85, 0xc0]);
    short(pe, base + 2, 0x74, base + 9);
    returns(pe, &[base + 0x50, base + 0x58]);
    guard(pe, base + 4, base, &[base + 0x50, base + 0x58])
}

#[test]
fn a_refused_extension_leaves_the_first_answer_and_is_tried_once() {
    let mut pe = Pe::new();
    // push ebp / mov ebp, esp / mov ecx, [ebp+8] / test edx, edx /
    // je 0x1900 / jmp 0x1800
    pe.export("Open", 0x1100);
    pe.code(0x1100, &[0x55, 0x8b, 0xec, 0x8b, 0x4d, 0x08, 0x85, 0xd2]);
    pe.code(0x1108, &[0x0f, 0x84]);
    pe.code(0x110a, &(0x1900i32 - 0x110e).to_le_bytes());
    near(&mut pe, 0x110e, 0x1800);
    let sites = [0x1800, 0x1900].map(|base| va(open_guard(&mut pe, base)));
    let data = pe.build();
    let first = full(&data, &sites, false);
    assert!(first.iter().all(refused_bound), "{first:?}");
    let (second, extensions) = extended(&data, &sites);
    assert_eq!(second, first);
    // One reading of the flow answers for both sites.
    assert_eq!(
        (extensions.asked, extensions.refused),
        (1, 1),
        "{extensions:?}"
    );
}

/// `F1` at `f1` reaches the jump of `chain` at 0x1800 through its bound.
/// `F2` at `f2` has the shape of `fill`, and one of its cases jumps to
/// `into`, `S` itself or the comparison before it.
fn crossed(f1: u32, f2: u32, past_bound: bool) -> (Vec<u8>, Va, Va) {
    let mut pe = Pe::new();
    pe.export("F1", f1);
    pe.export("F2", f2);
    let shared = chain(&mut pe, 0x1800);
    caller(&mut pe, f1, 0x1800);
    returns(&mut pe, &[f2 + 0x50]);
    near(&mut pe, f2 + 0x58, if past_bound { shared } else { 0x1800 });
    let own = fill(&mut pe, f2, &[f2 + 0x50, f2 + 0x58]);
    (pe.build(), va(shared), va(own))
}

#[test]
fn a_map_stands_when_another_start_reaches_the_jump_only_when_extended() {
    for (f1, f2) in [(0x1100, 0x1300), (0x1300, 0x1100)] {
        for past_bound in [true, false] {
            let (data, shared, own) = crossed(f1, f2, past_bound);
            let sites = [shared, own];
            let first = full(&data, &sites, false);
            assert_eq!(
                map(&first[0]).evidence,
                CaseEvidence::NotExclusive {
                    start: va(f1),
                    gap: Gap::UnsettledCompetitor {
                        competitor: va(f2),
                        cause: Unsettled::OpenPath {
                            edge: Some(UnresolvedReason::JumpTableAmbiguousBound)
                        }
                    },
                }
            );
            assert!(refused_bound(&first[1]), "{first:?}");
            let second = full(&data, &sites, true);
            // The map of the shared jump and its evidence stay. The line
            // still says that the flow of F2 is not settled, which holds of
            // the flow that the claim read.
            assert_eq!(second[0], first[0]);
            if past_bound {
                // The flow of F2 reaches the shared jump with the values -8
                // to 0 of its own table, whose entries below the shared one
                // are no addresses, so it is not exact and gives no map.
                assert_eq!(second[1], first[1]);
            } else {
                let CaseEvidence::Flow { start } = map(&second[1]).evidence else {
                    panic!("{second:?}");
                };
                assert_eq!(start, va(f2));
            }
        }
    }
}

/// `F1` at 0x1100, exported, runs the guard of `fill` and jumps to a jump
/// that `F2` at 0x1800 bounds with `cmp ecx, 2; ja` right before it. `F2` is
/// only a prologue, or an export.
fn stronger(exported_f2: bool) -> (Vec<u8>, Va) {
    let mut pe = Pe::new();
    pe.export("F1", 0x1100);
    pe.code(0x1100, &[0x55, 0x8b, 0xec, 0x83, 0xf9, 0x20]);
    short(&mut pe, 0x1106, 0x77, 0x1170);
    pe.code(0x1108, &[0x83, 0xe9, 0x08]);
    short(&mut pe, 0x110b, 0x7f, 0x1172);
    near(&mut pe, 0x110d, 0x1808);
    returns(&mut pe, &[0x1170, 0x1172]);
    if exported_f2 {
        pe.export("F2", 0x1800);
    }
    pe.code(0x1800, &[0x55, 0x8b, 0xec, 0x83, 0xf9, 0x02]);
    short(&mut pe, 0x1806, 0x77, 0x1870);
    table_jump(&mut pe, 0x1808, 0x8d, 0x1840);
    let cases: Vec<u32> = (0..11).map(|entry| 0x1850 + 8 * (entry % 2)).collect();
    table(&mut pe, 0x1820, &cases);
    returns(&mut pe, &[0x1850, 0x1858, 0x1870]);
    (pe.build(), va(0x1808))
}

#[test]
fn a_map_of_a_weaker_start_is_kept_with_the_doubt_that_it_had() {
    let (data, site) = stronger(false);
    let first = full(&data, &[site], false);
    let kept = map(&first[0]);
    assert_eq!(kept.bound, 3);
    assert_eq!(
        kept.evidence,
        CaseEvidence::NotExclusive {
            start: va(0x1800),
            gap: Gap::StrongerCovers { other: va(0x1100) },
        }
    );
    // It has a map, so nothing asks it again.
    assert_eq!(full(&data, &[site], true), first);
    // Two starts of the same strength, each with its own bound. The map has
    // the values of both.
    let (data, site) = stronger(true);
    let first = full(&data, &[site], false);
    assert!(
        matches!(first[0], CaseOutcome::OwnersDisagree { .. }),
        "{first:?}"
    );
    let second = full(&data, &[site], true);
    let found = map(&second[0]);
    let slots: Vec<(i32, u32)> = found
        .slots
        .iter()
        .map(|slot| (slot.value as i32, slot.entry))
        .collect();
    // Each entry is counted from the lowest table, which starts at -8.
    assert_eq!(slots, (-8..=2).zip(0..).collect::<Vec<_>>());
    assert_eq!(found.table, va(0x1820));
    assert_eq!(found.evidence, CaseEvidence::United { gap: None });
    let region = found.region.as_ref().unwrap();
    assert_eq!(
        found.starts,
        [values_of(0x1100, -8, 0), values_of(0x1800, 0, 2)]
    );
    assert_eq!(region.exits, [va(0x1170), va(0x1172)]);
    assert!(region.more_exits);
}

/// `O`, exported at `owner`, has the shape of `fill`. So has `C` at `other`,
/// exported or only a prologue, and one of its cases jumps into `O`, at the
/// comparison or at the jump.
fn contested(owner: u32, other: u32, exported_c: bool, at_jump: bool) -> (Vec<u8>, Va, Va) {
    let mut pe = Pe::new();
    // The code of O lies after both starts, so both are candidates.
    pe.export("O", owner);
    if exported_c {
        pe.export("C", other);
    }
    pe.code(owner, &[0x55, 0x8b, 0xec]);
    near(&mut pe, owner + 3, 0x1800);
    returns(&mut pe, &[0x1850, 0x1858]);
    let site = guard(&mut pe, 0x1800, 0x1800, &[0x1850, 0x1858]);
    returns(&mut pe, &[other + 0x50]);
    near(&mut pe, other + 0x58, if at_jump { site } else { 0x1800 });
    let own = fill(&mut pe, other, &[other + 0x50, other + 0x58]);
    (pe.build(), va(site), va(own))
}

/// Two places for the starts of [`contested`], and whether `C` is exported.
const CONTESTED: [(u32, u32, bool); 4] = [
    (0x1100, 0x1300, true),
    (0x1300, 0x1100, true),
    (0x1100, 0x1300, false),
    (0x1300, 0x1100, false),
];

#[test]
fn two_starts_that_reach_the_site_only_when_extended_answer_both() {
    for (owner, other, exported_c) in CONTESTED {
        let (data, site, own) = contested(owner, other, exported_c, false);
        let first = full(&data, &[site, own], false);
        assert!(first.iter().all(refused_bound), "{first:?}");
        let second = full(&data, &[site, own], true);
        assert_eq!(map(&second[1]).bound, FILL_ENTRIES);
        let found = map(&second[0]);
        assert_eq!(found.bound, FILL_ENTRIES);
        // Both hold the jump now, with the same values. With the same
        // evidence the claim names no owner and the map names both.
        let start = va(owner);
        let evidence = match exported_c {
            true => CaseEvidence::United { gap: None },
            false => CaseEvidence::Flow { start },
        };
        assert_eq!(found.evidence, evidence);
        assert_eq!(
            found.starts,
            [0x1100, 0x1300].map(|start| values_of(start, -8, 0))
        );
    }
}

#[test]
fn a_start_that_enters_the_jump_with_a_hole_in_its_values_answers_nothing() {
    for (owner, other, exported_c) in CONTESTED {
        let (data, site, own) = contested(owner, other, exported_c, true);
        let first = full(&data, &[site, own], false);
        assert!(first.iter().all(refused_bound), "{first:?}");
        let second = full(&data, &[site, own], true);
        // Every other value of the table of C leads to the jump, which is no
        // run. So its extension is refused, and what it shows of C, exported
        // or not, is only that it may reach the jump.
        assert_eq!(second[1], first[1]);
        let found = map(&second[0]);
        assert_eq!((found.bound, &found.starts), (FILL_ENTRIES, &Vec::new()));
        let evidence = CaseEvidence::NotExclusive {
            start: va(owner),
            gap: Gap::WeakCover { other: va(other) },
        };
        assert_eq!(found.evidence, evidence);
    }
}

#[test]
fn a_doubt_of_a_start_is_named_though_all_give_the_same_values() {
    // Both run the guard at 0x1800. F2, only a prologue, may leave for Callee
    // before it, by test edx, edx / je.
    let mut pe = Pe::new();
    pe.export("F1", 0x1100).export("@Unit@Callee$qqrv", 0x1900);
    pe.code(0x1100, &[0x55, 0x8b, 0xec]);
    near(&mut pe, 0x1103, 0x1800);
    pe.code(0x1200, &[0x55, 0x8b, 0xec, 0x85, 0xd2]);
    short(&mut pe, 0x1205, 0x74, 0x120c);
    near(&mut pe, 0x1207, 0x1800);
    near(&mut pe, 0x120c, 0x1900);
    returns(&mut pe, &[0x1850, 0x1858]);
    pe.code(0x1900, &[0xc3]);
    let site = va(guard(&mut pe, 0x1800, 0x1800, &[0x1850, 0x1858]));
    let data = pe.build();
    let second = full(&data, &[site], true);
    let found = map(&second[0]);
    assert_eq!(found.evidence, CaseEvidence::Flow { start: va(0x1100) });
    // The doubt is not of the owner.
    assert_eq!(found.unfollowed, None);
    let doubtful = StartValues {
        unfollowed: Some(Unfollowed::OtherFunction),
        ..values_of(0x1200, -8, 0)
    };
    assert_eq!(found.starts, [values_of(0x1100, -8, 0), doubtful]);
    let text = printed(&data, &[site]);
    assert_eq!(
        text.lines().skip(1).take(2).collect::<Vec<_>>(),
        [
            "    evidence: the flow of 0x00401200 does not follow the other function that it \
             jumps to, which may reach the jump with other values",
            "    bound from every path into the jump in the flow of 0x00401100",
        ]
    );
}

/// Who tells that a function starts at an address.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Told {
    Export,
    /// Only a call, after bytes that end no function.
    Call,
}

fn tell(pe: &mut Pe, told: Told, name: &str, start: u32) {
    match told {
        Told::Export => {
            pe.export(name, start);
        }
        Told::Call => only_called(pe, start),
    }
}

/// The line of an answer that cites the start at `rva`, which only a call
/// gives.
fn called_line(rva: u32) -> String {
    format!(
        "    evidence: only a call or a jump says that a function starts at 0x{:08x}\n",
        va(rva).0
    )
}

/// Four exported functions from `at` on, as many as the first examination of
/// the addresses after them looks at.
fn four_starts(pe: &mut Pe, at: u32) {
    for (name, start) in ["N1", "N2", "N3", "N4"].into_iter().zip((at..).step_by(16)) {
        pe.export(name, start).code(start, &[0xc3]);
    }
}

/// A function with the shape of `fill` whose second case runs the same guard
/// on another table, reached by nothing else.
fn nested(told: Told) -> (Vec<u8>, Va, Va) {
    let mut pe = Pe::new();
    tell(&mut pe, told, "Outer", 0x1100);
    returns(&mut pe, &[0x1150, 0x1850, 0x1858]);
    let outer = fill(&mut pe, 0x1100, &[0x1150, 0x1158]);
    near(&mut pe, 0x1158, 0x1800);
    // mov ecx, [ebp+8] before the inner guard.
    pe.code(0x1800, &[0x8b, 0x4d, 0x08]);
    let inner = guard(&mut pe, 0x1803, 0x1800, &[0x1850, 0x1858]);
    (pe.build(), va(outer), va(inner))
}

#[test]
fn a_table_behind_an_extended_one_is_asked_again() {
    for told in [Told::Export, Told::Call] {
        let (data, outer, inner) = nested(told);
        let sites = [outer, inner];
        let first = full(&data, &sites, false);
        assert!(refused_bound(&first[0]), "{first:?}");
        assert!(
            matches!(first[1], CaseOutcome::NotRecovered { .. }),
            "{first:?}"
        );
        // No flow of the first pass holds the inner site. One of them has the
        // refused table that leads to it, so the site is asked again too.
        let found = full(&data, &sites, true);
        for found in &found {
            assert_eq!(map(found).bound, FILL_ENTRIES);
            assert_eq!(
                map(found).evidence,
                CaseEvidence::Flow { start: va(0x1100) },
                "{told:?}"
            );
        }
        // Asked alone, nothing else tells that a flow leads to it.
        assert_eq!(full(&data, &[inner], true)[0], found[1], "{told:?}");
        assert_eq!(
            printed(&data, &sites).matches(&called_line(0x1100)).count(),
            if told == Told::Call { 2 } else { 0 }
        );
    }
}

/// Functions at 0x1100 and 0x1200 that enter the jump at 0x1407 with zero, as
/// many as `told`. Only the second examination of the jump looks at them.
fn far_starts(told: &[Told]) -> (Vec<u8>, Va) {
    let mut pe = Pe::new();
    four_starts(&mut pe, 0x1300);
    for (&told, (name, start)) in told.iter().zip([("F1", 0x1100), ("F2", 0x1200)]) {
        tell(&mut pe, told, name, start);
        // push ebp / mov ebp, esp / xor eax, eax
        pe.code(start, &[0x55, 0x8b, 0xec, 0x31, 0xc0]);
        near(&mut pe, start + 5, 0x1407);
    }
    table_jump(&mut pe, 0x1407, 0x85, 0x1440);
    table(&mut pe, 0x1440, &[0x1460]);
    pe.code(0x1460, &[0xc3]);
    (pe.build(), va(0x1407))
}

/// The second examination of the jumps adds an owner as the one of every other
/// address does. A start that only a call gives answers for a jump that no
/// other start holds, and no other start answers over it.
#[test]
fn a_called_start_that_holds_the_jump_is_never_passed_over() {
    let start = va(0x1100);
    let (alone, both) = (
        CaseEvidence::Flow { start },
        CaseEvidence::United { gap: None },
    );
    for (told, evidence) in [
        (&[Told::Export][..], Some(alone)),
        (&[Told::Call], Some(alone)),
        (&[Told::Export, Told::Export], Some(both)),
        (&[Told::Export, Told::Call], None),
        (&[Told::Call, Told::Export], None),
        (&[Told::Call, Told::Call], None),
    ] {
        let (data, site) = far_starts(told);
        let first = full(&data, &[site], false);
        assert!(!matches!(first[0], CaseOutcome::Map(_)), "{first:?}");
        let second = full(&data, &[site], true);
        let text = printed(&data, &[site]);
        let lines = text.matches(&called_line(0x1100)).count();
        let Some(evidence) = evidence else {
            assert_eq!(second, first, "{told:?}");
            assert_eq!(lines, 0, "{told:?}");
            continue;
        };
        let found = map(&second[0]);
        assert_eq!((found.evidence, found.bound), (evidence, 1), "{told:?}");
        assert_eq!(lines, usize::from(told == [Told::Call]), "{told:?}");
    }
}

/// `mov eax, [ebp+8]; cmp eax, last; ja X; jmp dispatch` at `at`, with X right
/// after it.
fn enter(pe: &mut Pe, at: u32, last: u8, dispatch: u32) {
    pe.code(at, &[0x8b, 0x45, 0x08, 0x83, 0xf8, last, 0x77, 0x05]);
    near(pe, at + 8, dispatch);
    returns(pe, &[at + 13]);
}

/// An exported function at `start` with the shape of `fill`. Returns the
/// address of its second case, which only its extended flow reaches.
fn behind_a_table(pe: &mut Pe, name: &str, start: u32) -> u32 {
    pe.export(name, start);
    returns(pe, &[start + 0x50]);
    fill(pe, start, &[start + 0x50, start + 0x58]);
    start + 0x58
}

/// A jump at `jump` through a table with eight entries, each to a return of
/// its own.
fn eight_cases(pe: &mut Pe, jump: u32) {
    table_jump(pe, jump, 0x85, jump + 0x40);
    let cases = [0, 1, 2, 3, 4, 5, 6, 7].map(|case| jump + 0x60 + 4 * case);
    table(pe, jump + 0x40, &cases);
    for case in cases {
        pe.code(case, &[0xc3]);
    }
}

/// The extended flow of `S` holds the jump at 0x1800, and then no claim looks
/// at a start that needs its caller. The first answer did, and what it said of
/// that start stays in the map that takes its place.
#[test]
fn a_new_map_keeps_the_called_start_that_the_first_answer_named() {
    let start = va(0x1100);
    let gap = Gap::WeakCover { other: va(0x1300) };
    let (s, t) = (values_of(0x1100, 0, 3), values_of(0x1500, 0, 5));
    for (told, beside, evidence, starts) in [
        (
            Told::Call,
            false,
            CaseEvidence::NotExclusive { start, gap },
            vec![],
        ),
        (
            Told::Call,
            true,
            CaseEvidence::United { gap: Some(gap) },
            vec![s, t],
        ),
        // Every claim looks at an exported one, and the map has its values.
        (
            Told::Export,
            false,
            CaseEvidence::United { gap: None },
            vec![s, values_of(0x1300, 0, 7)],
        ),
    ] {
        let mut pe = Pe::new();
        let case = behind_a_table(&mut pe, "S", 0x1100);
        enter(&mut pe, case, 3, 0x1800);
        if beside {
            let case = behind_a_table(&mut pe, "T", 0x1500);
            enter(&mut pe, case, 5, 0x1800);
        }
        tell(&mut pe, told, "C", 0x1300);
        pe.code(0x1300, &[0x55, 0x8b, 0xec]);
        enter(&mut pe, 0x1303, 7, 0x1800);
        eight_cases(&mut pe, 0x1800);
        let (data, site) = (pe.build(), va(0x1800));
        let first = full(&data, &[site], false);
        assert!(refused_bound(&first[0]), "{first:?}");
        assert!(
            matches!(first[0], CaseOutcome::Refused { start, .. } if start == va(0x1300)),
            "{first:?}"
        );
        let second = full(&data, &[site], true);
        let found = map(&second[0]);
        assert_eq!((found.evidence, &found.starts), (evidence, &starts));
        let text = printed(&data, &[site]);
        assert_eq!(
            text.matches(&called_line(0x1300)).count(),
            usize::from(told == Told::Call),
            "{text}"
        );
        if starts.is_empty() {
            let evidence = format!(
                "0x00401800 case on eax (0..3), jump table 0x00401840\n    \
                 evidence: reached from 0x00401100, not proven exclusive \
                 (the weak flow of 0x00401300 holds it)\n{}",
                called_line(0x1300)
            );
            assert!(text.starts_with(&evidence), "{text}");
        }
    }
}

/// Two functions that are only a prologue run the chain at 0x1800, and `S`,
/// stronger than both, does when it is extended. The flow of a function is weak
/// when a branch goes to a table without a bound. The map of `S` names the one
/// at the lowest address, by what its flow is.
#[test]
fn a_new_map_names_one_of_two_starts_that_disagreed() {
    let (start, other) = (va(0x1100), va(0x1200));
    for weak in [[false, false], [false, true], [true, false], [true, true]] {
        let mut pe = Pe::new();
        let case = behind_a_table(&mut pe, "S", 0x1100);
        near(&mut pe, case, 0x1800);
        let site = va(chain(&mut pe, 0x1800));
        for (start, weak) in [0x1200, 0x1300].into_iter().zip(weak) {
            // push ebp / mov ebp, esp / mov eax, [ebp+8] / test eax, eax
            pe.code(start, &[0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08, 0x85, 0xc0]);
            short(&mut pe, start + 8, 0x74, start + 0x10);
            near(&mut pe, start + 10, 0x1800);
            if weak {
                table_jump(&mut pe, start + 0x10, 0x95, start + 0x40);
            } else {
                returns(&mut pe, &[start + 0x10]);
            }
        }
        let data = pe.build();
        let first = full(&data, &[site], false);
        assert!(
            matches!(first[0], CaseOutcome::OwnersDisagree { .. }),
            "{first:?}"
        );
        let second = full(&data, &[site], true);
        let found = map(&second[0]);
        let (gap, text) = if weak[0] {
            (
                Gap::WeakCover { other },
                "the weak flow of 0x00401200 holds it",
            )
        } else {
            (
                Gap::ExactCover { other },
                "the flow of 0x00401200 holds it too",
            )
        };
        assert_eq!(found.evidence, CaseEvidence::NotExclusive { start, gap });
        assert_eq!((found.bound, &found.region), (3, &None));
        let line =
            format!("    evidence: reached from 0x00401100, not proven exclusive ({text})\n");
        assert!(printed(&data, &[site]).contains(&line), "{weak:?}");
    }
}

/// The jump lies inside an instruction of `W`, only a prologue, whose flow is
/// weak. The answer that names `W` says that it starts no instruction there.
#[test]
fn a_new_map_keeps_the_start_that_holds_the_jump_inside_an_instruction() {
    let mut pe = Pe::new();
    let case = behind_a_table(&mut pe, "S", 0x1100);
    enter(&mut pe, case, 3, 0x1800);
    // push ebp / mov ebp, esp / test eax, eax / je 0x17ff /
    // jmp [edx*4 + 0x401340], and mov eax, imm32 / sbb [eax], al / ret over the
    // jump.
    pe.code(0x1300, &[0x55, 0x8b, 0xec, 0x85, 0xc0, 0x0f, 0x84]);
    pe.code(0x1307, &(0x17ffi32 - 0x130b).to_le_bytes());
    table_jump(&mut pe, 0x130b, 0x95, 0x1340);
    pe.code(0x17ff, &[0xb8]).code(0x1807, &[0xc3]);
    eight_cases(&mut pe, 0x1800);
    let (data, site) = (pe.build(), va(0x1800));
    let first = full(&data, &[site], false);
    let start = va(0x1300);
    assert_eq!(first, [CaseOutcome::NotHeld { start }]);
    let second = full(&data, &[site], true);
    assert_eq!(
        map(&second[0]).evidence,
        CaseEvidence::NotExclusive {
            start: va(0x1100),
            gap: Gap::WeakCover { other: start },
        }
    );
}

fn unanchored(outcome: &CaseOutcome) -> bool {
    matches!(map(outcome).evidence, CaseEvidence::Unanchored { .. })
}

/// The bytes before a jump show the bound right above it, and only the flow of
/// a function shows the other ways in.
#[test]
fn a_map_read_from_the_bytes_gives_way_to_the_one_of_an_extended_flow() {
    // The second case of S goes to the comparison, and the first one, when
    // `beside`, to the jump with the values 0 to 7.
    let shape = |beside: bool, end: &[u8]| {
        let mut pe = Pe::new();
        pe.export("S", 0x1100);
        fill(&mut pe, 0x1100, &[0x1600, 0x1700]);
        if beside {
            enter(&mut pe, 0x1600, 7, 0x1805);
        } else {
            pe.code(0x1600, end);
        }
        near(&mut pe, 0x1700, 0x1800);
        pe.code(0x1800, &[0x83, 0xf8, 0x03]);
        short(&mut pe, 0x1803, 0x77, 0x1830);
        returns(&mut pe, &[0x1830]);
        eight_cases(&mut pe, 0x1805);
        let (data, site) = (pe.build(), va(0x1805));
        let first = full(&data, &[site], false).remove(0);
        assert!(unanchored(&first), "{first:?}");
        assert_eq!(map(&first).bound, 4);
        (first, full(&data, &[site], true).remove(0))
    };
    let evidence = CaseEvidence::Flow { start: va(0x1100) };
    let (first, second) = shape(false, &[0xc3]);
    assert_eq!(map(&second).evidence, evidence);
    assert_eq!(map(&second).slots, map(&first).slots);
    let (_, second) = shape(true, &[]);
    assert_eq!((map(&second).evidence, map(&second).bound), (evidence, 8));
    assert!(map(&second).region.is_some());
    // An int3 ends the first case, so the extension is refused, and only a map
    // takes the place of a map.
    let (first, second) = shape(false, &[0xcc]);
    assert_eq!(second, first);
}

/// The reason of a map read from the bytes.
fn why(outcome: &CaseOutcome) -> FromBytes {
    let CaseEvidence::Unanchored { why } = map(outcome).evidence else {
        panic!("{outcome:?}");
    };
    why
}

const CHAIN: u32 = 0x1800;
const ASTRIDE: u32 = CHAIN + 4;

/// `cmp eax, 3; ja; jmp [eax*4+T]` at `CHAIN`, with eight entries. The bytes
/// before the jump, 5 bytes after it, bound the jump. The last byte of the `ja`
/// begins `mov eax, imm32; sbb [eax], al; ret` over it, at `ASTRIDE`. Only the
/// extended flow of `S` goes to `into`, one of the two.
fn behind_two_readings(into: u32) -> (Pe, Va) {
    let mut pe = Pe::new();
    let case = behind_a_table(&mut pe, "S", 0x1100);
    near(&mut pe, case, into);
    pe.code(CHAIN, &[0x83, 0xf8, 0x03]);
    short(&mut pe, CHAIN + 3, 0x77, CHAIN - 0x43);
    returns(&mut pe, &[CHAIN - 0x43]);
    eight_cases(&mut pe, CHAIN + 5);
    pe.code(CHAIN + 12, &[0xc3]);
    (pe, va(CHAIN + 5))
}

/// [`behind_two_readings`] with `C`, which only a call gives and which goes to
/// the jump with any value.
fn beside_a_called_start(into: u32) -> (Vec<u8>, Va) {
    let (mut pe, site) = behind_two_readings(into);
    only_called(&mut pe, 0x1300);
    pe.code(0x1300, &[0x55, 0x8b, 0xec]);
    near(&mut pe, 0x1303, CHAIN + 5);
    (pe.build(), site)
}

/// A map read from the bytes that stays names the flows that cover its jump
/// without giving one. The map that takes its place over an extended flow still
/// names one of them.
#[test]
fn a_map_in_the_place_of_one_from_the_bytes_names_the_flow_that_gave_none() {
    let (start, other) = (va(0x1100), va(0x1300));
    let (data, site) = beside_a_called_start(CHAIN);
    let first = full(&data, &[site], false);
    let refusal = Some(UnresolvedReason::JumpTableNoBound);
    let given = FromBytes::NoMap {
        start: other,
        refusal,
        limit: None,
    };
    assert_eq!(why(&first[0]), given);
    let second = full(&data, &[site], true);
    let gap = Gap::WeakCover { other };
    assert_eq!(
        map(&second[0]).evidence,
        CaseEvidence::NotExclusive { start, gap }
    );
    assert_eq!(map(&second[0]).slots, map(&first[0]).slots);
    let line = "not proven exclusive (the weak flow of 0x00401300 holds it)\n";
    let text = printed(&data, &[site]);
    let expected = format!("{line}{}", called_line(0x1300));
    assert!(text.contains(&expected), "{text}");
    // An extended flow that gives none either changes nothing.
    let (data, site) = beside_a_called_start(ASTRIDE);
    let first = full(&data, &[site], false);
    assert_eq!(why(&first[0]), given);
    assert_eq!(full(&data, &[site], true), first);
}

const SEARCH: Exhaustion = Exhaustion::Cfg(CfgResource::BoundSearch);

/// An exported function at `start` whose table needs a region of one instruction
/// more than the search follows. Its second case goes to `to`. Returns the jump.
fn past_the_search(pe: &mut Pe, start: u32, to: u32) -> u32 {
    pe.export("S", start);
    // cmp ecx, 1 / ja X / jmp to the next / 29 nops / jmp [ecx*4+T]
    pe.code(start, &[0x83, 0xf9, 0x01]);
    short(pe, start + 3, 0x77, start + 0x70);
    short(pe, start + 5, 0xeb, start + 7);
    pe.code(start + 7, &[0x90; 29]);
    table_jump(pe, start + 0x24, 0x8d, start + 0x60);
    table(pe, start + 0x60, &[start + 0x70, start + 0x78]);
    pe.code(start + 0x70, &[0xc3]);
    near(pe, start + 0x78, to);
    start + 0x24
}

/// A map read from the bytes stays when a limit refuses the extension of a flow
/// that could reach its jump. It says so and counts.
#[test]
fn a_map_read_from_the_bytes_names_the_limit_that_kept_a_flow_from_answering() {
    for beside in [false, true] {
        let mut pe = Pe::new();
        past_the_search(&mut pe, 0x1100, CHAIN);
        pe.code(CHAIN, &[0x83, 0xf8, 0x03]);
        short(&mut pe, CHAIN + 3, 0x77, CHAIN - 0x43);
        returns(&mut pe, &[CHAIN - 0x43]);
        eight_cases(&mut pe, CHAIN + 5);
        if beside {
            only_called(&mut pe, 0x1300);
            pe.code(0x1300, &[0x55, 0x8b, 0xec]);
            near(&mut pe, 0x1303, CHAIN + 5);
        }
        let (data, site) = (pe.build(), va(CHAIN + 5));
        let first = full(&data, &[site], false).remove(0);
        let report = report(&data, &[site], true, Under::default()).unwrap();
        let kept = answers(&report).remove(0);
        assert_eq!(map(&kept).slots, map(&first).slots);
        let (counts, says) = if beside {
            let FromBytes::NoMap { start, refusal, .. } = why(&first) else {
                panic!("{first:?}");
            };
            let limit = Some(SEARCH);
            let given = FromBytes::NoMap {
                start,
                refusal,
                limit,
            };
            assert_eq!((start, why(&kept)), (va(0x1300), given));
            assert_eq!(report.cut_short_at, Some((site, SEARCH)));
            ((1, 0), "right before the jump) (limit BoundSearch)\n")
        } else {
            let FromBytes::Uncovered { nearest } = why(&first) else {
                panic!("{first:?}");
            };
            let cause = SEARCH;
            assert_eq!(why(&kept), FromBytes::Cut { cause, nearest });
            assert_eq!(report.unchecked_cause, Some(SEARCH));
            (
                (0, 1),
                "since the limit BoundSearch ended before the flow of a function could answer",
            )
        };
        assert_eq!((report.cut_short, report.unchecked), counts);
        assert_eq!(report.not_analyzed, 0);
        let text = printed(&data, &[site]);
        assert!(text.contains(says), "{text}");
    }
}

/// A limit takes the place of a refusal that a bound could change, in the flow
/// that it cut and near it, and of no other answer. It stops no other jump.
#[test]
fn a_limit_changes_only_the_answers_that_a_bound_could() {
    let mut pe = Pe::new();
    let cut = va(past_the_search(&mut pe, 0x1100, 0x1200));
    // At 0x1200 a guarded jump through a table that no relocation names.
    pe.code(0x1200, &[0x83, 0xf8, 0x02]);
    short(&mut pe, 0x1203, 0x77, 0x1220);
    pe.code(0x1205, &[0xff, 0x24, 0x85, 0x00, 0x00, 0x00, 0x70]);
    pe.code(0x1220, &[0xc3]);
    pe.export("Q", 0x1200);
    // Two exported functions with a table of their own, one of them bounded.
    pe.export("N", 0x1300).code(0x1300, &[0x55, 0x8b, 0xec]);
    table_jump(&mut pe, 0x1303, 0x85, 0x1340);
    pe.export("B", 0x1400);
    let bounded = va(chain(&mut pe, 0x1400));
    let data = pe.build();
    let sites = [cut, va(0x1205), va(0x1303), bounded];
    let given = full(&data, &sites, true);
    assert_eq!(given[0], CaseOutcome::NotAnalyzed(SEARCH));
    let first = full(&data, &sites, false);
    assert!(refused_bound(&first[0]) && refused_bound(&first[2]));
    let CaseOutcome::Refused { reason, .. } = given[1] else {
        panic!("{:?} {:?}", given[1], first[1]);
    };
    assert_eq!(reason, UnresolvedReason::JumpTableUnrelocated);
    assert_eq!(given[1], first[1]);
    assert_eq!(given[2], CaseOutcome::NotAnalyzed(SEARCH));
    assert_eq!(given[3], first[3]);
    assert_eq!(map(&given[3]).bound, 3);
}

/// A table with too many entries is followed nowhere, so a jump near its flow may
/// be behind it.
#[test]
fn a_table_above_the_entries_leaves_the_jumps_near_it_open() {
    let answer = |last: u16| {
        let mut pe = Pe::new();
        // cmp ecx, last / ja X / jmp [ecx*4+T]
        pe.export("S", 0x1100);
        pe.code(0x1100, &[0x81, 0xf9])
            .code(0x1102, &u32::from(last).to_le_bytes());
        short(&mut pe, 0x1106, 0x77, 0x1170);
        table_jump(&mut pe, 0x1108, 0x8d, 0x1160);
        table(&mut pe, 0x1160, &[0x1170, 0x1170]);
        returns(&mut pe, &[0x1170]);
        table_jump(&mut pe, CHAIN, 0x85, CHAIN + 0x40);
        full(&pe.build(), &[va(CHAIN)], true).remove(0)
    };
    assert_eq!(answer(1), CaseOutcome::NoBound);
    let cause = Exhaustion::Cfg(CfgResource::TableEntries);
    assert_eq!(answer(4_096), CaseOutcome::NotAnalyzed(cause));
}

/// The same with two flows that hold the jump. The first examination of it
/// looks at the four nearest starts, `S` among them, and the second one finds
/// the two that are only a prologue. The map of `S` names the one at the lowest
/// address, by what its flow is.
#[test]
fn a_map_in_the_place_of_one_from_the_bytes_names_one_of_two_flows() {
    let (start, other) = (va(0x1400), va(0x1200));
    for weak in [false, true] {
        let mut pe = Pe::new();
        let case = behind_a_table(&mut pe, "S", 0x1400);
        near(&mut pe, case, 0x1800);
        for (name, start) in [("N1", 0x1600), ("N2", 0x1610), ("N3", 0x1620)] {
            pe.export(name, start).code(start, &[0xc3]);
        }
        let site = va(chain(&mut pe, 0x1800));
        for start in [0x1200, 0x1300] {
            // push ebp / mov ebp, esp / mov eax, [ebp+8] / test eax, eax
            pe.code(start, &[0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08, 0x85, 0xc0]);
            short(&mut pe, start + 8, 0x74, start + 0x10);
            near(&mut pe, start + 10, 0x1800);
            if weak {
                table_jump(&mut pe, start + 0x10, 0x95, start + 0x40);
            } else {
                returns(&mut pe, &[start + 0x10]);
            }
        }
        let data = pe.build();
        let read = full(&data, &[site], false);
        let (first, second) = (va(0x1300), other);
        assert_eq!(why(&read[0]), FromBytes::Disagree { first, second });
        let found = full(&data, &[site], true);
        let gap = if weak {
            Gap::WeakCover { other }
        } else {
            Gap::ExactCover { other }
        };
        assert_eq!(
            map(&found[0]).evidence,
            CaseEvidence::NotExclusive { start, gap }
        );
    }
}

/// A map read from the bytes stays when the extended flows give none, and then
/// says which of them cover the jump.
#[test]
fn a_map_read_from_the_bytes_names_the_extended_flows_that_give_none() {
    let [start, other] = [0x1100, 0x1500].map(va);
    // One that runs its bytes as part of another instruction.
    let (pe, site) = behind_two_readings(ASTRIDE);
    let data = pe.build();
    let first = full(&data, &[site], false);
    let nearest = Some(start);
    assert_eq!(why(&first[0]), FromBytes::Uncovered { nearest });
    let second = full(&data, &[site], true);
    let given = FromBytes::NoMap {
        start,
        refusal: None,
        limit: None,
    };
    assert_eq!(why(&second[0]), given);
    assert_eq!(map(&second[0]).slots, map(&first[0]).slots);
    let line = "since the flow of 0x00401100 gives no map there\n";
    assert!(printed(&data, &[site]).contains(line));
    // Two of the same strength that go to the comparison.
    let (mut pe, site) = behind_two_readings(CHAIN);
    let case = behind_a_table(&mut pe, "T", 0x1500);
    near(&mut pe, case, CHAIN);
    let data = pe.build();
    let first = full(&data, &[site], false);
    let nearest = Some(other);
    assert_eq!(why(&first[0]), FromBytes::Uncovered { nearest });
    let found = full(&data, &[site], true);
    let (first, second) = (start, other);
    assert_eq!(why(&found[0]), FromBytes::Disagree { first, second });
    let line = "since the flows of 0x00401100 and 0x00401500 both hold it\n";
    assert!(printed(&data, &[site]).contains(line));
    // One that goes there and one that runs its bytes, where one of the two has
    // weaker evidence.
    for into in [[CHAIN, ASTRIDE], [ASTRIDE, CHAIN]] {
        let (mut pe, site) = behind_two_readings(into[0]);
        returns(&mut pe, &[0x1550]);
        fill(&mut pe, 0x1500, &[0x1550, 0x1558]);
        near(&mut pe, 0x1558, into[1]);
        let found = full(&pe.build(), &[site], true);
        // The one that goes to the jump comes first.
        let (first, second) = if into[0] == CHAIN {
            (start, other)
        } else {
            (other, start)
        };
        assert_eq!(why(&found[0]), FromBytes::Disagree { first, second });
    }
}

/// Two second examinations may answer a map read from the bytes, the one of the
/// starts that need their callers and the one of the extended flows. A quota
/// that ends in either counts the map once, also when all that is left to say is
/// that a flow gives none.
#[test]
fn a_map_that_two_passes_could_not_answer_is_counted_once() {
    let (pe, site) = behind_two_readings(ASTRIDE);
    let covered = (pe.build(), site);
    for ((data, site), reasons) in [(beside_a_called_start(CHAIN), 2), (covered, 1)] {
        let whole = full(&data, &[site], true);
        let mut stopped = [0; 2];
        for value in (0..30_000).step_by(17) {
            let set = |limits: &mut CfgLimits| limits.session_work = value;
            let under = Under {
                session: Some(&set),
                parent: None,
            };
            let report = report(&data, &[site], true, under).unwrap();
            let outcome = &as_searched(report.outcomes().next().unwrap(), &whole[0]);
            let kept = matches!(outcome, CaseOutcome::Map(_)) && outcome != &whole[0];
            assert_eq!(report.unchecked, u64::from(kept), "{value} {report:?}");
            if kept {
                let named = match why(outcome) {
                    FromBytes::Cut { .. } => 0,
                    FromBytes::NoMap { .. } => 1,
                    other => panic!("{value} {other:?}"),
                };
                stopped[named] += 1;
            }
        }
        let seen = stopped.iter().filter(|&&count| count > 0).count();
        assert_eq!(seen, reasons, "{stopped:?}");
    }
}

/// A map read from the bytes waits for every site without a map, also for the
/// ones after it. When a quota keeps it from the second pass it says so, and it
/// is counted once as not checked.
#[test]
fn the_maps_read_from_the_bytes_come_after_the_sites_without_one() {
    let mut pe = Pe::new();
    let case = behind_a_table(&mut pe, "S", 0x1100);
    near(&mut pe, case, 0x1600);
    let read = va(chain(&mut pe, 0x1600));
    // Only a call gives a function before the first jump, so its claim has a
    // second examination.
    only_called(&mut pe, 0x1200);
    pe.code(0x1200, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    // As many functions as a claim looks at lie before the other jump.
    four_starts(&mut pe, 0x1700);
    let refused = va(exported_fill(&mut pe, "Fill", 0x1a00));
    let data = pe.build();
    let sites = [read, refused];
    let first = full(&data, &sites, false);
    assert!(unanchored(&first[0]) && refused_bound(&first[1]));
    let whole = full(&data, &sites, true);
    let start = va(0x1100);
    assert_eq!(map(&whole[0]).evidence, CaseEvidence::Flow { start });
    assert!(map(&whole[1]).region.is_some());
    let mut between = 0;
    for value in (0..60_000).step_by(31) {
        let set = |limits: &mut CfgLimits| limits.session_work = value;
        let under = Under {
            session: Some(&set),
            parent: None,
        };
        let report = report(&data, &sites, true, under).unwrap();
        let found = answers(&report);
        // The search for other ways in comes after everything else.
        let [read, refused] = &[0, 1].map(|at| as_searched(&found[at], &whole[at]));
        let cut = without_the_quota(read) != *read;
        assert_eq!(report.unchecked, u64::from(cut), "{value} {report:?}");
        if read == &whole[0] {
            assert_eq!(refused, &whole[1], "{value}");
        } else if cut {
            assert_eq!(&without_the_quota(read), &first[0], "{value}");
            between += usize::from(refused == &whole[1]);
        } else {
            assert!(
                matches!(read, CaseOutcome::NotAnalyzed(_)),
                "{value} {read:?}"
            );
        }
    }
    assert!(between > 0);
}

/// An image with a site of every answer that the second pass has to leave or
/// replace, and the sites.
fn mixed() -> (Vec<u8>, Vec<Va>) {
    let mut pe = Pe::new();
    let own = exported_fill(&mut pe, "Fill", 0x1100);
    pe.export("F1", 0x1200);
    pe.export("F2", 0x1300);
    let shared = chain(&mut pe, 0x1a00);
    caller(&mut pe, 0x1200, 0x1a00);
    returns(&mut pe, &[0x1350]);
    near(&mut pe, 0x1358, shared);
    let crossed = fill(&mut pe, 0x1300, &[0x1350, 0x1358]);
    pe.export("Outer", 0x1400);
    returns(&mut pe, &[0x1450]);
    let outer = fill(&mut pe, 0x1400, &[0x1450, 0x1458]);
    near(&mut pe, 0x1458, 0x1b00);
    pe.code(0x1b00, &[0x8b, 0x4d, 0x08]);
    returns(&mut pe, &[0x1b50, 0x1b58]);
    let inner = guard(&mut pe, 0x1b03, 0x1b00, &[0x1b50, 0x1b58]);
    // Straight code with a bound that nothing reaches.
    let loose = chain(&mut pe, 0x2003);
    pe.code(0x2000, &[0x0f, 0xb6, 0x06]);
    // An exported map and a refused extension.
    pe.export("Exact", 0x2100);
    caller(&mut pe, 0x2100, 0x2200);
    let exact = chain(&mut pe, 0x2200);
    pe.export("Open", 0x2300);
    pe.code(0x2300, &[0x55, 0x8b, 0xec, 0x8b, 0x4d, 0x08, 0x85, 0xc0]);
    short(&mut pe, 0x2308, 0x74, 0x230f);
    returns(&mut pe, &[0x2350, 0x2358]);
    let open = guard(&mut pe, 0x230a, 0x2300, &[0x2350, 0x2358]);
    // A map that only the second examination of the owner gives.
    only_called(&mut pe, 0x2400);
    pe.code(0x2400, &[0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08]);
    let called = far_chain(&mut pe, 0x2406);
    // A map read from the bytes, whose jump only a table leads to.
    let case = behind_a_table(&mut pe, "Behind", 0x2700);
    near(&mut pe, case, 0x2800);
    let read = chain(&mut pe, 0x2800);
    let sites = [
        own, shared, crossed, outer, inner, loose, exact, open, 0x1100, 0x1120, called, read,
    ];
    (pe.build(), sites.iter().map(|&rva| va(rva)).collect())
}

#[test]
fn a_site_asked_alone_gets_the_answer_of_the_batch() {
    let (data, sites) = mixed();
    for again in [false, true] {
        let batch = full(&data, &sites, again);
        for (&site, whole) in sites.iter().zip(&batch) {
            assert_eq!(
                &full(&data, &[site], again)[0],
                whole,
                "{again:?} {site:x?}"
            );
        }
        let mut backwards: Vec<Va> = sites.iter().rev().copied().collect();
        backwards.push(sites[0]);
        let mut reversed = full(&data, &backwards, again);
        assert_eq!(reversed.pop().unwrap(), batch[0]);
        reversed.reverse();
        assert_eq!(reversed, batch, "{again:?}");
    }
}

type Knob = fn(&mut CfgLimits, u64);

const KNOBS: [(&str, Knob); 7] = [
    ("session_work", |limits, value| limits.session_work = value),
    ("flow_work", |limits, value| limits.flow_work = value),
    ("redecode_work", |limits, value| {
        limits.redecode_work = value
    }),
    ("temp_live_bytes", |limits, value| {
        limits.temp_live_bytes = value
    }),
    ("total_live_bytes", |limits, value| {
        limits.total_live_bytes = value
    }),
    ("cache_live_bytes", |limits, value| {
        limits.cache_live_bytes = value
    }),
    ("single_flow_bytes", |limits, value| {
        limits.single_flow_bytes = value
    }),
];

/// The answer without the quota in the evidence of a map read from the bytes.
fn without_the_quota(outcome: &CaseOutcome) -> CaseOutcome {
    let mut outcome = outcome.clone();
    if let CaseOutcome::Map(map) = &mut outcome
        && let CaseEvidence::Unanchored { why } = &mut map.evidence
        && let FromBytes::Cut { nearest, .. } = *why
    {
        *why = FromBytes::Uncovered { nearest };
    }
    outcome
}

/// Checks the answers of the second pass under some limits against the ones
/// of the first pass alone under the same limits and against the ones that
/// the full budget gives. Returns how many refusals became maps and how many
/// were lost to a quota.
fn check(
    context: &str,
    alone: &[CaseOutcome],
    both: &[CaseOutcome],
    whole: &[CaseOutcome],
) -> (usize, usize) {
    let (mut maps, mut lost) = (0, 0);
    for ((first, second), whole) in alone.iter().zip(both).zip(whole) {
        let (first, second) = (&as_searched(first, whole), &as_searched(second, whole));
        // A map read from the bytes says when a quota kept another one from
        // its place.
        let kept = without_the_quota(second);
        assert!(
            kept == *whole || kept != *second || matches!(second, CaseOutcome::NotAnalyzed(_)),
            "{context}: {second:?} where the full budget gives {whole:?}"
        );
        if first == second {
            continue;
        }
        assert!(
            !matches!(first, CaseOutcome::NotAnalyzed(_)),
            "{context}: {second:?} in place of {first:?}"
        );
        if let CaseOutcome::Map(_) = first {
            assert!(
                unanchored(first) && (kept == *first || second == whole),
                "{context}: {second:?} in place of {first:?}"
            );
        }
        match second {
            CaseOutcome::Map(_) if kept == *second => maps += 1,
            _ => lost += 1,
        }
    }
    (maps, lost)
}

#[test]
fn no_quota_of_the_session_turns_a_first_answer_into_another() {
    let (called, outer, inner) = nested(Told::Call);
    for (data, sites) in [mixed(), (called, vec![outer, inner])] {
        let whole = full(&data, &sites, true);
        for (name, knob) in KNOBS {
            let run = |again: bool, value: u64| {
                let set = |limits: &mut CfgLimits| knob(limits, value);
                let under = Under {
                    session: Some(&set),
                    parent: None,
                };
                report(&data, &sites, again, under).unwrap()
            };
            // The sweep ends where the limit gives every answer.
            let enough = (6..40)
                .map(|bits| 1u64 << bits)
                .find(|&value| answers(&run(true, value)) == whole)
                .expect(name);
            let (mut maps, mut lost) = (0, 0);
            let step = (enough / 160).max(1) as usize;
            for value in (0..enough).step_by(step).chain([enough]) {
                let [alone, both] = [false, true].map(|again| run(again, value));
                let [first, second] = [&alone, &both].map(answers);
                let context = format!("{name} = {value}");
                // The stop is the one without the second pass, or a site
                // before it that only the second pass lost.
                if let Some(stop) = alone.stopped_at
                    && both.stopped_at != Some(stop)
                {
                    let (site, _) = both.stopped_at.expect(&context);
                    let at = sites.iter().position(|&asked| asked == site).unwrap();
                    assert!(site < stop.0, "{context}");
                    assert_ne!(first[at], second[at], "{context}");
                }
                let (more, less) = check(&context, &first, &second, &whole);
                maps += more;
                lost += less;
            }
            assert!(maps > 0, "{name}");
            assert!(lost > 0, "{name} never stopped the second pass");
        }
    }
}

/// The text of `run_case`, one block per site, and the error that ended it,
/// with `work` units left to the parent once the indexes are built. They are
/// built from a hash map whose order changes the comparisons of a sort by a few
/// units from one run to the next, so a limit over the whole run would not
/// repeat.
fn blocks(
    data: &[u8],
    sites: &[Va],
    again: bool,
    work: Option<u64>,
    memory: Option<u64>,
) -> (Vec<String>, Option<String>) {
    let named: Vec<(String, Va)> = sites
        .iter()
        .map(|&site| (format!("{:x}", site.0), site))
        .collect();
    let mut out = Vec::new();
    let mut run = || {
        let whole = Limits::default();
        let mut budget = Budget::new(Limits {
            memory_bytes: memory.unwrap_or(whole.memory_bytes),
            ..whole
        });
        let view = PeView::parse(data, &mut budget)?;
        let mut analysis = Analysis::new(&view, &mut budget);
        if let Some(work) = work {
            analysis.prepare_locator()?;
            let spare = analysis.budget().remaining_work() - work;
            analysis.budget().work(spare)?;
        }
        run_case_with(&mut out, &mut analysis, &named, passes(again))?;
        Ok::<_, Box<dyn std::error::Error>>(())
    };
    let error = run().err().map(|error| error.to_string());
    let mut blocks: Vec<String> = Vec::new();
    for line in without_ways(&String::from_utf8(out).unwrap()).lines() {
        match blocks.last_mut() {
            Some(last) if line.starts_with("    ") => {
                last.push('\n');
                last.push_str(line);
            }
            _ => blocks.push(line.to_owned()),
        }
    }
    assert!(error.is_some() || blocks.len() == sites.len());
    (blocks, error)
}

/// Work that the parent and memory that the whole run of `case` spend.
fn spent(data: &[u8], sites: &[Va], again: bool) -> (u64, u64) {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    analysis.prepare_locator().unwrap();
    let before = analysis.budget().used().work;
    let named: Vec<(String, Va)> = sites.iter().map(|&site| (String::new(), site)).collect();
    let mut out = Vec::new();
    run_case_with(&mut out, &mut analysis, &named, passes(again)).unwrap();
    drop(analysis);
    (budget.used().work - before, budget.used().memory_bytes)
}

/// Work that the texts of the answers of `case` charge.
fn text_work(data: &[u8], sites: &[Va], again: bool) -> u64 {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    analysis.prepare_locator().unwrap();
    let before = analysis.budget().used().work;
    case_maps_with(&mut analysis, sites, passes(again)).unwrap();
    let answers = analysis.budget().used().work - before;
    spent(data, sites, again).0 - answers
}

#[test]
fn a_new_map_pays_for_its_text_each_time_that_its_site_is_asked() {
    let mut pe = Pe::new();
    let site = va(exported_fill(&mut pe, "Fill", 0x1100));
    let data = pe.build();
    // The text of both answers of a site asked so many times.
    let text = |times: usize| text_work(&data, &vec![site; times], true);
    let once = text(1);
    assert!(once > u64::from(FILL_ENTRIES), "{once}");
    assert_eq!(text(100), 100 * once);
}

/// The text of a map read from the bytes is paid again when it names a flow
/// that gives none. Without the work for it, the map says the quota.
#[test]
fn a_map_names_a_flow_that_gives_none_only_when_that_text_is_paid() {
    let (pe, site) = behind_two_readings(ASTRIDE);
    let data = pe.build();
    // So many times that the text costs more than what a flow holds back.
    let sites = [site; 100];
    let text = |again: bool| text_work(&data, &sites, again);
    let reason = text(true) - text(false);
    assert!(reason > 1);
    let whole = spent(&data, &sites, true).0;
    for (missing, line) in [
        (0, "since the flow of 0x00401100 gives no map there"),
        (reason / 2, "since the budget ParentWork ended"),
        (reason, "since the budget ParentWork ended"),
    ] {
        let (answers, error) = blocks(&data, &sites, true, Some(whole - missing), None);
        assert_eq!(error, None);
        let said = answers.iter().all(|answer| answer.contains(line));
        assert!(said, "{missing} {}", answers[0]);
    }
}

#[test]
fn no_limit_of_the_parent_loses_a_line_that_the_first_pass_prints() {
    let (data, mut sites) = mixed();
    // Each time that a site is asked its map is printed.
    sites.extend([sites[0]; 20]);
    assert!(keep_every_first_line(&data, &sites, 37, 193) > 0);
}

/// The jump of a function that only a call gives has its map from the second
/// examination of the extended flows, the last work of the command.
#[test]
fn the_second_examination_of_the_jumps_waits_for_the_text_of_the_other_answers() {
    // Two maps with 100 entries, so that the text of the first costs more than
    // the steps of the sweep.
    let mut pe = Pe::new();
    let wide = |pe: &mut Pe, start: u32, tests: &[u8]| {
        pe.code(start, tests);
        let jump = start + tests.len() as u32;
        table_jump(pe, jump, 0x85, start + 0x100);
        pe.code(jump + 7, &[0xc3]);
        let cases = Vec::from_iter((0..100).map(|entry| start + 0x300 + entry));
        table(pe, start + 0x100, &cases);
        pe.code(start + 0x300, &[0xc3; 100]);
        va(jump)
    };
    // push ebp / mov ebp, esp / cmp eax, 99, with ja X, and with jg X /
    // test eax, eax / jl X
    pe.export("Exact", 0x1100);
    let tests = [0x55, 0x8b, 0xec, 0x83, 0xf8, 99, 0x77, 7];
    let exact = wide(&mut pe, 0x1100, &tests);
    only_called(&mut pe, 0x1600);
    let tests = [
        0x55, 0x8b, 0xec, 0x83, 0xf8, 99, 0x7f, 11, 0x85, 0xc0, 0x7c, 7,
    ];
    let called = wide(&mut pe, 0x1600, &tests);
    let data = pe.build();
    let answers = full(&data, &[exact, called], true);
    assert_eq!(map(&answers[0]).region, None);
    assert!(map(&answers[1]).region.is_some());
    assert_eq!(
        printed(&data, &[exact, called])
            .matches(&called_line(0x1600))
            .count(),
        1
    );
    keep_every_first_line(&data, &[exact, called], 97, 193);
}

/// The work and the memory that the parent has.
type Limit = (Option<u64>, Option<u64>);

/// Checks that no limit of the parent, in steps of so much work and memory,
/// takes away from the command a line that it prints without the second pass,
/// or gives it one that the whole budget does not. No refusal takes the place
/// of a map of the whole budget. Returns how many times the text of the command
/// did not fit and a line was other than without the pass.
fn keep_every_first_line(data: &[u8], sites: &[Va], work: usize, memory: usize) -> usize {
    let is_map = |text: &str| text.contains(" case on ");
    // What a map read from the bytes says of a flow, when a quota ended first.
    let without_the_quota = |text: &str| {
        ["ParentWork", "ParentMemory"]
            .iter()
            .fold(text.to_owned(), |text, quota| {
                let ended =
                    format!("the budget {quota} ended before the flow of a function could answer");
                text.replace(&ended, "no owner was found for it")
            })
    };
    let (whole, _) = blocks(data, sites, true, None, None);
    let one = spent(data, sites, false);
    let two = spent(data, sites, true);
    // From before the text of the first answers to where every line comes, with
    // larger steps in the part before that ends the first pass.
    let values = |one: u64, two: u64, step: usize, limit: &dyn Fn(u64) -> Limit| {
        let enough = (8..30)
            .map(|bits| two + (1 << bits))
            .find(|&value| {
                let (work, memory) = limit(value);
                blocks(data, sites, true, work, memory).0 == whole
            })
            .expect("a limit that gives every line");
        let near = one - one / 8;
        let values = (one / 2..near).step_by(8 * step);
        let values = values.chain((near..=enough).step_by(step));
        values.map(limit).collect::<Vec<Limit>>()
    };
    let mut cases = values(one.0, two.0, work, &|value| (Some(value), None));
    cases.extend(values(one.1, two.1, memory, &|value| (None, Some(value))));
    let (mut failed, mut maps, mut lost, mut unfit) = (0, 0, 0, 0);
    for (work, memory) in cases {
        let (first, error) = blocks(data, sites, false, work, memory);
        let (second, other) = blocks(data, sites, true, work, memory);
        let context = format!("work {work:?}, memory {memory:?}, {error:?}, {other:?}");
        assert_eq!(error.is_some(), other.is_some(), "{context}");
        assert_eq!(first.len(), second.len(), "{context}");
        failed += usize::from(error.is_some());
        unfit += usize::from(error.is_some() && first != second);
        for ((first, second), whole) in first.iter().zip(&second).zip(&whole) {
            let stopped = second.contains("not analyzed (work budget)");
            assert!(
                is_map(second) || stopped || !is_map(whole),
                "{context}: {second}"
            );
            if first == second {
                continue;
            }
            // A map gives way only to another one, and only when it was read
            // from the bytes.
            let kept = *first == without_the_quota(second);
            assert!(second == whole || stopped || kept, "{context}: {second}");
            assert!(
                !first.contains("not analyzed")
                    && (!is_map(first) || is_map(second) && first.contains(": unanchored")),
                "{context}: {second} in place of {first}"
            );
            maps += usize::from(second == whole);
            lost += usize::from(second != whole);
        }
    }
    assert!(maps > 0 && lost > 0 && failed > 0);
    unfit
}

#[test]
fn a_new_map_waits_for_the_printing_of_the_ones_of_both_passes() {
    // A map of each pass with 100 entries, each one to a target of its own.
    let mut pe = Pe::new();
    let mut wide = |name: &str, start: u32, tests: &[u8]| {
        pe.export(name, start).code(start, tests);
        let jump = start + tests.len() as u32;
        table_jump(&mut pe, jump, 0x85, start + 0x20);
        pe.code(jump + 7, &[0xc3]);
        let cases = Vec::from_iter((0..100).map(|entry| start + 0x1c0 + entry));
        table(&mut pe, start + 0x20, &cases);
        pe.code(start + 0x1c0, &[0xc3; 100]);
        va(jump)
    };
    // cmp eax, 99 / ja X, and cmp eax, 99 / jg X / test eax, eax / jl X
    let exact = wide("Exact", 0x1100, &[0x83, 0xf8, 99, 0x77, 7]);
    let paths = wide(
        "Paths",
        0x1400,
        &[0x83, 0xf8, 99, 0x7f, 11, 0x85, 0xc0, 0x7c, 7],
    );
    let mut sites = vec![exact, paths];
    // The flows after the large one take what its end kept aside and did not
    // use, so the pass leaves little more than the printing of the first map.
    for (name, start) in [("F1", 0x1700), ("F2", 0x1800), ("F3", 0x1900)] {
        sites.push(va(exported_fill(&mut pe, name, start)));
    }
    let data = pe.build();
    let (whole, _) = blocks(&data, &sites, true, None, None);
    assert!(whole.iter().all(|text| text.contains(" case on ")));
    let work = spent(&data, &sites, true).0;
    for missing in (0..2_000).step_by(20) {
        let (lines, error) = blocks(&data, &sites, true, Some(work - missing), None);
        assert_eq!(error, None, "{missing}");
        assert_eq!(lines[0], whole[0], "{missing}");
        for (line, whole) in lines.iter().zip(&whole).skip(1) {
            let stopped = line.contains("not analyzed (work budget)");
            assert!(stopped || line == whole, "{missing}: {line}");
        }
    }
}

#[test]
fn the_order_of_the_passes_holds_inside_one_call_and_not_across_calls() {
    // The guarantee is of one call. A consumer that asks one site per call
    // in one session lets the extension of the first site spend what the
    // first pass of the second one needs.
    let (data, sites) = mixed();
    let (refused, exact) = (sites[0], sites[6]);
    let calls = |again: bool, value: u64| {
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut limits = CfgLimits::for_budget(&budget, u64::from(view.image_size()));
        limits.session_work = value;
        let mut analysis = Analysis::with_session_limits(&view, &mut budget, limits);
        [refused, exact].map(|site| {
            answers(&case_maps_with(&mut analysis, &[site], passes(again)).unwrap()).remove(0)
        })
    };
    let mut lost = 0;
    for value in (0..60_000).step_by(101) {
        let alone = calls(false, value);
        let both = calls(true, value);
        lost += usize::from(
            matches!(alone[1], CaseOutcome::Map(_))
                && matches!(both[1], CaseOutcome::NotAnalyzed(_)),
        );
        let set = |limits: &mut CfgLimits| limits.session_work = value;
        let under = Under {
            session: Some(&set),
            parent: None,
        };
        let batch = |again| answers(&report(&data, &[refused, exact], again, under).unwrap());
        if matches!(batch(false)[1], CaseOutcome::Map(_)) {
            assert!(matches!(batch(true)[1], CaseOutcome::Map(_)));
        }
    }
    assert!(lost > 0);
}

/// What a consumer reads of a flow, with the options of its key.
fn text_of(flow: &bpl_xref::cfg::Flow) -> String {
    format!(
        "{:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?}",
        flow.key.options.extend,
        flow.status,
        flow.blocks,
        flow.edges,
        flow.calls,
        flow.unresolved,
        flow.data_ranges,
        flow.jump_tables,
        flow.exception_frames,
        flow.on_entries,
        flow.overlap_resolution
    )
}

#[test]
fn the_claim_of_a_jump_names_every_start_that_reaches_it() {
    // F1 and F2 run the chain at 0x1800. W may run it too, after
    // test edx, edx / je, and its flow stops at jmp eax.
    let mut pe = Pe::new();
    let jump = chain(&mut pe, 0x1800);
    for (name, start) in [("F1", 0x1100), ("F2", 0x1200)] {
        pe.export(name, start);
        caller(&mut pe, start, 0x1800);
    }
    pe.export("W", 0x1300);
    pe.code(0x1300, &[0x85, 0xd2, 0x0f, 0x84]);
    pe.code(0x1304, &(0x1800i32 - 0x1308).to_le_bytes());
    pe.code(0x1308, &[0xff, 0xe0]);
    let data = pe.build();
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    // The jump, and its table, which no flow runs.
    let sites = [jump, 0x1840].map(|rva| JumpSite(va(rva)));
    let claims = analysis.jump_claims(&sites).unwrap().claims;
    let mut exact: Vec<Va> = claims[0].site.exact.into_iter().flatten().collect();
    exact.sort_unstable();
    assert_eq!(exact, [va(0x1100), va(0x1200)]);
    assert_eq!(claims[0].site.weak, Some(va(0x1300)));
    let table = claims[1].site;
    assert!(table.exact.iter().all(Option::is_none) && table.weak.is_none());
}

/// Functions of [`mixed`].
const STARTS: [u32; 6] = [0x1100, 0x1200, 0x1300, 0x1400, 0x2100, 0x2300];

#[test]
fn a_request_for_an_extended_flow_gives_it_or_the_one_without() {
    let (data, _) = mixed();
    let mut parent = Budget::default();
    let view = PeView::parse(&data, &mut parent).unwrap();
    let exports = ExportTable::parse(&view, &mut parent).unwrap();
    let imports = ImportTable::parse(&view, &mut parent).unwrap();
    let classes = ClassIndex::discover(&view, &mut parent).unwrap();
    let index = CodeIndex::build(&view, &exports, &imports, &classes, &mut parent).unwrap();
    let mut run = |options: FlowOptions, set: &dyn Fn(&mut CfgLimits)| {
        let mut limits = CfgLimits::for_budget(&parent, u64::from(view.image_size()));
        set(&mut limits);
        let mut budget = CfgBudget::new(&mut parent, limits);
        let mut cache = FlowCache::new();
        let mut flows = Vec::new();
        let mut shown = Vec::new();
        // Twice, so that hits and known refusals answer too.
        for &start in STARTS.iter().chain(&STARTS) {
            let (flow, bounds) = cache
                .get_extended(
                    &view,
                    &index,
                    &imports,
                    va(start),
                    options,
                    &mut budget,
                    &mut |flow, _| shown.push((flow.key.start, flow.exhaustive())),
                )
                .unwrap();
            flows.push((flow.status, format!("{} {bounds:?}", text_of(flow))));
        }
        assert_eq!(budget.temp_bytes(), 0);
        assert_eq!(budget.retained_bytes(), cache.retained_bytes());
        assert!(budget.accounting_consistent());
        (flows, shown, cache.stats.extensions)
    };
    let (plain, shown, _) = run(FlowOptions::LOCATE, &|_| {});
    assert!(shown.is_empty());
    let (extended, shown, stats) = run(FlowOptions::EXTENDED, &|_| {});
    assert!(stats.accepted >= 2, "{stats:?}");
    // F2 enters the jump of F1 with any value. Its extension bounds its own
    // table and is not exhaustive, so each request builds it and shows it. The
    // refusal that has no flow is known the second time.
    assert_eq!(shown, [(va(0x1300), false); 2]);
    assert_eq!((stats.refused, stats.remembered), (3, 1));
    assert_eq!(extended[..6], extended[6..]);
    // The exact flows and the ones whose extension is refused stay as they
    // were, with the key that they had.
    for at in [1, 2, 4, 5] {
        assert_eq!(extended[at], plain[at]);
    }
    // Under any quota, a flow is the whole one or says which quota stopped
    // it.
    for (name, knob) in KNOBS {
        for value in (0..40_000u64).step_by(173) {
            let (cut, _, _) = run(FlowOptions::EXTENDED, &|limits| knob(limits, value));
            for (cut, whole) in cut.iter().zip(&extended) {
                let stopped = matches!(cut.0, FlowStatus::Partial(PartialReason::Resource(_)))
                    || cut.1.contains(" Greedy ");
                assert!(
                    cut == whole || stopped,
                    "{name} = {value}: {} instead of {}",
                    cut.1,
                    whole.1
                );
            }
        }
    }
}

#[test]
fn an_extended_flow_does_not_change_the_one_that_every_command_reads() {
    let (data, _) = mixed();
    let mut parent = Budget::default();
    let view = PeView::parse(&data, &mut parent).unwrap();
    let exports = ExportTable::parse(&view, &mut parent).unwrap();
    let imports = ImportTable::parse(&view, &mut parent).unwrap();
    let classes = ClassIndex::discover(&view, &mut parent).unwrap();
    let index = CodeIndex::build(&view, &exports, &imports, &classes, &mut parent).unwrap();
    let mut run = |kinds: &[FlowOptions]| {
        let limits = CfgLimits::for_budget(&parent, u64::from(view.image_size()));
        let mut budget = CfgBudget::new(&mut parent, limits);
        let mut cache = FlowCache::new();
        let mut plain = Vec::new();
        for start in STARTS {
            for &options in kinds {
                let (flow, bounds) = cache
                    .get_extended(
                        &view,
                        &index,
                        &imports,
                        va(start),
                        options,
                        &mut budget,
                        &mut |_, _| {},
                    )
                    .unwrap();
                if options == FlowOptions::LOCATE {
                    assert!(bounds.is_empty());
                    plain.push(text_of(flow));
                }
            }
        }
        plain
    };
    let alone = run(&[FlowOptions::LOCATE]);
    assert_eq!(alone.len(), 6);
    assert_eq!(run(&[FlowOptions::EXTENDED, FlowOptions::LOCATE]), alone);
    let twice = run(&[
        FlowOptions::LOCATE,
        FlowOptions::EXTENDED,
        FlowOptions::LOCATE,
    ]);
    assert!(twice.chunks(2).map(|pair| &pair[0]).eq(&alone));
    assert!(twice.chunks(2).map(|pair| &pair[1]).eq(&alone));
    // Nor does a query that has no place for the bounds.
    let limits = CfgLimits::for_budget(&parent, u64::from(view.image_size()));
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    let unbounded = STARTS.map(|start| {
        let options = FlowOptions::EXTENDED;
        text_of(
            cache
                .get(&view, &index, &imports, va(start), options, &mut budget)
                .unwrap(),
        )
    });
    assert_eq!(unbounded[..], alone[..]);
    assert_eq!(cache.stats.extensions.asked, 0);
}

#[test]
fn the_text_of_a_replaced_answer_is_the_one_of_a_map() {
    let (data, sites) = mixed();
    let text = printed(&data, &sites);
    assert_eq!(text.matches(" case on ").count(), 8, "{text}");
}

#[test]
fn the_arithmetic_of_a_new_map_is_checked_as_the_one_of_any_other() {
    // One case of a function that only a call tells about runs
    // mov eax, [ebp+8] / add eax, 0x66 and a chain. The last byte of the add
    // is a prefix that makes another cmp of the one after it, so the bytes
    // alone give no map.
    let mut pe = Pe::new();
    only_called(&mut pe, 0x1100);
    returns(&mut pe, &[0x1150]);
    fill(&mut pe, 0x1100, &[0x1150, 0x1158]);
    near(&mut pe, 0x1158, 0x1800);
    pe.code(0x1800, &[0x8b, 0x45, 0x08, 0x83, 0xc0, 0x66]);
    let site = va(chain(&mut pe, 0x1806));
    let data = pe.build();
    let first = full(&data, &[site], false);
    assert!(!matches!(first[0], CaseOutcome::Map(_)), "{first:?}");
    let text = printed(&data, &[site]);
    assert!(
        text.contains(
            "    selector after add eax, 0x66 (read from the bytes, since the function \
             start or flow is unverified)\n"
        ),
        "{text}"
    );
}

/// `mov eax, [ebx]; shr eax, 0x14; mov ecx, eax; and cl, 7; cmp cl, 5; ja X;
/// mov cx, 10; and eax, 7` at `at`, with X at `out`. Only a region sees that
/// the values are 0 to 5. Returns the end.
fn field(pe: &mut Pe, at: u32, out: u32) -> u32 {
    pe.code(at, &[0x8b, 0x03, 0xc1, 0xe8, 0x14, 0x89, 0xc1]);
    pe.code(at + 7, &[0x80, 0xe1, 0x07, 0x80, 0xf9, 0x05]);
    short(pe, at + 13, 0x77, out);
    pe.code(at + 15, &[0x66, 0xb9, 0x0a, 0x00, 0x83, 0xe0, 0x07]);
    at + 22
}

/// Who enters the shared jump of [`shared_field`], besides the function
/// around it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Third {
    Nobody,
    /// An exported function that brings any value.
    Untested,
    /// An exported function right before the jump, with a test of its own.
    Tested,
    /// An exported function whose first instruction has the bytes of the jump
    /// inside it, and whose flow is not exact.
    Astride,
    /// A function that brings any value by a `jmp` in a case of a table of its
    /// own. The jump has no bound there, so its extension is refused. When only
    /// a call tells about it, four other functions lie before the jump.
    Refused(Told),
    /// [`Third::Refused`] with the shared jump itself as the case.
    Tabled(Told),
}

/// A jump at 0x1407 with six entries. `Zero`, exported at 0x1100, enters it
/// with zero, and a function at 0x1200 that is only a prologue with the
/// values of [`field`].
fn shared_field(third: Third) -> (Vec<u8>, Va) {
    let jump = 0x1407;
    let mut pe = Pe::new();
    // xor eax, eax / jmp J
    pe.export("@Unit@Zero$qqrv", 0x1100);
    pe.code(0x1100, &[0x31, 0xc0]);
    near(&mut pe, 0x1102, jump);
    pe.code(0x1200, &[0x55, 0x8b, 0xec, 0x5d]);
    let end = field(&mut pe, 0x1204, 0x1230);
    near(&mut pe, end, jump);
    pe.code(0x1230, &[0xc3]);
    match third {
        Third::Nobody => {}
        Third::Untested => {
            // mov eax, [ebx] / jmp J
            pe.export("Any", 0x1180).code(0x1180, &[0x8b, 0x03]);
            near(&mut pe, 0x1182, jump);
        }
        Third::Tested => {
            // mov eax, [ebx] / cmp eax, 1 / ja X / J
            pe.export("Two", 0x1400);
            pe.code(0x1400, &[0x8b, 0x03, 0x83, 0xf8, 0x01]);
            short(&mut pe, 0x1405, 0x77, 0x1430);
            pe.code(0x1430, &[0xc3]);
        }
        Third::Astride => {
            // mov eax, imm32 over four bytes of the jump, adc al, 0x40 and
            // add bl, al over the others / jmp eax
            pe.export("Other", 0x1406).code(0x1406, &[0xb8]);
            pe.code(0x140e, &[0xc3, 0xff, 0xe0]);
        }
        Third::Refused(told) | Third::Tabled(told) => {
            tell(&mut pe, told, "Case", 0x1300);
            if told == Told::Call {
                four_starts(&mut pe, 0x1390);
            }
            returns(&mut pe, &[0x1350]);
            let case = match third {
                Third::Tabled(_) => jump,
                _ => 0x1360,
            };
            near(&mut pe, 0x1360, jump);
            fill(&mut pe, 0x1300, &[0x1350, case]);
        }
    }
    table_jump(&mut pe, jump, 0x85, 0x1440);
    let cases = [0, 1, 2, 3, 4, 5].map(|case| 0x1460 + 4 * case);
    table(&mut pe, 0x1440, &cases);
    for case in cases {
        pe.code(case, &[0xc3]);
    }
    (pe.build(), va(jump))
}

#[test]
fn starts_that_a_region_answers_for_are_united_and_a_doubt_is_named() {
    let (data, site) = shared_field(Third::Nobody);
    assert!(refused_bound(&full(&data, &[site], false)[0]));
    assert_eq!(
        printed(&data, &[site]),
        "0x00401407 case on eax (0..5), jump table 0x00401440\n\
         \x20   evidence: reached from 0x00401100 (0..0) and 0x00401200 (0..5), \
         not proven exclusive\n\
         \x20   bound from every path into the jump in the flow of each start\n\
         \x20   0 -> 0x00401460\n\
         \x20   1 -> 0x00401464\n\
         \x20   2 -> 0x00401468\n\
         \x20   3 -> 0x0040146c\n\
         \x20   4 -> 0x00401470\n\
         \x20   5 -> 0x00401474\n\
         \x20   other values -> 0x00401230\n"
    );
    // A third start brings any value, so no flow of it is exact.
    let (data, site) = shared_field(Third::Untested);
    let second = full(&data, &[site], true);
    assert_eq!(
        map(&second[0]).evidence,
        CaseEvidence::United {
            gap: Some(Gap::WeakCover { other: va(0x1180) })
        }
    );
    assert_eq!(
        map(&second[0]).starts,
        [values_of(0x1100, 0, 0), values_of(0x1200, 0, 5)]
    );
    let text = printed(&data, &[site]);
    let evidence = text.lines().nth(1).unwrap();
    assert_eq!(
        evidence,
        "    evidence: reached from 0x00401100 (0..0) and 0x00401200 (0..5), \
         not proven exclusive (the weak flow of 0x00401180 holds it)"
    );
}

#[test]
fn a_union_says_that_one_of_its_starts_has_more_exits() {
    let mut pe = Pe::new();
    let jump = 0x1407;
    // xor eax, eax / jmp J
    pe.export("Zero", 0x1100).code(0x1100, &[0x31, 0xc0]);
    near(&mut pe, 0x1102, jump);
    // mov eax, [ebx] / test eax, eax / jl X / cmp eax, 3 / jg Y /
    // cmp eax, 2 / jg Z / jmp J
    pe.export("Three", 0x1200);
    pe.code(0x1200, &[0x8b, 0x03, 0x85, 0xc0]);
    short(&mut pe, 0x1204, 0x7c, 0x1230);
    pe.code(0x1206, &[0x83, 0xf8, 0x03]);
    short(&mut pe, 0x1209, 0x7f, 0x1232);
    pe.code(0x120b, &[0x83, 0xf8, 0x02]);
    short(&mut pe, 0x120e, 0x7f, 0x1234);
    near(&mut pe, 0x1210, jump);
    returns(&mut pe, &[0x1230, 0x1232, 0x1234]);
    table_jump(&mut pe, jump, 0x85, 0x1440);
    table(&mut pe, 0x1440, &[0x1460, 0x1464, 0x1468]);
    returns(&mut pe, &[0x1460, 0x1464, 0x1468]);
    let second = full(&pe.build(), &[va(jump)], true);
    let found = map(&second[0]);
    assert_eq!(
        found.starts,
        [values_of(0x1100, 0, 0), values_of(0x1200, 0, 2)]
    );
    let region = found.region.as_ref().unwrap();
    assert_eq!(region.exits, [va(0x1230), va(0x1232)]);
    assert!(region.more_exits);
}

#[test]
fn a_union_has_each_exit_of_its_starts_once() {
    let mut pe = Pe::new();
    let (jump, exits) = (0x1407, [0x1150, 0x1152]);
    // mov eax, [ebx] / test eax, eax / jl X / cmp eax, last / jg Y / jmp J
    for (name, start, last) in [("Two", 0x1100, 2), ("Three", 0x1120, 3)] {
        pe.export(name, start);
        pe.code(start, &[0x8b, 0x03, 0x85, 0xc0]);
        short(&mut pe, start + 4, 0x7c, exits[0]);
        pe.code(start + 6, &[0x83, 0xf8, last]);
        short(&mut pe, start + 9, 0x7f, exits[1]);
        near(&mut pe, start + 11, jump);
    }
    returns(&mut pe, &exits);
    table_jump(&mut pe, jump, 0x85, 0x1440);
    table(&mut pe, 0x1440, &[0x1460, 0x1464, 0x1468, 0x146c]);
    returns(&mut pe, &[0x1460, 0x1464, 0x1468, 0x146c]);
    let second = full(&pe.build(), &[va(jump)], true);
    let found = map(&second[0]);
    let starts = [values_of(0x1100, 0, 2), values_of(0x1120, 0, 3)];
    assert_eq!(found.starts, starts);
    let region = found.region.as_ref().unwrap();
    assert_eq!(region.exits, exits.map(va));
    assert!(!region.more_exits);
}

#[test]
fn a_flow_that_does_not_run_the_jump_is_no_doubt_of_its_values() {
    let (data, site) = shared_field(Third::Astride);
    let second = full(&data, &[site], true);
    assert_eq!(map(&second[0]).bound, 6);
    assert_eq!(
        map(&second[0]).evidence,
        CaseEvidence::United { gap: None },
        "{second:?}"
    );
}

/// `S` jumps to the shape of [`fill`] at 0x1400, and an exported function has the
/// bytes of the jump there inside its first instruction. Returns that jump.
fn beside_another_reading(exported: bool) -> (Vec<u8>, Va) {
    let mut pe = Pe::new();
    if exported {
        pe.export("S", 0x1100);
    }
    caller(&mut pe, 0x1100, 0x1400);
    let site = guard(&mut pe, 0x1400, 0x1400, &[0x1450, 0x1458]);
    returns(&mut pe, &[0x1450, 0x1458]);
    // The last byte of the jg is the one of push imm32. Then adc al, 0x40 and
    // add bl, al.
    pe.export("Other", site - 1).code(0x1411, &[0xc3, 0xc3]);
    (pe.build(), va(site))
}

#[test]
fn a_jump_that_two_flows_read_in_two_ways_is_not_asked_again() {
    for exported in [true, false] {
        let (data, site) = beside_another_reading(exported);
        let first = full(&data, &[site], false);
        let expected = match first[0] {
            CaseOutcome::OwnersDisagree { .. } => exported,
            CaseOutcome::SitesDisagree { .. } => !exported,
            _ => false,
        };
        assert!(expected, "{first:?}");
        let (second, extensions) = extended(&data, &[site]);
        assert_eq!((extensions.accepted, extensions.refused), (0, 0));
        assert_eq!(second, first);
        // No quota takes the answer away.
        for value in (0..30_000).step_by(499) {
            let set = |limits: &mut CfgLimits| limits.session_work = value;
            let under = Under {
                session: Some(&set),
                parent: None,
            };
            let [without, with] =
                [false, true].map(|again| answers(&report(&data, &[site], again, under).unwrap()));
            assert_eq!(with, without, "{value}");
        }
    }
}

/// Why the extension of `W` is refused in [`beside_a_refused_extension`].
#[derive(Clone, Copy, Debug)]
enum Refusal {
    /// `W` enters the jump of another function with every other value, so the
    /// table there has a hole and the flow is not exhaustive.
    Hole,
    /// A case goes back to the jump of `W` with any value too, so the bound
    /// that gave the case is lost.
    Lost,
}

/// `S`, exported, jumps to the shape of `fill` at 0x1400. `T`, exported too, and
/// `W`, only a prologue, have that shape. Every other case of `W` goes to the
/// jump at 0x1400 when `shared`, and to the one of `T` otherwise. Returns the
/// jump at 0x1400.
fn beside_a_refused_extension(refusal: Refusal, shared: bool) -> (Vec<u8>, Va) {
    let mut pe = Pe::new();
    pe.export("S", 0x1100);
    caller(&mut pe, 0x1100, 0x1400);
    let site = guard(&mut pe, 0x1400, 0x1400, &[0x1450, 0x1458]);
    returns(&mut pe, &[0x1450, 0x1458]);
    let other = exported_fill(&mut pe, "T", 0x1300);
    let own = fill(&mut pe, 0x1200, &[0x1250, 0x1258]);
    near(&mut pe, 0x1250, if shared { site } else { other });
    match refusal {
        Refusal::Hole => returns(&mut pe, &[0x1258]),
        Refusal::Lost => {
            // mov ecx, [ebx]
            pe.code(0x1258, &[0x8b, 0x0b]);
            near(&mut pe, 0x125a, own);
        }
    }
    (pe.build(), va(site))
}

#[test]
fn a_refused_extension_that_holds_the_jump_is_a_doubt_and_no_values() {
    let start = va(0x1100);
    let held = CaseEvidence::NotExclusive {
        start,
        gap: Gap::WeakCover { other: va(0x1200) },
    };
    let alone = CaseEvidence::Flow { start };
    let mut maps = Vec::new();
    for (refusal, shared, evidence) in [
        (Refusal::Hole, true, held),
        (Refusal::Hole, false, alone),
        (Refusal::Lost, true, held),
        (Refusal::Lost, false, alone),
    ] {
        let (data, site) = beside_a_refused_extension(refusal, shared);
        assert!(refused_bound(&full(&data, &[site], false)[0]));
        let (second, extensions) = extended(&data, &[site]);
        assert_eq!((extensions.accepted, extensions.refused), (2, 1));
        let found = map(&second[0]);
        assert_eq!((found.evidence, found.bound), (evidence, FILL_ENTRIES));
        assert!(found.starts.is_empty());
        maps.push(found.slots.clone());
        // Asked again in one session, the answer has the same doubt.
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        for _ in 0..2 {
            let report = case_maps_with(&mut analysis, &[site], passes(true)).unwrap();
            assert_eq!(answers(&report), second);
        }
        // No quota takes the doubt away.
        for value in (0..60_000).step_by(61) {
            let set = |limits: &mut CfgLimits| limits.session_work = value;
            let under = Under {
                session: Some(&set),
                parent: None,
            };
            let answer = &answers(&report(&data, &[site], true, under).unwrap())[0];
            let answer = &as_searched(answer, &second[0]);
            assert!(
                answer == &second[0]
                    || matches!(answer, CaseOutcome::NotAnalyzed(_))
                    || refused_bound(answer),
                "{value} {answer:?}"
            );
        }
    }
    assert!(maps.iter().all(|slots| slots == &maps[0]));
    // With a chain right above the jump too, where the values are the ones of
    // the owner.
    let (data, site) = two_chains(&[], true);
    let (second, extensions) = extended(&data, &[site]);
    assert_eq!((extensions.accepted, extensions.refused), (1, 1));
    let found = map(&second[0]);
    let gap = Gap::WeakCover { other: va(0x1300) };
    assert_eq!(found.evidence, CaseEvidence::NotExclusive { start, gap });
    assert_eq!((found.bound, &found.region), (3, &None));
    // And beside the values of several starts, which say when only a call gives
    // the start of the doubt.
    for told in [Told::Export, Told::Call] {
        let (data, site) = shared_field(Third::Refused(told));
        let second = full(&data, &[site], true);
        let found = map(&second[0]);
        let gap = Some(Gap::WeakCover { other: va(0x1300) });
        assert_eq!(found.evidence, CaseEvidence::United { gap }, "{told:?}");
        assert_eq!(
            found.starts,
            [values_of(0x1100, 0, 0), values_of(0x1200, 0, 5)]
        );
        let text = printed(&data, &[site]);
        assert_eq!(
            text.matches(&called_line(0x1300)).count(),
            usize::from(told == Told::Call),
            "{text}"
        );
        // The table of that start has the address of the shared jump, which shows
        // that other values get there.
        let (data, site) = shared_field(Third::Tabled(told));
        let entered = full(&data, &[site], true).remove(0);
        let CaseOutcome::Entered {
            ways: Ways::Shown(way),
            ..
        } = entered
        else {
            panic!("{told:?} {entered:?}");
        };
        let expected = (site, WayKind::Pointed, Some(va(0x1324)), true);
        assert_eq!((way.at, way.kind, way.from, way.confirmed), expected);
    }
}

#[test]
fn what_a_refused_extension_holds_is_read_only_when_it_is_paid() {
    // S, exported, runs the code at 0x1400. W, only a prologue, goes there by
    // the first of 512 cases, whose values only a region bounds, and each of
    // the others is a jmp ecx.
    let mut pe = Pe::new();
    pe.export("S", 0x1100);
    caller(&mut pe, 0x1100, 0x1400);
    let site = guard(&mut pe, 0x1400, 0x1400, &[0x1450, 0x1458]);
    returns(&mut pe, &[0x1240, 0x1450, 0x1458]);
    // push ebp / mov ebp, esp / mov eax, [ebp+8] / cmp eax, 511 / jg X /
    // test eax, eax / jl X / jmp [eax*4+T]
    pe.code(0x1200, &[0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08]);
    pe.code(0x1206, &[0x3d, 0xff, 0x01, 0, 0]);
    short(&mut pe, 0x120b, 0x7f, 0x1240);
    pe.code(0x120d, &[0x85, 0xc0]);
    short(&mut pe, 0x120f, 0x7c, 0x1240);
    table_jump(&mut pe, 0x1211, 0x85, 0x1800);
    let mut cases = vec![0x1400];
    cases.extend((1..512).map(|case| 0x2000 + 2 * case));
    table(&mut pe, 0x1800, &cases);
    for &case in &cases[1..] {
        pe.code(case, &[0xff, 0xe1]);
    }
    // More slots than the relocations that the image has room for.
    pe.relocations.clear();
    let data = pe.build();
    let mut sites = vec![JumpSite(va(site))];
    sites.extend(cases[1..64].iter().map(|&case| JumpSite(va(case))));
    let claim = |work: Option<u64>| {
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut limits = CfgLimits::for_budget(&budget, u64::from(view.image_size()));
        limits.session_work = work.unwrap_or(limits.session_work);
        let mut analysis = Analysis::with_session_limits(&view, &mut budget, limits);
        let claim = analysis.jump_claims(&sites).unwrap().claims[0];
        (claim, analysis.session_budget().unwrap().session_work())
    };
    let (whole, spent) = claim(None);
    assert_eq!(whole.site.contested, Some(va(0x1200)));
    let gap = Gap::WeakCover { other: va(0x1200) };
    assert!(
        matches!(whole.owner, OwnerClaim::Reached { gap: found, .. } if found == gap),
        "{whole:?}"
    );
    // The sum has the reading of the 513 jumps for the 64 addresses, so it
    // changes when that is not paid.
    assert_eq!(spent, 176_738);
    // The end of the refused flow keeps aside more than that reading costs, so
    // the least quota that lets the extension end pays for it too. A smaller one
    // is named.
    let (mut stops, mut least) = (spent - 1, 2 * spent);
    while least - stops > 1 {
        let work = stops.midpoint(least);
        if claim(Some(work)).0.owner == whole.owner {
            least = work;
        } else {
            stops = work;
        }
    }
    for work in least - 20..least + 20 {
        let (claim, _) = claim(Some(work));
        assert!(
            claim.owner == whole.owner || claim.refusal.or(claim.weakened).is_some(),
            "{work} {claim:?}"
        );
    }
}

#[test]
fn a_quota_between_the_starts_of_a_jump_gives_no_map_of_some_of_them() {
    let (data, site) = shared_field(Third::Nobody);
    let whole = full(&data, &[site], true);
    let answer = |value: u64| {
        // The cache does not hold every flow, so a reading builds one again.
        let set = |limits: &mut CfgLimits| {
            limits.cache_live_bytes = 4_000;
            limits.session_work = value;
        };
        let under = Under {
            session: Some(&set),
            parent: None,
        };
        let answer = answers(&report(&data, &[site], true, under).unwrap()).remove(0);
        as_searched(&answer, &whole[0])
    };
    // Only the search for other ways in comes after the readings.
    let needed = (0..400_000u64)
        .step_by(500)
        .find(|&value| answer(value) == whole[0])
        .unwrap();
    let mut stopped = 0;
    for value in (0..=needed).step_by(97) {
        let answer = answer(value);
        if answer != whole[0] {
            assert!(
                matches!(answer, CaseOutcome::NotAnalyzed(_)) || refused_bound(&answer),
                "{value} {answer:?}"
            );
            stopped += 1;
        }
    }
    assert!(stopped > 0);
}

#[test]
fn a_start_with_a_bound_that_every_command_reads_answers_alone() {
    let (data, site) = shared_field(Third::Tested);
    let first = full(&data, &[site], false);
    let kept = map(&first[0]);
    assert_eq!((kept.bound, &kept.region), (2, &None));
    assert_eq!(
        kept.evidence,
        CaseEvidence::NotExclusive {
            start: va(0x1400),
            gap: Gap::StrongerCovers { other: va(0x1100) },
        }
    );
    assert_eq!(full(&data, &[site], true), first);
}

/// `F1` and `F2` at 0x1300 have the shape of `fill`, and a case of each goes to
/// the code before the jump at 0x1c0e. There F1 runs `mov eax, [ebp+8]; cmp
/// eax, 2; ja X; mov ecx, imm32; nop`, whose last five bytes are the `cmp eax,
/// 1; ja Y` of F2. A third function, at 0x1500, enters the jump by `test edx,
/// edx; je`, and has a `jmp ecx` after it. When `open`, the other case of F2
/// jumps through a table without a test, and there is no third function. F1 is
/// exported, and so are the `others`. Returns the jump.
fn two_chains(others: &[(&str, u32)], open: bool) -> (Vec<u8>, Va) {
    let mut pe = Pe::new();
    pe.export("F1", 0x1100);
    for &(name, start) in others {
        pe.export(name, start);
    }
    returns(&mut pe, &[0x1150, 0x1350]);
    fill(&mut pe, 0x1100, &[0x1150, 0x1158]);
    near(&mut pe, 0x1158, 0x1c00);
    fill(&mut pe, 0x1300, &[0x1350, 0x1358]);
    near(&mut pe, 0x1358, 0x1c09);
    if open {
        table_jump(&mut pe, 0x1350, 0x85, 0x13a0);
        table(&mut pe, 0x13a0, &[0x1370; 2]);
    } else {
        pe.code(0x1500, &[0x55, 0x8b, 0xec, 0x85, 0xd2, 0x0f, 0x84]);
        pe.code(0x1507, &(0x1c0ei32 - 0x150b).to_le_bytes());
        pe.code(0x150b, &[0xff, 0xe1]);
    }
    pe.code(0x1c00, &[0x8b, 0x45, 0x08, 0x83, 0xf8, 0x02]);
    short(&mut pe, 0x1c06, 0x77, 0x1c70);
    pe.code(0x1c08, &[0xb9, 0x83, 0xf8, 0x01, 0x77, 0x90]);
    table_jump(&mut pe, 0x1c0e, 0x85, 0x1c40);
    table(&mut pe, 0x1c40, &[0x1c50, 0x1c60, 0x1c50]);
    returns(&mut pe, &[0x1b9e, 0x1c50, 0x1c60, 0x1c70]);
    (pe.build(), va(0x1c0e))
}

#[test]
fn a_bound_right_above_the_jump_answers_as_in_the_first_pass() {
    // The strongest start with an exact flow is F1, so its values are the map.
    // The claim names a weak flow only when its start is stronger, and the map
    // keeps the one that the first answer named.
    let (start, other) = (va(0x1100), va(0x1500));
    let answers: [(&[(&str, u32)], Gap); 2] = [
        (&[], Gap::WeakCover { other }),
        (
            &[("@Unit@Third$qqrv", 0x1500)],
            Gap::StrongerCovers { other },
        ),
    ];
    for (others, gap) in answers {
        let evidence = CaseEvidence::NotExclusive { start, gap };
        let (data, site) = two_chains(others, false);
        let first = full(&data, &[site], false);
        assert!(!matches!(first[0], CaseOutcome::Map(_)), "{first:?}");
        let (second, extensions) = extended(&data, &[site]);
        assert_eq!(extensions.accepted, 2, "{others:?}");
        let found = map(&second[0]);
        assert_eq!((found.bound, &found.region), (3, &None), "{others:?}");
        assert_eq!((found.evidence, &found.starts), (evidence, &Vec::new()));
    }
    // Two starts of the same evidence give no map, when both have a chain and
    // when the flow of one is weak.
    for other in [("F2", 0x1300), ("Third", 0x1500)] {
        let (data, site) = two_chains(&[other], false);
        let first = full(&data, &[site], false);
        let (second, extensions) = extended(&data, &[site]);
        assert_eq!(extensions.accepted, 2, "{other:?}");
        assert_eq!(second, first, "{other:?}");
    }
}

/// `F1` runs `cmp eax, 3; ja X; movzx eax, byte [eax+U]` before the jump, and
/// `F2` enters the jump with zero. Without `indexed`, `F1` runs a `nop` of
/// the same size.
fn behind_an_index(indexed: bool) -> (Vec<u8>, Va) {
    let mut pe = Pe::new();
    pe.export("F1", 0x1200).export("F2", 0x1100);
    pe.code(0x1200, &[0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08]);
    pe.code(0x1206, &[0x83, 0xf8, 0x03]);
    short(&mut pe, 0x1209, 0x77, 0x1270);
    if indexed {
        pe.code(0x120b, &[0x0f, 0xb6, 0x80]).pointer(0x120e, 0x1250);
    } else {
        pe.code(0x120b, &[0x0f, 0x1f, 0x80, 0, 0, 0, 0]);
    }
    table_jump(&mut pe, 0x1212, 0x85, 0x1230);
    table(&mut pe, 0x1230, &[0x1260, 0x1268, 0x1260, 0x1268]);
    pe.code(0x1250, &[1, 0, 1, 0]);
    returns(&mut pe, &[0x1260, 0x1268, 0x1270]);
    pe.code(0x1100, &[0x31, 0xc0]);
    near(&mut pe, 0x1102, 0x1212);
    (pe.build(), va(0x1212))
}

#[test]
fn a_map_through_an_index_table_is_united_with_none() {
    // The values of F1 are the ones before the byte table, and the zero of
    // F2 is a value of the jump itself.
    for indexed in [true, false] {
        let (data, site) = behind_an_index(indexed);
        let first = full(&data, &[site], false);
        assert!(
            matches!(first[0], CaseOutcome::OwnersDisagree { .. }),
            "{first:?}"
        );
        let (second, extensions) = extended(&data, &[site]);
        assert_eq!(extensions.accepted, 1);
        if indexed {
            assert_eq!(second, first);
        } else {
            let found = map(&second[0]);
            assert_eq!(found.evidence, CaseEvidence::United { gap: None });
            assert_eq!(found.bound, 4);
        }
    }
}

/// `F1`, with the shape of `fill`, runs `mov eax, [ebp+8]; cmp eax, 3; ja X;
/// movzx eax, byte [eax+U]; J` behind its own table. `F2`, only a prologue,
/// enters J with the values 0 to 3 of a region. Without `indexed`, `F1` runs
/// a `nop` in place of the `movzx`. Returns J.
fn behind_a_table_and_an_index(indexed: bool) -> (Vec<u8>, Va) {
    let mut pe = Pe::new();
    pe.export("F1", 0x1100);
    returns(&mut pe, &[0x1150]);
    fill(&mut pe, 0x1100, &[0x1150, 0x1158]);
    near(&mut pe, 0x1158, 0x1800);
    pe.code(0x1800, &[0x8b, 0x45, 0x08, 0x83, 0xf8, 0x03]);
    short(&mut pe, 0x1806, 0x77, 0x1870);
    if indexed {
        pe.code(0x1808, &[0x0f, 0xb6, 0x80]).pointer(0x180b, 0x1860);
    } else {
        pe.code(0x1808, &[0x0f, 0x1f, 0x80, 0, 0, 0, 0]);
    }
    table_jump(&mut pe, 0x180f, 0x85, 0x1840);
    table(&mut pe, 0x1840, &[0x1868, 0x186c, 0x1868, 0x186c]);
    pe.code(0x1860, &[1, 0, 1, 0]);
    returns(&mut pe, &[0x1868, 0x186c, 0x1870]);
    // push ebp / mov ebp, esp / mov eax, [ebp+8] / test eax, eax / jl X /
    // cmp eax, 3 / jg X / jmp J
    pe.code(0x1200, &[0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08, 0x85, 0xc0]);
    short(&mut pe, 0x1208, 0x7c, 0x1230);
    pe.code(0x120a, &[0x83, 0xf8, 0x03]);
    short(&mut pe, 0x120d, 0x7f, 0x1230);
    near(&mut pe, 0x120f, 0x180f);
    returns(&mut pe, &[0x1230]);
    (pe.build(), va(0x180f))
}

#[test]
fn the_same_numbers_of_two_selectors_are_not_the_same_values() {
    for indexed in [true, false] {
        let (data, site) = behind_a_table_and_an_index(indexed);
        let first = full(&data, &[site], false);
        assert!(refused_bound(&first[0]), "{first:?}");
        let (second, extensions) = extended(&data, &[site]);
        assert_eq!(extensions.accepted, 2);
        if indexed {
            assert_eq!(second, first);
        } else {
            let found = map(&second[0]);
            assert_eq!(found.evidence, CaseEvidence::Flow { start: va(0x1100) });
            assert_eq!((found.default, &found.region), (Some(va(0x1870)), &None));
            assert_eq!(
                found.starts,
                [0x1100, 0x1200].map(|start| values_of(start, 0, 3))
            );
        }
    }
}

#[test]
fn a_union_names_the_selector_at_the_jump() {
    let mut pe = Pe::new();
    pe.export("Region", 0x1100).export("Chain", 0x1200);
    // mov ecx, [ebx] / test ecx, ecx / jl Y / cmp ecx, 5 / jg Y / jmp J
    pe.code(0x1100, &[0x8b, 0x0b, 0x85, 0xc9]);
    short(&mut pe, 0x1104, 0x7c, 0x1130);
    pe.code(0x1106, &[0x83, 0xf9, 0x05]);
    short(&mut pe, 0x1109, 0x7f, 0x1130);
    near(&mut pe, 0x110b, 0x1407);
    // mov ecx, [ebx] / cmp cl, 3 / ja X / movzx ecx, cl / J
    near(&mut pe, 0x1200, 0x13fd);
    pe.code(0x13fd, &[0x8b, 0x0b, 0x80, 0xf9, 0x03]);
    short(&mut pe, 0x1402, 0x77, 0x1430);
    pe.code(0x1404, &[0x0f, 0xb6, 0xc9]);
    table_jump(&mut pe, 0x1407, 0x8d, 0x1440);
    table(&mut pe, 0x1440, &[0x1460; 6]);
    returns(&mut pe, &[0x1130, 0x1430, 0x1460]);
    // The nearest start has a chain on cl, which does not name the values of
    // the other.
    let text = printed(&pe.build(), &[va(0x1407)]);
    let line = "0x00401407 case on ecx (0..5), jump table 0x00401440\n";
    assert!(text.starts_with(line), "{text}");
}

#[test]
fn a_union_with_a_hole_shows_both_runs() {
    // F1 and F2 enter the jump with 4 and with 0, and each has one value.
    let mut pe = Pe::new();
    pe.export("F1", 0x1100).export("F2", 0x1180);
    for (start, value) in [(0x1100, 4), (0x1180, 0)] {
        pe.code(start, &[0xb8, value, 0, 0, 0]);
        near(&mut pe, start + 5, 0x1800);
    }
    table_jump(&mut pe, 0x1800, 0x85, 0x1840);
    table(&mut pe, 0x1840, &[0x1860, 0x1868, 0x1868, 0x1868, 0x1860]);
    returns(&mut pe, &[0x1860, 0x1868]);
    let data = pe.build();
    let slots = &map(&full(&data, &[va(0x1800)], true)[0]).slots.clone();
    let slots: Vec<(u32, u32)> = slots.iter().map(|slot| (slot.value, slot.entry)).collect();
    assert_eq!(slots, [(0, 0), (4, 4)]);
    assert_eq!(
        printed(&data, &[va(0x1800)]),
        "0x00401800 case on eax (0..0, 4..4), jump table 0x00401840\n\
         \x20   evidence: reached from 0x00401100 (4..4) and 0x00401180 (0..0), \
         not proven exclusive\n\
         \x20   bound from every path into the jump in the flow of each start\n\
         \x20   0, 4 -> 0x00401860\n"
    );
}

#[test]
fn a_map_of_a_region_shows_its_signed_values_and_where_others_go() {
    // mov eax, [ebx] / cmp eax, 0x20 / ja X / sub eax, 8 / jg Y, whose values
    // are -8 to 0, or test eax, eax / jl X / cmp eax, 2 / jg X, and at last a
    // test that never leaves, cmp eax, 0x40 / je Z.
    let shape = |upper: bool, third: bool| {
        let mut pe = Pe::new();
        pe.export("Exits", 0x1100).code(0x1100, &[0x8b, 0x03]);
        let mut at = 0x1102;
        let tests: [(&[u8], u8, u32); 2] = if upper {
            [
                (&[0x83, 0xf8, 0x20], 0x77, 0x1170),
                (&[0x83, 0xe8, 0x08], 0x7f, 0x1172),
            ]
        } else {
            [
                (&[0x85, 0xc0], 0x7c, 0x1170),
                (&[0x83, 0xf8, 0x02], 0x7f, 0x1170),
            ]
        };
        for (code, opcode, to) in tests {
            pe.code(at, code);
            at += code.len() as u32;
            short(&mut pe, at, opcode, to);
            at += 2;
        }
        if third {
            pe.code(at, &[0x83, 0xf8, 0x40]);
            short(&mut pe, at + 3, 0x74, 0x1174);
            at += 5;
        }
        table_jump(&mut pe, at, 0x85, 0x1150);
        let entries = if upper { 9 } else { 3 };
        let low = if upper { 0x1130 } else { 0x1150 };
        table(&mut pe, low, &vec![0x1160; entries]);
        returns(&mut pe, &[0x1160, 0x1170, 0x1172, 0x1174]);
        printed(&pe.build(), &[va(at)])
    };
    assert_eq!(
        shape(false, false),
        "0x0040110b case on eax (0..2), jump table 0x00401150\n\
         \x20   bound from every path into the jump in the flow of 0x00401100\n\
         \x20   0, 1, 2 -> 0x00401160\n\
         \x20   other values -> 0x00401170\n"
    );
    assert_eq!(
        shape(true, false),
        "0x0040110c case on eax (-8..0), jump table 0x00401130\n\
         \x20   bound from every path into the jump in the flow of 0x00401100\n\
         \x20   -8, -7, -6, -5, -4, -3, -2, -1, 0 -> 0x00401160\n\
         \x20   other values -> 0x00401170 or 0x00401172\n"
    );
    assert_eq!(
        shape(true, true),
        "0x00401111 case on eax (-8..0), jump table 0x00401130\n\
         \x20   bound from every path into the jump in the flow of 0x00401100\n\
         \x20   -8, -7, -6, -5, -4, -3, -2, -1, 0 -> 0x00401160\n\
         \x20   other values -> 0x00401170 or 0x00401172 or elsewhere\n"
    );
}

/// `F1` at 0x1100, exported. `test edx, edx; jne W; mov eax, [ebx];`
/// `test eax, eax; jl X; cmp eax, 2; jg X; J: jmp [eax*4+T]`, where W is `other`, and
/// `Callee` at 0x1180. With `second`, `F2` at 0x10c0 is `test edx, edx; je J;
/// jmp ecx`.
fn beside_a_region(other: &[u8], second: bool) -> (Vec<u8>, Va) {
    let mut pe = Pe::new();
    pe.export("F1", 0x1100).code(0x1100, &[0x85, 0xd2]);
    short(&mut pe, 0x1102, 0x75, 0x1130);
    pe.code(0x1104, &[0x8b, 0x03, 0x85, 0xc0]);
    short(&mut pe, 0x1108, 0x7c, 0x1170);
    pe.code(0x110a, &[0x83, 0xf8, 0x02]);
    short(&mut pe, 0x110d, 0x7f, 0x1170);
    table_jump(&mut pe, 0x110f, 0x85, 0x1150);
    pe.code(0x1130, other);
    table(&mut pe, 0x1150, &[0x1160; 3]);
    returns(&mut pe, &[0x1160, 0x1170]);
    pe.export("@Unit@Callee$qqrv", 0x1180).code(0x1180, &[0xc3]);
    if second {
        pe.export("F2", 0x10c0).code(0x10c0, &[0x85, 0xd2]);
        short(&mut pe, 0x10c2, 0x74, 0x110f);
        pe.code(0x10c4, &[0xff, 0xe1]);
    }
    (pe.build(), va(0x110f))
}

#[test]
fn the_line_of_the_paths_needs_a_proof_over_every_path_of_the_flow() {
    let line = "bound from every path into the jump";
    let map = |evidence: &str| {
        format!(
            "0x0040110f case on eax (0..2), jump table 0x00401150\n\
             {evidence}\
             \x20   bound from every path into the jump in the flow of 0x00401100\n\
             \x20   0, 1, 2 -> 0x00401160\n\
             \x20   other values -> 0x00401170\n"
        )
    };
    let (data, site) = beside_a_region(&[0xc3], false);
    assert_eq!(printed(&data, &[site]), map(""));
    // The paths of F2 are not all known, and the line is only of F1.
    let (data, site) = beside_a_region(&[0xc3], true);
    let weak = "    evidence: reached from 0x00401100, not proven exclusive \
                (the weak flow of 0x004010c0 holds it)\n";
    assert_eq!(printed(&data, &[site]), map(weak));
    // jmp Callee. A flow has it when it is proven too, and the map says so.
    let (data, site) = beside_a_region(&[0xe9, 0x4b, 0, 0, 0], false);
    let other = "    evidence: the flow of 0x00401100 does not follow the other function that it \
                 jumps to, which may reach the jump with other values\n";
    assert_eq!(printed(&data, &[site]), map(other));
    // What else a flow does not follow leaves it without the proof.
    let refusing: [&[u8]; 6] = [
        // jmp 0x23:J, and jmp 0x23:0x401400, which is not explored.
        &[0xea, 0x0f, 0x11, 0x40, 0x00, 0x23, 0x00],
        &[0xea, 0x00, 0x14, 0x40, 0x00, 0x23, 0x00],
        // push J / ret
        &[0x68, 0x0f, 0x11, 0x40, 0x00, 0xc3],
        // into / ret
        &[0xce, 0xc3],
        // push eax / push fs:[0] / mov fs:[0], esp / ret, a frame by hand
        &[
            0x50, 0x64, 0xff, 0x35, 0, 0, 0, 0, 0x64, 0x89, 0x25, 0, 0, 0, 0, 0xc3,
        ],
        // je +6 / jmp [0x401500] / jmp 0x23:0x401400
        &[
            0x74, 0x06, 0xff, 0x25, 0x00, 0x15, 0x40, 0x00, 0xea, 0x00, 0x14, 0x40, 0x00, 0x23,
            0x00,
        ],
    ];
    for other in refusing {
        let (data, site) = beside_a_region(other, false);
        let first = full(&data, &[site], false);
        assert!(refused_bound(&first[0]), "{other:x?} {first:?}");
        assert_eq!(full(&data, &[site], true), first, "{other:x?}");
        assert!(!printed(&data, &[site]).contains(line), "{other:x?}");
    }
}

#[test]
fn an_address_inside_an_instruction_leaves_a_table_from_two_tests_without_a_map() {
    // push J-1 / ret, call J-1 / ret, and mov ecx, J-1 / call ecx / ret. J-1
    // is inside the last branch before the jump, and the code that starts
    // there is not in the flow.
    let shapes: [&[u8]; 3] = [
        &[0x68, 0x0e, 0x11, 0x40, 0x00, 0xc3],
        &[0xe8, 0xd9, 0xff, 0xff, 0xff, 0xc3],
        &[0xb9, 0x0e, 0x11, 0x40, 0x00, 0xff, 0xd1, 0xc3],
    ];
    for other in shapes {
        let (data, site) = beside_a_region(other, false);
        assert_eq!(
            printed(&data, &[site]),
            "40110f: jump table refused: a bound check exists, but it is not proven to bound \
             the selector at the jump\n\
             \x20   evidence: flow is partial (path left open at JumpTableAmbiguousBound), \
             from the flow of 0x00401100\n",
            "{other:x?}"
        );
        let first = full(&data, &[site], false);
        assert_eq!(full(&data, &[site], true), first, "{other:x?}");
    }
}

#[test]
fn a_table_that_ends_before_its_mask_is_read_only_that_far() {
    // mov eax, [ebx] / cmp eax, 5 / ja X / and eax, 7 / je X /
    // jmp [eax*4+T-4], and the five entries end where text begins. No
    // relocation says where a table ends.
    let mut pe = Pe::new();
    let address = |rva: u32| (BASE as u32 + rva).to_le_bytes();
    pe.export("Five", 0x1000);
    pe.code(0x1000, &[0x8b, 0x03, 0x83, 0xf8, 0x05, 0x77, 0x29]);
    pe.code(0x1007, &[0x83, 0xe0, 0x07, 0x74, 0x24, 0xff, 0x24, 0x85]);
    pe.code(0x100f, &address(0x1040 - 4));
    pe.code(0x1030, &[0xc3, 0xc3]);
    for entry in 0..5 {
        pe.code(0x1040 + 4 * entry, &address(0x1031));
    }
    pe.code(0x1054, b"no table here");
    let data = pe.build();
    assert_eq!(
        printed(&data, &[va(0x100c)]),
        "0x0040100c case on eax (1..5), jump table 0x00401040\n\
         \x20   bound from every path into the jump in the flow of 0x00401000\n\
         \x20   1, 2, 3, 4, 5 -> 0x00401031\n\
         \x20   other values -> 0x00401030\n"
    );
}
