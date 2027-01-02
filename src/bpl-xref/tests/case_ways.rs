#![forbid(unsafe_code)]
//! What a map of `case` says of the ways into the code between the tests and
//! the jump, over generated images. The names are synthetic.

use bpl_xref::analysis::Analysis;
use bpl_xref::callers::WayKind;
use bpl_xref::case::{CaseOptions, CaseOutcome, SUPPOSED, Ways, run_case_with};
use bpl_xref::cfg::{CfgLimits, CfgResource};
use bpl_xref::locate::Exhaustion;
use bpl_xref::program::{ProgramSet, Supposition};
use bpl_xref::{Budget, Limits, PeView, Va};

#[path = "support/locate_images.rs"]
mod locate_images;
use locate_images::*;

/// The switch, whose jump is at `G + JUMP`, and its table.
const G: u32 = 0x1200;
const TABLE: u32 = G + 0x40;
const JUMP: u32 = 12;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Bound {
    /// `mov eax, [esp + 4]; nop; cmp eax, 3; ja X; jmp [eax*4 + table]`.
    Chain,
    /// `mov eax, [esp + 4]; cmp eax, 3; jg X; test eax, eax; jl X; jmp ...`.
    Paths,
}

fn switch(bound: Bound) -> Pe {
    let mut pe = Pe::new();
    pe.export("@Unit@Switch$qqrv", G);
    let end = 0x30_u8;
    let tests: Vec<u8> = match bound {
        Bound::Chain => vec![0x0f, 0x1f, 0, 0x83, 0xf8, 3, 0x77, end - 12],
        Bound::Paths => {
            vec![0x83, 0xf8, 3, 0x7f, end - 9, 0x85, 0xc0, 0x7c, end - 13]
        }
    };
    let jump = G + jump_of(bound);
    pe.code(G, &[0x8b, 0x44, 0x24, 4]).code(G + 4, &tests);
    pe.code(jump, &[0xff, 0x24, 0x85]).pointer(jump + 3, TABLE);
    pe.code(G + u32::from(end), &[0xc3]);
    for entry in 0..4 {
        pe.pointer(TABLE + 4 * entry, G + u32::from(end));
    }
    pe
}

fn jump_of(bound: Bound) -> u32 {
    JUMP + u32::from(bound == Bound::Paths)
}

/// Where the code that may bring another value begins, and its last byte.
fn stretch(bound: Bound) -> String {
    let first = match bound {
        // Past the first byte of the comparison.
        Bound::Chain => G + 8,
        Bound::Paths => G + 5,
    };
    let last = G + jump_of(bound) + 6;
    format!(
        "0x{:08x}..0x{:08x}",
        BASE as u32 + first,
        BASE as u32 + last
    )
}

struct Answer {
    text: String,
    outcome: CaseOutcome,
    unsearched: u64,
    work: u64,
}

fn asked(data: &[u8], bound: Bound, accepted: ProgramSet, work: Option<u64>) -> Option<Answer> {
    asked_at(data, G + jump_of(bound), accepted, work)
}

fn asked_at(data: &[u8], jump: u32, accepted: ProgramSet, work: Option<u64>) -> Option<Answer> {
    let mut limits = Limits::default();
    limits.work = work.unwrap_or(limits.work);
    let mut budget = Budget::new(limits);
    let view = PeView::parse(data, &mut budget).ok()?;
    let mut analysis = Analysis::new(&view, &mut budget);
    let site = Va(BASE + u64::from(jump));
    let options = CaseOptions {
        accepted,
        ..CaseOptions::default()
    };
    let mut out = Vec::new();
    let sites = [("site".to_owned(), site)];
    let report = run_case_with(&mut out, &mut analysis, &sites, options).ok()?;
    let outcome = report.outcomes().next().unwrap().clone();
    Some(Answer {
        text: String::from_utf8(out).unwrap(),
        outcome,
        unsearched: report.unsearched,
        work: analysis.budget().used().work,
    })
}

fn answer(pe: &Pe, bound: Bound) -> Answer {
    asked(&pe.build(), bound, ProgramSet::ALL, None).unwrap()
}

fn assumes(answer: &Answer) -> Option<&str> {
    let (_, rest) = answer.text.split_once("; for the program this assumes ")?;
    rest.split_once(" (").map(|(names, _)| names)
}

const BOTH: [Bound; 2] = [Bound::Chain, Bound::Paths];

#[test]
fn a_map_says_what_the_flow_proves_and_what_is_assumed() {
    for bound in BOTH {
        let answer = answer(&switch(bound), bound);
        let line = format!(
            "    no other value comes by the paths of the flow of 0x{:08x}; for the program \
             this assumes known-addresses (nothing else goes into {})\n",
            BASE as u32 + G,
            stretch(bound)
        );
        assert!(answer.text.contains(&line), "{}", answer.text);
        assert!(!answer.text.contains("evidence:"), "{}", answer.text);
    }
}

/// `mov eax, [esp + 4]; cmp eax, 3; jle part; X: ret`, padding, and the part,
/// `test eax, eax; jl X; jmp [eax*4 + table]`. More padding than is looked
/// through adds a name to what the map assumes and takes nothing from it.
#[test]
fn too_much_padding_before_a_part_only_adds_what_is_assumed() {
    let map = |padding: u32| {
        let (table, exit) = (G + 0x80, G + 13);
        let part = exit + 1 + padding;
        let mut pe = Pe::new();
        pe.export("@Unit@Switch$qqrv", G);
        pe.code(G, &[0x8b, 0x44, 0x24, 4, 0x83, 0xf8, 3, 0x0f, 0x8e]);
        pe.code(G + 9, &(part - exit).to_le_bytes())
            .code(exit, &[0xc3]);
        pe.code(exit + 1, &vec![0x90; padding as usize]);
        let back = exit.wrapping_sub(part + 4) as u8;
        pe.code(part, &[0x85, 0xc0, 0x7c, back, 0xff, 0x24, 0x85])
            .pointer(part + 7, table);
        for entry in 0..4 {
            pe.pointer(table + 4 * entry, exit);
        }
        let mut budget = Budget::default();
        let data = pe.build();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        let mut out = Vec::new();
        let site = [("site".to_owned(), Va(BASE + u64::from(part + 4)))];
        run_case_with(&mut out, &mut analysis, &site, CaseOptions::default()).unwrap();
        String::from_utf8(out).unwrap()
    };
    for (padding, names) in [
        (0, "known-addresses"),
        (64, "known-addresses"),
        (65, "known-addresses, indexed-owners"),
    ] {
        let text = map(padding);
        assert!(
            text.contains(&format!(" assumes {names} (")),
            "{padding} {text}"
        );
        assert!(text.contains("\n    0, 1, 2, 3 -> 0x0040120d\n"), "{text}");
        assert!(!text.contains("evidence:"), "{text}");
    }
}

/// `jmp` to between the tests and the jump, in an exported function that comes
/// after, which its flow leaves by it.
fn jumps_in(pe: &mut Pe, bound: Bound, named: bool) -> u32 {
    let at = G + 0x100;
    let to = G + jump_of(bound);
    pe.code(at, &[0xe9])
        .code(at + 1, &to.wrapping_sub(at + 5).to_le_bytes());
    if named {
        pe.export("@Unit@Other$qqrv", at);
    }
    at
}

#[test]
fn a_way_in_that_the_image_shows_takes_the_bound_of_the_paths_away() {
    let pointed = |bound| {
        let mut pe = switch(bound);
        let to = BASE as u32 + G + jump_of(bound);
        pe.data[0x10..0x14].copy_from_slice(&to.to_le_bytes());
        pe.relocations.push(0x4010);
        (
            pe,
            WayKind::Pointed,
            format!("0x00404010 holds the address 0x{to:08x}"),
        )
    };
    let jumped = |bound| {
        let mut pe = switch(bound);
        let from = BASE as u32 + jumps_in(&mut pe, bound, true);
        let to = BASE as u32 + G + jump_of(bound);
        let text = format!("the jump at 0x{from:08x} goes to 0x{to:08x}");
        (pe, WayKind::Jumped, text)
    };
    for bound in BOTH {
        for (pe, kind, text) in [pointed(bound), jumped(bound)] {
            let answer = answer(&pe, bound);
            assert!(answer.text.contains(&text), "{}", answer.text);
            assert_eq!(assumes(&answer), None);
            let ways = match (&answer.outcome, bound) {
                (CaseOutcome::Map(map), Bound::Chain) => {
                    assert!(answer.text.contains(&format!("    evidence: {text}")));
                    &map.ways
                }
                (CaseOutcome::Entered { ways, .. }, Bound::Paths) => {
                    assert!(answer.text.starts_with("site: jump table refused: "));
                    ways
                }
                other => panic!("{other:?}"),
            };
            assert!(matches!(ways, Ways::Shown(way) if way.kind == kind));
        }
    }
}

/// The index of the code has no start for these names.
#[test]
fn an_export_is_a_way_in_whatever_its_name_is() {
    for bound in BOTH {
        let to = G + jump_of(bound);
        let mut nameless = switch(bound).export("Zebra", to).build();
        let header = HEADERS + TEXT_RAW + (EXPORT_RVA - DATA_RVA) as usize;
        put32(&mut nameless, header + 24, 1);
        let other = |name| switch(bound).export(name, to).build();
        for data in [nameless, other("Plain"), other("@Unit@Data")] {
            let answer = asked(&data, bound, ProgramSet::ALL, None).unwrap();
            let ways = match &answer.outcome {
                CaseOutcome::Map(map) if bound == Bound::Chain => &map.ways,
                CaseOutcome::Entered { ways, .. } if bound == Bound::Paths => ways,
                other => panic!("{other:?}"),
            };
            assert!(matches!(ways, Ways::Shown(way) if way.kind == WayKind::Named));
        }
    }
}

/// `jmp [eax*4 + table]` of another function, when the table leads back to the
/// second test.
#[test]
fn another_reader_of_a_table_that_leads_into_the_stretch_is_assumed_not_to_jump() {
    for (entry, names) in [
        (G + 0x30, "known-addresses"),
        (G + 9, "known-addresses, indexed-owners"),
    ] {
        let mut pe = switch(Bound::Paths);
        pe.code(TABLE + 12, &(BASE as u32 + entry).to_le_bytes());
        assert_eq!(assumes(&answer(&pe, Bound::Paths)), Some("known-addresses"));
        let at = G + 0x100;
        pe.code(at, &[0xff, 0x24, 0x85]).pointer(at + 3, TABLE);
        pe.export("@Unit@Other$qqrv", at);
        assert_eq!(assumes(&answer(&pe, Bound::Paths)), Some(names));
    }
}

/// The table is before the code, and its first address is a `jmp` to the last
/// one of the switch when it is read as code.
#[test]
fn a_jump_in_the_bytes_of_the_table_is_assumed_not_to_run() {
    for bound in BOTH {
        let mut pe = switch(bound);
        let (table, jump) = (G - 0x10, G + jump_of(bound));
        let first = (jump - table - 2) << 8 | 0xeb;
        pe.code(jump + 3, &(BASE as u32 + table).to_le_bytes());
        pe.code(first, &[0xc3]);
        for (at, entry) in [first, G + 0x30, G + 0x30, G + 0x30]
            .into_iter()
            .enumerate()
        {
            pe.pointer(table + 4 * at as u32, entry);
        }
        assert_eq!(
            assumes(&answer(&pe, bound)),
            Some("known-addresses, indexed-owners")
        );
    }
}

/// `mov eax, [esp + 4]; cmp eax, 3; jle part; ret 9090h` and the part, `test eax,
/// eax; jl exit; jmp [eax*4 + table]`. Who goes to the `nop` that the `ret` has
/// runs into the part.
#[test]
fn a_jump_into_the_instruction_that_guards_a_part_is_a_way_in() {
    let (exit, part, table) = (G + 9, G + 12, G + 0x40);
    // From the second byte of the `jle` the bytes are `add eax, edx` and two `nop`.
    for (inside, enters) in [(u32::MAX, true), (0, false), (1, true), (2, true)] {
        let mut pe = Pe::new();
        pe.export("@Unit@Switch$qqrv", G);
        pe.code(G, &[0x8b, 0x44, 0x24, 4, 0x83, 0xf8, 3, 0x7e, 3]);
        pe.code(exit, &[0xc2, 0x90, 0x90]);
        pe.code(part, &[0x85, 0xc0, 0x7c, 0xf9, 0xff, 0x24, 0x85])
            .pointer(part + 7, table);
        for entry in 0..4 {
            pe.pointer(table + 4 * entry, exit);
        }
        let at = G + 0x100;
        let distance = exit.wrapping_add(inside).wrapping_sub(at + 5);
        pe.code(at, &[&[0xe9][..], &distance.to_le_bytes()].concat());
        pe.export("@Unit@Other$qqrv", at);
        let answer = asked_at(&pe.build(), part + 4, ProgramSet::ALL, None).unwrap();
        let shown = matches!(
            &answer.outcome,
            CaseOutcome::Entered { ways: Ways::Shown(way), .. } if way.kind == WayKind::Jumped
        );
        assert_eq!(shown, enters, "{}", answer.text);
        assert_eq!(assumes(&answer), (!enters).then_some("known-addresses"));
    }
}

/// `mov eax, [esp + 4]; cmp eax, 3; ja exit; jmp [eax*4 + table]; ret` at the end
/// of a section, and `jmp` in the next one.
#[test]
fn a_short_jump_from_another_section_is_a_way_in() {
    let (start, exit, table) = (0x2fe0, 0x2ff0, G);
    let jump = start + 9;
    for (target, shown) in [(jump, true), (start, false)] {
        let mut pe = Pe::new();
        pe.export("@Unit@Switch$qqrv", start);
        pe.code(start, &[0x8b, 0x44, 0x24, 4, 0x83, 0xf8, 3, 0x77, 7]);
        pe.code(jump, &[0xff, 0x24, 0x85])
            .pointer(jump + 3, table)
            .code(exit, &[0xc3]);
        for entry in 0..4 {
            pe.pointer(table + 4 * entry, exit);
        }
        pe.export("@Unit@Other$qqrv", 0x3000);
        let mut next = vec![0xcc; 0x200];
        next[..2].copy_from_slice(&[0xeb, target.wrapping_sub(0x3002) as u8]);
        let data = with_section(pe.build(), 0x3000, &next, 0x1000, CODE);
        let answer = asked_at(&data, jump, ProgramSet::ALL, None).unwrap();
        let CaseOutcome::Map(map) = &answer.outcome else {
            panic!("{}", answer.text);
        };
        let found = matches!(&map.ways, Ways::Shown(way) if way.kind == WayKind::Jumped);
        assert_eq!(found, shown, "{}", answer.text);
    }
}

/// Two functions with a test each, `cmp eax, 3` and `cmp eax, 1`, that go to one
/// `jmp [eax*4 + table]`.
fn shared() -> (Pe, u32) {
    let (other, jump, table) = (G + 0x20, G + 0x40, G + 0x60);
    let mut pe = Pe::new();
    for (name, at, last) in [("First", G, 3), ("Second", other, 1)] {
        pe.export(&format!("@Unit@{name}$qqrv"), at);
        // `mov eax, [esp + 4]; cmp eax, last; ja exit; jmp`.
        pe.code(at, &[0x8b, 0x44, 0x24, 4, 0x83, 0xf8, last]);
        pe.code(at + 7, &near(&[0x0f, 0x87], at + 7, jump + 7));
        pe.code(at + 13, &near(&[0xe9], at + 13, jump));
    }
    pe.export("@Unit@Guard$qqrv", jump - 1)
        .code(jump - 1, &[0xc3]);
    pe.code(jump, &[0xff, 0x24, 0x85])
        .pointer(jump + 3, table)
        .code(jump + 7, &[0xc3]);
    for entry in 0..4 {
        pe.pointer(table + 4 * entry, jump + 7);
    }
    (pe, jump)
}

/// A long function calls the stretch at its end, and a quota for each flow cuts it
/// short. No map is then told as if only names were missing, and one of several
/// starts neither, where the jump of each start is a way in for the other.
#[test]
fn a_call_in_a_flow_that_a_quota_cut_short_is_not_only_assumed_away() {
    let one = BOTH.map(|bound| (switch(bound), G + jump_of(bound)));
    let (pe, jump) = shared();
    let alone = asked_at(&pe.build(), jump, ProgramSet::ALL, None).unwrap();
    let CaseOutcome::Map(map) = &alone.outcome else {
        panic!("{}", alone.text);
    };
    assert_eq!(map.starts.len(), 2);
    assert_eq!(assumes(&alone), Some("known-addresses"));
    for (mut pe, jump) in one.into_iter().chain([(pe, jump)]) {
        let (at, len) = (0x1400, 0x200);
        pe.code(at, &vec![0x90; len as usize]);
        let distance = jump.wrapping_sub(at + len + 5);
        pe.code(
            at + len,
            &[&[0xe8][..], &distance.to_le_bytes(), &[0xc3]].concat(),
        );
        pe.export("@Unit@Long$qqrv", at);
        let data = pe.build();
        let mut told = 0;
        for flow_work in (0..20_000).step_by(100) {
            let mut budget = Budget::default();
            let view = PeView::parse(&data, &mut budget).unwrap();
            let mut limits = CfgLimits::for_budget(&budget, u64::from(view.image_size()));
            limits.flow_work = flow_work;
            let mut analysis = Analysis::with_session_limits(&view, &mut budget, limits);
            let site = Va(BASE + u64::from(jump));
            let sites = [("site".to_owned(), site)];
            let options = CaseOptions::default();
            let report = run_case_with(&mut Vec::new(), &mut analysis, &sites, options).unwrap();
            if let Some(CaseOutcome::Map(map)) = report.outcomes().next() {
                assert!(!matches!(map.ways, Ways::Supposed { .. }), "{flow_work}");
                if matches!(map.ways, Ways::NotSearched { .. }) {
                    assert_eq!(report.unsearched, 1);
                    told += 1;
                }
            }
        }
        assert!(told > 10, "{told}");
    }
}

/// The search reads the flow of the map again. When the work of the session ends then, that
/// is the quota that the answer names.
#[test]
fn the_quota_that_ends_while_a_flow_is_read_again_is_the_one_told() {
    for bound in BOTH {
        let data = switch(bound).build();
        let mut told = 0;
        for session_work in (0..12_000).step_by(20) {
            let mut budget = Budget::default();
            let view = PeView::parse(&data, &mut budget).unwrap();
            let mut limits = CfgLimits::for_budget(&budget, u64::from(view.image_size()));
            // The flow does not stay in the cache.
            limits.cache_live_bytes = 5_000;
            limits.session_work = session_work;
            let mut analysis = Analysis::with_session_limits(&view, &mut budget, limits);
            let sites = [("site".to_owned(), Va(BASE + u64::from(G + jump_of(bound))))];
            let options = CaseOptions::default();
            let report = run_case_with(&mut Vec::new(), &mut analysis, &sites, options).unwrap();
            if let Some(CaseOutcome::Map(map)) = report.outcomes().next()
                && let Ways::NotSearched { cause, .. } = map.ways
            {
                assert_eq!(cause, Exhaustion::Cfg(CfgResource::SessionWork));
                told += 1;
            }
        }
        assert!(told > 10, "{told}");
    }
}

/// The flow of a map that is not exact is read again only when the bytes of a branch from out
/// of its code go there. When a quota ends then, the map says so.
#[test]
fn a_map_of_a_partial_flow_is_searched_only_for_a_branch_into_its_code() {
    let from = G + 0x400;
    // `inner` are the last bytes of `mov edx, imm32` before the jump.
    let image = |inner: &[u8], outside: bool| {
        let mut pe = Pe::new();
        pe.export("@Unit@Switch$qqrv", G);
        // `mov eax, [esp + 4]; cmp eax, 3; ja exit; mov edx, imm32`.
        pe.code(
            G,
            &[0x8b, 0x44, 0x24, 4, 0x83, 0xf8, 3, 0x77, 0x30 - 9, 0xba],
        );
        pe.code(G + 10, inner);
        pe.code(G + 14, &[0xff, 0x24, 0x85]).pointer(G + 17, TABLE);
        // `jmp ecx`
        pe.code(G + 0x30, &[0xff, 0xe1]);
        for entry in 0..4 {
            pe.pointer(TABLE + 4 * entry, G + 0x30);
        }
        if outside {
            pe.code(from, &near(&[0xe9], from, G + 14));
        }
        pe.build()
    };
    let ask = |data: &[u8], session_work: Option<u64>| {
        let mut budget = Budget::default();
        let view = PeView::parse(data, &mut budget).unwrap();
        let mut limits = CfgLimits::for_budget(&budget, u64::from(view.image_size()));
        // The flow does not stay in the cache.
        limits.cache_live_bytes = 5_000;
        limits.session_work = session_work.unwrap_or(limits.session_work);
        let mut analysis = Analysis::with_session_limits(&view, &mut budget, limits);
        let sites = [("site".to_owned(), Va(BASE + u64::from(G + 14)))];
        let options = CaseOptions::default();
        let report = run_case_with(&mut Vec::new(), &mut analysis, &sites, options).unwrap();
        let ways = match report.outcomes().next() {
            Some(CaseOutcome::Map(map)) => Some(map.ways.clone()),
            _ => None,
        };
        assert_eq!(
            report.unsearched,
            u64::from(matches!(ways, Some(Ways::NotSearched { .. })))
        );
        (ways, analysis.session_stats().unwrap().0.construction_work)
    };
    let none = ask(&image(&[0; 4], false), None);
    assert!(matches!(none.0, Some(Ways::Unproven)), "{:?}", none.0);
    // `jmp` to the next byte.
    assert_eq!(ask(&image(&[0xeb, 0, 0, 0], false), None), none);
    let data = image(&[0; 4], true);
    let whole = ask(&data, None);
    assert_eq!(whole.0, none.0);
    assert!(whole.1 > none.1);
    let mut told = 0;
    for session_work in (0..12_000).step_by(20) {
        if let Some(Ways::NotSearched { cause, .. }) = ask(&data, Some(session_work)).0 {
            assert_eq!(cause, Exhaustion::Cfg(CfgResource::SessionWork));
            told += 1;
        }
    }
    assert!(told > 10, "{told}");
}

/// A damaged table may have a name there.
#[test]
fn a_damaged_table_of_exports_adds_what_is_assumed() {
    for bound in BOTH {
        let mut data = switch(bound).export("Zebra", G).build();
        // The name of the second one of two.
        let names = HEADERS + TEXT_RAW + (EXPORT_RVA - DATA_RVA) as usize + 0x48;
        put32(&mut data, names + 4, 0x7fff_0000);
        let answer = asked(&data, bound, ProgramSet::ALL, None).unwrap();
        assert_eq!(assumes(&answer), Some("known-addresses, indexed-owners"));
    }
}

/// Code that enters above the tests brings a value that they see.
#[test]
fn a_way_in_above_the_tests_changes_nothing() {
    for bound in BOTH {
        let mut pe = switch(bound);
        pe.data[0x10..0x14].copy_from_slice(&(BASE as u32 + G + 4).to_le_bytes());
        pe.relocations.push(0x4010);
        assert_eq!(assumes(&answer(&pe, bound)), Some("known-addresses"));
    }
}

#[test]
fn bytes_that_may_be_a_jump_are_assumed_to_be_none() {
    for bound in BOTH {
        let mut pe = switch(bound);
        jumps_in(&mut pe, bound, false);
        let answer = answer(&pe, bound);
        assert_eq!(assumes(&answer), Some("known-addresses, indexed-owners"));
    }
}

/// `mov edx, imm32` between the tests and the jump, or past the jump, with the bytes
/// of a `jmp` into the first one. Who runs those between them went in there before,
/// and the search looks for that. A quota gives no map that assumes less.
#[test]
fn bytes_of_the_stretch_itself_add_nothing_to_what_is_assumed() {
    let exit = G + 0x30;
    for bound in BOTH {
        let tests: &[u8] = match bound {
            Bound::Chain => &[],
            // `test eax, eax; jl exit`.
            Bound::Paths => &[0x85, 0xc0, 0x7c, 0x30 - 18],
        };
        let (over, jump) = match bound {
            Bound::Chain => (0x77, G + 14),
            Bound::Paths => (0x7f, G + 18),
        };
        for (within, past) in [(false, false), (true, false), (false, true), (true, true)] {
            let mut pe = Pe::new();
            pe.export("@Unit@Switch$qqrv", G);
            // `mov eax, [esp + 4]; cmp eax, 3; ja exit`, or `jg`.
            pe.code(G, &[0x8b, 0x44, 0x24, 4, 0x83, 0xf8, 3, over, 0x30 - 9]);
            let mov = |jumps: bool, distance: u8| match jumps {
                true => [0xba, 0xeb, distance, 0, 0],
                false => [0xba, 0, 0, 0, 0],
            };
            // Both go to `G + 12`.
            pe.code(G + 9, &mov(within, 0)).code(G + 14, tests);
            pe.code(jump, &[0xff, 0x24, 0x85]).pointer(jump + 3, TABLE);
            pe.code(exit, &mov(past, 12_u8.wrapping_sub(0x33)));
            pe.code(exit + 5, &[0xc3]);
            for entry in 0..4 {
                pe.pointer(TABLE + 4 * entry, exit);
            }
            let data = pe.build();
            let ask = |work| asked_at(&data, jump, ProgramSet::ALL, work);
            let whole = ask(None).unwrap();
            let names = match past {
                true => "known-addresses, indexed-owners",
                false => "known-addresses",
            };
            assert_eq!(assumes(&whole), Some(names), "{bound:?} {}", whole.text);
            for step in 0..200 {
                if let Some(answer) = ask(Some(whole.work * step / 200)) {
                    assert!(assumes(&answer).is_none_or(|told| told == names));
                }
            }
        }
    }
}

/// The same for the bytes that one start of the map has before the jump that both
/// share.
#[test]
fn bytes_of_the_stretch_of_another_start_add_nothing_either() {
    for start in [G, G + 0x20] {
        let (mut pe, jump) = shared();
        // `mov edx, imm32; jmp`, with the bytes of a `jmp` into the shared one.
        let at = start + 13;
        let distance = (jump + 1 - (at + 3)) as u8;
        pe.code(at, &[0xba, 0xeb, distance, 0, 0]);
        pe.code(at + 5, &near(&[0xe9], at + 5, jump));
        let answer = asked_at(&pe.build(), jump, ProgramSet::ALL, None).unwrap();
        let CaseOutcome::Map(map) = &answer.outcome else {
            panic!("{}", answer.text);
        };
        assert_eq!(map.starts.len(), 2);
        assert_eq!(assumes(&answer), Some("known-addresses"), "{}", answer.text);
    }
}

#[test]
fn a_name_that_is_not_accepted_takes_the_bound_of_the_paths_away() {
    let known = ProgramSet::of(Supposition::KnownAddresses);
    let owners = ProgramSet::of(Supposition::IndexedOwners);
    for bound in BOTH {
        let sure = switch(bound).build();
        let mut doubted = switch(bound);
        jumps_in(&mut doubted, bound, false);
        let doubted = doubted.build();
        for (data, left, name) in [
            (&sure, known, Some("known-addresses")),
            (&sure, owners, None),
            (&sure, SUPPOSED, Some("known-addresses")),
            (&doubted, known, Some("known-addresses")),
            (&doubted, owners, Some("indexed-owners")),
            (&doubted, SUPPOSED, Some("known-addresses, indexed-owners")),
        ] {
            let answer = asked(data, bound, ProgramSet::ALL.without(left), None).unwrap();
            let line = match (name, bound) {
                (None, _) => "; for the program this assumes known-addresses (".to_owned(),
                (Some(name), Bound::Chain) => format!("    evidence: without {name} code may "),
                (Some(name), Bound::Paths) => format!(" assumes {name} in the program\n"),
            };
            assert!(answer.text.contains(&line), "{line}: {}", answer.text);
            let refused = matches!(answer.outcome, CaseOutcome::Entered { .. });
            assert_eq!(refused, name.is_some() && bound == Bound::Paths);
        }
    }
}

/// The search is the last work. A budget that does not reach it leaves the map,
/// which then says so, and is never read as one without a way in.
#[test]
fn a_quota_before_the_search_is_told_in_the_map() {
    for bound in BOTH {
        let mut pe = switch(bound);
        jumps_in(&mut pe, bound, true);
        let data = pe.build();
        let whole = asked(&data, bound, ProgramSet::ALL, None).unwrap();
        let mut told = 0;
        for step in 0..=300 {
            let work = whole.work * step / 300;
            let Some(answer) = asked(&data, bound, ProgramSet::ALL, Some(work)) else {
                continue;
            };
            assert_eq!(assumes(&answer), None);
            match &answer.outcome {
                CaseOutcome::Map(map) => match map.ways {
                    Ways::NotSearched { .. } => {
                        told += 1;
                        assert_eq!(answer.unsearched, 1);
                        assert!(answer.text.contains("ended before the image was searched"));
                        assert!(answer.text.contains(" -> 0x"), "{}", answer.text);
                    }
                    // A map read from the bytes.
                    Ways::Unproven => assert!(answer.text.contains("evidence: unanchored")),
                    _ => assert_eq!(answer.text, whole.text),
                },
                CaseOutcome::Entered { .. } => assert_eq!(answer.text, whole.text),
                outcome => assert!(
                    matches!(outcome, CaseOutcome::NotAnalyzed(_)),
                    "{outcome:?}"
                ),
            }
        }
        assert!(told > 10, "{told}");
    }
}

fn near(opcode: &[u8], at: u32, target: u32) -> Vec<u8> {
    let end = at + opcode.len() as u32 + 4;
    [opcode, &target.wrapping_sub(end).to_le_bytes()].concat()
}

/// `mov eax, [esp + 4]; cmp eax, 3; ja exit; jmp`, and parts of `inc ecx; jmp`
/// that go on to one with `jmp [eax*4 + table]`. A `ret` of another function
/// guards each part, or `inc ecx` that no flow has is before the one of `loose`.
fn apart(parts: u32, loose: Option<u32>) -> (Vec<u8>, u32) {
    let at = |part: u32| G + 0x20 * part;
    let (table, exit) = (at(parts + 1), at(parts) + 0x12);
    let mut pe = Pe::new();
    pe.export("@Unit@Switch$qqrv", G);
    pe.code(G, &[0x8b, 0x44, 0x24, 4, 0x83, 0xf8, 3]);
    pe.code(G + 7, &near(&[0x0f, 0x87], G + 7, exit));
    pe.code(G + 13, &near(&[0xe9], G + 13, at(1)));
    for part in 1..=parts {
        let first = at(part);
        if loose == Some(part) {
            pe.code(first - 1, &[0x41]);
        } else {
            pe.code(first - 1, &[0xc3]);
            pe.export(&format!("@Unit@Guard{part}$qqrv"), first - 1);
        }
        pe.code(first, &[0x41]);
        if part < parts {
            pe.code(first + 1, &near(&[0xe9], first + 1, at(part + 1)));
        }
    }
    let jump = at(parts) + 1;
    pe.code(jump, &[0xff, 0x24, 0x85]).pointer(jump + 3, table);
    pe.code(exit, &[0xc3]);
    for entry in 0..4 {
        pe.pointer(table + 4 * entry, exit);
    }
    (pe.build(), jump)
}

#[test]
fn every_part_of_the_stretch_is_searched_apart() {
    for parts in 1..8 {
        for loose in std::iter::once(None).chain((1..=parts).map(Some)) {
            let (data, jump) = apart(parts, loose);
            let answer = asked_at(&data, jump, ProgramSet::ALL, None).unwrap();
            let CaseOutcome::Map(map) = &answer.outcome else {
                panic!("{parts} {loose:?} {}", answer.text);
            };
            let Ways::Supposed { stretch, .. } = &map.ways else {
                panic!("{:?}", map.ways);
            };
            assert_eq!(stretch.len() as u32, parts + 1);
            let names = match loose {
                Some(_) => "known-addresses, indexed-owners",
                None => "known-addresses",
            };
            assert_eq!(assumes(&answer), Some(names), "{parts} {loose:?}");
        }
    }
}

/// The first of two jumps by a table bounds the second one, and who goes to the
/// first with a larger value reads past its table.
#[test]
fn a_jump_to_the_jump_by_a_table_that_bounds_another_is_a_way_in() {
    let (first, second, exit) = (G + 9, G + 0x11, G + 0x18);
    let (table, next) = (G + 0x20, G + 0x30);
    let mut pe = Pe::new();
    pe.export("@Unit@Switch$qqrv", G);
    // `mov eax, [esp + 4]; cmp eax, 3; ja exit`, the two jumps and `ret`, with
    // `inc ecx` before the second jump.
    pe.code(G, &[0x8b, 0x44, 0x24, 4, 0x83, 0xf8, 3, 0x77, 0x0f]);
    pe.code(first, &[0xff, 0x24, 0x85])
        .pointer(first + 3, table);
    pe.code(second - 1, &[0x41, 0xff, 0x24, 0x85]);
    pe.pointer(second + 3, next).code(exit, &[0xc3]);
    for entry in 0..4 {
        pe.pointer(table + 4 * entry, second - 1);
        pe.pointer(next + 4 * entry, exit);
    }
    let alone = asked_at(&pe.build(), second, ProgramSet::ALL, None).unwrap();
    let CaseOutcome::Map(map) = &alone.outcome else {
        panic!("{}", alone.text);
    };
    let Ways::Supposed { stretch, .. } = &map.ways else {
        panic!("{:?}", map.ways);
    };
    assert_eq!(stretch[0].start, Va(BASE + u64::from(first)));
    pe.code(G + 0x100, &near(&[0xe9], G + 0x100, first));
    pe.export("@Unit@Other$qqrv", G + 0x100);
    let entered = asked_at(&pe.build(), second, ProgramSet::ALL, None).unwrap();
    assert!(
        matches!(&entered.outcome, CaseOutcome::Entered { ways: Ways::Shown(way), .. }
            if way.kind == WayKind::Jumped),
        "{}",
        entered.text
    );
}

/// Two functions end in one jump by a table, each one with its test. The code of
/// the first one after its test comes right after the `ret 9090h` of the second,
/// and who goes into that `ret` runs into it.
#[test]
fn a_jump_into_an_instruction_of_another_start_of_the_map_is_a_way_in() {
    let (other, table) = (G + 0x20, G + 0x60);
    let (jump, ret) = (other + 9, other + 16);
    let (part, exit) = (ret + 3, ret + 9);
    let map = |inside: Option<u32>| {
        let mut pe = Pe::new();
        pe.export("@Unit@First$qqrv", G);
        pe.code(G, &[0x8b, 0x44, 0x24, 4, 0x83, 0xf8, 3]);
        pe.code(G + 7, &near(&[0x0f, 0x87], G + 7, exit));
        pe.code(G + 13, &near(&[0xe9], G + 13, part));
        pe.export("@Unit@Second$qqrv", other);
        pe.code(other, &[0x8b, 0x44, 0x24, 4, 0x83, 0xf8, 1, 0x77, 7]);
        pe.code(jump, &[0xff, 0x24, 0x85]).pointer(jump + 3, table);
        pe.code(ret, &[0xc2, 0x90, 0x90, 0x41]);
        pe.code(part + 1, &near(&[0xe9], part + 1, jump));
        pe.code(exit, &[0xc3]);
        for entry in 0..4 {
            pe.pointer(table + 4 * entry, exit);
        }
        if let Some(inside) = inside {
            pe.code(G + 0x100, &near(&[0xe9], G + 0x100, ret + inside));
            pe.export("@Unit@Third$qqrv", G + 0x100);
        }
        asked_at(&pe.build(), jump, ProgramSet::ALL, None).unwrap()
    };
    for (inside, enters) in [(None, false), (Some(0), false), (Some(1), true)] {
        let answer = map(inside);
        let shown = match &answer.outcome {
            CaseOutcome::Map(map) => {
                assert_eq!(map.starts.len(), 2, "{}", answer.text);
                matches!(map.ways, Ways::Shown(_))
            }
            CaseOutcome::Entered { ways, .. } => matches!(ways, Ways::Shown(_)),
            other => panic!("{other:?}"),
        };
        assert_eq!(shown, enters, "{}", answer.text);
    }
}

/// The last case is `call L; ret`, with `L: jmp` to the jump of the switch. No start of
/// the index has L, and the function that has the call is the one of the map.
#[test]
fn a_routine_that_the_function_calls_goes_into_its_stretch() {
    for bound in BOTH {
        let build = |called: bool| {
            let mut pe = switch(bound);
            let (last, routine) = (G + 0x31, G + 0x60);
            let target = if called { routine } else { routine + 0x10 };
            pe.code(last, &near(&[0xe8], last, target))
                .code(last + 5, &[0xc3]);
            pe.code(routine, &near(&[0xe9], routine, G + jump_of(bound)))
                .code(routine + 0x10, &[0xc3]);
            pe.pointer(TABLE + 12, last);
            pe
        };
        let shown = |answer: &Answer| match &answer.outcome {
            CaseOutcome::Map(map) => matches!(map.ways, Ways::Shown(_)),
            outcome => matches!(
                outcome,
                CaseOutcome::Entered {
                    ways: Ways::Shown(_),
                    ..
                }
            ),
        };
        let called = answer(&build(true), bound);
        assert!(shown(&called), "{}", called.text);
        let not = answer(&build(false), bound);
        assert_eq!(assumes(&not), Some("known-addresses, indexed-owners"));
    }
}

/// The last case is a call to the jump of the switch, with other starts nearer to it than
/// the one of the function.
#[test]
fn a_call_of_the_function_goes_into_its_stretch() {
    for bound in BOTH {
        let last = G + 0x200;
        let mut pe = switch(bound);
        for start in (G + 0x100..last).step_by(0x20) {
            pe.export(&format!("@Unit@S{start:x}$qqrv"), start)
                .code(start, &[0xc3]);
        }
        pe.code(last, &near(&[0xe8], last, G + jump_of(bound)))
            .code(last + 5, &[0xc3]);
        pe.pointer(TABLE + 12, last);
        let answer = answer(&pe, bound);
        assert_eq!(assumes(&answer), None, "{}", answer.text);
    }
}

/// Two switches, each one in a function of its own. A function that a limit cuts short
/// has a jump into the first one past `call edx`, after which only the whole flow would show
/// that it runs, so the search of that one tells the limit. The second one needs nothing of it.
#[test]
fn a_limit_of_one_flow_stops_only_the_search_that_needs_it() {
    const FAR: u32 = 0x10000;
    let bound = Bound::Chain;
    let at = G + 0x400;
    let mut pe = switch(bound);
    // The second one, as the first.
    pe.export("@Unit@Second$qqrv", at);
    pe.code(
        at,
        &[
            0x8b, 0x44, 0x24, 4, 0x0f, 0x1f, 0, 0x83, 0xf8, 3, 0x77, 0x24,
        ],
    );
    let (jump, table) = (at + JUMP, at + 0x40);
    pe.code(jump, &[0xff, 0x24, 0x85]).pointer(jump + 3, table);
    pe.code(at + 0x30, &[0xc3]);
    for entry in 0..4 {
        pe.pointer(table + 4 * entry, at + 0x30);
    }
    pe.export("@Unit@Large$qqrv", FAR);
    for (blocks, call, limited) in [
        (1_000, &[][..], false),
        (33_000, &[], false),
        (33_000, &[0xff, 0xd2], true),
    ] {
        let mut code = [0x74, 0].repeat(blocks);
        code.extend(call);
        code.extend(near(&[0xe9], FAR + code.len() as u32, G + JUMP));
        let data = with_section(pe.build(), FAR, &code, 0x80_0000, CODE);
        let sites = [G + JUMP, jump].map(|rva| ("site".to_owned(), Va(BASE + u64::from(rva))));
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        let options = CaseOptions::default();
        let report = run_case_with(&mut Vec::new(), &mut analysis, &sites, options).unwrap();
        let ways: Vec<_> = report
            .outcomes()
            .map(|outcome| match outcome {
                CaseOutcome::Map(map) => map.ways.clone(),
                outcome => panic!("{outcome:?}"),
            })
            .collect();
        assert_eq!(report.unsearched, u64::from(limited));
        match &ways[0] {
            Ways::NotSearched { cause, .. } => {
                assert!(limited);
                assert_eq!(*cause, Exhaustion::Cfg(CfgResource::Blocks));
            }
            ways => assert!(!limited && matches!(ways, Ways::Shown(_)), "{ways:?}"),
        }
        assert!(matches!(ways[1], Ways::Supposed { .. }), "{:?}", ways[1]);
    }
}

/// The part with the jump has 200 bytes before it that no flow has, and another function goes to the
/// first of them, or has a `ret` before that jump.
#[test]
fn who_runs_into_a_part_from_far_before_it_is_a_way_in() {
    for runs in [true, false] {
        let (table, part, exit) = (G + 0x140, G + 0x100, G + 0x120);
        let far = part - 200;
        let mut pe = Pe::new();
        pe.export("@Unit@Switch$qqrv", G);
        pe.code(G, &[0x8b, 0x44, 0x24, 4, 0x83, 0xf8, 3]);
        pe.code(G + 7, &near(&[0x0f, 0x87], G + 7, exit));
        pe.code(G + 13, &near(&[0xe9], G + 13, part));
        pe.code(far, &[0x90; 200]);
        pe.code(part, &[0xff, 0x24, 0x85]).pointer(part + 3, table);
        pe.code(exit, &[0xc3]);
        for entry in 0..4 {
            pe.pointer(table + 4 * entry, exit);
        }
        let other = G + 0x200;
        pe.export("@Unit@Other$qqrv", other);
        pe.code(other, &[if runs { 0x90 } else { 0xc3 }]);
        pe.code(other + 1, &near(&[0xe9], other + 1, far));
        let data = pe.build();
        let answer = asked_at(&data, part, ProgramSet::ALL, None).unwrap();
        let shown = match &answer.outcome {
            CaseOutcome::Map(map) => &map.ways,
            CaseOutcome::Entered { ways, .. } => ways,
            other => panic!("{other:?}"),
        };
        let shown = matches!(shown, Ways::Shown(way) if way.kind == WayKind::Jumped);
        assert_eq!(shown, runs, "{}", answer.text);
        assert_eq!(assumes(&answer).is_none(), runs, "{}", answer.text);
        // A quota that ends in that search is told too.
        for step in 0..=300 {
            let work = answer.work * step / 300;
            let Some(less) = asked_at(&data, part, ProgramSet::ALL, Some(work)) else {
                continue;
            };
            let CaseOutcome::Map(map) = &less.outcome else {
                continue;
            };
            let is_told = matches!(map.ways, Ways::NotSearched { .. } | Ways::Unproven);
            assert!(is_told || less.text == answer.text, "{work}: {}", less.text);
        }
    }
}
