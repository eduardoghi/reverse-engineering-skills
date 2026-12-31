#![forbid(unsafe_code)]

//! The `case` maps of synthetic jumps, structural, read from the bytes, and
//! refused, with the text the command prints.

use bpl_xref::analysis::{Analysis, AnalysisError};
use bpl_xref::case::{
    Arithmetic, CaseEvidence, CaseOutcome, CaseReport, FromBytes, UnknownArithmetic, case_maps,
    parse_site, run_case,
};
use bpl_xref::cfg::{CfgLimits, CfgResource, UnresolvedReason};
use bpl_xref::claim::{Gap, OwnerClaim, Weakness};
use bpl_xref::locate::Exhaustion;
use bpl_xref::{Budget, Limits, PeView, Va};

#[path = "support/class_images.rs"]
mod class_images;
#[path = "support/locate_images.rs"]
mod locate_images;
#[path = "support/ways_answers.rs"]
mod ways_answers;
#[path = "support/ways_text.rs"]
mod ways_text;
use locate_images::*;
use ways_answers::as_searched;
use ways_text::without_ways;

fn va(rva: u32) -> Va {
    Va(BASE + u64::from(rva))
}

/// `ja` or another `jcc rel8` from `rva` to `target`.
fn short(pe: &mut Pe, rva: u32, opcode: u8, target: u32) {
    let delta = i64::from(target) - i64::from(rva + 2);
    pe.code(rva, &[opcode, i8::try_from(delta).unwrap() as u8]);
}

/// `jmp [index*4 + table]`, 7 bytes, with its relocated displacement. `sib`
/// selects the index (0x85 eax, 0x8d ecx).
fn table_jump(pe: &mut Pe, rva: u32, sib: u8, table: u32) {
    pe.code(rva, &[0xff, 0x24, sib]);
    pe.pointer(rva + 3, table);
}

fn table(pe: &mut Pe, rva: u32, targets: &[u32]) {
    for (position, &target) in targets.iter().enumerate() {
        pe.pointer(rva + 4 * position as u32, target);
    }
}

/// `pop ebp; ret` at each target.
fn returns(pe: &mut Pe, targets: &[u32]) {
    for &target in targets {
        pe.code(target, &[0x5d, 0xc3]);
    }
}

/// An exported function at 0x1100 that loads its selector, runs `steps` on
/// it, bounds it with `cmp eax, 2; ja` and jumps through a table of three
/// entries. Returns the image and the RVA of the jump.
fn exported(steps: &[u8]) -> (Pe, u32) {
    let mut pe = Pe::new();
    pe.export("@Unit@Dispatch$qqrv", 0x1100);
    // push ebp; mov ebp, esp; movzx eax, byte [ebp+8]
    pe.code(0x1100, &[0x55, 0x8b, 0xec, 0x0f, 0xb6, 0x45, 0x08]);
    pe.code(0x1107, steps);
    let cmp = 0x1107 + steps.len() as u32;
    pe.code(cmp, &[0x83, 0xf8, 0x02]);
    short(&mut pe, cmp + 3, 0x77, 0x1170);
    let site = cmp + 5;
    table_jump(&mut pe, site, 0x85, 0x1140);
    table(&mut pe, 0x1140, &[0x1150, 0x1160, 0x1150]);
    returns(&mut pe, &[0x1150, 0x1160, 0x1170]);
    (pe, site)
}

/// The text `case` prints for `sites` of `data`, under `limits` when given.
fn printed(data: &[u8], sites: &[u32], limits: Option<CfgLimits>) -> String {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = match limits {
        Some(limits) => Analysis::with_session_limits(&view, &mut budget, limits),
        None => Analysis::new(&view, &mut budget),
    };
    let sites: Vec<(String, Va)> = sites
        .iter()
        .map(|&rva| (format!("{:x}", va(rva).0), va(rva)))
        .collect();
    let mut out = Vec::new();
    run_case(&mut out, &mut analysis, &sites).unwrap();
    without_ways(&String::from_utf8(out).unwrap())
}

fn answers(report: &CaseReport) -> Vec<CaseOutcome> {
    report.outcomes().cloned().collect()
}

fn outcomes(data: &[u8], sites: &[Va]) -> Vec<CaseOutcome> {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    answers(&case_maps(&mut analysis, sites).unwrap())
}

#[test]
fn an_exact_flow_gives_the_map_and_labels_from_the_add_after_the_load() {
    // add eax, -0x22
    let (pe, site) = exported(&[0x83, 0xc0, 0xde]);
    let data = pe.build();
    assert_eq!(
        printed(&data, &[site], None),
        "0x0040110f case on eax (0..2), jump table 0x00401140\n\
         \x20   selector after add eax, -0x22\n\
         \x20   labels derived as slot + 34, slot in parentheses\n\
         \x20   34 (0), 36 (2) -> 0x00401150\n\
         \x20   35 (1) -> 0x00401160\n\
         \x20   above 2 -> 0x00401170 (default)\n"
    );
    let [CaseOutcome::Map(map)] = &outcomes(&data, &[va(site)])[..] else {
        panic!("no map");
    };
    assert_eq!(map.evidence, CaseEvidence::Flow { start: va(0x1100) });
    assert_eq!((map.chain, map.label_offset), (va(0x110a), Some(-0x22)));
    assert_eq!(
        map.slots.iter().map(|slot| slot.entry).collect::<Vec<_>>(),
        vec![0, 1, 2]
    );
}

#[test]
fn other_steps_are_listed_without_labels() {
    // dec eax, as the Python reference lists it
    let (pe, site) = exported(&[0x48]);
    let text = printed(&pe.build(), &[site], None);
    assert!(text.contains("\n    selector after dec eax\n"), "{text}");
    assert!(!text.contains("labels"), "{text}");
    // add eax, 5; shl eax, 1
    let (pe, site) = exported(&[0x83, 0xc0, 0x05, 0xd1, 0xe0]);
    let text = printed(&pe.build(), &[site], None);
    assert!(
        text.contains("\n    selector after add eax, 5; shl eax, 1\n"),
        "{text}"
    );
    assert!(!text.contains("labels"), "{text}");
}

#[test]
fn an_add_without_a_load_in_its_block_gives_no_labels() {
    // test eax, eax; je over a nop to the add, which starts a block
    let (pe, site) = exported(&[0x85, 0xc0, 0x74, 0x01, 0x90, 0x83, 0xc0, 0xde]);
    let text = printed(&pe.build(), &[site], None);
    assert!(
        text.contains("\n    selector after add eax, -0x22\n"),
        "{text}"
    );
    assert!(!text.contains("labels"), "{text}");
}

#[test]
fn arithmetic_skipped_by_a_branch_to_the_cmp_is_unknown() {
    // test eax, eax; je cmp; add eax, -0x22
    let (pe, site) = exported(&[0x85, 0xc0, 0x74, 0x03, 0x83, 0xc0, 0xde]);
    let data = pe.build();
    let text = printed(&data, &[site], None);
    assert!(
        text.contains(
            "\n    the arithmetic on the selector before the cmp is unknown, since other paths \
             reach the cmp\n"
        ),
        "{text}"
    );
    assert!(!text.contains("labels"), "{text}");
    let [CaseOutcome::Map(map)] = &outcomes(&data, &[va(site)])[..] else {
        panic!("no map");
    };
    assert_eq!(
        map.arithmetic,
        Arithmetic::Unknown(UnknownArithmetic::BranchTarget)
    );
}

#[test]
fn a_selector_changed_after_the_bound_refuses_the_table() {
    // The FillChar shape (cmp ecx, 0x20; ja; sub ecx, 8; jmp [ecx*4+T])
    let mut pe = Pe::new();
    pe.export("Fill", 0x1100);
    pe.code(0x1100, &[0x55, 0x8b, 0xec, 0x83, 0xf9, 0x20]);
    short(&mut pe, 0x1106, 0x77, 0x1170);
    pe.code(0x1108, &[0x83, 0xe9, 0x08]);
    table_jump(&mut pe, 0x110b, 0x8d, 0x1140);
    table(&mut pe, 0x1140, &[0x1150, 0x1160]);
    returns(&mut pe, &[0x1150, 0x1160, 0x1170]);
    let data = pe.build();
    assert_eq!(
        printed(&data, &[0x110b], None),
        "40110b: jump table refused: a bound check exists, but it is not proven to bound the \
         selector at the jump\n    evidence: flow is partial (path left open at \
         JumpTableAmbiguousBound), from the flow of 0x00401100\n"
    );
    // A refused table leaves its targets unfollowed, so the flow that holds
    // it is weak and the claim says why.
    assert_eq!(
        outcomes(&data, &[va(0x110b)]),
        vec![CaseOutcome::Refused {
            reason: UnresolvedReason::JumpTableAmbiguousBound,
            start: va(0x1100),
            weakness: Some(Weakness::OpenPath {
                edge: Some(UnresolvedReason::JumpTableAmbiguousBound)
            }),
        }]
    );
}

#[test]
fn a_narrow_compare_names_the_narrow_register() {
    // mov ecx, [ebp+8]; cmp cl, 2; ja; movzx ecx, cl; jmp [ecx*4+T]
    let mut pe = Pe::new();
    pe.export("Narrow", 0x1100);
    pe.code(
        0x1100,
        &[0x55, 0x8b, 0xec, 0x8b, 0x4d, 0x08, 0x80, 0xf9, 0x02],
    );
    short(&mut pe, 0x1109, 0x77, 0x1170);
    pe.code(0x110b, &[0x0f, 0xb6, 0xc9]);
    table_jump(&mut pe, 0x110e, 0x8d, 0x1140);
    table(&mut pe, 0x1140, &[0x1150, 0x1160, 0x1150]);
    returns(&mut pe, &[0x1150, 0x1160, 0x1170]);
    let text = printed(&pe.build(), &[0x110e], None);
    assert!(
        text.starts_with("0x0040110e case on cl (0..2), jump table 0x00401140\n"),
        "{text}"
    );
}

#[test]
fn a_mask_bound_has_no_default() {
    // mov eax, ecx; nop; and eax, 3; jmp [eax*4+T]
    let mut pe = Pe::new();
    pe.export("@Unit@Mask$qqrv", 0x1100);
    pe.code(
        0x1100,
        &[0x55, 0x8b, 0xec, 0x8b, 0xc1, 0x90, 0x83, 0xe0, 0x03],
    );
    table_jump(&mut pe, 0x1109, 0x85, 0x1140);
    table(&mut pe, 0x1140, &[0x1150, 0x1160, 0x1150, 0x1170]);
    returns(&mut pe, &[0x1150, 0x1160, 0x1170]);
    assert_eq!(
        printed(&pe.build(), &[0x1109], None),
        "0x00401109 case on eax (0..3), jump table 0x00401140\n\
         \x20   selector bounded by and eax, 3, without a default\n\
         \x20   0, 2 -> 0x00401150\n\
         \x20   1 -> 0x00401160\n\
         \x20   3 -> 0x00401170\n"
    );
}

#[test]
fn a_byte_table_is_read_through_both_tables() {
    // cmp eax, 3; ja; movzx eax, byte [eax+B]; jmp [eax*4+T]
    let mut pe = Pe::new();
    pe.export("Bytes", 0x1100);
    pe.code(
        0x1100,
        &[0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08, 0x83, 0xf8, 0x03],
    );
    short(&mut pe, 0x1109, 0x77, 0x1170);
    pe.code(0x110b, &[0x0f, 0xb6, 0x80]);
    pe.pointer(0x110e, 0x1130);
    table_jump(&mut pe, 0x1112, 0x85, 0x1140);
    pe.code(0x1130, &[1, 0, 0, 1]);
    table(&mut pe, 0x1140, &[0x1150, 0x1160]);
    returns(&mut pe, &[0x1150, 0x1160, 0x1170]);
    assert_eq!(
        printed(&pe.build(), &[0x1112], None),
        "0x00401112 case on eax (0..3), jump table 0x00401140, byte table 0x00401130\n\
         \x20   0, 3 -> 0x00401160\n\
         \x20   1, 2 -> 0x00401150\n\
         \x20   above 3 -> 0x00401170 (default)\n"
    );
}

#[test]
fn a_table_past_the_file_bytes_is_refused_without_targets() {
    let mut pe = Pe::new();
    pe.text_virtual = TEXT_RAW as u32 + 0x1000;
    pe.export("Tail", 0x1100);
    pe.code(
        0x1100,
        &[0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08, 0x83, 0xf8, 0x03],
    );
    short(&mut pe, 0x1109, 0x77, 0x1170);
    let end = TEXT_RVA + TEXT_RAW as u32;
    table_jump(&mut pe, 0x110b, 0x85, end - 8);
    table(&mut pe, end - 8, &[0x1150, 0x1160]);
    returns(&mut pe, &[0x1150, 0x1160, 0x1170]);
    let text = printed(&pe.build(), &[0x110b], None);
    assert!(text.starts_with("40110b: jump table refused: "), "{text}");
    assert!(!text.contains("->"), "{text}");
}

#[test]
fn addresses_that_start_no_jump_say_so() {
    let (pe, site) = exported(&[0x83, 0xc0, 0xde]);
    let data = pe.build();
    let text = printed(&data, &[0x1100, site + 1, 0x1140, 0x1150], None);
    assert_eq!(
        text,
        "401100: no jump at 0x00401100\n\
         401110: no instruction starts here, it lies inside the instruction at 0x0040110f of \
         the flow of 0x00401100\n\
         401140: no instruction starts here, it lies inside table data at 0x00401140 of the \
         flow of 0x00401100\n\
         401150: no jump at 0x00401150\n"
    );
    // A jump that is not through a table (jmp eax)
    let mut pe = Pe::new();
    pe.export("Indirect", 0x1100);
    pe.code(0x1100, &[0x55, 0x8b, 0xec, 0xff, 0xe0]);
    assert_eq!(
        printed(&pe.build(), &[0x1103], None),
        "401103: not a jump through a table: jmp eax\n"
    );
}

/// Code without a candidate start at 0x1200, reached by nothing, which runs
/// `movzx eax, byte [esi]; steps; cmp eax, 2; ja; jmp [eax*4+T]`.
fn unanchored(steps: &[u8]) -> (Pe, u32) {
    let mut pe = Pe::new();
    pe.code(0x1200, &[0x0f, 0xb6, 0x06]);
    pe.code(0x1203, steps);
    let cmp = 0x1203 + steps.len() as u32;
    pe.code(cmp, &[0x83, 0xf8, 0x02]);
    short(&mut pe, cmp + 3, 0x77, 0x1270);
    let site = cmp + 5;
    table_jump(&mut pe, site, 0x85, 0x1240);
    table(&mut pe, 0x1240, &[0x1250, 0x1260, 0x1250]);
    returns(&mut pe, &[0x1250, 0x1260, 0x1270]);
    (pe, site)
}

#[test]
fn bytes_no_flow_covers_give_an_unanchored_map_without_labels() {
    let (pe, site) = unanchored(&[0x83, 0xc0, 0xde]);
    let data = pe.build();
    assert_eq!(
        printed(&data, &[site], None),
        "0x0040120b case on eax (0..2), jump table 0x00401240\n\
         \x20   evidence: unanchored, read from the bytes before the jump, since no owner was \
         found for it\n\
         \x20   selector after add eax, -0x22 (read from the bytes, since the function start or \
         flow is unverified)\n\
         \x20   0, 2 -> 0x00401250\n\
         \x20   1 -> 0x00401260\n\
         \x20   above 2 -> 0x00401270 (default)\n"
    );
    let [CaseOutcome::Map(map)] = &outcomes(&data, &[va(site)])[..] else {
        panic!("no map");
    };
    assert_eq!(map.label_offset, None);
    assert!(matches!(map.evidence, CaseEvidence::Unanchored { .. }));
}

/// Without a flow, the runs start at most 0x40 bytes before the jump, so a
/// bound further back is not read.
#[test]
fn an_unanchored_bound_is_read_up_to_0x40_bytes_before_the_jump() {
    for (distance, read) in [(0x3f, true), (0x40, true), (0x41, false)] {
        let mut pe = Pe::new();
        // cmp eax, 2; ja; moves to ecx and nops; jmp `distance` bytes after
        // the cmp
        pe.code(0x1200, &[0x83, 0xf8, 0x02]);
        short(&mut pe, 0x1203, 0x77, 0x1270);
        let site = 0x1200 + distance;
        let rest = (site - 0x1205) as usize;
        let mut filler = [0xb9, 0x90, 0x90, 0x90, 0x90].repeat(rest / 5);
        filler.resize(rest, 0x90);
        pe.code(0x1205, &filler);
        table_jump(&mut pe, site, 0x85, 0x1250);
        table(&mut pe, 0x1250, &[0x1260, 0x1264, 0x1260]);
        returns(&mut pe, &[0x1260, 0x1264, 0x1270]);
        let text = printed(&pe.build(), &[site], None);
        let start = if read {
            format!("0x{:08x} case on eax (0..2)", va(site).0)
        } else {
            format!("{:x}: no cmp and ja", va(site).0)
        };
        assert!(text.starts_with(&start), "{distance:#x}: {text}");
    }
}

#[test]
fn bytes_that_change_the_selector_after_the_bound_give_no_map() {
    // cmp eax, 2; ja; sub eax, 1; jmp [eax*4+T], reached by nothing
    let mut pe = Pe::new();
    pe.code(0x1200, &[0x0f, 0xb6, 0x06, 0x83, 0xf8, 0x02]);
    short(&mut pe, 0x1206, 0x77, 0x1270);
    pe.code(0x1208, &[0x83, 0xe8, 0x01]);
    table_jump(&mut pe, 0x120b, 0x85, 0x1240);
    table(&mut pe, 0x1240, &[0x1250, 0x1260, 0x1250]);
    returns(&mut pe, &[0x1250, 0x1260, 0x1270]);
    let data = pe.build();
    let text = printed(&data, &[0x120b], None);
    assert!(
        text.starts_with("40120b: no owner was found for this address"),
        "{text}"
    );
    // Without any bound evidence, the line of the Python reference.
    let mut pe = Pe::new();
    pe.code(0x1200, &[0x0f, 0xb6, 0x06]);
    table_jump(&mut pe, 0x1203, 0x85, 0x1240);
    table(&mut pe, 0x1240, &[0x1250]);
    returns(&mut pe, &[0x1250]);
    assert_eq!(
        printed(&pe.build(), &[0x1203], None),
        "401203: no cmp and ja bounding the selector right before the jump\n"
    );
}

#[test]
fn an_unanchored_byte_table_is_read_like_a_flow_table_and_a_mask_is_not() {
    let mut pe = Pe::new();
    // movzx eax, byte [esi]; cmp eax, 3; ja; movzx eax, byte [eax+B]; jmp [eax*4+T]
    pe.code(0x1200, &[0x0f, 0xb6, 0x06, 0x83, 0xf8, 0x03]);
    short(&mut pe, 0x1206, 0x77, 0x1270);
    pe.code(0x1208, &[0x0f, 0xb6, 0x80]);
    pe.pointer(0x120b, 0x1230);
    table_jump(&mut pe, 0x120f, 0x85, 0x1240);
    pe.code(0x1230, &[1, 0, 0, 1]);
    table(&mut pe, 0x1240, &[0x1250, 0x1260]);
    returns(&mut pe, &[0x1250, 0x1260, 0x1270]);
    // mov eax, ecx; and eax, 1; jmp [eax*4+T], where nothing shows an entry
    pe.code(0x1300, &[0x8b, 0xc1, 0x83, 0xe0, 0x01]);
    table_jump(&mut pe, 0x1305, 0x85, 0x1340);
    table(&mut pe, 0x1340, &[0x1350, 0x1360]);
    returns(&mut pe, &[0x1350, 0x1360]);
    let text = printed(&pe.build(), &[0x120f, 0x1305], None);
    assert_eq!(
        text,
        "0x0040120f case on eax (0..3), jump table 0x00401240, byte table 0x00401230\n\
         \x20   evidence: unanchored, read from the bytes before the jump, since no owner was \
         found for it\n\
         \x20   0, 3 -> 0x00401260\n\
         \x20   1, 2 -> 0x00401250\n\
         \x20   above 3 -> 0x00401270 (default)\n\
         401305: no owner was found for this address\n"
    );
}

#[test]
fn an_unrelocated_unanchored_table_gives_no_map() {
    let (mut pe, site) = unanchored(&[]);
    pe.relocations.retain(|&rva| rva != 0x1244);
    pe.relocations.push(0x1300);
    let text = printed(&pe.build(), &[site], None);
    assert!(
        text.starts_with("401208: no owner was found for this address"),
        "{text}"
    );
}

#[test]
fn an_unanchored_entry_that_no_index_names_needs_its_relocation() {
    for relocated in [true, false] {
        let mut pe = Pe::new();
        // cmp eax, 1; ja; movzx eax, byte [eax+B]; jmp [eax*4+T], with the
        // indexes 0 and 2
        pe.code(0x1200, &[0x0f, 0xb6, 0x06, 0x83, 0xf8, 0x01]);
        short(&mut pe, 0x1206, 0x77, 0x1270);
        pe.code(0x1208, &[0x0f, 0xb6, 0x80]);
        pe.pointer(0x120b, 0x1230);
        table_jump(&mut pe, 0x120f, 0x85, 0x1240);
        pe.code(0x1230, &[0, 2]);
        table(&mut pe, 0x1240, &[0x1250, 0x1260, 0x1260]);
        returns(&mut pe, &[0x1250, 0x1260, 0x1270]);
        if !relocated {
            pe.relocations.retain(|&rva| rva != 0x1244);
        }
        let text = printed(&pe.build(), &[0x120f], None);
        let expected = if relocated {
            "0x0040120f case on eax (0..1)"
        } else {
            "40120f: no owner was found for this address"
        };
        assert!(text.starts_with(expected), "{text}");
    }
}

#[test]
fn the_answers_do_not_depend_on_the_order_or_repetition_of_the_sites() {
    let (mut pe, site) = exported(&[0x83, 0xc0, 0xde]);
    // A second function with a mask table, and a site read from the bytes.
    pe.export("Mask", 0x1400);
    pe.code(
        0x1400,
        &[0x55, 0x8b, 0xec, 0x8b, 0xc1, 0x90, 0x83, 0xe0, 0x01],
    );
    table_jump(&mut pe, 0x1409, 0x85, 0x1440);
    table(&mut pe, 0x1440, &[0x1450, 0x1460]);
    returns(&mut pe, &[0x1450, 0x1460]);
    pe.code(0x1600, &[0x0f, 0xb6, 0x06, 0x83, 0xf8, 0x01]);
    short(&mut pe, 0x1606, 0x77, 0x1670);
    table_jump(&mut pe, 0x1608, 0x85, 0x1640);
    table(&mut pe, 0x1640, &[0x1650, 0x1660]);
    returns(&mut pe, &[0x1650, 0x1660, 0x1670]);
    let data = pe.build();
    let sites = [site, 0x1409, 0x1608, 0x1100, 0x1fff, 0x1140];
    let alone: Vec<CaseOutcome> = sites
        .iter()
        .map(|&rva| outcomes(&data, &[va(rva)]).remove(0))
        .collect();
    let forward: Vec<Va> = sites.iter().map(|&rva| va(rva)).collect();
    assert_eq!(outcomes(&data, &forward), alone);
    let mut backward = forward.clone();
    backward.reverse();
    let mut expected = alone.clone();
    expected.reverse();
    assert_eq!(outcomes(&data, &backward), expected);
    let mut repeated = forward.clone();
    repeated.extend_from_slice(&forward);
    let mut twice = alone.clone();
    twice.extend_from_slice(&alone);
    assert_eq!(outcomes(&data, &repeated), twice);
    assert!(
        alone
            .iter()
            .filter(|outcome| matches!(outcome, CaseOutcome::Map(_)))
            .count()
            == 3
    );
}

/// `test eax, eax` and `test ecx, ecx`.
const TEST_EAX: [u8; 2] = [0x85, 0xc0];
const TEST_ECX: [u8; 2] = [0x85, 0xc9];

/// An exported function at `bounded` that limits its selector with
/// `cmp eax, 2; ja` and jumps through a table, and another 0x80 bytes before
/// it that runs `test` and `je` straight to the jump. Returns the jump.
fn two_owners(pe: &mut Pe, names: [&str; 2], bounded: u32, test: [u8; 2]) -> u32 {
    let (other, jump) = (bounded - 0x80, bounded + 0xb);
    pe.export(names[0], bounded).export(names[1], other);
    // push ebp; mov ebp, esp; mov eax, [ebp+8]
    let load = [0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08];
    pe.code(bounded, &load);
    pe.code(bounded + 6, &[0x83, 0xf8, 0x02]);
    short(pe, bounded + 9, 0x77, bounded + 0x70);
    table_jump(pe, jump, 0x85, bounded + 0x40);
    let bodies = [0x50, 0x60, 0x70].map(|at| bounded + at);
    table(pe, bounded + 0x40, &[bodies[0], bodies[1], bodies[0]]);
    returns(pe, &bodies);
    pe.code(other, &load);
    pe.code(other + 6, &test);
    pe.code(other + 8, &[0x0f, 0x84]);
    pe.code(other + 10, &(jump - (other + 14)).to_le_bytes());
    pe.code(other + 14, &[0x5d, 0xc3]);
    jump
}

/// Sites of every kind of answer, a structural map with labels, the union of
/// two owners, a mask, a map read from the bytes, an address that starts no
/// jump, an address in table data, one past the code, one without code and
/// two owners that disagree.
fn every_kind() -> (Vec<u8>, Vec<Va>) {
    let (mut pe, site) = exported(&[0x83, 0xc0, 0xde]);
    let united = two_owners(&mut pe, ["F1", "F2"], 0x1300, TEST_EAX);
    let disagree = two_owners(&mut pe, ["G1", "G2"], 0x1900, TEST_ECX);
    pe.export("Mask", 0x1400);
    pe.code(
        0x1400,
        &[0x55, 0x8b, 0xec, 0x8b, 0xc1, 0x90, 0x83, 0xe0, 0x01],
    );
    table_jump(&mut pe, 0x1409, 0x85, 0x1440);
    table(&mut pe, 0x1440, &[0x1450, 0x1460]);
    returns(&mut pe, &[0x1450, 0x1460]);
    pe.code(0x1600, &[0x0f, 0xb6, 0x06, 0x83, 0xf8, 0x01]);
    short(&mut pe, 0x1606, 0x77, 0x1670);
    table_jump(&mut pe, 0x1608, 0x85, 0x1640);
    table(&mut pe, 0x1640, &[0x1650, 0x1660]);
    returns(&mut pe, &[0x1650, 0x1660, 0x1670]);
    let sites = [
        site, united, 0x1409, 0x1608, 0x1100, 0x1140, 0x1fff, 0x1700, disagree,
    ];
    (pe.build(), sites.iter().map(|&rva| va(rva)).collect())
}

fn outcomes_under(data: &[u8], sites: &[Va], set: impl Fn(&mut CfgLimits)) -> Vec<CaseOutcome> {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut limits = CfgLimits::for_budget(&budget, u64::from(view.image_size()));
    set(&mut limits);
    let mut analysis = Analysis::with_session_limits(&view, &mut budget, limits);
    let report = case_maps(&mut analysis, sites).unwrap();
    let missing = report
        .outcomes()
        .filter(|outcome| matches!(outcome, CaseOutcome::NotAnalyzed(_)))
        .count() as u64;
    assert_eq!(missing, report.not_analyzed, "{report:?}");
    assert_eq!(missing > 0, report.stopped_at.is_some(), "{report:?}");
    // The session quotas neither stop the check of a reading nor count it. They
    // count a map read from the bytes that they keep from the second question.
    let kept = report
        .outcomes()
        .filter(|&outcome| *outcome != uncut(outcome));
    assert_eq!(report.unchecked, kept.count() as u64, "{report:?}");
    assert_eq!(report.unchecked > 0, report.unchecked_cause.is_some());
    answers(&report)
}

/// `outcome` without the quota that a map read from the bytes says.
fn uncut(outcome: &CaseOutcome) -> CaseOutcome {
    let mut outcome = outcome.clone();
    if let CaseOutcome::Map(map) = &mut outcome
        && let CaseEvidence::Unanchored { why } = &mut map.evidence
        && let FromBytes::Cut { nearest, .. } = *why
    {
        *why = FromBytes::Uncovered { nearest };
    }
    outcome
}

/// Sets one quota of the session limits.
type Knob = fn(&mut CfgLimits, u64);

#[test]
fn a_smaller_quota_only_turns_answers_into_not_analyzed() {
    let (data, sites) = every_kind();
    let full = outcomes_under(&data, &sites, |_| {});
    let count = |pattern: fn(&CaseOutcome) -> bool| full.iter().filter(|o| pattern(o)).count();
    assert_eq!(count(|o| matches!(o, CaseOutcome::Map(_))), 4, "{full:?}");
    assert_eq!(
        count(|o| matches!(o, CaseOutcome::OwnersDisagree { .. })),
        1,
        "{full:?}"
    );
    let knobs: [(&str, Knob); 7] = [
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
    // Fine steps where the flows of this image stop, coarse ones above.
    let values = (0..2_000u64)
        .step_by(7)
        .chain((2_000..400_000).step_by(1_009));
    for (name, knob) in knobs {
        let mut stopped = 0;
        for value in values.clone() {
            let outcomes = outcomes_under(&data, &sites, |limits| knob(limits, value));
            stopped += usize::from(outcomes != full);
            for (outcome, whole) in outcomes.iter().zip(&full) {
                let outcome = &as_searched(outcome, whole);
                assert!(
                    uncut(outcome) == *whole || matches!(outcome, CaseOutcome::NotAnalyzed(_)),
                    "{name} = {value}: {outcome:?} where the full budget gives {whole:?}"
                );
            }
        }
        assert!(stopped > 0, "{name} never stopped anything");
    }
}

#[test]
fn a_flow_cut_by_its_own_quota_refuses_nothing() {
    // Under 161 bytes for one flow, the flow of F1 stops before the bound,
    // and only F2, which jumps past it, holds the jump.
    let (data, sites) = every_kind();
    let set = |limits: &mut CfgLimits| limits.single_flow_bytes = 161;
    let site = [sites[1]];
    assert_eq!(
        outcomes_under(&data, &site, set),
        vec![CaseOutcome::NotAnalyzed(Exhaustion::Cfg(
            CfgResource::SingleFlow
        ))]
    );
}

#[test]
fn the_work_grows_with_the_entries_of_the_map() {
    let work = |entries: u32| {
        let mut pe = Pe::new();
        pe.export("Wide", 0x1100);
        pe.code(0x1100, &[0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08, 0x3d]);
        pe.code(0x1107, &(entries - 1).to_le_bytes());
        short(&mut pe, 0x110b, 0x77, 0x1170);
        table_jump(&mut pe, 0x110d, 0x85, 0x1200);
        let targets: Vec<u32> = (0..entries).map(|entry| 0x1150 + 4 * (entry % 4)).collect();
        table(&mut pe, 0x1200, &targets);
        returns(&mut pe, &[0x1150, 0x1154, 0x1158, 0x115c, 0x1170]);
        let data = pe.build();
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        let report = case_maps(&mut analysis, &[va(0x110d)]).unwrap();
        let CaseOutcome::Map(map) = &answers(&report)[0] else {
            panic!("no map {report:?}");
        };
        assert_eq!(map.slots.len(), entries as usize);
        drop(analysis);
        budget.used().work
    };
    let (small, large) = (work(4), work(100));
    // Each value costs at least its slot read, whatever else the flow costs.
    assert!(large >= small + 96 * 4, "{small} {large}");
}

/// Work that `sites` add to the maps of `first`, in one session.
fn work_of_the_last(pe: &Pe, first: &[u32], last: u32) -> u64 {
    let data = pe.build();
    let work = |sites: &[u32]| {
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        let sites: Vec<Va> = sites.iter().map(|&rva| va(rva)).collect();
        let report = case_maps(&mut analysis, &sites).unwrap();
        assert!(
            report
                .outcomes()
                .all(|outcome| matches!(outcome, CaseOutcome::Map(_)))
        );
        drop(analysis);
        budget.used().work
    };
    work(&[first, &[last]].concat()) - work(first)
}

/// Every map reads the open references of its flow once, however many entries
/// it has.
#[test]
fn a_map_pays_one_pass_over_the_open_references_of_its_flow() {
    // Two tables of `entries` values, then `calls` calls through a cell that
    // is no import.
    let work = |entries: u32, calls: u32| {
        let mut pe = Pe::new();
        pe.export("Wide", 0x1100);
        for (at, next, data) in [(0x1100, 0x1120, 0x1400), (0x1120, 0x1140, 0x1600)] {
            pe.code(at, &[0x83, 0xf8, entries as u8 - 1]);
            short(&mut pe, at + 3, 0x77, next);
            table_jump(&mut pe, at + 5, 0x85, data);
            table(&mut pe, data, &vec![0x1140; entries as usize]);
        }
        for call in 0..calls {
            pe.code(0x1140 + 6 * call, &[0xff, 0x15]);
            pe.pointer(0x1142 + 6 * call, 0x1800);
        }
        pe.code(0x1140 + 6 * calls, &[0xc3]);
        work_of_the_last(&pe, &[0x1105], 0x1125)
    };
    for entries in [4u32, 60] {
        let none = work(entries, 0);
        for calls in [10, 60] {
            let more = work(entries, calls) - none - u64::from(calls);
            // The search for other ways in looks once at each address near a cell.
            assert!(more <= 8 + u64::from(calls), "{entries} {calls}: {more}");
        }
    }
}

/// The targets of a table that lie outside the span of the flow pay their
/// sort and a second pass over the open references, and each entry a search.
#[test]
fn a_map_pays_for_the_targets_outside_the_span() {
    // Two tables, one with a target before the function and one with `count`
    // of them, among 60 entries.
    let image = |count: u32| {
        let mut pe = Pe::new();
        pe.export("Wide", 0x1100);
        for (at, next, data, outside) in
            [(0x1100, 0x1120, 0x1400, 1), (0x1120, 0x1140, 0x1600, count)]
        {
            pe.code(at, &[0x83, 0xf8, 59]);
            short(&mut pe, at + 3, 0x77, next);
            table_jump(&mut pe, at + 5, 0x85, data);
            // From the highest address to the lowest.
            let target = |entry| {
                if entry < outside {
                    0x1080 - entry
                } else {
                    0x1140
                }
            };
            table(&mut pe, data, &Vec::from_iter((0..60).map(target)));
        }
        pe.code(0x1040, &[0xc3; 0x41]);
        pe.code(0x1140, &[0xc3]);
        pe
    };
    let none = work_of_the_last(&image(0), &[0x1105], 0x1125);
    for (count, sort, search) in [(1u32, 0, 2), (4, 10, 4), (40, 352, 7)] {
        let pe = image(count);
        let work = work_of_the_last(&pe, &[0x1105], 0x1125);
        let references = u64::from(count) + 1;
        assert_eq!(work - none, 2 * references - 1 + sort + 60 * search);
        let maps = outcomes(&pe.build(), &[va(0x1125)]);
        let [CaseOutcome::Map(map)] = &maps[..] else {
            panic!("{maps:?}");
        };
        for slot in &map.slots {
            assert_eq!(slot.outside_span, slot.value < count, "{count}");
        }
    }
}

/// Every run of the window pays for the instructions that it joins, for the
/// walk back from the jump and for the text of what is before the bound.
#[test]
fn a_run_without_a_flow_pays_for_each_of_its_instructions() {
    // Before the `steps` come prefixes, which no run crosses.
    let work = |steps: usize, after: usize| {
        let mut code = vec![0xf0; 0x40];
        code.extend(vec![0x90; steps]);
        code.extend([0x83, 0xf8, 0x02]);
        let mut pe = Pe::new();
        pe.code(0x1200, &code);
        let ja = 0x1200 + code.len() as u32;
        short(&mut pe, ja, 0x77, 0x1290);
        pe.code(ja + 2, &vec![0x90; after]);
        let jump = ja + 2 + after as u32;
        table_jump(&mut pe, jump, 0x85, 0x1280);
        table(&mut pe, 0x1280, &[0x1290, 0x1292, 0x1290]);
        returns(&mut pe, &[0x1290, 0x1292]);
        work_of_the_last(&pe, &[], jump)
    };
    // The step `i` starts a run of `i` steps and of the bound, which pays each
    // of them three times. All else is the same for every step.
    let runs = |steps: u64| 3 * steps * (steps + 1) / 2;
    let straight = runs(20) - 2 * runs(10);
    assert_eq!(work(20, 0) + work(0, 0), 2 * work(10, 0) + straight);
    // What is after the bound has no text, so a run pays it only twice.
    let (both, neither) = (work(10, 5), work(0, 0));
    assert_eq!(both + neither, work(10, 0) + work(0, 5) + 2 * 10 * 5);
}

/// A run that is refused with evidence of a bound is read once more, to see
/// whether it holds the comparison that another one found.
#[test]
fn a_refused_run_pays_a_pass_when_it_bounds_something() {
    for steps in [0u32, 10, 20] {
        // cmp `reg`, 0x3d; add eax, 0x77000000; nop, then `steps` more, and
        // jmp [eax*4 + 0x1280]. From the third byte, cmp eax, 5; ja 0x11d9.
        let jump = 0x1249 + steps;
        let work = |modrm: u8| {
            let mut pe = Pe::new();
            pe.code(0x1200, &[0xf0; 0x40]);
            pe.code(0x1240, &[0x83, modrm, 0x3d, 0x05, 0, 0, 0, 0x77, 0x90]);
            pe.code(0x1249, &vec![0x90; steps as usize]);
            table_jump(&mut pe, jump, 0x85, 0x1280);
            table(&mut pe, 0x1280, &[0x1298; 6]);
            returns(&mut pe, &[0x1298, 0x11d9]);
            work_of_the_last(&pe, &[], jump)
        };
        let (eax, ecx) = (0xf8, 0xf9);
        assert_eq!(work(eax) - work(ecx), 4 + u64::from(steps));
    }
}

/// An entry of the table may go to an instruction of the run, which it looks
/// up in the whole run, and not into the middle of one.
#[test]
fn an_entry_that_goes_back_into_the_run_pays_a_pass_over_it() {
    for steps in [0u32, 10, 20] {
        // cmp eax, 2; ja 0x1290; `steps` times nop; jmp [eax*4 + 0x1280]
        let compare = 0x1240;
        let jump = compare + 5 + steps;
        let with_entry = |entry: u32| {
            let mut pe = Pe::new();
            pe.code(0x1200, &[0xf0; 0x40]);
            pe.code(compare, &[0x83, 0xf8, 0x02]);
            short(&mut pe, compare + 3, 0x77, 0x1290);
            pe.code(compare + 5, &vec![0x90; steps as usize]);
            table_jump(&mut pe, jump, 0x85, 0x1280);
            table(&mut pe, 0x1280, &[0x1290, entry, 0x1290]);
            returns(&mut pe, &[0x1290, 0x1292]);
            pe
        };
        let work = |entry| work_of_the_last(&with_entry(entry), &[], jump);
        assert_eq!(work(compare) - work(0x1292), 3 + u64::from(steps));
        let inside = outcomes(&with_entry(compare + 1).build(), &[va(jump)]);
        assert!(!matches!(inside[..], [CaseOutcome::Map(_)]), "{inside:?}");
    }
}

#[test]
fn site_addresses_are_read_as_the_python_reference_reads_them() {
    for (text, value) in [
        ("401000", Some(0x40_1000)),
        ("0x401000", Some(0x40_1000)),
        ("0X40_10_00", Some(0x40_1000)),
        ("0x_40", Some(0x40)),
        (" 40\t", Some(0x40)),
        ("_40", None),
        ("40_", None),
        ("4__0", None),
        ("0x", None),
        ("", None),
        ("-40", None),
        ("-0", Some(0)),
        ("-0x_0", Some(0)),
        ("-.5", None),
        ("+0x40", Some(0x40)),
        ("+-40", None),
        ("Dispatch", None),
        ("40g", None),
    ] {
        assert_eq!(parse_site(text), value, "{text:?}");
    }
}

/// `F2`, exported at 0x1000, runs `test eax, eax; je` straight to the table
/// jump at 0x110b, which `F1` bounds with `cmp eax, 2; ja` at 0x1100.
/// `F1` is exported when `exported_f1`, or only a prologue otherwise.
fn bypassed(exported_f1: bool) -> Pe {
    let mut pe = Pe::new();
    if exported_f1 {
        pe.export("F1", 0x1100);
    }
    pe.export("F2", 0x1000);
    // push ebp; mov ebp, esp; mov eax, [ebp+8]; cmp eax, 2
    pe.code(
        0x1100,
        &[0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08, 0x83, 0xf8, 0x02],
    );
    short(&mut pe, 0x1109, 0x77, 0x1170);
    table_jump(&mut pe, 0x110b, 0x85, 0x1140);
    table(&mut pe, 0x1140, &[0x1150, 0x1160, 0x1150]);
    returns(&mut pe, &[0x1150, 0x1160, 0x1170]);
    // push ebp; mov ebp, esp; mov eax, [ebp+8]; test eax, eax; je 0x110b
    pe.code(
        0x1000,
        &[0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08, 0x85, 0xc0, 0x0f, 0x84],
    );
    pe.code(0x100a, &(0x110b_i32 - 0x100e).to_le_bytes());
    pe.code(0x100e, &[0x5d, 0xc3]);
    pe
}

#[test]
fn owners_that_conflict_disagree_and_no_window_reads_past_them() {
    let mut pe = Pe::new();
    let site = two_owners(&mut pe, ["F1", "F2"], 0x1100, TEST_ECX);
    assert_eq!(
        printed(&pe.build(), &[site], None),
        "40110b: owners disagree (0x00401100 or 0x00401080)\n"
    );
}

#[test]
fn the_values_of_two_owners_with_a_bound_each_are_united() {
    for trap in [false, true] {
        let mut pe = Pe::new();
        let site = two_owners(&mut pe, ["F1", "F2"], 0x1100, TEST_EAX);
        if trap {
            // into / pop ebp / ret, where the default of F1 goes
            pe.code(0x1170, &[0xce, 0x5d, 0xc3]);
        }
        // The map has the doubts of every start that gives it values.
        let doubt = match trap {
            true => {
                "    evidence: the flow of 0x00401100 does not follow the code after an \
                 interrupt or a trap, which may reach the jump with other values\n"
            }
            false => "",
        };
        assert_eq!(
            printed(&pe.build(), &[site], None),
            format!(
                "0x0040110b case on eax (0..2), jump table 0x00401140\n\
                 \x20   evidence: reached from 0x00401080 (0..0) and 0x00401100 (0..2), \
                 not proven exclusive\n\
                 {doubt}\
                 \x20   bound from every path into the jump in the flow of each start\n\
                 \x20   0, 2 -> 0x00401150\n\
                 \x20   1 -> 0x00401160\n\
                 \x20   other values -> 0x0040108e or 0x00401170\n"
            )
        );
    }
}

#[test]
fn a_reached_owner_with_known_evidence_against_it_says_so() {
    let data = bypassed(false).build();
    assert_eq!(
        printed(&data, &[0x110b], None),
        "0x0040110b case on eax (0..2), jump table 0x00401140\n\
         \x20   evidence: reached from 0x00401100, not proven exclusive (the stronger start \
         0x00401000 holds it with a weak flow)\n\
         \x20   0, 2 -> 0x00401150\n\
         \x20   1 -> 0x00401160\n\
         \x20   above 2 -> 0x00401170 (default)\n"
    );
    let [CaseOutcome::Map(map)] = &outcomes(&data, &[va(0x110b)])[..] else {
        panic!("no map");
    };
    assert_eq!(
        map.evidence,
        CaseEvidence::NotExclusive {
            start: va(0x1100),
            gap: Gap::StrongerCovers { other: va(0x1000) },
        }
    );
}

/// `F1` at 0x1380 bounds its selector with `cmp eax, 2; ja` and jumps
/// through a table at 0x138b. Each of `starts` is a small exported function.
/// With `bypass`, `F2` at 0x1000 runs `test eax, eax; je` straight to the
/// jump, without the bound. Without `exported_f1`, `F1` is only a prologue.
fn windowed(starts: &[u32], bypass: bool, exported_f1: bool) -> Pe {
    let mut pe = Pe::new();
    for &start in starts {
        pe.export(&format!("S{start:x}"), start);
        // push ebp; mov ebp, esp; pop ebp; ret
        pe.code(start, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    }
    if exported_f1 {
        pe.export("F1", 0x1380);
    }
    // push ebp; mov ebp, esp; mov eax, [ebp+8]; cmp eax, 2
    pe.code(
        0x1380,
        &[0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08, 0x83, 0xf8, 0x02],
    );
    short(&mut pe, 0x1389, 0x77, 0x13f0);
    table_jump(&mut pe, 0x138b, 0x85, 0x13c0);
    table(&mut pe, 0x13c0, &[0x13d0, 0x13e0, 0x13d0]);
    returns(&mut pe, &[0x13d0, 0x13e0, 0x13f0]);
    if bypass {
        pe.export("F2", 0x1000);
        // push ebp; mov ebp, esp; mov eax, [ebp+8]; test eax, eax; je 0x138b
        pe.code(
            0x1000,
            &[0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08, 0x85, 0xc0, 0x0f, 0x84],
        );
        pe.code(0x100a, &(0x138b_i32 - 0x100e).to_le_bytes());
        pe.code(0x100e, &[0x5d, 0xc3]);
    }
    pe
}

#[test]
fn a_reached_owner_whose_competitors_were_not_examined_is_not_proven_exclusive() {
    // F2 enters the jump without the bound, but three starts lie between it
    // and F1, so the search window leaves F2 out and F1 only reaches the
    // jump. The map must not read as if the bound held for every entry.
    let data = windowed(&[0x1100, 0x1200, 0x1300], true, true).build();
    let [CaseOutcome::Map(map)] = &outcomes(&data, &[va(0x138b)])[..] else {
        panic!("no map");
    };
    assert_eq!(
        map.evidence,
        CaseEvidence::NotExclusive {
            start: va(0x1380),
            gap: Gap::Window {
                farthest: va(0x1100)
            },
        }
    );
    assert_eq!(
        printed(&data, &[0x138b], None),
        "0x0040138b case on eax (0..2), jump table 0x004013c0\n\
         \x20   evidence: reached from 0x00401380, not proven exclusive (the search left out \
         starts before 0x00401100)\n\
         \x20   0, 2 -> 0x004013d0\n\
         \x20   1 -> 0x004013e0\n\
         \x20   above 2 -> 0x004013f0 (default)\n"
    );
    // Without F2 the same window excludes every start, and the map of the
    // exclusive owner has no qualifier.
    let data = windowed(&[0x1100, 0x1200, 0x1300], false, true).build();
    assert_eq!(
        printed(&data, &[0x138b], None),
        "0x0040138b case on eax (0..2), jump table 0x004013c0\n\
         \x20   0, 2 -> 0x004013d0\n\
         \x20   1 -> 0x004013e0\n\
         \x20   above 2 -> 0x004013f0 (default)\n"
    );
}

#[test]
fn only_an_exclusive_owner_gives_a_map_without_evidence() {
    // Fixed images with every kind of owner, and random windows where a
    // bypass enters the jump past a varying number of starts.
    let (data, sites) = every_kind();
    let mut images = vec![(data, sites)];
    for exported_f1 in [true, false] {
        images.push((bypassed(exported_f1).build(), vec![va(0x110b)]));
    }
    let mut random = Xorshift(0x2545_f491_4f6c_dd1d);
    for _ in 0..48 {
        let starts: Vec<u32> = [0x1100, 0x1180, 0x1200, 0x1280, 0x1300]
            .into_iter()
            .filter(|_| random.next(2) == 1)
            .collect();
        let pe = windowed(&starts, random.next(4) != 0, random.next(4) != 0);
        images.push((pe.build(), vec![va(0x138b)]));
    }
    let (mut bare, mut qualified) = (0, 0);
    for (data, sites) in images {
        let claims = {
            let mut budget = Budget::default();
            let view = PeView::parse(&data, &mut budget).unwrap();
            Analysis::new(&view, &mut budget)
                .claims(&sites)
                .unwrap()
                .claims
        };
        for ((site, claim), outcome) in sites.iter().zip(&claims).zip(outcomes(&data, &sites)) {
            let text = printed(&data, &[(site.0 - BASE) as u32], None);
            let CaseOutcome::Map(map) = outcome else {
                assert!(!text.contains(" case on "), "{text}");
                continue;
            };
            let exclusive = matches!(claim.owner, OwnerClaim::Exclusive { .. });
            assert_eq!(
                text.lines().any(|line| line.starts_with("    evidence: ")),
                !exclusive,
                "{text}{claim:?}"
            );
            match map.evidence {
                CaseEvidence::Flow { .. } => assert!(exclusive, "{claim:?}"),
                CaseEvidence::NotExclusive { start, gap } => assert!(
                    matches!(claim.owner, OwnerClaim::Reached { start: s, gap: g, .. } if s == start && g == gap),
                    "{claim:?}"
                ),
                CaseEvidence::PartialFlow { .. } => {
                    assert!(matches!(claim.owner, OwnerClaim::Probable { .. }))
                }
                CaseEvidence::Unanchored { .. } => {
                    assert!(matches!(claim.owner, OwnerClaim::NotRecovered { .. }))
                }
                CaseEvidence::United { gap } => {
                    assert_eq!(gap, None);
                    assert!(matches!(claim.owner, OwnerClaim::Conflict { .. }));
                }
            }
            if exclusive {
                bare += 1;
            } else {
                qualified += 1;
            }
        }
    }
    // Both kinds of map occur, so the check is not vacuous.
    assert!(bare > 0 && qualified > 0, "{bare} {qualified}");
}

#[test]
fn a_far_jump_that_no_exact_flow_starts_is_not_presented_as_code() {
    // jmp 0x10:0x401150 (EA), reached by nothing, as data in a code section
    // decodes it.
    let mut pe = Pe::new();
    pe.code(0x1200, &[0xea, 0x50, 0x11, 0x40, 0x00, 0x10, 0x00]);
    assert_eq!(
        printed(&pe.build(), &[0x1200], None),
        "401200: no jump at 0x00401200\n"
    );
    // The same jump where an exact flow starts it.
    let mut pe = Pe::new();
    pe.export("Far", 0x1100);
    pe.code(
        0x1100,
        &[0x55, 0x8b, 0xec, 0xea, 0x50, 0x11, 0x40, 0x00, 0x10, 0x00],
    );
    let text = printed(&pe.build(), &[0x1103], None);
    assert_eq!(
        text, "401103: not a jump through a table: jmp 0x10:0x401150\n",
        "{text}"
    );
}

#[test]
fn addresses_outside_code_name_their_place() {
    let mut pe = Pe::new();
    // ff 24 85 in the data section and eb in the headers may start a jump.
    pe.data[0x10..0x13].copy_from_slice(&[0xff, 0x24, 0x85]);
    let mut data = pe.build();
    data[0x300] = 0xeb;
    assert_eq!(
        printed(&data, &[0x4010, 0x4020, 0x300], None),
        "404010: in section .data\n\
         404020: no jump at 0x00404020\n\
         400300: in the PE headers\n"
    );
}

#[test]
fn a_bound_of_one_and_a_jae_bound_give_their_maps() {
    // cmp eax, 0; ja, so one entry.
    let mut pe = Pe::new();
    pe.export("One", 0x1100);
    pe.code(
        0x1100,
        &[0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08, 0x83, 0xf8, 0x00],
    );
    short(&mut pe, 0x1109, 0x77, 0x1170);
    table_jump(&mut pe, 0x110b, 0x85, 0x1140);
    table(&mut pe, 0x1140, &[0x1150]);
    returns(&mut pe, &[0x1150, 0x1170]);
    // cmp eax, 3; jae, so three entries.
    pe.export("Above", 0x1200);
    pe.code(
        0x1200,
        &[0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08, 0x83, 0xf8, 0x03],
    );
    short(&mut pe, 0x1209, 0x73, 0x1270);
    table_jump(&mut pe, 0x120b, 0x85, 0x1240);
    table(&mut pe, 0x1240, &[0x1250, 0x1260, 0x1250]);
    returns(&mut pe, &[0x1250, 0x1260, 0x1270]);
    assert_eq!(
        printed(&pe.build(), &[0x110b, 0x120b], None),
        "0x0040110b case on eax (0..0), jump table 0x00401140\n\
         \x20   0 -> 0x00401150\n\
         \x20   above 0 -> 0x00401170 (default)\n\
         0x0040120b case on eax (0..2), jump table 0x00401240\n\
         \x20   0, 2 -> 0x00401250\n\
         \x20   1 -> 0x00401260\n\
         \x20   above 2 -> 0x00401270 (default)\n"
    );
}

#[test]
fn sub_and_dec_after_the_load_are_listed_without_labels() {
    for (steps, listed) in [
        (&[0x83, 0xe8, 0x05][..], "sub eax, 5"),
        (&[0x48, 0x83, 0xc0, 0x02][..], "dec eax; add eax, 2"),
        (
            &[0x83, 0xc0, 0x02, 0x83, 0xe8, 0x01][..],
            "add eax, 2; sub eax, 1",
        ),
    ] {
        let (pe, site) = exported(steps);
        let text = printed(&pe.build(), &[site], None);
        assert!(
            text.contains(&format!("\n    selector after {listed}\n")),
            "{text}"
        );
        assert!(!text.contains("labels"), "{text}");
        assert!(!text.contains("evidence"), "{text}");
    }
}

#[test]
fn a_target_before_the_start_is_outside_the_flow_span() {
    // Dispatch at 0x1100, whose table sends 1 to code at 0x1050, before it.
    let (mut pe, site) = exported(&[]);
    table(&mut pe, 0x1140, &[0x1150, 0x1050, 0x1150]);
    returns(&mut pe, &[0x1050]);
    let data = pe.build();
    let text = printed(&data, &[site], None);
    assert!(
        text.contains("\n    1 -> 0x00401050 (outside the flow span)\n"),
        "{text}"
    );
    let [CaseOutcome::Map(map)] = &outcomes(&data, &[va(site)])[..] else {
        panic!("no map {text}");
    };
    assert_eq!(
        map.slots
            .iter()
            .map(|slot| slot.outside_span)
            .collect::<Vec<_>>(),
        vec![false, true, false]
    );
}

/// A small generator of the property test, independent of the image.
struct Xorshift(u64);

impl Xorshift {
    fn next(&mut self, below: u32) -> u32 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % u64::from(below)) as u32
    }
}

#[test]
fn generated_maps_match_what_their_code_was_written_to_do() {
    // Each case writes a function with a random bound, a random step after
    // the load (none, add or sub) and a random table over four targets, and
    // the expected text is spelled from those choices alone.
    let mut random = Xorshift(0x9e37_79b9_7f4a_7c15);
    for _ in 0..64 {
        let bound = 1 + random.next(12);
        let step = random.next(3);
        let immediate = 1 + random.next(0x7e);
        let mut pe = Pe::new();
        pe.export("@Unit@Generated$qqrv", 0x1100);
        // push ebp; mov ebp, esp; movzx eax, byte [ebp+8]
        pe.code(0x1100, &[0x55, 0x8b, 0xec, 0x0f, 0xb6, 0x45, 0x08]);
        let (steps, listed, offset): (Vec<u8>, Option<String>, Option<i64>) = match step {
            0 => (vec![], None, None),
            1 => (
                vec![0x83, 0xc0, immediate as u8],
                Some(format!("add eax, 0x{immediate:x}")),
                Some(i64::from(immediate)),
            ),
            _ => (
                vec![0x83, 0xe8, immediate as u8],
                Some(format!("sub eax, 0x{immediate:x}")),
                None,
            ),
        };
        pe.code(0x1107, &steps);
        let cmp = 0x1107 + steps.len() as u32;
        pe.code(cmp, &[0x83, 0xf8, (bound - 1) as u8]);
        short(&mut pe, cmp + 3, 0x77, 0x1170);
        let site = cmp + 5;
        table_jump(&mut pe, site, 0x85, 0x1200);
        let targets = [0x1180u32, 0x1190, 0x11a0, 0x11b0];
        let chosen: Vec<u32> = (0..bound)
            .map(|_| targets[random.next(4) as usize])
            .collect();
        table(&mut pe, 0x1200, &chosen);
        returns(&mut pe, &targets);
        returns(&mut pe, &[0x1170]);
        let mut expected = format!(
            "0x{:08x} case on eax (0..{}), jump table 0x00401200\n",
            va(site).0,
            bound - 1
        );
        let small = |value: u32| value < 10;
        if let Some(listed) = &listed {
            // The renderer writes small immediates in decimal.
            let listed = match step {
                1 | 2 if small(immediate) => {
                    listed.replace(&format!("0x{immediate:x}"), &immediate.to_string())
                }
                _ => listed.clone(),
            };
            expected += &format!("    selector after {listed}\n");
        }
        if let Some(offset) = offset {
            expected += &format!("    labels derived as slot - {offset}, slot in parentheses\n");
        }
        let mut order: Vec<u32> = Vec::new();
        for &target in &chosen {
            if !order.contains(&target) {
                order.push(target);
            }
        }
        for target in order {
            let values: Vec<String> = (0..bound)
                .filter(|&value| chosen[value as usize] == target)
                .map(|value| match offset {
                    Some(offset) => format!("{} ({value})", i64::from(value) - offset),
                    None => value.to_string(),
                })
                .collect();
            expected += &format!(
                "    {} -> 0x{:08x}\n",
                values.join(", "),
                BASE as u32 + target
            );
        }
        expected += &format!("    above {} -> 0x00401170 (default)\n", bound - 1);
        assert_eq!(printed(&pe.build(), &[site], None), expected);
    }
}

/// The function of [`exported`] at `start` with `add eax, -0x22`, without
/// the export, so that only its prologue states it. Returns the image and
/// the RVA of the jump.
fn prologue_only(start: u32) -> (Pe, u32) {
    let mut pe = Pe::new();
    let site = prologue_function(&mut pe, start);
    (pe, site)
}

/// The function of [`prologue_only`] at `start`, and the RVA of its jump.
fn prologue_function(pe: &mut Pe, start: u32) -> u32 {
    // push ebp; mov ebp, esp; movzx eax, byte [ebp+8]; add eax, -0x22; cmp eax, 2
    pe.code(
        start,
        &[
            0x55, 0x8b, 0xec, 0x0f, 0xb6, 0x45, 0x08, 0x83, 0xc0, 0xde, 0x83, 0xf8, 0x02,
        ],
    );
    short(pe, start + 13, 0x77, start + 0x70);
    let site = start + 15;
    table_jump(pe, site, 0x85, start + 0x40);
    table(
        pe,
        start + 0x40,
        &[start + 0x50, start + 0x60, start + 0x50],
    );
    returns(pe, &[start + 0x50, start + 0x60, start + 0x70]);
    site
}

#[test]
fn a_start_found_in_the_bytes_lists_the_arithmetic_as_read_from_them() {
    // At the start of the section the decodings begin there.
    for start in [0x1100, 0x1000] {
        let (pe, site) = prologue_only(start);
        let text = printed(&pe.build(), &[site], None);
        assert!(
            text.contains(
                "\n    selector after add eax, -0x22 (read from the bytes, since the function \
                 start or flow is unverified)\n    labels derived as slot + 34, slot in \
                 parentheses\n"
            ),
            "{text}"
        );
    }
}

/// `mov dword [eax+0xec8b5590], 0xc18b9090` at 0x10fd, whose operands hold
/// the prologue `push ebp; mov ebp, esp; nop; nop; mov eax, ecx` at 0x1100,
/// then `steps; cmp eax, 2; ja; jmp [eax*4+T]`. The default ends with
/// `tail`. Returns the image and the RVA of the jump.
fn inside_operands(steps: &[u8], tail: &[u8]) -> (Pe, u32) {
    let mut pe = Pe::new();
    pe.code(
        0x10fd,
        &[0xc7, 0x80, 0x90, 0x55, 0x8b, 0xec, 0x90, 0x90, 0x8b, 0xc1],
    );
    pe.code(0x1107, steps);
    let cmp = 0x1107 + steps.len() as u32;
    pe.code(cmp, &[0x83, 0xf8, 0x02]);
    short(&mut pe, cmp + 3, 0x77, 0x1170);
    let site = cmp + 5;
    table_jump(&mut pe, site, 0x85, 0x1140);
    table(&mut pe, 0x1140, &[0x1150, 0x1160, 0x1150]);
    returns(&mut pe, &[0x1150, 0x1160]);
    pe.code(0x1170, tail);
    (pe, site)
}

const UNKNOWN_LINE: &str = "\n    the arithmetic on the selector before the cmp is unknown, since \
                            the function start or flow is unverified and the byte windows don't \
                            agree (the flow reads ";

#[test]
fn a_start_inside_an_operand_gives_no_arithmetic_and_no_labels() {
    // add eax, -0x22, and no step at all, which is no evidence that there is
    // none. An exact flow, and a flow left open by `jmp edx`.
    let readings = [
        (
            &[0x83, 0xc0, 0xde][..],
            &["add eax, -0x22"][..],
            "add eax, -0x22)\n",
        ),
        (&[], &[], "none)\n"),
    ];
    for (steps, read, shown) in readings {
        for tail in [&[0xc3][..], &[0xff, 0xe2]] {
            let (pe, site) = inside_operands(steps, tail);
            let data = pe.build();
            let text = printed(&data, &[site], None);
            assert!(text.contains(&format!("{UNKNOWN_LINE}{shown}")), "{text}");
            assert!(!text.contains("selector after"), "{text}");
            assert!(!text.contains("labels"), "{text}");
            let [CaseOutcome::Map(map)] = &outcomes(&data, &[va(site)])[..] else {
                panic!("no map");
            };
            let expected = Arithmetic::Unconfirmed {
                cause: UnknownArithmetic::RunsDisagree,
                read: read.iter().map(|&step| step.to_owned()).collect(),
            };
            assert_eq!((&map.arithmetic, map.label_offset), (&expected, None));
        }
    }
}

#[test]
fn an_export_before_the_operands_reads_the_real_arithmetic() {
    let (mut pe, site) = inside_operands(&[0x83, 0xc0, 0xde], &[0xc3]);
    pe.export("@Unit@Dispatch$qqrv", 0x10fd);
    let text = printed(&pe.build(), &[site], None);
    assert!(
        text.contains("\n    selector after add eax, -0x22\n"),
        "{text}"
    );
    assert!(!text.contains("labels"), "{text}");
}

#[test]
fn checking_the_bytes_before_a_reading_is_charged() {
    // The same function at the start of the section, where the decodings
    // begin there, and away from it, where they begin 0x20 bytes before.
    let work = |start: u32| {
        let (pe, site) = prologue_only(start);
        let data = pe.build();
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        case_maps(&mut analysis, &[va(site)]).unwrap();
        drop(analysis);
        budget.used().work
    };
    let (near, far) = (work(0x1000), work(0x1100));
    assert!(far >= near + 0x20, "{near} {far}");
}

#[test]
fn a_session_quota_never_leaves_a_reading_unchecked() {
    // The first and third readings need the check of the bytes, and the second
    // function is exported.
    let (mut pe, first) = prologue_only(0x1100);
    pe.export("@Unit@Dispatch$qqrv", 0x1200);
    let second = prologue_function(&mut pe, 0x1200);
    let third = prologue_function(&mut pe, 0x1300);
    let data = pe.build();
    let sites = [va(first), va(second), va(third)];
    let full = outcomes(&data, &sites);
    let knobs: [Knob; 2] = [
        |limits, value| limits.redecode_work = value,
        |limits, value| limits.session_work = value,
    ];
    for set in knobs {
        let (mut stopped, mut whole) = (0, 0);
        for value in (0..5_000u64).chain((5_000..100_000).step_by(1_009)) {
            let outcomes = outcomes_under(&data, &sites, |limits| set(limits, value));
            for (outcome, expected) in outcomes.iter().zip(&full) {
                let outcome = &as_searched(outcome, expected);
                if outcome == expected {
                    whole += 1;
                } else {
                    stopped += 1;
                    assert!(
                        matches!(outcome, CaseOutcome::NotAnalyzed(_)),
                        "{value}: {outcome:?}"
                    );
                }
            }
        }
        assert!(stopped > 0 && whole > 0, "{stopped} {whole}");
    }
}

#[test]
fn checking_the_readings_leaves_the_work_that_printing_charges() {
    for name in ["", &"\u{1}".repeat(200)] {
        check_that_printing_is_left_its_work(name);
    }
}

/// `name` is that of the target of two values of the first map, unless empty.
fn check_that_printing_is_left_its_work(name: &str) {
    let (mut pe, first) = prologue_only(0x1100);
    let second = prologue_function(&mut pe, 0x1200);
    if !name.is_empty() {
        pe.export(name, 0x1150);
    }
    let data = pe.build();
    let sites = [first, second].map(|rva| (format!("{:x}", va(rva).0), va(rva)));
    // The text under a parent with `work` units, when both maps are printed.
    let print = |work: u64| {
        let mut budget = Budget::new(Limits {
            work,
            ..Budget::default().limits()
        });
        let view = PeView::parse(&data, &mut budget).ok()?;
        // Quotas of their own, so that only the parent is short.
        let mut analysis = Analysis::with_session_limits(&view, &mut budget, CfgLimits::default());
        let mut out = Vec::new();
        let report = run_case(&mut out, &mut analysis, &sites).ok()?;
        let text = without_ways(&String::from_utf8(out).unwrap());
        // The report counts the maps that the budget left unchecked.
        let left = text.matches("ended before it was checked").count() as u64;
        let cause = (left > 0).then_some(Exhaustion::Cfg(CfgResource::ParentWork));
        assert_eq!((report.unchecked, report.unchecked_cause), (left, cause));
        (report.not_analyzed == 0).then_some(text)
    };
    // The smallest parent that prints both maps.
    let (mut low, mut high) = (0, Budget::default().limits().work);
    while low + 1 < high {
        let middle = low + (high - low) / 2;
        if print(middle).is_some() {
            high = middle;
        } else {
            low = middle;
        }
    }
    let unchecked = "since the budget ParentWork ended before it was checked (the flow reads add \
                     eax, -0x22)";
    assert_eq!(print(high).unwrap().matches(unchecked).count(), 2);
    // Every larger parent prints them too, as the check of the readings gets
    // the work that it needs, one reading and then the other.
    let mut checked = Vec::new();
    for work in (high..high + 16_000).step_by(16) {
        let text = print(work).unwrap_or_else(|| panic!("{work} prints no map"));
        checked.push(2 - text.matches(unchecked).count());
    }
    assert!(checked.is_sorted(), "{checked:?}");
    assert_eq!(checked.last(), Some(&2));
}

#[test]
fn a_larger_budget_never_loses_the_answer_of_repeated_sites() {
    // The same map asked 40 times, so that the work left aside for printing
    // is that of every one of them.
    let (pe, site) = prologue_only(0x1100);
    let data = pe.build();
    let sites = vec![(format!("{:x}", va(site).0), va(site)); 40];
    let answers = |work: u64| {
        let mut budget = Budget::new(Limits {
            work,
            ..Budget::default().limits()
        });
        let view = PeView::parse(&data, &mut budget).ok()?;
        let mut analysis = Analysis::with_session_limits(&view, &mut budget, CfgLimits::default());
        let mut out = Vec::new();
        let report = run_case(&mut out, &mut analysis, &sites).ok()?;
        drop(analysis);
        (report.not_analyzed == 0).then(|| budget.used().work)
    };
    let used = answers(Budget::default().limits().work).unwrap();
    let mut answered = None;
    for work in used.saturating_sub(8_000)..=used + 6_000 {
        match answers(work) {
            Some(_) => {
                answered.get_or_insert(work);
            }
            None => assert_eq!(answered, None, "no answer at {work}"),
        }
    }
    assert!(answered.is_some_and(|first| first < used));
}

#[test]
fn one_decoding_that_runs_over_the_reading_is_enough_to_leave_it_unknown() {
    let (mut pe, site) = inside_operands(&[0x83, 0xc0, 0xde], &[0xc3]);
    // `mov al, 0xb0` again and again keeps the decodings from even and from
    // odd addresses apart. One kind takes the `mov eax, imm32` at 0x10fa and
    // reaches the load at 0x1105, and the other takes its bytes as `nop` and
    // runs over the load with the instruction at 0x10fd.
    pe.code(0x10d0, &[0xb0; 0x2a]);
    pe.code(0x10fa, &[0xb8, 0x90, 0x90]);
    let text = printed(&pe.build(), &[site], None);
    assert!(text.contains(UNKNOWN_LINE), "{text}");
    assert!(!text.contains("selector after"), "{text}");
}

/// `cmp eax, 2; ja; jmp [eax*4+T]` at `cmp`, with a table of three entries and
/// its targets right after. Returns the RVA of the jump.
fn bounded(pe: &mut Pe, cmp: u32) -> u32 {
    let entries = (cmp + 0x20) & !3;
    let [first, second, default] = [0x10, 0x20, 0x30].map(|offset| entries + offset);
    pe.code(cmp, &[0x83, 0xf8, 0x02]);
    short(pe, cmp + 3, 0x77, default);
    table_jump(pe, cmp + 5, 0x85, entries);
    table(pe, entries, &[first, second, first]);
    returns(pe, &[first, second, default]);
    cmp + 5
}

#[test]
fn the_check_starts_where_the_reading_begins() {
    // `nop` up to a prologue at 0x1140, `mov al, 0xb0` thirty times, and a `mov
    // eax, imm32` at 0x117f whose operand holds `mov eax, ecx; mov edx`. The
    // decodings before the function and before its block reach the prologue,
    // and half of those before the reading run over it.
    let mut pe = Pe::new();
    pe.code(0x1100, &[0x90; 0x40]);
    pe.code(0x1140, &[0x55, 0x8b, 0xec]);
    pe.code(0x1143, &[0xb0; 60]);
    pe.code(0x117f, &[0xb8, 0x8b, 0xc1, 0xba, 0x11, 0x83, 0xc0, 0xde]);
    let site = bounded(&mut pe, 0x1187);
    let text = printed(&pe.build(), &[site], None);
    let line = format!("{UNKNOWN_LINE}add eax, -0x22)\n");
    assert!(text.contains(&line), "{text}");
    assert!(!text.contains("selector after"), "{text}");
}

#[test]
fn the_farthest_offset_of_the_check_counts() {
    // The only decoding that runs over the reading at 0x1100 begins 0x2e bytes
    // before it, with an instruction of 15 bytes, the `addr16 mov word
    // [si+disp16], imm32` behind six `ds` prefixes. Without the `addr16` the
    // decodings from the next bytes are too long, or take the SIB form of the
    // `mov` and end where `mov al, 0xb0` again and again reaches the reading.
    let mut pe = Pe::new();
    pe.export("Run", 0x10e4);
    pe.code(
        0x10d2,
        &[0x67, 0x3e, 0x3e, 0x3e, 0x3e, 0x3e, 0x3e, 0xc7, 0x84],
    );
    pe.code(0x10db, &[0xff; 6]);
    pe.code(0x10e1, &[0xb0; 0x1f]);
    // mov eax, ecx; add eax, -0x22
    pe.code(0x1100, &[0x8b, 0xc1, 0x83, 0xc0, 0xde]);
    let site = bounded(&mut pe, 0x1105);
    let data = pe.build();
    let text = printed(&data, &[site], None);
    let line = format!("{UNKNOWN_LINE}add eax, -0x22)\n");
    assert!(text.contains(&line), "{text}");
    // Without the `addr16` no decoding runs over the reading.
    pe.code(0x10d2, &[0x3e]);
    let text = printed(&pe.build(), &[site], None);
    assert!(
        text.contains("\n    selector after add eax, -0x22 (read from the bytes"),
        "{text}"
    );
}

#[test]
fn a_function_export_reads_without_the_qualifier() {
    let (mut pe, site) = prologue_only(0x1100);
    pe.export("@Unit@Run$qqrv", 0x1100);
    let text = printed(&pe.build(), &[site], None);
    assert!(
        text.contains("\n    selector after add eax, -0x22\n"),
        "{text}"
    );
}

#[test]
fn an_export_that_does_not_name_a_function_is_checked() {
    // The export points into the operands of an instruction, as at data.
    let (mut pe, site) = inside_operands(&[0x83, 0xc0, 0xde], &[0xc3]);
    pe.export("Run", 0x1100);
    let text = printed(&pe.build(), &[site], None);
    let line = format!("{UNKNOWN_LINE}add eax, -0x22)\n");
    assert!(text.contains(&line), "{text}");
    assert!(!text.contains("labels"), "{text}");
    // The export of a real function is checked too, and the bytes agree.
    let (mut pe, site) = prologue_only(0x1100);
    pe.export("Run", 0x1100);
    let text = printed(&pe.build(), &[site], None);
    assert!(
        text.contains("\n    selector after add eax, -0x22 (read from the bytes"),
        "{text}"
    );
}

#[test]
fn the_partial_flow_of_an_export_is_checked() {
    // `jmp edx` leaves the flow open.
    let (mut pe, site) = inside_operands(&[0x83, 0xc0, 0xde], &[0xff, 0xe2]);
    pe.export("@Unit@Run$qqrv", 0x1100);
    let data = pe.build();
    let text = printed(&data, &[site], None);
    let line = format!("{UNKNOWN_LINE}add eax, -0x22)\n");
    assert!(text.contains(&line), "{text}");
    assert!(!text.contains("labels"), "{text}");
    let [CaseOutcome::Map(map)] = &outcomes(&data, &[va(site)])[..] else {
        panic!("{text}");
    };
    assert!(
        matches!(map.evidence, CaseEvidence::PartialFlow { start, .. } if start == va(0x1100)),
        "{:?}",
        map.evidence
    );
}

/// The exit of a comparison that a mask replaces, `mov eax, ecx; nop; and
/// eax, 3; jmp [eax*4+T]` at 0x1100, after the prologue. Returns the image and
/// the RVA of the jump.
fn masked() -> (Pe, u32) {
    let mut pe = Pe::new();
    pe.code(
        0x1100,
        &[0x55, 0x8b, 0xec, 0x8b, 0xc1, 0x90, 0x83, 0xe0, 0x03],
    );
    table_jump(&mut pe, 0x1109, 0x85, 0x1140);
    table(&mut pe, 0x1140, &[0x1150, 0x1160, 0x1150, 0x1170]);
    returns(&mut pe, &[0x1150, 0x1160, 0x1170]);
    (pe, 0x1109)
}

#[test]
fn a_mask_from_a_start_the_image_does_not_state_takes_the_qualifier() {
    const PLAIN: &str = "\n    selector bounded by and eax, 3, without a default\n";
    const QUALIFIED: &str = "\n    selector bounded by and eax, 3, without a default (read from the \
                             bytes, since the function start or flow is unverified)\n";
    for (name, line) in [
        (None, QUALIFIED),
        (Some("Run"), QUALIFIED),
        (Some("@Unit@Run$qqrv"), PLAIN),
    ] {
        let (mut pe, site) = masked();
        if let Some(name) = name {
            pe.export(name, 0x1100);
        }
        let text = printed(&pe.build(), &[site], None);
        assert!(text.contains(line), "{name:?}: {text}");
    }
}

#[test]
fn data_after_a_call_that_does_not_return_is_read_as_code() {
    // Takes the address of L, calls Take, which is `pop edx; jmp eax`, over 40
    // bytes of data that end in 0xb8, and at L runs `mov eax, ecx; mov edx,
    // 0xdec08311; cmp eax, 2; ja; jmp [eax*4+T]`. The code jumps to L, so it
    // runs no arithmetic, and the flow reads `add eax, -0x22` out of the
    // operand of `mov edx`. An address of L in the code leaves the flow
    // partial, and the reading takes the qualifier. One in a table leaves it
    // exact, which is the limit that the README states.
    const LABEL: u32 = 0x1133;
    for in_a_table in [false, true] {
        let mut pe = Pe::new();
        pe.export("@Unit@Run$qqrv", 0x1100);
        if in_a_table {
            // mov eax, [0x1300]
            pe.code(0x1100, &[0xa1]).pointer(0x1101, 0x1300);
            pe.pointer(0x1300, LABEL);
        } else {
            // mov eax, L
            pe.code(0x1100, &[0xb8]).pointer(0x1101, LABEL);
        }
        // call 0x1400
        pe.code(0x1105, &[0xe8, 0xf6, 0x02, 0x00, 0x00]);
        pe.code(
            0x110a,
            &[0x40, 0x41, 0x42, 0x43, 0x90, 0x90, 0x90, 0x90].repeat(5),
        );
        pe.code(LABEL - 1, &[0xb8]);
        pe.code(LABEL, &[0x8b, 0xc1, 0xba, 0x11, 0x83, 0xc0, 0xde]);
        let site = bounded(&mut pe, LABEL + 7);
        pe.code(0x1400, &[0x5a, 0xff, 0xe0]);
        let text = printed(&pe.build(), &[site], None);
        let arithmetic = if in_a_table {
            "\n    selector after add eax, -0x22\n"
        } else {
            "\n    selector after add eax, -0x22 (read from the bytes, since the function start \
             or flow is unverified)\n"
        };
        assert!(text.contains(arithmetic), "{in_a_table}: {text}");
    }
}

#[test]
fn a_published_method_reads_without_the_qualifier() {
    let mut app = class_images::Package::new("app.bpl");
    let code = app.here();
    // push ebp; mov ebp, esp; movzx eax, byte [ebp+8]; add eax, -0x22;
    // cmp eax, 2; ja; jmp [eax*4+T]
    app.put(&[
        0x55, 0x8b, 0xec, 0x0f, 0xb6, 0x45, 0x08, 0x83, 0xc0, 0xde, 0x83, 0xf8, 0x02, 0x77, 0x07,
    ]);
    let site = app.put(&[0xff, 0x24, 0x85]);
    app.pointer(code + 24);
    app.put(&[0x5d, 0xc3]);
    for target in [36, 38, 36] {
        app.pointer(code + target);
    }
    app.put(&[0x5d, 0xc3, 0x5d, 0xc3]);
    app.align();
    let methods = app.here();
    app.put(&1u16.to_le_bytes());
    app.put(&10u16.to_le_bytes());
    app.pointer(code);
    app.put(&[3]);
    app.put(b"Run");
    app.align();
    app.class(class_images::Class {
        name: b"TRun",
        modern: true,
        method_table: methods,
        ..class_images::Class::default()
    });
    let text = printed(&app.build(), &[site - class_images::BASE], None);
    assert!(
        text.contains("\n    selector after add eax, -0x22\n"),
        "{text}"
    );
}

#[test]
fn a_start_that_only_a_call_gives_is_checked() {
    let mut pe = Pe::new();
    pe.export("Caller", 0x1100);
    // call 0x1200; ret
    pe.code(0x1100, &[0xe8, 0xfb, 0x00, 0x00, 0x00, 0xc3]);
    // movzx eax, byte [esp+4]; add eax, -0x22; cmp eax, 2; ja; jmp [eax*4+T]
    pe.code(
        0x1200,
        &[
            0x0f, 0xb6, 0x44, 0x24, 0x04, 0x83, 0xc0, 0xde, 0x83, 0xf8, 0x02,
        ],
    );
    short(&mut pe, 0x120b, 0x77, 0x1270);
    table_jump(&mut pe, 0x120d, 0x85, 0x1240);
    table(&mut pe, 0x1240, &[0x1250, 0x1260, 0x1250]);
    for target in [0x1250, 0x1260, 0x1270] {
        pe.code(target, &[0xc3]);
    }
    let data = pe.build();
    let text = printed(&data, &[0x120d], None);
    assert!(
        text.contains("\n    selector after add eax, -0x22 (read"),
        "{text}"
    );
    let [CaseOutcome::Map(map)] = &outcomes(&data, &[va(0x120d)])[..] else {
        panic!("{text}");
    };
    assert!(
        matches!(
            map.evidence,
            CaseEvidence::Flow { start }
                | CaseEvidence::NotExclusive { start, .. }
                | CaseEvidence::PartialFlow { start, .. }
                if start == va(0x1200)
        ),
        "{:?}",
        map.evidence
    );
}

#[test]
fn the_qualifier_and_the_line_of_what_the_flow_leaves_out_stay_apart() {
    const QUALIFIED: &str = "    selector after add eax, -0x22 (read from the bytes, since the \
                             function start or flow is unverified)\n";
    const PLAIN: &str = "    selector after add eax, -0x22\n";
    const UNFOLLOWED: &str = "    evidence: the flow of 0x00401100 does not follow the code after \
                              an interrupt or a trap, which may reach the jump with other values\n";
    // Without either line, with one of them, with the other and with both.
    for (stated, traps) in [(true, false), (false, false), (true, true), (false, true)] {
        let (mut pe, site) = if stated {
            exported(&[0x83, 0xc0, 0xde])
        } else {
            prologue_only(0x1100)
        };
        if traps {
            // The default of the comparison is `int3`.
            pe.code(0x1170, &[0xcc]);
        }
        let text = printed(&pe.build(), &[site], None);
        let arithmetic = if stated { PLAIN } else { QUALIFIED };
        let expected = if traps {
            format!("{UNFOLLOWED}{arithmetic}")
        } else {
            arithmetic.to_owned()
        };
        assert!(text.contains(&expected), "{stated} {traps}: {text}");
        assert_eq!(text.matches("    evidence:").count(), usize::from(traps));
        assert_eq!(text.matches("is unverified").count(), usize::from(!stated));
    }
}

#[test]
fn bytes_that_no_code_runs_through_count_for_nothing() {
    // The decodings start 0x20 to 0x2e bytes before the load at 0x1103. Those
    // before two bytes that decode as nothing stop there, and the others
    // reach the load.
    let (mut pe, site) = prologue_only(0x1100);
    pe.code(0x10da, &[0xff, 0xff]);
    let text = printed(&pe.build(), &[site], None);
    assert!(
        text.contains("\n    selector after add eax, -0x22 (read"),
        "{text}"
    );
    // With no decoding that reaches the load, nothing settles where it starts.
    let (mut pe, site) = prologue_only(0x1100);
    pe.code(0x10c0, &[0xff; 0x30]);
    let text = printed(&pe.build(), &[site], None);
    assert!(text.contains(UNKNOWN_LINE), "{text}");
    assert!(!text.contains("labels"), "{text}");
}

/// A switch in a function that only its caller tells about, after the
/// constants of another.
fn called_switch() -> (Pe, u32) {
    // add eax, -0x22
    let (mut pe, site) = exported(&[0x83, 0xc0, 0xde]);
    pe.exports.clear();
    // Constants that end as no function does, and a call to 0x1100.
    pe.code(0x10f5, b"\x0aABCDEFGHIJ");
    pe.code(0x1180, &[0xe8, 0x7b, 0xff, 0xff, 0xff, 0xc3]);
    (pe, site)
}

/// The output of one site and its report, under a parent with `work` units or
/// a session with `session` units, `None` when the command fails.
fn answered(data: &[u8], site: u32, work: u64, session: u64) -> Option<(String, CaseReport)> {
    let mut budget = Budget::new(Limits {
        work,
        ..Budget::default().limits()
    });
    let view = PeView::parse(data, &mut budget).ok()?;
    // Quotas of their own, so that each one is short alone.
    let limits = CfgLimits {
        session_work: session,
        ..CfgLimits::default()
    };
    let mut analysis = Analysis::with_session_limits(&view, &mut budget, limits);
    let mut out = Vec::new();
    let sites = [(format!("{:x}", va(site).0), va(site))];
    let report = run_case(&mut out, &mut analysis, &sites).ok()?;
    Some((without_ways(&String::from_utf8(out).ok()?), report))
}

/// The second examination comes after the first answer and takes its place
/// only when it fits. With less than it needs, the map that no flow anchors
/// stays, and counts as not checked against the flow that may hold the site.
#[test]
fn a_session_too_small_for_the_second_examination_keeps_the_first_answer() {
    let (pe, site) = called_switch();
    let data = pe.build();
    let all = Budget::default().limits().work;
    let full = answered(&data, site, all, CfgLimits::default().session_work)
        .unwrap()
        .0;
    let (mut first, mut answered_once) = (0, false);
    for step in 0..2000 {
        let (text, report) = answered(&data, site, all, step * 16).unwrap();
        if text.contains("evidence: unanchored") {
            first += 1;
            answered_once = true;
            assert_eq!(
                (report.unchecked, report.unchecked_cause),
                (1, Some(Exhaustion::Cfg(CfgResource::SessionWork))),
                "{step}"
            );
        } else if text == full {
            answered_once = true;
            assert_eq!(report.unchecked, 0, "{step}");
        } else {
            assert!(text.contains("not analyzed"), "{step}: {text}");
            assert_eq!(report.not_analyzed, 1, "{step}");
            assert!(!answered_once, "{step}: {text}");
        }
        if text == full {
            break;
        }
    }
    assert!(first > 0 && answered_once);
    assert!(full.contains("only a call or a jump says"), "{full}");
}

/// A new map whose reading the parent cannot check leaves the first answer:
/// no cut of the parent gives the map of the flow without its arithmetic, and
/// the report says when the first answer is short.
#[test]
fn a_parent_too_small_to_check_the_new_map_keeps_the_first_answer() {
    let (pe, site) = called_switch();
    let data = pe.build();
    let session = CfgLimits::default().session_work;
    let run = |work: u64| answered(&data, site, work, session);
    // The smallest parent that answers.
    let (mut low, mut high) = (0, Budget::default().limits().work);
    while low + 1 < high {
        let middle = low + (high - low) / 2;
        if run(middle).is_some() {
            high = middle;
        } else {
            low = middle;
        }
    }
    let full = run(Budget::default().limits().work).unwrap().0;
    assert!(full.contains("only a call or a jump says"), "{full}");
    let mut complete = false;
    for work in (high..high + 20_000).step_by(8) {
        let Some((text, report)) = run(work) else {
            continue;
        };
        if text == full {
            complete = true;
        } else {
            assert!(
                text.contains("evidence: unanchored") || text.contains("not analyzed"),
                "{work}: {text}"
            );
            assert_eq!(report.unchecked + report.not_analyzed, 1, "{work}: {text}");
        }
        assert!(
            !text.contains("ended before it was checked"),
            "{work}: {text}"
        );
    }
    assert!(complete);
}

/// A quota that ends at the reading of the bytes leaves the site without an
/// answer, and the second examination may still have room for the flow of its
/// function where that of a larger one was. Only a map answers the site then,
/// since the bytes may give one that a flow without a map does not replace.
#[test]
fn only_a_map_takes_the_place_of_an_answer_that_a_quota_stopped() {
    type Change = fn(&mut Pe);
    // What makes the flow refuse the table, and whether it gives a map.
    let images: [(Change, bool); 3] = [
        (|_| (), true),
        // The default case runs the jump again, with any selector.
        (|pe| short(pe, 0x1170, 0xeb, 0x110f), false),
        // A case jumps through a table inside the first one, and without the
        // first nothing reaches the second, so no round settles them.
        (
            |pe| {
                pe.code(0x1150, &[0x83, 0xf8, 0x01]);
                short(pe, 0x1153, 0x77, 0x1170);
                table_jump(pe, 0x1155, 0x85, 0x1144);
            },
            false,
        ),
    ];
    for (change, bounded) in images {
        let (mut pe, site) = called_dispatch();
        change(&mut pe);
        // push ebp; mov ebp, esp; many times je to the next one; pop ebp; ret
        let mut large = vec![0x55, 0x8b, 0xec];
        large.extend_from_slice(&[0x74, 0x00].repeat(115));
        large.extend_from_slice(&[0x5d, 0xc3]);
        pe.export("Large", 0x1000).code(0x1000, &large);
        let data = pe.build();
        let run = |memory_bytes: u64| {
            let mut budget = Budget::new(Limits {
                memory_bytes,
                ..Limits::default()
            });
            let view = PeView::parse(&data, &mut budget).ok()?;
            let limits = CfgLimits::default();
            let mut analysis = Analysis::with_session_limits(&view, &mut budget, limits);
            let sites = [("site".to_owned(), va(site))];
            let mut out = Vec::new();
            let report = run_case(&mut out, &mut analysis, &sites).ok()?;
            drop(analysis);
            Some((
                without_ways(&String::from_utf8(out).ok()?),
                report,
                budget.used(),
            ))
        };
        let (full, _, used) = run(Limits::default().memory_bytes).unwrap();
        assert_eq!(full.contains("evidence: unanchored"), !bounded, "{full}");
        // The runs that a quota stopped, by whether the site has a map.
        let mut stopped = [0, 0];
        for step in 0..256 {
            let memory = used.memory_bytes * step / 256;
            let Some((text, report, _)) = run(memory) else {
                continue;
            };
            let map = text.contains(" case on ");
            assert!(map || text.contains("not analyzed"), "{memory}: {text}");
            assert_eq!(report.not_analyzed, u64::from(!map), "{memory}: {text}");
            if report.stopped_at.is_some() {
                stopped[usize::from(map)] += 1;
            }
        }
        // The second examination answers some of them when the flow has a map.
        assert_eq!(stopped.map(|count| count > 0), [true, bounded], "{full}");
    }
}

#[test]
fn a_map_from_a_start_that_only_a_call_gives_says_so() {
    // add eax, -0x22
    let (mut pe, site) = exported(&[0x83, 0xc0, 0xde]);
    pe.exports.clear();
    // Constants that end as no function does, and a call to 0x1100.
    pe.code(0x10f5, b"\x0aABCDEFGHIJ");
    pe.code(0x1180, &[0xe8, 0x7b, 0xff, 0xff, 0xff, 0xc3]);
    let text = printed(&pe.build(), &[site], None);
    assert!(
        text.starts_with(
            "0x0040110f case on eax (0..2), jump table 0x00401140\n\
             \x20   evidence: only a call or a jump says that a function starts at 0x00401100\n\
             \x20   selector after add eax, -0x22 (read from the bytes, since the function \
             start or flow is unverified)\n"
        ),
        "{text}"
    );
}

/// The line that says a start needs its caller, for the start at `rva`.
fn only_called(rva: u32) -> String {
    format!(
        "    evidence: only a call or a jump says that a function starts at 0x{:08x}\n",
        va(rva).0
    )
}

/// A switch in a function that only its caller tells about, at `0x1100`, with
/// its jump at `0x110f`.
fn called_dispatch() -> (Pe, u32) {
    let (mut pe, site) = exported(&[0x83, 0xc0, 0xde]);
    pe.exports.clear();
    // Constants that end as no function does, and a call to 0x1100.
    pe.code(0x10f5, b"\x0aABCDEFGHIJ");
    pe.code(0x1180, &[0xe8, 0x7b, 0xff, 0xff, 0xff, 0xc3]);
    (pe, site)
}

#[test]
fn a_map_from_a_partial_flow_of_a_called_start_says_both() {
    let (mut pe, site) = called_dispatch();
    // `jmp eax` in place of the default return.
    pe.code(0x1170, &[0xff, 0xe0]);
    let text = printed(&pe.build(), &[site], None);
    let mut lines = text.split_inclusive('\n').skip(1);
    let partial = lines.next().unwrap();
    assert!(
        partial.starts_with("    evidence: flow is partial (")
            && partial.ends_with("from the flow of 0x00401100\n"),
        "{text}"
    );
    assert_eq!(lines.next(), Some(&*only_called(0x1100)), "{text}");
}

/// A start that does not hold the site and may still reach it keeps the owner
/// from being exclusive. Only the starts that need their caller are said to.
#[test]
fn a_map_from_a_called_start_that_is_not_exclusive_says_so_of_each_called_start() {
    for called in [false, true] {
        let (mut pe, site) = called_dispatch();
        // push ebp; mov ebp, esp; jmp eax
        pe.code(0x10c0, &[0x55, 0x8b, 0xec, 0xff, 0xe0]);
        if called {
            pe.code(0x10bc, b"\x03ABC");
            let rel = 0x10c0u32.wrapping_sub(0x118b);
            pe.code(0x1186, &[0xe8])
                .code(0x1187, &rel.to_le_bytes())
                .code(0x118b, &[0xc3]);
            pe.code(0x1185, &[0x90]);
        } else {
            pe.export("Other", 0x10c0);
        }
        let text = printed(&pe.build(), &[site], None);
        let mut expected = format!(
            "    evidence: reached from 0x00401100, not proven exclusive (the flow of \
             0x004010c0 is not settled)\n{}",
            only_called(0x1100)
        );
        if called {
            expected.push_str(&only_called(0x10c0));
        }
        expected.push_str("    selector after ");
        let rest = text.split_once('\n').unwrap().1;
        assert!(rest.starts_with(&expected), "{called}: {text}");
    }
}

/// The refusal of a partial flow names the flow, and says of its start what a
/// map says.
#[test]
fn a_refusal_from_a_partial_flow_of_a_called_start_says_so() {
    let mut pe = Pe::new();
    pe.export("F", 0x1000);
    // call 0x1040; ret
    pe.code(0x1000, &[0xe8, 0x3b, 0x00, 0x00, 0x00, 0xc3]);
    pe.code(0x103c, &[0x11, 0x22, 0x33, 0x44]);
    // push ebp; mov ebp, esp; mov edx, [eax]; call [edx+0x10]; jmp
    pe.code(0x1040, &[0x55, 0x8b, 0xec, 0x8b, 0x10, 0xff, 0x52, 0x10]);
    table_jump(&mut pe, 0x1048, 0x85, 0x1060);
    let targets = [0x1080, 0x1084, 0x1088, 0x108c];
    table(&mut pe, 0x1060, &targets);
    returns(&mut pe, &targets);
    let text = printed(&pe.build(), &[0x1048], None);
    let lines: Vec<&str> = text.split_inclusive('\n').collect();
    assert!(
        lines.len() == 3
            && lines[1].starts_with("    evidence: flow is partial (")
            && lines[1].ends_with("from the flow of 0x00401040\n")
            && lines[2] == only_called(0x1040),
        "{text}"
    );
}

/// A jump planted elsewhere names constants that read as a prologue and the
/// opcodes of `mov dword [disp32], imm32`, whose flow holds the switch inside
/// that instruction. The site answers as without the jump.
#[test]
fn a_false_start_that_engulfs_a_switch_denies_no_instruction() {
    let image = |planted: bool| {
        let mut pe = Pe::new();
        pe.export("Dispatch", 0x1000);
        // push ebp; mov ebp, esp; mov eax, [ebp+8]; jmp eax
        pe.code(0x1000, &[0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08, 0xff, 0xe0]);
        pe.code(0x101c, &[0x11, 0x22, 0x33, 0x44]);
        // push ebp; mov ebp, esp; mov dword [disp32], imm32
        pe.code(0x1020, &[0x55, 0x8b, 0xec, 0xc7, 0x05, 0x00]);
        table_jump(&mut pe, 0x1026, 0x85, 0x1060);
        pe.code(0x102d, &[0x5d, 0xc3]);
        table(&mut pe, 0x1060, &[0x1080, 0x1084]);
        returns(&mut pe, &[0x1080, 0x1084]);
        if planted {
            let rel = 0x1020u32.wrapping_sub(0x1049);
            pe.code(0x1044, &[0xe9]).code(0x1045, &rel.to_le_bytes());
        }
        pe.build()
    };
    let plain = printed(&image(false), &[0x1026], None);
    assert!(plain.starts_with("401026: no cmp and ja"), "{plain}");
    assert_eq!(printed(&image(true), &[0x1026], None), plain);
}

/// The name of a target is paid for as it is read and as it is shown, each
/// time that a map shows it, and a map shows it once.
#[test]
fn the_name_of_a_target_is_paid_for_each_time_it_is_shown() {
    let used = |name: &str, times: usize| {
        let (mut pe, site) = prologue_only(0x1100);
        pe.export(name, 0x1150);
        let data = pe.build();
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        let mut out = Vec::new();
        let sites = vec![(format!("{:x}", va(site).0), va(site)); times];
        run_case(&mut out, &mut analysis, &sites).unwrap();
        drop(analysis);
        (
            budget.used(),
            without_ways(&String::from_utf8(out).unwrap()),
        )
    };
    let shown = |name: &str| {
        let ((once, text), (twice, again)) = (used(name, 1), used(name, 2));
        assert_eq!(again, text.repeat(2));
        let length = text.lines().map(str::len).max().unwrap() as u64;
        let work = twice.work - once.work;
        (work, twice.memory_bytes - once.memory_bytes, length)
    };
    let short = shown("a");
    for bytes in [1_000, 3_000u64] {
        let long = shown(&"\u{1}".repeat(bytes as usize));
        assert!(long.2 > 4 * bytes);
        assert_eq!(long.0 - short.0, 5 * bytes - 2);
        assert_eq!(long.1 - short.1, 4 * bytes - 1);
    }
}

/// A quota that ends at the name of a target leaves no part of its line.
#[test]
fn a_quota_at_the_name_of_a_target_ends_at_a_line() {
    let (mut pe, site) = prologue_only(0x1100);
    pe.export(&"\u{1}".repeat(3_000), 0x1150);
    let data = pe.build();
    let sites = [(String::new(), va(site))];
    let run = |work: u64| {
        let mut budget = Budget::new(Limits {
            work,
            ..Budget::default().limits()
        });
        let view = PeView::parse(&data, &mut budget).ok()?;
        let mut analysis = Analysis::with_session_limits(&view, &mut budget, CfgLimits::default());
        let mut out = Vec::new();
        let ended = run_case(&mut out, &mut analysis, &sites).is_err();
        drop(analysis);
        Some((
            ended,
            without_ways(&String::from_utf8(out).unwrap()),
            budget.used().work,
        ))
    };
    // The least work that shows the targets. What comes after is the search for
    // other ways in.
    let (mut less, mut whole) = (0, run(Budget::default().limits().work).unwrap().2);
    while less + 1 < whole {
        let middle = less + (whole - less) / 2;
        if run(middle).is_some_and(|(_, text, _)| text.contains(" -> ")) {
            whole = middle;
        } else {
            less = middle;
        }
    }
    let mut cut = 0;
    for work in (whole - 16_000..whole).step_by(250) {
        let (ended, text, _) = run(work).unwrap();
        if ended {
            assert!(text.ends_with('\n') && !text.contains(" -> "), "{text}");
            cut += 1;
        }
    }
    assert!(cut > 50, "{cut}");
}

/// The memory that ends when the sites are put by flow is a quota, as that of a
/// flow is, and not a failure of the flows.
#[test]
fn the_memory_that_ends_at_the_order_of_the_flows_is_a_quota() {
    // Many jumps of one flow, so that their order takes more memory than what
    // reading the last of them needs for a while.
    const JUMPS: u32 = 600;
    let mut pe = Pe::new();
    pe.code(0x1000, &[0x55, 0x8b, 0xec]);
    let mut sites = Vec::new();
    for at in 0..JUMPS {
        // test al, 1; je the next one; jmp [eax*4+table]
        let rva = 0x1003 + 11 * at;
        pe.code(rva, &[0xa8, 0x01, 0x74, 0x07, 0xff, 0x24, 0x85]);
        pe.code(rva + 7, &(va(0x2f00).0 as u32).to_le_bytes());
        sites.push(va(rva + 4));
    }
    pe.code(0x1003 + 11 * JUMPS, &[0x5d, 0xc3]);
    let data = pe.build();
    let run = |memory_bytes| {
        let mut budget = Budget::new(Limits {
            memory_bytes,
            ..Limits::default()
        });
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::with_session_limits(&view, &mut budget, CfgLimits::default());
        let stop = case_maps(&mut analysis, &sites).map(|report| report.stopped_at);
        drop(analysis);
        (stop, budget.used().memory_bytes)
    };
    let (stop, used) = run(Limits::default().memory_bytes);
    assert_eq!(stop.unwrap(), None);
    let mut cut = 0;
    for memory_bytes in (used / 2..used).step_by(1_024) {
        match run(memory_bytes).0 {
            Ok(None) => {}
            Ok(Some((site, cause))) => {
                assert_eq!(site, sites[0]);
                assert_eq!(cause, Exhaustion::Cfg(CfgResource::ParentMemory));
                cut += 1;
            }
            Err(error) => assert!(!matches!(error, AnalysisError::Flow(_)), "{error:?}"),
        }
    }
    assert!(cut > 0);
}
