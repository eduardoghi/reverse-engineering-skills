#![forbid(unsafe_code)]

//! The `case` maps of synthetic jumps, structural, read from the bytes, and
//! refused, with the text the command prints.

use bpl_xref::analysis::Analysis;
use bpl_xref::case::{
    Arithmetic, CaseEvidence, CaseOutcome, UnknownArithmetic, case_maps, parse_site, run_case,
};
use bpl_xref::cfg::{CfgLimits, CfgResource, UnresolvedReason};
use bpl_xref::claim::{Gap, OwnerClaim, Weakness};
use bpl_xref::locate::Exhaustion;
use bpl_xref::{Budget, PeView, Va};

#[path = "support/locate_images.rs"]
mod locate_images;
use locate_images::*;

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
    pe.export("Dispatch", 0x1100);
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
    String::from_utf8(out).unwrap()
}

fn outcomes(data: &[u8], sites: &[Va]) -> Vec<CaseOutcome> {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    case_maps(&mut analysis, sites).unwrap().outcomes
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
    pe.export("Mask", 0x1100);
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
         \x20   evidence: unanchored, read from the bytes before the jump, since no recovered \
         code covers it\n\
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
        text.starts_with("40120b: no recovered code covers this address"),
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
         \x20   evidence: unanchored, read from the bytes before the jump, since no recovered \
         code covers it\n\
         \x20   0, 3 -> 0x00401260\n\
         \x20   1, 2 -> 0x00401250\n\
         \x20   above 3 -> 0x00401270 (default)\n\
         401305: no recovered code covers this address\n"
    );
}

#[test]
fn an_unrelocated_unanchored_table_gives_no_map() {
    let (mut pe, site) = unanchored(&[]);
    pe.relocations.retain(|&rva| rva != 0x1244);
    pe.relocations.push(0x1300);
    let text = printed(&pe.build(), &[site], None);
    assert!(
        text.starts_with("401208: no recovered code covers this address"),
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
            "40120f: no recovered code covers this address"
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

/// Sites of every kind of answer, a structural map with labels, a mask, a
/// map read from the bytes, two owners that disagree, an address that
/// starts no jump, an address in table data and one past the code.
fn every_kind() -> (Vec<u8>, Vec<Va>) {
    let (mut pe, site) = exported(&[0x83, 0xc0, 0xde]);
    pe.export("F1", 0x1300);
    pe.export("F2", 0x1280);
    pe.code(
        0x1300,
        &[0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08, 0x83, 0xf8, 0x02],
    );
    short(&mut pe, 0x1309, 0x77, 0x1370);
    table_jump(&mut pe, 0x130b, 0x85, 0x1340);
    table(&mut pe, 0x1340, &[0x1350, 0x1360, 0x1350]);
    returns(&mut pe, &[0x1350, 0x1360, 0x1370]);
    pe.code(
        0x1280,
        &[0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08, 0x85, 0xc0, 0x0f, 0x84],
    );
    pe.code(0x128a, &(0x130b_i32 - 0x128e).to_le_bytes());
    pe.code(0x128e, &[0x5d, 0xc3]);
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
    let sites = [site, 0x130b, 0x1409, 0x1608, 0x1100, 0x1140, 0x1fff, 0x1700];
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
        .outcomes
        .iter()
        .filter(|outcome| matches!(outcome, CaseOutcome::NotAnalyzed(_)))
        .count() as u64;
    assert_eq!(missing, report.not_analyzed, "{report:?}");
    assert_eq!(missing > 0, report.stopped_at.is_some(), "{report:?}");
    report.outcomes
}

/// Sets one quota of the session limits.
type Knob = fn(&mut CfgLimits, u64);

#[test]
fn a_smaller_quota_only_turns_answers_into_not_analyzed() {
    let (data, sites) = every_kind();
    let full = outcomes_under(&data, &sites, |_| {});
    let count = |pattern: fn(&CaseOutcome) -> bool| full.iter().filter(|o| pattern(o)).count();
    assert_eq!(count(|o| matches!(o, CaseOutcome::Map(_))), 3, "{full:?}");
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
                assert!(
                    outcome == whole || matches!(outcome, CaseOutcome::NotAnalyzed(_)),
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
        let CaseOutcome::Map(map) = &report.outcomes[0] else {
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
                .outcomes
                .iter()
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
        assert_eq!(work(entries, 10) - none, 10, "{entries}");
        assert_eq!(work(entries, 60) - none, 60, "{entries}");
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

/// Every run of the window pays for the instructions that it joins and for
/// the walk back from the jump.
#[test]
fn a_run_without_a_flow_pays_for_each_of_its_instructions() {
    // Before the `steps` come prefixes, which no run crosses.
    let work = |steps: usize| {
        let mut code = vec![0xf0; 0x40];
        code.extend(vec![0x90; steps]);
        code.extend([0x83, 0xf8, 0x02]);
        let mut pe = Pe::new();
        pe.code(0x1200, &code);
        let ja = 0x1200 + code.len() as u32;
        short(&mut pe, ja, 0x77, 0x1290);
        table_jump(&mut pe, ja + 2, 0x85, 0x1280);
        table(&mut pe, 0x1280, &[0x1290, 0x1292, 0x1290]);
        returns(&mut pe, &[0x1290, 0x1292]);
        work_of_the_last(&pe, &[], ja + 2)
    };
    // The step `i` starts a run of `i` steps and of the bound, which pays each
    // of them twice. All else is the same for every step.
    let runs = |steps: u64| steps * (steps + 1);
    let straight = runs(20) - 2 * runs(10);
    assert_eq!(work(20) + work(0), 2 * work(10) + straight);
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
    let data = bypassed(true).build();
    assert_eq!(
        printed(&data, &[0x110b], None),
        "40110b: owners disagree (0x00401100 or 0x00401000)\n"
    );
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
        pe.export("Generated", 0x1100);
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
