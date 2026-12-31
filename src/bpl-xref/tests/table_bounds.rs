#![forbid(unsafe_code)]

//! What bounds a jump table, from the bytes to the answers of the commands.
//!
//! The limit of a selector is the size of its table only when the program can
//! reach every value below it. A mask below a tighter test, the width of a
//! narrow register and a chain that another transfer enters all fall short of
//! that. A table read with too many entries takes the code after it for data,
//! and `calls` then drops true sites there.

use bpl_xref::analysis::Analysis;
use bpl_xref::case::{
    CaseEvidence, CaseMap, CaseOptions, CaseOutcome, case_maps, case_maps_with, run_case,
};
use bpl_xref::cfg::{
    CfgBudget, CfgLimits, CfgResource, FlowCache, FlowOptions, MAX_BOUND_CHAIN, Unfollowed,
    UnresolvedReason,
};
use bpl_xref::claim::Weakness;
use bpl_xref::code_index::CodeIndex;
use bpl_xref::fingerprint::{Cause, Fingerprint, Fingerprinter};
use bpl_xref::locate::Exhaustion;
use bpl_xref::{
    Budget, CallsOptions, ClassIndex, ExportTable, ImportTable, PeView, Va, calls_command,
};

#[path = "support/held_addresses.rs"]
mod held_addresses;
#[path = "support/locate_images.rs"]
mod locate_images;
#[path = "support/ways_text.rs"]
mod ways_text;
use locate_images::*;
use ways_text::without_ways;

/// With the second pass or without it.
fn passes(again: bool) -> CaseOptions {
    CaseOptions {
        again,
        ..CaseOptions::default()
    }
}

const START: u32 = 0x1180;
const END: u32 = 0x11d0;
const CALLEE: u32 = 0x11e0;
const BODIES: u32 = 0x1200;
const TABLE: u32 = 0x1300;
/// `and eax, 7`.
const MASK: &str = "83e007";
/// `ja rel8`.
const JA: u8 = 0x77;

fn va(rva: u32) -> Va {
    Va(BASE + u64::from(rva))
}

/// Code written from one address on.
struct Code<'p> {
    pe: &'p mut Pe,
    at: u32,
}

impl Code<'_> {
    fn bytes(&mut self, bytes: &[u8]) -> &mut Self {
        self.pe.code(self.at, bytes);
        self.at += bytes.len() as u32;
        self
    }

    /// Bytes given as pairs of hexadecimal digits, with spaces between
    /// instructions.
    fn raw(&mut self, digits: &str) -> &mut Self {
        let digits: Vec<char> = digits.chars().filter(|digit| *digit != ' ').collect();
        let bytes: Vec<u8> = digits
            .chunks(2)
            .map(|pair| u8::from_str_radix(&String::from_iter(pair), 16).unwrap())
            .collect();
        self.bytes(&bytes)
    }

    /// `jcc rel8` or `jmp rel8`.
    fn short(&mut self, opcode: u8, target: u32) -> &mut Self {
        let delta = i64::from(target) - i64::from(self.at + 2);
        self.bytes(&[opcode, i8::try_from(delta).unwrap() as u8])
    }

    /// `call rel32` or `jmp rel32`.
    fn near(&mut self, opcode: u8, target: u32) -> &mut Self {
        let delta = target.wrapping_sub(self.at + 5).to_le_bytes();
        self.bytes(&[opcode]).bytes(&delta)
    }

    /// `jmp [eax*4 + TABLE]`. Returns its address.
    fn dispatch(&mut self) -> u32 {
        let site = self.at;
        self.raw("ff2485")
            .bytes(&(va(TABLE).0 as u32).to_le_bytes());
        site
    }
}

/// An image without relocations, with `entries` entries in the address table
/// and what `write` puts at `START`, which returns the jump.
fn program(entries: u32, write: impl FnOnce(&mut Code<'_>) -> u32) -> (Pe, u32) {
    let mut pe = Pe::new();
    let site = write(&mut Code {
        pe: &mut pe,
        at: START,
    });
    for entry in 0..entries {
        let target = va(BODIES + entry % 8).0 as u32;
        pe.code(TABLE + 4 * entry, &target.to_le_bytes());
    }
    pe.code(BODIES, &[0xc3; 8]);
    pe.code(END, &[0xc3]);
    pe.code(CALLEE, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    (pe, site)
}

/// What `case` says about a jump. `again` asks a flow for the bound of a
/// region when its chain gives none.
fn asked(data: &[u8], site: u32, again: bool) -> CaseOutcome {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let report = case_maps_with(&mut analysis, &[va(site)], passes(again)).unwrap();
    report.outcomes().next().unwrap().clone()
}

/// What the chain before the jump alone gives.
fn outcome(data: &[u8], site: u32) -> CaseOutcome {
    asked(data, site, false)
}

/// Selector values of the map of [`outcome`], `None` when there is none.
fn values(data: &[u8], site: u32) -> Option<u32> {
    match outcome(data, site) {
        CaseOutcome::Map(map) => Some(map.bound),
        CaseOutcome::Refused { reason, .. } => {
            assert_eq!(reason, UnresolvedReason::JumpTableAmbiguousBound);
            None
        }
        CaseOutcome::NotRecovered { .. }
        | CaseOutcome::NotAnalyzed(Exhaustion::Cfg(CfgResource::BoundSearch)) => None,
        other => panic!("{other:?}"),
    }
}

/// [`values`] for the jump of a function that the image exports, so that its
/// flow answers, and for the same bytes where no flow covers them, so that
/// the runs decoded before the jump do.
fn in_a_flow_and_in_bytes(
    entries: u32,
    write: impl Fn(&mut Code<'_>) -> u32,
) -> (Option<u32>, Option<u32>) {
    let (mut pe, site) = program(entries, write);
    let bytes = values(&pe.build(), site);
    pe.export("Dispatch", START);
    (values(&pe.build(), site), bytes)
}

#[test]
fn a_mask_gives_the_table_only_when_every_value_it_admits_may_reach_it() {
    // What runs from the entry to `and eax, 7; jmp [eax*4 + TABLE]`. The bytes
    // alone show no entry, so they never give the table of a mask.
    let free = [
        ("", ""),
        ("mov eax, ecx", "8bc1"),
        ("mov ecx, edx; mov eax, ecx", "8bca 8bc1"),
        ("movzx eax, cl", "0fb6c1"),
        ("movsx eax, cx", "0fbfc1"),
        ("add eax, 5", "83c005"),
        ("sub eax, 5", "83e805"),
        ("inc eax", "40"),
        ("dec eax", "48"),
        ("neg eax", "f7d8"),
        ("not eax", "f7d0"),
        ("lea eax, [ecx + 1]", "8d4101"),
        ("shr eax, 0x1c", "c1e81c"),
        ("sar eax, 1", "d1f8"),
        ("movzx eax, cl; shr eax, 4", "0fb6c1 c1e804"),
        ("mov ecx, 1", "b901000000"),
        ("cmp ecx, 1", "83f901"),
        ("mov ecx, [ebx]", "8b0b"),
    ];
    for (text, before) in free {
        assert_eq!(
            in_a_flow_and_in_bytes(8, |code| code.raw(before).raw(MASK).dispatch()),
            (Some(8), None),
            "{text}"
        );
    }
    let limited = [
        ("mov eax, 3", "b803000000"),
        ("xor eax, eax", "33c0"),
        ("pop eax", "58"),
        ("xchg eax, ecx", "91"),
        ("cdq; idiv ecx", "99 f7f9"),
        ("mov ah, cl", "8ae1"),
        ("movzx eax, ah", "0fb6c4"),
        ("mov al, cl", "8ac1"),
        // The stack pointer is a multiple of four.
        ("mov eax, esp", "8bc4"),
        ("lea eax, [esp + 8]", "8d442408"),
        ("setb al", "0f92c0"),
        // Steps after which some pattern of the low bits may be missing.
        ("and eax, 5", "83e005"),
        ("or eax, 1", "83c801"),
        ("add eax, eax", "03c0"),
        ("shl eax, 1", "d1e0"),
        ("lea eax, [eax + eax]", "8d0400"),
        ("cmovb eax, ecx", "0f42c1"),
        // A test without a branch.
        ("bound eax, [ecx]", "6201"),
        // Values without a bit above the ones that the mask keeps.
        ("shr eax, 0x1d", "c1e81d"),
        ("movzx eax, cl; shr eax, 5", "0fb6c1 c1e805"),
    ];
    for (text, before) in limited {
        assert_eq!(
            in_a_flow_and_in_bytes(8, |code| code.raw(before).raw(MASK).dispatch()),
            (None, None),
            "{text}"
        );
    }
}

#[test]
fn an_instruction_that_hands_the_control_over_between_the_bound_and_the_jump_refuses_the_table() {
    // By the access that the decoder lists, `ebp` stays as it was in all.
    let handing = [
        ("hlt", "f4"),
        ("out dx, al", "ee"),
        ("out 0x80, al", "e680"),
        ("cli", "fa"),
        ("invd", "0f08"),
        ("mov cr3, ecx", "0f22d9"),
        ("bound ecx, [ebx]", "620b"),
        ("getsec", "0f37"),
        ("enclu", "0f01d7"),
        ("vmfunc", "0f01d4"),
        ("montmul", "f30fa6c0"),
        ("rep xsha1", "f30fa6c8"),
        ("rep xsha256", "f30fa6d0"),
        ("rep xsha512, the other encoding", "f30fa6d8"),
        ("rep xsha512", "f30fa6e0"),
        ("rep ccs_hash", "f30fa6e8"),
        ("the undocumented f3 0f a6 f0", "f30fa6f0"),
        ("the undocumented f3 0f a6 f8", "f30fa6f8"),
        ("xstore", "0fa7c0"),
        ("rep xstore, the other encoding", "f30fa7f8"),
        ("rep xcryptecb", "f30fa7c8"),
        ("rep xcryptcbc", "f30fa7d0"),
        ("rep xcryptctr", "f30fa7d8"),
        ("rep xcryptcfb", "f30fa7e0"),
        ("rep xcryptofb", "f30fa7e8"),
        ("rep ccs_encrypt", "f30fa7f0"),
    ];
    let bounded = |between: &str| {
        // cmp ebp, 7; ja END; `between`; mov eax, ebp; jmp [eax*4 + TABLE].
        let after = in_a_flow_and_in_bytes(8, |code| {
            code.raw("83fd07").short(JA, END).raw(between);
            code.raw("8bc5").dispatch()
        });
        // The same with `between` right after the comparison.
        let before = in_a_flow_and_in_bytes(8, |code| {
            code.raw("83fd07").raw(between).short(JA, END);
            code.raw("8bc5").dispatch()
        });
        // mov ebp, ecx; and ebp, 7; `between`; mov eax, ebp; jmp.
        let masked = in_a_flow_and_in_bytes(8, |code| {
            code.raw("8be9 83e507").raw(between).raw("8bc5").dispatch()
        });
        (after, before, masked)
    };
    let table = (Some(8), Some(8));
    assert_eq!(bounded("90"), (table, table, (Some(8), None)));
    assert_eq!(bounded("0f31").0, table, "rdtsc");
    let none = (None, None);
    for (text, between) in handing {
        assert_eq!(bounded(between), (none, none, none), "{text}");
    }
}

/// Checks that neither `div` nor `idiv`, written between `before` and
/// `mov eax, ecx; and eax, 7`, lets the mask give the table.
fn check_divisions(before: &str, divisions: [&str; 2]) {
    for division in divisions {
        let write = |code: &mut Code<'_>| {
            code.raw(before).raw(division).raw("8bc1");
            code.raw(MASK).dispatch()
        };
        assert_eq!(in_a_flow_and_in_bytes(8, write), (None, None), "{division}");
    }
}

#[test]
fn a_division_by_the_masked_value_leaves_its_table_unknown() {
    // movzx ecx, cl; mov edx, 252; xor eax, eax; div ecx. The quotient fits
    // only above 252, which leaves 5, 6 and 7 after the mask.
    check_divisions("0fb6c9 bafc000000 33c0", ["f7f1", "f7f9"]);
}

#[test]
fn a_division_of_a_copy_of_the_masked_value_leaves_its_table_unknown() {
    // mov edx, ecx; mov ebx, 6; div ebx. The quotient fits only below 6.
    check_divisions("8bd1 bb06000000", ["f7f3", "f7fb"]);
}

#[test]
fn a_branch_above_a_mask_leaves_its_table_unknown() {
    // cmp eax, 5; ja END. Values 6 and 7 never reach the mask.
    let tested = |code: &mut Code<'_>| code.raw("83f805").short(JA, END).raw(MASK).dispatch();
    assert_eq!(in_a_flow_and_in_bytes(8, tested), (None, None));
    // jmp L; ret; L. The mask is reached by a jump only.
    let reached = |code: &mut Code<'_>| code.short(0xeb, START + 3).raw("c3").raw(MASK).dispatch();
    assert_eq!(in_a_flow_and_in_bytes(8, reached), (None, None));
}

/// First value and number of values of the map that every path into the jump
/// bounds, for a jump whose chain gives none.
fn by_paths(entries: u32, write: impl FnOnce(&mut Code<'_>) -> u32) -> Option<(u32, usize)> {
    let (mut pe, site) = program(entries, write);
    pe.export("Dispatch", START);
    let data = pe.build();
    assert_eq!(values(&data, site), None);
    match asked(&data, site, true) {
        CaseOutcome::Map(map) => Some((map.slots[0].value, map.slots.len())),
        CaseOutcome::Refused { .. } => None,
        other => panic!("{other:?}"),
    }
}

#[test]
fn every_path_into_a_mask_gives_what_its_chain_refuses() {
    // What runs before `and eax, 7; jmp [eax*4 + TABLE]`.
    let masked = [
        ("mov eax, 3", "b803000000", Some((3, 1))),
        ("mov eax, 0x2424448b", "b88b442424", Some((3, 1))),
        ("xor eax, eax", "8b03 33c0", Some((0, 1))),
        // How many values there are says nothing of the table.
        ("shr eax, 0x1d", "c1e81d", None),
        ("movzx eax, cl; shr eax, 5", "0fb6c1 c1e805", None),
        ("mov eax, [ebx]", "8b03", None),
        ("and eax, 5", "83e005", None),
        ("shl eax, 1", "d1e0", None),
        ("xchg eax, ecx", "91", None),
    ];
    for (text, before, expected) in masked {
        assert_eq!(
            by_paths(8, |code| code.raw(before).raw(MASK).dispatch()),
            expected,
            "{text}"
        );
    }
    // cmp eax, 5; ja END
    let tested = |code: &mut Code<'_>| code.raw("83f805").short(JA, END).raw(MASK).dispatch();
    assert_eq!(by_paths(6, tested), Some((0, 6)));
    // jmp L; ret; L
    let reached = |code: &mut Code<'_>| code.short(0xeb, START + 3).raw("c3").raw(MASK).dispatch();
    assert_eq!(by_paths(8, reached), None);
}

#[test]
fn a_loaded_or_returned_value_may_have_been_tested_out_of_sight() {
    // What tests a value, and what brings it to eax right above the mask.
    let hidden: [(&str, &str, &str); 10] = [
        ("cmp dword [ebx], 5; mov eax, [ebx]", "833b05", "8b03"),
        ("cmp ecx, 5; mov eax, [ebx]", "83f905", "8b03"),
        (
            "cmp eax, 5; mov [esp-4], eax; mov eax, [esp-4]",
            "83f805",
            "894424fc 8b4424fc",
        ),
        ("cmp byte [ebx], 5; mov al, [ebx]", "803b05", "8a03"),
        ("cmp byte [ebx], 5; movzx eax, [ebx]", "803b05", "0fb603"),
        ("cmp word [ebx], 5; movsx eax, [ebx]", "66833b05", "0fbf03"),
        ("cmp eax, 5; call edx", "83f805", "ffd2"),
        ("mov eax, ecx; call edx", "", "8bc1 ffd2"),
        ("mov eax, [ebx]", "", "8b03"),
        ("mov ecx, [ebx]; mov eax, ecx", "", "8b0b 8bc1"),
    ];
    for (text, test, birth) in hidden {
        let write = |code: &mut Code<'_>| {
            if !test.is_empty() {
                code.raw(test).short(JA, END);
            }
            code.raw(birth).raw(MASK).dispatch()
        };
        assert_eq!(in_a_flow_and_in_bytes(8, write), (None, None), "{text}");
    }
    // A call may test the value and not return, or give back the same eax.
    let called = |code: &mut Code<'_>| code.near(0xe8, CALLEE).raw(MASK).dispatch();
    assert_eq!(in_a_flow_and_in_bytes(8, called), (None, None));
}

#[test]
fn another_way_into_a_mask_adds_no_value() {
    // mov eax, ecx; and eax, 7; jmp, with one case that jumps to the mask.
    let (mut pe, site) = program(8, |code| code.raw("8bc1").raw(MASK).dispatch());
    pe.export("Dispatch", START);
    let mut case = Code {
        pe: &mut pe,
        at: BODIES + 7,
    };
    case.near(0xe9, START + 2);
    assert_eq!(values(&pe.build(), site), Some(8));
}

#[test]
fn a_mask_with_a_hole_or_without_a_zero_bit_is_not_the_bound() {
    for (text, mask) in [("and eax, 5", "83e005"), ("and eax, -1", "83e0ff")] {
        // The reason is that of evidence which bounds nothing.
        assert_eq!(
            in_a_flow_and_in_bytes(8, |code| code.raw(mask).dispatch()),
            (None, None),
            "{text}"
        );
    }
}

#[test]
fn a_mask_that_keeps_the_whole_value_gives_no_table() {
    // movzx eax, cl; and eax, 0xff
    let extended = |code: &mut Code<'_>| code.raw("0fb6c1 25ff000000").dispatch();
    assert_eq!(in_a_flow_and_in_bytes(256, extended), (None, None));
    // mov eax, ecx; and eax, 0xff
    let cut = |code: &mut Code<'_>| code.raw("8bc1 25ff000000").dispatch();
    assert_eq!(in_a_flow_and_in_bytes(256, cut), (Some(256), None));
}

#[test]
fn the_entry_above_a_mask_is_within_the_chain_limit() {
    // The mask and the jump are instructions of the chain, and the entry of
    // the flow is not.
    let entered = |count: u32| {
        let nops = "90".repeat(count as usize);
        in_a_flow_and_in_bytes(8, |code| code.raw(&nops).raw(MASK).dispatch())
    };
    assert_eq!(entered(MAX_BOUND_CHAIN - 2), (Some(8), None));
    assert_eq!(entered(MAX_BOUND_CHAIN - 1), (None, None));
}

/// Work of the flow at `START`.
fn flow_work(data: &[u8]) -> u64 {
    let mut budget = Budget::default();
    let image = PeView::parse(data, &mut budget).unwrap();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let classes = ClassIndex::discover(&image, &mut budget).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    let limits = CfgLimits::for_budget(&budget, u64::from(image.image_size()));
    let mut cfg = CfgBudget::new(&mut budget, limits);
    FlowCache::new()
        .get(
            &image,
            &index,
            &imports,
            va(START),
            FlowOptions::LOCATE,
            &mut cfg,
        )
        .unwrap();
    cfg.session_work()
}

#[test]
fn every_step_above_a_mask_is_charged() {
    // `steps` times nop, and what bounds eax.
    let work = |steps: usize, bound: &dyn Fn(&mut Code<'_>)| {
        let (mut pe, _) = program(8, |code| {
            bound(code.raw(&"90".repeat(steps)));
            code.dispatch()
        });
        pe.export("Dispatch", START);
        flow_work(&pe.build())
    };
    let mask = |code: &mut Code<'_>| {
        code.raw(MASK);
    };
    // The chain of a comparison stops there.
    let test = |code: &mut Code<'_>| {
        code.raw("83f807").short(JA, END);
    };
    let steps = 20;
    let above = |bound: &dyn Fn(&mut Code<'_>)| work(steps, bound) - work(0, bound);
    // One decode charges at least 40.
    assert!(above(&mask) >= above(&test) + 40 * steps as u64);
}

#[test]
fn a_mask_read_inside_another_instruction_contradicts_a_comparison() {
    // cmp eax, 5; ja END; mov ecx, 0x07e08390; jmp [eax*4 + TABLE]. The
    // constant ends with the mask.
    let compared = |code: &mut Code<'_>| {
        code.raw("83f805").short(JA, END);
        code.raw("b99083e007").dispatch()
    };
    assert_eq!(in_a_flow_and_in_bytes(6, compared), (Some(6), None));
    // and eax, 7; mov ecx, 0x7705f883; inc ecx; jmp. The constant and the
    // byte after it read as cmp eax, 5; ja, nearer to the jump.
    let masked = |code: &mut Code<'_>| code.raw(MASK).raw("b983f80577 41").dispatch();
    assert_eq!(in_a_flow_and_in_bytes(8, masked), (Some(8), None));
}

/// Checks the table of a jump on `eax` for each list of steps after
/// `mov eax, [ebx]`. A `ja END` follows every step but the last, which is the
/// zero extension.
fn check_extensions(cases: &[(&str, &[&str], Option<u32>)]) {
    for &(text, steps, table) in cases {
        let (extension, comparisons) = steps.split_last().unwrap();
        let write = |code: &mut Code<'_>| {
            code.raw("8b03");
            for comparison in comparisons {
                code.raw(comparison).short(JA, END);
            }
            code.raw(extension).dispatch()
        };
        assert_eq!(in_a_flow_and_in_bytes(256, write), (table, table), "{text}");
    }
}

#[test]
fn the_width_of_a_narrow_register_gives_no_table() {
    check_extensions(&[
        ("cmp eax, 5; movzx eax, al", &["83f805", "0fb6c0"], Some(6)),
        // The byte still takes any value after the last comparison.
        (
            "cmp al, 5; cmp eax, 1000; movzx eax, al",
            &["3c05", "3de8030000", "0fb6c0"],
            None,
        ),
        (
            "cmp eax, 256; movzx eax, al",
            &["3d00010000", "0fb6c0"],
            None,
        ),
        (
            "cmp eax, 255; movzx eax, al",
            &["3dff000000", "0fb6c0"],
            Some(256),
        ),
        // A byte is never above 255.
        (
            "cmp eax, 5; cmp al, 255; movzx eax, al",
            &["83f805", "3cff", "0fb6c0"],
            None,
        ),
        ("cmp al, 254; movzx eax, al", &["3cfe", "0fb6c0"], Some(255)),
    ]);
}

#[test]
fn the_high_byte_of_a_compared_register_gives_no_table() {
    check_extensions(&[
        // The high byte of a value up to 5 is zero.
        ("cmp eax, 5; movzx eax, ah", &["83f805", "0fb6c4"], None),
        ("cmp ah, 5; movzx eax, ah", &["80fc05", "0fb6c4"], Some(6)),
        // movzx eax, byte [eax + 0x4012f0]
        (
            "cmp eax, 5; index; movzx eax, al",
            &["83f805", "0fb680f0124000 0fb6c0"],
            Some(6),
        ),
        (
            "cmp eax, 5; index; movzx eax, ah",
            &["83f805", "0fb680f0124000 0fb6c4"],
            None,
        ),
    ]);
}

#[test]
fn a_copy_a_mask_or_a_second_extension_above_an_extension_gives_no_table() {
    let bounded = |bound: &str, steps: &str| {
        in_a_flow_and_in_bytes(8, |code| {
            code.raw(bound).short(JA, END).raw(steps).dispatch()
        })
    };
    // cmp ecx, 7; mov eax, ecx; movzx eax, al
    assert_eq!(bounded("83f907", "8bc1"), (Some(8), Some(8)));
    assert_eq!(bounded("83f907", "8bc1 0fb6c0"), (None, None));
    // cmp ax, 7; movzx eax, ax; movzx eax, al. Read from its second
    // byte, the comparison is of `eax`.
    assert_eq!(bounded("6683f807", "0fb7c0"), (Some(8), None));
    assert_eq!(bounded("6683f807", "0fb7c0 0fb6c0"), (None, None));
    let masked =
        |steps: &str| in_a_flow_and_in_bytes(8, |code| code.raw(MASK).raw(steps).dispatch());
    assert_eq!(masked(""), (Some(8), None));
    assert_eq!(masked("0fb6c0"), (None, None));
}

#[test]
fn an_index_table_takes_no_mask_and_no_index_past_a_byte_that_it_replaces() {
    const INDEX: u32 = 0x1500;
    let read = |bound: &str, branch: bool, load: &str| {
        in_a_flow_and_in_bytes(8, |code| {
            code.raw(bound);
            if branch {
                code.short(JA, END);
            }
            code.raw(load).bytes(&(va(INDEX).0 as u32).to_le_bytes());
            code.pe.code(INDEX, &[0; 257]);
            code.dispatch()
        })
    };
    assert_eq!(read(MASK, false, "0fb680"), (None, None));
    // The upper bits of `eax` stay when `mov al, [eax + INDEX]` runs.
    let (cmp_255, cmp_256) = ("3dff000000", "3d00010000");
    assert_eq!(read(cmp_255, true, "8a80"), (Some(256), Some(256)));
    assert_eq!(read(cmp_256, true, "8a80"), (None, None));
    assert_eq!(read(cmp_256, true, "0fb680"), (Some(257), Some(257)));
}

#[test]
fn the_constant_of_a_refused_comparison_is_not_a_comparison() {
    // The bytes after the first ones read as `cmp al, imm8`.
    for (text, comparison, extension) in [
        ("cmp ax, 0x3c", "663d3c00", "0fb6c0"),
        ("cmp dword [ebp + 0x3c], 5", "837d3c05", "0fb6c0"),
    ] {
        let read = in_a_flow_and_in_bytes(6, |code| {
            code.raw(comparison).short(JA, END);
            code.raw(extension).dispatch()
        });
        assert_eq!(read, (None, None), "{text}");
    }
    // A byte that is not part of the comparison leaves the table as it is.
    for (text, before) in [
        ("ret", "c3"),
        ("jmp END", "eb4c"),
        ("mov eax, 0x3c", "b83c000000"),
    ] {
        let (pe, site) = program(6, |code| {
            code.raw(before).raw("3c05").short(JA, END);
            code.raw("0fb6c0").dispatch()
        });
        assert_eq!(values(&pe.build(), site), Some(6), "{text}");
    }
    // cmp eax, 0x3d; add eax, 0x77000000; nop; jmp [eax*4 + TABLE]. From the
    // third byte, cmp eax, 5; ja FAR and the same jump. The first comparison
    // ends inside the second one, so that one is not its constant.
    const FAR: u32 = START + 9 - 0x70;
    let (mut pe, site) = program(6, |code| {
        code.raw("83f83d05000000").short(JA, FAR).dispatch()
    });
    pe.code(FAR, &[0xc3]);
    assert_eq!(values(&pe.build(), site), Some(6));
}

/// `cmp eax, 1; ja END`, `load`, whose last four bytes are the address of the
/// indexes 0 and 1, and the jump.
fn index_table_read_by(load: &str) -> (Option<u32>, Option<u32>) {
    const INDEX: u32 = 0x1500;
    in_a_flow_and_in_bytes(2, |code| {
        code.raw("83f801").short(JA, END).raw(load);
        code.bytes(&(va(INDEX).0 as u32).to_le_bytes());
        code.pe.code(INDEX, &[0, 1]);
        code.dispatch()
    })
}

#[test]
fn a_prefix_that_names_a_segment_refuses_an_index_table() {
    let table = (Some(2), Some(2));
    for load in ["0fb680", "8a80"] {
        assert_eq!(index_table_read_by(load), table, "{load}");
        for segment in ["26", "2e", "36", "3e", "64", "65"] {
            let load = format!("{segment} {load}");
            assert_eq!(index_table_read_by(&load), (None, None), "{load}");
        }
        // A repetition prefix changes nothing.
        for repetition in ["f2", "f3"] {
            let load = format!("{repetition} {load}");
            assert_eq!(index_table_read_by(&load), table, "{load}");
        }
    }
}

#[test]
fn an_index_table_read_through_another_one_gives_no_table() {
    // movzx eax, byte [eax + INDEX], twice
    assert_eq!(index_table_read_by("0fb680 00154000 0fb680"), (None, None));
}

#[test]
fn a_zero_extension_reaches_all_the_32_bits_of_the_index() {
    // movzx ax, byte [eax + INDEX]
    assert_eq!(index_table_read_by("66 0fb680"), (None, None));
    let extended = |extension: &str| {
        in_a_flow_and_in_bytes(6, |code| {
            code.raw("3c05").short(JA, END).raw(extension).dispatch()
        })
    };
    assert_eq!(extended("0fb6c0"), (Some(6), Some(6)));
    assert_eq!(extended("66 0fb6c0"), (None, None), "movzx ax, al");
    assert_eq!(extended("0fbec0"), (None, None), "movsx eax, al");
}

#[test]
fn only_a_move_into_the_other_byte_leaves_the_index_as_it_was() {
    // cmp al, 5; ja END; `between`; movzx eax, al; jmp [eax*4 + TABLE]
    let below = |between: &str| {
        in_a_flow_and_in_bytes(6, |code| {
            code.raw("3c05").short(JA, END);
            code.raw(between).raw("0fb6c0").dispatch()
        })
    };
    // The same with `between` right after the comparison.
    let above = |between: &str| {
        in_a_flow_and_in_bytes(6, |code| {
            code.raw("3c05").raw(between).short(JA, END);
            code.raw("0fb6c0").dispatch()
        })
    };
    for (text, moved) in [("mov ah, cl", "8ae1"), ("mov ah, [ecx]", "8a21")] {
        let table = (Some(6), Some(6));
        assert_eq!((below(moved), above(moved)), (table, table), "{text}");
    }
    for (text, other) in [
        ("mov al, cl", "8ac1"),
        ("mov ax, cx", "668bc1"),
        ("not ah", "f6d4"),
        ("xchg ah, cl", "86e1"),
        ("lahf", "9f"),
        ("movzx ax, cl", "660fb6c1"),
    ] {
        let none = (None, None);
        assert_eq!((below(other), above(other)), (none, none), "{text}");
    }
    assert_eq!(below("0f92c4"), (None, None), "setb ah");
}

#[test]
fn flags_that_an_instruction_leaves_undefined_are_not_the_ones_of_the_comparison() {
    // cmp ebx, 5; `between`; ja END; mov eax, ebx; jmp [eax*4 + TABLE]
    let bounded = |between: &str| {
        in_a_flow_and_in_bytes(6, |code| {
            code.raw("83fb05").raw(between).short(JA, END);
            code.raw("8bc3").dispatch()
        })
    };
    for (text, kept) in [("mov ecx, edx", "8bca"), ("not ecx", "f7d1")] {
        assert_eq!(bounded(kept), (Some(6), Some(6)), "{text}");
    }
    for (text, changed) in [
        // Every flag undefined.
        ("div ecx", "f7f1"),
        // All but the zero flag undefined.
        ("bsf ecx, edx", "0fbcca"),
        ("inc ecx", "41"),
        ("add ecx, edx", "03ca"),
    ] {
        assert_eq!(bounded(changed), (None, None), "{text}");
    }
}

/// The access of both lists fewer cells than they write, and every register.
#[test]
fn a_register_written_without_being_named_is_not_the_compared_one() {
    // cmp edx, 7; ja END; `between`; mov eax, edx; jmp [eax*4 + TABLE]
    let bounded = |between: &str| {
        in_a_flow_and_in_bytes(8, |code| {
            code.raw("83fa07").short(JA, END).raw(between);
            code.raw("8bc2").dispatch()
        })
    };
    assert_eq!(bounded("98"), (Some(8), Some(8)), "cwde");
    for (text, between) in [
        ("cdq", "99"),
        ("mul ecx", "f7e1"),
        ("div ecx", "f7f1"),
        ("rdtsc", "0f31"),
        ("xchg ecx, edx", "87ca"),
        ("popad", "61"),
    ] {
        assert_eq!(bounded(between), (None, None), "{text}");
    }
}

#[test]
fn an_access_that_is_not_listed_whole_leaves_the_index_as_it_was() {
    let table = (Some(6), Some(6));
    for (text, between) in [("pushad", "60"), ("enter 8, 31", "c808001f")] {
        let bounded = in_a_flow_and_in_bytes(6, |code| {
            code.raw("83f805").short(JA, END).raw(between).dispatch()
        });
        assert_eq!(bounded, table, "{text}");
    }
}

#[test]
fn a_test_of_a_lost_index_says_that_its_bound_is_ambiguous() {
    // `evidence`; mov ecx, 0; add eax, edx; jmp [eax*4 + TABLE]. The walk
    // loses the index at the `add`, in the flow of an exported function and in
    // the bytes alone.
    let reason = |evidence: &str| {
        let (mut pe, site) = program(6, |code| {
            code.raw(evidence);
            code.raw("b900000000 03c2").dispatch()
        });
        let in_bytes = match outcome(&pe.build(), site) {
            CaseOutcome::NoBound => UnresolvedReason::JumpTableNoBound,
            CaseOutcome::NotRecovered { .. } => UnresolvedReason::JumpTableAmbiguousBound,
            other => panic!("{other:?}"),
        };
        pe.export("Dispatch", START);
        match outcome(&pe.build(), site) {
            CaseOutcome::Refused { reason, .. } => (reason, in_bytes),
            other => panic!("{other:?}"),
        }
    };
    for (text, evidence) in [
        ("cmp eax, 5", "83f805"),
        ("cmp al, 5", "3c05"),
        ("cmp eax, ecx", "3bc1"),
        ("cmp eax, [ebx]", "3b03"),
        ("test eax, eax", "85c0"),
        ("test ah, 1", "f6c401"),
        ("and eax, 0x55", "83e055"),
        ("and al, 5", "2405"),
        ("je END", "744b"),
    ] {
        let ambiguous = UnresolvedReason::JumpTableAmbiguousBound;
        assert_eq!(reason(evidence), (ambiguous, ambiguous), "{text}");
    }
    for (text, other) in [
        ("nop", "90"),
        ("cmp ecx, eax", "3bc8"),
        ("cmp ecx, 5", "83f905"),
        ("cmp [ebx], eax", "3903"),
        ("test ecx, ecx", "85c9"),
        ("and ecx, 5", "83e105"),
        ("and eax, ecx", "23c1"),
        ("and eax, [ebx]", "2303"),
        ("or eax, 5", "83c805"),
        ("sub eax, 5", "83e805"),
    ] {
        let (in_a_flow, _) = reason(other);
        assert_eq!(in_a_flow, UnresolvedReason::JumpTableNoBound, "{text}");
    }
}

/// An exported function that loads its selector, limits it with `bound` and
/// jumps through a table of six entries. Right after the table starts a
/// function that only a stored address shows. It starts with a `je`, and its
/// first eight bytes read as two more entries that point to code. Returns
/// the image, the dispatch, the `je` and its target.
fn code_after_a_table(bound: impl Fn(&mut Code<'_>)) -> (Vec<u8>, u32, u32, u32) {
    let (mut pe, site) = program(6, |code| {
        bound(code.raw("8b03"));
        code.dispatch()
    });
    let after = TABLE + 6 * 4;
    let target = after + 0x22;
    // je target; inc eax; add [eax], cl; and [eax], al; ret
    Code {
        pe: &mut pe,
        at: after,
    }
    .raw("7420 40 0008 204000 c3");
    // As entries, the addresses 0x402074 and 0x402008.
    pe.code(0x2074, &[0xc3]).code(0x2008, &[0xc3]);
    pe.code(target, &[0x33, 0xc0, 0xc3]);
    // mov dword [ebx], after; ret
    let register = TABLE + 0x80;
    let stored = (va(after).0 as u32).to_le_bytes();
    Code {
        pe: &mut pe,
        at: register,
    }
    .raw("c703")
    .bytes(&stored)
    .raw("c3");
    pe.export("Dispatch", START).export("Register", register);
    (pe.build(), site, after, target)
}

/// What `calls` says about `target`.
fn calls(data: &[u8], target: u32) -> String {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut out = Vec::new();
    let args = [format!("{:x}", va(target).0)];
    calls_command(&mut out, &view, &args, CallsOptions::default(), &mut budget).unwrap();
    String::from_utf8(out).unwrap()
}

/// Whether `calls` lists the `je` at `site` for `target`, not verified.
fn lists(data: &[u8], site: u32, target: u32) -> bool {
    calls(data, target).contains(&format!("    je? 0x{:08x}\n", va(site).0))
}

#[test]
fn a_mask_below_a_tighter_test_hides_no_branch_after_the_table() {
    // cmp eax, 5; ja END; and eax, 7
    let in_register = |code: &mut Code<'_>| {
        code.raw("83f805").short(JA, END).raw(MASK);
    };
    // cmp dword [ebx], 5; ja END; mov eax, [ebx]; and eax, 7
    let in_memory = |code: &mut Code<'_>| {
        code.raw("833b05").short(JA, END).raw("8b03").raw(MASK);
    };
    for bound in [&in_register as &dyn Fn(&mut Code<'_>), &in_memory] {
        let (data, site, branch, target) = code_after_a_table(bound);
        assert_eq!(values(&data, site), None);
        assert!(lists(&data, branch, target));
    }
}

#[test]
fn only_the_test_nearest_to_the_jump_is_read() {
    // cmp eax, 5; ja END
    let (data, site, branch, target) = code_after_a_table(|code| {
        code.raw("83f805").short(JA, END);
    });
    assert_eq!(values(&data, site), Some(6));
    assert!(lists(&data, branch, target));
    // cmp eax, 5; ja END; cmp eax, 7; ja END, two entries too many. Without
    // relocations they neither hide the branch under them nor prove its owner.
    let (data, site, branch, target) = code_after_a_table(|code| {
        code.raw("83f805")
            .short(JA, END)
            .raw("83f807")
            .short(JA, END);
    });
    assert_eq!(values(&data, site), Some(8));
    assert!(calls(&data, target).contains(&format!(
        "    je? 0x{:08x}\n        reached from 0x{:08x}, not proven exclusive \
         (the table at 0x{:08x} may end before it)\n",
        va(branch).0,
        va(START).0,
        va(TABLE).0
    )));
}

#[test]
fn relocated_entries_hide_the_branches_that_their_bytes_read_as() {
    // cmp eax, 1; ja END; jmp [eax*4 + TABLE]. The second entry is 0x401274,
    // whose bytes read as `je 0x401318`.
    for relocated in [false, true] {
        let mut pe = Pe::new();
        let mut code = Code {
            pe: &mut pe,
            at: START,
        };
        let site = code.raw("83f801").short(JA, END).dispatch();
        pe.code(END, &[0xc3]).code(BODIES, &[0xc3]);
        pe.code(BODIES + 0x74, &[0xc3]).code(TABLE + 0x18, &[0xc3]);
        for (at, to) in [
            (site + 3, TABLE),
            (TABLE, BODIES),
            (TABLE + 4, BODIES + 0x74),
        ] {
            pe.code(at, &(va(to).0 as u32).to_le_bytes());
            if relocated {
                pe.relocations.push(at);
            }
        }
        pe.export("Dispatch", START);
        let data = pe.build();
        assert_eq!(values(&data, site), Some(2));
        assert_eq!(lists(&data, TABLE + 4, TABLE + 0x18), !relocated);
    }
}

#[test]
fn an_index_table_hides_no_branch() {
    // cmp eax, 1; ja END; movzx eax, byte [eax + INDEX]; jmp [eax*4 + TABLE].
    // The two indexes read as `je INDEX + 0x12`.
    const INDEX: u32 = 0x1500;
    let mut pe = Pe::new();
    let mut code = Code {
        pe: &mut pe,
        at: START,
    };
    let site = code
        .raw("83f801")
        .short(JA, END)
        .raw("0fb680 00000000")
        .dispatch();
    pe.pointer(site - 4, INDEX).pointer(site + 3, TABLE);
    for entry in 0..=0x74 {
        pe.pointer(TABLE + 4 * entry, BODIES);
    }
    pe.code(INDEX, &[0x74, 0x10]).code(INDEX + 0x12, &[0xc3]);
    pe.code(END, &[0xc3]).code(BODIES, &[0xc3]);
    pe.export("Dispatch", START);
    let data = pe.build();
    assert_eq!(values(&data, site), Some(2));
    assert!(lists(&data, INDEX, INDEX + 0x12));
}

#[test]
fn an_entry_that_no_index_names_needs_its_relocation() {
    // cmp eax, 1; ja END; movzx eax, byte [eax + INDEX]; jmp [eax*4 + TABLE],
    // with the indexes 0 and 2. The claim takes every entry for relocated.
    const INDEX: u32 = 0x1500;
    for relocated in [true, false] {
        let mut pe = Pe::new();
        let mut code = Code {
            pe: &mut pe,
            at: START,
        };
        let site = code
            .raw("83f801")
            .short(JA, END)
            .raw("0fb680 00000000")
            .dispatch();
        pe.pointer(site - 4, INDEX).pointer(site + 3, TABLE);
        for entry in 0..3 {
            pe.pointer(TABLE + 4 * entry, BODIES);
        }
        if !relocated {
            pe.relocations.retain(|&rva| rva != TABLE + 4);
        }
        pe.code(INDEX, &[0, 2]);
        pe.code(END, &[0xc3]).code(BODIES, &[0xc3]);
        pe.export("Dispatch", START);
        match outcome(&pe.build(), site) {
            CaseOutcome::Map(map) => assert!(relocated && map.bound == 2, "{map:?}"),
            CaseOutcome::Refused { reason, .. } => {
                assert!(!relocated);
                assert_eq!(reason, UnresolvedReason::JumpTableUnrelocated);
            }
            other => panic!("{other:?}"),
        }
    }
}

/// An exported function that bounds its selector and jumps through a table,
/// or runs `other` when a parameter is zero. `other` receives the address of
/// the jump. Returns the image and the jump.
fn chain_beside(other: impl Fn(&mut Code<'_>, u32)) -> (Pe, u32) {
    let bounded = START + 0x10;
    let jump = bounded + 7;
    let (mut pe, site) = program(3, |code| {
        // test edx, edx; jne bounded
        code.raw("85d2").short(0x75, bounded);
        other(code, jump);
        // At bounded, mov eax, [ebx]; cmp eax, 2; ja END
        code.at = bounded;
        code.raw("8b03 83f802").short(JA, END).dispatch()
    });
    assert_eq!(site, jump);
    pe.export("Dispatch", START);
    (pe, site)
}

/// Why the function at `START` is not known whole, `None` when it is.
fn doubt(data: &[u8]) -> Option<Cause> {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let mut fingerprinter = Fingerprinter::new(0);
    match fingerprinter.fingerprint(&mut analysis, va(START)).unwrap() {
        Fingerprint::Digest(_) => None,
        Fingerprint::Partial(partial) => Some(partial.cause),
        other => panic!("no flow at the start, {other:?}"),
    }
}

#[test]
fn a_transfer_to_another_function_inside_the_chain_leaves_no_bound() {
    // The name of a function, which a jump to its start leaves for.
    const INNER: &str = "@Unit@Inner$qqrv";
    let open = Some(Cause::Flow(Weakness::OpenPath {
        edge: Some(UnresolvedReason::JumpTableAmbiguousBound),
    }));
    // call jump; ret
    let (pe, site) = chain_beside(|code, jump| {
        code.near(0xe8, jump).raw("c3");
    });
    let data = pe.build();
    assert_eq!((values(&data, site), doubt(&data)), (None, open));
    // jmp jump, where another function starts
    let (mut pe, site) = chain_beside(|code, jump| {
        code.short(0xeb, jump);
    });
    pe.export(INNER, site);
    assert_eq!(doubt(&pe.build()), open);
    // je jump, where another function starts; ret
    let (mut pe, site) = chain_beside(|code, jump| {
        code.short(0x74, jump).raw("c3");
    });
    pe.export(INNER, site);
    assert_eq!(doubt(&pe.build()), open);
    // Only the bounded path reaches that function.
    let (mut pe, site) = chain_beside(|code, _| {
        code.raw("c3");
    });
    pe.export(INNER, site);
    assert_eq!(doubt(&pe.build()), None);
    // call CALLEE; ret
    let (pe, site) = chain_beside(|code, _| {
        code.near(0xe8, CALLEE).raw("c3");
    });
    let data = pe.build();
    assert_eq!((values(&data, site), doubt(&data)), (Some(3), None));
}

#[test]
fn a_target_of_another_table_is_a_way_into_the_chain() {
    const OTHER: u32 = 0x1380;
    let bounded_by = |entry: u32| {
        let (mut pe, site) = chain_beside(|code, _| {
            // cmp ecx, 1; ja END; jmp [ecx*4 + OTHER]
            code.raw("83f901").short(JA, END).raw("ff248d");
            code.bytes(&(va(OTHER).0 as u32).to_le_bytes());
        });
        for (at, target) in [(OTHER, entry), (OTHER + 4, BODIES)] {
            pe.code(at, &(va(target).0 as u32).to_le_bytes());
        }
        let data = pe.build();
        (values(&data, START + 9), values(&data, site))
    };
    let jump = START + 0x17;
    // The comparison, the branch after it and the jump.
    assert_eq!(bounded_by(jump - 5), (Some(2), Some(3)));
    assert_eq!(bounded_by(jump - 2), (Some(2), None));
    assert_eq!(bounded_by(jump), (Some(2), None));
}

#[test]
fn an_address_that_the_flow_holds_is_a_way_into_the_chain() {
    let open = Some(Cause::Flow(Weakness::OpenPath {
        edge: Some(UnresolvedReason::JumpTableAmbiguousBound),
    }));
    let jump = START + 0x17;
    // The jump, the branch before it, and the comparison, whose address is a
    // way into the whole chain.
    for (address, known) in [(jump, false), (jump - 2, false), (jump - 5, true)] {
        for (text, holder) in held_addresses::holders(va(address).0 as u32) {
            let (pe, site) = chain_beside(|code, _| {
                code.bytes(&holder);
            });
            assert_eq!(site, jump);
            let data = pe.build();
            let expected = if known { (Some(3), None) } else { (None, open) };
            assert_eq!(
                (values(&data, site), doubt(&data)),
                expected,
                "{address:x} {text}"
            );
        }
    }
    // jmp 0x23:jump, and xbegin jump / ret, which goes there when the
    // transaction aborts.
    let far = [&[0xea], &(va(jump).0 as u32).to_le_bytes()[..], &[0x23, 0]].concat();
    let begin = [
        &[0xc7, 0xf8],
        &(jump - START - 10).to_le_bytes()[..],
        &[0xc3],
    ]
    .concat();
    for code in [far, begin] {
        let (pe, site) = chain_beside(|other, _| {
            other.bytes(&code);
        });
        assert_eq!(values(&pe.build(), site), None, "{code:x?}");
    }
}

#[test]
fn a_held_address_is_found_in_whatever_order_the_flow_holds_them() {
    const PUSHES: u32 = BODIES + 0x40;
    let jump = START + 0x17;
    let mut order = [jump, START + 4, START + 2, START, END];
    for _ in 0..order.len() {
        order.rotate_left(1);
        for reversed in [false, true] {
            let mut held = order;
            if reversed {
                held.reverse();
            }
            let (pe, site) = chain_beside(|code, _| {
                code.near(0xe9, PUSHES);
                code.at = PUSHES;
                for address in held {
                    code.raw("68").bytes(&(va(address).0 as u32).to_le_bytes());
                }
                code.raw("c3");
            });
            assert_eq!(values(&pe.build(), site), None, "{held:x?}");
        }
    }
}

#[test]
fn an_address_inside_an_instruction_of_the_chain_leaves_a_doubt() {
    // The chain gives the map of what the flow has, and the flow does not have
    // the code that starts inside the comparison, the branch or the jump. The
    // last addresses are where the instructions start and where none is.
    let conflict = Some(Cause::Flow(Weakness::OpenPath {
        edge: Some(UnresolvedReason::InsideInstruction),
    }));
    let jump = START + 0x17;
    let inside = [jump - 4, jump - 3, jump - 1, jump + 1, jump + 6];
    let cases = inside.map(|address| (address, conflict));
    for (address, expected) in cases
        .into_iter()
        .chain([(jump - 5, None), (jump + 7, None)])
    {
        let mut holders = held_addresses::holders(va(address).0 as u32);
        // call address / ret, at START + 4.
        let relative = address.wrapping_sub(START + 9).to_le_bytes();
        holders.push(("call", [&[0xe8], &relative[..], &[0xc3]].concat()));
        for (text, holder) in holders {
            let (pe, site) = chain_beside(|code, _| {
                code.bytes(&holder);
            });
            let data = pe.build();
            assert_eq!(site, jump);
            assert_eq!(
                (values(&data, site), doubt(&data)),
                (Some(3), expected),
                "{address:x} {text}"
            );
        }
    }
}

#[test]
fn the_last_instruction_of_a_flow_is_a_way_into_the_chain_too() {
    // `test edx, edx / je OTHER / jmp LAST`, OTHER and, after everything else,
    // `LAST: cmp eax, 2 / ja END / jmp [eax*4 + TABLE]`.
    const LAST: u32 = BODIES + 0x40;
    let shape = |other: &[u8]| {
        let (mut pe, site) = program(3, |code| {
            code.raw("85d2").short(0x74, START + 9).near(0xe9, LAST);
            code.bytes(other);
            code.at = LAST;
            code.raw("83f802").short(JA, END).dispatch()
        });
        pe.export("Dispatch", START);
        (values(&pe.build(), site), site)
    };
    let (known, jump) = shape(&[0xc3]);
    assert_eq!(known, Some(3));
    let relative = jump.wrapping_sub(START + 14).to_le_bytes();
    let mut holders = held_addresses::holders(va(jump).0 as u32);
    holders.push(("call", [&[0xe8], &relative[..], &[0xc3]].concat()));
    for (text, holder) in holders {
        assert_eq!(shape(&holder), (None, jump), "{text}");
    }
}

/// `cmp eax, 7; ja END; jmp [eax*4 + TABLE]`, with `end` at `END`.
fn ended(end: &[u8]) -> (Vec<u8>, u32) {
    let (mut pe, site) = program(8, |code| code.raw("83f807").short(JA, END).dispatch());
    pe.code(END, end).export("Dispatch", START);
    pe.export("@Unit@Callee$qqrv", CALLEE);
    (pe.build(), site)
}

fn map_of(data: &[u8], site: u32) -> CaseMap {
    match outcome(data, site) {
        CaseOutcome::Map(map) => map,
        other => panic!("{other:?}"),
    }
}

/// `opcode 0x1b:address`.
fn far(opcode: u8, address: u32) -> Vec<u8> {
    let offset = (va(address).0 as u32).to_le_bytes();
    [&[opcode], &offset[..], &[0x1b, 0x00]].concat()
}

#[test]
fn a_map_says_what_its_flow_does_not_follow() {
    let trap = Some(Unfollowed::Trap);
    let far_jump = Some(Unfollowed::Reference(UnresolvedReason::FarBranch));
    let other = Some(Unfollowed::OtherFunction);
    // je Callee, `after` bytes past END.
    let je = |after: u32| vec![0x74, (CALLEE - END - after - 2) as u8];
    // push eax; push fs:[0]; mov fs:[0], esp, a frame written by hand; ret.
    let mut frame = vec![0x50, 0x64, 0xff, 0x35, 0, 0, 0, 0];
    frame.extend_from_slice(&[0x64, 0x89, 0x25, 0, 0, 0, 0, 0xc3]);
    let ends = [
        ("ret", vec![0xc3], None),
        ("hlt; ret", vec![0xf4, 0xc3], None),
        ("into; ret", vec![0xce, 0xc3], trap),
        ("int 0x80; ret", vec![0xcd, 0x80, 0xc3], trap),
        ("int3", vec![0xcc], trap),
        ("ud2", vec![0x0f, 0x0b], trap),
        ("xbegin; ret", vec![0xc7, 0xf8, 0, 0, 0, 0, 0xc3], trap),
        ("frame", frame, Some(Unfollowed::Frame)),
        ("jmp far", far(0xea, CALLEE), far_jump),
        ("jmp Callee", vec![0xeb, (CALLEE - END - 2) as u8], other),
        // The first of the two, whatever their order.
        (
            "je Callee; into; ret",
            [je(0), vec![0xce, 0xc3]].concat(),
            trap,
        ),
        (
            "je Callee; jmp far",
            [je(0), far(0xea, CALLEE)].concat(),
            far_jump,
        ),
        (
            "je +7; jmp far; jmp Callee",
            [&[0x74, 0x07], &far(0xea, CALLEE)[..], &[0xeb, 0x05]].concat(),
            far_jump,
        ),
        // These calls return.
        (
            "call far; ret",
            [far(0x9a, CALLEE), vec![0xc3]].concat(),
            None,
        ),
        ("call eax; ret", vec![0xff, 0xd0, 0xc3], None),
    ];
    for (text, end, unfollowed) in ends {
        let (data, site) = ended(&end);
        let map = map_of(&data, site);
        assert_eq!((map.bound, map.unfollowed), (8, unfollowed), "{text}");
        // The flow is as exact as it was, for the owner and the fingerprint.
        assert_eq!(map.evidence, CaseEvidence::Flow { start: va(START) });
        assert_eq!(doubt(&data), None, "{text}");

        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        let mut out = Vec::new();
        run_case(&mut out, &mut analysis, &[("site".to_owned(), va(site))]).unwrap();
        let printed = without_ways(&String::from_utf8(out).unwrap());
        let lines: Vec<&str> = printed
            .lines()
            .filter(|line| line.contains("evidence"))
            .collect();
        let what = match unfollowed {
            None => None,
            Some(Unfollowed::Trap) => Some("the code after an interrupt or a trap"),
            Some(Unfollowed::Frame) => {
                Some("the handler of an exception frame that it does not recognize")
            }
            Some(Unfollowed::OtherFunction) => Some("the other function that it jumps to"),
            Some(Unfollowed::Reference(_)) => Some("the code after a jump (FarBranch)"),
        };
        let expected: Vec<String> = what
            .into_iter()
            .map(|what| {
                format!(
                    "    evidence: the flow of 0x00401180 does not follow {what}, \
                     which may reach the jump with other values"
                )
            })
            .collect();
        assert_eq!(lines, expected, "{text}");
    }
}

#[test]
fn a_function_that_the_flow_leaves_for_may_come_back_into_the_chain() {
    // test edx, edx / jne OUT / cmp eax, 3 / ja END / nop / jmp [eax*4 + TABLE],
    // where OUT is Callee, which jumps to the nop, or mov eax, 9 / jmp Callee.
    const OUT: u32 = START + 0x20;
    for through_a_jmp in [true, false] {
        let out = if through_a_jmp { OUT } else { CALLEE };
        let mut middle = 0;
        let (mut pe, site) = program(4, |code| {
            code.raw("85d2")
                .short(0x75, out)
                .raw("83f803")
                .short(JA, END);
            middle = code.at;
            code.raw("90");
            let site = code.dispatch();
            code.at = OUT;
            code.raw("b809000000").near(0xe9, CALLEE);
            code.at = CALLEE;
            code.near(0xe9, middle);
            site
        });
        pe.export("Dispatch", START);
        pe.export("@Unit@Callee$qqrv", CALLEE);
        let map = map_of(&pe.build(), site);
        assert_eq!(
            (map.bound, map.unfollowed),
            (4, Some(Unfollowed::OtherFunction)),
            "{through_a_jmp}"
        );
        assert_eq!(map.evidence, CaseEvidence::Flow { start: va(START) });
    }
}

#[test]
fn a_map_of_a_weak_flow_keeps_only_the_line_of_its_weakness() {
    // into, and jmp 0x1b:START + 1, which is inside the comparison.
    let end = [vec![0x74, 0x01, 0xce], far(0xea, START + 1)].concat();
    let (data, site) = ended(&end);
    let map = map_of(&data, site);
    let weakness = Weakness::OpenPath {
        edge: Some(UnresolvedReason::InsideInstruction),
    };
    let start = va(START);
    assert_eq!(
        map.evidence,
        CaseEvidence::PartialFlow {
            start,
            weakness,
            limit: None
        }
    );
    assert_eq!(map.unfollowed, None);
}

#[test]
fn looking_for_what_a_flow_does_not_follow_pays_a_search_of_the_calls_for_each_reference_once_for_the_flow()
 {
    // `calls` times `call eax`, and `last`.
    let paid = |calls: usize, last: &[u8]| {
        let (data, site) = ended(&[&[0xff, 0xd0].repeat(calls), last].concat());
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        let work = |analysis: &Analysis<'_, '_>| analysis.session_stats().unwrap().0.query_work;
        analysis.claims(&[va(site)]).unwrap();
        let claims = work(&analysis);
        case_maps(&mut analysis, &[va(site)]).unwrap();
        work(&analysis) - 2 * claims
    };
    // The bits of the number of calls and one more, for each call. The map
    // itself reads every reference of its flow once, and the search of the
    // other ways into its jump once more.
    for (calls, search) in [(1, 2), (4, 4), (16, 6)] {
        let ret = [0xc3];
        let searches = paid(calls, &ret) - paid(0, &ret);
        assert_eq!(searches, calls as u64 * (search + 2), "{calls}");
        // A weak flow is not asked. Its limit is looked for in the references.
        let inside = far(0xea, START + 1);
        let read = paid(calls, &inside) - paid(0, &inside);
        assert_eq!(read, calls as u64 * 2, "{calls}");
    }
}
