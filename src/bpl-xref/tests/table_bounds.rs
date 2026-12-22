#![forbid(unsafe_code)]

//! What bounds a jump table, from the bytes to the answers of the commands.
//!
//! The limit of a selector is the size of its table only when the program can
//! reach every value below it. A mask below a tighter test, the width of a
//! narrow register and a chain that another transfer enters all fall short of
//! that. A table read with too many entries takes the code after it for data,
//! and `calls` then drops true sites there.

use bpl_xref::analysis::Analysis;
use bpl_xref::case::{CaseOutcome, case_maps};
use bpl_xref::cfg::{
    CfgBudget, CfgLimits, FlowCache, FlowOptions, MAX_BOUND_CHAIN, UnresolvedReason,
};
use bpl_xref::claim::Weakness;
use bpl_xref::code_index::CodeIndex;
use bpl_xref::fingerprint::{Cause, Fingerprint, Fingerprinter};
use bpl_xref::{
    Budget, CallsOptions, ClassIndex, ExportTable, ImportTable, PeView, Va, calls_command,
};

#[path = "support/locate_images.rs"]
mod locate_images;
use locate_images::*;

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

fn outcome(data: &[u8], site: u32) -> CaseOutcome {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let mut report = case_maps(&mut analysis, &[va(site)]).unwrap();
    report.outcomes.remove(0)
}

/// Selector values of the map, `None` when `case` gives none.
fn values(data: &[u8], site: u32) -> Option<u32> {
    match outcome(data, site) {
        CaseOutcome::Map(map) => Some(map.bound),
        CaseOutcome::Refused { reason, .. } => {
            assert_eq!(reason, UnresolvedReason::JumpTableAmbiguousBound);
            None
        }
        CaseOutcome::NotRecovered { .. } => None,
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
    // What runs before `and eax, 7; jmp [eax*4 + TABLE]`, and whether the
    // bytes alone show where the value is born. The entry of a flow does.
    let free = [
        ("", "", false),
        ("mov eax, ecx", "8bc1", false),
        ("mov eax, [ebx]", "8b03", true),
        ("mov al, [ebx]", "8a03", true),
        ("movzx eax, byte [ebx]", "0fb603", true),
        ("movsx eax, word [ebx]", "0fbf03", true),
        ("mov ecx, [ebx]; mov eax, ecx", "8b0b 8bc1", true),
        ("mov ecx, [ebx]; movzx eax, cl", "8b0b 0fb6c1", true),
        ("mov ecx, [ebx]; movsx eax, cx", "8b0b 0fbfc1", true),
        ("mov eax, [ebx]; add eax, 5", "8b03 83c005", true),
        ("mov eax, [ebx]; sub eax, 5", "8b03 83e805", true),
        ("mov eax, [ebx]; inc eax", "8b03 40", true),
        ("mov eax, [ebx]; dec eax", "8b03 48", true),
        ("mov eax, [ebx]; neg eax", "8b03 f7d8", true),
        ("mov eax, [ebx]; not eax", "8b03 f7d0", true),
        ("mov ecx, [ebx]; lea eax, [ecx + 1]", "8b0b 8d4101", true),
        ("mov eax, [ebx]; shr eax, 0x1c", "8b03 c1e81c", true),
        ("mov eax, [ebx]; sar eax, 1", "8b03 d1f8", true),
        ("movzx eax, byte [ebx]; shr eax, 4", "0fb603 c1e804", true),
        ("mov eax, [ebx]; mov ecx, 1", "8b03 b901000000", true),
        ("mov eax, [ebx]; cmp ecx, 1", "8b03 83f901", true),
    ];
    for (text, before, shown) in free {
        assert_eq!(
            in_a_flow_and_in_bytes(8, |code| code.raw(before).raw(MASK).dispatch()),
            (Some(8), shown.then_some(8)),
            "{text}"
        );
    }
    let limited = [
        ("mov eax, 3", "b803000000"),
        ("mov eax, [ebx]; xor eax, eax", "8b03 33c0"),
        ("mov eax, [ebx]; pop eax", "8b03 58"),
        ("mov eax, [ebx]; xchg eax, ecx", "8b03 91"),
        ("mov eax, [ebx]; cdq; idiv ecx", "8b03 99 f7f9"),
        ("mov eax, 0; mov ah, [ebx]", "b800000000 8a23"),
        ("mov eax, [ebx]; movzx eax, ah", "8b03 0fb6c4"),
        ("mov eax, [ebx]; mov al, cl", "8b03 8ac1"),
        // The stack pointer is a multiple of four.
        ("mov eax, esp", "8bc4"),
        ("lea eax, [esp + 8]", "8d442408"),
        ("mov eax, [ebx]; setb al", "8b03 0f92c0"),
        // Steps after which some pattern of the low bits may be missing.
        ("mov eax, [ebx]; and eax, 5", "8b03 83e005"),
        ("mov eax, [ebx]; or eax, 1", "8b03 83c801"),
        ("mov eax, [ebx]; add eax, eax", "8b03 03c0"),
        ("mov eax, [ebx]; shl eax, 1", "8b03 d1e0"),
        ("mov eax, [ebx]; lea eax, [eax + eax]", "8b03 8d0400"),
        ("mov eax, [ebx]; cmovb eax, ecx", "8b03 0f42c1"),
        // A test without a branch.
        ("mov eax, [ebx]; bound eax, [ecx]", "8b03 6201"),
        // Values without a bit above the ones that the mask keeps.
        ("shr eax, 0x1d", "c1e81d"),
        ("mov eax, [ebx]; shr eax, 0x1d", "8b03 c1e81d"),
        ("movzx eax, byte [ebx]; shr eax, 5", "0fb603 c1e805"),
        (
            "mov ecx, [ebx]; movzx eax, cl; shr eax, 5",
            "8b0b 0fb6c1 c1e805",
        ),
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
fn a_branch_above_a_mask_leaves_its_table_unknown() {
    // mov eax, [ebx]; cmp eax, 5; ja END. Values 6 and 7 never reach the mask.
    let tested = |code: &mut Code<'_>| code.raw("8b03 83f805").short(JA, END).raw(MASK).dispatch();
    assert_eq!(in_a_flow_and_in_bytes(8, tested), (None, None));
    // cmp eax, 5; ja END; mov eax, [ebx]. The test is of another value.
    let loaded = |code: &mut Code<'_>| {
        code.raw("83f805")
            .short(JA, END)
            .raw("8b03")
            .raw(MASK)
            .dispatch()
    };
    assert_eq!(in_a_flow_and_in_bytes(8, loaded), (Some(8), Some(8)));
    // mov eax, [ebx]; jmp L; ret; L. The mask is reached by a jump only.
    let reached = |code: &mut Code<'_>| {
        code.raw("8b03")
            .short(0xeb, START + 5)
            .raw("c3")
            .raw(MASK)
            .dispatch()
    };
    assert_eq!(in_a_flow_and_in_bytes(8, reached), (None, None));
}

#[test]
fn a_call_returns_any_value_in_eax_only() {
    let result = |code: &mut Code<'_>| code.near(0xe8, CALLEE).raw(MASK).dispatch();
    assert_eq!(in_a_flow_and_in_bytes(8, result), (Some(8), Some(8)));
    // mov ebx, [esi]; call CALLEE; mov eax, ebx
    let kept = |code: &mut Code<'_>| {
        code.raw("8b1e")
            .near(0xe8, CALLEE)
            .raw("8bc3")
            .raw(MASK)
            .dispatch()
    };
    assert_eq!(in_a_flow_and_in_bytes(8, kept), (None, None));
}

#[test]
fn only_what_runs_into_a_mask_shows_the_birth_of_its_value() {
    const SLOT: u32 = 0x4900;
    // cmp edx, 1; je OTHER; cmp eax, 5; ja END; jmp MASK. Then the bytes of
    // OTHER, right before the mask. Only 0..5 arrive by the jump to it.
    let beside = |other: &[u8]| {
        let (mut pe, site) = program(8, |code| {
            code.raw("83fa01")
                .short(0x74, START + 12)
                .raw("83f805")
                .short(JA, END)
                .short(0xeb, START + 12 + other.len() as u32)
                .bytes(other)
                .raw(MASK)
                .dispatch()
        });
        pe.import = Some(("@System@@RaiseExcept$qqrv".to_owned(), SLOT));
        pe.export("Dispatch", START);
        values(&pe.build(), site)
    };
    // mov eax, [ebx]
    assert_eq!(beside(&[0x8b, 0x03]), Some(8));
    // mov eax, [ebx], and then bytes that are no instruction
    assert_eq!(beside(&[0x8b, 0x03, 0x0f, 0x04]), None);
    // call [RaiseExcept], which does not return
    let mut raise = vec![0xff, 0x15];
    raise.extend_from_slice(&(va(SLOT).0 as u32).to_le_bytes());
    assert_eq!(beside(&raise), None);
}

#[test]
fn another_way_into_a_mask_adds_no_value() {
    // mov eax, [ebx]; and eax, 7; jmp, with one case that jumps to the mask.
    let (mut pe, site) = program(8, |code| code.raw("8b03").raw(MASK).dispatch());
    pe.export("Dispatch", START);
    let mut case = Code {
        pe: &mut pe,
        at: BODIES + 7,
    };
    case.near(0xe9, START + 2);
    assert_eq!(values(&pe.build(), site), Some(8));
}

#[test]
fn a_mask_that_keeps_the_whole_value_gives_no_table() {
    // mov al, [ebx]; and eax, 0xff
    let extended = |code: &mut Code<'_>| code.raw("8a03 25ff000000").dispatch();
    assert_eq!(in_a_flow_and_in_bytes(256, extended), (None, None));
    // mov eax, [ebx]; and eax, 0xff
    let cut = |code: &mut Code<'_>| code.raw("8b03 25ff000000").dispatch();
    assert_eq!(in_a_flow_and_in_bytes(256, cut), (Some(256), Some(256)));
}

#[test]
fn the_birth_of_a_masked_value_is_within_the_chain_limit() {
    // The load, the mask and the jump are instructions of the chain, and the
    // entry of the flow is not.
    let nops = |count: u32| "90".repeat(count as usize);
    let loaded = |count: u32| {
        in_a_flow_and_in_bytes(8, |code| {
            code.raw("8b03").raw(&nops(count)).raw(MASK).dispatch()
        })
    };
    assert_eq!(loaded(MAX_BOUND_CHAIN - 3), (Some(8), Some(8)));
    assert_eq!(loaded(MAX_BOUND_CHAIN - 2), (None, None));
    let entered =
        |count: u32| in_a_flow_and_in_bytes(8, |code| code.raw(&nops(count)).raw(MASK).dispatch());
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
    // mov eax, [ebx], `steps` times nop, and what bounds eax.
    let work = |steps: usize, bound: &dyn Fn(&mut Code<'_>)| {
        let (mut pe, _) = program(8, |code| {
            bound(code.raw("8b03").raw(&"90".repeat(steps)));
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
fn only_bytes_from_before_a_load_contradict_it() {
    // mov eax, [esp + 0x24], which ends with the bytes of `and al, 0x24`.
    let load = |code: &mut Code<'_>| code.raw("8b442424").raw(MASK).dispatch();
    assert_eq!(in_a_flow_and_in_bytes(8, load), (Some(8), Some(8)));
    // mov eax, 0x2424448b, which ends with the same load.
    let constant = |code: &mut Code<'_>| code.raw("b88b442424").raw(MASK).dispatch();
    assert_eq!(in_a_flow_and_in_bytes(8, constant), (None, None));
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
    let (data, site, branch, target) = code_after_a_table(|code| {
        code.raw("83f805").short(JA, END).raw(MASK);
    });
    assert_eq!(values(&data, site), None);
    assert!(lists(&data, branch, target));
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
        "    je? 0x{:08x}\n        reached from 0x{:08x}, not proven exclusive\n",
        va(branch).0,
        va(START).0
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
        Fingerprint::NotAStart => panic!("no function at the start"),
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
