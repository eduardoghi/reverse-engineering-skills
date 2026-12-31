#![forbid(unsafe_code)]

//! Exports that name data, such as resourcestring records, VMTs and RTTI, as
//! the index of code and `fingerprint` treat them.

use bpl_xref::analysis::Analysis;
use bpl_xref::cfg::CfgResource;
use bpl_xref::fingerprint::{self, Cause, Fingerprint, Fingerprinter, Partial};
use bpl_xref::{
    Budget, ClassIndex, CodeIndex, ExportKind, ExportTable, ImportTable, Limits, PeView,
    StartEvidence, Va, classify_export_name,
};

#[path = "support/locate_images.rs"]
mod locate_images;
use locate_images::*;

/// VMTs, whose names have the form `@...@`. Those of generic classes have the
/// type arguments, with their `$`, inside the `%` of the name.
const VMTS: [&str; 7] = [
    "@Unit@TClass@",
    "@Unit@%TList__1$i%@",
    "@System@Generics@Collections@%TList__1$20System@UnicodeString%@",
    "@Unit@%TList__1$20System@UnicodeString%@TEnumerator@",
    "@Unit@%TDictionary__2$pvp16Rtti@TRttiObject%@%TKeyEnumerator$%@",
    "@Unit@%TList__1$52Unit@%TPair__2$20System@UnicodeStringp12Unit@TThing%%@",
    "@Unit@TOuter@%TInner__1$o%@",
];

/// Decorated names of functions, with a `$` and no `@` at the end.
const FUNCTIONS: [&str; 12] = [
    "@Unit@Run$qqrv",
    "@Unit@TClass@$bctr$qqrv",
    "@Unit@TClass@$bdtr$qqrv",
    "@Unit@TClass@$bcctr$qqrv",
    "@Unit@TRec@$beql$qqrrx9Unit@TRecrx9Unit@TRec",
    "@Unit@%TList__1$i%@$bctr$qqrv",
    "@Unit@%TList__1$i%@Add$qqrxi",
    "@Unit@TClass@%Get$i%$qqrv",
    "@Unit@Use$qqr46Unit@%TList__1$20System@UnicodeString%",
    "@Unit@Use$qqrp23Unit@%TList__1$%TThing$i%%",
    "@@Unit@Run$qqrv",
    "Unit.Func$qqrv",
];

#[test]
fn a_vmt_names_data_and_a_signature_names_code() {
    for name in VMTS {
        assert_eq!(
            classify_export_name(name.as_bytes()),
            ExportKind::Data,
            "{name}"
        );
    }
    for name in FUNCTIONS {
        assert_eq!(
            classify_export_name(name.as_bytes()),
            ExportKind::Function,
            "{name}"
        );
    }
    // RTTI of a generic class ends with `%`, not with `@`.
    assert_eq!(
        classify_export_name(b"@$xp$23Unit@%TList__1$i%"),
        ExportKind::Data
    );
}

#[test]
fn a_resourcestring_of_a_unit_with_a_dotted_name_names_data() {
    for name in [
        "@Unit@_SName",
        "@System@Sysconst@_SUnknown",
        "@Vendor@Product@Consts@_SName",
    ] {
        assert_eq!(
            classify_export_name(name.as_bytes()),
            ExportKind::Data,
            "{name}"
        );
    }
    for name in [
        "@System@@LStrClr$qqrv",
        "@System@@_llmul$qqrv",
        "@System@Sysutils@@_Run$qqrv",
        "@Unit@TClass@Run$qqrv",
        "@Vendor@Product@_Run$qqrv",
    ] {
        assert_eq!(
            classify_export_name(name.as_bytes()),
            ExportKind::Function,
            "{name}"
        );
    }
    // A `_` on a component that is neither the second nor the last says
    // nothing, and a single component is not a member of a unit.
    for name in [
        "@Vendor@Product@_Consts@Name",
        "@Vendor@Product@Name",
        "@_Name",
        "@GetPackageInfoTable",
        "Vendor@Product@_Name",
    ] {
        assert_eq!(
            classify_export_name(name.as_bytes()),
            ExportKind::Unknown,
            "{name}"
        );
    }
}

#[test]
fn the_record_of_a_unit_with_a_dotted_name_starts_no_function_and_gets_no_digest() {
    let mut pe = Pe::new();
    record(&mut pe, 0x1200);
    pe.export("@System@Sysconst@_SName", 0x1200);
    let file = pe.build();
    with_index(&file, |index| assert!(index.start(va(0x1200)).is_none()));
    assert_eq!(fingerprint_of(&file, 0, 0x1200), Fingerprint::Data);
}

#[test]
fn a_name_that_delphi_did_not_decorate_keeps_its_kind() {
    for name in [
        "Initialize",
        "_Run@8",
        "@Run@8",
        "_ZN4Unit3RunEv",
        "Unit@",
        "Run@@8",
        "@Run",
    ] {
        assert_eq!(
            classify_export_name(name.as_bytes()),
            ExportKind::Unknown,
            "{name}"
        );
    }
    for name in ["?Run@@YAXXZ", "my$symbol", "my$symbol@"] {
        let kind = classify_export_name(name.as_bytes());
        let expected = if name.contains('$') {
            ExportKind::Function
        } else {
            ExportKind::Unknown
        };
        assert_eq!(kind, expected, "{name}");
    }
}

fn budget() -> Budget {
    Budget::new(Limits {
        memory_bytes: 256 << 20,
        work: 512 << 20,
        ..Limits::default()
    })
}

fn va(rva: u32) -> Va {
    Va(BASE + u64::from(rva))
}

/// Runs `check` over the index of the code of `file`.
fn with_index(file: &[u8], check: impl FnOnce(&CodeIndex<'_>)) {
    let mut budget = budget();
    let image = PeView::parse(file, &mut budget).unwrap();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let classes = ClassIndex::discover(&image, &mut budget).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    check(&index);
}

#[test]
fn the_vmt_of_a_generic_class_starts_no_function() {
    let mut pe = Pe::new();
    pe.export("@Unit@%TList__1$i%@", 0x1100);
    pe.export("@Unit@%TList__1$i%@Add$qqrxi", 0x1200);
    pe.code(0x1200, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    with_index(&pe.build(), |index| {
        assert!(index.start(va(0x1100)).is_none());
        assert_eq!(index.exports()[0].kind, ExportKind::Data);
        assert!(index.start(va(0x1200)).is_some());
    });
}

/// A resourcestring record, a relocated pointer and an ID, whose bytes also
/// decode to a whole flow that ends in `ret`.
fn record(pe: &mut Pe, rva: u32) {
    pe.pointer(rva, DATA_RVA + 0x600);
    pe.code(rva + 4, &0xc300_u32.to_le_bytes());
}

const DATA_NAMES: [&str; 4] = [
    "@Unit@_SName",
    "@Unit@TClass@",
    "@Unit@%TList__1$i%@",
    "@$xp$11Unit@TClass",
];

/// One export of each kind of data at 0x1200, 0x1220, 0x1240 and 0x1260,
/// each of whose bytes decode to a whole flow.
fn data_image() -> Pe {
    let mut pe = Pe::new();
    record(&mut pe, 0x1200);
    for rva in [0x1220, 0x1240, 0x1260] {
        pe.code(rva, &[0x31, 0xc0, 0xc3]);
    }
    for (name, rva) in DATA_NAMES.iter().zip((0x1200..).step_by(0x20)) {
        pe.export(name, rva);
    }
    // A function above them, whose name is not one of theirs.
    pe.code(0x1800, &[0x31, 0xc0, 0xc3]);
    pe.export("@Unit@Run$qqrv", 0x1800);
    pe
}

fn fingerprint_of(file: &[u8], depth: u32, rva: u32) -> Fingerprint {
    let mut budget = budget();
    let image = PeView::parse(file, &mut budget).unwrap();
    let mut analysis = Analysis::new(&image, &mut budget);
    Fingerprinter::new(depth)
        .fingerprint(&mut analysis, va(rva))
        .unwrap()
}

/// The digest of the bytes at `rva` under a name of a function, to show that
/// they would hash.
fn digest_as_code(mut pe: Pe, rva: u32) -> Fingerprint {
    pe.exports.clear();
    pe.export("@Unit@Run$qqrv", rva);
    let result = fingerprint_of(&pe.build(), 0, rva);
    assert!(matches!(result, Fingerprint::Digest(_)), "{result:?}");
    result
}

#[test]
fn an_address_that_only_data_names_gets_no_digest() {
    let file = data_image().build();
    for (name, rva) in DATA_NAMES.iter().zip((0x1200..).step_by(0x20)) {
        digest_as_code(data_image(), rva);
        for depth in [0, 2] {
            assert_eq!(
                fingerprint_of(&file, depth, rva),
                Fingerprint::Data,
                "{name}"
            );
        }
    }
    let mut out = Vec::new();
    let mut budget = budget();
    let image = PeView::parse(&file, &mut budget).unwrap();
    let arguments = ["0x401200".to_owned(), "@Unit@TClass@".to_owned()];
    fingerprint::run(&mut out, &image, &arguments, 0, &mut budget).unwrap();
    assert_eq!(
        String::from_utf8(out).unwrap(),
        "0x00401200: no function starts at 0x00401200 (exported as data)\n\
         0x00401220: no function starts at 0x00401220 (exported as data)\n"
    );
}

#[test]
fn a_name_of_code_at_the_same_address_keeps_the_digest() {
    for other in ["@Unit@Run$qqrv", "Run"] {
        for name in DATA_NAMES {
            let mut pe = Pe::new();
            pe.code(0x1200, &[0x31, 0xc0, 0xc3]);
            pe.export(name, 0x1200);
            pe.export(other, 0x1200);
            let both = fingerprint_of(&pe.build(), 0, 0x1200);
            assert_eq!(both, digest_as_code(pe, 0x1200), "{name} and {other}");
        }
    }
}

const VMT_RVA: u32 = DATA_RVA + 0xa00;

/// A class in the data section, whose first virtual slot is `slot` and whose
/// published method is at `method`.
fn class(pe: &mut Pe, slot: u32, method: u32) {
    let at = |rva: u32| (rva - DATA_RVA) as usize;
    let name = VMT_RVA + 0x100;
    let methods = VMT_RVA + 0x200;
    let interfaces = VMT_RVA + 0x300;
    let address = |rva: u32| BASE as u32 + rva;
    for (field, value) in [
        (VMT_RVA - 0x4c, address(VMT_RVA)),
        (VMT_RVA - 0x48, address(interfaces)),
        (VMT_RVA - 0x34, address(methods)),
        (VMT_RVA - 0x2c, address(name)),
        (VMT_RVA, address(slot)),
    ] {
        put32(&mut pe.data, at(field), value);
    }
    pe.data[at(name)..at(name) + 7].copy_from_slice(b"\x06TClass");
    // One entry of 10 bytes, its size, the code and the name `Go`.
    put16(&mut pe.data, at(methods), 1);
    put16(&mut pe.data, at(methods) + 2, 9);
    put32(&mut pe.data, at(methods) + 4, address(method));
    pe.data[at(methods) + 8..at(methods) + 11].copy_from_slice(b"\x02Go");
}

fn evidence(file: &[u8], rva: u32) -> StartEvidence {
    let mut bits = StartEvidence::empty();
    with_index(file, |index| {
        if let Some(start) = index.start(va(rva)) {
            bits = start.evidence;
        }
    });
    bits
}

#[test]
fn another_sign_of_a_function_keeps_the_digest_of_a_data_name() {
    let body = [0x31, 0xc0, 0xc3];
    let name = "@Unit@TClass@";
    // A raw `call`, a prologue, a virtual slot and a published method.
    let mut called = Pe::new();
    called.code(0x1200, &body);
    called.code(0x1100, &[0xe8, 0xfb, 0x00, 0x00, 0x00, 0xc3]);
    let mut prologue = Pe::new();
    prologue.code(0x1200, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    let mut slot = Pe::new();
    slot.code(0x1200, &body);
    class(&mut slot, 0x1200, 0x1300);
    let mut method = Pe::new();
    method.code(0x1200, &body);
    class(&mut method, 0x1300, 0x1200);
    for (mut pe, sign) in [
        (called, StartEvidence::DIRECT_CALL),
        (prologue, StartEvidence::PROLOGUE),
        (slot, StartEvidence::VMT_SLOT),
        (method, StartEvidence::PUBLISHED_METHOD),
    ] {
        pe.export(name, 0x1200);
        let file = pe.build();
        let found = evidence(&file, 0x1200);
        assert_eq!(found.bits() & !StartEvidence::SECTION_START, sign, "{sign}");
        let kept = fingerprint_of(&file, 0, 0x1200);
        assert_eq!(kept, digest_as_code(pe, 0x1200), "{sign}");
    }
}

#[test]
fn a_refused_quota_never_turns_a_data_name_into_a_digest_or_a_non_start() {
    let file = data_image().build();
    let run = |work: u64| {
        let mut budget = budget();
        let image = PeView::parse(&file, &mut budget).unwrap();
        let mut parent = Budget::new(Limits {
            memory_bytes: 256 << 20,
            work,
            ..Limits::default()
        });
        let mut analysis = Analysis::new(&image, &mut parent);
        let result = Fingerprinter::new(0).fingerprint(&mut analysis, va(0x1200));
        (result, analysis.budget().used().work)
    };
    let (full, used) = run(512 << 20);
    assert_eq!(full.unwrap(), Fingerprint::Data);
    let mut partial = 0;
    for work in 0..used {
        match run(work).0 {
            Ok(Fingerprint::Partial(Partial {
                cause: Cause::Budget(CfgResource::ParentWork),
                ..
            })) => partial += 1,
            Ok(other) => panic!("{work}: {other:?}"),
            Err(_) => {}
        }
    }
    assert!(partial > 0);
}

/// The bound of one binary search over `len` items, as the crate charges it.
fn search_work(len: u64) -> u64 {
    u64::from(u64::BITS - len.leading_zeros()) + 1
}

/// What the read of a prologue is charged in an image of two sections, the
/// search of the section and the three bytes.
fn prologue_work() -> u64 {
    search_work(2) + 3
}

/// Parent work of the second query of a data address among `count` functions,
/// and the bound of its searches, of the read of the prologue and of the names
/// it reads.
fn data_work(count: u32, names: &[&str]) -> (u64, u64) {
    let mut pe = Pe::new();
    for index in 0..count {
        pe.export(&format!("@Unit@F{index:04}$qqrv"), 0x1400 + 4 * index);
    }
    for name in names {
        pe.export(name, 0x1200);
    }
    pe.code(0x1200, &[0x31, 0xc0, 0xc3]);
    let file = pe.build();
    let (mut exports, mut starts) = (0, 0);
    with_index(&file, |index| {
        exports = index.exports().len() as u64;
        starts = index.starts().len() as u64;
    });
    let mut budget = budget();
    let image = PeView::parse(&file, &mut budget).unwrap();
    let mut analysis = Analysis::new(&image, &mut budget);
    let mut fingerprinter = Fingerprinter::new(0);
    fingerprinter
        .fingerprint(&mut analysis, va(0x1200))
        .unwrap();
    let before = analysis.budget().used().work;
    let result = fingerprinter
        .fingerprint(&mut analysis, va(0x1200))
        .unwrap();
    assert_eq!(result, Fingerprint::Data);
    let spent = analysis.budget().used().work - before;
    // The names at the address and the one that ends them.
    let read = names.len() as u64 + 1;
    // The search of the name, the prologue, the search of the index and that
    // of the starts.
    let bound =
        search_work(exports) + prologue_work() + search_work(exports) + read + search_work(starts);
    (spent, bound)
}

#[test]
fn a_data_answer_is_charged_by_the_names_and_the_starts() {
    for count in [0, 16, 100] {
        for names in [&DATA_NAMES[..1], &DATA_NAMES[..]] {
            let (spent, bound) = data_work(count, names);
            assert_eq!(spent, bound, "{count} functions, {} names", names.len());
        }
    }
}

/// Parent work of the second query of `rva` and of the second search of its
/// name, with `count` names of functions in the image.
fn name_work(count: u32, rva: u32) -> (u64, u64) {
    let mut pe = Pe::new();
    for index in 0..count {
        pe.export(&format!("@Unit@F{index:04}$qqrv"), 0x1200 + 4 * index);
    }
    pe.code(0x1100, &[0x90]);
    let file = pe.build();
    let mut budget = budget();
    let image = PeView::parse(&file, &mut budget).unwrap();
    let mut analysis = Analysis::new(&image, &mut budget);
    let mut fingerprinter = Fingerprinter::new(0);
    fingerprinter.fingerprint(&mut analysis, va(rva)).unwrap();
    let before = analysis.budget().used().work;
    let result = fingerprinter.fingerprint(&mut analysis, va(rva)).unwrap();
    assert_eq!(result, Fingerprint::NotAStart);
    let query = analysis.budget().used().work - before;
    let before = analysis.budget().used().work;
    fingerprinter.label(&mut analysis, va(rva)).unwrap();
    (query, analysis.budget().used().work - before)
}

#[test]
fn the_search_of_the_name_is_charged_by_the_names() {
    // No name and no prologue at 0x1100, so the query is the search of the
    // name and the read of the prologue.
    for count in [1, 16, 100] {
        let name = search_work(u64::from(count));
        let query = name + prologue_work();
        assert_eq!(name_work(count, 0x1100), (query, name), "{count} names");
    }
}

#[test]
fn a_refused_read_of_the_prologue_is_not_a_missing_start() {
    let mut pe = Pe::new();
    pe.export("@Unit@Run$qqrv", 0x1200);
    pe.code(0x1100, &[0x90]);
    let file = pe.build();
    let mut budget = budget();
    let image = PeView::parse(&file, &mut budget).unwrap();
    let mut parent = Budget::default();
    let mut analysis = Analysis::new(&image, &mut parent);
    let mut fingerprinter = Fingerprinter::new(0);
    fingerprinter
        .fingerprint(&mut analysis, va(0x1100))
        .unwrap();
    // What is left pays the search of the one name and not the prologue.
    let left = analysis.budget().limits().work - analysis.budget().used().work;
    analysis.budget().work(left - search_work(1)).unwrap();
    assert_eq!(
        fingerprinter
            .fingerprint(&mut analysis, va(0x1100))
            .unwrap(),
        Fingerprint::Partial(Partial {
            callee: None,
            cause: Cause::Budget(CfgResource::ParentWork),
        })
    );
}

/// `push ebp; mov ebp, esp; xor eax, eax; pop ebp; ret`.
const WITH_PROLOGUE: [u8; 7] = [0x55, 0x8b, 0xec, 0x33, 0xc0, 0x5d, 0xc3];

#[test]
fn a_prologue_keeps_the_digest_of_a_data_name_where_the_scan_takes_no_start() {
    // Aligned right after a backward `jmp rel32`, and unaligned after `ret`.
    let mut after_jump = Pe::new();
    after_jump.code(0x1203, &[0xe9, 0x00, 0xff, 0xff, 0xff]);
    after_jump.code(0x1208, &WITH_PROLOGUE);
    let mut unaligned = Pe::new();
    unaligned.code(0x1200, &[0xc3]);
    unaligned.code(0x1201, &WITH_PROLOGUE);
    for (mut pe, rva) in [(after_jump, 0x1208), (unaligned, 0x1201)] {
        pe.export("@Unit@_helper", rva);
        let file = pe.build();
        with_index(&file, |index| assert!(index.start(va(rva)).is_none()));
        let result = fingerprint_of(&file, 0, rva);
        assert_eq!(result, digest_as_code(pe, rva), "{rva:#x}");
    }
}

#[test]
fn a_call_to_where_the_scan_takes_no_start_is_no_sign_of_a_function() {
    let body = [0x31, 0xc0, 0xc3];
    // Aligned right after a backward `jmp rel32`, and unaligned.
    let mut after_jump = Pe::new();
    after_jump.code(0x1203, &[0xe9, 0x00, 0xff, 0xff, 0xff]);
    after_jump.code(0x1208, &body);
    after_jump.code(0x1100, &[0xe8, 0x03, 0x01, 0x00, 0x00, 0xc3]);
    let mut unaligned = Pe::new();
    unaligned.code(0x1201, &body);
    unaligned.code(0x1100, &[0xe8, 0xfc, 0x00, 0x00, 0x00, 0xc3]);
    for (mut pe, rva) in [(after_jump, 0x1208), (unaligned, 0x1201)] {
        pe.export("@Unit@_helper", rva);
        let file = pe.build();
        with_index(&file, |index| assert!(index.start(va(rva)).is_none()));
        assert_eq!(fingerprint_of(&file, 0, rva), Fingerprint::Data, "{rva:#x}");
    }
}

#[test]
fn a_refused_search_of_the_name_is_not_a_missing_start() {
    let mut pe = Pe::new();
    pe.export("@Unit@Run$qqrv", 0x1200);
    pe.code(0x1100, &[0x90]);
    let file = pe.build();
    let mut budget = budget();
    let image = PeView::parse(&file, &mut budget).unwrap();
    let mut parent = Budget::default();
    let mut analysis = Analysis::new(&image, &mut parent);
    let mut fingerprinter = Fingerprinter::new(0);
    fingerprinter
        .fingerprint(&mut analysis, va(0x1100))
        .unwrap();
    let left = analysis.budget().limits().work - analysis.budget().used().work;
    analysis.budget().work(left).unwrap();
    assert_eq!(
        fingerprinter
            .fingerprint(&mut analysis, va(0x1100))
            .unwrap(),
        Fingerprint::Partial(Partial {
            callee: None,
            cause: Cause::Budget(CfgResource::ParentWork),
        })
    );
    assert!(fingerprinter.label(&mut analysis, va(0x1200)).is_err());
}

#[test]
fn a_name_of_code_that_gives_no_start_keeps_the_answer_of_the_bytes() {
    // Outside executable code no name starts a function, so only the kinds
    // of the names keep such an address from being data.
    let at = DATA_RVA + 0x900;
    for other in ["@Unit@Run$qqrv", "Run"] {
        let mut pe = Pe::new();
        pe.export("@Unit@TClass@", at);
        assert_eq!(fingerprint_of(&pe.build(), 0, at), Fingerprint::Data);
        pe.export(other, at);
        let both = fingerprint_of(&pe.build(), 0, at);
        assert!(matches!(both, Fingerprint::Partial(_)), "{other}: {both:?}");
    }
}

#[test]
fn the_line_of_a_digest_ends_with_the_name_of_the_address() {
    let mut pe = Pe::new();
    pe.code(0x1200, &[0x31, 0xc0, 0xc3]);
    pe.export("@Unit@Run$qqrv", 0x1200);
    let file = pe.build();
    let mut out = Vec::new();
    let mut budget = budget();
    let image = PeView::parse(&file, &mut budget).unwrap();
    fingerprint::run(&mut out, &image, &["401200".to_owned()], 0, &mut budget).unwrap();
    let line = String::from_utf8(out).unwrap();
    assert!(line.starts_with("v2:"), "{line}");
    assert!(line.ends_with("  0x00401200 @Unit@Run$qqrv\n"), "{line}");
}
