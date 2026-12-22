#![forbid(unsafe_code)]

//! Exports that name data, such as resourcestring records, VMTs and RTTI, as
//! the index of code and `fingerprint` treat them.

use bpl_xref::{
    Budget, ClassIndex, CodeIndex, ExportKind, ExportTable, ImportTable, Limits, PeView, Va,
    classify_export_name,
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
