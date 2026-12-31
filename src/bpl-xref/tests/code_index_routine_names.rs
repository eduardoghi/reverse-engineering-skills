//! The code index resolves the RTL routine names of the exports. It charges
//! each name with the prefix of those routines before it reads it.

use bpl_xref::{Budget, ClassIndex, CodeIndex, ExportTable, ImportTable, PeView};

#[path = "support/locate_images.rs"]
mod locate_images;

use locate_images::{Pe, TEXT_RVA};

/// Work of the code index of one function exported under `count` names that
/// start with `prefix`.
fn work(prefix: &str, count: u32) -> u64 {
    let mut pe = Pe::new();
    pe.code(TEXT_RVA, &[0xc3]);
    for alias in 0..count {
        pe.export(
            &format!("{prefix}Zzzzzzzzzzzzzzzzzzzz{alias:03}$qqrv"),
            TEXT_RVA,
        );
    }
    let data = pe.build();
    let mut parse = Budget::default();
    let image = PeView::parse(&data, &mut parse).unwrap();
    let exports = ExportTable::parse(&image, &mut parse).unwrap();
    let imports = ImportTable::parse(&image, &mut parse).unwrap();
    let classes = ClassIndex::discover(&image, &mut parse).unwrap();
    let mut budget = Budget::default();
    CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    budget.used().work
}

/// The names differ from those of another prefix of the same length only by
/// the charge of reading them, the 20 bytes of the window and the 8 routines.
#[test]
fn each_prefixed_name_is_charged_before_it_is_read() {
    for count in [4, 32] {
        assert_eq!(
            work("@System@@", count) - work("@Systex@@", count),
            u64::from(count) * (20 + 8),
            "{count} names"
        );
    }
}
