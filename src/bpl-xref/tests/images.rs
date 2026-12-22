//! The images of one analysis and what their imports lead to.

#![forbid(unsafe_code)]

use bpl_xref::images::{ImageSet, ModuleLink};
use bpl_xref::{Budget, Error, PeKind, PeView};

#[path = "support/class_images.rs"]
mod class_images;

use class_images::Package;

fn views(files: &[Vec<u8>]) -> Vec<PeView<'_>> {
    files
        .iter()
        .map(|data| PeView::parse(data, &mut Budget::default()).unwrap())
        .collect()
}

fn set<'a>(views: &'a [PeView<'a>]) -> ImageSet<'a> {
    let views: Vec<_> = views.iter().collect();
    ImageSet::build(&views, &mut Budget::default()).unwrap()
}

/// The image that each import descriptor of the first image leads to.
fn links(files: &[Vec<u8>]) -> Vec<(Vec<u8>, ModuleLink)> {
    let views = views(files);
    let set = set(&views);
    let modules = set.images()[0].modules();
    modules.map(|(name, link)| (name.to_vec(), link)).collect()
}

#[test]
fn an_image_given_twice_counts_once() {
    let lib = Package::new("lib.bpl").build();
    let mut app = Package::new("app.bpl");
    app.import("lib.bpl", "Thing");
    let app = app.build();
    let files = [app.clone(), lib.clone(), lib, app];
    let views = views(&files);
    let set = set(&views);
    let ids: Vec<_> = set.images().iter().map(|t| t.view().id()).collect();
    assert_eq!(ids, [views[0].id(), views[1].id()]);
    // The copy is not one more module of that name.
    let modules: Vec<_> = set.images()[0].modules().collect();
    assert_eq!(modules, [(&b"lib.bpl"[..], ModuleLink::Given(1))]);
}

#[test]
fn a_module_is_found_by_the_name_of_its_exports_without_case() {
    let mut app = Package::new("");
    for module in ["lib70.bpl", "LIB70.bpl", "lib70.dll", "lib7.bpl"] {
        app.import(module, "Thing");
    }
    assert_eq!(
        links(&[app.build(), Package::new("Lib70.BPL").build()]),
        [
            (b"lib70.bpl".to_vec(), ModuleLink::Given(1)),
            (b"LIB70.bpl".to_vec(), ModuleLink::Given(1)),
            (b"lib70.dll".to_vec(), ModuleLink::Missing),
            (b"lib7.bpl".to_vec(), ModuleLink::Missing),
        ]
    );
}

#[test]
fn two_images_with_the_name_of_a_module_are_ambiguous() {
    let mut app = Package::new("app.bpl");
    app.import("lib.bpl", "Thing");
    let mut other = Package::new("LIB.bpl");
    other.method();
    let files = [app.build(), Package::new("lib.bpl").build(), other.build()];
    assert_eq!(
        links(&files),
        [(b"lib.bpl".to_vec(), ModuleLink::Ambiguous)]
    );
}

#[test]
fn an_image_of_64_bits_is_refused() {
    let mut lib = Package::new("lib.bpl");
    lib.method();
    lib.wide = true;
    let files = [lib.build()];
    let views = views(&files);
    assert_eq!(views[0].kind(), PeKind::Pe32Plus);
    let set = ImageSet::build(&[&views[0]], &mut Budget::default());
    assert!(matches!(set.err(), Some(Error::Malformed(_))));
}
