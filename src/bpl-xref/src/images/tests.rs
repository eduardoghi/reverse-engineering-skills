//! The charges of a set of images against counts made where the work is
//! done. Names are synthetic.

use super::*;
use crate::test_alloc;

#[path = "../../tests/support/class_images.rs"]
mod class_images;

use class_images::{Class, Package};

fn parse(data: &[u8]) -> PeView<'_> {
    PeView::parse(data, &mut Budget::default()).unwrap()
}

/// Besides its tables, a set pays for the comparison of each identity, for
/// the bytes of a repeated image and for each pair of module names.
#[test]
fn a_set_pays_for_the_images_that_it_compares() {
    let long = "m".repeat(200);
    let mut files = Vec::new();
    for n in 0..3 {
        let mut package = Package::new(&format!("{long}{n}"));
        for other in 0..4 {
            package.import(&format!("{long}{other}"), "X");
        }
        files.push(package.build());
    }
    files.push(files[1].clone());
    let views: Vec<_> = files.iter().map(|data| parse(data)).collect();
    let views: Vec<_> = views.iter().collect();
    let mut budget = Budget::default();
    let set = ImageSet::build(&views, &mut budget).unwrap();
    let mut tables = Budget::default();
    for view in &views[..3] {
        ImportTable::parse(view, &mut tables).unwrap();
        ExportTable::parse(view, &mut tables).unwrap();
        ClassIndex::discover(view, &mut tables).unwrap();
    }
    let identities = 1 + 2 + 3;
    let names = 3 * 4 * 3 * (long.len() as u64 + 1 + 1);
    assert_eq!(
        budget.used().work - tables.used().work,
        identities + files[3].len() as u64 + names
    );
    for (at, tables) in set.images().iter().enumerate() {
        let links: Vec<_> = tables.modules().map(|(_, link)| link).collect();
        assert_eq!(
            links,
            [
                ModuleLink::Given(0),
                ModuleLink::Given(1),
                ModuleLink::Given(2),
                ModuleLink::Missing
            ],
            "{at}"
        );
    }
}

/// The digest of an image finds it again and its bytes tell it apart.
#[test]
fn two_images_with_one_identity_are_refused() {
    let [one, other] = ["one.bpl", "two.bpl"].map(|name| Package::new(name).build());
    let [one, again, other] = [&one, &one, &other].map(|data| parse(data));
    let other = other.sharing_id(&one);
    let build = |views: &[&PeView<'_>]| {
        ImageSet::build(views, &mut Budget::default()).map(|set| set.images().len())
    };
    assert_eq!(build(&[&one, &again]).unwrap(), 1);
    assert!(matches!(build(&[&one, &other]), Err(Error::Malformed(_))));
}

/// The memory of a set is that of its tables, of the records of its images
/// and of the links of its modules.
#[test]
fn the_heap_of_a_set_is_charged() {
    let mut lib = Package::new("lib.bpl");
    let base = lib.class(Class {
        name: "TBase",
        ..Class::default()
    });
    lib.export("TBase", base.vmt);
    let mut app = Package::new("app.bpl");
    for module in ["lib.bpl", "none.bpl", "lib.bpl"] {
        app.import(module, "TBase");
    }
    let files = [app.build(), lib.build()];
    let views = files.each_ref().map(|data| parse(data));
    let mut budget = Budget::default();
    test_alloc::start();
    let set = ImageSet::build(&views.each_ref(), &mut budget).unwrap();
    let peak = test_alloc::stop().peak_real;
    let paid = budget.used().memory_bytes;
    assert!(peak > 0 && peak <= paid as i64, "{peak} bytes for {paid}");
    let mut tables = Budget::default();
    for view in &views {
        ImportTable::parse(view, &mut tables).unwrap();
        ExportTable::parse(view, &mut tables).unwrap();
        ClassIndex::discover(view, &mut tables).unwrap();
    }
    let links: usize = set.images().iter().map(|t| t.modules().count()).sum();
    assert_eq!(links, 3);
    let images = 4 * size_of::<ImageTables<'_>>();
    assert_eq!(
        paid - tables.used().memory_bytes,
        (images + links * size_of::<ModuleLink>()) as u64
    );
}
