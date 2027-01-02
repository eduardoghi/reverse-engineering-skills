//! The charges of a set of images against counts made where the work is
//! done. Names are synthetic.

use super::*;
use crate::class_images::{self, Class, Package};
use crate::test_alloc;

fn parse(data: &[u8]) -> PeView<'_> {
    PeView::parse(data, &mut Budget::default()).unwrap()
}

/// Besides its tables, a set pays for the comparison of each identity, for
/// the bytes of a repeated image, for each pair of module names and for each
/// import, with its search among the exports of another image.
#[test]
fn a_set_pays_for_the_images_that_it_compares() {
    let long = "m".repeat(200);
    let mut files = Vec::new();
    for n in 0..3 {
        let mut package = Package::new(&format!("{long}{n}"));
        for other in 0..4 {
            package.import(&format!("{long}{other}"), "X");
        }
        let code = package.method();
        package.export("X", code);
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
    // Each name has one byte and is compared once, and its end counts too.
    let imports = 3 * 4 + 3 * 2 * (search_work(1) + 2 + 2);
    assert_eq!(
        budget.used().work - tables.used().work,
        identities + files[3].len() as u64 + names + imports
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
/// and of their places, and of the links of its modules.
#[test]
fn the_heap_of_a_set_is_charged() {
    let mut lib = Package::new("lib.bpl");
    let base = lib.class(Class {
        name: b"TBase",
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
    let images = 4 * (size_of::<ImageTables<'_>>() + size_of::<usize>());
    assert_eq!(
        paid - tables.used().memory_bytes,
        (images + links * size_of::<ModuleLink>()) as u64
    );
}

/// Runs `query` with a new budget and returns the work it paid, the looks it
/// took and its answer.
fn counted<R>(query: impl FnOnce(&mut Budget) -> R) -> (u64, u64, R) {
    let mut budget = Budget::default();
    crate::LOOKED.set(0);
    let answer = query(&mut budget);
    (budget.used().work, crate::LOOKED.get(), answer)
}

/// Following a cell pays before it runs for the looks of its searches and the
/// bytes it reads. Each package has one table large enough that its search
/// costs more than the rest of the charge, so that every search is needed.
#[test]
fn following_a_cell_pays_for_its_searches() {
    const MANY: usize = 2048;
    for large in ["slots", "sections", "forwarders", "exports"] {
        let many = |name| if large == name { MANY } else { 1 };
        let mut lib = Package::new("lib.bpl");
        let first = lib.method();
        lib.export("TF", first);
        for n in 0..many("forwarders") {
            lib.forward(&format!("F{n:04}"), "core.X");
        }
        for n in 0..many("exports") {
            lib.export(&format!("E{n:04}"), class_images::BASE + 0x1000 + n as u32);
        }
        let last = lib.export_ordinal(first);
        let mut app = Package::new("app.bpl");
        app.more_sections = if large == "sections" { 64 } else { 0 };
        app.align();
        let own = app.pointer(class_images::BASE);
        let mut slots = vec![
            app.import("lib.bpl", "TF"),
            app.import_ordinal("lib.bpl", 1),
            app.import_ordinal("lib.bpl", last),
            app.import("lib.bpl", "F0000"),
            app.import("lib.bpl", "None"),
            app.import("none.bpl", "TF"),
        ];
        for n in 0..many("slots") {
            slots.push(app.import("lib.bpl", &format!("E{n:04}")));
        }
        let (app, lib) = (app.build(), lib.build());
        let views = [&app, &lib].map(|data| parse(data));
        let set = ImageSet::build(&views.each_ref(), &mut Budget::default()).unwrap();
        let cells = slots.iter().chain([&own, &(class_images::BASE + 7)]);
        let mut tightest = u64::MAX;
        for (at, &cell) in cells.enumerate() {
            // The dword of a cell that no import fills.
            let bytes = if at < slots.len() { 0 } else { 4 };
            let (paid, looked, _) = counted(|budget| {
                let cell = Va(u64::from(cell));
                set.follow(0, cell, budget).unwrap()
            });
            assert!(looked > 0 && looked + bytes <= paid, "{large}, {cell:#x}");
            tightest = tightest.min(paid - looked - bytes);
        }
        // Any search left out would be more than what is paid over them.
        assert!(tightest < 7, "{large}: {tightest}");
    }
}

/// An export costs a search of the ordinals, and one found by its name costs
/// a search of the names and one of the ordinals for each entry that has it.
/// The names are short, so that their bytes do not pay for a search.
#[test]
fn an_export_pays_for_each_search_that_finds_it() {
    const MANY: usize = 4096;
    let mut lib = Package::new("lib.bpl");
    let code = lib.method();
    lib.method();
    lib.export("N", code);
    lib.export("R", code);
    lib.export("R", code + 1);
    for n in 0..MANY {
        lib.forward(&format!("F{n:04}"), "core.X");
    }
    let mut app = Package::new("app.bpl");
    app.import("lib.bpl", "N");
    app.import("lib.bpl", "R");
    app.import_ordinal("lib.bpl", 1);
    let (app, lib) = (app.build(), lib.build());
    let views = [&app, &lib].map(|data| parse(data));
    let set = ImageSet::build(&views.each_ref(), &mut Budget::default()).unwrap();
    let imports: Vec<_> = set.images()[0].imports().entries().collect();
    assert_eq!(imports.len(), 3);
    for (_, import) in imports {
        let (paid, looked, _) = counted(|budget| set.resolve_import(0, import, budget).unwrap());
        assert!(looked <= paid, "{looked} looks for {paid}");
        assert!(paid - looked < search_work(MANY) - 1);
    }
}

/// The digest of a name costs its bytes, and so does the comparison with each
/// entry that has it.
#[test]
fn an_export_pays_for_the_bytes_of_its_name() {
    const REPEATED: u64 = 16;
    let paid = |length: usize| {
        let name = "n".repeat(length);
        let mut lib = Package::new("lib.bpl");
        let code = lib.method();
        for _ in 0..REPEATED {
            lib.export(&name, code);
        }
        let mut app = Package::new("app.bpl");
        app.import("lib.bpl", &name);
        let (app, lib) = (app.build(), lib.build());
        let views = [&app, &lib].map(|data| parse(data));
        let set = ImageSet::build(&views.each_ref(), &mut Budget::default()).unwrap();
        let (_, import) = set.images()[0].imports().entries().next().unwrap();
        let (paid, _, target) = counted(|budget| set.resolve_import(0, import, budget).unwrap());
        assert!(target.is_ok());
        paid
    };
    assert_eq!(paid(4000) - paid(1), 3999 * (1 + REPEATED));
}
