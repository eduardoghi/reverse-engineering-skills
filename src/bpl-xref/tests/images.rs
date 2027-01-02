//! The images of one analysis and what their imports lead to.

#![forbid(unsafe_code)]

use bpl_xref::images::{
    CellTarget, External, ImageSet, ImageTables, ImageVa, ModuleLink, Unresolved,
};
use bpl_xref::program::{ProgramSet, Supposing, Supposition};
use bpl_xref::{
    Budget, Error, ForwarderTarget, ImportTarget, Limits, PeKind, PeView, TableState, Va,
};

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

const GIVEN: ProgramSet = ProgramSet::of(Supposition::GivenModules);

/// What the cell at `cell` of the image at `image` holds.
fn follow<'a>(set: &ImageSet<'a>, image: usize, cell: u32) -> CellTarget<'a> {
    set.follow(image, Va(u64::from(cell)), &mut Budget::default())
        .unwrap()
}

fn address(image: usize, va: u32, program: ProgramSet) -> CellTarget<'static> {
    CellTarget::Address(Supposing {
        fact: ImageVa {
            image,
            va: Va(u64::from(va)),
        },
        program,
    })
}

/// An address that an import leads to.
fn given(image: usize, va: u32) -> CellTarget<'static> {
    address(image, va, GIVEN)
}

/// Why the import in the cell leads nowhere.
fn why<'a>(set: &ImageSet<'a>, image: usize, cell: u32) -> Unresolved<'a> {
    match follow(set, image, cell) {
        CellTarget::External(external) => external.why,
        other => panic!("{other:?}"),
    }
}

/// A module with the one symbol that the tests import.
fn with_thing(name: &str) -> Vec<u8> {
    let mut lib = Package::new(name);
    let thing = lib.method();
    lib.export("Thing", thing);
    lib.build()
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
    let lib = with_thing("lib.bpl");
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
        links(&[app.build(), with_thing("Lib70.BPL")]),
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

#[test]
fn ordinals_holes_and_absent_symbols_are_apart() {
    let mut lib = Package::new("lib.bpl");
    let first = lib.method();
    let second = lib.method();
    lib.export("First", first);
    let hole = lib.export_ordinal(0);
    let unnamed = lib.export_ordinal(second);
    let mut app = Package::new("app.bpl");
    let by_name = app.import("lib.bpl", "First");
    let by_ordinal = app.import_ordinal("lib.bpl", unnamed);
    let of_hole = app.import_ordinal("lib.bpl", hole);
    let files = [app.build(), lib.build()];
    let views = views(&files);
    let set = set(&views);
    // Nothing says that Windows refuses an empty ordinal.
    assert_eq!(set.mismatches(), []);
    assert_eq!(why(&set, 0, of_hole), Unresolved::NotExported);
    assert_eq!(
        set.images()[1].exports().status().state(),
        TableState::Complete
    );
    assert_eq!(follow(&set, 0, by_name), given(1, first));
    assert_eq!(follow(&set, 0, by_ordinal), given(1, second));
    for lacking in [
        ImportTarget::Ordinal(0),
        ImportTarget::Ordinal(unnamed + 1),
        ImportTarget::Name {
            hint: 0,
            name: b"Absent",
        },
    ] {
        let mut app = Package::new("app.bpl");
        app.import("lib.bpl", "First");
        for _ in 0..2 {
            match lacking {
                ImportTarget::Ordinal(ordinal) => app.import_ordinal("lib.bpl", ordinal),
                ImportTarget::Name { .. } => app.import("lib.bpl", "Absent"),
            };
        }
        let files = [app.build(), lib.build()];
        assert_eq!(
            apart(&files),
            (vec![0], vec![(1, 0, 2, named(lacking), Some(0))])
        );
        let links = links(&files);
        assert!(links.iter().all(|(_, link)| *link == ModuleLink::Missing));
    }
}

/// The positions of the images in the set and those of its mismatches, with
/// the count of the imports, the first one and the image that stays.
type Apart = (Vec<usize>, Vec<(usize, usize, u32, String, Option<usize>)>);

fn apart(files: &[Vec<u8>]) -> Apart {
    let views = views(files);
    let set = set(&views);
    let place = |image: &ImageTables<'_>| {
        let mut ids = views.iter().map(PeView::id);
        ids.position(|id| id == image.view().id()).unwrap()
    };
    let mismatches = set.mismatches().iter();
    (
        set.images().iter().map(place).collect(),
        mismatches
            .map(|one| {
                (
                    one.module,
                    one.importer,
                    one.lacking,
                    named(one.first),
                    one.kept,
                )
            })
            .collect(),
    )
}

/// A package that exports `has` and imports each symbol of another one.
fn tied(module: &str, has: &[&str], takes: &[(&str, &str)]) -> Vec<u8> {
    let mut package = Package::new(module);
    let code = package.method();
    for name in has {
        package.export(name, code);
    }
    for (from, name) in takes {
        package.import(from, name);
    }
    package.build()
}

fn named(target: ImportTarget<'_>) -> String {
    match target {
        ImportTarget::Name { name, .. } => String::from_utf8(name.to_vec()).unwrap(),
        ImportTarget::Ordinal(ordinal) => format!("#{ordinal}"),
    }
}

/// The first image stays, whichever of the two lacks the symbol. What the
/// others lack of one that leaves the set takes nobody else out.
#[test]
fn an_image_that_cannot_be_loaded_with_the_first_one_is_left_out() {
    let app = tied("app.bpl", &["Here"], &[("one.bpl", "Lost")]);
    let one = tied("one.bpl", &["Kept"], &[]);
    let two = tied("two.bpl", &["Kept"], &[("one.bpl", "Gone")]);
    let back = tied("back.bpl", &[], &[("app.bpl", "Away"), ("two.bpl", "Kept")]);
    let files = [app.clone(), app, one, two, back];
    let lost = (2, 0, 1, "Lost".to_owned(), Some(0));
    let away = (0, 4, 1, "Away".to_owned(), Some(0));
    assert_eq!(apart(&files), (vec![0, 3], vec![lost, away]));
}

/// Nothing says which of two is wrong when the imports of the first image lead
/// to both or to none.
#[test]
fn two_images_that_cannot_be_loaded_together_are_both_left_out() {
    let app = |last: &str| {
        let takes = ["one.bpl", "three.bpl", last].map(|module| (module, "Kept"));
        tied("app.bpl", &[], &takes)
    };
    let one = tied("one.bpl", &["Kept"], &[]);
    let two = tied(
        "two.bpl",
        &["Kept"],
        &[("one.bpl", "Gone"), ("one.bpl", "Kept")],
    );
    let three = tied("three.bpl", &["Kept"], &[("none.bpl", "Kept")]);
    let gone = (1, 2, 1, "Gone".to_owned(), None);
    let files = [app("two.bpl"), one, two, three];
    assert_eq!(apart(&files), (vec![0, 3], vec![gone.clone()]));
    let [_, one, two, three] = files;
    let far = tied("app.bpl", &[], &[("three.bpl", "Kept")]);
    assert_eq!(apart(&[far, one, two, three]), (vec![0, 3], vec![gone]));
}

/// Windows does not load what no import of the first image leads to, so such an
/// image takes none of the others out. One that leaves leads to nothing.
#[test]
fn an_image_that_the_first_one_does_not_lead_to_is_the_wrong_one() {
    let app = tied("app.bpl", &[], &[("mid.bpl", "Kept")]);
    let mid = tied("mid.bpl", &["Kept"], &[("low.bpl", "Kept")]);
    let low = tied("low.bpl", &["Kept"], &[("out.bpl", "Kept")]);
    let far = tied("far.bpl", &["Kept"], &[("low.bpl", "Gone")]);
    let gone = (2, 3, 1, "Gone".to_owned(), Some(2));
    let files = [app, mid, low, far.clone()];
    assert_eq!(apart(&files), (vec![0, 1, 2], vec![gone]));
    // What lacks the symbol can be the one outside.
    let app = tied("app.bpl", &[], &[("low.bpl", "Kept"), ("far.dll", "Kept")]);
    let low = tied("low.bpl", &["Kept"], &[("far.bpl", "Kept")]);
    let old = tied("far.bpl", &["Other"], &[]);
    let missing = (2, 1, 1, "Kept".to_owned(), None);
    assert_eq!(
        apart(&[app.clone(), low.clone(), old]),
        (vec![0], vec![missing])
    );
    // The module of both files that go together with the first one stays.
    let away = tied("low.bpl", &["Kept"], &[("app.bpl", "Away")]);
    let first = (0, 1, 1, "Away".to_owned(), Some(0));
    let alone = tied("two.bpl", &["Kept"], &[("far.bpl", "Gone")]);
    let last = (3, 2, 1, "Gone".to_owned(), None);
    assert_eq!(
        apart(&[app, away, alone, far]),
        (vec![0], vec![first, last])
    );
}

/// When one of two images with a name leaves, the other one is the module of
/// that name and its symbols count.
#[test]
fn an_image_that_is_no_longer_ambiguous_is_compared() {
    let app = tied("app.bpl", &[], &[("lib.bpl", "Thing")]);
    let one = tied("lib.bpl", &["Thing"], &[("app.bpl", "Away")]);
    let two = tied("lib.bpl", &["Other"], &[]);
    let away = (0, 1, 1, "Away".to_owned(), Some(0));
    let thing = (2, 0, 1, "Thing".to_owned(), Some(0));
    assert_eq!(
        apart(&[app.clone(), one, two]),
        (vec![0], vec![away, thing])
    );
    // Two that stay are ambiguous and nobody says which one lacks it.
    let two = [["Thing"], ["Other"]].map(|has| tied("lib.bpl", &has, &[]));
    let [one, two] = two;
    assert_eq!(apart(&[app, one, two]), (vec![0, 1, 2], vec![]));
}

/// A report writes the name of the symbol that is lacking, so its length is paid.
#[test]
fn a_long_name_that_is_lacking_is_paid() {
    let lib = tied("lib.bpl", &["Thing"], &[]);
    let [short, long] = [10, 1010].map(|length| {
        let name = "N".repeat(length);
        let files = [tied("app.bpl", &[], &[("lib.bpl", &name)]), lib.clone()];
        let views = views(&files);
        let given: Vec<_> = views.iter().collect();
        let mut budget = Budget::default();
        let set = ImageSet::build(&given, &mut budget).unwrap();
        assert_eq!(set.mismatches().len(), 1);
        budget.used().memory_bytes
    });
    // A character of the name can have four in the text, and the text can have
    // twice the room that it needs.
    assert_eq!(long - short, 8 * 1000);
}

/// An image that imports from itself says nothing of the ones given.
#[test]
fn an_image_that_lacks_what_it_imports_from_itself_stays() {
    let app = tied(
        "app.bpl",
        &["Here"],
        &[("app.bpl", "Away"), ("lib.bpl", "Thing")],
    );
    let lib = tied("lib.bpl", &["Thing"], &[("lib.bpl", "Away")]);
    assert_eq!(apart(&[app, lib]), (vec![0, 1], vec![]));
}

#[test]
fn a_symbol_of_another_module_is_named_and_not_followed() {
    let mut core = Package::new("core.dll");
    let real = core.method();
    core.export("Real", real);
    let mut lib = Package::new("lib.bpl");
    lib.forward("Thing", "core.Real");
    let mut app = Package::new("app.bpl");
    let slot = app.import("lib.bpl", "Thing");
    let files = [app.build(), lib.build(), core.build()];
    let views = views(&files);
    let set = set(&views);
    let Unresolved::Forwarded(forwarder) = why(&set, 0, slot) else {
        panic!("not forwarded");
    };
    assert_eq!(forwarder.module, b"core");
    assert_eq!(forwarder.target, ForwarderTarget::Name(b"Real"));
}

#[test]
fn a_name_exported_twice_leads_to_one_address_or_to_none() {
    let mut lib = Package::new("lib.bpl");
    let one = lib.method();
    let other = lib.method();
    lib.export("Same", one);
    lib.export("Same", one);
    lib.export("Differs", one);
    lib.export("Differs", other);
    lib.forward("Mixed", "core.Real");
    lib.export("Mixed", other);
    let mut app = Package::new("app.bpl");
    let same = app.import("lib.bpl", "Same");
    let differs = app.import("lib.bpl", "Differs");
    let mixed = app.import("lib.bpl", "Mixed");
    let files = [app.build(), lib.build()];
    let views = views(&files);
    let set = set(&views);
    assert_eq!(follow(&set, 0, same), given(1, one));
    assert_eq!(why(&set, 0, differs), Unresolved::SymbolAmbiguous);
    assert_eq!(why(&set, 0, mixed), Unresolved::SymbolAmbiguous);
}

/// A damaged table may have lost the symbol, so it never says that the
/// module does not export it. What it still has is used.
#[test]
fn a_damaged_export_table_does_not_deny_a_symbol() {
    let mut lib = Package::new("lib.bpl");
    let thing = lib.method();
    lib.export("Thing", thing);
    lib.export("Broken", class_images::BASE + 0x7fff_0000);
    let mut app = Package::new("app.bpl");
    let kept = app.import("lib.bpl", "Thing");
    let broken = app.import("lib.bpl", "Broken");
    let absent = app.import("lib.bpl", "Absent");
    let app = app.build();
    let files = [app.clone(), lib.build()];
    let views_ = views(&files);
    let some = set(&views_);
    assert_eq!(
        some.images()[1].exports().status().state(),
        TableState::Partial
    );
    assert_eq!(follow(&some, 0, kept), given(1, thing));
    assert_eq!(why(&some, 0, broken), Unresolved::Unreadable);
    assert_eq!(why(&some, 0, absent), Unresolved::Unreadable);

    // Without its names the table has only ordinals.
    lib.missing_names = 0x10_0000;
    let files = [app, lib.build()];
    let views_ = views(&files);
    let none = set(&views_);
    assert_eq!(why(&none, 0, kept), Unresolved::Unreadable);
}

/// What an import says rests on the image given for its module, and what the
/// set says about its modules rests on nothing else.
#[test]
fn an_answer_says_that_it_supposes_the_image_given_for_a_module() {
    let mut lib = Package::new("lib.bpl");
    let thing = lib.method();
    lib.export("Thing", thing);
    lib.export("Twice", thing);
    lib.export("Twice", thing + 1);
    lib.forward("Taken", "core.Real");
    let hole = lib.export_ordinal(0);
    let mut app = Package::new("app.bpl");
    let here = app.method();
    app.align();
    let own = app.pointer(here);
    let found = app.import("lib.bpl", "Thing");
    let absent = app.import_ordinal("lib.bpl", hole);
    let twice = app.import("lib.bpl", "Twice");
    let taken = app.import("lib.bpl", "Taken");
    let missing = app.import("none.bpl", "Thing");
    let files = [app.build(), lib.build()];
    let views = views(&files);
    let set = set(&views);
    assert_eq!(follow(&set, 0, own), address(0, here, ProgramSet::EMPTY));
    let CellTarget::Address(found) = follow(&set, 0, found) else {
        panic!("not found");
    };
    assert_eq!(found.assert_under(ProgramSet::EMPTY), None);
    assert_eq!(found.assert_under(GIVEN).unwrap().image, 1);
    for slot in [absent, twice, taken] {
        assert_eq!(why(&set, 0, slot).program(), GIVEN);
    }
    assert_eq!(why(&set, 0, missing).program(), ProgramSet::EMPTY);
    assert_eq!(Unresolved::Unreadable.program(), GIVEN);
    assert_eq!(Unresolved::ModuleAmbiguous.program(), ProgramSet::EMPTY);
}

#[test]
fn an_import_of_a_module_of_two_images_is_not_chosen() {
    let mut files = Vec::new();
    for padding in 0..2 {
        let mut lib = Package::new("lib.bpl");
        lib.put(&vec![0x90; padding]);
        let thing = lib.method();
        lib.export("Thing", thing);
        files.push(lib.build());
    }
    let mut app = Package::new("app.bpl");
    let slot = app.import("lib.bpl", "Thing");
    files.push(app.build());
    let views = views(&files);
    let set = set(&views);
    assert_eq!(
        follow(&set, 2, slot),
        CellTarget::External(External {
            module: b"lib.bpl",
            symbol: ImportTarget::Name {
                hint: 0,
                name: b"Thing"
            },
            why: Unresolved::ModuleAmbiguous,
        })
    );
}

/// The loader replaces the bytes of a slot, so none of them is read from the
/// file, not even when the slot covers only a part of the cell.
#[test]
fn a_cell_is_read_from_the_file_only_when_no_import_fills_a_byte_of_it() {
    let mut app = Package::new("app.bpl");
    let target = app.method();
    app.align();
    let cells = [0; 5].map(|_| app.pointer(target));
    app.import("lib.bpl", "Thing");
    app.import_again(cells[2] + 2);
    let files = [app.build()];
    let views = views(&files);
    let set = set(&views);
    assert_eq!(
        set.images()[0].imports().status().state(),
        TableState::Complete
    );
    let own = address(0, target, ProgramSet::EMPTY);
    assert_eq!(
        cells.map(|cell| follow(&set, 0, cell) == own),
        [true, true, false, false, true]
    );
    // The first and the last byte of the slot, and the cells beside it.
    let slot = cells[2] + 2;
    for (cell, read) in [
        (slot - 4, true),
        (slot - 3, false),
        (slot + 3, false),
        (slot + 4, true),
    ] {
        let seen = follow(&set, 0, cell);
        assert_eq!(seen != CellTarget::Unreadable, read, "{cell:#x}");
    }
    assert_eq!(why(&set, 0, slot), Unresolved::ModuleMissing);
}

/// The slots that a damaged table lost cannot be told from other cells.
#[test]
fn a_damaged_import_table_leaves_no_cell_to_the_file() {
    let mut app = Package::new("app.bpl");
    let target = app.method();
    app.align();
    let cell = app.pointer(target);
    let slot = app.import("lib.bpl", "Thing");
    let before = app.build();
    app.import_again(slot + 2);
    let files = [before, app.build()];
    let views = views(&files);
    let own = address(0, target, ProgramSet::EMPTY);
    for (view, state, seen) in [
        (&views[0], TableState::Complete, own),
        (&views[1], TableState::Partial, CellTarget::Unreadable),
    ] {
        let set = ImageSet::build(&[view], &mut Budget::default()).unwrap();
        assert_eq!(set.images()[0].imports().status().state(), state);
        assert_eq!(follow(&set, 0, cell), seen);
    }
}

#[test]
fn a_cell_without_file_bytes_is_unreadable() {
    let files = [Package::new("app.bpl").build()];
    let views = views(&files);
    let set = set(&views);
    for cell in [0, 4, class_images::BASE + 0x7fff_0000, u32::MAX] {
        assert_eq!(follow(&set, 0, cell), CellTarget::Unreadable);
    }
}

/// Any budget gives the whole answer or the quota that refused it.
#[test]
fn a_smaller_budget_refuses_and_never_changes_an_answer() {
    let mut lib = Package::new("lib.bpl");
    let thing = lib.method();
    lib.export("Thing", thing);
    let mut app = Package::new("app.bpl");
    let slot = app.import("lib.bpl", "Thing");
    let files = [app.build(), lib.build(), lib.build()];
    let views = views(&files);
    let views: Vec<_> = views.iter().collect();
    let answer = |budget: &mut Budget| {
        let set = ImageSet::build(&views, budget)?;
        let target = set.follow(0, Va(u64::from(slot)), budget)?;
        Ok((set.images().len(), target))
    };
    let mut whole = Budget::default();
    assert_eq!(answer(&mut whole).unwrap(), (2, given(1, thing)));
    let used = whole.used();
    let steps = |total: u64| (0..total).step_by((total / 97) as usize + 1);
    for work in steps(used.work) {
        let limits = Limits {
            work,
            ..Limits::default()
        };
        assert!(matches!(
            answer(&mut Budget::new(limits)),
            Err(Error::Limit("work"))
        ));
    }
    for memory_bytes in steps(used.memory_bytes) {
        let limits = Limits {
            memory_bytes,
            ..Limits::default()
        };
        assert!(matches!(
            answer(&mut Budget::new(limits)),
            Err(Error::Limit("memory"))
        ));
    }
    let limits = Limits {
        work: used.work,
        memory_bytes: used.memory_bytes,
        ..Limits::default()
    };
    assert!(answer(&mut Budget::new(limits)).is_ok());
}

/// A symbol that the image given takes from another module is one that it
/// exports, even when the other one lacks it.
#[test]
fn a_forwarded_symbol_is_not_lacking() {
    let mut lib = Package::new("lib.bpl");
    lib.forward("Thing", "core.Real");
    let app = tied("app.bpl", &[], &[("lib.bpl", "Thing")]);
    let files = [app, lib.build(), tied("core.dll", &["Other"], &[])];
    assert_eq!(apart(&files), (vec![0, 1, 2], vec![]));
}

/// A program loads without what it imports late.
#[test]
fn a_delayed_import_takes_no_image_out() {
    let mut app = Package::new("app.bpl");
    app.import("lib.bpl", "Thing");
    let rva = |va: u32| va - class_images::BASE;
    app.align();
    let module = app.put(b"lib.bpl\0");
    app.align();
    let name = app.put(b"\0\0Late\0");
    app.align();
    let names = app.dword(rva(name));
    app.dword(0);
    // The addresses are RVAs, and the slots are those of the names.
    let table = app.dword(1);
    for value in [rva(module), 0, rva(names), rva(names), 0, 0, 0] {
        app.dword(value);
    }
    app.put(&[0; 32]);
    let mut data = app.build();
    let header = u32::from_le_bytes(data[0x3c..0x40].try_into().unwrap()) as usize;
    // The directory of the delayed imports is the one at 13.
    let directory = header + 24 + 96 + 13 * 8;
    data[directory..directory + 4].copy_from_slice(&rva(table).to_le_bytes());
    data[directory + 4..directory + 8].copy_from_slice(&64u32.to_le_bytes());
    let files = [data, tied("lib.bpl", &["Thing"], &[])];
    assert_eq!(apart(&files), (vec![0, 1], vec![]));
}
