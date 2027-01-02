//! The classes of a set of images, by VMT, and the parent of each.

#![forbid(unsafe_code)]

use bpl_xref::classes::{ClassId, ClassLink, ClassWorld};
use bpl_xref::images::{ImageSet, ImageVa, Unresolved};
use bpl_xref::program::{ProgramSet, Supposing, Supposition};
use bpl_xref::{Budget, Error, Limits, PeView, TableState, Va, VmtLayout};

#[path = "support/class_images.rs"]
mod class_images;

use class_images::{BASE, Class, PARENT, Package, Vmt};

const GIVEN: ProgramSet = ProgramSet::of(Supposition::GivenModules);

const INVALID: ClassLink<'static> = ClassLink::Invalid(ProgramSet::EMPTY);
const INVALID_GIVEN: ClassLink<'static> = ClassLink::Invalid(GIVEN);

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

fn world<'s, 'a>(set: &'s ImageSet<'a>) -> ClassWorld<'s, 'a> {
    ClassWorld::build(set, &mut Budget::default()).unwrap()
}

fn class(package: &mut Package, name: &str, parent: u32) -> Vmt {
    package.class(Class {
        name: name.as_bytes(),
        parent,
        ..Class::default()
    })
}

fn at(image: usize, va: u32) -> ImageVa {
    ImageVa {
        image,
        va: Va(u64::from(va)),
    }
}

fn find(world: &ClassWorld<'_, '_>, image: usize, class: Vmt) -> ClassId {
    world
        .find(at(image, class.vmt), &mut Budget::default())
        .unwrap()
        .unwrap()
}

/// A class that a cell of its own image names.
fn near(class: ClassId) -> ClassLink<'static> {
    ClassLink::Known(Supposing {
        fact: class,
        program: ProgramSet::EMPTY,
    })
}

/// A class that an import names.
fn far(class: ClassId) -> ClassLink<'static> {
    ClassLink::Known(Supposing {
        fact: class,
        program: GIVEN,
    })
}

#[test]
fn a_class_is_its_vmt_and_not_its_name() {
    let mut app = Package::new("");
    let shape = class(&mut app, "TObject", 0);
    let sound = class(&mut app, "TObject", 0);
    // Two units with a `TItem` each, and a class below each `TItem`.
    let item_of_shape = class(&mut app, "TItem", shape.cell);
    let item_of_sound = class(&mut app, "TItem", sound.cell);
    let square = class(&mut app, "TSquare", item_of_shape.cell);
    let note = class(&mut app, "TNote", item_of_sound.cell);
    let files = [app.build()];
    let views = views(&files);
    let set = set(&views);
    let world = world(&set);
    let id = |class| find(&world, 0, class);
    for item in [item_of_shape, item_of_sound] {
        assert_eq!(world.entry(id(item)).name, b"TItem");
        assert_eq!(world.vmt(id(item)), at(0, item.vmt));
    }
    for (class, parent) in [
        (item_of_shape, shape),
        (item_of_sound, sound),
        (square, item_of_shape),
        (note, item_of_sound),
    ] {
        assert_eq!(world.parent(id(class)), Some(near(id(parent))));
    }
    assert_eq!(world.parent(id(shape)), None);
    assert!(world.classes().is_sorted_by_key(|class| world.vmt(class)));
    let past = at(0, square.vmt + 4);
    assert_eq!(world.find(past, &mut Budget::default()).unwrap(), None);
}

/// Classes of one name in two packages, with the same address in both.
#[test]
fn an_imported_parent_is_found_by_module_and_symbol() {
    let mut files = Vec::new();
    for module in ["one.bpl", "two.bpl"] {
        let mut lib = Package::new(module);
        let thing = class(&mut lib, "TObject", 0);
        lib.export("@Lib@TThing@", thing.vmt);
        files.push((lib.build(), thing));
    }
    let [(one, thing), (two, same)] = files.try_into().unwrap();
    assert_eq!(thing, same);
    let mut app = Package::new("app.bpl");
    let slot = app.import("two.bpl", "@Lib@TThing@");
    let mine = class(&mut app, "TMine", slot);
    let files = [app.build(), one, two];
    let views = views(&files);
    let set = set(&views);
    let world = world(&set);
    let [one, two] = [1, 2].map(|image| find(&world, image, thing));
    assert_ne!(one, two);
    let mine = find(&world, 0, mine);
    assert_eq!(world.parent(mine), Some(far(two)));
    // The parent is a fact only for who accepts the image given.
    let Some(ClassLink::Known(parent)) = world.parent(mine) else {
        panic!("no parent");
    };
    assert_eq!(parent.assert_under(ProgramSet::EMPTY), None);
    assert_eq!(parent.assert_under(GIVEN), Some(two));
    assert!(world.external().is_empty());
}

#[test]
fn a_parent_out_of_the_images_keeps_its_import() {
    let mut lib = Package::new("lib.bpl");
    let slot = lib.import("core.bpl", "@Core@TObject@");
    let absent = lib.import("lib.bpl", "@Lib@TAbsent@");
    let thing = class(&mut lib, "TThing", slot);
    let below = class(&mut lib, "TBelow", thing.cell);
    let other = class(&mut lib, "TOther", absent);
    let files = [lib.build()];
    let views = views(&files);
    let set = set(&views);
    let world = world(&set);
    let [thing, below, other] = [thing, below, other].map(|class| find(&world, 0, class));
    let external = |class| match world.parent(class) {
        Some(ClassLink::External(external)) => external,
        other => panic!("{other:?}"),
    };
    assert_eq!(external(thing).module, b"core.bpl");
    assert_eq!(external(thing).why, Unresolved::ModuleMissing);
    assert_eq!(external(other).why, Unresolved::NotExported);
    assert_eq!(world.parent(below), Some(near(thing)));
    assert_eq!(
        world.external(),
        [(thing, external(thing)), (other, external(other))]
    );
}

#[test]
fn a_parent_in_two_images_of_one_module_name_is_not_chosen() {
    let mut files = Vec::new();
    for padding in 0..2 {
        let mut lib = Package::new("lib.bpl");
        lib.put(&vec![0x90; padding]);
        let thing = class(&mut lib, "TObject", 0);
        lib.export("@Lib@TThing@", thing.vmt);
        files.push(lib.build());
    }
    let mut app = Package::new("app.bpl");
    let slot = app.import("lib.bpl", "@Lib@TThing@");
    let mine = class(&mut app, "TMine", slot);
    files.push(app.build());
    // A copy of one of them counts once and is not one more candidate.
    files.push(files[0].clone());
    let views = views(&files);
    let all = set(&views);
    assert_eq!(all.images().len(), 3);
    let tied = world(&all);
    assert_eq!(tied.classes().len(), 3);
    assert!(matches!(
        tied.parent(find(&tied, 2, mine)),
        Some(ClassLink::External(external)) if external.why == Unresolved::ModuleAmbiguous
    ));
    // With only the copies the module has one image.
    let copies = [&views[0], &views[2], &views[3]];
    let copies = ImageSet::build(&copies, &mut Budget::default()).unwrap();
    let tied = world(&copies);
    assert!(matches!(
        tied.parent(find(&tied, 1, mine)),
        Some(ClassLink::Known(parent)) if tied.vmt(parent.fact).image == 0
    ));
}

#[test]
fn every_link_of_a_cycle_is_cut() {
    let mut app = Package::new("");
    let own = class(&mut app, "TObject", 0);
    app.patch(own.cell + PARENT, own.cell);
    let ring: Vec<_> = (0..3)
        .map(|n| class(&mut app, &format!("TRing{n}"), 0))
        .collect();
    for n in 0..3 {
        app.patch(ring[n].cell + PARENT, ring[(n + 1) % 3].cell);
    }
    let hangs = class(&mut app, "THangs", ring[1].cell);
    let last = class(&mut app, "TLast", hangs.cell);
    let files = [app.build()];
    let views = views(&files);
    let set = set(&views);
    let world = world(&set);
    let id = |class| find(&world, 0, class);
    for class in [own, ring[0], ring[1], ring[2]] {
        assert_eq!(world.parent(id(class)), Some(INVALID));
    }
    assert_eq!(world.parent(id(hangs)), Some(near(id(ring[1]))));
    assert_eq!(world.parent(id(last)), Some(near(id(hangs))));
}

/// The links of a cycle between two images are cut because of the images
/// given for the modules, those inside one image too.
#[test]
fn a_cycle_through_imports_supposes_the_images_given() {
    let mut lib = Package::new("lib.bpl");
    let slot = lib.import("app.bpl", "TOwn");
    let base = class(&mut lib, "TBase", slot);
    let below = class(&mut lib, "TBelow", base.cell);
    lib.export("TBelow", below.vmt);
    let mut app = Package::new("app.bpl");
    let slot = app.import("lib.bpl", "TBelow");
    let own = class(&mut app, "TOwn", slot);
    app.export("TOwn", own.vmt);
    let files = [lib.build(), app.build()];
    let views = views(&files);
    let set = set(&views);
    let world = world(&set);
    for (image, class) in [(0, base), (0, below), (1, own)] {
        assert_eq!(
            world.parent(find(&world, image, class)),
            Some(INVALID_GIVEN)
        );
    }
}

#[test]
fn a_cell_without_a_class_is_invalid_and_not_a_root() {
    let mut lib = Package::new("lib.bpl");
    let code = lib.method();
    lib.export("@Lib@Code$qqrv", code);
    let mut app = Package::new("app.bpl");
    let alone = class(&mut app, "TObject", 0);
    app.align();
    let to_code = app.pointer(alone.vmt + 4);
    let slot = app.import("lib.bpl", "@Lib@Code$qqrv");
    let broken = [
        class(&mut app, "TNoBytes", BASE + 0x7fff_0000),
        class(&mut app, "TNoClass", to_code),
        class(&mut app, "TNoVmt", slot),
    ];
    let files = [app.build(), lib.build()];
    let views = views(&files);
    let set = set(&views);
    let world = world(&set);
    // The last one is read from the image given for a module.
    for (class, link) in broken.into_iter().zip([INVALID, INVALID, INVALID_GIVEN]) {
        let class = find(&world, 0, class);
        assert_eq!(world.parent(class), Some(link));
    }
}

/// The loader can fill the field of a VMT itself. What the file has there is
/// not the parent, and the cell that the import names can be in another
/// image.
#[test]
fn a_parent_field_that_an_import_fills_is_not_read_from_the_file() {
    let mut lib = Package::new("lib.bpl");
    let base = class(&mut lib, "TObject", 0);
    let beyond = lib.import("core.bpl", "@Core@TObject@");
    lib.export("Cell", base.cell);
    lib.export("Beyond", beyond);
    lib.forward("None", "core.None");
    let empty = lib.dword(0x10);
    lib.export("Empty", empty);
    let mut app = Package::new("app.bpl");
    let decoy = class(&mut app, "TObject", 0);
    let mut own = |symbol| {
        let own = class(&mut app, "TOwn", decoy.cell);
        app.import("lib.bpl", symbol);
        app.import_again(own.cell + PARENT);
        own
    };
    let tied = own("Cell");
    let lost = own("None");
    let outside = own("Beyond");
    let named_by_none = own("Empty");
    let nowhere = class(&mut app, "TNowhere", decoy.cell);
    app.import("none.bpl", "Cell");
    app.import_again(nowhere.cell + PARENT);
    // An import can fill a part of the field alone.
    let half = class(&mut app, "THalf", decoy.cell);
    app.import("lib.bpl", "Cell");
    app.import_again(half.cell + PARENT + 2);
    let files = [app.build(), lib.build()];
    let views = views(&files);
    let set = set(&views);
    assert_eq!(
        set.images()[0].imports().status().state(),
        TableState::Complete
    );
    let world = world(&set);
    let parent = |class| world.parent(find(&world, 0, class));
    assert_eq!(parent(tied), Some(far(find(&world, 1, base))));
    assert_eq!(parent(lost), Some(INVALID_GIVEN));
    assert_eq!(parent(outside), Some(INVALID_GIVEN));
    assert_eq!(parent(named_by_none), Some(INVALID_GIVEN));
    assert_eq!(parent(nowhere), Some(INVALID));
    assert_eq!(parent(half), Some(INVALID));
    assert!(world.external().is_empty());
}

/// The symbol of a generic class has a `$`, as that of a routine. The address
/// says that it names a class.
#[test]
fn a_generic_class_is_a_parent_like_any_other() {
    const SYMBOL: &str = "@Lib@%TPairs__1$i%@";
    let mut lib = Package::new("lib.bpl");
    let generic = class(&mut lib, "TPairs<System.Integer>", 0);
    lib.export(SYMBOL, generic.vmt);
    let mut app = Package::new("app.bpl");
    let cell = app.import("lib.bpl", SYMBOL);
    let own = class(&mut app, "TOwnPairs", cell);
    let files = [lib.build(), app.build()];
    let views = views(&files);
    let set = set(&views);
    let world = world(&set);
    let [generic, own] = [find(&world, 0, generic), find(&world, 1, own)];
    assert_eq!(world.parent(own), Some(far(generic)));
}

/// The class of a published field is the one of its cell, whatever its name.
#[test]
fn the_cell_of_a_field_leads_to_its_class() {
    let mut lib = Package::new("lib.bpl");
    let there = class(&mut lib, "TItem", 0);
    lib.export("@Lib@TItem@", there.vmt);
    let mut app = Package::new("app.bpl");
    let here = class(&mut app, "TItem", 0);
    let slot = app.import("lib.bpl", "@Lib@TItem@");
    let fields = app.fields(&[(4, "Near", here.cell), (8, "Far", slot)]);
    let holder = app.class(Class {
        name: b"THolder",
        fields,
        ..Class::default()
    });
    let files = [app.build(), lib.build()];
    let views = views(&files);
    let set = set(&views);
    let world = world(&set);
    let tables = &set.images()[0];
    let budget = &mut Budget::default();
    let vmt = Va(u64::from(holder.vmt));
    let table = tables
        .classes()
        .published_fields(tables.view(), tables.imports(), vmt, budget)
        .unwrap();
    let classes: Vec<_> = table
        .fields
        .iter()
        .map(|field| {
            assert_eq!(field.class, b"TItem");
            let va = field.class_cell().unwrap();
            world.follow(ImageVa { image: 0, va }, budget).unwrap()
        })
        .collect();
    assert_eq!(
        classes,
        [near(find(&world, 0, here)), far(find(&world, 1, there))]
    );
}

#[test]
fn both_layouts_tie_their_classes() {
    let mut old = Package::new("old.bpl");
    let object = class(&mut old, "TObject", 0);
    old.export("@Old@TObject@", object.vmt);
    let mut modern = Package::new("modern.bpl");
    let slot = modern.import("old.bpl", "@Old@TObject@");
    let new = |package: &mut Package, name: &str, parent| {
        package.class(Class {
            name: name.as_bytes(),
            parent,
            modern: true,
            ..Class::default()
        })
    };
    let base = new(&mut modern, "TBase", slot);
    let leaf = new(&mut modern, "TLeaf", base.cell);
    let files = [old.build(), modern.build()];
    let views = views(&files);
    let set = set(&views);
    let world = world(&set);
    let layouts = [0, 1].map(|image| set.images()[image].classes().layout());
    assert_eq!(
        layouts,
        [VmtLayout::Delphi2To2007, VmtLayout::Delphi2009OrLater]
    );
    let base = find(&world, 1, base);
    assert_eq!(world.parent(base), Some(far(find(&world, 0, object))));
    assert_eq!(world.parent(find(&world, 1, leaf)), Some(near(base)));
}

/// Any budget gives the whole world or the quota that refused it.
#[test]
fn a_smaller_budget_refuses_and_never_changes_the_parents() {
    let mut lib = Package::new("lib.bpl");
    let thing = class(&mut lib, "TObject", 0);
    lib.export("@Lib@TThing@", thing.vmt);
    let mut app = Package::new("app.bpl");
    let slot = app.import("lib.bpl", "@Lib@TThing@");
    let mine = class(&mut app, "TMine", slot);
    let outside = app.import("none.bpl", "@None@TThing@");
    class(&mut app, "TOut", outside);
    let files = [app.build(), lib.build()];
    let views = views(&files);
    let set = set(&views);
    let answer = |budget: &mut Budget| -> Result<_, Error> {
        let world = ClassWorld::build(&set, budget)?;
        let mine = world.find(at(0, mine.vmt), budget)?.unwrap();
        Ok((world.parent(mine).is_some(), world.external().len()))
    };
    let mut whole = Budget::default();
    assert_eq!(answer(&mut whole).unwrap(), (true, 1));
    let used = whole.used();
    // The bytes of the images take most of the work, so not every value.
    for work in (0..used.work).step_by(7) {
        let limits = Limits {
            work,
            ..Limits::default()
        };
        let refused = answer(&mut Budget::new(limits));
        assert!(matches!(refused, Err(Error::Limit("work"))));
    }
    for memory_bytes in 0..used.memory_bytes {
        let limits = Limits {
            memory_bytes,
            ..Limits::default()
        };
        let refused = answer(&mut Budget::new(limits));
        assert!(matches!(refused, Err(Error::Limit("memory"))));
    }
}

#[test]
fn a_set_without_classes_has_an_empty_world() {
    let files = [Package::new("app.bpl").build()];
    let views = views(&files);
    assert_eq!(world(&set(&views)).classes().len(), 0);
    let none = ImageSet::build(&[], &mut Budget::default()).unwrap();
    assert_eq!(world(&none).classes().len(), 0);
}
