//! The lists of the classes below another and the reasons why they may lack
//! some.

#![forbid(unsafe_code)]

use bpl_xref::classes::{ClassId, ClassLink, ClassWorld, OpenCause, OpenSet};
use bpl_xref::images::{ImageSet, ImageVa};
use bpl_xref::program::{ProgramSet, Supposing, Supposition};
use bpl_xref::{Budget, Error, Limits, PeView, TableState, Va};

#[path = "support/class_images.rs"]
mod class_images;

use class_images::{BASE, Class, PARENT, Package, SECTION, SECTIONS, Vmt, put32};

const GIVEN: ProgramSet = ProgramSet::of(Supposition::GivenModules);
const EXPORTED: OpenSet = OpenSet::CLOSED.with(OpenCause::Exported);
const INVALID: OpenSet = OpenSet::CLOSED.with(OpenCause::InvalidLine);
const UNSEEN: OpenSet = OpenSet::CLOSED.with(OpenCause::UnseenClasses);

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

/// An answer that the files prove by themselves, and one that supposes the
/// images given.
fn proven<T>(fact: T) -> Supposing<T> {
    Supposing {
        fact,
        program: ProgramSet::EMPTY,
    }
}

fn given<T>(fact: T) -> Supposing<T> {
    Supposing {
        fact,
        program: GIVEN,
    }
}

fn open(world: &ClassWorld<'_, '_>, class: ClassId) -> OpenSet {
    world.descendants(class).open
}

#[test]
fn two_classes_of_one_name_have_their_own_lists() {
    let mut app = Package::new("");
    let object = class(&mut app, "TObject", 0);
    let shape = class(&mut app, "TShape", object.cell);
    let sound = class(&mut app, "TSound", object.cell);
    let item_of_shape = class(&mut app, "TItem", shape.cell);
    let item_of_sound = class(&mut app, "TItem", sound.cell);
    let square = class(&mut app, "TSquare", item_of_shape.cell);
    let note = class(&mut app, "TNote", item_of_sound.cell);
    let files = [app.build()];
    let views = views(&files);
    let set = set(&views);
    let world = world(&set);
    let id = |class| find(&world, 0, class);
    let lists = [
        (shape, vec![shape, item_of_shape, square]),
        (sound, vec![sound, item_of_sound, note]),
        (item_of_shape, vec![item_of_shape, square]),
        (note, vec![note]),
        // Each class comes before the ones below it.
        (
            object,
            vec![
                object,
                shape,
                item_of_shape,
                square,
                sound,
                item_of_sound,
                note,
            ],
        ),
    ];
    for (base, below) in lists {
        let list = world.descendants(id(base));
        let below: Vec<_> = below.into_iter().map(id).collect();
        assert_eq!(list.classes, below);
        // Nothing is exported and every line ends at a root of the image.
        assert_eq!(
            (list.program, list.open),
            (ProgramSet::EMPTY, OpenSet::CLOSED)
        );
        for class in world.classes() {
            assert_eq!(
                world.descends(class, id(base)),
                Some(proven(below.contains(&class)))
            );
        }
    }
    assert_eq!(world.top(id(note)), proven(id(object)));
}

/// `core.bpl` has the root, `lib.bpl` a class below it with an unexported
/// one below, and `app.bpl` one more below that of `lib.bpl` and one alone.
fn three_packages() -> ([Vec<u8>; 3], [Vmt; 5]) {
    let mut core = Package::new("core.bpl");
    let object = class(&mut core, "TObject", 0);
    core.export("@Core@TObject@", object.vmt);
    let mut lib = Package::new("lib.bpl");
    let slot = lib.import("core.bpl", "@Core@TObject@");
    let thing = class(&mut lib, "TThing", slot);
    let hidden = class(&mut lib, "THidden", thing.cell);
    lib.export("@Lib@TThing@", thing.vmt);
    let mut app = Package::new("app.bpl");
    let slot = app.import("lib.bpl", "@Lib@TThing@");
    let mine = class(&mut app, "TMine", slot);
    let alone = class(&mut app, "TObject", 0);
    (
        [core.build(), lib.build(), app.build()],
        [object, thing, hidden, mine, alone],
    )
}

/// Only `TObject` has no parent, so a zero in the field of any other class
/// hides what it descends from.
#[test]
fn a_class_without_a_parent_that_is_not_tobject_opens_every_list() {
    for (name, root) in [("TObject", true), ("TObjects", false), ("tobject", false)] {
        let mut app = Package::new("");
        let object = class(&mut app, "TObject", 0);
        let leaf = class(&mut app, "TLeaf", object.cell);
        let other = class(&mut app, name, 0);
        let files = [app.build()];
        let views = views(&files);
        let set = set(&views);
        let world = world(&set);
        let [object, leaf, other] = [object, leaf, other].map(|class| find(&world, 0, class));
        let (link, bound, descends) = if root {
            (None, OpenSet::CLOSED, Some(proven(false)))
        } else {
            let link = Some(ClassLink::Invalid(ProgramSet::EMPTY));
            (link, INVALID, None)
        };
        assert_eq!(world.parent(other), link, "{name}");
        assert_eq!(world.descends(other, object), descends, "{name}");
        for class in [object, leaf] {
            assert_eq!(open(&world, class), bound, "{name}");
        }
    }
}

/// An answer supposes the images given when the way from one class to the
/// other goes through an import, and only then.
#[test]
fn an_answer_supposes_only_the_imports_on_its_way() {
    let (files, [object, thing, hidden, mine, alone]) = three_packages();
    let views = views(&files);
    let set = set(&views);
    let world = world(&set);
    let object = find(&world, 0, object);
    let [thing, hidden] = [thing, hidden].map(|class| find(&world, 1, class));
    let [mine, alone] = [mine, alone].map(|class| find(&world, 2, class));
    assert_eq!(world.descends(mine, object), Some(given(true)));
    assert_eq!(world.descends(mine, thing), Some(given(true)));
    assert_eq!(world.descends(mine, mine), Some(proven(true)));
    // The import above `TThing` is not on the way from the one below it.
    assert_eq!(world.descends(hidden, thing), Some(proven(true)));
    assert_eq!(world.descends(hidden, object), Some(given(true)));
    // A denial follows the whole line of the first class.
    assert_eq!(world.descends(hidden, mine), Some(given(false)));
    assert_eq!(world.descends(mine, alone), Some(given(false)));
    assert_eq!(world.descends(alone, mine), Some(proven(false)));
    assert_eq!(world.descends(object, thing), Some(proven(false)));
    for (class, top) in [
        (object, proven(object)),
        (thing, given(object)),
        (hidden, given(object)),
        (mine, given(object)),
        (alone, proven(alone)),
    ] {
        assert_eq!(world.top(class), top);
    }

    let list = world.descendants(object);
    assert_eq!(list.classes, [object, thing, hidden, mine]);
    assert_eq!((list.program, list.open), (GIVEN, EXPORTED));
    let list = world.descendants(thing);
    assert_eq!(list.classes, [thing, hidden, mine]);
    assert_eq!((list.program, list.open), (GIVEN, EXPORTED));
    // No module can name a class that is not exported.
    for class in [hidden, mine, alone] {
        let list = world.descendants(class);
        assert_eq!(list.classes, [class]);
        assert_eq!(
            (list.program, list.open),
            (ProgramSet::EMPTY, OpenSet::CLOSED)
        );
    }
}

/// An import far below a class is said in its list too, and one above it is
/// not.
#[test]
fn the_list_of_each_class_says_the_imports_below_it() {
    let mut lib = Package::new("lib.bpl");
    let base = class(&mut lib, "TObject", 0);
    let middle = class(&mut lib, "TMiddle", base.cell);
    let side = class(&mut lib, "TSide", base.cell);
    lib.export("@Lib@TMiddle@", middle.vmt);
    let mut app = Package::new("app.bpl");
    let slot = app.import("lib.bpl", "@Lib@TMiddle@");
    let leaf = class(&mut app, "TLeaf", slot);
    let files = [lib.build(), app.build()];
    let views = views(&files);
    let set = set(&views);
    let world = world(&set);
    let list = |image, class| {
        let list = world.descendants(find(&world, image, class));
        (list.program, list.open)
    };
    assert_eq!(list(0, base), (GIVEN, EXPORTED));
    assert_eq!(list(0, middle), (GIVEN, EXPORTED));
    assert_eq!(list(0, side), (ProgramSet::EMPTY, OpenSet::CLOSED));
    assert_eq!(list(1, leaf), (ProgramSet::EMPTY, OpenSet::CLOSED));
}

#[test]
fn a_line_that_leaves_the_images_denies_nothing() {
    let (files, [_, thing, hidden, mine, alone]) = three_packages();
    // Without `core.bpl` the line of each class ends at `TThing`.
    let views = views(&files[1..]);
    let set = set(&views);
    let world = world(&set);
    let [thing, hidden] = [thing, hidden].map(|class| find(&world, 0, class));
    let [mine, alone] = [mine, alone].map(|class| find(&world, 1, class));
    assert!(matches!(world.parent(thing), Some(ClassLink::External(_))));
    assert_eq!(world.top(hidden), proven(thing));
    assert_eq!(world.top(mine), given(thing));
    assert_eq!(world.descends(hidden, thing), Some(proven(true)));
    assert_eq!(world.descends(mine, thing), Some(given(true)));
    // `TThing` may descend from any class through `core.bpl`.
    assert_eq!(world.descends(thing, hidden), None);
    assert_eq!(world.descends(hidden, mine), None);
    assert_eq!(world.descends(thing, alone), None);
    // The line of `TAlone` is whole.
    assert_eq!(world.descends(alone, thing), Some(proven(false)));
    // Through an import it can only be below an exported class.
    assert_eq!(open(&world, thing), EXPORTED);
    assert_eq!(open(&world, alone), OpenSet::CLOSED);
}

#[test]
fn a_line_without_a_valid_end_opens_every_list() {
    let mut app = Package::new("");
    let alone = class(&mut app, "TObject", 0);
    let ring: Vec<_> = (0..3)
        .map(|n| class(&mut app, &format!("TRing{n}"), 0))
        .collect();
    for n in 0..3 {
        app.patch(ring[n].cell + PARENT, ring[(n + 1) % 3].cell);
    }
    let hangs = class(&mut app, "THangs", ring[1].cell);
    let last = class(&mut app, "TLast", hangs.cell);
    let mut broken = Package::new("");
    let whole = class(&mut broken, "TObject", 0);
    class(&mut broken, "TBroken", BASE + 0x7fff_0000);
    let files = [app.build(), broken.build()];
    let views = views(&files);
    for view in &views {
        let set = ImageSet::build(&[view], &mut Budget::default()).unwrap();
        let world = world(&set);
        for class in world.classes() {
            assert_eq!(open(&world, class), INVALID);
        }
    }
    let set = ImageSet::build(&[&views[0]], &mut Budget::default()).unwrap();
    let world = world(&set);
    let id = |class| find(&world, 0, class);
    let list = |class| world.descendants(id(class)).classes;
    assert_eq!(list(ring[0]), [id(ring[0])]);
    assert_eq!(list(ring[1]), [ring[1], hangs, last].map(id));
    assert_eq!(world.top(id(last)), proven(id(ring[1])));
    assert_eq!(world.descends(id(last), id(alone)), None);
    assert_eq!(whole, alone);
}

/// Another module can name a class by any export of its structure or of a
/// cell with its VMT, and a damaged table may have lost the export.
#[test]
fn a_list_is_closed_only_when_no_module_can_add_to_it() {
    let opened = |edit: &dyn Fn(&mut Package, Vmt)| {
        let mut app = Package::new("app.bpl");
        let base = class(&mut app, "TObject", 0);
        let leaf = class(&mut app, "TLeaf", base.cell);
        edit(&mut app, leaf);
        let files = [app.build()];
        let views = views(&files);
        let set = set(&views);
        let world = world(&set);
        let [base, leaf] = [base, leaf].map(|class| open(&world, find(&world, 0, class)));
        // The export of a class opens the list of each one above it.
        assert_eq!(base, leaf);
        leaf
    };
    assert_eq!(opened(&|_, _| ()), OpenSet::CLOSED);
    assert_eq!(
        opened(&|app, leaf| app.export("@App@TLeaf@", leaf.vmt)),
        EXPORTED
    );
    assert_eq!(
        opened(&|app, leaf| app.export("@App@%TLeaf__1$i%@", leaf.vmt)),
        EXPORTED
    );
    assert_eq!(opened(&|app, leaf| app.export("Cell", leaf.cell)), EXPORTED);
    let inside = |app: &mut Package, leaf: Vmt| app.export("Inside", leaf.cell + 4);
    assert_eq!(opened(&inside), EXPORTED);
    let unnamed = |app: &mut Package, leaf: Vmt| {
        app.export_ordinal(leaf.vmt);
    };
    assert_eq!(opened(&unnamed), EXPORTED);
    let beside = |app: &mut Package, leaf: Vmt| {
        app.export("Before", leaf.cell - 1);
        app.export("After", leaf.vmt + 1);
    };
    assert_eq!(opened(&beside), OpenSet::CLOSED);
    let cell_with = |value: fn(Vmt) -> u32| {
        opened(&|app, leaf| {
            app.align();
            let cell = app.pointer(value(leaf));
            app.export("Other", cell);
        })
    };
    assert_eq!(cell_with(|leaf| leaf.vmt), EXPORTED);
    assert_eq!(cell_with(|leaf| leaf.vmt + 4), OpenSet::CLOSED);
    assert_eq!(cell_with(|leaf| leaf.cell), OpenSet::CLOSED);
    assert_eq!(
        opened(&|app, _| app.export("Broken", BASE + 0x7fff_0000)),
        EXPORTED
    );
    assert_eq!(opened(&|app, _| app.damaged_relocations = true), UNSEEN);
}

/// The export of a cell opens the list of a class of its own image.
#[test]
fn an_exported_cell_opens_no_list_of_another_image() {
    let files = [("a.bpl", true), ("b.bpl", false)].map(|(name, exports)| {
        let mut package = Package::new(name);
        let classes = [(); 2].map(|()| class(&mut package, "TObject", 0));
        if exports {
            package.align();
            let cell = package.pointer(classes[1].vmt);
            package.export("Cell", cell);
        }
        package.build()
    });
    for order in [[0, 1], [1, 0]] {
        let files = order.map(|at: usize| files[at].clone());
        let views = views(&files);
        let set = set(&views);
        let world = world(&set);
        for (at, class) in world.classes().enumerate() {
            let own = order[at / 2] == 0 && at % 2 == 1;
            let expected = if own { EXPORTED } else { OpenSet::CLOSED };
            assert_eq!(open(&world, class), expected);
        }
    }
}

/// A table that lost one export may have lost that of any class, though the
/// others are good.
#[test]
fn an_export_table_with_one_lost_export_opens_every_list() {
    let mut app = Package::new("app.bpl");
    let base = class(&mut app, "TObject", 0);
    class(&mut app, "TLeaf", base.cell);
    let code = app.method();
    app.export("Good", code);
    app.export("Broken", BASE + 0x7fff_0000);
    let files = [app.build()];
    let views = views(&files);
    let set = set(&views);
    let status = set.images()[0].exports().status();
    assert_eq!(status.state(), TableState::Partial);
    let world = world(&set);
    for class in world.classes() {
        assert_eq!(open(&world, class), EXPORTED);
    }
}

/// An exported class keeps the other reasons that open its list.
#[test]
fn a_list_says_every_reason_to_be_open() {
    let mut app = Package::new("app.bpl");
    let base = class(&mut app, "TObject", 0);
    let own = class(&mut app, "TObject", 0);
    class(&mut app, "TBroken", BASE + 0x7fff_0000);
    app.export("@App@TBase@", base.vmt);
    app.damaged_relocations = true;
    let files = [app.build()];
    let views = views(&files);
    let set = set(&views);
    let world = world(&set);
    let both = INVALID.with(OpenCause::UnseenClasses);
    assert_eq!(open(&world, find(&world, 0, own)), both);
    let all = both.with(OpenCause::Exported);
    assert_eq!(open(&world, find(&world, 0, base)), all);
}

/// The list of a class of `app` and the names of the classes of the world.
fn list_of(app: &Package, base: Vmt) -> (OpenSet, Vec<Vec<u8>>) {
    list_in(app.build(), base)
}

fn list_in(data: Vec<u8>, base: Vmt) -> (OpenSet, Vec<Vec<u8>>) {
    let files = [data];
    let views = views(&files);
    let set = set(&views);
    let world = world(&set);
    let list = world.descendants(find(&world, 0, base));
    assert_eq!(list.complete_under(GIVEN).is_some(), list.open.is_closed());
    let names = world.classes().map(|class| world.entry(class).name.clone());
    (list.open, names.collect())
}

/// A name of 255 bytes that ends in the middle of a character.
fn cut_name() -> Vec<u8> {
    let mut name = b"T".repeat(254);
    name.push(0xc3);
    name
}

/// The index takes only names in ASCII that are not empty. A class that it
/// leaves out opens every list when it is below one of the others.
#[test]
fn a_class_whose_name_is_refused_opens_the_lists() {
    let accented = "TA\u{e7}\u{e3}o".as_bytes();
    let cut = cut_name();
    for name in [accented, b"TA\xe7\xe3o", &cut, b"T Space", b"\x01", b""] {
        let mut app = Package::new("");
        let base = class(&mut app, "TObject", 0);
        let put = |app: &mut Package, parent| {
            app.class(Class {
                name,
                parent,
                ..Class::default()
            })
        };
        // One without a parent is below no class.
        put(&mut app, 0);
        let only = vec![b"TObject".to_vec()];
        assert_eq!(list_of(&app, base), (OpenSet::CLOSED, only.clone()));
        // One of another module is below none of these, which are not exported.
        let outside = app.import("none.bpl", "@None@TThing@");
        put(&mut app, outside);
        assert_eq!(list_of(&app, base), (OpenSet::CLOSED, only.clone()));
        // One whose parent is no class is not told from other data.
        put(&mut app, BASE + 0x7fff_0000);
        let code = app.method();
        app.align();
        let cell = app.pointer(code);
        put(&mut app, cell);
        assert_eq!(list_of(&app, base), (OpenSet::CLOSED, only.clone()));
        put(&mut app, base.cell);
        assert_eq!(list_of(&app, base), (UNSEEN, only));
    }
}

#[test]
fn a_class_below_one_that_was_not_found_opens_the_lists() {
    let mut app = Package::new("");
    let base = class(&mut app, "TObject", 0);
    let accented = app.class(Class {
        name: "T\u{c9}".as_bytes(),
        parent: 0,
        ..Class::default()
    });
    class(&mut app, "TBelow", accented.cell);
    let (open, names) = list_of(&app, base);
    assert_eq!((open, names.len()), (INVALID, 2));
}

/// The index takes one layout for the whole image.
#[test]
fn a_class_of_the_other_layout_opens_the_lists() {
    let mut app = Package::new("");
    let base = class(&mut app, "TObject", 0);
    class(&mut app, "TObject", 0);
    app.class(Class {
        name: b"TModern",
        parent: base.cell,
        modern: true,
        ..Class::default()
    });
    let (open, names) = list_of(&app, base);
    assert_eq!((open, names.len()), (UNSEEN, 2));
}

/// Without relocations the index looks only at aligned dwords.
#[test]
fn a_class_out_of_alignment_opens_the_lists_of_a_fixed_image() {
    for shift in 0..4 {
        let mut app = Package::new("");
        let base = class(&mut app, "TObject", 0);
        app.class(Class {
            name: b"TBelow",
            parent: base.cell,
            shift,
            ..Class::default()
        });
        let (open, names) = list_of(&app, base);
        assert_eq!((open, names.len()), (OpenSet::CLOSED, 2));
        app.fixed = true;
        let (open, names) = list_of(&app, base);
        let seen = if shift == 0 {
            (OpenSet::CLOSED, 2)
        } else {
            (UNSEEN, 1)
        };
        assert_eq!((open, names.len()), seen, "{shift}");
    }
}

/// The relocation table can be whole without the first cell of a class,
/// which an image at its own base does not need.
#[test]
fn a_class_without_a_relocation_opens_the_lists() {
    let mut app = Package::new("");
    let base = class(&mut app, "TObject", 0);
    let below = class(&mut app, "TBelow", base.cell);
    assert_eq!(list_of(&app, base).0, OpenSet::CLOSED);
    app.leave_unrelocated(below.cell);
    let (open, names) = list_of(&app, base);
    assert_eq!((open, names.len()), (UNSEEN, 1));
}

/// The bytes that a file lost could have any class.
#[test]
fn a_file_without_bytes_that_a_section_declares_opens_the_lists() {
    for fixed in [false, true] {
        let mut app = Package::new("");
        let base = class(&mut app, "TObject", 0);
        app.fixed = fixed;
        app.more_sections = 1;
        let whole = app.build();
        // One byte, and every byte of the last section.
        for lost in [1, 4] {
            let cut = whole[..whole.len() - lost].to_vec();
            assert_eq!(list_in(cut, base).0, UNSEEN);
        }
        assert_eq!(list_in(whole, base).0, OpenSet::CLOSED);
    }
}

/// The loader maps the whole last page of a section, whatever its virtual
/// size.
#[test]
fn a_class_after_the_virtual_size_of_its_section_opens_the_lists() {
    let mut app = Package::new("");
    let base = class(&mut app, "TObject", 0);
    app.align();
    let end = app.here();
    class(&mut app, "TBelow", base.cell);
    app.fixed = true;
    let mut data = app.build();
    assert_eq!(list_in(data.clone(), base).0, OpenSet::CLOSED);
    put32(&mut data, SECTIONS + 8, end - BASE - 0x1000);
    let (open, names) = list_in(data, base);
    assert_eq!((open, names.len()), (UNSEEN, 1));
}

/// Two sections side by side can have a class between them, and the last
/// byte of the first one can be the length of its name.
#[test]
fn a_class_between_two_sections_opens_the_lists() {
    // Bytes of the class in the first section, from the length of its name.
    // The name takes eight bytes and the field for the parent is the 11th.
    for before in [1, 8 + 4, 8 + 4 * 9, 8 + 4 * 10] {
        let mut app = Package::new("");
        let base = class(&mut app, "TObject", 0);
        app.put(&vec![0; (BASE + 0x2000 - before - app.here()) as usize]);
        app.class(Class {
            name: b"TBelow_",
            parent: base.cell,
            // The name first.
            endless: true,
            ..Class::default()
        });
        app.more_sections = 1;
        let mut data = app.build();
        assert_eq!(list_in(data.clone(), base).0, OpenSet::CLOSED);
        let field =
            |data: &[u8], at: usize| u32::from_le_bytes(data[at..at + 4].try_into().unwrap());
        // The last section takes what the first one has after a page.
        let last = SECTIONS + 2 * SECTION;
        let rest = field(&data, SECTIONS + 16) - 0x1000;
        let raw = field(&data, SECTIONS + 20) + 0x1000;
        for (at, value) in [
            (SECTIONS + 8, 0x1000),
            (SECTIONS + 16, 0x1000),
            (last + 8, rest),
            (last + 12, 0x2000),
            (last + 16, rest),
            (last + 20, raw),
        ] {
            put32(&mut data, at, value);
        }
        let (open, names) = list_in(data, base);
        assert_eq!((open, names.len()), (UNSEEN, 1), "{before}");
    }
}

/// The headers are mapped too.
#[test]
fn a_class_in_the_headers_opens_the_lists() {
    const CELL: u32 = 0x800;
    let mut app = Package::new("");
    let base = class(&mut app, "TObject", 0);
    for fixed in [false, true] {
        app.fixed = fixed;
        let mut data = app.build();
        // The first cell, the field for the name and the one for the parent.
        for (at, value) in [
            (CELL, BASE + CELL + 0x4c),
            (CELL + 0x20, BASE + CELL + 0x60),
            (CELL + PARENT, base.cell),
        ] {
            put32(&mut data, at as usize, value);
        }
        let (open, names) = list_in(data, base);
        assert_eq!((open, names.len()), (UNSEEN, 1));
    }
}

/// What lacks a part of a class is not taken for one.
#[test]
fn data_without_the_shape_of_a_class_opens_nothing() {
    let mut app = Package::new("");
    let base = class(&mut app, "TObject", 0);
    let odd = |app: &mut Package, name| {
        app.class(Class {
            name,
            parent: base.cell,
            ..Class::default()
        })
    };
    // A name out of the image and a first cell that points beside.
    let nameless = odd(&mut app, b"\xff");
    app.patch(nameless.cell + 32, BASE + 0x7fff_0000);
    let beside = odd(&mut app, b"\xff");
    app.patch(beside.cell, beside.vmt + 4);
    assert_eq!(list_of(&app, base).0, OpenSet::CLOSED);
    app.fixed = true;
    assert_eq!(list_of(&app, base).0, OpenSet::CLOSED);
}

/// A class that was not found in one image can be below those of another.
#[test]
fn a_class_not_found_opens_the_lists_of_the_other_images() {
    let mut lib = Package::new("lib.bpl");
    let base = class(&mut lib, "TObject", 0);
    let mut app = Package::new("app.bpl");
    let own = class(&mut app, "TObject", 0);
    app.class(Class {
        name: b"\xc9",
        parent: own.cell,
        ..Class::default()
    });
    let files = [lib.build(), app.build()];
    for order in [[0, 1], [1, 0]] {
        let files = order.map(|at: usize| files[at].clone());
        let views = views(&files);
        let set = set(&views);
        let world = world(&set);
        let base = find(&world, order[0], base);
        assert_eq!(open(&world, base), UNSEEN);
        assert_eq!(world.descendants(base).complete_under(GIVEN), None);
    }
}

/// An import can reach a class by a cell that has its VMT, though the class
/// itself is not exported. The list is open without that import too.
#[test]
fn a_class_with_an_imported_child_is_never_closed() {
    let mut lib = Package::new("lib.bpl");
    let base = class(&mut lib, "TObject", 0);
    lib.align();
    let cell = lib.pointer(base.vmt);
    lib.export("Cell", cell);
    let mut app = Package::new("app.bpl");
    let own = class(&mut app, "TObject", 0);
    app.import("lib.bpl", "Cell");
    app.import_again(own.cell + PARENT);
    let files = [lib.build(), app.build()];
    let views = views(&files);
    let set = set(&views);
    let world = world(&set);
    let [base, own] = [find(&world, 0, base), find(&world, 1, own)];
    let list = world.descendants(base);
    assert_eq!(list.classes, [base, own]);
    assert_eq!((list.program, list.open), (GIVEN, EXPORTED));
    let alone = ImageSet::build(&[&views[0]], &mut Budget::default()).unwrap();
    let alone = ClassWorld::build(&alone, &mut Budget::default()).unwrap();
    assert_eq!(open(&alone, base), EXPORTED);
}

/// The order of the images changes the numbers of the classes and the order
/// of a list, and nothing else.
#[test]
fn the_lists_do_not_depend_on_the_order_of_the_images() {
    let (files, _) = three_packages();
    let mut answers = Vec::new();
    for order in [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ] {
        let files = order.map(|at| files[at].clone());
        let views = views(&files);
        let set = set(&views);
        let world = world(&set);
        let name = |class: ClassId| {
            let place = world.vmt(class);
            (order[place.image], place.va)
        };
        let mut answer: Vec<_> = world
            .classes()
            .map(|class| {
                let list = world.descendants(class);
                let mut below: Vec<_> = list.classes.iter().map(|&class| name(class)).collect();
                below.sort_unstable();
                let top = world.top(class);
                let top = (name(top.fact), top.program);
                (name(class), top, below, list.program, list.open)
            })
            .collect();
        answer.sort_unstable_by_key(|answer| answer.0);
        answers.push(answer);
    }
    assert_eq!(answers[0].len(), 5);
    assert!(answers.iter().all(|answer| *answer == answers[0]));
}

/// Giving one more image adds classes to a list and takes reasons from it,
/// and what the files proved without that image stays.
#[test]
fn one_more_image_never_denies_what_was_proven() {
    let (files, _) = three_packages();
    let few = views(&files[1..]);
    let all = views(&files);
    let [few, all] = [set(&few), set(&all)];
    let [few, all] = [world(&few), world(&all)];
    // `lib.bpl` and `app.bpl` come one position later in the larger set.
    let same = |class: ClassId| {
        let place = few.vmt(class);
        let place = ImageVa {
            image: place.image + 1,
            va: place.va,
        };
        all.find(place, &mut Budget::default()).unwrap().unwrap()
    };
    for class in few.classes() {
        let [before, after] = [few.descendants(class), all.descendants(same(class))];
        let kept: Vec<_> = before.classes.iter().map(|&class| same(class)).collect();
        assert!(kept.iter().all(|class| after.classes.contains(class)));
        if before.open.is_closed() {
            assert_eq!((kept.as_slice(), after.open), (after.classes, before.open));
        }
        for base in few.classes() {
            if let Some(answer) = few.descends(class, base) {
                assert_eq!(all.descends(same(class), same(base)), Some(answer));
            }
        }
    }
}

/// The work of a world grows with its classes, for a line, for classes below
/// one and for a cycle.
#[test]
fn a_world_costs_a_step_for_each_class() {
    let used = |count: usize, parent: &dyn Fn(usize) -> Option<usize>| {
        let mut app = Package::new("");
        let classes: Vec<_> = (0..count)
            .map(|n| class(&mut app, &format!("T{n:05}"), 0))
            .collect();
        for n in 0..count {
            if let Some(parent) = parent(n) {
                app.patch(classes[n].cell + PARENT, classes[parent].cell);
            }
        }
        let files = [app.build()];
        let views = views(&files);
        let set = set(&views);
        let mut budget = Budget::default();
        let world = ClassWorld::build(&set, &mut budget).unwrap();
        assert_eq!(world.classes().len(), count);
        budget.used()
    };
    let line = |_: usize| |n: usize| n.checked_sub(1);
    let star = |_: usize| |n: usize| (n > 0).then_some(0);
    let ring = |count: usize| move |n: usize| Some((n + 1) % count);
    let [small, large] = [255, 4 * 255];
    for [small, large] in [
        [used(small, &line(small)), used(large, &line(large))],
        [used(small, &star(small)), used(large, &star(large))],
        [used(small, &ring(small)), used(large, &ring(large))],
    ] {
        // Four times the classes take four times the steps, and two more
        // comparisons in each search.
        assert!(large.work <= 5 * small.work, "{small:?} {large:?}");
        assert!(large.memory_bytes <= 5 * small.memory_bytes);
    }
}

/// Any budget gives the whole world or the quota that refused it.
#[test]
fn a_smaller_budget_refuses_and_never_changes_a_list() {
    let (files, [object, ..]) = three_packages();
    let views = views(&files);
    let set = set(&views);
    let answer = |budget: &mut Budget| -> Result<_, Error> {
        let world = ClassWorld::build(&set, budget)?;
        let object = world.find(at(0, object.vmt), budget)?.unwrap();
        Ok(world.descendants(object).classes.len())
    };
    let mut whole = Budget::default();
    assert_eq!(answer(&mut whole).unwrap(), 4);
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
fn the_reasons_of_a_list_are_a_set() {
    let both = EXPORTED.with(OpenCause::UnseenClasses);
    assert!(both.contains(OpenCause::Exported) && !both.contains(OpenCause::InvalidLine));
    assert!(!both.is_closed() && OpenSet::CLOSED.is_closed());
    let names: Vec<_> = both.iter().map(OpenCause::as_str).collect();
    assert_eq!(names, ["exported", "unseen-classes"]);
    assert_eq!(format!("{both:?}"), "{Exported, UnseenClasses}");
    assert_eq!(INVALID.iter().next().unwrap().as_str(), "invalid-line");
}
