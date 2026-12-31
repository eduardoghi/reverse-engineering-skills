//! The charges of the classes against counts made where the work is done.
//! Names are synthetic.

use super::*;
use crate::class_images::{BASE, Class, PARENT, Package, Vmt};
use crate::test_alloc;
use crate::{ClassIndex, ImportTable, PeView, Relocations};

fn parse(data: &[u8]) -> PeView<'_> {
    PeView::parse(data, &mut Budget::default()).unwrap()
}

/// Runs `query` with a new budget and returns the work it paid, the looks it
/// took and its answer.
fn counted<R>(query: impl FnOnce(&mut Budget) -> R) -> (u64, u64, R) {
    let mut budget = Budget::default();
    crate::LOOKED.set(0);
    let answer = query(&mut budget);
    (budget.used().work, crate::LOOKED.get(), answer)
}

/// The heap that `query` had at once, at most, and the memory it paid.
fn heap(query: impl FnOnce(&mut Budget)) -> (i64, i64) {
    let mut budget = Budget::default();
    test_alloc::start();
    query(&mut budget);
    let report = test_alloc::stop();
    (report.peak_real, budget.used().memory_bytes as i64)
}

fn class(package: &mut Package, name: &str, parent: u32) -> Vmt {
    package.class(Class {
        name: name.as_bytes(),
        parent,
        ..Class::default()
    })
}

fn va(at: u32) -> Va {
    Va(u64::from(at))
}

/// Bytes of the dword of a cell.
const DWORD: u64 = 4;

/// Finding a class, following a cell, reading a parent and looking for the
/// exports of a class each pay before they run for the looks of their searches and the bytes they read. Each
/// pair of packages has one table large enough that its search costs more
/// than the rest of the charge, so that every search is needed.
#[test]
fn each_question_about_a_class_pays_for_its_searches() {
    const MANY: usize = 2048;
    for large in ["slots", "sections", "classes", "exports"] {
        let many = |name| if large == name { MANY } else { 1 };
        let mut lib = Package::new("lib.bpl");
        let first = class(&mut lib, "TObject", 0);
        for n in 0..many("classes") {
            class(&mut lib, &format!("T{n:04}"), first.cell);
        }
        lib.export("TF", first.vmt);
        lib.export("None", first.vmt);
        for n in 0..many("exports") {
            lib.export(&format!("E{n:04}"), BASE + 0x1000 + n as u32);
        }
        let mut app = Package::new("app.bpl");
        app.more_sections = if large == "sections" { 64 } else { 0 };
        let slot = app.import("lib.bpl", "TF");
        for _ in 0..many("slots") {
            app.import("lib.bpl", "None");
        }
        let own = class(&mut app, "TOwn", slot);
        let below = class(&mut app, "TBelow", own.cell);
        let (app, lib) = (app.build(), lib.build());
        let views = [&app, &lib].map(|data| parse(data));
        let set = ImageSet::build(&views.each_ref(), &mut Budget::default()).unwrap();
        let world = ClassWorld::build(&set, &mut Budget::default()).unwrap();
        // The dwords that each one reads from the file.
        for (cell, dwords) in [(slot, 0), (own.cell, 1), (below.cell, 1), (BASE + 7, 1)] {
            let at = ImageVa {
                image: 0,
                va: va(cell),
            };
            let (paid, looked, _) = counted(|budget| world.follow(at, budget).unwrap());
            assert!(looked + dwords * DWORD <= paid, "{large}, {cell:#x}");
        }
        for (image, class, dwords) in [(0, own, 1), (0, below, 2), (1, first, 1)] {
            let vmt = ImageVa {
                image,
                va: va(class.vmt),
            };
            let (paid, looked, found) = counted(|budget| world.find(vmt, budget).unwrap());
            assert!(found.is_some() && looked <= paid, "{large}");
            let field = ImageVa {
                image,
                va: va(class.cell + PARENT),
            };
            let (paid, looked, _) = counted(|budget| world.follow_parent(field, budget).unwrap());
            assert!(looked + dwords * DWORD <= paid, "{large}");
            let vmt = va(class.vmt);
            let (paid, looked, _) =
                counted(|budget| world.is_exported(image, vmt, budget).unwrap());
            assert!(looked > 0 && looked <= paid, "{large}");
        }
    }
}

/// Each export pays for its section and for the class whose VMT it has.
#[test]
fn looking_for_the_exported_cells_pays_for_its_searches() {
    const EXPORTS: usize = 300;
    for (sections, count) in [(0, 1), (61, 1), (0, 1000), (61, 1000)] {
        let mut lib = Package::new("lib.bpl");
        lib.more_sections = sections;
        let last = (0..count).map(|n| class(&mut lib, &format!("T{n:04}"), 0));
        let last = last.last().unwrap();
        let cell = lib.pointer(last.vmt);
        for n in 0..EXPORTS {
            lib.export(&format!("E{n:04}"), cell);
        }
        let data = lib.build();
        let view = parse(&data);
        let set = ImageSet::build(&[&view], &mut Budget::default()).unwrap();
        let mut world = ClassWorld::build(&set, &mut Budget::default()).unwrap();
        let (paid, looked, ()) = counted(|budget| world.mark_exported_cells(0, budget).unwrap());
        let read = EXPORTS as u64 * DWORD;
        assert!(looked + read <= paid, "{looked} looks for {paid}");
        let exported = world.nodes.iter().filter(|node| node.exported).count();
        assert_eq!(exported, 1);
    }
}

/// Looking for the classes that were not found pays before it runs for its
/// searches and the bytes it reads, with and without relocations, and finds
/// those of either layout.
#[test]
fn looking_for_classes_not_found_pays_for_its_searches() {
    for (sections, fixed) in [(0, false), (64, false), (0, true), (64, true)] {
        for (seen, unseen) in [(0, 0), (1, 400), (400, 1), (400, 400)] {
            let mut app = Package::new("");
            app.more_sections = sections;
            app.fixed = fixed;
            for n in 0..seen {
                class(&mut app, &format!("T{n:04}"), 0);
            }
            for n in 0..unseen {
                app.class(Class {
                    name: b"\xff",
                    modern: n % 2 == 1,
                    ..Class::default()
                });
            }
            let app = app.build();
            let view = parse(&app);
            let set = ImageSet::build(&[&view], &mut Budget::default()).unwrap();
            let classes = set.images()[0].classes();
            assert_eq!(classes.classes().len(), seen);
            let mut visited = 0;
            let (paid, looked, ()) = counted(|budget| {
                let visit = |_: &mut Budget, _| {
                    visited += 1;
                    Ok(())
                };
                classes.visit_unseen(&view, budget, visit).unwrap()
            });
            assert_eq!(visited, unseen);
            // The field for the name and its length.
            let read = unseen as u64 * (4 + 1);
            assert!(looked + read <= paid, "{looked} looks for {paid}");
            if (seen, unseen) == (0, 0) {
                let bytes: usize = view.mapped_parts().map(|(_, bytes)| bytes.len()).sum();
                assert_eq!(paid, (view.mapped_parts().count() + bytes) as u64);
            }
        }
    }
}

/// The discovery of the classes pays for each search that it makes. In an
/// image with more sections every search costs more, and the charge grows by
/// exactly that for each search. The table of relocations is another matter,
/// and what it pays and looks at by itself is left out.
#[test]
fn the_discovery_of_the_classes_pays_for_its_searches() {
    const COUNT: u64 = 400;
    for fixed in [false, true] {
        for (name, found) in [("TShape", COUNT), ("\u{c9}", 0)] {
            let costs = [3u32, 67].map(|sections| {
                let mut app = Package::new("");
                app.more_sections = if fixed { sections - 1 } else { sections - 2 };
                app.fixed = fixed;
                // One entry, with the address of a method table.
                app.align();
                let interfaces = app.dword(1);
                app.put(&[7; 16]);
                app.pointer(interfaces);
                app.dword(0);
                app.dword(0);
                for _ in 0..COUNT {
                    app.class(Class {
                        name: name.as_bytes(),
                        interfaces,
                        ..Class::default()
                    });
                }
                let app = app.build();
                let view = parse(&app);
                assert_eq!(view.sections().len(), sections as usize);
                let (paid_by_table, table, _) = counted(|budget| {
                    Relocations::scan_highlow(&view, budget, |_, _| Ok(())).unwrap()
                });
                let (paid, looked, classes) =
                    counted(|budget| ClassIndex::discover(&view, budget).unwrap());
                let classes = classes.classes();
                assert_eq!(classes.len() as u64, found);
                assert!(classes.iter().all(|class| class.interfaces().len() == 1));
                // The structure, the field for the name, its length and the
                // name.
                let read = COUNT * (44 + 4 + 1 + 2);
                let (paid, looked) = (paid - paid_by_table, looked - table);
                assert!(looked + read <= paid, "{looked} looks for {paid}");
                // The searches of the classes and of the candidates, besides
                // the one for the section relocated or those of the scan,
                // which also pays for the dword in each section.
                let search = section_work(&view);
                let scan = if fixed {
                    u64::from(sections) * (search + 1)
                } else {
                    search
                };
                (paid, scan + (4 * COUNT + 11 * found) * search)
            });
            let [few, many] = costs;
            assert_eq!(many.0 - few.0, many.1 - few.1, "{fixed} {name}");
        }
    }
}

/// The addresses relocated in one part of an image pay one search together,
/// and each one that goes to another part pays its own.
#[test]
fn each_part_with_relocated_addresses_pays_a_search() {
    const PARTS: u64 = 64;
    let mut app = Package::new("");
    app.more_sections = PARTS as u32;
    app.pointer(BASE);
    // The work and the looks of the discovery without those of the table.
    let cost = |app: &Package| {
        let data = app.build();
        let view = parse(&data);
        let (paid_by_table, table, _) =
            counted(|budget| Relocations::scan_highlow(&view, budget, |_, _| Ok(())).unwrap());
        let (paid, looked, _) = counted(|budget| ClassIndex::discover(&view, budget).unwrap());
        (paid - paid_by_table, looked - table)
    };
    let one = cost(&app);
    let mut near = app.clone();
    for _ in 0..400 {
        near.pointer(BASE);
    }
    assert_eq!(cost(&near), (one.0 + 400 * DWORD, one.1));

    // The first address of a section is not in the one before, even when
    // no byte is between them.
    let mut full = app.clone();
    full.put(&[0; 0x1000 - DWORD as usize]);
    let before = cost(&full);
    full.relocate(BASE + 0x2000);
    let after = cost(&full);
    assert!(after.1 > before.1);
    assert!(after.1 - before.1 + DWORD <= after.0 - before.0);

    let data = app.build();
    let mut far = app.clone();
    for section in &parse(&data).sections()[2..] {
        far.relocate(BASE + section.rva.0);
    }
    let far = cost(&far);
    let (paid, looked) = (far.0 - one.0, far.1 - one.1);
    assert!(
        looked > PARTS && looked + PARTS * DWORD <= paid,
        "{looked} looks for {paid}"
    );
}

/// Classes in one image with the parent of each, by its position.
fn shape(count: usize, parent: impl Fn(usize) -> Option<usize>) -> Vec<u8> {
    let mut app = Package::new("");
    let classes: Vec<_> = (0..count)
        .map(|n| class(&mut app, &format!("T{n:04}"), 0))
        .collect();
    for n in 0..count {
        if let Some(parent) = parent(n) {
            app.patch(classes[n].cell + PARENT, classes[parent].cell);
        }
    }
    app.build()
}

const COUNT: usize = 500;

/// One cycle, one line and a tree of [`COUNT`] classes.
fn shapes() -> [Vec<u8>; 3] {
    [
        shape(COUNT, |n| Some((n + 1) % COUNT)),
        shape(COUNT, |n| n.checked_sub(1)),
        shape(COUNT, |n| (n > 0).then(|| (n - 1) / 3)),
    ]
}

/// Puts back in `world`, of one image, the links as they were read.
fn relink(world: &mut ClassWorld<'_, '_>) {
    let set = world.set;
    for (at, entry) in set.images()[0].classes().classes().iter().enumerate() {
        let id = ClassId(at as u32);
        let link = world.read_parent(0, id, entry, &mut Budget::default());
        let node = &mut world.nodes[at];
        node.link = link.unwrap().0;
        node.count = 1;
    }
    world.order = Vec::new();
}

/// A class without a parent pays for the comparison of its name too.
#[test]
fn a_class_without_a_parent_pays_for_its_name() {
    for name in ["TObject", "TOther"] {
        let mut app = Package::new("app.bpl");
        let class = class(&mut app, name, 0);
        let data = app.build();
        let view = parse(&data);
        let set = ImageSet::build(&[&view], &mut Budget::default()).unwrap();
        let mut world = ClassWorld::build(&set, &mut Budget::default()).unwrap();
        let entry = &set.images()[0].classes().classes()[0];
        let field = ImageVa {
            image: 0,
            va: va(class.cell + PARENT),
        };
        let (field, _, link) = counted(|budget| world.follow_parent(field, budget).unwrap());
        assert!(link.is_none());
        let (paid, ..) = counted(|budget| world.read_parent(0, ClassId(0), entry, budget).unwrap());
        assert_eq!(paid, field + ROOT.len() as u64);
    }
}

/// Cutting the cycles and ordering the classes pay for each step and for
/// their buffers.
#[test]
fn ordering_the_classes_pays_for_each_step() {
    let mut most = [0; 2];
    for data in shapes() {
        let view = parse(&data);
        let set = ImageSet::build(&[&view], &mut Budget::default()).unwrap();
        let mut world = ClassWorld::build(&set, &mut Budget::default()).unwrap();
        relink(&mut world);
        let (paid, looked, ()) = counted(|budget| world.cut_cycles(budget).unwrap());
        assert!(looked <= paid, "{looked} looks for {paid}");
        most[0] = most[0].max(looked);
        let (paid, looked, ()) = counted(|budget| world.arrange(budget).unwrap());
        assert!(looked <= paid, "{looked} looks for {paid}");
        most[1] = most[1].max(looked);
        relink(&mut world);
        let (peak, paid) = heap(|budget| world.cut_cycles(budget).unwrap());
        assert!(peak > 0 && peak <= paid, "{peak} bytes for {paid}");
        let (peak, paid) = heap(|budget| world.arrange(budget).unwrap());
        assert!(peak > 0 && peak <= paid, "{peak} bytes for {paid}");
    }
    // Both bounds are reached, so neither can be smaller.
    assert_eq!(most, [4, 4].map(|step| step * COUNT as u64));
}

/// A world pays for each image and each of its sections, even without
/// classes, besides the look for the classes that were not found.
#[test]
fn a_world_pays_for_each_of_its_images() {
    let files: Vec<_> = (0..8)
        .map(|n| Package::new(&format!("m{n}.bpl")).build())
        .collect();
    let views: Vec<_> = files.iter().map(|data| parse(data)).collect();
    assert!(views.iter().all(|view| !view.sections().is_empty()));
    for count in 0..=views.len() {
        let views: Vec<_> = views[..count].iter().collect();
        let set = ImageSet::build(&views, &mut Budget::default()).unwrap();
        let sections: usize = views.iter().map(|view| view.sections().len()).sum();
        let (looking, _, ()) = counted(|budget| {
            for tables in set.images() {
                let nothing = |_: &mut Budget, _| panic!("a class");
                let classes = tables.classes();
                classes
                    .visit_unseen(tables.view(), budget, nothing)
                    .unwrap();
            }
        });
        let (paid, _, classes) =
            counted(|budget| ClassWorld::build(&set, budget).unwrap().classes().len());
        assert_eq!((classes, paid), (0, (count + sections) as u64 + looking));
        let (peak, paid) = heap(|budget| {
            ClassWorld::build(&set, budget).unwrap();
        });
        assert!(
            (peak > 0) == (count > 0) && peak <= paid,
            "{peak} bytes for {paid}"
        );
    }
}

/// Every buffer of a world is charged before it exists.
#[test]
fn the_heap_of_a_world_is_charged() {
    let mut lib = Package::new("lib.bpl");
    let base = class(&mut lib, "TObject", 0);
    lib.export("TBase", base.vmt);
    let mut app = Package::new("app.bpl");
    let inside = app.import("lib.bpl", "TBase");
    let outside = app.import("none.bpl", "TOther");
    for n in 0..300 {
        let parent = if n % 3 == 0 { outside } else { inside };
        class(&mut app, &format!("T{n:04}"), parent);
    }
    let files = [app.build(), lib.build()];
    let views = files.each_ref().map(|data| parse(data));
    let set = ImageSet::build(&views.each_ref(), &mut Budget::default()).unwrap();
    let mut external = 0;
    let (peak, paid) = heap(|budget| {
        let world = ClassWorld::build(&set, budget).unwrap();
        external = world.external().len();
    });
    assert_eq!(external, 100);
    assert!(peak > 0 && peak <= paid, "{peak} bytes for {paid}");
    // Without a parent out of the image nothing else pays for the classes.
    let data = shape(1000, |n| n.checked_sub(1));
    let view = parse(&data);
    let set = ImageSet::build(&[&view], &mut Budget::default()).unwrap();
    let (peak, paid) = heap(|budget| {
        ClassWorld::build(&set, budget).unwrap();
    });
    assert!(peak > 0 && peak <= paid, "{peak} bytes for {paid}");
}

/// A line of any length pays for the table of the classes that it saw, so
/// the memory of one that ends soon is not above its charge.
#[test]
fn the_heap_of_a_line_of_classes_is_charged() {
    let data = shape(200, |n| n.checked_sub(1));
    let view = parse(&data);
    let set = ImageSet::build(&[&view], &mut Budget::default()).unwrap();
    let classes = set.images()[0].classes();
    let imports = ImportTable::parse(&view, &mut Budget::default()).unwrap();
    for (at, entry) in classes.classes().iter().enumerate() {
        let mut length = 0;
        let (peak, paid) = heap(|budget| {
            let line = classes.ancestry(&view, &imports, entry.vmt, budget);
            length = line.unwrap().chain.len();
        });
        assert_eq!(length, at + 1);
        assert!(
            peak > 0 && peak <= paid,
            "{length}: {peak} bytes for {paid}"
        );
    }
}
