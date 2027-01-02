//! The charges of the interface types and of the questions about them against
//! counts made where the work is done. Names are synthetic.

use super::*;
use crate::class_images::{Class, Interface as Held, Package};
use crate::images::ImageSet;
use crate::{PeView, test_alloc};

fn guid(number: u32) -> Guid {
    let mut guid = [7; 16];
    guid[..4].copy_from_slice(&number.to_le_bytes());
    guid
}

/// Runs `query` with a new budget and returns the work it paid, the looks it
/// took and its answer.
fn counted<R>(query: impl FnOnce(&mut Budget) -> R) -> (u64, u64, R) {
    let mut budget = Budget::default();
    crate::LOOKED.set(0);
    let answer = query(&mut budget);
    (budget.used().work, crate::LOOKED.get(), answer)
}

/// `count` interfaces, each below the one before in lines of `line`, with two
/// classes that hold the first one. `kinds` is how many GUIDs they share.
fn package(count: u32, line: u32, kinds: u32, sections: u32) -> Vec<u8> {
    let mut app = Package::new("app.bpl");
    app.more_sections = sections;
    let mut parent = 0;
    let mut first = None;
    for number in 0..count {
        if number % line == 0 {
            parent = 0;
        }
        let kind = app.interface_type("I", parent, guid(number % kinds));
        first.get_or_insert(kind);
        parent = kind.cell;
    }
    let method = app.method();
    let methods = app.table(&[method]);
    let interfaces = app.interfaces(&[Held {
        guid: guid(0),
        methods,
        kind: first.map_or(0, |kind| kind.cell),
        ..Held::default()
    }]);
    for name in [&b"TFirst"[..], b"TLast"] {
        app.class(Class {
            name,
            interfaces,
            ..Class::default()
        });
    }
    app.build()
}

/// Builds the classes and the interfaces of `data` and runs `check` on them.
fn with_world(data: &[u8], check: impl FnOnce(&ClassWorld<'_, '_>, &InterfaceWorld<'_>)) {
    let view = PeView::parse(data, &mut Budget::default()).unwrap();
    let set = ImageSet::build(&[&view], &mut Budget::default()).unwrap();
    let classes = ClassWorld::build(&set, &mut Budget::default()).unwrap();
    let world = InterfaceWorld::build(&classes, &mut Budget::default()).unwrap();
    check(&classes, &world);
}

/// Every look of the build is paid, those of the sections too, and so is
/// every buffer.
#[test]
fn the_interfaces_of_a_set_pay_for_their_searches_and_buffers() {
    for (count, line, kinds, sections) in [
        (3, 1, 3, 90),
        (400, 400, 400, 0),
        (400, 1, 1, 90),
        (0, 1, 1, 90),
    ] {
        let data = package(count, line, kinds, sections);
        with_world(&data, |classes, _| {
            let (paid, looked, world) =
                counted(|budget| InterfaceWorld::build(classes, budget).unwrap());
            assert_eq!(world.types().len(), count as usize);
            assert_eq!(world.entries().len(), 2);
            assert!(looked <= paid, "{looked} looks for {paid}");
            drop(world);
            let mut budget = Budget::default();
            test_alloc::start();
            let world = InterfaceWorld::build(classes, &mut budget).unwrap();
            let report = test_alloc::stop();
            drop(world);
            let paid = budget.used().memory_bytes as i64;
            assert!(report.peak_real <= paid, "{} for {paid}", report.peak_real);
        });
    }
}

/// The types are found by a look at every byte of the image and pay for the
/// bytes that each one has, those of the name once for each check.
#[test]
fn the_types_pay_for_every_byte_that_they_read() {
    const NAME: &str = "IInterfaceWithANameLongerThanTheRestOfItsTypeInfo";
    let mut works = Vec::new();
    for count in [3, 67] {
        let mut app = Package::new("app.bpl");
        for _ in 0..count {
            app.interface_type(NAME, 0, guid(0));
        }
        let data = app.build();
        let view = PeView::parse(&data, &mut Budget::default()).unwrap();
        let mut found = 0;
        let (paid, looked, ()) = counted(|budget| {
            interface_types(&view, budget, |_, _| {
                found += 1;
                Ok(())
            })
            .unwrap();
        });
        assert_eq!(found, count);
        let mapped: usize = view.mapped_parts().map(|(_, bytes)| bytes.len()).sum();
        let parts = 1 + view.sections().len();
        // The kind, the length, the name twice and the GUID.
        let each = 2 + 2 * NAME.len() + 16;
        assert_eq!(paid, (parts + mapped + count * each) as u64);
        assert!(looked > 0 && looked <= mapped as u64);
        works.push(paid);
    }
    assert!(works[0] < works[1]);
}

/// Reading a table pays for the section of each address and for every byte.
#[test]
fn a_table_pays_for_its_sections_and_its_entries() {
    for (count, sections) in [(1, 0), (63, 0), (1, 64), (63, 64)] {
        let mut app = Package::new("app.bpl");
        app.more_sections = sections;
        let kind = app.interface_type("I", 0, guid(0)).cell;
        let methods = app.method();
        let held = Held {
            guid: guid(0),
            methods,
            kind,
            ..Held::default()
        };
        let interfaces = app.interfaces(&vec![held; count]);
        app.class(Class {
            name: b"TObject",
            interfaces,
            ..Class::default()
        });
        with_world(&app.build(), |classes, _| {
            let tables = &classes.set().images()[0];
            let vmt = classes.vmt(classes.classes().next().unwrap()).va;
            let (paid, looked, cells) = counted(|budget| {
                let table = interface_table(tables.view(), tables.classes(), vmt, budget);
                let table = table.unwrap().unwrap();
                table.entries().map(|(_, cell)| cell).collect::<Vec<_>>()
            });
            assert_eq!(cells, vec![kind; count]);
            // The field of the class, the count, the entries and the cells.
            let bytes = (4 + 4 + count * (28 + 4)) as u64;
            let spare = paid - bytes - looked;
            assert!(
                spare <= 4 * 2,
                "{looked} looks and {bytes} bytes for {paid}"
            );
            let table =
                interface_table(tables.view(), tables.classes(), vmt, &mut Budget::default());
            let table = table.unwrap().unwrap();
            for (at, found) in [(interfaces, true), (methods, true), (1, false)] {
                let at = Va(u64::from(at));
                let (paid, looked, own) = counted(|budget| table.has_structure(at, budget));
                assert_eq!(own.unwrap(), found);
                assert_eq!(paid, 1 + count as u64);
                assert!(looked <= paid && (found || looked == count as u64));
            }
        });
    }
}

/// A comparison pays for each step of each line, and the one of an entry for
/// each type that has its GUID.
#[test]
fn a_question_about_an_interface_pays_for_each_type_it_looks_at() {
    const COUNT: u32 = 320;
    for (line, steps) in [(1, 1), (32, 16), (64, 32)] {
        let data = package(COUNT, line, COUNT, 0);
        with_world(&data, |_, world| {
            let absent = InterfaceKey::Guid(guid(COUNT));
            let mut budget = Budget::default();
            test_alloc::start();
            world.compare(absent, &mut Vec::new(), &mut budget).unwrap();
            let peak = test_alloc::stop().peak_real;
            assert!(peak <= budget.used().memory_bytes as i64, "{peak} bytes");
            let mut standings = Vec::new();
            let (paid, looked, ()) =
                counted(|budget| world.compare(absent, &mut standings, budget).unwrap());
            // Each line of n types takes 1 + 2 + ... + n steps.
            let count = u64::from(COUNT);
            assert_eq!(looked, count * steps + if line > 1 { count / 2 } else { 0 });
            assert_eq!(paid, count + looked);
            assert!(standings.iter().all(|&standing| standing == Standing::No));
        });
    }
    // Every type that has the GUID of the entry is looked at.
    let data = package(COUNT, 1, 1, 0);
    with_world(&data, |_, world| {
        let absent = InterfaceKey::Guid(guid(1));
        let mut standings = Vec::new();
        world
            .compare(absent, &mut standings, &mut Budget::default())
            .unwrap();
        let entry = &world.entries()[0];
        let (paid, looked, standing) =
            counted(|budget| world.standing(entry, absent, &standings, budget).unwrap());
        assert_eq!(standing, Standing::No);
        assert!(looked > u64::from(COUNT) && looked <= paid);
        assert_eq!(paid, u64::from(COUNT) + 2 + search_work(COUNT as usize));
    });
}

#[test]
fn a_type_is_found_at_the_price_of_a_search() {
    with_world(&package(400, 1, 400, 0), |_, world| {
        for kind in [InterfaceId(0), InterfaceId(399)] {
            let info = world.info(kind);
            let (paid, looked, found) = counted(|budget| world.find(info, budget).unwrap());
            assert_eq!(found, Some(kind));
            assert!(looked > 0 && looked <= paid, "{looked} looks for {paid}");
        }
    });
}

/// A line longer than any real one is not followed to its end.
#[test]
fn a_line_is_followed_up_to_a_bound() {
    let data = package(MAX_LINE as u32 + 1, u32::MAX, u32::MAX, 0);
    with_world(&data, |_, world| {
        let mut standings = Vec::new();
        let first = InterfaceKey::Type(InterfaceId(0));
        world
            .compare(first, &mut standings, &mut Budget::default())
            .unwrap();
        let (last, others) = standings.split_last().unwrap();
        assert_eq!(*last, Standing::Unknown);
        let yes = Standing::Yes(ProgramSet::EMPTY);
        assert!(others.iter().all(|&standing| standing == yes));
    });
}

/// The types are sorted once, which pays for the bytes of the names and the
/// units at each comparison, and a question pays for a search. Two types of one
/// name are one only by the GUID.
#[test]
fn a_name_is_found_by_types_that_are_sorted_once() {
    const NAME: &str = "IInterfaceWithANameLongerThanItsNumber";
    const UNIT: &[u8] = b"Unit.With.Dots";
    for count in [1, 40, 700] {
        let mut app = Package::new("app.bpl");
        for number in 0..count {
            // Out of order, each one twice.
            let name = format!("{NAME}{:04}", number * 7919 % count);
            for copy in 0..2 {
                app.interface_type(&name, 0, guid(number + 9 * (number % 2) * copy));
                app.put(&[UNIT.len() as u8]);
                app.put(UNIT);
            }
        }
        let data = app.build();
        let bytes = (NAME.len() + 4 + UNIT.len()) as u64;
        with_world(&data, |classes, _| {
            let interfaces = Interfaces::default();
            interfaces.get(classes, &mut Budget::default()).unwrap();
            let ask = |name: &str, unit: &[u8]| {
                counted(|budget| {
                    let name = (unit, name.as_bytes());
                    interfaces.named(classes, name, budget).unwrap()
                })
            };
            let mut budget = Budget::default();
            test_alloc::start();
            let unknown = (&b"Unit"[..], &b"I"[..]);
            let found = interfaces.named(classes, unknown, &mut budget).unwrap();
            let peak = test_alloc::stop().peak_real;
            assert_eq!(found, Named::None);
            assert!(peak <= budget.used().memory_bytes as i64);
            let again = Interfaces::default();
            again.get(classes, &mut Budget::default()).unwrap();
            let types = u64::from(2 * count);
            let ask_unknown = || counted(|budget| again.named(classes, unknown, budget));
            let (first, second) = (ask_unknown(), ask_unknown());
            // What only the first question does, with every name as long as the
            // others.
            let (paid, looked) = (first.0 - second.0, first.1 - second.1);
            let view = classes.set().images()[0].view();
            let world = again.read().unwrap();
            let kind = &world.types[0];
            let (_, sections, unit) = counted(|_| kind.unit(view));
            assert_eq!(unit, Some(UNIT));
            // The sort looks once more at each pair than the one that compares
            // the neighbours.
            let pairs = types - 1;
            let sorted = (looked - types * sections - pairs) / 2;
            let compared = sorted + pairs;
            assert_eq!(paid, types * section_work(view) + compared * (1 + bytes));
            assert!(compared <= types * (u64::from(types.ilog2()) + 2));
            for number in [0, count / 2, count - 1] {
                let name = format!("{NAME}{:04}", number * 7919 % count);
                let (paid, looked, found) = ask(&name, b"UNIT@with@Dots");
                let search = search_work(count as usize);
                assert_eq!(paid, search * (1 + bytes));
                assert!(looked <= search, "{looked}");
                match found {
                    Named::One(one) if number % 2 == 0 => {
                        assert_eq!(one.index() as u32, 2 * number);
                    }
                    Named::Several if number % 2 == 1 => {}
                    found => panic!("{number} of {count} is {found:?}"),
                }
                assert_eq!(ask(&name, b"Unit@With@Dot").2, Named::None);
                assert_eq!(ask(&name[1..], b"Unit@With@Dots").2, Named::None);
            }
        });
    }
}
