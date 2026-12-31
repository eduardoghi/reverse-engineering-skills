//! The charges of the described methods against counts made where the work is
//! done. Names are synthetic.

use super::*;
use crate::class_images::{BASE, Class, Method, Package};
use crate::images::ImageSet;
use crate::test_alloc;

fn counted<R>(query: impl FnOnce(&mut Budget) -> R) -> (u64, u64, R) {
    let mut budget = Budget::default();
    crate::LOOKED.set(0);
    let answer = query(&mut budget);
    (budget.used().work, crate::LOOKED.get(), answer)
}

fn with_classes<R>(file: &[u8], check: impl FnOnce(&ClassWorld<'_, '_>) -> R) -> R {
    let view = PeView::parse(file, &mut Budget::default()).unwrap();
    let set = ImageSet::build(&[&view], &mut Budget::default()).unwrap();
    check(&ClassWorld::build(&set, &mut Budget::default()).unwrap())
}

/// One class with `count` published methods and as many records, after which
/// the counts are `counts`.
fn package(count: usize, sections: u32, counts: Option<[u16; 2]>) -> Vec<u8> {
    let mut app = Package::new("app.bpl");
    app.more_sections = sections;
    let code = app.method();
    let described = vec![
        Method {
            name: "Run",
            code,
            flags: 2,
            signature: Some((0, 0, &[(0, 0, 0, "Self")])),
            ..Method::default()
        };
        count
    ];
    let table = app.method_table(&vec![(code, "Run"); count], &described);
    if let Some([published, records]) = counts {
        app.overwrite(table, &published.to_le_bytes());
        app.overwrite(table + 2 + 10 * count as u32, &records.to_le_bytes());
    }
    app.class(Class {
        name: b"TObject",
        modern: true,
        method_table: table,
        ..Class::default()
    });
    app.build()
}

/// The records of a class pay the same for each published method and for each
/// record.
#[test]
fn a_table_pays_for_each_of_its_methods() {
    let mut works = Vec::new();
    for count in [100, 200, 400] {
        let work = with_classes(&package(count, 0, None), |classes| {
            let tables = &classes.set().images()[0];
            let vmt = classes.vmt(classes.classes().next().unwrap()).va;
            let mut records = 0;
            let (paid, looked, whole) = counted(|budget| {
                visit_records(tables.view(), tables.classes(), vmt, budget, |_, _| {
                    records += 1;
                    Ok(())
                })
            });
            assert!(whole.unwrap() && records == count);
            assert!((2 * count as u64..=paid).contains(&looked));
            // The world pays for the same and for its sort.
            let (built, ..) = counted(|budget| MethodWorld::build(classes, budget).unwrap());
            let (sort, ..) = counted(|budget| budget.sort(count).unwrap());
            assert_eq!(built, paid + sort);
            paid
        });
        works.push(work);
    }
    let each = 4 * section_work_of(0) + (RECORD + HEADER) as u64 + 3;
    assert_eq!(works[1] - works[0], 100 * each);
    assert_eq!(works[2] - works[1], 200 * each);
}

fn section_work_of(sections: u32) -> u64 {
    let file = package(1, sections, None);
    let view = PeView::parse(&file, &mut Budget::default()).unwrap();
    section_work(&view)
}

/// A count that the file cannot have is paid before anything is read of it,
/// and a table of records without entries stops at the first one.
#[test]
fn a_false_count_costs_no_more_than_the_count() {
    for (counts, most) in [([u16::MAX, 1], 3 * 0x1_0000), ([1, u16::MAX], 0)] {
        with_classes(&package(1, 0, Some(counts)), |classes| {
            let mut budget = Budget::default();
            let methods = MethodWorld::build(classes, &mut budget).unwrap();
            assert_eq!(methods.methods().len(), 0);
            assert!(budget.used().work <= most + 100, "{:?}", budget.used());
        });
    }
}

/// Building pays for its memory and its sort, and each question for its
/// searches and the bytes of the entry.
#[test]
fn a_world_and_its_questions_pay_before_they_run() {
    for (count, sections) in [(1, 0), (300, 0), (1, 64), (300, 64)] {
        with_classes(&package(count, sections, None), |classes| {
            let mut budget = Budget::default();
            test_alloc::start();
            let methods = MethodWorld::build(classes, &mut budget).unwrap();
            let peak = test_alloc::stop().peak_real;
            assert!(peak > 0 && peak <= budget.used().memory_bytes as i64);
            assert!(methods.methods().len() == count);
            let code = methods.methods()[0].code();
            let (paid, looked, found) = counted(|budget| methods.at(code, budget).unwrap().len());
            assert_eq!(found, count);
            assert!((looked..=looked + 4).contains(&paid), "{looked} for {paid}");
            let (paid, _, entry) =
                counted(|budget| methods.entry(&methods.methods()[0], budget).unwrap());
            assert!(entry.signature.is_some());
            // The name, nine bytes, `Self` with its type and the attributes.
            let rest = 3 + 9 + 8 + 4 + 2 + 2;
            let header = section_work_of(sections) + HEADER as u64;
            assert_eq!(paid, header + 2 * rest);
        });
    }
}

/// The records of a table that stops holding together leave nothing behind,
/// whatever the classes around it have.
#[test]
fn a_damaged_table_takes_back_only_its_records() {
    let mut app = Package::new("app.bpl");
    let codes = [(); 3].map(|()| app.method());
    let tables = codes.map(|code| {
        let method = Method {
            code,
            flags: 2,
            ..Method::default()
        };
        app.method_table(&[], &[method; 3])
    });
    // The entry of the last record.
    app.overwrite(tables[1] + 4 + 16, &BASE.to_le_bytes());
    for method_table in tables {
        app.class(Class {
            name: b"TObject",
            modern: true,
            method_table,
            ..Class::default()
        });
    }
    with_classes(&app.build(), |classes| {
        let methods = MethodWorld::build(classes, &mut Budget::default()).unwrap();
        let count = |code| methods.methods().iter().filter(|m| m.code == code).count();
        assert_eq!(codes.map(count), [3, 0, 3]);
    });
}
