//! The methods that the classes describe in their extended RTTI. Names are
//! synthetic.

#![forbid(unsafe_code)]

use bpl_xref::classes::{ClassId, ClassWorld};
use bpl_xref::images::{ImageSet, ImageVa};
use bpl_xref::methods::{Described, MethodEntry, MethodKind, MethodWorld, Place};
use bpl_xref::{Budget, PeView, Va};
use iced_x86::Register;

#[path = "support/class_images.rs"]
mod class_images;

use class_images::{BASE, Class, Method, Package, Param, Vmt};

fn with_methods<R>(
    files: &[Vec<u8>],
    check: impl FnOnce(&ClassWorld<'_, '_>, &MethodWorld<'_>) -> R,
) -> R {
    let mut budget = Budget::default();
    let views: Vec<_> = files
        .iter()
        .map(|file| PeView::parse(file, &mut budget).unwrap())
        .collect();
    let views: Vec<_> = views.iter().collect();
    let set = ImageSet::build(&views, &mut budget).unwrap();
    let classes = ClassWorld::build(&set, &mut budget).unwrap();
    let methods = MethodWorld::build(&classes, &mut budget).unwrap();
    check(&classes, &methods)
}

fn at(image: usize, va: u32) -> ImageVa {
    ImageVa {
        image,
        va: Va(u64::from(va)),
    }
}

fn class(app: &mut Package, method_table: u32) -> Vmt {
    app.class(Class {
        name: b"TObject",
        modern: true,
        method_table,
        ..Class::default()
    })
}

fn entry<'a>(methods: &MethodWorld<'a>, method: &Described) -> MethodEntry<'a> {
    methods.entry(method, &mut Budget::default()).unwrap()
}

/// The kind and the index of each record of a routine.
fn kinds(methods: &MethodWorld<'_>, code: ImageVa) -> Vec<(Option<MethodKind>, i16)> {
    let found = methods.at(code, &mut Budget::default()).unwrap();
    found
        .iter()
        .map(|method| (method.kind(), method.index()))
        .collect()
}

#[test]
fn a_record_gives_the_kind_and_where_each_parameter_is() {
    let mut app = Package::new("app.bpl");
    let codes = [(); 8].map(|()| app.method());
    let params: &[Param<'_>] = &[
        (0x08, BASE + 1, 0, "Self"),
        (0, BASE + 2, 1, "One"),
        (2, 0, 2, "Two"),
        (0, BASE + 4, 12, "Three"),
        (0, BASE + 5, 8, "Four"),
        (0x40, BASE + 6, 16, ""),
    ];
    let described: Vec<_> = codes
        .iter()
        .zip(0u16..)
        .map(|(&code, kind)| Method {
            name: "Run",
            code,
            flags: 0x48 | kind,
            index: 3 - kind as i16,
            signature: (kind != 1).then_some((0, BASE + 9, params)),
        })
        .collect();
    let published = [(codes[0], "Shown"), (codes[1], "")];
    let table = app.method_table(&published, &described);
    let vmt = class(&mut app, table);
    with_methods(&[app.build()], |classes, methods| {
        let holder = classes.classes().next().unwrap();
        assert_eq!(classes.vmt(holder), at(0, vmt.vmt));
        let expected = [
            None,
            Some(MethodKind::Static),
            Some(MethodKind::Instance),
            Some(MethodKind::Class),
            Some(MethodKind::Constructor),
            Some(MethodKind::Destructor),
            None,
            None,
        ];
        assert_eq!(methods.methods().len(), codes.len());
        for ((&code, kind), index) in codes.iter().zip(expected).zip([3, 2, 1, 0, -1, -2, -3, -4]) {
            assert_eq!(kinds(methods, at(0, code)), [(kind, index)]);
            let [method] = methods.at(at(0, code), &mut Budget::default()).unwrap() else {
                panic!("one record");
            };
            assert_eq!((method.class(), method.code()), (holder, at(0, code)));
            assert_eq!(method.flags() & 0x48, 0x48);
            let entry = entry(methods, method);
            assert_eq!(entry.name, b"Run");
            let Some(signature) = entry.signature else {
                assert_eq!(kind, Some(MethodKind::Static));
                continue;
            };
            assert_eq!(signature.convention, 0);
            assert_eq!(signature.result, Va(u64::from(BASE + 9)));
            let places = [
                Place::Reg(Register::EAX),
                Place::Reg(Register::EDX),
                Place::Reg(Register::ECX),
                Place::Frame(12),
                Place::Frame(8),
                Place::Frame(16),
            ];
            let found: Vec<_> = signature.params().collect();
            assert_eq!(found.len(), params.len());
            for ((found, param), place) in found.iter().zip(params).zip(places) {
                assert_eq!((found.flags, found.place), (param.0, place));
                assert_eq!(found.kind, Va(u64::from(param.1)));
                assert_eq!(found.name, param.3.as_bytes());
                assert_eq!(found.is_result(), param.3.is_empty());
            }
        }
        assert_eq!(kinds(methods, at(0, vmt.vmt)), []);
    });
}

/// The compilers that write the old layout have no second part in the table.
#[test]
fn a_class_of_the_old_layout_describes_no_method() {
    for modern in [true, false] {
        let mut app = Package::new("app.bpl");
        let code = app.method();
        let method = Method {
            code,
            flags: 2,
            ..Method::default()
        };
        let table = app.method_table(&[], &[method]);
        for method_table in [table, 0] {
            app.class(Class {
                name: b"TObject",
                modern,
                method_table,
                ..Class::default()
            });
        }
        with_methods(&[app.build()], |_, methods| {
            assert_eq!(methods.methods().len(), usize::from(modern));
        });
    }
}

/// Two classes can describe one routine, and one address can be in more than
/// one image.
#[test]
fn a_routine_has_the_records_of_every_class_and_of_its_image() {
    let build = |module: &str, flags: &[u16]| {
        let mut app = Package::new(module);
        let codes = [(); 2].map(|()| app.method());
        for &flags in flags {
            let describe = |code| Method {
                code,
                flags,
                ..Method::default()
            };
            let table = app.method_table(&[], &codes.map(describe));
            class(&mut app, table);
        }
        (app.build(), codes)
    };
    let (one, codes) = build("one.bpl", &[2, 3]);
    let (two, other) = build("two.bpl", &[4]);
    assert_eq!(codes, other);
    with_methods(&[one, two], |_, methods| {
        for code in codes {
            let both = [MethodKind::Instance, MethodKind::Class].map(|kind| (Some(kind), 0));
            assert_eq!(kinds(methods, at(0, code)), both);
            let only = [(Some(MethodKind::Constructor), 0)];
            assert_eq!(kinds(methods, at(1, code)), only);
        }
    });
}

/// What a damaged table has is not told from what follows it, so none of its
/// records count. The table of another class does.
#[test]
fn a_table_that_does_not_hold_together_gives_no_record() {
    /// Where the bytes go, from the start of the table.
    const PUBLISHED: u32 = 2;
    const COUNT: u32 = PUBLISHED + 7 + 5;
    const FIRST: u32 = COUNT + 2;
    const LAST: u32 = FIRST + 8;
    let nothing: &[u8] = &[];
    let cases: [(u32, &[u8], bool); 12] = [
        (0, nothing, true),
        // The counts, larger than the table and than the file.
        (0, &[2, 0], false),
        (0, &[0xff, 0xff], false),
        (COUNT, &[0xff, 0xff], false),
        // The size of the published method, without its header or its name.
        (PUBLISHED, &[0, 0], false),
        (PUBLISHED, &[11, 0], false),
        (PUBLISHED, &[0xff, 0xff], false),
        // The length of its name.
        (PUBLISHED + 6, &[6], false),
        // An entry in no section, past the file and in the middle of the code.
        (FIRST, &[0, 0, 0, 0], false),
        (LAST, &[0xff, 0xff, 0xff, 0x7f], false),
        (LAST, &(BASE + 0x1000).to_le_bytes(), false),
        // A smaller count leaves whole records out.
        (COUNT, &[1, 0], true),
    ];
    for (place, bytes, whole) in cases {
        let mut app = Package::new("app.bpl");
        let codes = [(); 3].map(|()| app.method());
        let describe = |code| Method {
            name: "Run",
            code,
            flags: 2,
            ..Method::default()
        };
        let table = app.method_table(&[(codes[0], "Shown")], &[codes[0], codes[1]].map(describe));
        class(&mut app, table);
        let good = app.method_table(&[], &[describe(codes[2])]);
        class(&mut app, good);
        app.overwrite(table + place, bytes);
        with_methods(&[app.build()], |_, methods| {
            let found = codes.map(|code| kinds(methods, at(0, code)).len());
            let second = usize::from(whole && place != COUNT);
            assert_eq!(found, [usize::from(whole), second, 1], "{place} {bytes:?}");
        });
    }
}

/// Every method that the linker drops has one address, which is of data, so
/// a table with two of them is not one.
#[test]
fn a_table_has_at_most_one_address_that_is_not_of_code() {
    let mut app = Package::new("app.bpl");
    app.more_sections = 1;
    let codes = [(); 2].map(|()| app.method());
    let describe = |code| Method {
        name: "Run",
        code,
        flags: 2,
        ..Method::default()
    };
    let data = {
        let file = app.build();
        let view = PeView::parse(&file, &mut Budget::default()).unwrap();
        let section = view.sections().iter().find(|section| !section.executable);
        view.rva_to_va(section.unwrap().rva).unwrap().0 as u32
    };
    for (first, second, whole) in [
        (codes[0], codes[0], true),
        (codes[0], data, true),
        (data, data, true),
        (data, data + 4, false),
        // In the headers and in no section.
        (codes[0], BASE + 0x40, false),
        (BASE + 0xff_0000, codes[0], false),
        (4, 4, false),
    ] {
        let mut app = app.clone();
        for codes in [[first, second], [codes[1]; 2]] {
            let table = app.method_table(&[], &codes.map(describe));
            class(&mut app, table);
        }
        with_methods(&[app.build()], |_, methods| {
            let count = if whole { 4 } else { 2 };
            assert_eq!(methods.methods().len(), count, "{first:x} {second:x}");
            assert_eq!(kinds(methods, at(0, codes[1])).len(), 2);
        });
    }
}

/// The file can end at any byte of the table and of its entries.
#[test]
fn a_table_that_the_file_cuts_gives_all_its_records_or_none() {
    let mut app = Package::new("app.bpl");
    app.module = None;
    app.fixed = true;
    let codes = [(); 2].map(|()| app.method());
    let vmt = class(&mut app, 0);
    let params: &[Param<'_>] = &[(0, 0, 0, "Self"), (0, 0, 1, "One")];
    let describe = |code| Method {
        name: "Run",
        code,
        flags: 2,
        signature: Some((0, 0, params)),
        ..Method::default()
    };
    let table = app.method_table(&[(codes[0], "Shown")], &codes.map(describe));
    app.overwrite(vmt.vmt - 0x40, &table.to_le_bytes());
    let length = app.here() - table;
    let file = app.build();
    let mut kept = 0;
    for cut in 0..length {
        let mut file = file.clone();
        file.truncate(file.len() - cut as usize);
        with_methods(&[file], |classes, methods| {
            assert_eq!(classes.classes().len(), 1);
            let found = methods.methods();
            assert!([0, 2].contains(&found.len()), "{cut}");
            kept += usize::from(!found.is_empty());
            for method in found {
                assert!(entry(methods, method).signature.is_some());
            }
        });
    }
    // Any byte of the last entry is part of it.
    assert_eq!(kept, 1);
}

/// A signature that does not hold together says nothing of the parameters,
/// and the record still gives the kind.
#[test]
fn a_damaged_signature_leaves_only_the_kind() {
    /// Where the bytes go, from the end of the entry.
    const FIRST: i32 = -(8 + 4 + 2) - LAST;
    const LAST: i32 = 8 + 3 + 2 + 2;
    let cases: [(i32, &[u8], bool); 9] = [
        (FIRST, &[0], true),
        // One parameter more, in the attributes of the method.
        (FIRST - 1, &[3], false),
        (FIRST - 1, &[0xff], false),
        // A place that is neither a register nor above the return address.
        (FIRST + 5, &[3, 0], false),
        (FIRST + 5, &[7, 0], false),
        (FIRST + 5, &[8, 0], true),
        // The name and the size of the attributes.
        (FIRST + 7, &[0xff], false),
        (-4, &[1, 0], false),
        (-4, &[0xff, 0xff], false),
    ];
    for (place, bytes, whole) in cases {
        let mut app = Package::new("app.bpl");
        let code = app.method();
        let method = Method {
            name: "Run",
            code,
            flags: 2,
            signature: Some((0, 0, &[(0, 0, 0, "Self"), (0, 0, 1, "One")])),
            ..Method::default()
        };
        let table = app.method_table(&[], &[method]);
        let end = app.put(&[]);
        app.overwrite(end.wrapping_add_signed(place), bytes);
        class(&mut app, table);
        with_methods(&[app.build()], |_, methods| {
            let [method] = methods.methods() else {
                panic!("one record");
            };
            assert_eq!(method.kind(), Some(MethodKind::Instance));
            let entry = entry(methods, method);
            assert_eq!(entry.name, b"Run");
            assert_eq!(entry.signature.is_some(), whole, "{place} {bytes:?}");
            assert!(!entry.bare);
        });
    }
}

/// The order of the files changes only the position of each image.
#[test]
fn the_records_do_not_depend_on_the_order_of_the_images() {
    let build = |module: &str, count: usize| {
        let mut app = Package::new(module);
        let codes: Vec<_> = (0..count).map(|_| app.method()).collect();
        let methods: Vec<_> = codes
            .iter()
            .rev()
            .map(|&code| Method {
                code,
                flags: 2,
                ..Method::default()
            })
            .collect();
        let table = app.method_table(&[], &methods);
        class(&mut app, table);
        app.build()
    };
    let files = [build("one.bpl", 3), build("two.bpl", 5)];
    let seen = |order: [usize; 2]| {
        with_methods(&order.map(|at| files[at].clone()), |classes, methods| {
            let place = |class: ClassId| order[classes.vmt(class).image];
            let mut seen: Vec<_> = methods
                .methods()
                .iter()
                .map(|method| (place(method.class()), method.code().va, method.flags()))
                .collect();
            seen.sort();
            seen
        })
    };
    assert_eq!(seen([0, 1]).len(), 8);
    assert_eq!(seen([0, 1]), seen([1, 0]));
}
