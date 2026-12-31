//! The targets of the slots of a VMT, by what is known of the receiver.

#![forbid(unsafe_code)]

use bpl_xref::classes::{ClassLink, OpenCause};
use bpl_xref::images::{CellTarget, ImageSet, Unresolved};
use bpl_xref::program::Supposing;
use bpl_xref::slots::{Bound, Receiver, SlotReader};
use bpl_xref::{Budget, Limits, PeView, Va};

#[path = "support/class_images.rs"]
mod class_images;
#[path = "support/slot_worlds.rs"]
mod slot_worlds;

use class_images::{BASE, Class, Package, Vmt};
use slot_worlds::{GIVEN, NOTHING, Seen, Worlds, at, close, endless, open, seen, vmt, with_worlds};

/// `TBase` with two methods, and `TLeaf` below it with its own second method
/// and a third one.
fn two_classes(edit: impl FnOnce(&mut Package, Vmt)) -> (Vec<u8>, [Vmt; 2], [u32; 4]) {
    let mut app = Package::new("app.bpl");
    let methods = [(); 4].map(|()| app.method());
    let [first, second, own, third] = methods;
    let base = app.class(Class {
        name: b"TObject",
        methods: &[first, second],
        ..Class::default()
    });
    let leaf = app.class(Class {
        name: b"TLeaf",
        parent: base.cell,
        methods: &[first, own, third],
        ..Class::default()
    });
    close(&mut app);
    edit(&mut app, leaf);
    (app.build(), [base, leaf], methods)
}

#[test]
fn a_slot_is_read_in_the_class_or_in_each_one_below_it() {
    let (file, [base, leaf], [first, second, own, third]) = two_classes(|_, _| {});
    with_worlds(&[file], |mut worlds| {
        let closed = |targets: &[_]| seen(targets, Bound::Closed);
        assert_eq!(worlds.exactly(0, base, 4), closed(&[vmt(0, second, base)]));
        assert_eq!(
            worlds.below(0, base, 0),
            closed(&[vmt(0, first, base), vmt(0, first, leaf)])
        );
        assert_eq!(
            worlds.below(0, base, 4),
            closed(&[vmt(0, second, base), vmt(0, own, leaf)])
        );
        // Only the class below has the third slot, so the object is of it.
        assert_eq!(worlds.below(0, base, 8), closed(&[vmt(0, third, leaf)]));
        assert_eq!(worlds.below(0, leaf, 4), closed(&[vmt(0, own, leaf)]));
    });
}

/// The object and the call cannot both be what they seem when no class has
/// the slot, which an open list cannot say.
#[test]
fn a_slot_that_no_class_has_contradicts_only_a_closed_list() {
    let (closed, [base, leaf], _) = two_classes(|_, _| {});
    let (exported, ..) = two_classes(|app, leaf| app.export("@App@TLeaf@", leaf.vmt));
    for (file, bound) in [
        (closed, Bound::Closed),
        (exported, open(&[OpenCause::Exported])),
    ] {
        with_worlds(&[file], |mut worlds| {
            // Past the end, the pointer to the parent, between two slots and
            // out of the addresses.
            for offset in [12, 0x7fff_fffc, -0x24, i32::MIN, 2, -3] {
                for class in [base, leaf] {
                    let receiver = Receiver::Below(worlds.class(0, class));
                    let answer = worlds
                        .reader
                        .targets(receiver, offset, &mut Budget::default())
                        .unwrap();
                    assert_eq!((answer.targets, answer.bound), (&[][..], bound));
                    let whole = answer.complete_under(NOTHING);
                    assert_eq!(whole.is_some(), bound == Bound::Closed);
                }
            }
        });
    }
}

/// The methods of `TObject` are before the VMT, down to the pointer to the
/// parent, which each layout has in its own place. They do not depend on
/// where the table ends.
#[test]
fn the_methods_of_tobject_are_at_negative_offsets() {
    for (modern, first) in [(false, -0x20), (true, -0x2c)] {
        for closed in [false, true] {
            let mut app = Package::new("app.bpl");
            let count = -first / 4;
            let methods: Vec<_> = (0..count).map(|_| app.method()).collect();
            let class = app.class(Class {
                name: b"TObject",
                modern,
                inherited: &methods,
                ..Class::default()
            });
            if closed {
                app.class(Class {
                    name: b"TObject",
                    modern,
                    ..Class::default()
                });
            }
            with_worlds(&[app.build()], |mut worlds| {
                for (&method, back) in methods.iter().zip(1..) {
                    assert_eq!(
                        worlds.exactly(0, class, -4 * back),
                        seen(&[vmt(0, method, class)], Bound::Closed)
                    );
                }
                for offset in [first - 4, first - 8] {
                    assert_eq!(worlds.exactly(0, class, offset), seen(&[], Bound::Closed));
                }
            });
        }
    }
}

/// A table without a structure after it may end before the slot, and a slot
/// without code may be of a class that the file does not show whole.
#[test]
fn a_doubtful_slot_opens_the_list() {
    for endless_table in [true, false] {
        let mut app = Package::new("app.bpl");
        let method = app.method();
        let class = app.class(Class {
            name: b"TObject",
            endless: endless_table,
            inherited: &[method],
            methods: &[method, 0x1234],
            ..Class::default()
        });
        // The structure of another class does not end the table.
        close(&mut app);
        let (target, first, second) = if endless_table {
            let bound = open(&[OpenCause::TableEndUnknown]);
            (endless(0, method, class), bound, bound)
        } else {
            let unread = open(&[OpenCause::UnreadSlot]);
            (vmt(0, method, class), Bound::Closed, unread)
        };
        with_worlds(&[app.build()], |mut worlds| {
            assert_eq!(worlds.exactly(0, class, 0), seen(&[target], first));
            assert_eq!(worlds.exactly(0, class, 4), seen(&[], second));
            // A slot before the VMT needs no end.
            let known = seen(&[vmt(0, method, class)], Bound::Closed);
            assert_eq!(worlds.exactly(0, class, -4), known);
        });
    }
}

/// A field of another class that points into a table does not end it.
#[test]
fn a_field_of_another_class_does_not_end_a_table() {
    let mut app = Package::new("app.bpl");
    // The relocation of the slot would tell the same.
    app.fixed = true;
    let methods = [(); 2].map(|()| app.method());
    let class = app.class(Class {
        name: b"TObject",
        methods: &methods,
        ..Class::default()
    });
    app.class(Class {
        name: b"TObject",
        fields: class.vmt + 4,
        ..Class::default()
    });
    with_worlds(&[app.build()], |mut worlds| {
        let bound = open(&[OpenCause::TableEndUnknown]);
        for (offset, method) in [0, 4].into_iter().zip(methods) {
            let target = endless(0, method, class);
            assert_eq!(worlds.below(0, class, offset), seen(&[target], bound));
        }
    });
}

/// A field of a class that points into its own table would end it there. The
/// loader relocates each slot, so an end where it does is not one. Without
/// relocations nothing tells the slot from the end.
#[test]
fn an_end_that_the_image_relocates_is_a_slot() {
    for fixed in [false, true] {
        let mut app = Package::new("app.bpl");
        app.fixed = fixed;
        let methods = [(); 3].map(|()| app.method());
        let object = app.class(Class {
            name: b"TObject",
            methods: &methods[..1],
            ..Class::default()
        });
        let leaf = app.class(Class {
            name: b"TLeaf",
            parent: object.cell,
            methods: &methods,
            ..Class::default()
        });
        // The published fields.
        app.patch(leaf.vmt - 0x38, leaf.vmt + 8);
        close(&mut app);
        with_worlds(&[app.build()], |mut worlds| {
            let (targets, bound) = if fixed {
                (vec![], Bound::Closed)
            } else {
                let cause = open(&[OpenCause::TableEndUnknown]);
                (vec![endless(0, methods[2], leaf)], cause)
            };
            for receiver in [object, leaf] {
                assert_eq!(worlds.below(0, receiver, 8), seen(&targets, bound));
            }
            let known = seen(&[vmt(0, methods[0], object)], Bound::Closed);
            assert_eq!(worlds.exactly(0, object, 0), known);
        });
    }
}

/// A table has only whole slots, so a field of its class that points into one
/// does not end it, with relocations or without them.
#[test]
fn a_field_that_points_into_a_slot_does_not_end_the_table() {
    for fixed in [false, true] {
        for into in 0..12 {
            let mut app = Package::new("app.bpl");
            app.fixed = fixed;
            let methods = [(); 3].map(|()| app.method());
            let object = app.class(Class {
                name: b"TObject",
                methods: &methods[..1],
                ..Class::default()
            });
            let leaf = app.class(Class {
                name: b"TLeaf",
                parent: object.cell,
                methods: &methods,
                ..Class::default()
            });
            // The published fields.
            app.patch(leaf.vmt - 0x38, leaf.vmt + into);
            close(&mut app);
            // Without relocations the start of a slot looks like the end.
            let cut = fixed && matches!(into, 4 | 8);
            with_worlds(&[app.build()], |mut worlds| {
                for (slot, method) in (0..).step_by(4).zip(methods) {
                    let expected = if !cut {
                        let cause = open(&[OpenCause::TableEndUnknown]);
                        seen(&[endless(0, method, leaf)], cause)
                    } else if slot < into as i32 {
                        seen(&[vmt(0, method, leaf)], Bound::Closed)
                    } else {
                        seen(&[], Bound::Closed)
                    };
                    assert_eq!(worlds.below(0, leaf, slot), expected, "{fixed} {into}");
                }
            });
        }
    }
}

/// The structure that follows the last table of a section is in another one,
/// and what the first has after the table is not known.
#[test]
fn a_structure_of_another_section_does_not_end_a_table() {
    let build = |elsewhere: u32| {
        let mut app = Package::new("app.bpl");
        app.more_sections = 1;
        let method = app.method();
        app.class(Class {
            name: b"TObject",
            fields: elsewhere,
            ..Class::default()
        });
        let class = app.class(Class {
            name: b"TObject",
            methods: &[method],
            endless: true,
            ..Class::default()
        });
        (app.build(), class, method)
    };
    let (file, ..) = build(0);
    let view = PeView::parse(&file, &mut Budget::default()).unwrap();
    let more = view.sections().last().unwrap().rva.0;
    let (file, class, method) = build(BASE + more);
    let view = PeView::parse(&file, &mut Budget::default()).unwrap();
    assert_eq!(view.sections().last().unwrap().rva.0, more);
    with_worlds(&[file], |mut worlds| {
        let target = endless(0, method, class);
        assert_eq!(
            worlds.exactly(0, class, 0),
            seen(&[target], open(&[OpenCause::TableEndUnknown]))
        );
    });
}

/// A file that ends in the middle of a VMT has only the first slots.
#[test]
fn a_vmt_that_the_file_cuts_is_never_whole() {
    let mut app = Package::new("app.bpl");
    app.module = None;
    app.fixed = true;
    let methods = [(); 3].map(|()| app.method());
    let base = app.class(Class {
        name: b"TObject",
        methods: &methods[..1],
        ..Class::default()
    });
    let leaf = app.class(Class {
        name: b"TLeaf",
        endless: true,
        parent: base.cell,
        methods: &methods,
        ..Class::default()
    });
    let mut file = app.build();
    // The last method and a byte of the second one.
    file.truncate(file.len() - 5);
    with_worlds(&[file], |mut worlds| {
        let end = OpenCause::TableEndUnknown;
        let target = endless(0, methods[0], leaf);
        assert_eq!(worlds.exactly(0, leaf, 0), seen(&[target], open(&[end])));
        for offset in [4, 8, 12] {
            assert_eq!(worlds.exactly(0, leaf, offset), seen(&[], open(&[end])));
            // The class above has no such slot.
            assert_eq!(worlds.exactly(0, base, offset), seen(&[], Bound::Closed));
            assert_eq!(
                worlds.below(0, base, offset),
                seen(&[], open(&[end, OpenCause::UnseenClasses]))
            );
        }
    });
}

/// The loader writes over the slot of an import, so what the file has there is
/// not what the call reads. A damaged import table may have lost any.
#[test]
fn a_slot_that_an_import_can_fill_is_not_read() {
    for damaged in [false, true] {
        let mut app = Package::new("app.bpl");
        let [first, second] = [(); 2].map(|()| app.method());
        let class = app.class(Class {
            name: b"TObject",
            methods: &[first, second],
            ..Class::default()
        });
        close(&mut app);
        app.import("lib.bpl", "@Lib@Run$qqrv");
        // The last two bytes of the first slot and the first two of the next.
        app.import_again(class.vmt + if damaged { 0x00ff_0000 } else { 2 });
        with_worlds(&[app.build()], |mut worlds| {
            for offset in [0, 4] {
                assert_eq!(
                    worlds.exactly(0, class, offset),
                    seen(&[], open(&[OpenCause::UnreadSlot])),
                    "damaged {damaged}"
                );
            }
        });
    }
}

/// Two modules can have a class of the same name, and what descends from one
/// says nothing of the other.
#[test]
fn a_class_of_the_same_name_in_another_module_is_another_class() {
    let build = |module: &str| {
        let mut lib = Package::new(module);
        let methods = [(); 2].map(|()| lib.method());
        let base = lib.class(Class {
            name: b"TObject",
            methods: &methods[..1],
            ..Class::default()
        });
        let leaf = lib.class(Class {
            name: b"TLeaf",
            parent: base.cell,
            methods: &methods,
            ..Class::default()
        });
        close(&mut lib);
        (lib.build(), base, leaf, methods)
    };
    let (one, base, leaf, methods) = build("one.bpl");
    let (two, ..) = build("two.bpl");
    with_worlds(&[one, two], |mut worlds| {
        for image in [0, 1] {
            let target = |code, class| vmt(image, code, class);
            let both = [target(methods[0], base), target(methods[0], leaf)];
            assert_eq!(worlds.below(image, base, 0), seen(&both, Bound::Closed));
            let last = [target(methods[1], leaf)];
            assert_eq!(worlds.below(image, base, 4), seen(&last, Bound::Closed));
        }
    });
}

/// A class whose parent cell leads to no class may be below any other one, so
/// it opens each list and is in none but its own.
#[test]
fn a_broken_line_opens_the_lists_of_the_classes_above() {
    let mut app = Package::new("app.bpl");
    let [method, other] = [(); 2].map(|()| app.method());
    app.align();
    let nowhere = app.pointer(method);
    let base = app.class(Class {
        name: b"TObject",
        methods: &[method],
        ..Class::default()
    });
    let lost = app.class(Class {
        name: b"TLost",
        parent: nowhere,
        methods: &[other],
        ..Class::default()
    });
    close(&mut app);
    with_worlds(&[app.build()], |mut worlds| {
        let bound = open(&[OpenCause::InvalidLine]);
        assert_eq!(
            worlds.below(0, base, 0),
            seen(&[vmt(0, method, base)], bound)
        );
        assert_eq!(worlds.below(0, base, 4), seen(&[], bound));
        assert_eq!(
            worlds.exactly(0, lost, 0),
            seen(&[vmt(0, other, lost)], Bound::Closed)
        );
    });
}

/// `TMine` and `TOther` descend from classes of `lib.bpl`, which is not
/// given, `TBelow` from `TMine` and `TSecond` from the parent of `TMine`,
/// whose module it names in another case.
fn classes_of_an_absent_module() -> (Vec<u8>, [Vmt; 3], [u32; 3]) {
    let mut app = Package::new("app.bpl");
    let methods = [(); 3].map(|()| app.method());
    let base = app.import("LIB.bpl", "@Lib@TBase@");
    let again = app.import("lib.bpl", "@Lib@TBase@");
    let rest = app.import("lib.bpl", "@Lib@TRest@");
    let class = |app: &mut Package, name, parent, method| {
        app.class(Class {
            name,
            parent,
            methods: &[method],
            ..Class::default()
        })
    };
    let mine = class(&mut app, b"TMine", base, methods[0]);
    let below = class(&mut app, b"TBelow", mine.cell, methods[1]);
    let other = class(&mut app, b"TOther", rest, methods[2]);
    let second = class(&mut app, b"TSecond", again, methods[2]);
    close(&mut app);
    assert!(below.vmt < other.vmt);
    (app.build(), [mine, below, second], methods)
}

/// A class that the images do not have is known by its module and symbol, so
/// what descends from it is listed, and it is never the whole list.
#[test]
fn the_classes_below_one_that_was_not_given_are_listed() {
    let (file, [mine, below, second], methods) = classes_of_an_absent_module();
    with_worlds(&[file], |mut worlds| {
        let parent = worlds.classes.parent(worlds.class(0, mine));
        let Some(ClassLink::External(base)) = parent else {
            panic!("the parent is in another module");
        };
        let receiver = Receiver::BelowImport(base);
        let bound = open(&[OpenCause::ClassNotGiven]);
        let expected = [
            vmt(0, methods[0], mine),
            vmt(0, methods[1], below),
            vmt(0, methods[2], second),
        ];
        assert_eq!(worlds.ask(receiver, 0), seen(&expected, bound));
        // An offset that none of them has does not contradict the class.
        assert_eq!(worlds.ask(receiver, 4), seen(&[], bound));
    });
}

/// What the images do not show whole counts too when none of their classes
/// names the import.
#[test]
fn an_import_without_classes_below_it_gives_every_reason() {
    let mut app = Package::new("app.bpl");
    app.damaged_relocations = true;
    let none = app.import("lib.bpl", "@Lib@TNone@");
    let method = app.method();
    app.align();
    let lost = app.pointer(method);
    app.class(Class {
        name: b"TLost",
        parent: lost,
        ..Class::default()
    });
    close(&mut app);
    with_worlds(&[app.build()], |mut worlds| {
        let cell = Va(u64::from(none));
        let set = worlds.classes.set();
        let base = match set.follow(0, cell, &mut Budget::default()) {
            Ok(CellTarget::External(base)) => base,
            other => panic!("{other:?}"),
        };
        let causes = [
            OpenCause::ClassNotGiven,
            OpenCause::InvalidLine,
            OpenCause::UnseenClasses,
        ];
        assert_eq!(
            worlds.ask(Receiver::BelowImport(base), 0),
            seen(&[], open(&causes))
        );
    });
}

/// Any class can be the receiver, so the list has every one that has the
/// slot, and says when the images may have others.
#[test]
fn a_receiver_of_any_class_lists_every_class_with_the_slot() {
    for damaged in [false, true] {
        let mut app = Package::new("app.bpl");
        app.damaged_relocations = damaged;
        let [one, two] = [(); 2].map(|()| app.method());
        app.align();
        // How the classes descend does not matter to the list.
        let nowhere = app.pointer(one);
        let short = app.class(Class {
            name: b"TShort",
            parent: nowhere,
            methods: &[one],
            ..Class::default()
        });
        let long = app.class(Class {
            name: b"TObject",
            methods: &[one, two],
            ..Class::default()
        });
        close(&mut app);
        with_worlds(&[app.build()], |mut worlds| {
            let mut causes = vec![OpenCause::OtherModules];
            if damaged {
                causes.push(OpenCause::UnseenClasses);
            }
            let bound = open(&causes);
            for (offset, targets) in [
                (0, &[vmt(0, one, short), vmt(0, one, long)][..]),
                (4, &[vmt(0, two, long)]),
                (8, &[]),
            ] {
                let answer = worlds.ask(Receiver::AnyClass, offset);
                assert_eq!(answer, seen(targets, bound), "damaged {damaged}");
            }
        });
    }
}

/// A class of another image is in the list by an import. It needs the image
/// given to be the one that will be loaded, and the list is open.
#[test]
fn a_list_that_crosses_the_images_supposes_them_in_any_order() {
    let mut lib = Package::new("lib.bpl");
    let method = lib.method();
    let base = lib.class(Class {
        name: b"TObject",
        methods: &[method],
        ..Class::default()
    });
    lib.export("@Lib@TBase@", base.vmt);
    close(&mut lib);
    let mut app = Package::new("app.bpl");
    let own = app.method();
    let parent = app.import("lib.bpl", "@Lib@TBase@");
    let leaf = app.class(Class {
        name: b"TLeaf",
        parent,
        methods: &[own],
        ..Class::default()
    });
    close(&mut app);
    let (app, lib) = (app.build(), lib.build());
    for (files, [of_lib, of_app]) in [([lib.clone(), app.clone()], [0, 1]), ([app, lib], [1, 0])] {
        with_worlds(&files, |mut worlds| {
            let expected = Seen {
                targets: vec![vmt(of_lib, method, base), vmt(of_app, own, leaf)],
                bound: open(&[OpenCause::Exported]),
                program: GIVEN,
            };
            assert_eq!(worlds.below(of_lib, base, 0), expected);
            assert_eq!(
                worlds.below(of_app, leaf, 0),
                seen(&[vmt(of_app, own, leaf)], Bound::Closed)
            );
        });
    }
}

/// The slots of a package often hold a jump through an import, which leads to
/// the method in the image of the other module or says why it does not.
#[test]
fn an_import_jump_leads_to_the_method_of_another_image() {
    let mut lib = Package::new("lib.bpl");
    let method = lib.method();
    lib.export("@Lib@TBase@Run$qqrv", method);
    lib.forward("@Lib@TBase@Stop$qqrv", "core.Stop");
    let mut app = Package::new("app.bpl");
    let given = app.import("lib.bpl", "@Lib@TBase@Run$qqrv");
    let sent = app.import("lib.bpl", "@Lib@TBase@Stop$qqrv");
    let absent = app.import("core.bpl", "@Core@Run$qqrv");
    app.align();
    let data = app.pointer(method);
    let jump = |app: &mut Package, cell: u32| {
        let code = app.put(&[0xff, 0x25]);
        app.dword(cell);
        code
    };
    let codes = [given, sent, absent, data].map(|cell| jump(&mut app, cell));
    let call = app.put(&[0xff, 0x15]);
    app.dword(given);
    // The bytes of a jump that the section cuts.
    app.module = None;
    app.fixed = true;
    let cut = app.put(&[0xff, 0x25]);
    let views = [app.build(), lib.build()];
    let views = views
        .each_ref()
        .map(|file| PeView::parse(file, &mut Budget::default()).unwrap());
    let set = ImageSet::build(&views.each_ref(), &mut Budget::default()).unwrap();
    let target = |code| {
        set.import_jump(at(0, code), &mut Budget::default())
            .unwrap()
    };
    assert_eq!(
        target(codes[0]),
        Some(CellTarget::Address(Supposing {
            fact: at(1, method),
            program: GIVEN,
        }))
    );
    for (code, missing) in [(codes[1], false), (codes[2], true)] {
        let Some(CellTarget::External(external)) = target(code) else {
            panic!("the images do not have the method");
        };
        match external.why {
            Unresolved::ModuleMissing => assert!(missing),
            Unresolved::Forwarded(_) => assert!(!missing),
            other => panic!("{other:?}"),
        }
    }
    for code in [codes[3], call, cut, BASE - 1] {
        assert_eq!(target(code), None, "{code:#x}");
    }
}

/// The slots of the abstract methods hold one routine of the RTL. Its symbol
/// says so in the image that has it and in those that import it.
#[test]
fn an_abstract_method_is_known_by_its_symbol() {
    const ABSTRACT: &str = "@System@@AbstractError$qqrv";
    const VIRTUAL: &str = "@Rtl@TBase@Run$qqrv";
    let mut rtl = Package::new("rtl.bpl");
    let [error, method] = [(); 2].map(|()| rtl.method());
    rtl.export(ABSTRACT, error);
    rtl.export(VIRTUAL, method);
    let base = rtl.class(Class {
        name: b"TObject",
        methods: &[error, method],
        ..Class::default()
    });
    close(&mut rtl);
    let mut app = Package::new("app.bpl");
    let [error, method] = [ABSTRACT, VIRTUAL].map(|symbol| {
        let cell = app.import("rtl.bpl", symbol);
        let code = app.put(&[0xff, 0x25]);
        app.dword(cell);
        code
    });
    let own = app.method();
    let leaf = app.class(Class {
        name: b"TObject",
        methods: &[error, method, own],
        ..Class::default()
    });
    close(&mut app);
    let files = [app.build(), rtl.build()];
    let marks = |worlds: &mut Worlds<'_, '_, '_>, image, class, slots| -> Vec<bool> {
        let receiver = Receiver::Exactly(worlds.class(image, class));
        let mut budget = Budget::default();
        (0..slots)
            .map(|slot| {
                let answer = worlds.reader.targets(receiver, 4 * slot, &mut budget);
                let target = answer.unwrap().targets[0];
                worlds
                    .reader
                    .is_known_abstract(&target, &mut budget)
                    .unwrap()
            })
            .collect()
    };
    with_worlds(&files[..1], |mut worlds| {
        assert_eq!(marks(&mut worlds, 0, leaf, 3), [true, false, false]);
    });
    with_worlds(&files, |mut worlds| {
        assert_eq!(marks(&mut worlds, 0, leaf, 3), [true, false, false]);
        assert_eq!(marks(&mut worlds, 1, base, 2), [true, false]);
    });
}

/// An answer does not depend on the questions before it, and one that the
/// quota cuts has the first targets of the whole list and says so.
#[test]
fn an_answer_depends_only_on_its_question_and_its_quota() {
    let files = [
        two_classes(|app, leaf| app.export("@App@TLeaf@", leaf.vmt)).0,
        classes_of_an_absent_module().0,
    ];
    with_worlds(&files, |mut worlds| {
        let classes = worlds.classes;
        let mut receivers = vec![Receiver::AnyClass];
        for class in classes.classes() {
            receivers.extend([Receiver::Exactly(class), Receiver::Below(class)]);
        }
        let external = classes.external().iter();
        receivers.extend(external.map(|&(_, external)| Receiver::BelowImport(external)));
        let questions: Vec<_> = receivers
            .into_iter()
            .flat_map(|receiver| [-4, 0, 4, 8].map(|offset| (receiver, offset)))
            .collect();
        let interfaces = worlds.interfaces;
        let new = || SlotReader::new(classes, interfaces, &mut Budget::default()).unwrap();
        let mut refused = [0; 2];
        for &(receiver, offset) in questions.iter().chain(questions.iter().rev()) {
            let whole = worlds.ask(receiver, offset);
            let mut budget = Budget::default();
            let mut alone = new();
            let alone = alone.targets(receiver, offset, &mut budget).unwrap();
            let codes = alone.targets.iter().map(|target| target.code);
            assert!(codes.eq(whole.targets.iter().map(|(code, ..)| code.va)));
            assert_eq!((alone.bound, alone.program), (whole.bound, whole.program));
            let used = budget.used();
            for (kind, most) in [used.work, used.memory_bytes].into_iter().enumerate() {
                for limit in (0..most).step_by((most as usize / 40).max(1)) {
                    let mut limits = Limits::default();
                    match kind {
                        0 => limits.work = limit,
                        _ => limits.memory_bytes = limit,
                    }
                    let mut reader = new();
                    let mut budget = Budget::new(limits);
                    let cut = reader.targets(receiver, offset, &mut budget).unwrap();
                    assert!(matches!(cut.bound, Bound::Refused(_)), "{:?}", cut.bound);
                    assert_eq!(cut.complete_under(GIVEN), None);
                    assert!(alone.targets.starts_with(cut.targets));
                    refused[kind] += 1;
                }
            }
        }
        assert!(refused.iter().all(|&count| count > 100), "{refused:?}");
    });
}

/// A slot that only some of the classes have says that the object is of one of
/// them, as when a method turns `Self` into a class below its own. The answer
/// counts the others.
#[test]
fn an_answer_counts_the_classes_without_the_slot() {
    let (file, [base, leaf], _) = two_classes(|_, _| {});
    with_worlds(&[file], |mut worlds| {
        let [base, leaf] = [base, leaf].map(|class| worlds.class(0, class));
        for (receiver, offset, counts) in [
            (Receiver::Below(base), 4, (2, 0)),
            (Receiver::Below(base), 8, (1, 1)),
            (Receiver::Below(leaf), 8, (1, 0)),
            (Receiver::Exactly(base), 8, (0, 1)),
            (Receiver::Below(base), 12, (0, 2)),
            (Receiver::Below(base), -0x24, (0, 2)),
            (Receiver::AnyClass, 8, (1, 2)),
        ] {
            assert_eq!(worlds.counts(receiver, offset), counts, "{offset}");
        }
    });
}

/// A field of a class that points into its own table would end it there and
/// hide a target. A class has at least the slots of the one above it, so the
/// end of a shorter table is not known. A parent of another image can be of
/// another version, and says nothing.
#[test]
fn a_table_shorter_than_that_of_the_class_above_has_no_known_end() {
    let mut lib = Package::new("lib.bpl");
    let far = lib.class(Class {
        name: b"TObject",
        methods: &[BASE + 0x1000; 4],
        ..Class::default()
    });
    lib.export("@Lib@TFar@", far.vmt);
    let mut app = Package::new("app.bpl");
    // The relocation of the slot would tell the same.
    app.fixed = true;
    let methods = [(); 3].map(|()| app.method());
    let imported = app.import("lib.bpl", "@Lib@TFar@");
    let mut class = |name: &[u8], parent, cut: bool| {
        let class = app.class(Class {
            name,
            parent,
            methods: &methods,
            ..Class::default()
        });
        if cut {
            // The published fields.
            app.patch(class.vmt - 0x38, class.vmt + 4);
        }
        class
    };
    let base = class(b"TObject", 0, false);
    let middle = class(b"TMiddle", base.cell, true);
    let leaf = class(b"TLeaf", middle.cell, true);
    let across = class(b"TAcross", imported, false);
    let known = |class| vmt(0, methods[2], class);
    let doubtful = |class| endless(0, methods[2], class);
    with_worlds(&[app.build(), lib.build()], |mut worlds| {
        let bound = open(&[OpenCause::TableEndUnknown]);
        // The end of `TLeaf` is as wrong as that of `TMiddle`, and agrees with
        // it.
        assert_eq!(
            worlds.below(0, base, 8),
            seen(&[known(base), doubtful(middle), doubtful(leaf)], bound)
        );
        let whole = seen(&[known(across)], Bound::Closed);
        assert_eq!(worlds.exactly(0, across, 8), whole);
        assert_eq!(worlds.exactly(0, across, 12), seen(&[], Bound::Closed));
    });
}
