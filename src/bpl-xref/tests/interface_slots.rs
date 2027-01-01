//! The targets of the slots of the method tables of the interfaces.

#![forbid(unsafe_code)]

use bpl_xref::classes::OpenCause;
use bpl_xref::images::ImageVa;
use bpl_xref::interfaces::{IUNKNOWN, InterfaceKey, InterfaceLink};
use bpl_xref::program::Supposing;
use bpl_xref::slots::{Bound, Receiver, SlotReader};
use bpl_xref::{Budget, Limits, Va};

#[path = "support/class_images.rs"]
mod class_images;
#[path = "support/slot_worlds.rs"]
mod slot_worlds;

use class_images::{Class, Interface, Package, Vmt};
use slot_worlds::{GIVEN, NOTHING, Seen, Worlds, at, by, close, open, seen, vmt, with_worlds};

/// The GUID that ends in `last`.
fn guid(last: u8) -> [u8; 16] {
    let mut guid = [7; 16];
    guid[15] = last;
    guid
}

const IOFFSET: u32 = 8;
const BACK: u8 = 0xf8;
/// add eax, -8
const ADJUST: &[u8] = &[0x83, 0xc0, BACK];
/// add eax, -8; push eax; mov eax, [eax]; mov eax, [eax]; xchg [esp], eax;
/// ret
const FIRST_VIRTUAL: &[u8] = &[
    0x83, 0xc0, BACK, 0x50, 0x8b, 0, 0x8b, 0, 0x87, 4, 0x24, 0xc3,
];

/// An entry at [`IOFFSET`] whose table has one stub, which goes to `method`.
fn held(app: &mut Package, guid: [u8; 16], kind: u32, method: u32) -> Interface {
    let stub = app.jump(ADJUST, method);
    Interface {
        guid,
        methods: app.table(&[stub]),
        ioffset: IOFFSET,
        kind,
        ..Interface::default()
    }
}

/// A class with these entries.
fn holder(app: &mut Package, entries: &[Interface]) -> Vmt {
    let interfaces = app.interfaces(entries);
    app.class(Class {
        name: b"TObject",
        interfaces,
        ..Class::default()
    })
}

/// The paths of the targets of the first slot of an interface, and the bound.
fn paths(worlds: &mut Worlds<'_, '_, '_>, key: InterfaceKey) -> (Vec<String>, Bound) {
    let seen = worlds.ask(Receiver::Interface(key), 0);
    let paths = seen.targets.into_iter().map(|(.., path)| path).collect();
    (paths, seen.bound)
}

const ONLY: &[OpenCause] = &[OpenCause::OtherModules];
const DOUBT: &[OpenCause] = &[OpenCause::OtherModules, OpenCause::UnknownInterface];

/// Every form of stub that the compilers write, and what looks like one. Only
/// a stub that takes back the offset of the entry and nothing else gives the
/// object of the class.
#[test]
fn a_stub_leads_to_a_method_or_to_a_slot_of_the_object() {
    // What comes before a direct jump to the method.
    let adjusted: [&[u8]; 4] = [
        ADJUST,
        // sub eax, 8
        &[0x83, 0xe8, 8],
        // add dword [esp+4], -8, with an immediate of 32 bits
        &[0x81, 0x44, 0x24, 4, BACK, 0xff, 0xff, 0xff],
        // add dword [esp+8], -8, after the address of the result
        &[0x83, 0x44, 0x24, 8, BACK],
    ];
    let elsewhere: [&[u8]; 9] = [
        // No adjustment.
        &[],
        // Another offset than that of the entry.
        &[0x83, 0xc0, 0xf4],
        &[0x83, 0x44, 0x24, 4, 0xf4],
        // add dword [esp+12], -8, which is a parameter
        &[0x83, 0x44, 0x24, 12, BACK],
        // mov eax, [eax-4], the object of a field
        &[0x8b, 0x40, 0xfc],
        // mov eax, [esp+4]; mov eax, [eax-4]; mov [esp+4], eax
        &[0x8b, 0x44, 0x24, 4, 0x8b, 0x40, 0xfc, 0x89, 0x44, 0x24, 4],
        // add eax, -8; push ecx; push edx; call $+5; pop edx; pop ecx, the
        // object of a method
        &[0x83, 0xc0, BACK, 0x51, 0x52, 0xe8, 0, 0, 0, 0, 0x5a, 0x59],
        // add eax, -8; add eax, -8
        &[0x83, 0xc0, BACK, 0x83, 0xc0, BACK],
        // As many instructions as a stub can have.
        &[0x90; 7],
    ];
    // add eax, -8; push eax; mov eax, [eax]; mov eax, [eax+4];
    // xchg [esp], eax; ret
    let register: &[u8] = &[
        0x83, 0xc0, BACK, 0x50, 0x8b, 0, 0x8b, 0x40, 4, 0x87, 4, 0x24, 0xc3,
    ];
    // add dword [esp+4], -8; mov eax, [esp+4]; mov eax, [eax]; jmp [eax+4]
    let stack: &[u8] = &[
        0x83, 0x44, 0x24, 4, BACK, 0x8b, 0x44, 0x24, 4, 0x8b, 0, 0xff, 0x60, 4,
    ];
    let edit = |code: &[u8], at: usize, byte: u8| {
        let mut code = code.to_vec();
        code[at] = byte;
        code
    };
    let splice = |code: &[u8], drop: std::ops::Range<usize>, with: &[u8]| {
        let mut code = code.to_vec();
        code.splice(drop, with.iter().copied());
        code
    };
    let slots: [(Vec<u8>, i32); 7] = [
        (register.to_vec(), 4),
        (stack.to_vec(), 4),
        // sub eax, 8
        (splice(register, 0..3, &[0x83, 0xe8, 8]), 4),
        // The receiver at [esp+8].
        (edit(&edit(stack, 3, 8), 8, 8), 4),
        // The first slot, with no displacement.
        (splice(register, 6..9, &[0x8b, 0]), 0),
        (splice(stack, 11..14, &[0xff, 0x20]), 0),
        // A method of TObject.
        (edit(stack, 13, 0xfc), -4),
    ];
    let unknown: [Vec<u8>; 13] = [
        // The object is not where the entry says.
        edit(register, 2, 0xf4),
        edit(stack, 4, 0xf4),
        // Another place is read than the one that was turned back.
        edit(stack, 8, 8),
        // The place is a parameter.
        edit(&edit(stack, 3, 12), 8, 12),
        // The VMT is not the first dword of the object.
        splice(stack, 9..11, &[0x8b, 0x40, 4]),
        // mov eax, [eax+ecx]
        splice(stack, 9..11, &[0x8b, 4, 8]),
        // mov eax, fs:[eax]
        splice(stack, 9..11, &[0x64, 0x8b, 0]),
        // jmp far [eax+4]
        splice(stack, 11..14, &[0xff, 0x68, 4]),
        // xchg [esp+4], eax
        splice(register, 9..12, &[0x87, 0x44, 0x24, 4]),
        // ret 4
        splice(register, 12..13, &[0xc2, 4, 0]),
        // The method itself, without a stub.
        vec![0xc3],
        // je $+2, before what would be a jump
        vec![0x74, 0, 0xe9, 0, 0, 0, 0],
        // Too long for a stub.
        [&[0x90; 8][..], &[0xe9, 0, 0, 0, 0]].concat(),
    ];

    let mut app = Package::new("app.bpl");
    let methods = [(); 3].map(|()| app.method());
    let mut codes = Vec::new();
    for (path, forms) in [
        ("interface 0", &adjusted[..]),
        ("unadjusted 0", &elsewhere[..]),
    ] {
        for before in forms {
            codes.push((app.jump(before, methods[2]), path, None));
        }
    }
    // A jump out of the code is of no method.
    codes.push((app.jump(ADJUST, 0x1000), "stub 0", None));
    for (code, slot) in &slots {
        codes.push((app.put(code), "", Some(*slot)));
    }
    for code in &unknown {
        codes.push((app.put(code), "stub 0", None));
    }
    let table = app.table(&codes.iter().map(|&(code, ..)| code).collect::<Vec<_>>());
    let interfaces = app.interfaces(&[Interface {
        methods: table,
        ioffset: IOFFSET,
        ..Interface::default()
    }]);
    let class = app.class(Class {
        name: b"TObject",
        interfaces,
        inherited: &methods[..1],
        methods: &methods[1..],
        ..Class::default()
    });
    close(&mut app);
    with_worlds(&[app.build()], |mut worlds| {
        for (&(stub, path, slot), offset) in codes.iter().zip((0..).step_by(4)) {
            let target = match (path, slot) {
                (_, Some(slot)) => by(
                    &format!("virtual {slot:#x} of {:#x} 0", class.vmt),
                    0,
                    methods[(slot / 4 + 1) as usize],
                    class,
                ),
                ("stub 0", _) => by(path, 0, stub, class),
                _ => by(path, 0, methods[2], class),
            };
            assert_eq!(
                worlds.ask(Receiver::AnyInterface, offset),
                seen(&[target], open(ONLY)),
                "{offset}"
            );
        }
    });
}

/// The stub of a virtual method calls the slot of the object, which can be of
/// any class below the one that has the entry, in any image.
#[test]
fn a_virtual_method_of_an_interface_is_read_in_each_class_below() {
    let mut lib = Package::new("lib.bpl");
    let [own, other] = [(); 2].map(|()| lib.method());
    let stub = lib.put(FIRST_VIRTUAL);
    let methods = lib.table(&[stub]);
    let interfaces = lib.interfaces(&[Interface {
        methods,
        ioffset: IOFFSET,
        ..Interface::default()
    }]);
    let base = lib.class(Class {
        name: b"TObject",
        interfaces,
        methods: &[own],
        ..Class::default()
    });
    let same = lib.class(Class {
        name: b"TSame",
        parent: base.cell,
        methods: &[other],
        ..Class::default()
    });
    lib.export("@Lib@TBase@", base.vmt);
    close(&mut lib);
    let mut app = Package::new("app.bpl");
    let method = app.method();
    let cell = app.import("lib.bpl", "@Lib@TBase@");
    let leaf = app.class(Class {
        name: b"TLeaf",
        parent: cell,
        methods: &[method],
        ..Class::default()
    });
    close(&mut app);
    with_worlds(&[lib.build(), app.build()], |mut worlds| {
        let path = format!("virtual 0x0 of {:#x} 0", base.vmt);
        assert_eq!(
            worlds.ask(Receiver::AnyInterface, 0),
            Seen {
                targets: vec![
                    by(&path, 0, own, base),
                    by(&path, 0, other, same),
                    by(&path, 1, method, leaf),
                ],
                bound: open(&[OpenCause::OtherModules, OpenCause::Exported]),
                program: GIVEN,
            }
        );
        assert_eq!(worlds.counts(Receiver::AnyInterface, 0), (3, 0));
        assert_eq!(worlds.counts(Receiver::AnyInterface, 4), (0, 1));
        // The table has no slot before its start nor after its end, nor
        // between two.
        for offset in [-4, 4, 2] {
            assert_eq!(
                worlds.ask(Receiver::AnyInterface, offset),
                seen(&[], open(ONLY))
            );
        }
    });
}

/// A class can declare again an interface that the one above it has. An
/// object of it has both tables, so both are listed, each with its own entry.
#[test]
fn an_interface_that_a_descendant_declares_again_has_both_tables() {
    let mut app = Package::new("app.bpl");
    let root = app.interface_type("IRoot", 0, IUNKNOWN);
    let base_kind = app.interface_type("IBase", root.cell, guid(1));
    let leaf_kind = app.interface_type("ILeaf", base_kind.cell, guid(2));
    let methods = [(); 4].map(|()| app.method());
    let entries = [
        held(&mut app, guid(2), 0, methods[2]),
        held(&mut app, guid(1), 0, methods[3]),
    ];
    let again = app.interfaces(&entries);
    let stub = app.put(FIRST_VIRTUAL);
    let base_entry = Interface {
        guid: guid(1),
        methods: app.table(&[stub]),
        ioffset: IOFFSET,
        ..Interface::default()
    };
    let interfaces = app.interfaces(&[base_entry]);
    let base = app.class(Class {
        name: b"TObject",
        interfaces,
        methods: &methods[..1],
        ..Class::default()
    });
    let leaf = app.class(Class {
        name: b"TLeaf",
        parent: base.cell,
        interfaces: again,
        methods: &methods[1..2],
        ..Class::default()
    });
    close(&mut app);
    with_worlds(&[app.build()], |mut worlds| {
        let path = format!("virtual 0x0 of {:#x} 0", base.vmt);
        let targets = [
            by(&path, 0, methods[0], base),
            // An object of the class below, by the table of the one above.
            by(&path, 0, methods[1], leaf),
            by("interface 0", 0, methods[2], leaf),
            by("interface 1", 0, methods[3], leaf),
        ];
        let of_base = worlds.typed(0, base_kind.info, 0);
        assert_eq!(of_base, seen(&targets, open(ONLY)));
        let of_leaf = worlds.typed(0, leaf_kind.info, 0);
        assert_eq!(of_leaf, seen(&targets[2..3], open(ONLY)));
    });
}

/// A table of methods that an entry of another class points into does not end
/// there, and the slots after that place are not lost in silence.
#[test]
fn a_table_of_another_class_does_not_end_the_methods_of_an_interface() {
    for wrong in [false, true] {
        let mut app = Package::new("app.bpl");
        let methods = [(); 2].map(|()| app.method());
        let stubs = methods.map(|method| app.jump(ADJUST, method));
        let table = app.table(&stubs);
        let entry = |methods| Interface {
            guid: guid(1),
            methods,
            ioffset: IOFFSET,
            ..Interface::default()
        };
        let class = holder(&mut app, &[entry(table)]);
        if wrong {
            holder(&mut app, &[entry(table + 4)]);
        }
        close(&mut app);
        with_worlds(&[app.build()], |mut worlds| {
            let answer = worlds.ask(Receiver::AnyInterface, 4);
            let (path, causes) = if wrong {
                let end = OpenCause::TableEndUnknown;
                (
                    "interface 0, end unknown",
                    vec![OpenCause::OtherModules, end],
                )
            } else {
                ("interface 0", ONLY.to_vec())
            };
            assert_eq!(answer.targets[0], by(path, 0, methods[1], class));
            assert_eq!(answer.bound, open(&causes));
        });
    }
}

/// Another entry of the same class ends a table only between two slots.
#[test]
fn an_entry_that_points_into_a_slot_does_not_end_the_methods() {
    for into in 1..8 {
        let mut app = Package::new("app.bpl");
        let methods = [(); 2].map(|()| app.method());
        let stubs = methods.map(|method| app.jump(ADJUST, method));
        let table = app.table(&stubs);
        let root = app.interface_type("IRoot", 0, IUNKNOWN);
        let entries = [(1, table), (2, table + into)].map(|(last, methods)| {
            app.interface_type("IOne", root.cell, guid(last));
            Interface {
                guid: guid(last),
                methods,
                ioffset: IOFFSET,
                ..Interface::default()
            }
        });
        let class = holder(&mut app, &entries);
        close(&mut app);
        with_worlds(&[app.build()], |mut worlds| {
            let answer = worlds.ask(Receiver::Interface(InterfaceKey::Guid(guid(1))), 4);
            let expected = if into == 4 {
                seen(&[], open(ONLY))
            } else {
                let path = "interface 0, end unknown";
                let causes = [OpenCause::OtherModules, OpenCause::TableEndUnknown];
                seen(&[by(path, 0, methods[1], class)], open(&causes))
            };
            assert_eq!(answer, expected, "{into}");
        });
    }
}

/// The virtual method that a slot of an interface leads to is as doubtful as
/// that slot, even when the end of the VMT is known.
#[test]
fn an_interface_table_without_an_end_leaves_its_virtual_methods_in_doubt() {
    let mut app = Package::new("app.bpl");
    let method = app.method();
    let stub = app.put(FIRST_VIRTUAL);
    let interfaces = app.interfaces(&[Interface {
        ioffset: IOFFSET,
        ..Interface::default()
    }]);
    let class = app.class(Class {
        name: b"TObject",
        interfaces,
        methods: &[method],
        ..Class::default()
    });
    close(&mut app);
    let table = app.table(&[stub, 0x1234]);
    // The count and the GUID come before the address of the table.
    app.patch(interfaces + 4 + 16, table);
    with_worlds(&[app.build()], |mut worlds| {
        let bound = open(&[OpenCause::OtherModules, OpenCause::TableEndUnknown]);
        let path = format!("virtual 0x0 of {:#x} 0, end unknown", class.vmt);
        assert_eq!(
            worlds.ask(Receiver::AnyInterface, 0),
            seen(&[by(&path, 0, method, class)], bound)
        );
        assert_eq!(worlds.ask(Receiver::AnyInterface, 4), seen(&[], bound));
    });
}

/// A property that is an interface gives it without a table in the class. The
/// call goes to the table of another object, so the list says that it is
/// missing, for each interface that the entry stands for or may stand for.
#[test]
fn an_entry_without_a_table_of_methods_is_never_left_out_in_silence() {
    for (alone, unknown) in [(true, false), (false, false), (true, true)] {
        let mut app = Package::new("app.bpl");
        let root = app.interface_type("IRoot", 0, IUNKNOWN);
        let given = app.interface_type("IGiven", root.cell, guid(1));
        let other = app.interface_type("IOther", root.cell, guid(2));
        let method = app.method();
        let mut entries = vec![Interface {
            guid: if unknown { [0; 16] } else { guid(1) },
            getter: 0xff00_0010,
            ..Interface::default()
        }];
        if !alone {
            entries.push(held(&mut app, guid(2), 0, method));
        }
        let class = holder(&mut app, &entries);
        close(&mut app);
        with_worlds(&[app.build()], |mut worlds| {
            // The position counts only the entries with a table.
            let mine = [by("interface 0", 0, method, class)];
            let mine = if alone { &[][..] } else { &mine };
            let missing = OpenCause::MethodTableMissing;
            let mut causes = vec![OpenCause::OtherModules, missing];
            if unknown {
                causes.push(OpenCause::UnknownInterface);
            }
            for offset in [0, 0x40] {
                let answer = worlds.typed(0, given.info, offset);
                assert_eq!(answer, seen(&[], open(&causes)));
            }
            let other_causes = if unknown { &causes[..] } else { ONLY };
            let answer = worlds.typed(0, other.info, 0);
            assert_eq!(answer, seen(mine, open(other_causes)));
            let any = worlds.ask(Receiver::AnyInterface, 0);
            let sure = open(&[OpenCause::OtherModules, missing]);
            assert_eq!(any, seen(mine, sure));
            // No interface has a slot there, with a table or without it.
            let before = worlds.ask(Receiver::AnyInterface, -4);
            assert_eq!(before, seen(&[], open(ONLY)));
        });
    }
}

/// A class whose interface table cannot be read may have any interface.
#[test]
fn an_interface_table_that_cannot_be_read_opens_every_list() {
    for (count, readable) in [(63u32, true), (64, false), (u32::MAX, false)] {
        let mut app = Package::new("app.bpl");
        let kind = app.interface_type("IGiven", 0, guid(1));
        app.align();
        let interfaces = app.dword(count);
        app.put(&[0; 63 * 28]);
        app.class(Class {
            name: b"TObject",
            interfaces,
            ..Class::default()
        });
        close(&mut app);
        with_worlds(&[app.build()], |mut worlds| {
            let bound = if readable {
                let missing = OpenCause::MethodTableMissing;
                open(&[
                    missing,
                    OpenCause::OtherModules,
                    OpenCause::UnknownInterface,
                ])
            } else {
                open(&[OpenCause::OtherModules, OpenCause::UnreadInterfaces])
            };
            assert_eq!(worlds.typed(0, kind.info, 0), seen(&[], bound), "{count}");
        });
    }
}

/// Interfaces that descend `IRoot <- IBase <- IDerived` and `INameless`, with
/// `IOther` apart. The last two have no GUID. One class has a table for each
/// of the last four. `named` writes the type of each entry in the tables.
fn five_interfaces(named: bool) -> (Vec<u8>, [u32; 5], [(u32, Vmt); 4]) {
    let mut app = Package::new("app.bpl");
    let root = app.interface_type("IRoot", 0, IUNKNOWN);
    let base = app.interface_type("IBase", root.cell, guid(1));
    let derived = app.interface_type("IDerived", base.cell, guid(2));
    let nameless = app.interface_type("INameless", base.cell, [0; 16]);
    let other = app.interface_type("IOther", root.cell, [0; 16]);
    let classes = [
        (base, guid(1)),
        (derived, guid(2)),
        (nameless, [0; 16]),
        (other, [0; 16]),
    ]
    .map(|(kind, guid)| {
        let method = app.method();
        let kind = if named { kind.cell } else { 0 };
        let entry = held(&mut app, guid, kind, method);
        (method, holder(&mut app, &[entry]))
    });
    close(&mut app);
    let infos = [root, base, derived, nameless, other].map(|kind| kind.info);
    (app.build(), infos, classes)
}

#[test]
fn an_interface_has_the_tables_of_those_that_descend_from_it() {
    for named in [false, true] {
        let (file, [root, base, derived, nameless, other], held) = five_interfaces(named);
        with_worlds(&[file], |mut worlds| {
            let kinds = [root, base, derived, nameless, other];
            let [root, base, derived, nameless, other] =
                kinds.map(|info| InterfaceKey::Type(worlds.kind(0, info)));
            // A table without a GUID is found only by the type it names.
            let below_base: &[usize] = if named { &[0, 1, 2] } else { &[0, 1] };
            let only = |index: usize| if named { vec![index] } else { vec![] };
            let unsure = if named { ONLY } else { DOUBT };
            for (key, classes, causes) in [
                (root, vec![0, 1, 2, 3], ONLY),
                (InterfaceKey::Guid(IUNKNOWN), vec![0, 1, 2, 3], ONLY),
                (base, below_base.to_vec(), unsure),
                (InterfaceKey::Guid(guid(1)), below_base.to_vec(), unsure),
                (derived, vec![1], unsure),
                (nameless, only(2), unsure),
                (other, only(3), unsure),
                (InterfaceKey::Guid(guid(9)), vec![], unsure),
            ] {
                let targets: Vec<_> = classes
                    .iter()
                    .map(|&index| by("interface 0", 0, held[index].0, held[index].1))
                    .collect();
                assert_eq!(
                    worlds.ask(Receiver::Interface(key), 0),
                    seen(&targets, open(causes)),
                    "named {named}, {key:?}"
                );
            }
        });
    }
}

/// The dwords after a table name types only when each one leads to a type
/// with the GUID of its entry. Only an entry without a GUID needs them, and
/// one that has it is every type that declares it.
#[test]
fn a_table_names_types_only_when_every_guid_agrees() {
    // The GUID of the type that the table names for the entry of `ITwo`.
    for (said, agrees) in [(guid(2), true), (guid(1), false), ([0; 16], false)] {
        let mut app = Package::new("app.bpl");
        let root = app.interface_type("IRoot", 0, IUNKNOWN);
        let nameless = app.interface_type("INameless", root.cell, [0; 16]);
        let base = app.interface_type("IBase", root.cell, guid(3));
        app.interface_type("ITwo", base.cell, guid(2));
        let said = app.interface_type("ISaid", root.cell, said);
        let method = app.method();
        let entries = [([0; 16], nameless), (guid(2), said)]
            .map(|(guid, kind)| held(&mut app, guid, kind.cell, method));
        holder(&mut app, &entries);
        close(&mut app);
        let bound = open(if agrees { ONLY } else { DOUBT });
        with_worlds(&[app.build()], |mut worlds| {
            let first = agrees.then(|| "interface 0".to_owned());
            let [nameless, base] =
                [nameless, base].map(|kind| InterfaceKey::Type(worlds.kind(0, kind.info)));
            assert_eq!(
                paths(&mut worlds, nameless),
                (first.into_iter().collect(), bound)
            );
            let second = vec!["interface 1".to_owned()];
            assert_eq!(paths(&mut worlds, base), (second, bound));
        });
    }
}

/// An entry whose type is of another module is in doubt, unless its GUID is
/// the one asked about. It leaves the other entries of the table as they are,
/// even when the module given is of another version.
#[test]
fn an_interface_type_of_another_module_leaves_only_its_entry_in_doubt() {
    const SYMBOL: &str = "@$xp$11Core@IOther";
    let mut app = Package::new("app.bpl");
    let root = app.interface_type("IRoot", 0, IUNKNOWN);
    let own = app.interface_type("INameless", root.cell, [0; 16]);
    let given = app.interface_type("IGiven", root.cell, guid(3));
    let other = app.import("core.bpl", SYMBOL);
    let method = app.method();
    let entries = [
        // The dwords name the types of the entries without a table too.
        Interface {
            guid: guid(3),
            kind: given.cell,
            ..Interface::default()
        },
        held(&mut app, [0; 16], own.cell, method),
        held(&mut app, guid(1), other, method),
    ];
    holder(&mut app, &entries);
    close(&mut app);
    let app = app.build();
    let core = |put: fn(&mut Package) -> u32| {
        let mut core = Package::new("core.bpl");
        let info = put(&mut core);
        core.export(SYMBOL, info);
        close(&mut core);
        core.build()
    };
    for files in [
        vec![app.clone()],
        vec![
            app.clone(),
            core(|core| core.interface_type("IOther", 0, guid(9)).info),
        ],
        vec![app.clone(), core(|core| core.method())],
    ] {
        with_worlds(&files, |mut worlds| {
            let own = InterfaceKey::Type(worlds.kind(0, own.info));
            for (key, path, causes) in [
                (own, Some("interface 0"), DOUBT),
                (InterfaceKey::Guid(guid(1)), Some("interface 1"), ONLY),
                (InterfaceKey::Guid(guid(2)), None, DOUBT),
            ] {
                let path = path.map(str::to_owned).into_iter().collect();
                assert_eq!(paths(&mut worlds, key), (path, open(causes)));
            }
        });
    }
}

/// A `dispinterface` has the GUID of the interface that it stands for and a
/// line of its own. Alone it does not tell that the interface of an entry is
/// not below another one, but the interface itself does.
#[test]
fn a_dispinterface_alone_does_not_leave_an_entry_out() {
    const ASKED: u8 = 1;
    let kinds: [(&[_], _, _); 9] = [
        (&[(true, false)], 0, DOUBT),
        (&[(false, false)], 0, ONLY),
        (&[(true, false), (false, false)], 0, ONLY),
        (&[(false, false), (true, false)], 0, ONLY),
        // A line that has the interface asked about is enough.
        (&[(true, true)], 1, ONLY),
        // The line of the interface itself counts, and no other.
        (&[(true, true), (false, false)], 0, ONLY),
        (&[(false, false), (true, true)], 0, ONLY),
        (&[(true, false), (false, true)], 1, ONLY),
        (&[(false, true), (true, false)], 1, ONLY),
    ];
    for (kinds, count, causes) in kinds {
        let mut app = Package::new("app.bpl");
        let root = app.interface_type("IRoot", 0, IUNKNOWN);
        let asked = app.interface_type("IAsked", root.cell, guid(ASKED));
        for &(dispatch, below) in kinds {
            let parent = if below { asked.cell } else { root.cell };
            if dispatch {
                app.dispatch_type("IHeldDisp", parent, guid(2));
            } else {
                app.interface_type("IHeld", parent, guid(2));
            }
        }
        let method = app.method();
        let entry = held(&mut app, guid(2), 0, method);
        holder(&mut app, &[entry]);
        close(&mut app);
        with_worlds(&[app.build()], |mut worlds| {
            let (found, bound) = paths(&mut worlds, InterfaceKey::Guid(guid(ASKED)));
            assert_eq!((found.len(), bound), (count, open(causes)), "{kinds:?}");
        });
    }
}

/// The usual pair, an interface and the `dispinterface` below `IDispatch` with
/// its GUID. The images can have `IDispatch` or only import it.
#[test]
fn a_dispinterface_beside_its_interface_decides_nothing() {
    const DISPATCH: u8 = 3;
    const OTHER: u8 = 4;
    for given in [false, true] {
        for kinds in [&[false][..], &[true], &[false, true], &[true, false]] {
            let mut app = Package::new("app.bpl");
            let root = app.interface_type("IRoot", 0, IUNKNOWN);
            app.interface_type("IOther", root.cell, guid(OTHER));
            let parent = if given {
                app.interface_type("IDispatch", root.cell, guid(DISPATCH))
                    .cell
            } else {
                app.import("rtl.bpl", "@$xp$16System@IDispatch")
            };
            for &dispatch in kinds {
                if dispatch {
                    app.dispatch_type("IHeldDisp", parent, guid(2));
                } else {
                    app.interface_type("IHeld", root.cell, guid(2));
                }
            }
            let method = app.method();
            let entry = held(&mut app, guid(2), 0, method);
            holder(&mut app, &[entry]);
            close(&mut app);
            with_worlds(&[app.build()], |mut worlds| {
                for asked in [DISPATCH, OTHER] {
                    let (found, bound) = paths(&mut worlds, InterfaceKey::Guid(guid(asked)));
                    let expected = if kinds.contains(&false) {
                        (0, open(ONLY))
                    } else if given && asked == DISPATCH {
                        (1, open(ONLY))
                    } else {
                        (0, open(DOUBT))
                    };
                    assert_eq!((found.len(), bound), expected, "{given} {kinds:?}");
                }
            });
        }
    }
}

/// A type info of another kind has a cell right before it too, and so does a
/// table of a jump, whose address is the operand of the instruction. The cell
/// need not be in the relocation table.
#[test]
fn what_follows_its_own_address_is_not_always_an_interface() {
    let mut app = Package::new("app.bpl");
    let kind = app.interface_type("Iñame", 0, guid(1));
    app.leave_unrelocated(kind.cell);
    app.align();
    app.pointer(app.here() + 4);
    app.put(b"\x0e\x07TRecord");
    app.put(&[0; 32]);
    app.align();
    app.pointer(app.here() + 4);
    app.put(b"\x0f\x00");
    app.put(&[0; 32]);
    app.pointer(app.here() + 4);
    app.put(b"\x0f\x04I\xffbc");
    app.put(&[0; 32]);
    // jmp [eax*4 + table]
    app.put(&[0xff, 0x24, 0x85]);
    let table = app.here() + 4;
    app.pointer(table);
    // The low bytes of the first target are the kind and a length.
    for _ in 0..20 {
        app.pointer(0x0040_110f);
    }
    close(&mut app);
    // The last one ends before its GUID does.
    app.module = None;
    app.fixed = true;
    let last = app.interface_type("ILast", 0, guid(2));
    let whole = app.build();
    let mut cut = whole.clone();
    cut.pop();
    for (file, expected) in [(whole, vec![kind, last]), (cut, vec![kind])] {
        with_worlds(&[file], |worlds| {
            let interfaces = worlds.interfaces;
            let infos: Vec<_> = interfaces
                .types()
                .map(|kind| interfaces.info(kind))
                .collect();
            let expected: Vec<_> = expected.iter().map(|kind| at(0, kind.info)).collect();
            assert_eq!(infos, expected);
            let kind = worlds.kind(0, kind.info);
            assert_eq!(interfaces.name(kind), "Iñame".as_bytes());
        });
    }
}

/// `IInterface` is the root in whatever module it is, so a line that leaves
/// the images there says that the interface is not another one.
#[test]
fn a_line_that_leaves_the_images_at_the_root_is_whole() {
    for (symbol, root, named) in [
        ("@$xp$17System@IInterface", true, true),
        ("@$xp$17System@IInterface", true, false),
        ("@$xp$8IUnknown", true, true),
        ("@$xp$18Strange@IInterface", false, true),
        ("@$xp$9IUnknown2", false, false),
    ] {
        let mut app = Package::new("app.bpl");
        let cell = app.import("rtl.bpl", symbol);
        let asked = app.interface_type("IAsked", cell, guid(1));
        let other = app.interface_type("IOther", cell, guid(2));
        let method = app.method();
        let stub = app.jump(ADJUST, method);
        let entries = [(guid(2), other.cell), (IUNKNOWN, cell)].map(|(guid, kind)| Interface {
            guid,
            // One after the other, so that each has one slot.
            methods: app.table(&[stub]),
            ioffset: IOFFSET,
            kind: if named { kind } else { 0 },
            ..Interface::default()
        });
        holder(&mut app, &entries);
        close(&mut app);
        with_worlds(&[app.build()], |mut worlds| {
            let link = worlds.interfaces.parent(worlds.kind(0, asked.info));
            let expected = if root {
                InterfaceLink::Root
            } else {
                InterfaceLink::External
            };
            assert_eq!(link, expected);
            let causes = if root { ONLY } else { DOUBT };
            let answer = worlds.typed(0, asked.info, 0);
            assert_eq!(answer, seen(&[], open(causes)), "{symbol}, named {named}");
            // No table has the second slot, so no interface can hide it.
            let past = worlds.typed(0, asked.info, 4);
            assert_eq!(past, seen(&[], open(ONLY)));
            assert_eq!(worlds.typed(0, other.info, 0).targets.len(), 1);
            let (all, bound) = paths(&mut worlds, InterfaceKey::Guid(IUNKNOWN));
            assert_eq!((all.len(), bound), (2, open(ONLY)));
        });
    }
}

/// An interface can declare the GUID of another one, so an entry with that of
/// the root is the root or any type of the images that declares it, even when
/// the table names the root.
#[test]
fn a_type_with_the_guid_of_the_root_counts_beside_it() {
    for (declared, named) in [(false, false), (true, false), (true, true)] {
        let mut app = Package::new("app.bpl");
        let root = app.import("rtl.bpl", "@$xp$17System@IInterface");
        let asked = app.interface_type("IAsked", root, guid(1));
        if declared {
            app.interface_type("ISame", asked.cell, IUNKNOWN);
        }
        let method = app.method();
        let entry = held(&mut app, IUNKNOWN, if named { root } else { 0 }, method);
        holder(&mut app, &[entry]);
        close(&mut app);
        with_worlds(&[app.build()], |mut worlds| {
            let (found, bound) = paths(&mut worlds, InterfaceKey::Guid(guid(1)));
            assert_eq!(found.len(), usize::from(declared), "{named}");
            assert_eq!(bound, open(ONLY));
        });
    }
}

/// The line of an interface goes through the images. One that leaves them, or
/// that comes back to itself, or whose field an import fills, may lead to any
/// interface.
#[test]
fn the_line_of_an_interface_crosses_the_images_and_ends_at_a_cycle() {
    let mut lib = Package::new("lib.bpl");
    let root = lib.interface_type("IRoot", 0, IUNKNOWN);
    let base = lib.interface_type("IBase", root.cell, guid(1));
    lib.export("@$xp$9Lib@IBase", base.info);
    close(&mut lib);
    let mut app = Package::new("app.bpl");
    let given = app.import("lib.bpl", "@$xp$9Lib@IBase");
    let absent = app.import("core.bpl", "@$xp$10Core@IBase");
    let leaf = app.interface_type("ILeaf", given, guid(2));
    let lost = app.interface_type("ILost", absent, guid(3));
    app.align();
    let ring = app.interface_type("IRing", app.here(), guid(4));
    let filled = app.interface_type("IFill", 0, guid(5));
    // The kind and the length come before the name.
    app.import_again(filled.info + 2 + 5);
    let methods = [(); 4].map(|()| app.method());
    let mut first = None;
    for ((kind, last), &method) in [(leaf, 2), (lost, 3), (ring, 4), (filled, 5)]
        .into_iter()
        .zip(&methods)
    {
        let entry = held(&mut app, guid(last), kind.cell, method);
        let class = holder(&mut app, &[entry]);
        first.get_or_insert(class);
    }
    close(&mut app);
    with_worlds(&[lib.build(), app.build()], |mut worlds| {
        let known = |image, info, program| {
            InterfaceLink::Known(Supposing {
                fact: worlds.kind(image, info),
                program,
            })
        };
        assert_eq!(worlds.interfaces.types().len(), 6);
        for (image, kind, parent) in [
            (0, root, InterfaceLink::None),
            (0, base, known(0, root.info, NOTHING)),
            (1, leaf, known(0, base.info, GIVEN)),
            (1, lost, InterfaceLink::External),
            (1, ring, known(1, ring.info, NOTHING)),
            (1, filled, InterfaceLink::Invalid),
        ] {
            let id = worlds.kind(image, kind.info);
            assert_eq!(worlds.interfaces.parent(id), parent);
            assert_eq!(worlds.interfaces.info(id), at(image, kind.info));
        }
        let leaf = worlds.kind(1, leaf.info);
        assert_eq!(worlds.interfaces.guid(leaf), Some(guid(2)));
        // Only the first one descends from it, and the others may.
        assert_eq!(
            worlds.typed(0, base.info, 0),
            Seen {
                targets: vec![by("interface 0", 1, methods[0], first.unwrap())],
                bound: open(DOUBT),
                program: GIVEN,
            }
        );
    });
}

/// Only an import supposes that the image given is the one that will be
/// loaded. A GUID is the same contract wherever it is.
#[test]
fn an_interface_of_another_image_is_supposed_only_through_an_import() {
    for (case, program) in [
        // The line of the interface of the entry goes through an import.
        ("line", GIVEN),
        // The table names an interface of the other image, without a GUID.
        ("table", GIVEN),
        ("guid", NOTHING),
        // One of the two types with the GUID of the entry needs no import.
        ("either", NOTHING),
        ("either, the other way around", NOTHING),
    ] {
        let mut lib = Package::new("lib.bpl");
        let root = lib.interface_type("IRoot", 0, IUNKNOWN);
        let known = if case == "table" { [0; 16] } else { guid(1) };
        let base = lib.interface_type("IBase", root.cell, known);
        lib.export("@$xp$9Lib@IBase", base.info);
        close(&mut lib);
        let mut app = Package::new("app.bpl");
        let given = app.import("lib.bpl", "@$xp$9Lib@IBase");
        let (guid, kind) = match case {
            "line" => {
                let leaf = app.interface_type("ILeaf", given, guid(2));
                (guid(2), leaf.cell)
            }
            "table" => (known, given),
            "guid" => (known, 0),
            _ => {
                let twin = app.interface_type("IBase", 0, known);
                let mut parents = [given, twin.cell];
                if case != "either" {
                    parents.reverse();
                }
                for parent in parents {
                    app.interface_type("ILeaf", parent, guid(2));
                }
                (guid(2), 0)
            }
        };
        let method = app.method();
        let entry = held(&mut app, guid, kind, method);
        let class = holder(&mut app, &[entry]);
        close(&mut app);
        with_worlds(&[lib.build(), app.build()], |mut worlds| {
            assert_eq!(
                worlds.typed(0, base.info, 0),
                Seen {
                    targets: vec![by("interface 0", 1, method, class)],
                    bound: open(ONLY),
                    program,
                },
                "{case}"
            );
        });
    }
}

/// Each module that instantiates a generic interface has its own type. With no
/// GUID an entry is of the type of its own module and of no other.
#[test]
fn a_generic_interface_of_two_modules_is_two_interfaces() {
    let build = |module| {
        let mut package = Package::new(module);
        let root = package.interface_type("IRoot", 0, IUNKNOWN);
        let list = package.interface_type("IList<System.Integer>", root.cell, [0; 16]);
        let method = package.method();
        let entry = held(&mut package, [0; 16], list.cell, method);
        let class = holder(&mut package, &[entry]);
        close(&mut package);
        (package.build(), list, method, class)
    };
    let (one, list, method, class) = build("one.bpl");
    let (two, ..) = build("two.bpl");
    with_worlds(&[one, two], |mut worlds| {
        let names = [0, 1].map(|image| worlds.interfaces.name(worlds.kind(image, list.info)));
        assert_eq!(names[0], names[1]);
        for image in [0, 1] {
            let target = by("interface 0", image, method, class);
            let answer = worlds.typed(image, list.info, 0);
            assert_eq!(answer, seen(&[target], open(ONLY)));
        }
    });
}

/// The relocations and the file that hide classes hide their interface tables
/// too.
#[test]
fn classes_that_were_not_found_open_the_lists_of_the_interfaces() {
    let mut app = Package::new("app.bpl");
    app.damaged_relocations = true;
    let method = app.method();
    let class = app.class(Class {
        name: b"TObject",
        methods: &[method],
        ..Class::default()
    });
    close(&mut app);
    with_worlds(&[app.build()], |mut worlds| {
        let causes = [OpenCause::OtherModules, OpenCause::UnseenClasses];
        let answer = worlds.ask(Receiver::AnyInterface, 0);
        assert_eq!(answer, seen(&[], open(&causes)));
        let own = worlds.exactly(0, class, 0);
        assert_eq!(own, seen(&[vmt(0, method, class)], Bound::Closed));
    });
}

/// An answer about an interface does not depend on the questions before it,
/// and one that the quota cuts has the first targets of the whole list.
#[test]
fn an_answer_about_an_interface_depends_only_on_its_quota() {
    let files = [five_interfaces(false).0, five_interfaces(true).0];
    with_worlds(&files, |mut worlds| {
        let (classes, interfaces) = (worlds.classes, worlds.interfaces);
        let keys = interfaces.types().map(InterfaceKey::Type);
        let keys = keys.chain([guid(1), IUNKNOWN].map(InterfaceKey::Guid));
        let mut receivers: Vec<_> = keys.map(Receiver::Interface).collect();
        receivers.push(Receiver::AnyInterface);
        let questions: Vec<_> = receivers
            .into_iter()
            .flat_map(|receiver| [0, 4].map(|offset| (receiver, offset)))
            .collect();
        let new = || SlotReader::new(classes, interfaces, &mut Budget::default()).unwrap();
        let mut refused = 0;
        for &(receiver, offset) in questions.iter().chain(questions.iter().rev()) {
            let whole = worlds.ask(receiver, offset);
            let mut budget = Budget::default();
            let mut alone = new();
            let alone = alone.targets(receiver, offset, &mut budget).unwrap();
            let codes = |targets: &[(ImageVa, ImageVa, String)]| -> Vec<Va> {
                targets.iter().map(|(code, ..)| code.va).collect()
            };
            let own: Vec<_> = alone.targets.iter().map(|target| target.code).collect();
            assert_eq!(own, codes(&whole.targets));
            assert_eq!((alone.bound, alone.program), (whole.bound, whole.program));
            let most = budget.used().work;
            for work in (0..most).step_by((most as usize / 40).max(1)) {
                let mut budget = Budget::new(Limits {
                    work,
                    ..Limits::default()
                });
                let mut reader = new();
                let cut = reader.targets(receiver, offset, &mut budget).unwrap();
                assert!(matches!(cut.bound, Bound::Refused(_)));
                assert!(alone.targets.starts_with(cut.targets));
                refused += 1;
            }
        }
        assert!(refused > 100);
    });
}
