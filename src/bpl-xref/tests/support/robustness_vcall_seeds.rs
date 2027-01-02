//! A package of root classes and an application below it, with a call of
//! each form that `vcall` reads. The crate root that includes this module
//! declares `class_images` next to it.

use crate::class_images::{Class, Interface, Method, Package};

enum Code<'c> {
    Bytes(&'c [u8]),
    /// The opcode of an instruction and the address after it.
    Address(u8, u32),
    Call(u32),
}
use Code::{Address, Bytes, Call};

fn function(package: &mut Package, name: &str, pieces: &[Code<'_>]) -> u32 {
    package.align();
    let start = package.here();
    for piece in pieces {
        match *piece {
            Bytes(bytes) => {
                package.put(bytes);
            }
            Address(opcode, va) => {
                package.put(&[opcode]);
                package.pointer(va);
            }
            Call(target) => {
                package.put(&[0xe8]);
                let after = package.here() + 4;
                package.dword(target.wrapping_sub(after));
            }
        }
    }
    if !name.is_empty() {
        package.export(name, start);
    }
    start
}

fn guid(last: u8) -> [u8; 16] {
    let mut guid = [7; 16];
    guid[15] = last;
    guid
}

/// A jump through the slot of an import.
fn thunk(package: &mut Package, slot: u32) -> u32 {
    package.align();
    let start = package.put(&[0xff, 0x25]);
    package.pointer(slot);
    start
}

/// The package of the root classes, with an interface, its stubs and records.
pub fn library() -> Vec<u8> {
    let mut lib = Package::new("lib.bpl");
    build_library(&mut lib);
    lib.build()
}

fn build_library(lib: &mut Package) {
    let ret = lib.put(&[0xc3]);
    lib.export("@System@@AbstractError$qqrv", ret);
    let run = lib.method();
    lib.export("@Lib@TBase@Run$qqrv", run);
    let free = lib.method();
    lib.export("@Lib@TBase@Free$qqri", free);
    // push ebx; test dl, dl; je +8; add esp, -16; call over; ret
    let ctor = function(
        lib,
        "@Lib@TBase@$bctr$qqrv",
        &[Bytes(&[0x84, 0xd2, 0x74, 0x03, 0x83, 0xc4, 0xf0, 0xc3])],
    );
    let jump = lib.jump(&[0x83, 0xc0, 0xf8], run);
    let by_vmt = lib.put(&[
        0x83, 0xc0, 0xf8, 0x50, 0x8b, 0, 0x8b, 0, 0x87, 4, 0x24, 0xc3,
    ]);
    let methods = lib.table(&[jump, by_vmt, jump]);
    let unknown = lib.interface_type("IUnknown", 0, bpl_xref::interfaces::IUNKNOWN);
    let thing = lib.interface_type("IThing", unknown.cell, guid(1));
    lib.dispatch_type("IDrive", unknown.cell, guid(2));
    let interfaces = lib.interfaces(&[
        Interface {
            guid: guid(1),
            methods,
            ioffset: 8,
            kind: thing.cell,
            ..Interface::default()
        },
        Interface {
            guid: guid(2),
            ioffset: 12,
            getter: 0xff00_0010,
            ..Interface::default()
        },
    ]);
    let object = lib.class_type("TBase", 0);
    let param = [(0u8, object.cell, 0xfff8u16, "Value")];
    let method_table = lib.method_table(
        &[(run, "Run")],
        &[
            Method {
                name: "Create",
                code: ctor,
                flags: 3 << 3,
                index: 0,
                signature: Some((0, object.cell, &param)),
            },
            Method {
                name: "Free",
                code: free,
                flags: 0,
                index: 2,
                signature: Some((0, 0, &param)),
            },
        ],
    );
    let fields = lib.fields(&[(4, "Owner", object.cell)]);
    let base = lib.class(Class {
        name: b"TObject",
        interfaces,
        fields,
        method_table,
        size: 16,
        modern: true,
        inherited: &[free, free, run],
        methods: &[run, free, ret],
        ..Class::default()
    });
    lib.patch(object.info + 2 + 5, base.vmt);
    lib.class(Class {
        name: b"TObject",
        modern: true,
        ..Class::default()
    });
    lib.export("@Lib@TBase@", base.vmt);
}

/// An application with classes below those of [`library`] and a call of each
/// form.
pub fn application() -> Vec<u8> {
    let mut app = Package::new("app.bpl");
    let base_slot = app.import("lib.bpl", "@Lib@TBase@");
    let ctor_slot = app.import("lib.bpl", "@Lib@TBase@$bctr$qqrv");
    let abstract_slot = app.import("lib.bpl", "@System@@AbstractError$qqrv");
    let run_slot = app.import("lib.bpl", "@Lib@TBase@Run$qqrv");
    let ctor_thunk = thunk(&mut app, ctor_slot);
    let abstract_thunk = thunk(&mut app, abstract_slot);
    let run_thunk = thunk(&mut app, run_slot);
    let own = [(); 4].map(|()| app.method());
    app.export("@App@TLeaf@Go$qqrv", own[1]);

    let jump = app.jump(&[0x83, 0xc0, 0xf4], own[2]);
    let table = app.table(&[jump, run_thunk, abstract_thunk, jump]);
    let kind = app.interface_type("IWidget", 0, guid(3));
    let interfaces = app.interfaces(&[Interface {
        guid: guid(3),
        methods: table,
        ioffset: 12,
        kind: kind.cell,
        ..Interface::default()
    }]);

    let root = app.class(Class {
        name: b"TObject",
        modern: true,
        methods: &own[..3],
        ..Class::default()
    });
    let info = app.class_type("TLeaf", 0);
    let param = [(2u8, info.cell, 2u16, "Other"), (8, 0, 0xfffc, "Count")];
    let method_table = app.method_table(
        &[(own[1], "Go")],
        &[
            Method {
                name: "Create",
                code: own[0],
                flags: 3 << 3,
                index: 0,
                signature: Some((0, info.cell, &param)),
            },
            Method {
                name: "Draw",
                code: own[1],
                flags: 1 << 3,
                index: -4,
                signature: Some((2, 0, &param)),
            },
        ],
    );
    let fields = app.fields(&[(4, "Next", info.cell), (8, "Base", base_slot)]);
    let leaf = app.class(Class {
        name: b"TLeaf",
        parent: root.cell,
        interfaces,
        fields,
        method_table,
        size: 24,
        modern: true,
        methods: &[own[3], abstract_thunk, own[0]],
        ..Class::default()
    });
    app.patch(info.info + 2 + 5, leaf.vmt);
    app.export("@App@TLeaf@", leaf.vmt);
    let below = app.class(Class {
        name: b"TBelow",
        parent: base_slot,
        modern: true,
        methods: &[run_thunk, own[2], own[3]],
        ..Class::default()
    });
    app.export("@App@TBelow@", below.vmt);

    const TABLE: &[u8] = &[0x8b, 0x10];
    const BY_EDX: &[u8] = &[0xff, 0x52, 4];
    const RET: &[u8] = &[0xc3];
    let ctor = function(
        &mut app,
        "@App@TLeaf@$bctr$qqrv",
        &[Bytes(&[0x84, 0xd2, 0x74, 0x03, 0x83, 0xc4, 0xf0, 0xc3])],
    );
    let codes: Vec<Vec<Code<'_>>> = vec![
        vec![Bytes(TABLE), Bytes(BY_EDX), Bytes(RET)],
        vec![Address(0xba, leaf.vmt), Bytes(BY_EDX), Bytes(RET)],
        // Two VMTs by two paths.
        vec![
            Bytes(&[0x85, 0xc0]),
            Address(0xba, root.vmt),
            Bytes(&[0x74, 5]),
            Address(0xba, leaf.vmt),
            Bytes(BY_EDX),
            Bytes(RET),
        ],
        // A class reference.
        vec![
            Address(0xb8, below.vmt),
            Bytes(&[0x8b, 0x08, 0xff, 0x51, 4, 0xc3]),
        ],
        // A constructor with a constant VMT, then virtual calls of the object.
        vec![
            Bytes(&[0xb2, 0x01]),
            Address(0xb8, leaf.vmt),
            Call(ctor),
            Bytes(&[0x8b, 0xd8, 0x8b, 0x13, 0xff, 0x12, 0x8b, 0x13]),
            Bytes(&[0xff, 0x52, 8]),
            Bytes(RET),
        ],
        // The same of a constructor of the other module.
        vec![
            Bytes(&[0xb2, 0x01]),
            Address(0xa1, base_slot),
            Call(ctor_thunk),
            Bytes(&[0x8b, 0xd8, 0x8b, 0x03, 0xff, 0x50, 0xfc, 0xc3]),
        ],
        // A method pointer.
        vec![Bytes(&[0x8b, 0x43, 0x0c, 0xff, 0x53, 0x08, 0xc3])],
        // An interface.
        vec![Bytes(&[
            0x8b, 0x43, 0x04, 0x8b, 0x08, 0x50, 0xff, 0x51, 0x0c, 0xc3,
        ])],
        // Negative and large offsets, a slot of the stack and of the frame.
        vec![Bytes(&[0x8b, 0x10, 0xff, 0x52, 0xb4, 0xc3])],
        vec![Bytes(&[0x8b, 0x10, 0xff, 0x92, 0, 0x10, 0, 0, 0xc3])],
        vec![Bytes(&[0xff, 0x30, 0x5a, 0xff, 0x52, 4, 0xc3])],
        vec![Bytes(&[
            0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08, 0x8b, 0x10, 0xff, 0x52, 4, 0x8b, 0x45, 0x08, 0x8b,
            0x10, 0xff, 0x12, 0x5d, 0xc3,
        ])],
        // A loop over a list of objects.
        vec![Bytes(&[
            0x8b, 0x03, 0x8b, 0x10, 0xff, 0x52, 4, 0x8b, 0x5b, 0x04, 0x85, 0xdb, 0x75, 0xf2, 0xc3,
        ])],
        // A table loaded twice and a call of a register.
        vec![Bytes(&[0x8b, 0x10, 0x8b, 0x4a, 0x04, 0xff, 0xd1, 0xc3])],
        // A constructed object kept across a call.
        vec![
            Address(0xb8, leaf.vmt),
            Bytes(&[0x8b, 0xf0]),
            Call(own[0]),
            Bytes(&[0x8b, 0x16, 0xff, 0x52, 4, 0xc3]),
        ],
        // The VMT of a class of the other module, by its import.
        vec![
            Bytes(&[0x8b]),
            Address(0x15, base_slot),
            Bytes(BY_EDX),
            Bytes(RET),
        ],
        // The VMT of a class kept in a register across a call.
        vec![
            Address(0xbe, leaf.vmt),
            Call(own[0]),
            Bytes(&[0xff, 0x56, 4, 0xc3]),
        ],
        vec![
            Address(0xbe, leaf.vmt),
            Call(run_thunk),
            Bytes(&[0xff, 0x56, 4, 0xc3]),
        ],
        // A call through a cell of the other module.
        vec![Bytes(&[0xff, 0x15]), Address(0x90, run_slot), Bytes(RET)],
    ];
    for (at, code) in codes.iter().enumerate() {
        function(&mut app, &format!("@App@F{at}$qqrv"), code);
    }
    app.class(Class {
        name: b"TObject",
        modern: true,
        ..Class::default()
    });
    app.build()
}
