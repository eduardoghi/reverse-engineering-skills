//! What the function writes over what the files declare of an object.

use super::received::{BODY, Passing};
use super::typed::{Cells, Kind, Shapes, cast_to, shapes};
use super::*;
use crate::cfg::CfgResource;
use crate::class_images::SECTIONS;
use crate::locate::Exhaustion;

/// `mov eax, [cell]`, `mov dl, 1` and `mov ecx, [cell]`.
const EAX_CELL: u8 = 0xa1;
const NEW: Code<'static> = Bytes(&[0xb2, 1]);
const ECX: Code<'static> = Bytes(&[0x8b]);
const ECX_CELL: u8 = 0x0d;
/// `mov dword [eax], address`.
const PUT: Code<'static> = Bytes(&[0xc7]);
fn method(code: impl Fn(&Cells) -> Vec<Code<'static>>) -> Shapes {
    shapes(Kind::default(), code)
}

fn assert_denied(name: &str, code: impl Fn(&Cells) -> Vec<Code<'static>>) {
    let seen = method(code).answer(&VcallOptions::default());
    assert_eq!((seen.level, seen.form), ("candidate", "object"), "{name}");
    assert_eq!(seen.missing, ["object-type"], "{name}");
    assert!(seen.assumed.is_empty(), "{name}: {:?}", seen.assumed);
}

/// The answer rests on `assumed` and has the second methods of `classes`.
fn assert_kept(
    name: &str,
    assumed: &[&str],
    classes: &[usize],
    code: impl Fn(&Cells) -> Vec<Code<'static>>,
) {
    let made = method(code);
    let seen = made.answer(&VcallOptions::default());
    assert_eq!((seen.level, seen.form), ("conditional", "object"), "{name}");
    assert_eq!(seen.assumed, assumed, "{name}");
    let rows: Vec<_> = classes.iter().map(|&at| made.row(at)).collect();
    assert_eq!(seen.rows, rows, "{name}");
}

/// `mov dword [eax], address`.
fn put_table(address: u32) -> [Code<'static>; 2] {
    [PUT, Address(0, address)]
}

#[test]
fn a_table_of_another_class_denies_the_class_of_the_object() {
    let after = |first: &[Code<'static>]| [first, &[TABLE, BY_EDX, RET]].concat();
    assert_denied("an address", |cells| after(&put_table(cells.vmts[2])));
    assert_denied("a register", |cells| {
        // mov ecx, address; mov [eax], ecx
        after(&[Address(0xb9, cells.vmts[2]), Bytes(&[0x89, 0x08])])
    });
    assert_denied("what a cell that nothing writes has", |cells| {
        // mov [eax], ecx
        after(&[ECX, Address(ECX_CELL, cells.other), Bytes(&[0x89, 0x08])])
    });
    assert_denied("xchg", |cells| {
        // xchg [eax], ecx
        after(&[ECX, Address(ECX_CELL, cells.other), Bytes(&[0x87, 0x08])])
    });
    assert_denied("a copy of the object", |cells| {
        // mov ecx, eax; mov dword [ecx], address
        after(&[Bytes(&[0x8b, 0xc8, 0xc7]), Address(1, cells.vmts[2])])
    });
    assert_denied("a copy in the frame", |cells| {
        // push ebp; mov ebp, esp; push eax; mov ecx, [ebp-4]; mov dword [ecx], address
        let copy = Bytes(&[0x55, 0x8b, 0xec, 0x50, 0x8b, 0x4d, 0xfc, 0xc7]);
        let leave = Bytes(&[0x8b, 0xe5, 0x5d]);
        let write = Address(1, cells.vmts[2]);
        vec![copy, write, TABLE, BY_EDX, leave, RET]
    });
    assert_denied("a displacement added and taken", |cells| {
        // lea ecx, [eax+8]; mov dword [ecx-8], address
        let place = Bytes(&[0x8d, 0x48, 8, 0xc7, 0x41]);
        after(&[place, Address(0xf8, cells.vmts[2])])
    });
    assert_denied("both of two ways", |cells| {
        // test edx, edx; je to the second write; the first one; jmp past the second one
        let [put, address] = put_table(cells.vmts[2]);
        let over = Bytes(&[0xeb, 6]);
        after(&[
            Bytes(&[0x85, 0xd2, 0x74, 8]),
            put,
            address,
            over,
            put,
            address,
        ])
    });
    assert_denied("other writes between", |cells| {
        // push ecx; mov [eax+4], ecx; pop ecx
        let [put, address] = put_table(cells.vmts[2]);
        after(&[put, address, Bytes(&[0x51, 0x89, 0x48, 4, 0x59])])
    });
    assert_denied("writes in the frame between", |cells| {
        // push ebp; mov ebp, esp; push ecx; the write; mov [ebp-4], ecx; mov [esp], ecx; pushad;
        // add esp, 32
        let [put, address] = put_table(cells.vmts[2]);
        let own = Bytes(&[0x89, 0x4d, 0xfc, 0x89, 0x0c, 0x24, 0x60, 0x83, 0xc4, 0x20]);
        let first = [Bytes(&[0x55, 0x8b, 0xec, 0x51]), put, address, own];
        [&first[..], &[TABLE, BY_EDX, Bytes(&[0x59, 0x5d]), RET]].concat()
    });
    assert_denied("a new object", |cells| {
        let new = [NEW, Address(EAX_CELL, cells.square), Call(cells.create)];
        after(&[&new[..], &put_table(cells.vmts[2])].concat())
    });
    assert_denied("a loop between", |cells| {
        // dec ecx; jne to it
        let [put, address] = put_table(cells.vmts[2]);
        after(&[put, address, Bytes(&[0x49, 0x75, 0xfd])])
    });
    assert_denied("a table that was there before", |cells| {
        let [put, address] = put_table(cells.vmts[2]);
        after(&[put, Address(0, cells.vmts[0]), put, address])
    });
}

#[test]
fn a_write_that_does_not_deny_the_class_keeps_the_answer() {
    let after = |first: &[Code<'static>]| [first, &[TABLE, BY_EDX, RET]].concat();
    let kept = |name, code: &dyn Fn(&Cells) -> Vec<Code<'static>>| {
        assert_kept(name, &["declared-types"], &[0, 1], code);
    };
    kept("its own table", &|cells| after(&put_table(cells.vmts[0])));
    kept("the table of a class below", &|cells| {
        after(&put_table(cells.vmts[1]))
    });
    kept("after the table was read", &|cells| {
        let [put, address] = put_table(cells.vmts[2]);
        vec![TABLE, put, address, BY_EDX, RET]
    });
    kept("a field", &|cells| {
        // mov dword [eax+4], address
        after(&[Bytes(&[0xc7, 0x40]), Address(4, cells.vmts[2])])
    });
    kept("an object of which nothing is known", &|cells| {
        // mov dword [ecx], address
        after(&[PUT, Address(1, cells.vmts[2])])
    });
    kept("an address of no table", &|cells| {
        after(&put_table(cells.start))
    });
    kept("a value of which nothing is known", &|_| {
        // mov [eax], ecx
        after(&[Bytes(&[0x89, 0x08])])
    });
    kept("half of the table", &|_| {
        // mov word [eax], 0x1234
        after(&[Bytes(&[0x66, 0xc7, 0x00, 0x34, 0x12])])
    });
    kept("half of a table", &|cells| {
        // mov [eax], cx
        let half = Bytes(&[0x66, 0x89, 0x08]);
        after(&[ECX, Address(ECX_CELL, cells.other), half])
    });
    kept("a number that no relocation says to be an address", &|_| {
        // mov dword [eax], 0x401000
        after(&[Bytes(&[0xc7, 0x00, 0x00, 0x10, 0x40, 0x00])])
    });
    kept("one of two ways", &|cells| {
        // test edx, edx; je past the write
        let [put, address] = put_table(cells.vmts[2]);
        after(&[Bytes(&[0x85, 0xd2, 0x74, 6]), put, address])
    });
    kept("a table that is given back", &|cells| {
        // mov ecx, [eax]; the write; mov [eax], ecx
        let [put, address] = put_table(cells.vmts[2]);
        after(&[Bytes(&[0x8b, 0x08]), put, address, Bytes(&[0x89, 0x08])])
    });
    kept("the own table after another one", &|cells| {
        let [put, address] = put_table(cells.vmts[2]);
        after(&[put, address, put, Address(0, cells.vmts[0])])
    });
    kept("a write that may be to the same place", &|cells| {
        // mov [ecx], edx
        let [put, address] = put_table(cells.vmts[2]);
        after(&[put, address, Bytes(&[0x89, 0x11])])
    });
    kept("a write of part of the table", &|cells| {
        // mov byte [eax+3], 0
        let [put, address] = put_table(cells.vmts[2]);
        after(&[put, address, Bytes(&[0xc6, 0x40, 3, 0])])
    });
    kept("a write that may not happen", &|cells| {
        // mov ecx, [cell]; mov edx, eax; xor eax, eax; cmpxchg [edx], ecx; mov eax, edx
        let maybe = Bytes(&[0x8b, 0xd0, 0x33, 0xc0, 0x0f, 0xb1, 0x0a, 0x8b, 0xc2]);
        after(&[ECX, Address(ECX_CELL, cells.other), maybe])
    });
    kept("a path that ends", &|cells| {
        // test edx, edx; je past the write; write; ret
        let [put, address] = put_table(cells.vmts[2]);
        after(&[Bytes(&[0x85, 0xd2, 0x74, 7]), put, address, RET])
    });
    let assumed = ["abi-assumed", "declared-types"];
    assert_kept("a way of a loop", &assumed, &[0, 1], |cells| {
        // The second turn reads what the first one wrote. mov ebx, eax; mov edx, [ebx];
        // mov eax, ebx; call [edx+4]; mov dword [ebx], address; jmp to the first load
        vec![
            Bytes(&[0x8b, 0xd8, 0x8b, 0x13, 0x8b, 0xc3]),
            BY_EDX,
            Bytes(&[0xc7]),
            Address(3, cells.vmts[2]),
            Bytes(&[0xeb, 0xf1]),
        ]
    });
}

/// A write through ESP is one as any other.
#[test]
fn a_write_by_the_stack_that_may_reach_the_table_keeps_the_answer() {
    let kept = |name, before: Code<'static>, write: &dyn Fn(u32) -> [Code<'static>; 2]| {
        assert_kept(name, &["declared-types"], &[0, 1], |cells| {
            // mov ecx, esp; the write of another table; `before`; `write`; mov esp, ecx
            let [put, address] = put_table(cells.vmts[2]);
            let [own, table] = write(cells.vmts[0]);
            let back = Bytes(&[0x8b, 0xe1]);
            let first = [Bytes(&[0x8b, 0xcc]), put, address, before, own, table, back];
            [&first[..], &[TABLE, BY_EDX, RET]].concat()
        });
    };
    // lea esp, [eax+4]; push address
    kept("push", Bytes(&[0x8d, 0x60, 4]), &|table| {
        [Bytes(&[]), Address(0x68, table)]
    });
    // mov esp, eax; mov dword [esp], address
    kept("a store", Bytes(&[0x8b, 0xe0]), &|table| {
        [Bytes(&[0xc7, 0x04]), Address(0x24, table)]
    });
    // mov dword [esp+4], address, where the caller can have the object
    kept("above the frame", Bytes(&[]), &|table| {
        [Bytes(&[0xc7, 0x44, 0x24]), Address(4, table)]
    });
}

/// What holds only under a hypothesis denies nothing.
#[test]
fn a_write_that_rests_on_a_hypothesis_keeps_the_answer() {
    let assumed = ["abi-assumed", "declared-types"];
    assert_kept("the object", &assumed, &[0, 1], |cells| {
        // push ebx; mov ebx, eax; call; mov dword [ebx], address; mov eax, ebx
        let write = [Bytes(&[0xc7]), Address(3, cells.vmts[2])];
        let first = [Bytes(&[0x53, 0x8b, 0xd8]), Call(cells.start)];
        let last = [Bytes(&[0x8b, 0xc3]), TABLE, BY_EDX, Bytes(&[0x5b]), RET];
        [&first[..], &write, &last].concat()
    });
    assert_kept("the table", &["declared-types"], &[1], |cells| {
        // push ebx; mov ebx, address; call; a new object; mov [eax], ebx
        let table = Address(0xbb, cells.vmts[2]);
        let first = [Bytes(&[0x53]), table, Call(cells.start), NEW];
        let new = [Address(EAX_CELL, cells.square), Call(cells.create)];
        let last = [Bytes(&[0x89, 0x18]), TABLE, BY_EDX, Bytes(&[0x5b]), RET];
        [&first[..], &new, &last].concat()
    });
}

/// A cell that something can write may not have what the file says.
#[test]
fn a_table_of_a_cell_that_can_change_keeps_the_answer() {
    let made = method(|cells| {
        // mov ecx, [cell]; mov [eax], ecx
        let write = [Address(ECX_CELL, cells.other), Bytes(&[0x89, 0x08])];
        [&[ECX][..], &write, &[TABLE, BY_EDX, RET]].concat()
    });
    let level = |flags: u32| {
        let change = |_: &Shapes, file: &mut [u8]| put32(file, SECTIONS + 36, flags);
        made.with(change).0.level
    };
    assert_eq!(level(0x6000_0020), "candidate");
    assert_eq!(level(0xe000_0020), "conditional");
}

/// `mov eax, [eax+8]`, the field of `TShape` that has a `TOther`.
const FIELD: Code<'static> = Bytes(&[0x8b, 0x40, 8]);

#[test]
fn a_table_denies_the_class_of_what_is_in_a_field() {
    assert_denied("of what the field has", |cells| {
        // mov ecx, [eax+8]; mov dword [ecx], address
        let [put, address] = [Bytes(&[0x8b, 0x48, 8, 0xc7]), Address(1, cells.vmts[0])];
        vec![put, address, FIELD, TABLE, BY_EDX, RET]
    });
    assert_denied("of the object", |cells| {
        let [put, address] = put_table(cells.vmts[2]);
        vec![put, address, FIELD, TABLE, BY_EDX, RET]
    });
}

/// The table of an object that the function puts in a field may have been
/// changed before, so the class of that object says nothing of the field.
#[test]
fn an_object_put_in_a_field_keeps_the_class_of_the_field() {
    let assumed = ["declared-types", "published-field"];
    let kept = |name, code: &dyn Fn(&Cells) -> Vec<Code<'static>>| {
        assert_kept(name, &assumed, &[2], code);
    };
    kept("a new object of another class", &|cells| {
        // push ebx; mov ebx, eax; a new object; mov [ebx+8], eax; mov eax, [ebx+8]
        let new = [NEW, Address(EAX_CELL, cells.square), Call(cells.create)];
        let first = [&[Bytes(&[0x53, 0x8b, 0xd8])][..], &new].concat();
        let store = Bytes(&[0x89, 0x43, 8, 0x8b, 0x43, 8]);
        [&first[..], &[store, TABLE, BY_EDX, Bytes(&[0x5b]), RET]].concat()
    });
    kept("an object that the file has", &|cells| {
        // mov dword [eax+8], address, of a dword with the table of TSquare
        let put = [Bytes(&[0xc7, 0x40]), Address(8, cells.square)];
        [&put[..], &[FIELD, TABLE, BY_EDX, RET]].concat()
    });
    kept("after the table of another one was written", &|cells| {
        // mov ecx, [eax+8]; mov dword [ecx], address; mov [eax+8], edx
        let [put, address] = [Bytes(&[0x8b, 0x48, 8, 0xc7]), Address(1, cells.vmts[0])];
        let other = Bytes(&[0x89, 0x50, 8]);
        vec![put, address, other, FIELD, TABLE, BY_EDX, RET]
    });
    kept("before the table of another one is written", &|cells| {
        // mov ecx, [eax+8]; mov [eax+8], edx; mov dword [ecx], address
        let put = Bytes(&[0x8b, 0x48, 8, 0x89, 0x50, 8, 0xc7]);
        vec![put, Address(1, cells.vmts[0]), FIELD, TABLE, BY_EDX, RET]
    });
    kept("a push in the field", &|cells| {
        // mov ecx, [eax+8]; mov dword [ecx], address; mov ecx, esp; lea esp, [eax+12]; push edx;
        // mov esp, ecx
        let [put, address] = [Bytes(&[0x8b, 0x48, 8, 0xc7]), Address(1, cells.vmts[0])];
        let push = Bytes(&[0x8b, 0xcc, 0x8d, 0x60, 12, 0x52, 0x8b, 0xe1]);
        vec![put, address, push, FIELD, TABLE, BY_EDX, RET]
    });
}

/// A routine that is called after the write may give the table back.
#[test]
fn a_call_after_the_write_keeps_the_answer() {
    let made = method(|cells| {
        // push ebx; mov ebx, eax; mov dword [ebx], address; call; mov eax, ebx
        let first = Bytes(&[0x53, 0x8b, 0xd8, 0xc7]);
        let call = [Address(3, cells.vmts[2]), Call(cells.cast)];
        let last = [Bytes(&[0x8b, 0xc3]), TABLE, BY_EDX, Bytes(&[0x5b]), RET];
        [&[first][..], &call, &last].concat()
    });
    let seen = made.answer(&VcallOptions::default());
    assert_eq!((seen.level, seen.form), ("conditional", "object"));
    assert_eq!(seen.rows, [made.row(0), made.row(1)]);
}

/// What a caller writes in the object that it passes denies the class that it
/// says to pass.
#[test]
fn a_caller_that_writes_another_table_takes_the_type_away() {
    for (other, denied) in [(false, false), (true, true)] {
        let mut made = Passing::new();
        let (start, site) = made.unnamed(&BODY);
        let (leaf, base) = (made.app.leaf, made.app.base);
        let [load, of, cast, ..] = cast_to(leaf.cell, made.cast);
        let [put, address] = put_table(if other { base.vmt } else { leaf.vmt });
        made.app
            .function(&[load, of, cast, put, address, Call(start), RET]);
        let seen = made.answer(site);
        if denied {
            made.assert_any(&seen);
        } else {
            assert_eq!((seen.level, seen.missing.len()), ("conditional", 0));
            assert_eq!(seen.rows, [made.app.row(2, leaf)]);
        }
    }
}

/// The callers found are not all when one of them calls the function by an address that it computes.
#[test]
fn a_caller_that_calls_by_a_register_takes_the_type_away() {
    for past in [0, 1] {
        let mut made = Passing::new();
        let (start, site) = made.unnamed(&BODY);
        let leaf = made.app.leaf;
        let [load, of, cast, ..] = cast_to(leaf.cell, made.cast);
        let number = (start - 1 + past).to_le_bytes();
        // mov ecx, number; inc ecx; call ecx
        let by_register = [Bytes(&[0xb9]), Bytes(&number), Bytes(&[0x41, 0xff, 0xd1])];
        let code = [&by_register[..], &[load, of, cast, Call(start), RET]].concat();
        made.app.function(&code);
        let seen = made.answer(site);
        if past == 0 {
            assert_eq!(
                (seen.level, &seen.missing[..]),
                ("candidate", &["every-caller"][..])
            );
        } else {
            assert_eq!((seen.level, seen.missing.len()), ("conditional", 0));
        }
    }
}

/// The address can be in the frame of the caller, or the call can have the prefix of one that keeps
/// its bounds.
#[test]
fn a_caller_that_calls_by_its_frame_takes_the_type_away() {
    let calls: [&'static [u8]; 4] = [
        // mov [ebp-4], ecx; call [ebp-4]
        &[0x89, 0x4d, 0xfc, 0xff, 0x55, 0xfc],
        // The same with a displacement of four bytes.
        &[0x89, 0x4d, 0xfc, 0xff, 0x95, 0xfc, 0xff, 0xff, 0xff],
        // bnd call ecx
        &[0xf2, 0xff, 0xd1],
        // mov [ebp-4], ecx; call [ebp-8], of which nothing is known
        &[0x89, 0x4d, 0xfc, 0xff, 0x55, 0xf8],
    ];
    for (at, call) in calls.into_iter().enumerate() {
        let mut made = Passing::new();
        let (start, site) = made.unnamed(&BODY);
        let leaf = made.app.leaf;
        let [load, of, cast, ..] = cast_to(leaf.cell, made.cast);
        let number = (start - 1).to_le_bytes();
        // push ebp; mov ebp, esp; push eax; push eax; mov ecx, number; inc ecx
        let first = [Bytes(&[0x55, 0x8b, 0xec, 0x50, 0x50, 0xb9]), Bytes(&number)];
        let by = [Bytes(&[0x41]), Bytes(call)];
        let last = [load, of, cast, Call(start), Bytes(&[0x8b, 0xe5, 0x5d]), RET];
        made.app.function(&[&first[..], &by, &last].concat());
        let seen = made.answer(site);
        let level = if at == 3 { "conditional" } else { "candidate" };
        assert_eq!(seen.level, level, "{at}: {seen:?}");
    }
}

/// One that is too long to be read may call it that way. The answer is then the one without the
/// callers, and the run says what was left unread.
#[test]
fn a_caller_that_is_too_long_to_be_read_leaves_the_answer_cut() {
    for (nops, is_cut) in [(4000, false), (4096, true)] {
        let mut made = Passing::new();
        let (start, site) = made.unnamed(&BODY);
        let leaf = made.app.leaf;
        let [load, of, cast, ..] = cast_to(leaf.cell, made.cast);
        let before = vec![0x90; nops];
        // xor ecx, ecx; call ecx
        let by_register = Bytes(&[0x31, 0xc9, 0xff, 0xd1]);
        let code = [
            Bytes(&before),
            by_register,
            load,
            of,
            cast,
            Call(start),
            RET,
        ];
        made.app.function(&code);
        let file = made.app.package.build();
        let run = ask(&[&file], &[site], &VcallOptions::default());
        let seen = run.answers[0].as_ref().unwrap();
        let cause = Exhaustion::Cfg(CfgResource::Instructions);
        if is_cut {
            assert_eq!(seen.level, "candidate");
            assert_eq!(run.report.unread.quotas, [(cause, 1)]);
        } else {
            assert_eq!((seen.level, seen.missing.len()), ("conditional", 0));
            assert_eq!(run.report.unread.sites, 0);
        }
    }
}
