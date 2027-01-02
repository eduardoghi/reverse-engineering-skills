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
pub(super) fn method(code: impl Fn(&Cells) -> Vec<Code<'static>>) -> Shapes {
    shapes(Kind::default(), code)
}

/// Nothing gives the class, and the answer says which code contradicts it.
fn assert_denied(name: &str, code: impl Fn(&Cells) -> Vec<Code<'static>>) {
    assert_untyped(name, 1, code);
}

/// Nothing gives the class, and the code is not certain to contradict it.
fn assert_perhaps_denied(name: &str, code: impl Fn(&Cells) -> Vec<Code<'static>>) {
    assert_untyped(name, 0, code);
}

fn assert_untyped(name: &str, conflicts: usize, code: impl Fn(&Cells) -> Vec<Code<'static>>) {
    let made = method(code);
    let seen = made.answer(&VcallOptions::default());
    assert_eq!(seen.conflicts.len(), conflicts, "{name}");
    let is_possible = made
        .text(false)
        .contains(" (possible, not certain on every way)\n");
    assert_eq!(is_possible, conflicts == 0, "{name}");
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
pub(super) fn put_table(address: u32) -> [Code<'static>; 2] {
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
    assert_denied("a displacement added to a new object", |cells| {
        // lea ecx, [eax+8]; mov dword [ecx-8], address
        let new = [NEW, Address(EAX_CELL, cells.square), Call(cells.create)];
        let place = Bytes(&[0x8d, 0x48, 8, 0xc7, 0x41]);
        after(&[&new[..], &[place, Address(0xf8, cells.vmts[2])]].concat())
    });
    assert_denied("a number taken from the address", |cells| {
        // mov ecx, eax; sub ecx, 8; mov dword [ecx+8], address
        let place = Bytes(&[0x8b, 0xc8, 0x83, 0xe9, 8, 0xc7, 0x41]);
        after(&[place, Address(8, cells.vmts[2])])
    });
    assert_denied("the table of a class below in a new object", |cells| {
        let new = [NEW, Address(EAX_CELL, cells.shape), Call(cells.create)];
        after(&[&new[..], &put_table(cells.vmts[1])].concat())
    });
    assert_denied("after many writes elsewhere", |cells| {
        // Forty times mov [edx], ecx.
        let [put, address] = put_table(cells.vmts[2]);
        let many = [Bytes(&[0x89, 0x0a]); 40];
        after(&[&many[..], &[put, address]].concat())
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
    assert_denied("a write in the frame, whose address got out", |cells| {
        // push ebp; mov ebp, esp; push ecx; lea ecx, [ebp-4]; mov [eax+4], ecx; the write;
        // mov [ebp-4], ecx
        let out = Bytes(&[0x55, 0x8b, 0xec, 0x51, 0x8d, 0x4d, 0xfc, 0x89, 0x48, 4]);
        let [put, address] = put_table(cells.vmts[2]);
        let own = Bytes(&[0x89, 0x4d, 0xfc]);
        let last = [TABLE, BY_EDX, Bytes(&[0x59, 0x5d]), RET];
        [&[out, put, address, own][..], &last].concat()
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

/// What the files declare of the object ends with any write there that is not known to put a table
/// that it can have.
#[test]
fn anything_else_in_the_place_of_the_table_denies_the_class_of_the_object() {
    let after = |first: &[Code<'static>]| [first, &[TABLE, BY_EDX, RET]].concat();
    assert_denied("an address of no table", |cells| {
        after(&put_table(cells.start))
    });
    assert_perhaps_denied("a value that the function calculates", |_| {
        // lea ecx, [ecx+edx]; mov [eax], ecx
        after(&[Bytes(&[0x8d, 0x0c, 0x11, 0x89, 0x08])])
    });
    assert_perhaps_denied("half of a dword", |_| {
        // mov word [eax], 0x1234
        after(&[Bytes(&[0x66, 0xc7, 0x00, 0x34, 0x12])])
    });
    assert_perhaps_denied("half of a table", |cells| {
        // mov [eax], cx
        let half = Bytes(&[0x66, 0x89, 0x08]);
        after(&[ECX, Address(ECX_CELL, cells.other), half])
    });
    assert_perhaps_denied("the last byte, after the own table", |cells| {
        // mov byte [eax+3], 0
        let [put, address] = put_table(cells.vmts[2]);
        after(&[put, address, Bytes(&[0xc6, 0x40, 3, 0])])
    });
    assert_perhaps_denied("from the byte before", |_| {
        // mov [eax-1], ecx
        after(&[Bytes(&[0x89, 0x48, 0xff])])
    });
    assert_perhaps_denied("the last byte, by an address after it", |_| {
        // lea ecx, [eax+4]; mov byte [ecx-1], 0
        after(&[Bytes(&[0x8d, 0x48, 4, 0xc6, 0x41, 0xff, 0])])
    });
    assert_perhaps_denied(
        "a table that was read from an object that lost its own",
        |cells| {
            // push ebx; mov ebx, eax; a new object; mov dword [eax], address; mov ecx, [eax];
            // mov [ebx], ecx; mov eax, ebx
            let new = [NEW, Address(EAX_CELL, cells.square), Call(cells.create)];
            let [put, address] = put_table(cells.vmts[2]);
            let copy = Bytes(&[0x8b, 0x08, 0x89, 0x0b, 0x8b, 0xc3]);
            let last = [put, address, copy, TABLE, BY_EDX, Bytes(&[0x5b]), RET];
            [&[Bytes(&[0x53, 0x8b, 0xd8])][..], &new, &last].concat()
        },
    );
    assert_perhaps_denied("the same, in code that comes after the read", |cells| {
        // As above, with a jump over mov eax, ebx, the read, pop ebx and ret, and one back.
        let new = [NEW, Address(EAX_CELL, cells.square), Call(cells.create)];
        let read = [Bytes(&[0xeb, 9, 0x8b, 0xc3]), TABLE, BY_EDX];
        let [put, address] = put_table(cells.vmts[2]);
        let copy = Bytes(&[0x8b, 0x08, 0x89, 0x0b, 0xeb, 0xeb]);
        let last = [Bytes(&[0x5b]), RET, put, address, copy];
        [&[Bytes(&[0x53, 0x8b, 0xd8])][..], &new, &read, &last].concat()
    });
    assert_denied("a number that no relocation says to be an address", |_| {
        // mov dword [eax], 0x401000
        after(&[Bytes(&[0xc7, 0x00, 0x00, 0x10, 0x40, 0x00])])
    });
    assert_denied("a number, after a load that can have a table", |_| {
        // mov ecx, [edx+ebx*4]; mov dword [eax], 0
        after(&[Bytes(&[0x8b, 0x0c, 0x9a, 0xc7, 0x00, 0, 0, 0, 0])])
    });
    assert_denied("a number, with the table at hand", |cells| {
        // mov ecx, address; mov dword [eax], 0
        let zero = Bytes(&[0xc7, 0x00, 0, 0, 0, 0]);
        after(&[Address(0xb9, cells.vmts[0]), zero])
    });
    assert_perhaps_denied("a value with too many definitions", |cells| {
        // mov ecx, address; four times test edx, edx; je past; mov ecx, another one. Then
        // mov [eax], ecx.
        let first = Address(0xb9, cells.vmts[2]);
        let way = [Bytes(&[0x85, 0xd2, 0x74, 5]), Address(0xb9, cells.start)];
        after(&[&[first][..], &way.repeat(4), &[Bytes(&[0x89, 0x08])]].concat())
    });
    assert_denied("a calculated table", |cells| {
        // mov ecx, address; add ecx, 4; sub ecx, 4; mov [eax], ecx
        let steps = Bytes(&[0x83, 0xc1, 4, 0x83, 0xe9, 4, 0x89, 0x08]);
        after(&[Address(0xb9, cells.vmts[2]), steps])
    });
    assert_denied("a pop there", |cells| {
        // push address; pop dword [eax]
        after(&[Address(0x68, cells.vmts[2]), Bytes(&[0x8f, 0x00])])
    });
    assert_perhaps_denied("an instruction that changes it in place", |cells| {
        // and dword [eax], 0; or dword [eax], address
        let clear = Bytes(&[0x83, 0x20, 0, 0x81]);
        after(&[clear, Address(0x08, cells.vmts[2])])
    });
    assert_perhaps_denied("a register that is not a general one", |cells| {
        // movd xmm0, [cell]; movd [eax], xmm0
        let load = [Bytes(&[0x66, 0x0f, 0x6e]), Address(0x05, cells.other)];
        after(&[load[0], load[1], Bytes(&[0x66, 0x0f, 0x7e, 0x00])])
    });
}

/// A value that is known to be another one does, even when the function has the own table at hand.
#[test]
fn a_known_value_denies_the_class_with_the_own_table_at_hand() {
    let denied = |name, code: &dyn Fn(&Cells) -> Vec<Code<'static>>| {
        assert_denied(name, |cells| {
            // mov edx, address
            let own = Address(0xba, cells.vmts[0]);
            [&[own][..], &code(cells), &[TABLE, BY_EDX, RET]].concat()
        });
    };
    denied("a pop there", &|cells| {
        // push address; pop dword [eax]
        vec![Address(0x68, cells.vmts[2]), Bytes(&[0x8f, 0x00])]
    });
    denied("from the frame", &|cells| {
        // push address; mov ecx, [esp]; mov [eax], ecx; pop ecx
        let copy = Bytes(&[0x8b, 0x0c, 0x24, 0x89, 0x08, 0x59]);
        vec![Address(0x68, cells.vmts[2]), copy]
    });
    denied("a number in a register", &|_| {
        // mov ecx, 0x401000; mov [eax], ecx
        vec![Bytes(&[0xb9, 0x00, 0x10, 0x40, 0x00, 0x89, 0x08])]
    });
}

/// The object is made after the call that is supposed to keep the number, so nothing else in its
/// answer rests on that.
#[test]
fn a_number_that_a_call_is_supposed_to_keep_denies_the_class() {
    let made = |put: Code<'static>, class: usize| {
        method(|cells| {
            // push ebx; mov ebx, address; call; the object; put; the call; pop ebx
            let number = [Bytes(&[0x53]), Address(0xbb, cells.vmts[class])];
            let new = [NEW, Address(EAX_CELL, cells.shape), Call(cells.create)];
            let last = [put, TABLE, BY_EDX, Bytes(&[0x5b]), RET];
            [&number[..], &[Call(cells.start)], &new, &last].concat()
        })
    };
    // mov [eax], ebx
    let put = Bytes(&[0x89, 0x18]);
    // mov ecx, ebx
    let copy = Bytes(&[0x8b, 0xcb]);
    let options = [VcallOptions::default(), refusing(&["abi-assumed"])];
    for options in &options {
        let denied = made(put, 2).answer(options);
        assert_eq!((denied.level, denied.form), ("candidate", "object"));
        assert_eq!(denied.missing, ["object-type"]);
        // What gives the number cannot hold with what gives the class.
        let [(names, _)] = &denied.conflicts[..] else {
            panic!("{denied:?}");
        };
        assert_eq!(*names, ["abi-assumed", "declared-types"]);
        for (put, class) in [(copy, 2), (put, 0)] {
            let kept = made(put, class).answer(options);
            assert_eq!((kept.level, kept.form), ("conditional", "object"));
            assert!(!kept.assumed.contains(&"abi-assumed"), "{kept:?}");
        }
    }
}

/// A value that comes from outside of the function can be any table, and the place only keeps the one
/// that it had.
#[test]
fn a_value_from_outside_denies_the_class() {
    let after = |first: &[Code<'static>]| [first, &[TABLE, BY_EDX, RET]].concat();
    let denied = |name, code: &dyn Fn(&Cells) -> Vec<Code<'static>>| {
        assert_perhaps_denied(name, |cells| {
            after(&[&put_table(cells.vmts[2])[..], &code(cells)].concat())
        });
    };
    // mov [eax], ecx
    denied("what the function received", &|_| {
        vec![Bytes(&[0x89, 0x08])]
    });
    // push ecx; pop dword [eax]
    denied("what the function received, by the stack", &|_| {
        vec![Bytes(&[0x51, 0x8f, 0x00])]
    });
    // push dword [ecx+4]; pop dword [eax]
    denied("a field of it, by the stack", &|_| {
        vec![Bytes(&[0xff, 0x71, 4, 0x8f, 0x00])]
    });
    // Four times test edx, edx; je past; mov ecx, address. Then mov [eax], ecx.
    denied("one of many, with what the function received", &|cells| {
        let way = [Bytes(&[0x85, 0xd2, 0x74, 5]), Address(0xb9, cells.vmts[2])];
        [&way.repeat(4)[..], &[Bytes(&[0x89, 0x08])]].concat()
    });
    // mov ecx, [ecx+4]; mov [eax], ecx
    denied("a field of it", &|_| {
        vec![Bytes(&[0x8b, 0x49, 4, 0x89, 0x08])]
    });
    // mov ecx, [ecx+edx*4]; mov [eax], ecx
    denied("one of a list", &|_| {
        vec![Bytes(&[0x8b, 0x0c, 0x91, 0x89, 0x08])]
    });
    // mov ecx, fs:[0]; mov [eax], ecx
    denied("one of the thread", &|_| {
        vec![Bytes(&[0x64, 0x8b, 0x0d, 0, 0, 0, 0, 0x89, 0x08])]
    });
    assert_perhaps_denied("what a routine gives back", |cells| {
        // push ebx; mov ebx, eax; call; mov [ebx], eax; mov eax, ebx; the call; pop ebx
        let save = Bytes(&[0x53, 0x8b, 0xd8]);
        let put = Bytes(&[0x89, 0x03, 0x8b, 0xc3]);
        let last = [TABLE, BY_EDX, Bytes(&[0x5b]), RET];
        [&[save, Call(cells.start), put][..], &last].concat()
    });
}

/// The class stays only when what is not known is certain to be a table that the object may have.
#[test]
fn a_value_that_is_only_perhaps_the_own_table_denies_the_class() {
    let after = |first: &[Code<'static>]| [first, &[TABLE, BY_EDX, RET]].concat();
    let kept = |name, code: &dyn Fn(&Cells) -> Vec<Code<'static>>| {
        assert_kept(name, &["declared-types"], &[0, 1], |cells| {
            after(&[&put_table(cells.vmts[2])[..], &code(cells)].concat())
        });
    };
    let denied = |name, code: &dyn Fn(&Cells) -> Vec<Code<'static>>| {
        assert_perhaps_denied(name, |cells| {
            after(&[&put_table(cells.vmts[2])[..], &code(cells)].concat())
        });
    };
    kept("one that the code calculated", &|cells| {
        // mov ecx, address; add ecx, 4; sub ecx, 4; mov [eax], ecx
        let steps = Bytes(&[0x83, 0xc1, 4, 0x83, 0xe9, 4, 0x89, 0x08]);
        vec![Address(0xb9, cells.vmts[0]), steps]
    });
    kept("a pop there", &|cells| {
        // push address; pop dword [eax]
        vec![Address(0x68, cells.vmts[0]), Bytes(&[0x8f, 0x00])]
    });
    denied("one that has the address by a lea", &|cells| {
        // lea ecx, [address]; bswap ecx; bswap ecx; mov [eax], ecx
        let steps = Bytes(&[0x0f, 0xc9, 0x0f, 0xc9, 0x89, 0x08]);
        vec![Bytes(&[0x8d]), Address(0x0d, cells.vmts[0]), steps]
    });
    denied("one with too many definitions", &|cells| {
        // Four times test edx, edx; je past; mov ecx, address. Then mov [eax], ecx.
        let way = [Bytes(&[0x85, 0xd2, 0x74, 5]), Address(0xb9, cells.vmts[0])];
        [&way.repeat(4)[..], &[Bytes(&[0x89, 0x08])]].concat()
    });
    denied("a table that a later turn of a loop reads", &|_| {
        // mov [eax], ecx; mov ecx, [edi]; dec edx; jne to the write
        vec![Bytes(&[0x89, 0x08, 0x8b, 0x0f, 0x4a, 0x75, 0xf9])]
    });
    denied("the table of what is in a field of the object", &|_| {
        // mov ecx, [eax+8]; mov ecx, [ecx]; mov [eax], ecx
        vec![Bytes(&[0x8b, 0x48, 8, 0x8b, 0x09, 0x89, 0x08])]
    });
    denied("a half after the other", &|cells| {
        // mov ecx, address; mov [eax], cx; shr ecx, 16; mov [eax+2], cx
        let halves = Bytes(&[0x66, 0x89, 0x08, 0xc1, 0xe9, 16, 0x66, 0x89, 0x48, 2]);
        vec![Address(0xb9, cells.vmts[0]), halves]
    });
    denied("the third dword of what was read at an address", &|cells| {
        // movups xmm0, [cell-8]; movhps [eax], xmm0
        let load = [
            Bytes(&[0x0f, 0x10]),
            Address(0x05, cells.shape.wrapping_sub(8)),
        ];
        vec![load[0], load[1], Bytes(&[0x0f, 0x17, 0x00])]
    });
}

#[test]
fn a_table_that_was_read_before_can_be_given_back() {
    let kept = |name, code: &dyn Fn(&Cells) -> Vec<Code<'static>>| {
        assert_kept(name, &["declared-types"], &[0, 1], code);
    };
    let denied = |name, code: &dyn Fn(&Cells) -> Vec<Code<'static>>| {
        assert_perhaps_denied(name, code);
    };
    kept("by the stack", &|cells| {
        // push dword [eax]; the write; pop dword [eax]
        let [put, address] = put_table(cells.vmts[2]);
        let (save, back) = (Bytes(&[0xff, 0x30]), Bytes(&[0x8f, 0x00]));
        vec![save, put, address, back, TABLE, BY_EDX, RET]
    });
    denied("by a field", &|cells| {
        // mov ecx, [eax]; mov [eax+4], ecx; the write; mov ecx, [eax+4]; mov [eax], ecx
        let [put, address] = put_table(cells.vmts[2]);
        let save = Bytes(&[0x8b, 0x08, 0x89, 0x48, 4]);
        let back = Bytes(&[0x8b, 0x48, 4, 0x89, 0x08]);
        vec![save, put, address, back, TABLE, BY_EDX, RET]
    });
    // What is read after the write is what was written.
    assert_perhaps_denied("after the write", |cells| {
        // the write; mov ecx, [eax]; mov [eax], ecx
        let [put, address] = put_table(cells.vmts[2]);
        let back = Bytes(&[0x8b, 0x08, 0x89, 0x08]);
        vec![put, address, back, TABLE, BY_EDX, RET]
    });
}

/// An object that can be in the frame may be what a write in the frame changes.
#[test]
fn a_write_in_the_frame_does_not_bring_the_class_of_an_object_that_can_be_there_back() {
    let made = |cells: &Cells, is_out: bool| {
        // push ebp; mov ebp, esp; sub esp, 32; lea ecx, [ebp-32]; mov [eax+8], ecx or edx;
        // mov eax, [eax+8]; mov dword [eax], address; mov dword [ebp-32], address
        let first: &'static [u8] = match is_out {
            true => &[
                0x55, 0x8b, 0xec, 0x83, 0xec, 32, 0x8d, 0x4d, 0xe0, 0x89, 0x48, 8,
            ],
            false => &[
                0x55, 0x8b, 0xec, 0x83, 0xec, 32, 0x8d, 0x4d, 0xe0, 0x89, 0x50, 8,
            ],
        };
        let [put, address] = put_table(cells.vmts[0]);
        let back = [Bytes(&[0xc7, 0x45]), Address(0xe0, cells.vmts[2])];
        let last = [TABLE, BY_EDX, Bytes(&[0x8b, 0xe5, 0x5d]), RET];
        [&[Bytes(first), FIELD, put, address][..], &back, &last].concat()
    };
    assert_perhaps_denied("an address that got out", |cells| made(cells, true));
    assert_denied("none that got out", |cells| made(cells, false));
}

/// Code without optimization keeps the object in the frame, and loads it each time.
#[test]
fn a_write_through_a_place_of_the_frame_denies_the_class() {
    let made = |cells: &Cells, table: usize, between: &'static [u8]| {
        // push ebp; mov ebp, esp; push ecx; push ecx; a new object; mov [ebp-4], eax;
        // mov eax, [ebp-4]; mov dword [eax], address; `between`; mov eax, [ebp-4]
        let first = [Bytes(&[0x55, 0x8b, 0xec, 0x51, 0x51]), NEW];
        let new = [Address(EAX_CELL, cells.square), Call(cells.create)];
        let [put, address] = put_table(cells.vmts[table]);
        let load = Bytes(&[0x89, 0x45, 0xfc, 0x8b, 0x45, 0xfc]);
        let read = [Bytes(between), Bytes(&[0x8b, 0x45, 0xfc]), TABLE, BY_EDX];
        let last = [Bytes(&[0x8b, 0xe5, 0x5d]), RET];
        [&first[..], &new, &[load, put, address], &read, &last].concat()
    };
    assert_denied("each time", |cells| made(cells, 2, &[]));
    // mov [ebp-8], ecx
    assert_denied("another place", |cells| made(cells, 2, &[0x89, 0x4d, 0xf8]));
    let level = |table: usize, between: &'static [u8]| {
        let seen = method(|cells| made(cells, table, between));
        seen.answer(&VcallOptions::default()).level
    };
    assert_eq!(level(1, &[]), "conditional");
    // mov [ebp-4], ecx
    assert_eq!(level(2, &[0x89, 0x4d, 0xfc]), "candidate");
}

/// The place of the frame can get another object after the write, by ESP too.
#[test]
fn another_object_in_a_place_of_the_frame_keeps_the_answer() {
    let level = |other: &'static [u8]| {
        let made = method(|cells| {
            // push ebp; mov ebp, esp; push ebx; push esi; push ecx; mov ebx, eax; a new object;
            // mov esi, eax; a call that writes nothing; mov [ebp-12], ebx; mov eax, [ebp-12]; mov dword [eax], 0;
            // `other`; mov eax, [ebp-12]
            let first = Bytes(&[0x55, 0x8b, 0xec, 0x53, 0x56, 0x51, 0x8b, 0xd8]);
            let new = [Address(EAX_CELL, cells.square), Call(cells.create)];
            let keep = [Bytes(&[0x8b, 0xf0]), Call(cells.cast)];
            let load = Bytes(&[0x89, 0x5d, 0xf4, 0x8b, 0x45, 0xf4]);
            let read = [Bytes(other), Bytes(&[0x8b, 0x45, 0xf4]), TABLE, BY_EDX];
            let last = [Bytes(&[0x59, 0x5e, 0x5b, 0x5d]), RET];
            let put = [load, Bytes(&[0xc7, 0x00, 0, 0, 0, 0])];
            [&[first, NEW][..], &new, &keep, &put, &read, &last].concat()
        });
        made.answer(&VcallOptions::default()).level
    };
    assert_eq!(level(&[]), "candidate");
    // mov [ebp-12], esi and mov [esp], esi
    assert_eq!(level(&[0x89, 0x75, 0xf4]), "conditional");
    assert_eq!(level(&[0x89, 0x34, 0x24]), "conditional");
}

/// What a variable has just after a write is what was written.
#[test]
fn a_write_through_a_variable_denies_the_class() {
    let made = |cells: &Cells, between: &'static [u8]| {
        // mov [cell], eax; `between`; mov ecx, [cell]; mov dword [ecx], address
        let save = Address(0xa3, cells.other);
        let load = [Bytes(between), ECX, Address(ECX_CELL, cells.other)];
        let write = [PUT, Address(1, cells.vmts[2]), TABLE, BY_EDX, RET];
        [&[save][..], &load, &write].concat()
    };
    assert_denied("just before", |cells| made(cells, &[]));
    // mov [ecx], edx
    assert_kept("a write between", &["declared-types"], &[0, 1], |cells| {
        made(cells, &[0x89, 0x11])
    });
    // The own table first, so that some write is in the object.
    assert_kept("another variable", &["declared-types"], &[0, 1], |cells| {
        let [put, address] = put_table(cells.vmts[0]);
        let save = Address(0xa3, cells.other);
        let load = [ECX, Address(ECX_CELL, cells.square)];
        let write = [PUT, Address(1, cells.vmts[2]), TABLE, BY_EDX, RET];
        [&[put, address, save][..], &load, &write].concat()
    });
    assert_kept("one of two ways", &["declared-types"], &[0, 1], |cells| {
        // test edx, edx; je past the store
        let [put, address] = put_table(cells.vmts[0]);
        let save = [Bytes(&[0x85, 0xd2, 0x74, 5]), Address(0xa3, cells.other)];
        let load = [ECX, Address(ECX_CELL, cells.other)];
        let write = [PUT, Address(1, cells.vmts[2]), TABLE, BY_EDX, RET];
        [&[put, address][..], &save, &load, &write].concat()
    });
}

/// What the function wrote in an object that it puts in a field is of the object of the field.
#[test]
fn a_table_written_in_an_object_put_in_a_field_denies_its_class() {
    // The write in the object of EDX, and mov [eax+8], edx.
    let table = |cells: &Cells| [PUT, Address(2, cells.vmts[0])];
    let store = Bytes(&[0x89, 0x50, 8]);
    let last = [FIELD, TABLE, BY_EDX, RET];
    let join = |parts: &[&[Code<'static>]]| [&parts.concat()[..], &last].concat();
    assert_denied("before", |cells| join(&[&table(cells), &[store]]));
    assert_denied("after", |cells| join(&[&[store], &table(cells)]));
    // mov [eax+12], ecx
    let other = Bytes(&[0x89, 0x48, 12]);
    assert_denied(
        "with another field between the store and the table",
        |cells| join(&[&[store, other], &table(cells)]),
    );
    assert_denied("in the frame", |cells| {
        // sub esp, 32; lea ecx, [esp+8]; mov dword [ecx], address; mov [eax+8], ecx; mov eax,
        // [eax+8]; the call; add esp, 32
        let place = Bytes(&[0x83, 0xec, 32, 0x8d, 0x4c, 0x24, 8, 0xc7]);
        let put = [Address(1, cells.vmts[0]), Bytes(&[0x89, 0x48, 8])];
        let end = Bytes(&[0x83, 0xc4, 32]);
        [&[place][..], &put, &[FIELD, TABLE, BY_EDX, end, RET]].concat()
    });
    assert_denied("in a part of what a register has", |cells| {
        // lea ecx, [edx+4]; mov dword [ecx], address; mov [eax+8], ecx
        let place = Bytes(&[0x8d, 0x4a, 4, 0xc7]);
        let put = [Address(1, cells.vmts[0]), Bytes(&[0x89, 0x48, 8])];
        [&[place][..], &put, &last].concat()
    });
    let assumed = ["declared-types", "published-field"];
    let kept = |name, code: &dyn Fn(&Cells) -> Vec<Code<'static>>| {
        assert_kept(name, &assumed, &[2], code);
    };
    let denied = |name, code: &dyn Fn(&Cells) -> Vec<Code<'static>>| {
        assert_perhaps_denied(name, code);
    };
    kept("a table of its class", &|cells| {
        join(&[&[PUT, Address(2, cells.vmts[2]), store]])
    });
    kept(
        "another field after the table, where the object can be",
        &|cells| join(&[&table(cells), &[store, other]]),
    );
    // mov [ecx], ecx
    kept("a write between that may be in the field", &|cells| {
        join(&[&table(cells), &[store, Bytes(&[0x89, 0x09])]])
    });
    // mov edx, ecx, before the store or between it and the load with a write by EDX
    let copy = Bytes(&[0x8b, 0xd1]);
    kept("another object", &|cells| {
        join(&[&table(cells), &[copy, store]])
    });
    kept("a write in another object", &|cells| {
        join(&[&[store, copy], &table(cells)])
    });
    kept("what the field had, put back", &|cells| {
        // mov ecx, [eax+8]; the store; mov [eax+8], ecx
        let had = Bytes(&[0x8b, 0x48, 8]);
        join(&[&table(cells), &[had, store, Bytes(&[0x89, 0x48, 8])]])
    });
    // mov dword [ecx], 1
    kept("a number between that may be in the field", &|cells| {
        join(&[&table(cells), &[store, Bytes(&[0xc7, 0x01, 1, 0, 0, 0])]])
    });
    kept("a table between that may be in the field", &|cells| {
        let other = [PUT, Address(1, cells.vmts[0])];
        join(&[&table(cells), &[store], &other])
    });
    denied("a write over a part of the field", &|cells| {
        // mov [eax+9], edx
        join(&[&table(cells), &[Bytes(&[0x89, 0x50, 9])]])
    });
    kept("the same field of another object", &|cells| {
        // push ebx; push esi; mov esi, eax; mov ebx, edx; a new object; the write in EBX;
        // mov [esi+8], ebx; mov esi, eax; mov eax, [esi+8]; the call; pop esi; pop ebx
        let first = Bytes(&[0x53, 0x56, 0x8b, 0xf0, 0x8b, 0xda]);
        let new = [NEW, Address(EAX_CELL, cells.shape), Call(cells.create)];
        let put = [PUT, Address(3, cells.vmts[0])];
        let load = Bytes(&[0x89, 0x5e, 8, 0x8b, 0xf0, 0x8b, 0x46, 8]);
        let last = [load, TABLE, BY_EDX, Bytes(&[0x5e, 0x5b]), RET];
        [&[first][..], &new, &put, &last].concat()
    });
    kept(
        "a write of another part of the object that may be in the field",
        &|cells| {
            // mov [edx+4], ecx
            join(&[&table(cells), &[store, Bytes(&[0x89, 0x4a, 4])]])
        },
    );
    denied("half of the field", &|cells| {
        // mov [eax+8], dx
        join(&[&table(cells), &[Bytes(&[0x66, 0x89, 0x50, 8])]])
    });
}

#[test]
fn a_write_denies_the_class_when_one_path_may_have_it() {
    let after = |first: &[Code<'static>]| [first, &[TABLE, BY_EDX, RET]].concat();
    let kept = |name, code: &dyn Fn(&Cells) -> Vec<Code<'static>>| {
        assert_kept(name, &["declared-types"], &[0, 1], code);
    };
    let denied = |name, code: &dyn Fn(&Cells) -> Vec<Code<'static>>| {
        assert_perhaps_denied(name, code);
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
    denied("a write whose extent is not known", &|cells| {
        // mov ecx, 2; mov edi, eax; rep stosd
        let [put, address] = put_table(cells.vmts[2]);
        let fill = Bytes(&[0xb9, 2, 0, 0, 0, 0x8b, 0xf8, 0xf3, 0xab]);
        after(&[put, address, fill])
    });
    denied("a loop to the start of the function", &|cells| {
        // mov edx, [eax]; dec ecx; je past; the write; jmp to the start
        let [put, address] = put_table(cells.vmts[2]);
        let again = Bytes(&[0xeb, 0xf3]);
        let past = Bytes(&[0x49, 0x74, 8]);
        vec![TABLE, past, put, address, again, BY_EDX, RET]
    });
    denied("one of two ways", &|cells| {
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
    denied("a write that may be to the same place", &|cells| {
        // mov [ecx], edx
        let [put, address] = put_table(cells.vmts[2]);
        after(&[put, address, Bytes(&[0x89, 0x11])])
    });
    denied("a write that may not happen", &|cells| {
        // mov ecx, [cell]; mov edx, eax; xor eax, eax; cmpxchg [edx], ecx; mov eax, edx
        let maybe = Bytes(&[0x8b, 0xd0, 0x33, 0xc0, 0x0f, 0xb1, 0x0a, 0x8b, 0xc2]);
        after(&[ECX, Address(ECX_CELL, cells.other), maybe])
    });
    // mov edi, eax; maskmovq mm0, mm1, which writes at EDI
    // the same with xmm0 and xmm1
    // vmaskmovps [eax], xmm1, xmm0
    let masked: [&'static [u8]; 3] = [
        &[0x8b, 0xf8, 0x0f, 0xf7, 0xc1],
        &[0x8b, 0xf8, 0x66, 0x0f, 0xf7, 0xc1],
        &[0xc4, 0xe2, 0x71, 0x2e, 0x00],
    ];
    for bytes in masked {
        denied("a write by a mask", &|_| after(&[Bytes(bytes)]));
    }
    denied(
        "a write by a register of which only a byte had something added",
        &|cells| {
            // mov ecx, eax; add cl, 4; mov dword [ecx-4], address
            let place = Bytes(&[0x8b, 0xc8, 0x80, 0xc1, 4, 0xc7, 0x41]);
            after(&[place, Address(0xfc, cells.vmts[2])])
        },
    );
    kept("a path that ends", &|cells| {
        // test edx, edx; je past the write; write; ret
        let [put, address] = put_table(cells.vmts[2]);
        after(&[Bytes(&[0x85, 0xd2, 0x74, 7]), put, address, RET])
    });
    assert_perhaps_denied("a way of a loop", |cells| {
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
fn a_write_by_the_stack_keeps_the_answer_when_it_reaches_the_table() {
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
    let denied = |name, before: Code<'static>, write: &dyn Fn(u32) -> [Code<'static>; 2]| {
        assert_perhaps_denied(name, |cells| {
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
    // push address; pop dword [esp], which writes where ESP is after it
    denied("a pop above the frame", Bytes(&[]), &|table| {
        [Address(0x68, table), Bytes(&[0x8f, 0x04, 0x24])]
    });
    // mov dword [esp+4], address, where the caller can have the object
    denied("above the frame", Bytes(&[]), &|table| {
        [Bytes(&[0xc7, 0x44, 0x24]), Address(4, table)]
    });
}

/// An index with a value that the code gives is a part of the displacement.
#[test]
fn a_write_with_a_known_index_is_one_at_its_place() {
    let after = |code: &'static [u8], address: Code<'static>| {
        vec![Bytes(code), address, TABLE, BY_EDX, RET]
    };
    // Each one ends in mov dword [eax+ecx*4+disp], address or the same without a scale, the last
    // byte before the address being the one of the index or of the displacement.
    let first: [(&str, &'static [u8]); 11] = [
        // xor ecx, ecx
        ("zero", &[0x31, 0xc9, 0xc7, 0x04, 0x88]),
        // mov ecx, 2; [eax+ecx*4-8]
        ("a number", &[0xb9, 2, 0, 0, 0, 0xc7, 0x44, 0x88, 0xf8]),
        // mov ecx, 3; dec ecx; [eax+ecx*4-8]
        (
            "calculated",
            &[0xb9, 3, 0, 0, 0, 0x49, 0xc7, 0x44, 0x88, 0xf8],
        ),
        // mov ecx, 4; [eax+ecx-4]
        ("with no scale", &[0xb9, 4, 0, 0, 0, 0xc7, 0x44, 0x08, 0xfc]),
        // xor ecx, ecx; jmp +0
        ("in another block", &[0x31, 0xc9, 0xeb, 0, 0xc7, 0x04, 0x88]),
        // mov ebp, eax; xor ecx, ecx; [ebp+ecx*4]
        ("from EBP", &[0x8b, 0xe8, 0x31, 0xc9, 0xc7, 0x44, 0x8d, 0]),
        // xor ecx, ecx; [ecx+eax]
        ("the object in the index", &[0x31, 0xc9, 0xc7, 0x04, 0x01]),
        // mov ecx, 4; [ecx+eax-4]
        (
            "the object past a base",
            &[0xb9, 4, 0, 0, 0, 0xc7, 0x44, 0x01, 0xfc],
        ),
        // xor ecx, ecx; mov esi, eax; [ecx+esi]
        (
            "a copy in the index",
            &[0x31, 0xc9, 0x8b, 0xf0, 0xc7, 0x04, 0x31],
        ),
        // [eax*1+0]
        ("an index with no base", &[0xc7, 0x04, 0x05, 0, 0, 0, 0]),
        // push 0; mov ecx, [esp]; lea esp, [esp+4]
        (
            "through the frame",
            &[
                0x6a, 0, 0x8b, 0x0c, 0x24, 0x8d, 0x64, 0x24, 4, 0xc7, 0x04, 0x88,
            ],
        ),
    ];
    let address = |code: &[u8], at: u32| Address(*code.last().unwrap(), at);
    for (name, code) in first {
        let start = &code[..code.len() - 1];
        assert_denied(name, |cells| after(start, address(code, cells.vmts[2])));
        assert_kept(name, &["declared-types"], &[0, 1], |cells| {
            after(start, address(code, cells.vmts[0]))
        });
    }
    let kept: [(&str, &'static [u8]); 6] = [
        // [eax*2+0]
        ("a scale with no base", &[0xc7, 0x04, 0x45, 0, 0, 0, 0]),
        // mov ecx, 4; [ecx+eax]
        (
            "a base past the table",
            &[0xb9, 4, 0, 0, 0, 0xc7, 0x04, 0x01],
        ),
        // xor ecx, ecx; [ecx+edx]
        ("another index", &[0x31, 0xc9, 0xc7, 0x04, 0x11]),
        // xor ecx, ecx; [edx+ecx*4]
        ("another object", &[0x31, 0xc9, 0xc7, 0x04, 0x8a]),
        // mov ecx, 1, and mov ecx, 2; [eax+ecx*4-12]
        ("the next field", &[0xb9, 1, 0, 0, 0, 0xc7, 0x04, 0x88]),
        (
            "before the object",
            &[0xb9, 2, 0, 0, 0, 0xc7, 0x44, 0x88, 0xf4],
        ),
    ];
    for (name, code) in kept {
        let start = &code[..code.len() - 1];
        assert_kept(name, &["declared-types"], &[0, 1], |cells| {
            after(start, address(code, cells.vmts[2]))
        });
    }
    // Any place of the object may be the one of the table.
    let anywhere: [(&str, &'static [u8]); 3] = [
        ("not known", &[0xc7, 0x04, 0x88]),
        // mov ecx, [edx]
        ("loaded", &[0x8b, 0x0a, 0xc7, 0x04, 0x88]),
        // xor ecx, ecx; test edx, edx; je +1; inc ecx
        (
            "on one of two ways",
            &[0x31, 0xc9, 0x85, 0xd2, 0x74, 1, 0x41, 0xc7, 0x04, 0x88],
        ),
    ];
    for (name, code) in anywhere {
        let start = &code[..code.len() - 1];
        assert_perhaps_denied(name, |cells| after(start, address(code, cells.vmts[2])));
    }
    // The table of the class, and then xor ecx, ecx; [ecx+eax*2]
    assert_kept(
        "a scale after a write",
        &["declared-types"],
        &[0, 1],
        |cells| {
            let [put, table] = put_table(cells.vmts[0]);
            let write = [
                Bytes(&[0x31, 0xc9, 0xc7, 0x04]),
                Address(0x41, cells.vmts[2]),
            ];
            [&[put, table][..], &write, &[TABLE, BY_EDX, RET]].concat()
        },
    );
    // push ebx; mov ebx, eax; the call; xor ecx, ecx; mov edx, address; mov [ecx+ebx], edx, with
    // jmp +0 after it in one of the two; mov eax, ebx; the call by the table; pop ebx
    let ways: [&'static [u8]; 2] = [
        &[0x89, 0x14, 0x19, 0x8b, 0xc3],
        &[0x89, 0x14, 0x19, 0xeb, 0, 0x8b, 0xc3],
    ];
    for way in ways {
        assert_denied("the object in the index after a call", |cells| {
            let first = [Bytes(&[0x53, 0x8b, 0xd8]), Call(cells.start)];
            let write = [
                Bytes(&[0x31, 0xc9]),
                Address(0xba, cells.vmts[2]),
                Bytes(way),
            ];
            [&first[..], &write, &[TABLE, BY_EDX, Bytes(&[0x5b]), RET]].concat()
        });
    }
    // push ebx; push esi; mov ebx, eax; xor esi, esi; jmp +0, in one of the two; the call;
    // mov dword [ebx+esi*4], address; mov eax, ebx; the call by the table; pop esi; pop ebx. The
    // call may change the index.
    let first: [&'static [u8]; 2] = [
        &[0x53, 0x56, 0x8b, 0xd8, 0x31, 0xf6],
        &[0x53, 0x56, 0x8b, 0xd8, 0x31, 0xf6, 0xeb, 0],
    ];
    for first in first {
        assert_perhaps_denied("after a call", |cells| {
            let first = Bytes(first);
            let write = [Bytes(&[0xc7, 0x04]), Address(0xb3, cells.vmts[2])];
            let last = [
                Bytes(&[0x8b, 0xc3]),
                TABLE,
                BY_EDX,
                Bytes(&[0x5e, 0x5b]),
                RET,
            ];
            [&[first, Call(cells.start)][..], &write, &last].concat()
        });
    }
}

/// Each site has its level alone and beside each other one, before it and after it.
fn assert_alone_and_beside(package: &Package, sites: &[(u32, &str)]) {
    let file = package.build();
    let levels = |sites: &[u32]| {
        let run = ask(&[&file], sites, &VcallOptions::default());
        let answers = run.answers.into_iter().map(|answer| answer.unwrap().level);
        answers.collect::<Vec<_>>()
    };
    let alone: Vec<_> = sites.iter().map(|&(one, _)| levels(&[one])[0]).collect();
    let expected: Vec<_> = sites.iter().map(|&(_, level)| level).collect();
    assert_eq!(alone, expected);
    for &(one, level) in sites {
        for &(other, beside) in sites {
            assert_eq!(levels(&[one, other]), [level, beside], "{one:x} {other:x}");
        }
    }
}

/// What was read of one function says nothing of another one in the same run.
#[test]
fn an_answer_does_not_depend_on_the_other_sites_of_the_run() {
    let mut made = Passing::new();
    let table = made.app.base.vmt;
    // mov dword [eax+ecx*4], address
    let by_index = [Bytes(&[0xc7, 0x04]), Address(0x88, table)];
    let bodies = [
        // mov ecx, 0; mov ecx, 1
        (
            "candidate",
            [&[Bytes(&[0xb9, 0, 0, 0, 0])][..], &by_index].concat(),
        ),
        (
            "conditional",
            [&[Bytes(&[0xb9, 1, 0, 0, 0])][..], &by_index].concat(),
        ),
        ("candidate", put_table(table).to_vec()),
        ("conditional", Vec::new()),
    ];
    // Each one twice, so that each comes before and after all the others.
    let sites: Vec<_> = [&bodies[..], &bodies]
        .concat()
        .iter()
        .map(|(level, body)| {
            let [load, of, cast, last @ ..] = cast_to(made.app.leaf.cell, made.cast);
            let (_, site) = made
                .app
                .function(&[&[load, of, cast], &body[..], &last].concat());
            (site, *level)
        })
        .collect();
    assert_alone_and_beside(&made.app.package, &sites);
}

/// The same for what is noted of the writes of one function.
#[test]
fn an_answer_does_not_depend_on_what_other_functions_write() {
    let known = std::cell::Cell::new(Cells::default());
    let mut made = method(|cells| {
        known.set(*cells);
        vec![TABLE, BY_EDX, RET]
    });
    let cells = known.get();
    let [shape, _, other] = cells.vmts;
    let (returns, _) = put(&mut made.package, &[RET]);
    // mov [ecx], edx
    let (writes, _) = put(&mut made.package, &[Bytes(&[0x89, 0x11]), RET]);
    let after = |code: &[Code<'static>]| [&put_table(other)[..], code].concat();
    // push ebx; mov ebx, eax; mov dword [ebx], address; the routine; mov eax, ebx; pop ebx
    let past = |routine| {
        let write = [Bytes(&[0x53, 0x8b, 0xd8, 0xc7]), Address(3, other)];
        [&write[..], &[Call(routine), Bytes(&[0x8b, 0xc3, 0x5b])]].concat()
    };
    // mov dword [ebx], address; mov [eax+8], ebx; mov eax, [eax+8]
    let field = |table| vec![PUT, Address(3, table), Bytes(&[0x89, 0x58, 8]), FIELD];
    // mov ecx, esp; `to`; push address; mov esp, ecx
    let push = |to| {
        let first = [Bytes(&[0x8b, 0xcc]), Bytes(to), Address(0x68, other)];
        [&first[..], &[Bytes(&[0x8b, 0xe1])]].concat()
    };
    // push ebp; mov ebp, esp; sub esp, 8; mov [ebp-4], eax; mov eax, [ebp-4];
    // mov dword [eax], address; a call that can write; mov eax, [ebp-4]; leave
    let by_frame = |table| {
        let start = Bytes(&[
            0x55, 0x8b, 0xec, 0x83, 0xec, 8, 0x89, 0x45, 0xfc, 0x8b, 0x45, 0xfc, 0xc7,
        ]);
        let end = Bytes(&[0x8b, 0x45, 0xfc, 0xc9]);
        vec![start, Address(0, table), Call(cells.start), end]
    };
    let bodies = [
        // mov dword [ecx], 1, or its own table
        ("candidate", after(&[Bytes(&[0xc7, 0x01, 1, 0, 0, 0])])),
        ("candidate", after(&[PUT, Address(1, shape)])),
        ("candidate", past(returns)),
        ("candidate", past(writes)),
        ("candidate", field(shape)),
        ("conditional", field(other)),
        // lea esp, [eax+4], or [eax+8]
        ("candidate", push(&[0x8d, 0x60, 4])),
        ("conditional", push(&[0x8d, 0x60, 8])),
        // lea esp, [eax]; add sp, 4
        ("candidate", push(&[0x8d, 0x20, 0x66, 0x83, 0xc4, 4])),
        // mov dword [edx+eax], address, or [eax+edx]
        ("candidate", vec![Bytes(&[0xc7, 4]), Address(2, other)]),
        ("candidate", vec![Bytes(&[0xc7, 4]), Address(0x10, other)]),
        ("candidate", by_frame(other)),
        ("conditional", by_frame(shape)),
    ];
    let mut sites = Vec::new();
    for (at, (level, body)) in [&bodies[..], &bodies].concat().iter().enumerate() {
        let code = [&body[..], &[TABLE, BY_EDX, RET]].concat();
        let (start, site) = put(&mut made.package, &code);
        // The name gives the class of the object.
        made.package
            .export(&format!("@App@TShape@F{at}$qqrv"), start);
        sites.push((site, *level));
    }
    assert_alone_and_beside(&made.package, &sites);
}

/// The same for the calls through a register of the functions that were read for a list.
#[test]
fn an_answer_does_not_depend_on_the_lists_of_other_functions() {
    let mut made = Passing::new();
    let mut sites = Vec::new();
    for _ in 0..2 {
        // Whether another function is between, what is called by a register, and in which way.
        for (deep, aim, by_place, level) in [
            (false, None, false, "conditional"),
            (false, Some(0), false, "candidate"),
            (false, Some(0), true, "candidate"),
            (false, Some(2), true, "conditional"),
            (true, None, false, "conditional"),
            (true, Some(0), false, "candidate"),
            (true, Some(1), true, "candidate"),
            (true, Some(2), false, "conditional"),
        ] {
            let (start, site) = made.unnamed(&BODY);
            let (between, _) = match deep {
                true => made.unnamed(&[Call(start), Bytes(&[0x90]), RET]),
                false => (start, 0),
            };
            let (other, _) = made.unnamed(&[RET]);
            let number = aim.map_or(0, |at: usize| [start, between, other][at]);
            let number = number.wrapping_sub(1).to_le_bytes();
            let [load, of, cast, ..] = cast_to(made.app.leaf.cell, made.cast);
            // mov ecx, number; inc ecx; and mov [ebx+8], ecx; call [ebx+8], or push ecx; pop edx;
            // mov [ebx+8], edx; call [ebx+8]
            let by = [Bytes(&[0xb9]), Bytes(&number), Bytes(&[0x41])];
            let call = Bytes(match by_place {
                true => &[0x51, 0x5a, 0x89, 0x53, 8, 0xff, 0x53, 8],
                false => &[0x89, 0x4b, 8, 0xff, 0x53, 8],
            });
            made.app
                .function(&[&[load, of, cast, Call(between)], &by[..], &[call, RET]].concat());
            sites.push((site, level));
        }
    }
    assert_alone_and_beside(&made.app.package, &sites);
}

/// A call through a register is counted for the lists on the way to one site, and one asked together
/// with it does not pay for that nor get anything from it, however long its own way is.
#[test]
fn a_long_way_to_a_site_does_not_pay_for_the_calls_of_another_one() {
    let mut made = Passing::new();
    let (long, long_site) = made.unnamed(&BODY);
    let mut above = long;
    for _ in 0..60 {
        above = made.unnamed(&[Bytes(&[0x90; 40]), Call(above), RET]).0;
    }
    made.passes(made.app.leaf, above);
    let mut by_register = |aim: u32| {
        let (short, short_site) = made.unnamed(&BODY);
        let number = aim.wrapping_sub(1).to_le_bytes();
        let [load, of, cast, ..] = cast_to(made.app.leaf.cell, made.cast);
        let (between, _) = made.unnamed(&[Call(short), RET]);
        // mov ecx, number; inc ecx; mov [ebx+8], ecx; call [ebx+8]
        let by = [
            Bytes(&[0xb9]),
            Bytes(&number),
            Bytes(&[0x41, 0x89, 0x4b, 8, 0xff, 0x53, 8]),
        ];
        let pass = [load, of, cast, Call(between)];
        let code = [&pass[..], &by, &[RET]].concat();
        made.app.function(&code);
        short_site
    };
    // One that enters a function on the long way, and one that enters nothing of any way.
    let sites = [
        (long_site, "conditional"),
        (by_register(long), "conditional"),
        (by_register(0), "conditional"),
    ];
    assert_alone_and_beside(&made.app.package, &sites);
}

/// Nor does what was read of one caller say anything of another one.
#[test]
fn an_answer_does_not_depend_on_the_order_of_the_callers() {
    let zero = Bytes(&[0xb9, 0, 0, 0, 0]);
    let one = Bytes(&[0xb9, 1, 0, 0, 0]);
    for (numbers, denied) in [
        ([one, one], false),
        ([zero, one], true),
        ([one, zero], true),
        ([zero, zero], true),
    ] {
        let mut made = Passing::new();
        let (start, site) = made.unnamed(&BODY);
        for number in numbers {
            // mov ecx, number; mov dword [eax+ecx*4], address; call the function
            let write = [Bytes(&[0xc7, 0x04]), Address(0x88, made.app.base.vmt)];
            let [load, of, cast, ..] = cast_to(made.app.leaf.cell, made.cast);
            let code = [&[load, of, cast, number][..], &write, &[Call(start), RET]].concat();
            made.app.function(&code);
        }
        let seen = made.answer(site);
        if denied {
            made.assert_any(&seen);
        } else {
            assert_eq!((seen.level, seen.missing.len()), ("conditional", 0));
            assert_eq!(seen.rows, [made.app.row(2, made.app.leaf)]);
        }
    }
}

/// All the writes of a block are read together, so many of them do not end a quota. One that is
/// read apart from the start of the block takes the answer away with a third of these.
#[test]
fn many_writes_by_an_index_are_read_together() {
    // mov ecx, 2, before all of them or before each one; mov [eax+ecx*4+8], edx
    let index = Bytes(&[0xb9, 2, 0, 0, 0]);
    let write = Bytes(&[0x89, 0x54, 0x88, 8]);
    for each in [&[write][..], &[index, write]] {
        for denies in [false, true] {
            let code = |cells: &Cells| {
                // mov dword [eax+ecx*4-8], address
                let last = [Bytes(&[0xc7, 0x44, 0x88]), Address(0xf8, cells.vmts[2])];
                let last = if denies { &last[..] } else { &[] };
                let all = each.repeat(2000);
                [&[index][..], &all, last, &[TABLE, BY_EDX, RET]].concat()
            };
            match denies {
                true => assert_denied("after many", code),
                false => {
                    let seen = method(code).answer(&VcallOptions::default());
                    assert_eq!((seen.level, seen.form), ("conditional", "object"));
                }
            }
        }
    }
}

/// These writes are not followed, and correct code has none of them, so any one denies the class.
#[test]
fn a_write_that_is_not_followed_denies_the_class() {
    let pushes: [(&str, &'static [u8], &'static [u8]); 5] = [
        // lea esp, [eax]; add sp, 4
        ("part of ESP", &[0x8d, 0x20, 0x66, 0x83, 0xc4, 4], &[]),
        // test edx, edx; je past; lea esp, [eax+4]; jmp past the other; lea esp, [eax+4]
        (
            "ESP from two ways",
            &[0x85, 0xd2, 0x74, 5, 0x8d, 0x60, 4, 0xeb, 3, 0x8d, 0x60, 4],
            &[],
        ),
        // xor edx, edx; lea esp, [eax+edx+4]
        ("ESP with an index", &[0x31, 0xd2, 0x8d, 0x64, 0x10, 4], &[]),
        // mov edx, ebp; lea esp, [eax+8]; enter 0, 0; and mov ebp, edx after it
        (
            "enter",
            &[0x8b, 0xd5, 0x8d, 0x60, 8, 0xc8, 0, 0, 0],
            &[0x8b, 0xea],
        ),
        // mov edx, ebp; push eax; pop ebp; lea esp, [ebp+4]; and mov ebp, edx after it
        (
            "EBP from a pop",
            &[0x8b, 0xd5, 0x50, 0x5d, 0x8d, 0x65, 4],
            &[0x8b, 0xea],
        ),
    ];
    for (name, before, after) in pushes {
        assert_perhaps_denied(name, |cells| {
            // mov ecx, esp; `before`; push address; `after`; mov esp, ecx
            let push = Address(0x68, cells.vmts[2]);
            let back = Bytes(&[0x8b, 0xe1]);
            let first = [Bytes(&[0x8b, 0xcc]), Bytes(before), push, Bytes(after)];
            [&first[..], &[back, TABLE, BY_EDX, RET]].concat()
        });
    }
    // push ebx; mov ebx, eax; call edx; push address; pop ecx; mov eax, ebx; pop ebx
    let seen = method(|cells| {
        let first = Bytes(&[0x53, 0x8b, 0xd8, 0xff, 0xd2]);
        let last = Bytes(&[0x59, 0x8b, 0xc3, 0x5b]);
        let push = Address(0x68, cells.vmts[2]);
        vec![first, push, last, TABLE, BY_EDX, RET]
    })
    .answer(&VcallOptions::default());
    assert_eq!((seen.level, seen.form), ("conditional", "object"));
    let by_index = |cells: &Cells, first: &'static [u8], last: u8| {
        let write = [Bytes(first), Address(last, cells.vmts[2])];
        [&write[..], &[TABLE, BY_EDX, RET]].concat()
    };
    assert_perhaps_denied("the object in an index with a scale", |cells| {
        // mov ecx, eax; neg ecx; mov dword [ecx+eax*2], address
        by_index(cells, &[0x8b, 0xc8, 0xf7, 0xd9, 0xc7, 0x04], 0x41)
    });
    assert_perhaps_denied("the object in an index", |cells| {
        // mov dword [edx+eax], address
        by_index(cells, &[0xc7, 0x04], 0x02)
    });
    let by_place = method(|cells| by_index(cells, &[0xc7, 0x04], 0x02)).text(false);
    let told = "    the function writes a value in a way that is not followed, where the object may \
                have the address of its table (possible, not certain on every way)\n";
    assert!(by_place.contains(told), "{by_place}");
    // mov dword [eax+edx], address, as for an item of an array that is in the object
    assert_perhaps_denied("the object in the base", |cells| {
        by_index(cells, &[0xc7, 0x04], 0x10)
    });
    // push ebp; mov ebp, esp; sub esp, 8; mov [ebp-4], eax; mov eax, [ebp-4];
    // mov dword [eax], address; a call that can write; mov eax, [ebp-4]; the call by the table
    let by_frame = |cells: &Cells, table: u32| {
        let start = &[
            0x55, 0x8b, 0xec, 0x83, 0xec, 8, 0x89, 0x45, 0xfc, 0x8b, 0x45, 0xfc, 0xc7,
        ];
        let read = Bytes(&[0x8b, 0x45, 0xfc]);
        let first = [Bytes(start), Address(0, table), Call(cells.start), read];
        [&first[..], &[TABLE, BY_EDX, Bytes(&[0xc9]), RET]].concat()
    };
    assert_perhaps_denied("a table by a place of the frame, and a call", |cells| {
        by_frame(cells, cells.vmts[2])
    });
    let made = method(|cells| by_frame(cells, cells.vmts[2]));
    let told = format!("the function writes 0x{:08x} in a way", made.other.vmt);
    assert!(made.text(false).contains(&told), "{}", made.text(false));
    assert_perhaps_denied("the same from a register", |cells| {
        // mov edx, address; push ebp; mov ebp, esp; push eax; mov eax, [ebp-4]; mov [eax], edx;
        // a call that can write; mov eax, [ebp-4]; the call by the table; leave
        let start = &[0x55, 0x8b, 0xec, 0x50, 0x8b, 0x45, 0xfc, 0x89, 0x10];
        let read = Bytes(&[0x8b, 0x45, 0xfc]);
        let first = [
            Address(0xba, cells.vmts[2]),
            Bytes(start),
            Call(cells.start),
            read,
        ];
        [&first[..], &[TABLE, BY_EDX, Bytes(&[0xc9]), RET]].concat()
    });
    let level = |table: fn(&Cells) -> u32| {
        let made = method(|cells| by_frame(cells, table(cells)));
        made.answer(&VcallOptions::default()).level
    };
    assert_eq!(level(|cells| cells.vmts[0]), "conditional");
    assert_eq!(level(|cells| cells.start), "candidate");
}

/// Where a step of ESP leaves it is followed once, so many of them do not end a quota.
#[test]
fn many_steps_of_esp_are_followed_once() {
    // mov ecx, esp; mov esp, eax, or by EBP. Then the steps, mov esp, ecx and the call. The first
    // one gets to the end of the table and the others are below the object.
    let ways: [(&[u8], &[u8]); 2] = [
        (&[0x8b, 0xcc, 0x8d, 0x60, 4], &[0x8b, 0xe1]),
        // push ebp; mov ebp, eax; lea esp, [ebp+4]; and pop ebp
        (
            &[0x8b, 0xcc, 0x55, 0x8b, 0xe8, 0x8d, 0x65, 4],
            &[0x8d, 0x61, 0xfc, 0x5d],
        ),
    ];
    assert_denied("two places from one step", |cells| {
        // mov ecx, esp; lea esp, [eax+8]; sub esp, 4; mov dword [esp+4], 0;
        // mov dword [esp-4], address; mov esp, ecx
        let first = Bytes(&[
            0x8b, 0xcc, 0x8d, 0x60, 8, 0x83, 0xec, 4, 0xc7, 0x44, 0x24, 4, 0, 0, 0, 0, 0xc7, 0x44,
        ]);
        let write = [first, Bytes(&[0x24]), Address(0xfc, cells.vmts[2])];
        [&write[..], &[Bytes(&[0x8b, 0xe1]), TABLE, BY_EDX, RET]].concat()
    });
    // sub esp, 4; mov dword [esp], 0
    let step = Bytes(&[0x83, 0xec, 4, 0xc7, 0x04, 0x24, 0, 0, 0, 0]);
    for (start, end) in ways {
        assert_denied("many", |_| {
            let steps = vec![step; 1500];
            [
                &[Bytes(start)][..],
                &steps,
                &[Bytes(end), TABLE, BY_EDX, RET],
            ]
            .concat()
        });
    }
}

/// A `rep stosd` writes one dword when the code puts 1 in ECX.
#[test]
fn a_repeated_write_of_one_dword_denies_the_class() {
    // The start; mov eax, address; rep stosd; mov eax, edx; the call by the table
    let made = |cells: &Cells, start: &'static [u8], at: usize| {
        let fill = Bytes(&[0xf3, 0xab, 0x8b, 0xc2]);
        let address = Address(0xb8, cells.vmts[at]);
        vec![Bytes(start), address, fill, TABLE, BY_EDX, RET]
    };
    // mov edx, eax; mov edi, eax; mov ecx, 1, and the same with jmp +0
    let first: [&'static [u8]; 2] = [
        &[0x8b, 0xd0, 0x8b, 0xf8, 0xb9, 1, 0, 0, 0],
        &[0x8b, 0xd0, 0x8b, 0xf8, 0xb9, 1, 0, 0, 0, 0xeb, 0],
    ];
    for start in first {
        assert_denied("one dword", |cells| made(cells, start, 2));
        assert_kept("the same class", &["declared-types"], &[0, 1], |cells| {
            made(cells, start, 0)
        });
    }
    // The function has the table of the class at hand, so what the write leaves has to be known.
    assert_denied("with the right table in a register", |cells| {
        // mov ebx, address, and then the same
        let right = Address(0xbb, cells.vmts[0]);
        [&[right][..], &made(cells, first[0], 2)].concat()
    });
    assert_perhaps_denied("a count that is not known", |cells| {
        made(cells, &[0x8b, 0xd0, 0x8b, 0xf8], 2)
    });
    let kept: [(&str, &'static [u8]); 3] = [
        // xor ecx, ecx
        ("none", &[0x8b, 0xd0, 0x8b, 0xf8, 0x31, 0xc9]),
        // lea edi, [eax+4]
        (
            "the next field",
            &[0x8b, 0xd0, 0x8d, 0x78, 4, 0xb9, 1, 0, 0, 0],
        ),
        // mov edi, esi
        (
            "another object",
            &[0x8b, 0xd0, 0x8b, 0xfe, 0xb9, 1, 0, 0, 0],
        ),
    ];
    for (name, start) in kept {
        assert_kept(name, &["declared-types"], &[0, 1], |cells| {
            made(cells, start, 2)
        });
    }
}

/// What the function received and kept in its frame is still that after a write in the object.
#[test]
fn an_object_kept_in_the_frame_can_be_denied() {
    // push ebp; mov ebp, esp; sub esp, 8; mov [ebp-4], eax; mov eax, [ebp-4]; `write`;
    // mov eax, [ebp-4]; the call by the table; leave
    let made = |write: Vec<Code<'static>>| {
        let start = &[
            0x55, 0x8b, 0xec, 0x83, 0xec, 8, 0x89, 0x45, 0xfc, 0x8b, 0x45, 0xfc,
        ];
        let read = Bytes(&[0x8b, 0x45, 0xfc]);
        [
            vec![Bytes(start)],
            write,
            vec![read, TABLE, BY_EDX, Bytes(&[0xc9]), RET],
        ]
        .concat()
    };
    assert_denied("by the place", |cells| {
        made(put_table(cells.vmts[2]).to_vec())
    });
    assert_denied("what a field of it has", |cells| {
        // As above, with mov ecx, [eax+8]; mov dword [ecx], address, and mov eax, [eax+8] at the end
        let start = &[
            0x55, 0x8b, 0xec, 0x83, 0xec, 8, 0x89, 0x45, 0xfc, 0x8b, 0x45, 0xfc, 0x8b, 0x48, 8,
            0xc7,
        ];
        let read = Bytes(&[0x8b, 0x45, 0xfc, 0x8b, 0x40, 8]);
        let last = [read, TABLE, BY_EDX, Bytes(&[0xc9]), RET];
        [&[Bytes(start), Address(1, cells.vmts[0])][..], &last].concat()
    });
    // mov ecx, address; mov [ebp-8], ecx; mov dword [eax+4], 0; mov ecx, [ebp-8]; mov [eax], ecx
    let by_places = |at: u32| {
        let between = &[
            0x89, 0x4d, 0xf8, 0xc7, 0x40, 4, 0, 0, 0, 0, 0x8b, 0x4d, 0xf8, 0x89, 0x08,
        ];
        made(vec![Address(0xb9, at), Bytes(between)])
    };
    assert_denied("both by places", |cells| by_places(cells.vmts[2]));
    let assumed = ["declared-types", "private-locals"];
    assert_kept("the same class", &assumed, &[0, 1], |cells| {
        by_places(cells.vmts[0])
    });
    assert_kept("another field", &assumed, &[0, 1], |cells| {
        // mov dword [eax+4], address
        made(vec![Bytes(&[0xc7, 0x40]), Address(4, cells.vmts[2])])
    });
}

/// A `push` writes in the object when ESP got an address there.
#[test]
fn a_push_in_the_object_denies_its_class() {
    // mov ecx, esp; `code`; mov esp, ecx
    let around = |code: &[Code<'static>]| {
        let last = [Bytes(&[0x8b, 0xe1]), TABLE, BY_EDX, RET];
        [&[Bytes(&[0x8b, 0xcc])], code, &last].concat()
    };
    let push = |cells: &Cells, table: usize| Address(0x68, cells.vmts[table]);
    let ways: [(&str, &'static [u8]); 9] = [
        ("lea", &[0x8d, 0x60, 4]),
        ("mov and add", &[0x8b, 0xe0, 0x83, 0xc4, 4]),
        ("mov and sub", &[0x8b, 0xe0, 0x83, 0xec, 0xfc]),
        ("two lea", &[0x8d, 0x60, 12, 0x8d, 0x64, 0x24, 0xf8]),
        // mov edx, eax; add edx, 4; xchg edx, esp
        ("xchg", &[0x8b, 0xd0, 0x83, 0xc2, 4, 0x87, 0xd4]),
        // lea esp, [eax+8]; push edx
        ("another push", &[0x8d, 0x60, 8, 0x52]),
        // lea esp, [eax]; pop edx
        ("a pop", &[0x8d, 0x20, 0x5a]),
        // lea esp, [eax+36]; pushad
        ("pushad", &[0x8d, 0x60, 36, 0x60]),
        // lea esp, [eax+4]; jmp +0
        ("another block", &[0x8d, 0x60, 4, 0xeb, 0]),
    ];
    for (name, way) in ways {
        assert_denied(name, |cells| around(&[Bytes(way), push(cells, 2)]));
        assert_kept(name, &["declared-types"], &[0, 1], |cells| {
            around(&[Bytes(way), push(cells, 0)])
        });
    }
    assert_denied("a register", |cells| {
        // mov edx, address; lea esp, [eax+4]; push edx
        let push = Bytes(&[0x8d, 0x60, 4, 0x52]);
        around(&[Address(0xba, cells.vmts[2]), push])
    });
    assert_denied("a register, with its own table at hand", |cells| {
        // mov edx, address; mov edx, [cell]; lea esp, [eax+4]; push edx
        let own = [Address(0xba, cells.vmts[0]), Bytes(&[0x8b])];
        let other = [Address(0x15, cells.other), Bytes(&[0x8d, 0x60, 4, 0x52])];
        around(&[own, other].concat())
    });
    // lea esp, [eax+32]; pushad, and then lea esp, [eax+4]; push ds
    for push in [&[0x8d, 0x60, 32, 0x60][..], &[0x8d, 0x60, 4, 0x1e]] {
        assert_perhaps_denied("values that are not known", |_| around(&[Bytes(push)]));
    }
    // lea esp, [eax+4], and mov edx, eax; add edx, 4 before xchg esp, edx and xchg edx, esp
    let ways: [&'static [u8]; 3] = [
        &[0x8d, 0x60, 4],
        &[0x8b, 0xd0, 0x83, 0xc2, 4, 0x87, 0xe2],
        &[0x8b, 0xd0, 0x83, 0xc2, 4, 0x87, 0xd4],
    ];
    for way in ways {
        assert_denied("ESP put back from EBP", |cells| {
            // push ebp; mov ebp, esp; `way`; push address; mov esp, ebp; the call; pop ebp
            let first = [Bytes(&[0x55, 0x8b, 0xec]), Bytes(way), push(cells, 2)];
            let last = [Bytes(&[0x8b, 0xe5]), TABLE, BY_EDX, Bytes(&[0x5d]), RET];
            [&first[..], &last].concat()
        });
    }
    let by_frame: [(&str, &'static [u8]); 5] = [
        // mov ebp, eax; lea esp, [ebp+4]
        ("lea from EBP", &[0x8b, 0xe8, 0x8d, 0x65, 4]),
        // mov ebp, eax; leave
        ("leave", &[0x8b, 0xe8, 0xc9]),
        // lea ebp, [eax+4]; mov esp, ebp
        ("mov from EBP", &[0x8d, 0x68, 4, 0x8b, 0xe5]),
        // lea ebp, [eax+8]; lea esp, [ebp-4]
        ("lea twice", &[0x8d, 0x68, 8, 0x8d, 0x65, 0xfc]),
        // lea ebp, [eax+4]; xchg esp, ebp
        ("xchg with EBP", &[0x8d, 0x68, 4, 0x87, 0xe5]),
    ];
    for (name, way) in by_frame {
        let made = |cells: &Cells, table: usize| {
            // push ebp; mov ecx, esp; and at the end mov esp, ecx; pop ebp after the call
            let first = [Bytes(&[0x55, 0x8b, 0xcc]), Bytes(way), push(cells, table)];
            let last = [Bytes(&[0x8b, 0xe1]), TABLE, BY_EDX, Bytes(&[0x5d]), RET];
            [&first[..], &last].concat()
        };
        assert_denied(name, |cells| made(cells, 2));
        assert_kept(name, &["declared-types"], &[0, 1], |cells| made(cells, 0));
    }
    assert_denied("by EBP, with no other move of ESP", |cells| {
        // push ebp; mov ebp, eax; lea esp, [ebp+4]; push address
        let first = Bytes(&[0x55, 0x8b, 0xe8, 0x8d, 0x65, 4]);
        vec![first, push(cells, 2), TABLE, BY_EDX, RET]
    });
    assert_denied("after a call", |cells| {
        // push ebx; mov ebx, eax; call; mov ecx, esp; mov esp, ebx; add esp, 4; push address;
        // mov esp, ecx; mov eax, ebx; the call by the table; pop ebx
        let first = [Bytes(&[0x53, 0x8b, 0xd8]), Call(cells.start)];
        let write = Bytes(&[0x8b, 0xcc, 0x8b, 0xe3, 0x83, 0xc4, 4]);
        let back = Bytes(&[0x8b, 0xe1, 0x8b, 0xc3]);
        let last = [back, TABLE, BY_EDX, Bytes(&[0x5b]), RET];
        [&first[..], &[write, push(cells, 2)], &last].concat()
    });
    let kept: [(&str, &'static [u8]); 4] = [
        // lea esp, [eax]; pop esp
        ("where a pop puts ESP", &[0x8d, 0x20, 0x5c]),
        ("the next field", &[0x8d, 0x60, 8]),
        ("before the object", &[0x8b, 0xe0]),
        // lea esp, [eax+4]; mov esp, ecx
        ("after ESP is put back", &[0x8d, 0x60, 4, 0x8b, 0xe1]),
    ];
    for (name, way) in kept {
        assert_kept(name, &["declared-types"], &[0, 1], |cells| {
            around(&[Bytes(way), push(cells, 2)])
        });
    }
}

/// A call may not keep the register of the object, but the reader has what the write had when
/// nothing changes that register between the two.
#[test]
fn a_write_after_a_call_denies_what_reads_the_same_register() {
    // push ebx; mov ebx, eax; call; `code`; pop ebx
    let after = |cells: &Cells, code: &[Code<'static>]| {
        let first = [Bytes(&[0x53, 0x8b, 0xd8]), Call(cells.start)];
        let last = [TABLE, BY_EDX, Bytes(&[0x5b]), RET];
        [&first[..], code, &last].concat()
    };
    let object = |table: usize| {
        move |cells: &Cells| {
            // mov dword [ebx], address; mov eax, ebx
            let write = [Bytes(&[0xc7]), Address(3, cells.vmts[table])];
            after(cells, &[&write[..], &[Bytes(&[0x8b, 0xc3])]].concat())
        }
    };
    assert_denied("the object", object(2));
    let assumed = ["abi-assumed", "declared-types"];
    assert_kept("its own table", &assumed, &[0, 1], object(0));
    assert_denied("a displacement added and taken", |cells| {
        // lea ecx, [ebx+8]; mov dword [ecx-8], address; mov eax, ebx
        let place = Bytes(&[0x8d, 0x4b, 8, 0xc7, 0x41]);
        let write = [place, Address(0xf8, cells.vmts[2]), Bytes(&[0x8b, 0xc3])];
        after(cells, &write)
    });
    // test ecx, ecx; je to the end of a block, before or after the write
    assert_denied("in the block before", |cells| {
        let write = [Bytes(&[0xc7]), Address(3, cells.vmts[2])];
        let branch = Bytes(&[0x85, 0xc9, 0x74, 1, 0x90, 0x8b, 0xc3]);
        after(cells, &[&write[..], &[branch]].concat())
    });
    assert_perhaps_denied("on one of two ways", |cells| {
        // test ecx, ecx; je past the write; mov eax, ebx
        let branch = Bytes(&[0x85, 0xc9, 0x74, 6, 0xc7]);
        after(
            cells,
            &[branch, Address(3, cells.vmts[2]), Bytes(&[0x8b, 0xc3])],
        )
    });
    assert_perhaps_denied("a register that changes on the way", |cells| {
        // push esi; mov esi, eax; the call; mov dword [esi], address; test ecx, ecx; je past a
        // mov esi, ebx; mov eax, esi
        let first = [
            Bytes(&[0x53, 0x56, 0x8b, 0xd8, 0x8b, 0xf0]),
            Call(cells.start),
        ];
        let write = [Bytes(&[0xc7]), Address(6, cells.vmts[2])];
        let branch = Bytes(&[0x85, 0xc9, 0x74, 2, 0x8b, 0xf3, 0x8b, 0xc6]);
        let last = [branch, TABLE, BY_EDX, Bytes(&[0x5e, 0x5b]), RET];
        [&first[..], &write, &last].concat()
    });
    let field = |table: usize| {
        move |cells: &Cells| {
            // mov ecx, [ebx+8]; mov dword [ecx], address; mov eax, [ebx+8]
            let write = [Bytes(&[0x8b, 0x4b, 8, 0xc7]), Address(1, cells.vmts[table])];
            after(cells, &[&write[..], &[Bytes(&[0x8b, 0x43, 8])]].concat())
        }
    };
    assert_denied("the object of a field", field(0));
    let assumed = ["abi-assumed", "declared-types", "published-field"];
    assert_kept(
        "the own table of the object of a field",
        &assumed,
        &[2],
        field(2),
    );
}

/// The object of the write is that of the read only if the call keeps both registers, which is
/// enough to take the class away.
#[test]
fn a_write_by_another_register_after_a_call_denies_the_class() {
    // push ebx; push esi; mov ebx, eax; mov esi, eax; call; `code`; pop esi; pop ebx
    let after = |cells: &Cells, code: &[Code<'static>]| {
        let first = Bytes(&[0x53, 0x56, 0x8b, 0xd8, 0x8b, 0xf0]);
        let last = [TABLE, BY_EDX, Bytes(&[0x5e, 0x5b]), RET];
        [&[first, Call(cells.start)][..], code, &last].concat()
    };
    assert_perhaps_denied("the object", |cells| {
        // mov dword [ebx], address; mov eax, esi
        let write = [
            Bytes(&[0xc7]),
            Address(3, cells.vmts[2]),
            Bytes(&[0x8b, 0xc6]),
        ];
        after(cells, &write)
    });
    assert_perhaps_denied("a call before the copy", |cells| {
        // mov dword [esi], address; call; mov eax, esi
        let write = [Bytes(&[0xc7]), Address(6, cells.vmts[2]), Call(cells.start)];
        after(cells, &[&write[..], &[Bytes(&[0x8b, 0xc6])]].concat())
    });
    assert_perhaps_denied("in the block before", |cells| {
        // mov dword [esi], address; test ecx, ecx; je to the end of the block; mov eax, ebx
        let write = [Bytes(&[0xc7]), Address(6, cells.vmts[2])];
        let branch = Bytes(&[0x85, 0xc9, 0x74, 1, 0x90, 0x8b, 0xc3]);
        after(cells, &[&write[..], &[branch]].concat())
    });
    // The second turn reads by EBX what ESI had in the first one.
    for (name, is_before) in [("before", true), ("after", false)] {
        assert_perhaps_denied(name, |cells| {
            // mov dword [ebx], address; and in a loop mov edx, [ebx] with, before it,
            // mov dword [esi], address, or after it, mov dword [ebx], address, and then
            // mov ebx, esi; dec ecx; jne to its start. Then mov eax, ebx.
            let start = [Bytes(&[0xc7]), Address(3, cells.vmts[2])];
            let load = Bytes(&[0x8b, 0x13]);
            let write = |to| [Bytes(&[0xc7]), Address(to, cells.vmts[2])];
            let again = Bytes(&[0x8b, 0xde, 0x49, 0x75, 0xf3]);
            let turn = match is_before {
                true => [write(6)[0], write(6)[1], load],
                false => [load, write(3)[0], write(3)[1]],
            };
            let first = [
                Bytes(&[0x53, 0x56, 0x8b, 0xd8, 0x8b, 0xf0]),
                Call(cells.start),
            ];
            let start = if is_before { &[] } else { &start[..] };
            let last = [again, BY_EDX, Bytes(&[0x5e, 0x5b]), RET];
            [&first[..], start, &turn, &last].concat()
        });
    }
    assert_perhaps_denied("the place of the object", |cells| {
        // mov ecx, [ebx+8]; mov dword [ecx], address; mov eax, [esi+8]
        let load = Bytes(&[0x8b, 0x4b, 8, 0xc7]);
        after(
            cells,
            &[load, Address(1, cells.vmts[0]), Bytes(&[0x8b, 0x46, 8])],
        )
    });
    // The write is in the object whatever the call keeps, which only says what it leaves.
    assert_denied("the table", |cells| {
        // push ebx; mov ebx, address; call; a new object; mov [eax], ebx
        let table = Address(0xbb, cells.vmts[2]);
        let first = [Bytes(&[0x53]), table, Call(cells.start), NEW];
        let new = [Address(EAX_CELL, cells.square), Call(cells.create)];
        let last = [Bytes(&[0x89, 0x18]), TABLE, BY_EDX, Bytes(&[0x5b]), RET];
        [&first[..], &new, &last].concat()
    });
}

/// A number that no relocation shows is no address, even one that a table has.
#[test]
fn a_table_without_a_relocation_is_none() {
    for left in [false, true] {
        let mut made = method(|cells| {
            let [put, address] = put_table(cells.vmts[0]);
            vec![put, address, TABLE, BY_EDX, RET]
        });
        if left {
            // Where the address is, after the two bytes of the instruction before it.
            let start = made.site - 8;
            made.package.leave_unrelocated(start + 2);
        }
        let seen = made.answer(&VcallOptions::default());
        assert_eq!(seen.level == "candidate", left);
    }
}

/// A cell that something can write may have any table.
#[test]
fn a_table_of_a_cell_is_known_when_nothing_can_change_it() {
    let level = |is_own: bool, flags: u32| {
        let made = method(|cells| {
            // mov ecx, [cell]; mov [eax], ecx
            let cell = if is_own { cells.shape } else { cells.other };
            let write = [Address(ECX_CELL, cell), Bytes(&[0x89, 0x08])];
            [&[ECX][..], &write, &[TABLE, BY_EDX, RET]].concat()
        });
        let change = |_: &Shapes, file: &mut [u8]| put32(file, SECTIONS + 36, flags);
        made.with(change).0.level
    };
    for flags in [0x6000_0020, 0xe000_0020] {
        assert_eq!(level(false, flags), "candidate");
        assert_eq!(level(true, flags), "conditional");
    }
}

/// One that can change may have any table, with the own one at hand or not.
#[test]
fn a_cell_that_can_change_is_not_known() {
    let made = method(|cells| {
        // mov edx, address; mov ecx, [cell]; mov [eax], ecx
        let first = [Address(0xba, cells.vmts[0]), ECX];
        let write = [Address(ECX_CELL, cells.other), Bytes(&[0x89, 0x08])];
        [&first[..], &write, &[TABLE, BY_EDX, RET]].concat()
    });
    for flags in [0x6000_0020, 0xe000_0020] {
        let change = |_: &Shapes, file: &mut [u8]| put32(file, SECTIONS + 36, flags);
        assert_eq!(made.with(change).0.level, "candidate");
    }
}

/// A table with the form of a class that was not read may be the one of a class below.
#[test]
fn a_table_of_a_class_that_was_not_read_keeps_the_answer() {
    let mut made = method(|cells| {
        let [put, address] = put_table(cells.vmts[1]);
        vec![put, address, TABLE, BY_EDX, RET]
    });
    let name = made.square.vmt - 44;
    made.package.patch(name, 0);
    let seen = made.answer(&VcallOptions::default());
    assert_eq!(
        (seen.level, seen.missing.len()),
        ("conditional", 0),
        "{seen:?}"
    );
}

/// What the frame has after a call is only supposed, so it is not certain to be the table.
#[test]
fn a_value_that_a_call_may_change_in_the_frame_denies_the_class() {
    let made = |cells: &Cells, is_popped: bool| {
        // push ebx; mov ebx, eax; push address; call; test ecx, ecx; je to the second way;
        // mov dword [ebx], address; pop ecx; jmp past the second way; pop dword [ebx] or
        // mov dword [ebx], address and pop ecx; mov eax, ebx
        let write = [Bytes(&[0xc7]), Address(3, cells.vmts[2])];
        let first = [Bytes(&[0x53, 0x8b, 0xd8]), Address(0x68, cells.vmts[2])];
        let branch = [Call(cells.start), Bytes(&[0x85, 0xc9, 0x74, 9])];
        let two = match is_popped {
            true => vec![Bytes(&[0x59, 0xeb, 2, 0x8f, 0x03])],
            false => vec![Bytes(&[0x59, 0xeb, 7]), write[0], write[1], Bytes(&[0x59])],
        };
        let last = [Bytes(&[0x8b, 0xc3]), TABLE, BY_EDX, Bytes(&[0x5b]), RET];
        [&first[..], &branch, &write, &two, &last].concat()
    };
    assert_perhaps_denied("a pop", |cells| made(cells, true));
    assert_denied("the address", |cells| made(cells, false));
}

/// A write through a register that only a call kept, at a place of the frame that EBP gives after
/// the call, may be anywhere, and does not bring the class back.
#[test]
fn a_write_in_the_frame_after_a_call_does_not_bring_the_class_back() {
    assert_perhaps_denied("by EBP", |cells| {
        // push ebp; mov ebp, esp; push ecx; push ebx; mov ebx, eax; call;
        // mov dword [ebx], address; mov [ebp-4], ecx; mov eax, ebx
        let first = Bytes(&[0x55, 0x8b, 0xec, 0x51, 0x53, 0x8b, 0xd8]);
        let write = [Bytes(&[0xc7]), Address(3, cells.vmts[2])];
        let own = Bytes(&[0x89, 0x4d, 0xfc, 0x8b, 0xc3]);
        let last = [own, TABLE, BY_EDX, Bytes(&[0x5b, 0x59, 0x5d]), RET];
        [&[first, Call(cells.start)][..], &write, &last].concat()
    });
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

/// Each way can write through what it loaded itself, and nothing may change the field between the
/// load of each one and the last load.
#[test]
fn each_way_can_write_through_a_load_of_its_own() {
    let ways = |cells: &Cells, second: &'static [u8]| {
        // test edx, edx; je to the second way; mov ecx, [eax+8]; mov dword [ecx], address; jmp
        // past the second one; `second`; mov dword [ecx], address
        let address = Address(1, cells.vmts[0]);
        let first = Bytes(&[0x85, 0xd2, 0x74, 11, 0x8b, 0x48, 8, 0xc7]);
        let first = [first, address, Bytes(&[0xeb, 9]), Bytes(second), address];
        [&first[..], &[FIELD, TABLE, BY_EDX, RET]].concat()
    };
    // mov ecx, [eax+8] and mov ecx, [eax+12]
    assert_denied("the same field", |cells| {
        ways(cells, &[0x8b, 0x48, 8, 0xc7])
    });
    assert_perhaps_denied("a push after ESP was loaded from the field", |cells| {
        // push ebp; mov ebp, esp; mov esp, [eax+8]; add esp, 4; push address; mov esp, ebp; the
        // call by the table; pop ebp
        let push = Bytes(&[0x55, 0x8b, 0xec, 0x8b, 0x60, 8, 0x83, 0xc4, 4]);
        let back = [Address(0x68, cells.vmts[0]), Bytes(&[0x8b, 0xe5])];
        let last = [FIELD, TABLE, BY_EDX, Bytes(&[0x5d]), RET];
        [&[push][..], &back, &last].concat()
    });
    let assumed = ["declared-types", "published-field"];
    let kept = |name, code: &dyn Fn(&Cells) -> Vec<Code<'static>>| {
        assert_kept(name, &assumed, &[2], code);
    };
    let denied = |name, code: &dyn Fn(&Cells) -> Vec<Code<'static>>| {
        assert_perhaps_denied(name, code);
    };
    denied("another field in one of the ways", &|cells| {
        ways(cells, &[0x8b, 0x48, 12, 0xc7])
    });
    denied("a field that changed between the two loads", &|cells| {
        // push ebx; mov ecx, [eax+8]; mov [eax+8], edx; mov ebx, [eax+8]; test edx, edx; je to
        // the second way; mov dword [ebx], address; jmp past the second one; mov dword [ecx],
        // address
        let first = Bytes(&[0x53, 0x8b, 0x48, 8, 0x89, 0x50, 8, 0x8b, 0x58, 8]);
        let one = [
            Bytes(&[0x85, 0xd2, 0x74, 8, 0xc7]),
            Address(3, cells.vmts[0]),
        ];
        let two = [Bytes(&[0xeb, 6, 0xc7]), Address(1, cells.vmts[0])];
        let last = [FIELD, TABLE, BY_EDX, Bytes(&[0x5b]), RET];
        [&[first][..], &one, &two, &last].concat()
    });
    denied(
        "a change before the load that the code has first",
        &|cells| {
            // push ebx; jmp to the first load. mov [eax+8], edx; mov ecx, [eax+8]; jmp past.
            // mov ebx, [eax+8]; jmp to the start of the last line. test edx, edx; je to the second
            // way; mov dword [ecx], address; jmp past it; mov dword [ebx], address
            let first = [
                Bytes(&[0x53, 0xeb, 8, 0x89, 0x50, 8, 0x8b, 0x48, 8, 0xeb, 5]),
                Bytes(&[0x8b, 0x58, 8, 0xeb, 0xf3]),
            ];
            let one = [
                Bytes(&[0x85, 0xd2, 0x74, 8, 0xc7]),
                Address(1, cells.vmts[0]),
            ];
            let two = [Bytes(&[0xeb, 6, 0xc7]), Address(3, cells.vmts[0])];
            let last = [FIELD, TABLE, BY_EDX, Bytes(&[0x5b]), RET];
            [&first[..], &one, &two, &last].concat()
        },
    );
    denied("a write elsewhere between a load and its write", &|cells| {
        // mov ecx, [eax+8]; mov [edx], edx; mov dword [ecx], address
        let put = Bytes(&[0x8b, 0x48, 8, 0x89, 0x12, 0xc7]);
        vec![put, Address(1, cells.vmts[0]), FIELD, TABLE, BY_EDX, RET]
    });
    kept("a write in what another field has", &|cells| {
        // mov ecx, eax; mov edx, [eax+12]; mov dword [edx], address; mov eax, [ecx+8]; the table;
        // mov ecx, [ecx+8]; mov dword [ecx], address
        let other = Bytes(&[0x8b, 0xc8, 0x8b, 0x50, 12, 0xc7]);
        let load = Bytes(&[0x8b, 0x41, 8]);
        let later = Bytes(&[0x8b, 0x49, 8, 0xc7]);
        let (address, last) = (Address(2, cells.vmts[0]), Address(1, cells.vmts[0]));
        vec![other, address, load, TABLE, later, last, BY_EDX, RET]
    });
}

/// The work can end in any part of the search for two loads and for what each one writes. The site
/// then has no answer and the run says the quota, and never the type that the writes deny.
#[test]
fn a_quota_in_the_search_of_two_loads_is_told() {
    let made = method(|cells| {
        // As the same field above, by each way.
        let address = Address(1, cells.vmts[0]);
        let first = Bytes(&[0x85, 0xd2, 0x74, 11, 0x8b, 0x48, 8, 0xc7]);
        let second = Bytes(&[0x8b, 0x48, 8, 0xc7]);
        let first = [first, address, Bytes(&[0xeb, 9]), second, address];
        [&first[..], &[FIELD, TABLE, BY_EDX, RET]].concat()
    });
    let file = made.package.build();
    let run = |session_work| {
        let mut limits = CfgLimits::for_budget(&Budget::default(), 1 << 20);
        limits.session_work = session_work;
        let options = VcallOptions {
            session_limits: Some(limits),
            ..VcallOptions::default()
        };
        let mut run = ask(&[&file], &[made.site], &options);
        (run.answers.remove(0).unwrap(), run.report)
    };
    let whole = run(1 << 20).0;
    assert_eq!(
        (whole.level, &whole.missing[..]),
        ("candidate", &["object-type"][..])
    );
    let mut ends = [0; 2];
    for work in (0..40_000).step_by(20) {
        let (seen, report) = run(work);
        let is_cut = report.incomplete.sites + report.unread.sites > 0;
        assert!(is_cut || seen == whole, "{work}: {seen:?}");
        assert_ne!(seen.level, "conditional", "{work}: {seen:?}");
        ends[usize::from(is_cut)] += 1;
    }
    assert!(ends[0] > 100 && ends[1] > 100, "{ends:?}");
}

/// The table has to be one that no class that the object may have can have, and one way that puts
/// such a table is enough.
#[test]
fn a_table_that_one_of_two_classes_can_have_denies_nothing() {
    let answer = |write: bool| {
        let mut app = App::new();
        let cast = as_cast(&mut app.package);
        app.package.export("@System@@AsClass$qqrv", cast);
        let (leaf, base) = (app.leaf, app.base);
        let [load, of, call, ..] = cast_to(base.cell, cast);
        // mov edx, [cell of the other]; test ecx, ecx; je to the call
        let either = [
            Bytes(&[0x85, 0xc9, 0x8b]),
            Address(0x15, leaf.cell),
            Bytes(&[0x74, 6]),
        ];
        let write = match write {
            true => put_table(base.vmt).to_vec(),
            false => Vec::new(),
        };
        let code = [
            &either[..],
            &[load, of, call],
            &write,
            &[TABLE, BY_EDX, RET],
        ]
        .concat();
        let site = app.function(&code).1;
        one(&[&app.package.build()], site, &VcallOptions::default())
    };
    let (without, with) = (answer(false), answer(true));
    assert_eq!(with.level, "conditional");
    assert_eq!((with.level, with.rows), (without.level, without.rows));
}

/// That a class is not below another one can rest on a module given, or nothing says it. Its table
/// then denies nothing.
#[test]
fn a_table_of_a_class_with_a_parent_elsewhere_denies_nothing() {
    // The parent is no class, a class of another module without a parent, or one with its own.
    let answer = |parents: u32| {
        let mut far = Package::new("far.bpl");
        let object = far.class(Class {
            name: b"TObject",
            ..Class::default()
        });
        let class = far.class(Class {
            name: b"TFar",
            parent: if parents == 2 { object.cell } else { 0 },
            ..Class::default()
        });
        far.export("@Far@TFar@", class.vmt);
        let mut app = App::new();
        let cast = as_cast(&mut app.package);
        app.package.export("@System@@AsClass$qqrv", cast);
        let parent = match parents {
            0 => 0,
            _ => app.package.import("far.bpl", "@Far@TFar@"),
        };
        let below = app.package.class(Class {
            name: b"TBelow",
            parent,
            methods: &app.methods[..2],
            ..Class::default()
        });
        app.package.class(Class {
            name: b"TObject",
            ..Class::default()
        });
        let [load, of, call, ..] = cast_to(app.leaf.cell, cast);
        let [put, address] = put_table(below.vmt);
        let code = [load, of, call, put, address, TABLE, BY_EDX, RET];
        let site = app.function(&code).1;
        let files = [app.package.build(), far.build()];
        let files = files.each_ref().map(|file| &file[..]);
        one(&files, site, &VcallOptions::default()).level
    };
    assert_eq!([0, 1, 2].map(answer), ["conditional"; 3]);
}

/// The write in the field is found from the start of the block, however far it is.
#[test]
fn an_object_put_in_a_field_long_before_denies_its_class() {
    for count in [0, 15, 16, 400] {
        assert_denied(&count.to_string(), |cells| {
            // mov dword [edx], address; mov [eax+8], edx; inc ecx, many times; mov eax, [eax+8]
            let mut code = vec![PUT, Address(2, cells.vmts[0]), Bytes(&[0x89, 0x50, 8])];
            code.extend(std::iter::repeat_n(Bytes(&[0x41]), count));
            code.extend([FIELD, TABLE, BY_EDX, RET]);
            code
        });
    }
}

/// The class of what the function puts in a field is compared with that of the field.
#[test]
fn an_object_put_in_a_field_counts_by_its_class() {
    let denied = |name, code: &dyn Fn(&Cells) -> Vec<Code<'static>>| {
        assert_perhaps_denied(name, code);
    };
    denied("a new object of another class", &|cells| {
        // push ebx; mov ebx, eax; a new object; mov [ebx+8], eax; mov eax, [ebx+8]
        let new = [NEW, Address(EAX_CELL, cells.square), Call(cells.create)];
        let first = [&[Bytes(&[0x53, 0x8b, 0xd8])][..], &new].concat();
        let store = Bytes(&[0x89, 0x43, 8, 0x8b, 0x43, 8]);
        [&first[..], &[store, TABLE, BY_EDX, Bytes(&[0x5b]), RET]].concat()
    });
    denied("an object that the file has", &|cells| {
        // mov dword [eax+8], address, of a dword with the table of TSquare
        let put = [Bytes(&[0xc7, 0x40]), Address(8, cells.square)];
        [&put[..], &[FIELD, TABLE, BY_EDX, RET]].concat()
    });
    denied("after the table of another one was written", &|cells| {
        // mov ecx, [eax+8]; mov dword [ecx], address; mov [eax+8], edx
        let [put, address] = [Bytes(&[0x8b, 0x48, 8, 0xc7]), Address(1, cells.vmts[0])];
        let other = Bytes(&[0x89, 0x50, 8]);
        vec![put, address, other, FIELD, TABLE, BY_EDX, RET]
    });
    denied("before the table of another one is written", &|cells| {
        // mov ecx, [eax+8]; mov [eax+8], edx; mov dword [ecx], address
        let put = Bytes(&[0x8b, 0x48, 8, 0x89, 0x50, 8, 0xc7]);
        vec![put, Address(1, cells.vmts[0]), FIELD, TABLE, BY_EDX, RET]
    });
    denied("a push in the field", &|cells| {
        // mov ecx, [eax+8]; mov dword [ecx], address; mov ecx, esp; lea esp, [eax+12]; push edx;
        // mov esp, ecx
        let [put, address] = [Bytes(&[0x8b, 0x48, 8, 0xc7]), Address(1, cells.vmts[0])];
        let push = Bytes(&[0x8b, 0xcc, 0x8d, 0x60, 12, 0x52, 0x8b, 0xe1]);
        vec![put, address, push, FIELD, TABLE, BY_EDX, RET]
    });
}

/// A routine that is called after the write may give the table back, which is not certain.
#[test]
fn a_call_after_the_write_does_not_bring_the_answer_back() {
    let made = |cells: &Cells, routine: u32| {
        // push ebx; mov ebx, eax; mov dword [ebx], address; call; mov eax, ebx
        let first = Bytes(&[0x53, 0x8b, 0xd8, 0xc7]);
        let call = [Address(3, cells.vmts[2]), Call(routine)];
        let last = [Bytes(&[0x8b, 0xc3]), TABLE, BY_EDX, Bytes(&[0x5b]), RET];
        [&[first][..], &call, &last].concat()
    };
    assert_perhaps_denied("this one, which writes", |cells| made(cells, cells.start));
    assert_denied("one that only returns", |cells| made(cells, cells.returns));
}

/// The bytes of a number say which tables it can leave in an object, wherever it is written.
#[test]
fn a_number_written_after_the_table_can_deny_the_class() {
    let after = |cells: &Cells, code: &[Code<'static>]| {
        let last = [TABLE, BY_EDX, RET];
        [&put_table(cells.vmts[2])[..], code, &last].concat()
    };
    // mov dword [ecx], 1
    let one = Bytes(&[0xc7, 0x01, 1, 0, 0, 0]);
    assert_denied("at an address", |cells| {
        // mov dword [cell], 1
        let at = Address(0x05, cells.other);
        after(cells, &[Bytes(&[0xc7]), at, Bytes(&[1, 0, 0, 0])])
    });
    assert_denied("by a register", |cells| after(cells, &[one]));
    assert_denied("a byte", |cells| {
        // mov byte [ecx], 1
        after(cells, &[Bytes(&[0xc6, 0x01, 1])])
    });
    assert_denied("from a register", |cells| {
        // xor edx, edx; mov [ecx], edx
        after(cells, &[Bytes(&[0x33, 0xd2, 0x89, 0x11])])
    });
    assert_perhaps_denied("its own table", |cells| {
        // mov dword [ecx], address
        after(cells, &[PUT, Address(0x01, cells.vmts[0])])
    });
    assert_perhaps_denied("one that is not known", |cells| {
        // mov dword [ecx], 1; mov [ecx], dl
        after(cells, &[one, Bytes(&[0x88, 0x11])])
    });
    assert_perhaps_denied("a table that is not known", |_| {
        // lea ecx, [ecx+edx]; mov [eax], ecx; mov dword [ecx], 1
        let write = Bytes(&[0x8d, 0x0c, 0x11, 0x89, 0x08]);
        vec![write, one, TABLE, BY_EDX, RET]
    });
    let field = |cells: &Cells, code: &[Code<'static>]| {
        // mov ecx, [eax+8]; mov dword [ecx], address; `code`; mov eax, [eax+8]
        let first = [Bytes(&[0x8b, 0x48, 8, 0xc7]), Address(1, cells.vmts[0])];
        [&first[..], code, &[FIELD, TABLE, BY_EDX, RET]].concat()
    };
    assert_denied("in a field", |cells| field(cells, &[]));
    assert_perhaps_denied("where the object was", |cells| {
        // mov dword [edx], 1
        field(cells, &[Bytes(&[0xc7, 0x02, 1, 0, 0, 0])])
    });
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
    for (to, opens) in [(-1, false), (0, true), (1, true)] {
        let mut made = Passing::new();
        let (start, site) = made.unnamed(&BODY);
        let leaf = made.app.leaf;
        let [load, of, cast, ..] = cast_to(leaf.cell, made.cast);
        let number = start.wrapping_add_signed(to - 1).to_le_bytes();
        // mov ecx, number; inc ecx; mov [ebx+8], ecx; call [ebx+8]
        let by_register = [
            Bytes(&[0xb9]),
            Bytes(&number),
            Bytes(&[0x41, 0x89, 0x4b, 8, 0xff, 0x53, 8]),
        ];
        let code = [&by_register[..], &[load, of, cast, Call(start), RET]].concat();
        made.app.function(&code);
        let seen = made.answer(site);
        if opens {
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

/// EBP is only supposed to be the same after a call. What the code puts in a place and takes from
/// there before another call is the same value anyway.
#[test]
fn a_caller_that_calls_by_what_was_in_memory_takes_the_type_away() {
    let answer_after = |before: &'static [u8], calls: &dyn Fn(u32) -> Vec<Code<'static>>| {
        let mut made = Passing::new();
        let (start, site) = made.unnamed(&BODY);
        let leaf = made.app.leaf;
        let [load, of, cast, ..] = cast_to(leaf.cell, made.cast);
        let number = (start - 1).to_le_bytes();
        // push ebp; mov ebp, esp; push eax; push eax; the first call; `before`;
        // mov ecx, number; inc ecx
        let first = [Bytes(&[0x55, 0x8b, 0xec, 0x50, 0x50]), load, of, cast];
        let by = [
            Call(start),
            Bytes(before),
            Bytes(&[0xb9]),
            Bytes(&number),
            Bytes(&[0x41]),
        ];
        let last = [Bytes(&[0x8b, 0xe5, 0x5d]), RET];
        made.app
            .function(&[&first[..], &by, &calls(leaf.cell), &last].concat());
        let seen = made.answer(site);
        (seen.level, seen.missing)
    };
    let answer = |calls: &dyn Fn(u32) -> Vec<Code<'static>>| answer_after(&[], calls);
    let open: [(&str, &'static [u8]); 8] = [
        (
            "mov [ebp-4], ecx; call [ebp-4]",
            &[0x89, 0x4d, 0xfc, 0xff, 0x55, 0xfc],
        ),
        (
            "mov [ebp-4], ecx; mov edx, [ebp-4]; mov [ebx+8], edx; call [ebx+8]",
            &[
                0x89, 0x4d, 0xfc, 0x8b, 0x55, 0xfc, 0x89, 0x53, 8, 0xff, 0x53, 8,
            ],
        ),
        (
            "push ecx; pop edx; mov [ebx+8], edx; call [ebx+8]",
            &[0x51, 0x5a, 0x89, 0x53, 8, 0xff, 0x53, 8],
        ),
        (
            "lea edx, [ebp-8]; mov [edx+4], ecx; mov [ebp-8], eax; call [ebp-4]",
            &[
                0x8d, 0x55, 0xf8, 0x89, 0x4a, 4, 0x89, 0x45, 0xf8, 0xff, 0x55, 0xfc,
            ],
        ),
        (
            "dec ecx; push ecx; pop edx; add edx, 1; mov [ebx+8], edx; call [ebx+8]",
            &[
                0x49, 0x51, 0x5a, 0x83, 0xc2, 1, 0x89, 0x53, 8, 0xff, 0x53, 8,
            ],
        ),
        (
            "push ecx; push eax; pop edx; pop edx; mov [ebx+8], edx; call [ebx+8]",
            &[0x51, 0x50, 0x5a, 0x5a, 0x89, 0x53, 8, 0xff, 0x53, 8],
        ),
        (
            "mov [ebx+8], ecx; xchg ebx, esi; call [esi+8]",
            &[0x89, 0x4b, 8, 0x87, 0xde, 0xff, 0x56, 8],
        ),
        (
            "mov edx, [ebp-4] in a frame of its own; leave; mov [ebx+8], edx; call [ebx+8]",
            &[
                0x55, 0x8b, 0xec, 0x89, 0x4d, 0xfc, 0x8b, 0x55, 0xfc, 0xc9, 0x89, 0x53, 8, 0xff,
                0x53, 8,
            ],
        ),
    ];
    let every = ("candidate", vec!["every-caller"]);
    for (name, calls) in open {
        assert_eq!(answer(&|_| vec![Bytes(calls)]), every, "{name}");
    }
    // mov [cell], ecx; call [cell]
    let by_cell = |cell| {
        let put = [Bytes(&[0x89]), Address(0x0d, cell), Bytes(&[0xff])];
        [&put[..], &[Address(0x15, cell)]].concat()
    };
    assert_eq!(answer(&by_cell), every);
    // call eax, before ecx has the address; push ecx; pop edx; mov [ebx+8], edx; call [ebx+8]
    let second = |_| vec![Bytes(&[0x51, 0x5a, 0x89, 0x53, 8, 0xff, 0x53, 8])];
    assert_eq!(answer_after(&[0xff, 0xd0], &second), every);
    let closed: [(&str, &'static [u8]); 12] = [
        (
            "mov [ebp-4], ecx; mov [eax], dx; call [ebp-4]",
            &[0x89, 0x4d, 0xfc, 0x66, 0x89, 0x10, 0xff, 0x55, 0xfc],
        ),
        (
            "mov [ebx-4], ecx; mov [esi], eax; call [esi-4]",
            &[0x89, 0x4b, 0xfc, 0x89, 0x06, 0xff, 0x56, 0xfc],
        ),
        (
            "mov [ebx-2], ecx; mov [ebx], eax; call [ebx-2]",
            &[0x89, 0x4b, 0xfe, 0x89, 0x03, 0xff, 0x53, 0xfe],
        ),
        (
            "mov [ebx], ecx; mov [ebx-2], eax; call [ebx]",
            &[0x89, 0x0b, 0x89, 0x43, 0xfe, 0xff, 0x13],
        ),
        (
            "mov [ebp-4], ecx; call [ebp-8]",
            &[0x89, 0x4d, 0xfc, 0xff, 0x55, 0xf8],
        ),
        (
            "mov [ebp-4], ecx; mov [ebp-6], eax; call [ebp-4]",
            &[0x89, 0x4d, 0xfc, 0x89, 0x45, 0xfa, 0xff, 0x55, 0xfc],
        ),
        (
            "mov [ebp-4], ecx; mov [ebp-2], eax; call [ebp-4]",
            &[0x89, 0x4d, 0xfc, 0x89, 0x45, 0xfe, 0xff, 0x55, 0xfc],
        ),
        (
            "mov [ebp-4], ecx; mov [eax], edx; call [ebp-4]",
            &[0x89, 0x4d, 0xfc, 0x89, 0x10, 0xff, 0x55, 0xfc],
        ),
        (
            "mov [ebp-4], cx; call [ebp-4]",
            &[0x66, 0x89, 0x4d, 0xfc, 0xff, 0x55, 0xfc],
        ),
        (
            "mov [ebp-4], ecx; and dword [ebp-4], 0; call [ebp-4]",
            &[0x89, 0x4d, 0xfc, 0x83, 0x65, 0xfc, 0, 0xff, 0x55, 0xfc],
        ),
        (
            "mov [ebp-4], ecx; mov ebp, eax; call [ebp-4]",
            &[0x89, 0x4d, 0xfc, 0x8b, 0xe8, 0xff, 0x55, 0xfc],
        ),
        (
            "push ecx; pop edx; cmove edx, eax; mov [ebx+8], edx; call [ebx+8]",
            &[0x51, 0x5a, 0x0f, 0x44, 0xd0, 0x89, 0x53, 8, 0xff, 0x53, 8],
        ),
    ];
    for (name, calls) in closed {
        let seen = answer(&|_| vec![Bytes(calls)]);
        assert_eq!(seen, ("conditional", vec![]), "{name}");
    }
    // mov [ebp-4], ecx; another call; call [ebp-4]
    let called = |_| vec![Bytes(&[0x89, 0x4d, 0xfc, 0xff, 0xd0, 0xff, 0x55, 0xfc])];
    assert_eq!(answer(&called), ("conditional", vec![]));
    // mov [cell], ecx; another call; call [cell]
    let by_cell = |cell| {
        let put = [
            Bytes(&[0x89]),
            Address(0x0d, cell),
            Bytes(&[0xff, 0xd0, 0xff]),
        ];
        [&put[..], &[Address(0x15, cell)]].concat()
    };
    assert_eq!(answer(&by_cell), ("conditional", vec![]));
    // mov [cell], ecx; another call; je to the next one; nop; call [cell]
    let by_blocks = |cell| {
        let put = [Bytes(&[0x89]), Address(0x0d, cell)];
        let between = Bytes(&[0xff, 0xd0, 0x74, 0, 0x90, 0xff]);
        [&put[..], &[between, Address(0x15, cell)]].concat()
    };
    assert_eq!(answer(&by_blocks), ("conditional", vec![]));
}

/// The class can come from a caller of the caller, which was read then. A call of that one through a
/// register denies the list of any function on the way.
#[test]
fn a_call_by_the_caller_of_a_caller_takes_the_type_away() {
    // The start of the function, of the one between, of another one, and past each start.
    for (to, opens) in [
        (None, false),
        (Some((0, 0)), true),
        (Some((1, 0)), true),
        (Some((2, 0)), false),
        (Some((0, 2)), true),
        (Some((1, 5)), true),
    ] {
        for deep in [false, true] {
            let mut made = Passing::new();
            let (start, site) = made.unnamed(&BODY);
            // call the function; nop; ret
            let hands = |to| [Call(to), Bytes(&[0x90]), RET];
            let (between, _) = made.unnamed(&hands(start));
            let (above, _) = match deep {
                true => made.unnamed(&hands(between)),
                false => (between, 0),
            };
            let (other, _) = made.unnamed(&[RET]);
            let leaf = made.app.leaf;
            let [load, of, cast, ..] = cast_to(leaf.cell, made.cast);
            let pass = [load, of, cast, Call(above)];
            let aim = to.map_or(0, |(which, past)| [start, between, other][which] + past);
            let number = (aim.wrapping_sub(1)).to_le_bytes();
            // mov ecx, number; inc ecx; mov [ebx+8], ecx; call [ebx+8]
            let by = [
                Bytes(&[0xb9]),
                Bytes(&number),
                Bytes(&[0x41, 0x89, 0x4b, 8, 0xff, 0x53, 8]),
            ];
            made.app.function(&[&pass[..], &by, &[RET]].concat());
            let seen = made.answer(site);
            let expected = match opens {
                true => ("candidate", &["every-caller"][..]),
                false => ("conditional", &[][..]),
            };
            let name = format!("{to:?} {deep}");
            assert_eq!((seen.level, &seen.missing[..]), expected, "{name}");
        }
    }
}

/// A quota that ends that search says so, and the class does not stay as if none did.
#[test]
fn a_quota_in_the_search_of_the_callers_of_the_callers_is_told() {
    let mut made = Passing::new();
    let (start, site) = made.unnamed(&BODY);
    // call the function; nop; ret
    let (between, _) = made.unnamed(&[Call(start), Bytes(&[0x90]), RET]);
    let leaf = made.app.leaf;
    let [load, of, cast, ..] = cast_to(leaf.cell, made.cast);
    let number = start.wrapping_sub(1).to_le_bytes();
    // mov ecx, number; inc ecx; mov [ebx+8], ecx; call [ebx+8]
    let by = [
        Bytes(&[0xb9]),
        Bytes(&number),
        Bytes(&[0x41, 0x89, 0x4b, 8, 0xff, 0x53, 8]),
    ];
    let pass = [load, of, cast, Call(between)];
    made.app.function(&[&pass[..], &by, &[RET]].concat());
    let file = made.app.package.build();
    let run = |change: &dyn Fn(&mut CfgLimits)| {
        let mut limits = CfgLimits::for_budget(&Budget::default(), 1 << 20);
        change(&mut limits);
        let options = VcallOptions {
            session_limits: Some(limits),
            ..VcallOptions::default()
        };
        let mut run = ask(&[&file], &[site], &options);
        (run.answers.remove(0).unwrap(), run.report)
    };
    let whole = run(&|_| {}).0;
    assert_eq!(
        (whole.level, &whole.missing[..]),
        ("candidate", &["every-caller"][..])
    );
    let mut ends = [0; 2];
    for work in (0..60_000).step_by(20) {
        for of_flow in [false, true] {
            let (seen, report) = run(&|limits| match of_flow {
                true => limits.flow_work = work,
                false => limits.session_work = work,
            });
            let is_cut = report.incomplete.sites + report.unread.sites > 0;
            assert!(is_cut || seen == whole, "{of_flow} {work}: {seen:?}");
            ends[usize::from(is_cut)] += 1;
        }
    }
    assert!(ends[0] > 100 && ends[1] > 100, "{ends:?}");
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
        // xor ecx, ecx; mov [ebx+8], ecx; call [ebx+8]
        let by_register = Bytes(&[0x31, 0xc9, 0x89, 0x4b, 8, 0xff, 0x53, 8]);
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
            assert_eq!(run.report.limited.quotas, [(cause, 1)]);
        } else {
            assert_eq!((seen.level, seen.missing.len()), ("conditional", 0));
            assert_eq!(run.report.unread.sites + run.report.limited.sites, 0);
        }
    }
}
