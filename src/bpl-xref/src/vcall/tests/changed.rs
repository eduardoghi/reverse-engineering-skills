//! What a routine that the function calls writes over what the files declare of an object.

use super::typed::{Cells, Kind, Shapes, shapes};
use super::*;
use crate::cfg::CfgLimits;

const EAX_CELL: u8 = 0xa1;
pub(super) const FIELD: Code<'static> = Bytes(&[0x8b, 0x40, 8]);
/// `push ebx; mov ebx, eax`, `mov eax, ebx` and `pop ebx`.
pub(super) const SAVE: Code<'static> = Bytes(&[0x53, 0x8b, 0xd8]);
pub(super) const BACK: Code<'static> = Bytes(&[0x8b, 0xc3]);
pub(super) const POP: Code<'static> = Bytes(&[0x5b]);
/// `mov dl, 1` and `mov dl, 0`.
const NEW: Code<'static> = Bytes(&[0xb2, 1]);
const KEEP: Code<'static> = Bytes(&[0xb2, 0]);

pub(super) type Part = Vec<Code<'static>>;

pub(super) fn size(part: &[Code<'_>]) -> u32 {
    let each = part.iter().map(|code| match code {
        Bytes(bytes) | Site(bytes) => bytes.len() as u32,
        Address(..) | Call(_) | Jump(_) => 5,
    });
    each.sum()
}

/// A function whose code is `before`, a call of `routine`, `after` and a return, with the address
/// of the routine, which comes right after it.
fn joined(cells: &Cells, [before, routine, after]: [Part; 3]) -> (Part, u32) {
    let start = cells.start + size(&before) + size(&after) + 6;
    let code = [&before[..], &[Call(start)], &after, &[RET], &routine].concat();
    (code, start)
}

/// Where the parts need the address of the routine.
fn placed(cells: &Cells, parts: &dyn Fn(u32) -> [Part; 3]) -> [Part; 3] {
    let [before, _, after] = parts(0);
    parts(cells.start + size(&before) + size(&after) + 6)
}

pub(super) fn made(parts: &dyn Fn(&Cells) -> [Part; 3]) -> Shapes {
    shapes(Kind::default(), |cells| joined(cells, parts(cells)).0)
}

/// Where the routine is a constructor of `TSquare`.
fn made_by(parts: &dyn Fn(&Cells) -> [Part; 3]) -> Shapes {
    let start = std::cell::Cell::new(0);
    let mut made = shapes(Kind::default(), |cells| {
        let (code, at) = joined(cells, parts(cells));
        start.set(at);
        code
    });
    let name = "@App@TSquare@$bctr$qqrv";
    made.package.export(name, start.get());
    made
}

/// Nothing gives the class, and the answer says which code contradicts it.
fn assert_denied(name: &str, made: &Shapes) {
    let seen = made.answer(&VcallOptions::default());
    assert_eq!(seen.conflicts.len(), 1, "{name}");
    assert_untyped(name, made);
}

/// Nothing gives the class, and the code is not certain to contradict it.
fn assert_perhaps_denied(name: &str, made: &Shapes) {
    let seen = made.answer(&VcallOptions::default());
    assert_eq!(seen.conflicts, [], "{name}");
    assert_untyped(name, made);
}

/// The names of what the code contradicts.
fn contradicted(made: &Shapes) -> Vec<&'static str> {
    made.answer(&VcallOptions::default()).conflicts.remove(0).0
}

fn assert_untyped(name: &str, made: &Shapes) {
    let seen = made.answer(&VcallOptions::default());
    assert_eq!((seen.level, seen.form), ("candidate", "object"), "{name}");
    assert_eq!(seen.missing, ["object-type"], "{name}");
}

/// The answer has the second methods of `classes`.
fn assert_kept(name: &str, classes: &[usize], made: &Shapes) {
    let seen = made.answer(&VcallOptions::default());
    assert_eq!((seen.level, seen.form), ("conditional", "object"), "{name}");
    let rows: Vec<_> = classes.iter().map(|&at| made.row(at)).collect();
    assert_eq!(seen.rows, rows, "{name}");
}

/// `mov dword [eax+disp], address`.
pub(super) fn put_at(disp: &'static [u8], address: u32) -> Part {
    let [low, high @ ..] = disp else {
        return vec![Bytes(&[0xc7]), Address(0, address)];
    };
    assert!(high.is_empty());
    vec![Bytes(&[0xc7, 0x40]), Address(*low, address)]
}

pub(super) fn with_return(code: &[Code<'static>]) -> Part {
    [code, &[RET]].concat()
}

#[test]
fn a_table_that_a_routine_writes_denies_the_class_of_the_object() {
    let last = || vec![BACK, TABLE, BY_EDX, POP];
    let first = |cells: &Cells, table: usize, routine: &[Code<'static>]| {
        let put = [&put_at(&[], cells.vmts[table])[..], routine].concat();
        [vec![SAVE], with_return(&put), last()]
    };
    let denied = |name, parts: &dyn Fn(&Cells) -> [Part; 3]| assert_denied(name, &made(parts));
    let perhaps =
        |name, parts: &dyn Fn(&Cells) -> [Part; 3]| assert_perhaps_denied(name, &made(parts));
    let untyped = |name, parts: &dyn Fn(&Cells) -> [Part; 3]| assert_untyped(name, &made(parts));
    let kept = |name, parts: &dyn Fn(&Cells) -> [Part; 3]| assert_kept(name, &[0, 1], &made(parts));
    denied("the table of another class", &|cells| first(cells, 2, &[]));
    kept("its own table", &|cells| first(cells, 0, &[]));
    kept("the table of a class below", &|cells| first(cells, 1, &[]));
    denied("by edx", &|cells| {
        // mov edx, eax; mov eax, ecx; the routine is mov dword [edx], address
        let before = vec![SAVE, Bytes(&[0x8b, 0xd0, 0x8b, 0xc1])];
        let put = [Bytes(&[0xc7]), Address(2, cells.vmts[2])];
        [before, with_return(&put), last()]
    });
    // What a body leaves for certain is told by one of the two, and what it may write by both.
    let by_both = |cells: &Cells, table: usize, object: u8, other: u8| {
        // mov edx, eax; mov eax, ecx, or mov edx, ecx
        let before = match object {
            0 => Bytes(&[0x8b, 0xd1]),
            _ => Bytes(&[0x8b, 0xd0, 0x8b, 0xc1]),
        };
        // mov dword [other+8], 5; mov dword [other+12], 6; mov dword [object], address
        let apart = vec![
            0xc7,
            0x40 | other,
            8,
            5,
            0,
            0,
            0,
            0xc7,
            0x40 | other,
            12,
            6,
            0,
            0,
            0,
        ];
        let put = [
            Bytes(apart.leak()),
            Bytes(&[0xc7]),
            Address(object, cells.vmts[table]),
        ];
        [vec![SAVE, before], with_return(&put), last()]
    };
    for (object, other) in [(0, 2), (2, 0)] {
        untyped("with writes in another object", &|cells| {
            by_both(cells, 2, object, other)
        });
        kept("its own with writes in another", &|cells| {
            by_both(cells, 0, object, other)
        });
    }
    denied("on both ways of the routine", &|cells| {
        // test edx, edx; je past the jump; jmp to the write; the write
        let ways = [Bytes(&[0x85, 0xd2, 0x74, 2, 0xeb, 0])];
        let put = put_at(&[], cells.vmts[2]);
        [vec![SAVE], with_return(&[&ways[..], &put].concat()), last()]
    });
    denied("in a block before", &|cells| {
        let [before, routine, after] = first(cells, 2, &[]);
        // test ecx, ecx; je to the next one
        let next = vec![Bytes(&[0x85, 0xc9, 0x74, 0])];
        [before, routine, [next, after].concat()]
    });
    denied("after its own table", &|cells| {
        let own = put_at(&[], cells.vmts[0]);
        let [before, routine, after] = first(cells, 2, &[]);
        [[before, own].concat(), routine, after]
    });
    kept("its own table after it", &|cells| {
        // mov dword [ebx], address
        let own = vec![Bytes(&[0xc7]), Address(3, cells.vmts[0])];
        let [before, routine, after] = first(cells, 2, &[]);
        [before, routine, [own, after].concat()]
    });
    perhaps("on one way of the routine", &|cells| {
        // test edx, edx; je past the write
        let way = [Bytes(&[0x85, 0xd2, 0x74, 6])];
        let put = put_at(&[], cells.vmts[2]);
        [vec![SAVE], with_return(&[&way[..], &put].concat()), last()]
    });
    // mov [ecx], ecx
    perhaps("a write after it that may be there", &|cells| {
        first(cells, 2, &[Bytes(&[0x89, 0x09])])
    });
    // push ebp; mov ebp, esp; push eax; push ebx; mov ebx, eax; a call; mov eax, ebx; the call of the
    // routine; mov eax, [ebp-4]; the site; pop ebx; leave. After the first call the place of the
    // frame rests on what the register does.
    untyped(
        "by a register that another call is supposed to keep",
        &|cells| {
            let first = Bytes(&[0x55, 0x8b, 0xec, 0x50, 0x53, 0x8b, 0xd8]);
            let own = Bytes(&[0x8b, 0x45, 0xfc]);
            let after = vec![own, TABLE, BY_EDX, POP, Bytes(&[0xc9])];
            let routine = with_return(&put_at(&[], cells.vmts[2]));
            [vec![first, UNKNOWN_CALL, BACK], routine, after]
        },
    );
    kept("in another object", &|cells| {
        let [before, routine, after] = first(cells, 2, &[]);
        // mov eax, ecx
        [
            [before, vec![Bytes(&[0x8b, 0xc1])]].concat(),
            routine,
            after,
        ]
    });
    kept("in another part of the object", &|cells| {
        let put = put_at(&[4], cells.vmts[2]);
        [vec![SAVE], with_return(&put), last()]
    });
    kept("in what is inside of the object", &|cells| {
        let [before, routine, after] = first(cells, 2, &[]);
        // lea eax, [ebx+4]
        let part = vec![Bytes(&[0x8d, 0x43, 4])];
        [[before, part].concat(), routine, after]
    });
    perhaps("before a call that may write there", &|cells| {
        let [before, routine, after] = first(cells, 2, &[]);
        [before, routine, [vec![UNKNOWN_CALL], after].concat()]
    });
    perhaps("over another table, before one that may stay", &|cells| {
        // mov dword [eax], address; the routine writes in the object of ECX
        let put = put_at(&[], cells.vmts[2]);
        let before = [vec![SAVE], put, vec![Bytes(&[0x8b, 0xc1])]].concat();
        [before, with_return(&put_at(&[], cells.vmts[0])), last()]
    });
}

/// The class also goes by what a routine only may write in the table or in the field that the
/// function reads, and each case has a twin that writes elsewhere or puts back what was there.
#[test]
fn what_a_routine_may_write_in_an_object_denies_its_class() {
    // test edx, edx, and je past the next bytes
    let maybe = |next: u8| Bytes(vec![0x85, 0xd2, 0x74, next].leak());
    for (at, load, other, own, classes) in [
        (0, &[][..], 2, 0, &[0, 1][..]),
        (8, &[FIELD][..], usize::MAX, 0, &[2]),
    ] {
        let answer = |routine: &dyn Fn(&Cells) -> Part| {
            made(&|cells| {
                let after = [&[BACK], load, &[TABLE, BY_EDX, POP]].concat();
                [vec![SAVE], with_return(&routine(cells)), after]
            })
        };
        let denied =
            |name, routine: &dyn Fn(&Cells) -> Part| assert_perhaps_denied(name, &answer(routine));
        let kept = |name, routine: &dyn Fn(&Cells) -> Part| {
            assert_kept(name, classes, &answer(routine));
        };
        let code = |bytes: &[u8]| vec![Bytes(bytes.to_vec().leak())];
        let value = |cells: &Cells, of: usize| match (at, of) {
            (0, _) => cells.vmts[of],
            (_, 0) => cells.other,
            _ => cells.square,
        };
        // mov dword [eax+at], address
        let put =
            |cells: &Cells, of: usize| vec![Bytes(&[0xc7, 0x40]), Address(at, value(cells, of))];
        denied("another on one path", &|cells| {
            [vec![maybe(7)], put(cells, other)].concat()
        });
        kept("its own on one path", &|cells| {
            [vec![maybe(7)], put(cells, own)].concat()
        });
        kept("its own after another", &|cells| {
            [put(cells, other), put(cells, own)].concat()
        });
        denied("its own on one path after another", &|cells| {
            [put(cells, other), vec![maybe(7)], put(cells, own)].concat()
        });
        for (name, bytes, disp) in [
            ("or byte [eax+at], 1", &[0x80, 0x48, 0, 1][..], 2),
            ("add dword [eax+at], 4", &[0x83, 0x40, 0, 4], 2),
            ("not dword [eax+at]", &[0xf7, 0x50, 0], 2),
            // and ecx, 3; mov byte [eax+ecx+at], 5
            (
                "an index of a few",
                &[0x83, 0xe1, 3, 0xc6, 0x44, 0x08, 0, 5],
                6,
            ),
        ] {
            let moved = |by: u8| {
                let mut bytes = bytes.to_vec();
                bytes[disp] = by;
                code(&bytes)
            };
            denied(name, &|_| moved(at));
            kept(name, &|_| moved(at + 4));
        }
        // mov byte [eax+ecx], 5 and mov byte [edx+ecx], 5
        denied("any index", &|_| code(&[0xc6, 0x04, 0x08, 5]));
        kept("any index in another", &|_| code(&[0xc6, 0x04, 0x0a, 5]));
        // mov ecx, [eax+at]; not dword [eax+at]; mov [eax+at], ecx
        kept("what it puts back", &|_| {
            code(&[0x8b, 0x48, at, 0xf7, 0x50, at, 0x89, 0x48, at])
        });
        // not dword [eax+at]; mov ecx, [eax+at]; mov [eax+at], ecx
        denied("what it puts back changed", &|_| {
            code(&[0xf7, 0x50, at, 0x8b, 0x48, at, 0x89, 0x48, at])
        });
        // push eax; mov eax, esp; the routine has mov eax, [eax]; not dword [eax+at]; pop ecx
        let by_place = |at: u8| {
            made(&|_| {
                let before = vec![SAVE, Bytes(&[0x50, 0x8b, 0xc4])];
                let routine = with_return(&code(&[0x8b, 0x00, 0xf7, 0x50, at]));
                let after = [&[Bytes(&[0x59]), BACK], load, &[TABLE, BY_EDX, POP]].concat();
                [before, routine, after]
            })
        };
        assert_perhaps_denied("by the address of a variable", &by_place(at));
        assert_kept("by it in another place", classes, &by_place(at + 4));
        // push ebp; mov ebp, esp; push ebx; push eax; mov ebx, eax; push ebp; the routine has
        // mov eax, [esp+4]; mov eax, [eax-8]; not dword [eax+at]; pop ecx; ...; pop ecx
        let by_frame = |at: u8| {
            made(&|_| {
                let before = vec![Bytes(&[0x55, 0x8b, 0xec, 0x53, 0x50, 0x8b, 0xd8, 0x55])];
                let code = code(&[0x8b, 0x44, 0x24, 4, 0x8b, 0x40, 0xf8, 0xf7, 0x50, at]);
                let last = [TABLE, BY_EDX, Bytes(&[0x59, 0x5b, 0x5d])];
                let after = [&[Bytes(&[0x59]), BACK], load, &last].concat();
                [before, with_return(&code), after]
            })
        };
        assert_perhaps_denied("by the frame of the function", &by_frame(at));
        assert_kept("by it in another place", classes, &by_frame(at + 4));
        // mov [eax+at], ecx, where a field admits what comes from outside
        let given = answer(&|_| code(&[0x89, 0x48, at]));
        match at {
            0 => assert_perhaps_denied("a value that is not known", &given),
            _ => assert_kept("a value that is not known", classes, &given),
        }
    }
}

/// The address of a cell with the table of a class stands for an object of the module, since that is
/// what the file has in its first dword.
#[test]
fn an_object_that_a_routine_puts_in_a_field_denies_its_class() {
    let last = || vec![BACK, FIELD, TABLE, BY_EDX, POP];
    let put = |address| [vec![SAVE], with_return(&put_at(&[8], address)), last()];
    let denied = |name, parts: &dyn Fn(&Cells) -> [Part; 3]| assert_denied(name, &made(parts));
    let perhaps =
        |name, parts: &dyn Fn(&Cells) -> [Part; 3]| assert_perhaps_denied(name, &made(parts));
    let untyped = |name, parts: &dyn Fn(&Cells) -> [Part; 3]| assert_untyped(name, &made(parts));
    let kept = |name, parts: &dyn Fn(&Cells) -> [Part; 3]| assert_kept(name, &[2], &made(parts));
    denied("an object of another class", &|cells| put(cells.square));
    denied("by edx", &|cells| {
        // mov edx, eax; the routine is mov dword [edx+8], address
        let put = [Bytes(&[0xc7, 0x42]), Address(8, cells.square)];
        let before = vec![SAVE, Bytes(&[0x8b, 0xd0])];
        [before, with_return(&put), last()]
    });
    denied("with other fields", &|cells| {
        let others = [put_at(&[4], cells.other), put_at(&[12], cells.other)];
        let all = [&others.concat()[..], &put_at(&[8], cells.square)].concat();
        [vec![SAVE], with_return(&all), last()]
    });
    kept("an object of the class", &|cells| put(cells.other));
    perhaps("an address of no object", &|cells| put(cells.start));
    kept("nothing", &|_| {
        // mov dword [eax+8], 0
        let zero = Bytes(&[0xc7, 0x40, 8, 0, 0, 0, 0]);
        [vec![SAVE], with_return(&[zero]), last()]
    });
    kept("in another field", &|cells| {
        let put = put_at(&[12], cells.square);
        [vec![SAVE], with_return(&put), last()]
    });
    untyped(
        "by a register that another call is supposed to keep",
        &|cells| {
            // As in the test above.
            let first = Bytes(&[0x55, 0x8b, 0xec, 0x50, 0x53, 0x8b, 0xd8]);
            let own = Bytes(&[0x8b, 0x45, 0xfc]);
            let after = vec![own, FIELD, TABLE, BY_EDX, POP, Bytes(&[0xc9])];
            let routine = with_return(&put_at(&[8], cells.square));
            [vec![first, UNKNOWN_CALL, BACK], routine, after]
        },
    );
    perhaps(
        "the table of an object whose field may be another one",
        &|cells| {
            let after = vec![BACK, FIELD, TABLE, BY_EDX, POP];
            let routine = with_return(&put_at(&[], cells.vmts[0]));
            [vec![SAVE, FIELD], routine, after]
        },
    );
    kept("in the field of another object", &|cells| {
        let [before, routine, after] = put(cells.square);
        // mov eax, ecx
        [
            [before, vec![Bytes(&[0x8b, 0xc1])]].concat(),
            routine,
            after,
        ]
    });
    kept("before a write that may be there", &|cells| {
        let [before, routine, after] = put(cells.square);
        // mov [ebx+8], esi
        let write = vec![Bytes(&[0x89, 0x73, 8])];
        [before, routine, [write, after].concat()]
    });
    perhaps("before a call that may write there", &|cells| {
        let [before, routine, after] = put(cells.square);
        [before, routine, [vec![UNKNOWN_CALL], after].concat()]
    });
}

#[test]
fn a_constructor_that_gives_back_an_object_of_another_class_makes_none() {
    let last = || vec![TABLE, BY_EDX];
    let new = |cells: &Cells| vec![NEW, Address(EAX_CELL, cells.square)];
    let denied = |name, parts: &dyn Fn(&Cells) -> [Part; 3]| assert_untyped(name, &made_by(parts));
    let kept = |name, parts: &dyn Fn(&Cells) -> [Part; 3]| assert_kept(name, &[1], &made_by(parts));
    // mov eax, address
    let given = |address| with_return(&[Address(0xb8, address)]);
    denied("of another class", &|cells| {
        [new(cells), given(cells.other), last()]
    });
    denied("of the class above", &|cells| {
        [new(cells), given(cells.shape), last()]
    });
    kept("of its class", &|cells| {
        [new(cells), given(cells.square), last()]
    });
    kept("of a class that nothing says", &|cells| {
        [new(cells), given(cells.start), last()]
    });
    // mov ecx, table; mov [address], ecx; what comes between; mov eax, address
    let writes = |cells: &Cells, table: usize, at: u32, between: &[Code<'static>]| {
        let put = [
            Address(0xb9, cells.vmts[table]),
            Bytes(&[0x89]),
            Address(0x0d, at),
        ];
        [&put[..], between, &given(at)].concat()
    };
    denied("whose table it writes", &|cells| {
        [new(cells), writes(cells, 2, cells.square, &[]), last()]
    });
    kept("whose own table it writes", &|cells| {
        [new(cells), writes(cells, 1, cells.other, &[]), last()]
    });
    // push ecx; pop ecx
    denied("with a write in its frame after that", &|cells| {
        let own = [Bytes(&[0x51, 0x59])];
        [new(cells), writes(cells, 2, cells.square, &own), last()]
    });
    // mov [edx], ecx
    kept("with a write after that which may be there", &|cells| {
        let other = [Bytes(&[0x89, 0x0a])];
        [new(cells), writes(cells, 2, cells.square, &other), last()]
    });
    let keeps = |table: usize| {
        made_by(&move |cells| {
            // The object that the method received is one of `TShape`.
            let at = [cells.shape, cells.square, cells.other][table];
            [vec![KEEP], given(at), last()]
        })
    };
    assert_untyped("with an object to use", &keeps(2));
    assert_kept("one that it can be", &[0, 1], &keeps(1));
}

/// What the constructor received is the class when it is called to create.
#[test]
fn a_constructor_that_gives_back_no_object_on_any_way_makes_none() {
    let last = || vec![TABLE, BY_EDX];
    // test ecx, ecx; je past the ret; what comes on the other way
    let or_received = |other: Part| {
        let first = [Bytes(&[0x85, 0xc9, 0x74, 1]), RET];
        [&first[..], &with_return(&other)].concat()
    };
    let new = |cells: &Cells| vec![NEW, Address(EAX_CELL, cells.square)];
    let denied = |name, parts: &dyn Fn(&Cells) -> [Part; 3]| assert_untyped(name, &made_by(parts));
    let kept = |name, parts: &dyn Fn(&Cells) -> [Part; 3]| assert_kept(name, &[1], &made_by(parts));
    denied("a class", &|cells| {
        let class = vec![Address(0xb8, cells.vmts[1])];
        [new(cells), or_received(class), last()]
    });
    denied("a class by cmov", &|cells| {
        // mov ecx, address; cmove eax, ecx
        let code = [Address(0xb9, cells.vmts[1]), Bytes(&[0x0f, 0x44, 0xc1])];
        [new(cells), with_return(&code), last()]
    });
    denied("an object of another class", &|cells| {
        let object = vec![Address(0xb8, cells.other)];
        [new(cells), or_received(object), last()]
    });
    denied("an object whose table it writes", &|cells| {
        // mov ecx, table; mov [address], ecx; mov eax, address
        let at = cells.square;
        let put = [Address(0xb9, cells.vmts[2]), Bytes(&[0x89])];
        let put = [&put[..], &[Address(0x0d, at), Address(0xb8, at)]].concat();
        [new(cells), or_received(put), last()]
    });
    kept("an object of its class", &|cells| {
        let object = vec![Address(0xb8, cells.square)];
        [new(cells), or_received(object), last()]
    });
    // The object that the method received comes back on one of the ways.
    let keeps = made_by(&|cells| {
        let object = vec![Address(0xb8, cells.other)];
        [vec![KEEP], or_received(object), last()]
    });
    assert_kept("with an object to use", &[0, 1], &keeps);
}

/// `mov dword [eax+disp], value`.
fn put(disp: u32, value: u32) -> Code<'static> {
    let code = [&[0xc7, 0x80][..], &disp.to_le_bytes(), &value.to_le_bytes()].concat();
    Bytes(code.leak())
}

/// `pxor xmm0, xmm0` and `movups [eax+disp], xmm0` over the first bytes, up to `end`.
fn clear_to(end: u32) -> Code<'static> {
    let stores = (0..end)
        .step_by(16)
        .flat_map(|disp| [&[0x0f, 0x11, 0x80][..], &disp.to_le_bytes()].concat());
    let code: Vec<u8> = [0x66, 0x0f, 0xef, 0xc0].into_iter().chain(stores).collect();
    Bytes(code.leak())
}

/// `mov eax, [eax+disp]` of the field of [`Kind::far`].
fn far_field(far: u32) -> Code<'static> {
    let code = [&[0x8b, 0x80][..], &(8 + far).to_le_bytes()].concat();
    Bytes(code.leak())
}

/// A routine that puts more numbers in an object than its summary has room for still denies the class
/// of its table, which is the nearest. Of a field that is left out nothing is known, and the answer
/// says that a limit is why.
#[test]
fn an_answer_says_that_a_routine_puts_more_in_an_object_than_is_told() {
    const FAR: u32 = 0x100;
    let clear = || clear_to(FAR + 16);
    let kind = Kind {
        far: FAR,
        ..Kind::default()
    };
    // The answer after `more` numbers, of `value`, and the ones that `last` puts.
    let after =
        |more: u32, clears: bool, last: &dyn Fn(&Cells) -> Code<'static>, of_field: bool| {
            let made = shapes(kind, |cells| {
                let more = (1..=more).map(|at| put(8 * at, at));
                let code = clears.then(clear).into_iter().chain(more);
                let code: Part = code.chain([last(cells)]).collect();
                let field = of_field.then(|| far_field(FAR));
                let next = [BACK].into_iter().chain(field);
                let next: Part = next.chain([TABLE, BY_EDX, POP]).collect();
                joined(cells, [vec![SAVE], with_return(&code), next]).0
            });
            let mut run = ask(
                &[&made.package.build()],
                &[made.site],
                &VcallOptions::default(),
            );
            let report = run.report;
            let cut = report.incomplete.sites + report.unread.sites;
            (run.answers.remove(0).unwrap().level, cut)
        };
    for (more, clears) in [(8, false), (31, true), (32, false), (60, true)] {
        let table = |cells: &Cells| put(0, cells.vmts[2]);
        assert_eq!(
            after(more, clears, &table, false),
            ("candidate", 0),
            "{more}"
        );
        let own = |cells: &Cells| put(0, cells.vmts[0]);
        assert_eq!(
            after(more, clears, &own, false),
            ("conditional", 0),
            "{more}"
        );
    }
    // What is cleared is more than one write can tell, and takes two.
    let other = |cells: &Cells| put(8 + FAR, cells.square);
    for (more, clears) in [(8, false), (31, false), (17, true), (29, true)] {
        assert_eq!(
            after(more, clears, &other, true),
            ("candidate", 0),
            "{more}"
        );
    }
    for (more, clears) in [(32, false), (30, true)] {
        assert_eq!(
            after(more, clears, &other, true),
            ("incomplete", 1),
            "{more}"
        );
        // What is left out is no address, or is not where the field is. The table of the object is
        // cleared with the rest.
        let level = if clears { "candidate" } else { "conditional" };
        let number = |_: &Cells| put(8 + FAR, 5);
        assert_eq!(after(more, clears, &number, true), (level, 0), "{more}");
        let before = |cells: &Cells| put(4 + FAR, cells.square);
        assert_eq!(
            after(more, clears, &before, true),
            (level, 0),
            "before {more}"
        );
    }
}

/// The limit is why nothing is known of the field until something writes, and not when the summary
/// says what is there.
#[test]
fn a_field_that_a_summary_leaves_out_stays_so_until_a_write() {
    const FAR: u32 = 0x100;
    type Codes<'a> = &'a dyn Fn(&Cells) -> Part;
    let after = |far: u32, routine: Codes<'_>, calls: bool, between: Codes<'_>| {
        let kind = Kind {
            far,
            ..Kind::default()
        };
        let made = shapes(kind, |cells| {
            let before = vec![SAVE];
            let last = [BACK, far_field(far), TABLE, BY_EDX, POP];
            let call = calls.then_some(Call(0)).into_iter();
            let mut next: Part = call.chain(between(cells)).chain(last).collect();
            if calls {
                // The return of the method itself.
                next[0] = Call(cells.start + size(&before) + 5 + size(&next));
            }
            joined(cells, [before, with_return(&routine(cells)), next]).0
        });
        let mut run = ask(
            &[&made.package.build()],
            &[made.site],
            &VcallOptions::default(),
        );
        let report = run.report;
        let cut = report.incomplete.sites + report.unread.sites;
        (run.answers.remove(0).unwrap().level, cut)
    };
    let numbers = |count: u32, far: u32| {
        move |cells: &Cells| -> Part {
            let all = (1..=count).map(|at| put(8 * at, at));
            all.chain([put(8 + far, cells.square)]).collect()
        }
    };
    let many = numbers(32, FAR);
    let nothing = |_: &Cells| Part::new();
    assert_eq!(after(FAR, &many, false, &nothing), ("incomplete", 1));
    // A call of a routine that writes nothing is no write.
    assert_eq!(after(FAR, &many, true, &nothing), ("incomplete", 1));
    // mov dword [ebx+108h], object
    let own = |cells: &Cells| vec![Bytes(&[0xc7, 0x83, 8, 1, 0]), Address(0, cells.other)];
    assert_eq!(after(FAR, &many, false, &own), ("conditional", 0));
    // More places than the ones that are looked at.
    let most = numbers(600, 0x1400);
    assert_eq!(after(0x1400, &most, false, &nothing), ("incomplete", 1));
    // mov [eax+108h], ecx between two numbers that are left out
    let given = |cells: &Cells| -> Part {
        let given = Bytes(&[0x89, 0x88, 8, 1, 0, 0]);
        let near = (1..32).map(|at| put(8 * at, at));
        let last = [put(FAR, cells.square), given, put(FAR + 12, cells.square)];
        let all = [clear_to(FAR + 16)].into_iter().chain(near);
        all.chain(last).collect()
    };
    // The table of the object is cleared too.
    assert_eq!(after(FAR, &given, false, &nothing), ("candidate", 0));
}

/// The states follow what a routine leaves in the frame of the function, and only a search back from
/// a load knows what it leaves in an object. Both take the writes that some path makes, and tell the
/// ones that every path makes apart.
#[test]
fn a_routine_changes_the_same_places_of_the_frame_and_of_an_object() {
    type Routine = fn(&Cells) -> Part;
    // Whether it always changes the object, whether it may, and whether it may change the frame.
    let cases: [(&str, [bool; 3], Routine); 6] = [
        ("a number", [true; 3], |cells| put_at(&[8], cells.square)),
        ("in the place before", [false; 3], |cells| {
            put_at(&[4], cells.square)
        }),
        // test edx, edx; je past the write
        ("on one path", [false, true, true], |cells| {
            let way = vec![Bytes(&[0x85, 0xd2, 0x74, 7])];
            [way, put_at(&[8], cells.square)].concat()
        }),
        // mov ecx, [ecx]; mov [eax+8], ecx. A field admits what comes from outside.
        ("before an unknown value", [false, false, true], |cells| {
            let other = vec![Bytes(&[0x8b, 0x09, 0x89, 0x48, 8])];
            [put_at(&[8], cells.square), other].concat()
        }),
        // mov [ecx], ecx
        ("before a write anywhere", [false, true, true], |cells| {
            let other = vec![Bytes(&[0x89, 0x09])];
            [put_at(&[8], cells.square), other].concat()
        }),
        // push ecx; pop ecx
        ("before one in its own frame", [true; 3], |cells| {
            let other = vec![Bytes(&[0x51, 0x59])];
            [put_at(&[8], cells.square), other].concat()
        }),
    ];
    for (name, [is_changed, may_change, is_lost], routine) in cases {
        let object = made(&|cells| {
            let after = vec![BACK, FIELD, TABLE, BY_EDX, POP];
            [vec![SAVE], with_return(&routine(cells)), after]
        });
        // push ebp; mov ebp, esp; sub esp, 16; mov [ebp-4], eax; lea eax, [ebp-12]; the call;
        // mov eax, [ebp-4]; the site; leave
        let framed = made(&|cells| {
            let before = Bytes(&[
                0x55, 0x8b, 0xec, 0x83, 0xec, 16, 0x89, 0x45, 0xfc, 0x8d, 0x45, 0xf4,
            ]);
            let after = vec![Bytes(&[0x8b, 0x45, 0xfc]), TABLE, BY_EDX, Bytes(&[0xc9])];
            [vec![before], with_return(&routine(cells)), after]
        });
        // A place whose address the routine receives has no class either way, and the answer says
        // which of the two took it.
        let is_told = framed.text(false).contains("left another value");
        assert_eq!(is_told, is_lost, "{name}");
        match (is_changed, may_change) {
            (true, _) => assert_denied(name, &object),
            (false, true) => assert_perhaps_denied(name, &object),
            (false, false) => assert_kept(name, &[2], &object),
        }
    }
}

/// The routine reads the object in a word of the frame of its caller, as an argument in the stack.
#[test]
fn a_routine_that_has_the_object_in_the_stack_denies_its_class() {
    // push ebp; mov ebp, esp; sub esp, 16; push ebx; mov ebx, eax; mov [ebp-8], eax;
    // mov [ebp-12], ecx
    const FRAME: Code<'static> = Bytes(&[
        0x55, 0x8b, 0xec, 0x83, 0xec, 16, 0x53, 0x8b, 0xd8, 0x89, 0x45, 0xf8, 0x89, 0x4d, 0xf4,
    ]);
    // lea eax, [ebp-4]
    const LEAK: Code<'static> = Bytes(&[0x8d, 0x45, 0xfc]);
    // mov eax, [ebp-8]
    const OWN: Code<'static> = Bytes(&[0x8b, 0x45, 0xf8]);
    // pop ebx; leave
    const END: Code<'static> = Bytes(&[0x5b, 0xc9]);
    // mov ecx, [esp+16], which is the word at ebp-8
    const WORD: Code<'static> = Bytes(&[0x8b, 0x4c, 0x24, 16]);
    // mov ecx, [esp+12], which is the one below
    const OTHER: Code<'static> = Bytes(&[0x8b, 0x4c, 0x24, 12]);
    let by = |word, table: u32| vec![word, Bytes(&[0xc7]), Address(1, table)];
    let last = || vec![OWN, TABLE, BY_EDX, END];
    let first = |routine: Part| [vec![FRAME], with_return(&routine), last()];
    // Another routine receives an address of the frame, so the words below it are only supposed to stay.
    let leaked = |cells: &Cells, routine: Part| {
        let [frame, routine, last] = first(routine);
        let before = [&frame[..], &[LEAK]].concat();
        let other = cells.start + size(&before) + 5 + size(&last) + 6 + size(&routine);
        // mov eax, 1
        let both = [&routine[..], &[Bytes(&[0xb8, 1, 0, 0, 0]), RET]].concat();
        [[before, vec![Call(other)]].concat(), both, last]
    };
    let denied = |name, parts: &dyn Fn(&Cells) -> [Part; 3]| assert_denied(name, &made(parts));
    let perhaps =
        |name, parts: &dyn Fn(&Cells) -> [Part; 3]| assert_perhaps_denied(name, &made(parts));
    let kept = |name, parts: &dyn Fn(&Cells) -> [Part; 3]| assert_kept(name, &[0, 1], &made(parts));
    denied("the table of another class", &|cells| {
        first(by(WORD, cells.vmts[2]))
    });
    denied("after an address of the frame got out", &|cells| {
        leaked(cells, by(WORD, cells.vmts[2]))
    });
    denied("by an exchange", &|cells| {
        // mov eax, address; xchg [ecx], eax
        leaked(
            cells,
            vec![WORD, Address(0xb8, cells.vmts[2]), Bytes(&[0x87, 1])],
        )
    });
    denied("by one turn of a fill", &|cells| {
        // push edi; mov edi, [esp+20]; mov ecx, 1; mov eax, address; rep stosd; pop edi
        leaked(
            cells,
            vec![
                Bytes(&[0x57, 0x8b, 0x7c, 0x24, 20, 0xb9, 1, 0, 0, 0]),
                Address(0xb8, cells.vmts[2]),
                Bytes(&[0xf3, 0xab, 0x5f]),
            ],
        )
    });
    denied("by a push", &|cells| {
        // mov edx, esp; lea esp, [ecx+4]; push address; mov esp, edx
        leaked(
            cells,
            vec![
                WORD,
                Bytes(&[0x8b, 0xd4, 0x8d, 0x61, 4]),
                Address(0x68, cells.vmts[2]),
                Bytes(&[0x8b, 0xe2]),
            ],
        )
    });
    denied("read by a register that the routine keeps", &|cells| {
        let [before, routine, _] = first(by(WORD, cells.vmts[2]));
        [before, routine, vec![BACK, TABLE, BY_EDX, END]]
    });
    // The write needs what the object alone does not, by a word that nothing else has the address of.
    let by_word = made(&|cells| first(by(WORD, cells.vmts[2])));
    let names = ["abi-assumed", "declared-types", "private-locals"];
    assert_eq!(contradicted(&by_word), names);
    denied("in a field", &|cells| {
        // mov dword [ecx+8], address
        let put = vec![WORD, Bytes(&[0xc7, 0x41]), Address(8, cells.square)];
        let [before, routine, _] = leaked(cells, put);
        [before, routine, vec![OWN, FIELD, TABLE, BY_EDX, END]]
    });
    kept("its own table", &|cells| first(by(WORD, cells.vmts[0])));
    kept("the table of a class below", &|cells| {
        leaked(cells, by(WORD, cells.vmts[1]))
    });
    kept("in what another word has", &|cells| {
        leaked(cells, by(OTHER, cells.vmts[2]))
    });
    kept("in what another word has, with no address out", &|cells| {
        first(by(OTHER, cells.vmts[2]))
    });
    kept("when the word rests on more than the object", &|cells| {
        let [frame, routine, _] = first(by(WORD, cells.vmts[2]));
        [
            [frame, vec![UNKNOWN_CALL]].concat(),
            routine,
            vec![BACK, TABLE, BY_EDX, END],
        ]
    });
    kept("in another part of the object", &|cells| {
        leaked(
            cells,
            vec![WORD, Bytes(&[0xc7, 0x41]), Address(4, cells.vmts[2])],
        )
    });
    perhaps("on one way of the routine", &|cells| {
        // test edx, edx; je past the write
        let way = Bytes(&[0x85, 0xd2, 0x74, 6]);
        let put = by(WORD, cells.vmts[2]);
        leaked(cells, [&[WORD, way], &put[1..]].concat())
    });
    let after_another = |cells: &Cells, table: usize| {
        // the other word; mov dword [ecx+12], 5; the word; test edx, edx; je past the write
        let other = [OTHER, Bytes(&[0xc7, 0x41, 12, 5, 0, 0, 0])];
        let way = Bytes(&[0x85, 0xd2, 0x74, 6]);
        let put = by(WORD, cells.vmts[table]);
        leaked(cells, [&other[..], &[WORD, way], &put[1..]].concat())
    };
    perhaps("after a write by another word", &|cells| {
        after_another(cells, 2)
    });
    kept("its own table after a write by another word", &|cells| {
        after_another(cells, 0)
    });
    perhaps("before a write that may be there", &|cells| {
        // mov [edx], edx
        let other = vec![Bytes(&[0x89, 0x12])];
        leaked(cells, [by(WORD, cells.vmts[2]), other].concat())
    });
    kept("while the word has another object", &|cells| {
        // mov [ebp-8], ecx; the call; mov [ebp-8], ebx
        let [before, routine, after] = first(by(WORD, cells.vmts[2]));
        let other = vec![Bytes(&[0x89, 0x4d, 0xf8])];
        let back = vec![Bytes(&[0x89, 0x5d, 0xf8])];
        [[before, other].concat(), routine, [back, after].concat()]
    });
    kept("its own table after it", &|cells| {
        // mov dword [ebx], address
        let own = vec![Bytes(&[0xc7]), Address(3, cells.vmts[0])];
        let [before, routine, after] = first(by(WORD, cells.vmts[2]));
        [before, routine, [own, after].concat()]
    });
}

/// Two registers have the object. A routine that is read puts one of them back after another call,
/// and nothing tells it of the other one, so each is kept under a name of its own. What a routine
/// then writes by one of them is not known of the one that is read, and the answer names it.
#[test]
fn an_answer_names_what_the_write_of_a_routine_rests_on() {
    let made = |[by, read]: [Code<'static>; 2], field: bool, put: &dyn Fn(&Cells) -> Part| {
        self::made(&|cells| {
            let after = match field {
                true => vec![read, FIELD, TABLE, BY_EDX, POP_BOTH],
                false => vec![read, TABLE, BY_EDX, POP_BOTH],
            };
            let put = with_return(&put(cells));
            let keeps = cells.start + size(&[BOTH, by]) + 10 + size(&after) + 1 + size(&put);
            let both = [&put[..], &KEEPER].concat();
            [vec![BOTH, Call(keeps), by], both, after]
        })
    };
    for ways in [[BY_ESI, BY_EDI], [BY_EDI, BY_ESI]] {
        type Put = fn(&Cells) -> Part;
        let cases: [(bool, &[usize], Put, Put); 2] = [
            (
                false,
                &[0, 1],
                |cells| put_at(&[], cells.vmts[2]),
                |cells| put_at(&[], cells.vmts[0]),
            ),
            (
                true,
                &[2],
                |cells| put_at(&[8], cells.square),
                |cells| put_at(&[8], cells.other),
            ),
        ];
        for (field, classes, other, own) in cases {
            assert_perhaps_denied("under a name", &made(ways, field, &other));
            // What the object can have anyway changes nothing.
            let right = made(ways, field, &own);
            assert_kept("of its own", classes, &right);
            assert_ne!(names(&right), [true; 2], "{field}");
            for name in NAMES {
                let seen = made(ways, field, &other).answer(&refusing(&[name]));
                assert_eq!(seen.level, "candidate", "{field} {name}");
            }
        }
    }
}

/// `push ebp; mov ebp, esp; push ecx; mov [ebp-4], eax`, `mov eax, [ebp-4]` and `leave`.
const VARIABLE: Code<'static> = Bytes(&[0x55, 0x8b, 0xec, 0x51, 0x89, 0x45, 0xfc]);
const AGAIN: Code<'static> = Bytes(&[0x8b, 0x45, 0xfc]);
const LEAVE: Code<'static> = Bytes(&[0xc9]);
/// `push esi; push edi; mov esi, eax; mov edi, eax`, `mov eax, esi`, `mov eax, edi` and
/// `pop edi; pop esi`.
const BOTH: Code<'static> = Bytes(&[0x56, 0x57, 0x8b, 0xf0, 0x8b, 0xf8]);
const BY_ESI: Code<'static> = Bytes(&[0x8b, 0xc6]);
const BY_EDI: Code<'static> = Bytes(&[0x8b, 0xc7]);
const POP_BOTH: Code<'static> = Bytes(&[0x5f, 0x5e]);
/// `push esi`, a call, `pop esi` and a return, which only tell that ESI stays.
const KEEPER: [Code<'static>; 4] = [Bytes(&[0x56]), UNKNOWN_CALL, Bytes(&[0x5e]), RET];
/// `mov ecx, [esp+4]`.
const PUSHED: Code<'static> = Bytes(&[0x8b, 0x4c, 0x24, 4]);
/// A routine that is not named and makes the call by the object that it receives. It is found by
/// `push ebp; mov ebp, esp`.
const CALLS: [Code<'static>; 4] = [
    Bytes(&[0x55, 0x8b, 0xec]),
    TABLE,
    BY_EDX,
    Bytes(&[0x5d, 0xc3]),
];

/// The routine receives the object by a load of its variable, and the function loads it again.
#[test]
fn a_routine_that_receives_what_a_variable_has_denies_its_class() {
    let denied = |name, parts: &dyn Fn(&Cells) -> [Part; 3]| assert_denied(name, &made(parts));
    let kept = |name, parts: &dyn Fn(&Cells) -> [Part; 3]| assert_kept(name, &[0, 1], &made(parts));
    let last = || vec![AGAIN, TABLE, BY_EDX, LEAVE];
    let first = |put: Part, load: &[Code<'static>]| {
        [[&[VARIABLE], load].concat(), with_return(&put), last()]
    };
    denied("in eax", &|cells| {
        first(put_at(&[], cells.vmts[2]), &[AGAIN])
    });
    denied("in edx", &|cells| {
        // mov edx, [ebp-4]; the routine is mov dword [edx], address
        let put = vec![Bytes(&[0xc7]), Address(2, cells.vmts[2])];
        first(put, &[Bytes(&[0x8b, 0x55, 0xfc])])
    });
    denied("in a field", &|cells| {
        let [before, routine, _] = first(put_at(&[8], cells.square), &[AGAIN]);
        let after = vec![AGAIN, FIELD, TABLE, BY_EDX, LEAVE];
        [before, routine, after]
    });
    kept("its own table", &|cells| {
        first(put_at(&[], cells.vmts[0]), &[AGAIN])
    });
    kept("another object", &|cells| {
        // mov eax, ecx
        first(put_at(&[], cells.vmts[2]), &[Bytes(&[0x8b, 0xc1])])
    });
    // push ebp; mov ebp, esp; sub esp, 12; mov [ebp-8], eax; mov [ebp-12], ecx; lea eax, [ebp-4]
    let open = Bytes(&[
        0x55, 0x8b, 0xec, 0x83, 0xec, 12, 0x89, 0x45, 0xf8, 0x89, 0x4d, 0xf4, 0x8d, 0x45, 0xfc,
    ]);
    // An address of the frame got out, so nothing tells the value of the places below it.
    let leaked = |cells: &Cells, load: &'static [u8], again: &'static [u8]| {
        placed(cells, &|start| {
            let put = with_return(&put_at(&[], cells.vmts[2]));
            let before = vec![open, Call(start + size(&put)), Bytes(load)];
            // mov eax, 1; ret
            let both = [&put[..], &[Bytes(&[0xb8, 1, 0, 0, 0]), RET]].concat();
            [before, both, vec![Bytes(again), TABLE, BY_EDX, LEAVE]]
        })
    };
    // mov eax, [ebp-8] and mov eax, [ebp-12]
    let (own, other): (&[u8], &[u8]) = (&[0x8b, 0x45, 0xf8], &[0x8b, 0x45, 0xf4]);
    denied("by the place alone", &|cells| leaked(cells, own, own));
    denied("with another place written after the load", &|cells| {
        // mov eax, [ebp-8]; mov [ebp-12], edx
        leaked(cells, &[0x8b, 0x45, 0xf8, 0x89, 0x55, 0xf4], own)
    });
    kept("another place", &|cells| leaked(cells, other, own));
    kept("the object put in the place after the load", &|cells| {
        // mov eax, [ebp-12]; mov edx, [ebp-8]; mov [ebp-12], edx
        let load = &[0x8b, 0x45, 0xf4, 0x8b, 0x55, 0xf8, 0x89, 0x55, 0xf4];
        leaked(cells, load, other)
    });
}

/// Puts in the module of `made` a method of `TShape` that calls `routine` and then passes the object
/// on to [`CALLS`], whose site it gives. `before` receives the addresses of the routine and of
/// [`KEEPER`].
fn pass_on(
    made: &mut Shapes,
    name: &str,
    routine: &[Code<'static>],
    (before, after): (&dyn Fn(u32, u32) -> Part, Code<'static>),
) -> u32 {
    let package = &mut made.package;
    let (writes, _) = super::put(package, routine);
    let (keeps, _) = super::put(package, &KEEPER);
    package.align();
    // Constants that end as no function does, so only the call says where the next one starts.
    package.put(b"\x0bABCDEFGHIJK");
    let (calls, site) = super::put(package, &CALLS);
    let code = [&before(writes, keeps)[..], &[Call(calls), after, RET]].concat();
    let (start, _) = super::put(package, &code);
    package.export(name, start);
    site
}

/// A module with nothing but the classes, and their addresses.
fn empty() -> (Shapes, Cells) {
    let own = std::cell::Cell::new(Cells::default());
    let made = made(&|cells| {
        own.set(*cells);
        [vec![], vec![RET], vec![TABLE, BY_EDX]]
    });
    (made, own.get())
}

/// `push ebx; mov ebx, eax; push eax; the routine; pop ecx; mov eax, ebx`, and the routine.
fn pushed(writes: u32) -> Part {
    let (push, pop) = (Bytes(&[0x50]), Bytes(&[0x59]));
    vec![SAVE, push, Call(writes), pop, BACK]
}
fn by_stack(table: u32) -> Part {
    vec![PUSHED, Bytes(&[0xc7]), Address(1, table), RET]
}

/// The call by the table is in a routine that receives the object and declares nothing of it.
#[test]
fn an_object_that_is_passed_on_keeps_no_class_that_a_routine_changed() {
    const NAME: &str = "@App@TShape@Draw$qqrv";
    let by_register = |table| with_return(&put_at(&[], table));
    let both = |writes, keeps| vec![BOTH, Call(keeps), BY_ESI, Call(writes), BY_EDI];
    // The call of KEEPER may be of any routine, so not every caller of the last one is known.
    for (is_other, missing) in [(true, "object-type"), (false, "every-caller")] {
        let (mut made, cells) = empty();
        let table = cells.vmts[if is_other { 2 } else { 0 }];
        let parts: (&dyn Fn(u32, u32) -> Part, _) = (&|writes, _| pushed(writes), POP);
        let site = pass_on(&mut made, NAME, &by_stack(table), parts);
        let seen = one(&[&made.package.build()], site, &VcallOptions::default());
        assert_eq!(seen.missing, [missing]);

        let (mut made, _) = empty();
        let site = pass_on(&mut made, NAME, &by_register(table), (&both, POP_BOTH));
        let seen = one(&[&made.package.build()], site, &VcallOptions::default());
        assert_eq!(seen.missing, [missing]);
        assert_ne!(NAMES.map(|name| seen.assumed.contains(&name)), [true; 2]);
    }

    // In both orders.
    let (mut made, cells) = empty();
    let sites = [("Draw", cells.vmts[2]), ("Fill", cells.vmts[0])].map(|(name, table)| {
        let name = format!("@App@TShape@{name}$qqrv");
        let parts: (&dyn Fn(u32, u32) -> Part, _) = (&|writes, _| pushed(writes), POP);
        pass_on(&mut made, &name, &by_stack(table), parts)
    });
    let file = made.package.build();
    let missing = |sites: &[u32]| {
        let answers = ask(&[&file], sites, &VcallOptions::default()).answers;
        let missing = answers.into_iter().map(|answer| answer.unwrap().missing);
        missing.collect::<Vec<_>>().concat()
    };
    let [first, second] = sites;
    assert_eq!(missing(&[first, second]), ["object-type", "every-caller"]);
    assert_eq!(missing(&[second, first]), ["every-caller", "object-type"]);
}

const NAMES: [&str; 2] = ["abi-assumed", "abi-body-under-abi"];

fn names(made: &Shapes) -> [bool; 2] {
    let seen = made.answer(&VcallOptions::default());
    NAMES.map(|name| seen.assumed.contains(&name))
}

/// A word of the frame rests on more than a register does after a call. The routine that has the
/// object there denies nothing of the one in the register, and the answer names what the word needs.
#[test]
fn an_answer_names_what_the_word_that_a_routine_reads_rests_on() {
    let made = |table: fn(&Cells) -> u32| {
        self::made(&|cells| {
            placed(cells, &|start| {
                // mov ecx, [esp+4]; mov dword [ecx], address
                let put = [PUSHED, Bytes(&[0xc7]), Address(1, table(cells)), RET];
                let keeps = Call(start + size(&put));
                // push esi; mov esi, eax; push eax
                let before = vec![Bytes(&[0x56, 0x8b, 0xf0, 0x50]), keeps];
                // pop ecx; mov eax, esi; the site; pop esi
                let after = vec![Bytes(&[0x59]), BY_ESI, TABLE, BY_EDX, Bytes(&[0x5e])];
                [before, [&put[..], &KEEPER].concat(), after]
            })
        })
    };
    let other = made(|cells| cells.vmts[2]);
    assert_perhaps_denied("in a register", &other);
    let own = made(|cells| cells.vmts[0]);
    for options in [VcallOptions::default(), refusing(&["private-locals"])] {
        assert_eq!(other.answer(&options).level, "candidate");
        let seen = own.answer(&options);
        assert_eq!(seen.level, "conditional");
        assert!(!seen.assumed.contains(&"private-locals"));
    }
}

/// What the function writes itself by the other register is not known of the one that it reads by
/// either.
#[test]
fn an_answer_names_what_the_write_of_the_function_rests_on() {
    type At = fn(&Cells) -> u32;
    type Case = (
        &'static [usize],
        &'static [Code<'static>],
        fn(u32) -> Part,
        At,
        At,
    );
    // mov dword [esi], address and mov dword [esi+8], address
    let cases: [Case; 2] = [
        (
            &[0, 1],
            &[],
            |at| vec![Bytes(&[0xc7]), Address(6, at)],
            |cells| cells.vmts[2],
            |cells| cells.vmts[0],
        ),
        (
            &[2],
            &[FIELD],
            |at| vec![Bytes(&[0xc7, 0x46]), Address(8, at)],
            |cells| cells.square,
            |cells| cells.other,
        ),
    ];
    for (classes, field, put, other, own) in cases {
        let made = |at: At| {
            self::made(&|cells| {
                let load = [&[BY_EDI], field, &[TABLE, BY_EDX, POP_BOTH]].concat();
                [vec![BOTH], KEEPER.to_vec(), [put(at(cells)), load].concat()]
            })
        };
        let wrong = made(other);
        assert_perhaps_denied("by the other register", &wrong);
        for name in NAMES {
            assert_eq!(
                wrong.answer(&refusing(&[name])).level,
                "candidate",
                "{name}"
            );
        }
        let right = made(own);
        assert_kept("of its own", classes, &right);
        assert_ne!(names(&right), [true; 2]);
    }
}

/// What the function puts itself in a field of an object that is known to be the same denies nothing
/// and is not named.
#[test]
fn a_field_that_the_function_puts_in_a_known_object_keeps_the_answer() {
    let made = made(&|cells| {
        // mov dword [ebx+8], address; mov eax, [ebx+8]
        let put = [Bytes(&[0xc7, 0x43]), Address(8, cells.square)];
        let load = [Bytes(&[0x8b, 0x43, 8]), TABLE, BY_EDX, POP];
        [vec![SAVE], vec![RET], [&put[..], &load].concat()]
    });
    assert_perhaps_denied("by one register", &made);
    assert_eq!(names(&made), [false; 2]);
}

/// One way puts another table and the other one the table of the class. The answer is the same
/// whichever comes first.
#[test]
fn the_names_of_an_answer_do_not_depend_on_the_order_of_the_ways() {
    let made = |tables: fn(&Cells) -> [u32; 2], is_first: bool| {
        self::made(&|cells| {
            placed(cells, &|start| {
                let puts = tables(cells).map(|table| with_return(&put_at(&[], table)));
                let keeps = start + size(&puts[0]) + size(&puts[1]);
                // test ebx, ebx; je or jne to the second call; a call; jmp past it; a call
                let jump = if is_first { 0x74 } else { 0x75 };
                let ways: &'static [u8] = match jump {
                    0x74 => &[0x85, 0xdb, 0x74, 7],
                    _ => &[0x85, 0xdb, 0x75, 7],
                };
                let before = vec![
                    BOTH,
                    Call(keeps),
                    BY_ESI,
                    Bytes(ways),
                    Call(start + size(&puts[0])),
                    Bytes(&[0xeb, 5]),
                ];
                let after = vec![BY_EDI, TABLE, BY_EDX, POP_BOTH];
                [before, [&puts[0][..], &puts[1], &KEEPER].concat(), after]
            })
        })
    };
    for is_first in [true, false] {
        for tables in [
            (|cells| [cells.vmts[2], cells.vmts[0]]) as fn(&Cells) -> [u32; 2],
            |cells| [cells.vmts[0], cells.vmts[2]],
        ] {
            let made = made(tables, is_first);
            assert_perhaps_denied("on one way", &made);
        }
        let own = made(|cells| [cells.vmts[0], cells.vmts[1]], is_first);
        assert_kept("two of its own", &[0, 1], &own);
        assert_ne!(names(&own), [true; 2]);
    }
}

/// Two functions that differ only in what is written have each its own answer, before and after the
/// other one, for each way to find the write.
#[test]
fn the_answer_after_a_routine_does_not_depend_on_the_other_sites() {
    /// The parts by what is written.
    type Form = fn(u32) -> [Part; 3];
    type At = fn(&Cells) -> [u32; 2];
    let tables: At = |cells| [cells.vmts[2], cells.vmts[0]];
    let fields: At = |cells| [cells.square, cells.other];
    let forms: [(&str, At, Form); 4] = [
        ("a register", tables, |at| {
            let after = vec![BACK, TABLE, BY_EDX, POP];
            [vec![SAVE], with_return(&put_at(&[], at)), after]
        }),
        ("a variable", tables, |at| {
            let after = vec![AGAIN, TABLE, BY_EDX, LEAVE];
            let put = with_return(&put_at(&[], at));
            [vec![VARIABLE, AGAIN], put, after]
        }),
        ("the stack", tables, |at| {
            // push eax; the routine; pop ecx; mov eax, ebx
            let put = vec![PUSHED, Bytes(&[0xc7]), Address(1, at), RET];
            let after = vec![Bytes(&[0x59]), BACK, TABLE, BY_EDX, POP];
            [vec![SAVE, Bytes(&[0x50])], put, after]
        }),
        ("a field by another register", fields, |at| {
            // mov dword [esi+8], address
            let put = [Bytes(&[0xc7, 0x46]), Address(8, at), BY_EDI, FIELD];
            let after = [&put[..], &[TABLE, BY_EDX, POP_BOTH]].concat();
            [vec![BOTH], KEEPER.to_vec(), after]
        }),
    ];
    for (name, values, form) in forms {
        let own = std::cell::Cell::new(0);
        let mut made = made(&|cells| {
            let [other, same] = values(cells);
            own.set(same);
            form(other)
        });
        let first = made.site;
        let [before, routine, after] = form(own.get());
        let (start, _) = super::put(&mut made.package, &routine);
        let code = [&before[..], &[Call(start)], &after, &[RET]].concat();
        let (function, second) = super::put(&mut made.package, &code);
        made.package.export("@App@TShape@Draw$qqrv", function);
        let file = made.package.build();
        let seen = |sites: &[u32]| {
            let answers = ask(&[&file], sites, &VcallOptions::default()).answers;
            let seen = answers.into_iter().map(|answer| {
                let seen = answer.unwrap();
                (seen.level, NAMES.map(|name| seen.assumed.contains(&name)))
            });
            seen.collect::<Vec<_>>()
        };
        let (other, own) = (seen(&[first])[0], seen(&[second])[0]);
        assert_ne!(other, own, "{name}");
        assert_eq!(own.0, "conditional", "{name}");
        assert_eq!(seen(&[first, second]), [other, own], "{name}");
        assert_eq!(seen(&[second, first]), [own, other], "{name}");
    }
}

/// One write can have readers by its own register and by another load of the place of the object, and
/// each one knows it by itself.
#[test]
fn every_reader_after_one_write_knows_it() {
    type At = fn(&Cells) -> u32;
    // push ebp; mov ebp, esp; sub esp, 12; push ebx; push esi; mov [ebp-8], eax; lea eax, [ebp-4]
    let open = Bytes(&[
        0x55, 0x8b, 0xec, 0x83, 0xec, 12, 0x53, 0x56, 0x89, 0x45, 0xf8, 0x8d, 0x45, 0xfc,
    ]);
    // mov ebx, [ebp-8]; mov eax, ebx
    let load = Bytes(&[0x8b, 0x5d, 0xf8, 0x8b, 0xc3]);
    // mov esi, [ebx+8]; mov edx, [ebp-8]; mov eax, [edx+8]
    let read = Bytes(&[0x8b, 0x73, 8, 0x8b, 0x55, 0xf8, 0x8b, 0x42, 8]);
    // mov eax, esi; pop esi; pop ebx
    let second = [BY_ESI, TABLE, BY_EDX, Bytes(&[0x5e, 0x5b]), LEAVE];
    let made = |table: At| {
        self::made(&|cells| {
            placed(cells, &|start| {
                let put = with_return(&put_at(&[8], table(cells)));
                let before = vec![open, Call(start + size(&put)), load];
                // An address of the frame got out to `mov eax, 1; ret`.
                let both = [&put[..], &[Bytes(&[0xb8, 1, 0, 0, 0]), RET]].concat();
                let after = [&[read, TABLE, BY_EDX], &second[..]].concat();
                [before, both, after]
            })
        })
    };
    let forms: [(&str, At); 2] = [
        ("candidate", |cells| cells.square),
        ("conditional", |cells| cells.other),
    ];
    for (level, table) in forms {
        let made = made(table);
        let file = made.package.build();
        let last = made.site;
        let first = last - size(&[BY_EDX, BY_ESI, TABLE]);
        for sites in [&[first][..], &[last], &[first, last], &[last, first]] {
            let answers = ask(&[&file], sites, &VcallOptions::default()).answers;
            let mut levels = answers.into_iter().map(|answer| answer.unwrap().level);
            assert!(levels.all(|seen| seen == level), "{level} {sites:?}");
        }
    }
}

/// One block can have many readers, each with its own write before it. The block is read once for all
/// of them, so the work grows as their number and not as its square, and the answers are the same
/// whichever is asked first.
#[test]
fn the_work_of_many_readers_of_a_block_grows_as_they_do() {
    type Form = (
        &'static str,
        &'static [Code<'static>],
        fn(&Cells, u32) -> [Part; 2],
    );
    let forms: [(&str, Form); 2] = [
        (
            "a field that the function puts",
            ("candidate", &[VARIABLE], |cells, _| {
                // mov dword [eax+8], address; mov edx, [ebp-4]; mov eax, [edx+8]
                let load = Bytes(&[0x8b, 0x55, 0xfc, 0x8b, 0x42, 8]);
                let put = [&[AGAIN], &put_at(&[8], cells.square)[..]].concat();
                [[&put[..], &[load, TABLE, BY_EDX]].concat(), vec![RET]]
            }),
        ),
        (
            "a table that a routine puts",
            ("conditional", &[SAVE], |cells, start| {
                // push ebx; the routine; pop ecx
                let give = [Bytes(&[0x53]), Call(start), Bytes(&[0x59])];
                let put = vec![PUSHED, Bytes(&[0xc7]), Address(1, cells.vmts[0]), RET];
                [[&give[..], &[BACK, TABLE, BY_EDX]].concat(), put]
            }),
        ),
    ];
    for (name, (level, open, parts)) in forms {
        let work = [50, 100, 200].map(|count: u32| {
            let stride = std::cell::Cell::new(0);
            let made = shapes(Kind::default(), |cells| {
                stride.set(size(&parts(cells, 0)[0]));
                let start = cells.start + size(open) + count * stride.get() + 1;
                let [part, routine] = parts(cells, start);
                [open, &part.repeat(count as usize), &[RET], &routine].concat()
            });
            let sites: Vec<_> = (0..count)
                .map(|back| made.site - back * stride.get())
                .collect();
            let file = made.package.build();
            let run = |sites: &[u32]| {
                let mut budget = Budget::default();
                let answers = ask_within(&[&file], sites, &VcallOptions::default(), &mut budget);
                let answers: Result<Vec<_>, _> = answers.answers.into_iter().collect();
                (answers.unwrap(), budget.used().work)
            };
            let (mut answers, work) = run(&sites);
            let other = answers.iter().find(|seen| seen.level != level);
            assert_eq!(other, None, "{name}");
            answers.reverse();
            let turned: Vec<_> = sites.iter().rev().copied().collect();
            assert_eq!(run(&turned).0, answers, "{name}");
            work
        });
        let [first, second] = [work[1] - work[0], work[2] - work[1]];
        // The second step has twice as many, and each reader goes through the writes before it, since
        // none is certain to be in its object.
        assert!(2 * second <= 7 * first, "{name}: {work:?}");
    }
}

/// The work can end anywhere, and the answer then says so and is never the one that the routine
/// denies.
#[test]
fn a_quota_in_the_search_of_what_a_routine_writes_is_told() {
    let table = made(&|cells| {
        let put = put_at(&[], cells.vmts[2]);
        [
            vec![SAVE],
            with_return(&put),
            vec![BACK, TABLE, BY_EDX, POP],
        ]
    });
    let field = made(&|cells| {
        let put = put_at(&[8], cells.square);
        let last = vec![BACK, FIELD, TABLE, BY_EDX, POP];
        [vec![SAVE], with_return(&put), last]
    });
    let stack = made(&|cells| {
        // push eax; the routine; pop ecx; mov eax, ebx
        let put = [PUSHED, Bytes(&[0xc7]), Address(1, cells.vmts[2])];
        let last = vec![Bytes(&[0x59]), BACK, TABLE, BY_EDX, POP];
        [vec![SAVE, Bytes(&[0x50])], with_return(&put), last]
    });
    let variable = made(&|cells| {
        let put = with_return(&put_at(&[], cells.vmts[2]));
        let last = vec![AGAIN, TABLE, BY_EDX, LEAVE];
        [vec![VARIABLE, AGAIN], put, last]
    });
    for made in [table, field, stack, variable] {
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
        assert_eq!(whole.level, "candidate");
        let mut ends = [0; 2];
        for work in (0..40_000).step_by(40) {
            let (seen, report) = run(work);
            let is_cut = report.incomplete.sites + report.unread.sites > 0;
            assert!(is_cut || seen == whole, "{work}: {seen:?}");
            assert_ne!(seen.level, "conditional", "{work}: {seen:?}");
            ends[usize::from(is_cut)] += 1;
        }
        assert!(ends[0] > 50 && ends[1] > 50, "{ends:?}");
    }
}
