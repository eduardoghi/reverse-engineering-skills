//! What a routine that the function calls writes over what the files declare of an object.

use super::typed::{Cells, Kind, Shapes, shapes};
use super::*;
use crate::cfg::CfgLimits;

const EAX_CELL: u8 = 0xa1;
const FIELD: Code<'static> = Bytes(&[0x8b, 0x40, 8]);
/// `push ebx; mov ebx, eax`, `mov eax, ebx` and `pop ebx`.
const SAVE: Code<'static> = Bytes(&[0x53, 0x8b, 0xd8]);
const BACK: Code<'static> = Bytes(&[0x8b, 0xc3]);
const POP: Code<'static> = Bytes(&[0x5b]);
/// `mov dl, 1` and `mov dl, 0`.
const NEW: Code<'static> = Bytes(&[0xb2, 1]);
const KEEP: Code<'static> = Bytes(&[0xb2, 0]);

type Part = Vec<Code<'static>>;

fn size(part: &[Code<'_>]) -> u32 {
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

fn made(parts: &dyn Fn(&Cells) -> [Part; 3]) -> Shapes {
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

fn assert_denied(name: &str, made: &Shapes) {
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
fn put_at(disp: &'static [u8], address: u32) -> Part {
    let [low, high @ ..] = disp else {
        return vec![Bytes(&[0xc7]), Address(0, address)];
    };
    assert!(high.is_empty());
    vec![Bytes(&[0xc7, 0x40]), Address(*low, address)]
}

fn with_return(code: &[Code<'static>]) -> Part {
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
    kept("on one way of the routine", &|cells| {
        // test edx, edx; je past the write
        let way = [Bytes(&[0x85, 0xd2, 0x74, 6])];
        let put = put_at(&[], cells.vmts[2]);
        [vec![SAVE], with_return(&[&way[..], &put].concat()), last()]
    });
    // mov [ecx], ecx
    kept("a write after it that may be there", &|cells| {
        first(cells, 2, &[Bytes(&[0x89, 0x09])])
    });
    // push ebp; mov ebp, esp; push eax; push ebx; mov ebx, eax; a call; mov eax, ebx; the call of the
    // routine; mov eax, [ebp-4]; the site; pop ebx; leave. After the first call the place of the
    // frame rests on what the register does.
    denied(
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
    kept("before a call that may write there", &|cells| {
        let [before, routine, after] = first(cells, 2, &[]);
        [before, routine, [vec![UNKNOWN_CALL], after].concat()]
    });
    kept("over another table, before one that may stay", &|cells| {
        // mov dword [eax], address; the routine writes in the object of ECX
        let put = put_at(&[], cells.vmts[2]);
        let before = [vec![SAVE], put, vec![Bytes(&[0x8b, 0xc1])]].concat();
        [before, with_return(&put_at(&[], cells.vmts[0])), last()]
    });
}

/// The address of a cell with the table of a class stands for an object of the module, since that is
/// what the file has in its first dword.
#[test]
fn an_object_that_a_routine_puts_in_a_field_denies_its_class() {
    let last = || vec![BACK, FIELD, TABLE, BY_EDX, POP];
    let put = |address| [vec![SAVE], with_return(&put_at(&[8], address)), last()];
    let denied = |name, parts: &dyn Fn(&Cells) -> [Part; 3]| assert_denied(name, &made(parts));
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
    kept("an address of no object", &|cells| put(cells.start));
    kept("nothing", &|_| {
        // mov dword [eax+8], 0
        let zero = Bytes(&[0xc7, 0x40, 8, 0, 0, 0, 0]);
        [vec![SAVE], with_return(&[zero]), last()]
    });
    kept("in another field", &|cells| {
        let put = put_at(&[12], cells.square);
        [vec![SAVE], with_return(&put), last()]
    });
    denied(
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
    kept(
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
    kept("before a call that may write there", &|cells| {
        let [before, routine, after] = put(cells.square);
        [before, routine, [vec![UNKNOWN_CALL], after].concat()]
    });
}

#[test]
fn a_constructor_that_gives_back_an_object_of_another_class_makes_none() {
    let last = || vec![TABLE, BY_EDX];
    let new = |cells: &Cells| vec![NEW, Address(EAX_CELL, cells.square)];
    let denied = |name, parts: &dyn Fn(&Cells) -> [Part; 3]| assert_denied(name, &made_by(parts));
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
    assert_denied("with an object to use", &keeps(2));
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
    let denied = |name, parts: &dyn Fn(&Cells) -> [Part; 3]| assert_denied(name, &made_by(parts));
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

/// The states follow what a routine leaves in the frame of the function, and only a search back from
/// a load knows what it leaves in an object. Both take the same writes of a routine for certain.
#[test]
fn a_routine_changes_the_same_places_of_the_frame_and_of_an_object() {
    type Routine = fn(&Cells) -> Part;
    let cases: [(&str, bool, Routine); 6] = [
        ("a number", true, |cells| put_at(&[8], cells.square)),
        ("in the place before", false, |cells| {
            put_at(&[4], cells.square)
        }),
        // test edx, edx; je past the write
        ("on one path", false, |cells| {
            let way = vec![Bytes(&[0x85, 0xd2, 0x74, 7])];
            [way, put_at(&[8], cells.square)].concat()
        }),
        // mov [eax+8], ecx
        ("before an unknown value", false, |cells| {
            let other = vec![Bytes(&[0x89, 0x48, 8])];
            [put_at(&[8], cells.square), other].concat()
        }),
        // mov [ecx], ecx
        ("before a write anywhere", false, |cells| {
            let other = vec![Bytes(&[0x89, 0x09])];
            [put_at(&[8], cells.square), other].concat()
        }),
        // push ecx; pop ecx
        ("before one in its own frame", true, |cells| {
            let other = vec![Bytes(&[0x51, 0x59])];
            [put_at(&[8], cells.square), other].concat()
        }),
    ];
    for (name, is_changed, routine) in cases {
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
        assert_eq!(is_told, is_changed, "{name}");
        match is_changed {
            true => assert_denied(name, &object),
            false => assert_kept(name, &[2], &object),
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
    kept("on one way of the routine", &|cells| {
        // test edx, edx; je past the write
        let way = Bytes(&[0x85, 0xd2, 0x74, 6]);
        let put = by(WORD, cells.vmts[2]);
        leaked(cells, [&[WORD, way], &put[1..]].concat())
    });
    kept("before a write that may be there", &|cells| {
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
    // push esi; push edi; mov esi, eax; mov edi, eax
    const BOTH: Code<'static> = Bytes(&[0x56, 0x57, 0x8b, 0xf0, 0x8b, 0xf8]);
    // mov eax, esi and mov eax, edi
    const ESI: Code<'static> = Bytes(&[0x8b, 0xc6]);
    const EDI: Code<'static> = Bytes(&[0x8b, 0xc7]);
    // pop edi; pop esi
    const END: Code<'static> = Bytes(&[0x5f, 0x5e]);
    let made = |[by, read]: [Code<'static>; 2], field: bool, put: &dyn Fn(&Cells) -> Part| {
        self::made(&|cells| {
            let after = match field {
                true => vec![read, FIELD, TABLE, BY_EDX, END],
                false => vec![read, TABLE, BY_EDX, END],
            };
            let put = with_return(&put(cells));
            let keeps = cells.start + size(&[BOTH, by]) + 10 + size(&after) + 1 + size(&put);
            // push esi; a call; pop esi; ret
            let keeper = [Bytes(&[0x56]), UNKNOWN_CALL, Bytes(&[0x5e]), RET];
            let both = [&put[..], &keeper].concat();
            [vec![BOTH, Call(keeps), by], both, after]
        })
    };
    const NAMES: [&str; 2] = ["abi-assumed", "abi-body-under-abi"];
    for ways in [[ESI, EDI], [EDI, ESI]] {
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
            let named = |put: Put| {
                let made = made(ways, field, &put);
                assert_kept("under a name", classes, &made);
                let seen = made.answer(&VcallOptions::default());
                NAMES.map(|name| seen.assumed.contains(&name))
            };
            assert_eq!(named(other), [true; 2], "{field}");
            // What the object can have anyway changes nothing.
            assert_ne!(named(own), [true; 2], "{field}");
            for name in NAMES {
                let seen = made(ways, field, &other).answer(&refusing(&[name]));
                assert_eq!(seen.level, "candidate", "{field} {name}");
            }
        }
    }
}

/// Two functions that differ only in what their routines write have each its own answer, before and
/// after the other one.
#[test]
fn the_answer_after_a_routine_does_not_depend_on_the_other_sites() {
    let mut made = made(&|cells| {
        let put = put_at(&[], cells.vmts[2]);
        [
            vec![SAVE],
            with_return(&put),
            vec![BACK, TABLE, BY_EDX, POP],
        ]
    });
    let (table, first) = (made.shape.vmt, made.site);
    let (own, _) = super::put(&mut made.package, &with_return(&put_at(&[], table)));
    let code = [SAVE, Call(own), BACK, TABLE, BY_EDX, POP, RET];
    let (start, second) = super::put(&mut made.package, &code);
    made.package.export("@App@TShape@Draw$qqrv", start);
    let file = made.package.build();
    let levels = |sites: &[u32]| {
        let answers = ask(&[&file], sites, &VcallOptions::default()).answers;
        let levels = answers.into_iter().map(|answer| answer.unwrap().level);
        levels.collect::<Vec<_>>()
    };
    assert_eq!(levels(&[first]), ["candidate"]);
    assert_eq!(levels(&[second]), ["conditional"]);
    assert_eq!(levels(&[first, second]), ["candidate", "conditional"]);
    assert_eq!(levels(&[second, first]), ["conditional", "candidate"]);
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
        // push eax; the routine has it in [esp+4]; pop eax
        let put = [
            Bytes(&[0x8b, 0x4c, 0x24, 4, 0xc7]),
            Address(1, cells.vmts[2]),
        ];
        let last = vec![Bytes(&[0x58]), TABLE, BY_EDX];
        [vec![Bytes(&[0x50])], with_return(&put), last]
    });
    for made in [table, field, stack] {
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
