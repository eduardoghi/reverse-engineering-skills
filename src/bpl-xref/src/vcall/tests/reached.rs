//! What some path of the function may leave in the places that an answer rests on.
//!
//! Each case that takes the answer away has a twin that keeps it.

use super::changed::{BACK, POP, SAVE, assert_untyped, size, with_return};
use super::typed::{Cells, Kind, Shapes, shapes};
use super::*;

pub(super) type Part = Vec<Code<'static>>;

/// `mov eax, [eax+8]`, a field that is declared as `TOther`.
const FIELD: Code<'static> = Bytes(&[0x8b, 0x40, 8]);
/// `test edx, edx` and a jump over the next 6 bytes when it is zero.
const MAYBE: Code<'static> = Bytes(&[0x85, 0xd2, 0x74, 6]);

/// What the object has as its table, and what its field has.
pub(super) const PLACES: [bool; 2] = [false, true];

/// `first`, and then the call by the object or by what is in its field.
pub(super) fn made(is_field: bool, first: &dyn Fn(&Cells) -> Part) -> Shapes {
    made_of(Kind::default(), is_field, first)
}

pub(super) fn made_of(kind: Kind, is_field: bool, first: &dyn Fn(&Cells) -> Part) -> Shapes {
    shapes(kind, |cells| {
        let load: &[Code<'static>] = match is_field {
            true => &[FIELD],
            false => &[],
        };
        [&first(cells)[..], load, &[TABLE, BY_EDX, RET]].concat()
    })
}

/// The answer goes away with any hypothesis refused or none.
fn assert_gone(name: &str, is_field: bool, first: &dyn Fn(&Cells) -> Part) {
    let made = made(is_field, first);
    for refused in [&[][..], &["abi-assumed"], &["declared-types"]] {
        let seen = made.answer(&refusing(refused));
        assert_eq!(
            (seen.level, seen.form),
            ("candidate", "object"),
            "{name} {refused:?}"
        );
        assert_eq!(seen.missing, ["object-type"], "{name} {refused:?}");
    }
}

/// The same with a step that tells the write at `at` bytes from the start of the function, which
/// one that is on every path does not have.
fn assert_taken(name: &str, is_field: bool, at: u32, first: &dyn Fn(&Cells) -> Part) {
    assert_gone(name, is_field, first);
    let start = std::cell::Cell::new(0);
    shapes(Kind::default(), |cells| {
        start.set(cells.start);
        first(cells)
    });
    let text = made(is_field, first).text(false);
    let step = format!("the instruction at 0x{:08x} may leave ", start.get() + at);
    assert!(text.contains(&step), "{name}: {step} in {text}");
}

fn assert_kept(name: &str, is_field: bool, first: &dyn Fn(&Cells) -> Part) {
    let made = made(is_field, first);
    let seen = made.answer(&VcallOptions::default());
    assert_eq!((seen.level, seen.form), ("conditional", "object"), "{name}");
    let classes: &[usize] = if is_field { &[2] } else { &[0, 1] };
    let rows: Vec<_> = classes.iter().map(|&at| made.row(at)).collect();
    assert_eq!(seen.rows, rows, "{name}");
}

/// The object comes in EAX as what was in the field, a `TOther` here.
fn assert_kept_as(class: usize, name: &str, first: &dyn Fn(&Cells) -> Part) {
    let made = made(false, first);
    let seen = made.answer(&VcallOptions::default());
    assert_eq!((seen.level, seen.form), ("conditional", "object"), "{name}");
    assert_eq!(seen.rows, [made.row(class)], "{name}");
}

/// `mov dword [eax], address`, in 6 bytes.
pub(super) fn put(address: u32) -> Part {
    vec![Bytes(&[0xc7]), Address(0, address)]
}

/// `mov dword [eax+8], address`, in 7 bytes.
pub(super) fn put_field(address: u32) -> Part {
    vec![Bytes(&[0xc7, 0x40]), Address(8, address)]
}

#[test]
fn a_known_table_of_one_path_counts_by_its_class() {
    let maybe = |cells: &Cells, at: usize| [&[MAYBE][..], &put(cells.vmts[at])].concat();
    assert_taken("another one", false, 4, &|cells| maybe(cells, 2));
    assert_kept("its own", false, &|cells| maybe(cells, 0));
    assert_kept("one below", false, &|cells| maybe(cells, 1));
}

/// The place only keeps what it has.
#[test]
fn a_table_that_is_not_known_takes_the_answer_unless_it_was_there() {
    // mov [eax], ecx
    let store = Bytes(&[0x89, 0x08]);
    assert_taken("received", false, 0, &|_| vec![store]);
    // mov ecx, [ecx+4]
    let field = Bytes(&[0x8b, 0x49, 4]);
    assert_taken("loaded", false, 3, &|_| vec![field, store]);
    // mov ecx, [eax]
    let own = Bytes(&[0x8b, 0x08]);
    assert_kept("its own", false, &|_| vec![own, store]);
    assert_gone("after another one", false, &|cells| {
        [&put(cells.vmts[2])[..], &[own, store]].concat()
    });
    // push ecx, and pop ecx
    let (save, back) = (Bytes(&[0x51]), Bytes(&[0x59]));
    assert_kept("its own by the stack", false, &|_| {
        vec![own, save, Bytes(&[0x33, 0xc9]), back, store]
    });
}

#[test]
fn what_is_put_in_a_field_counts_by_its_class() {
    // mov [eax+8], ecx
    assert_kept("received", true, &|_| vec![Bytes(&[0x89, 0x48, 8])]);
    // mov [eax+8], eax
    assert_taken("the object itself", true, 0, &|_| {
        vec![Bytes(&[0x89, 0x40, 8])]
    });
    // mov [eax+12], eax
    assert_kept("the object itself in another", true, &|_| {
        vec![Bytes(&[0x89, 0x40, 12])]
    });
}

#[test]
fn an_address_put_in_a_field_is_known() {
    // The object comes after the code, 1 byte into its last part.
    let object = |cells: &Cells, class: usize| {
        let jump = Bytes(&[0xeb, 5]);
        let object = cells.start + 3;
        [
            &[jump, Address(0, cells.vmts[class])][..],
            &put_field(object),
        ]
        .concat()
    };
    assert_kept("an object of its class", true, &|cells| object(cells, 2));
    assert_taken("one of another", true, 7, &|cells| object(cells, 0));
    assert_taken("no object", true, 0, &|cells| put_field(cells.start));
    // The call by nil fails.
    assert_kept("nil", true, &|_| vec![Bytes(&[0xc7, 0x40, 8, 0, 0, 0, 0])]);
}

#[test]
fn a_calculated_value_or_a_part_of_one_takes_the_answer() {
    let cases: [(&str, &'static [u8], usize, i8); 4] = [
        ("a byte", &[0xc6, 0x40, 1, 5], 2, 3),
        ("a word", &[0x66, 0x89, 0x48, 2], 3, 2),
        ("a sum in place", &[0x83, 0x40, 0, 4], 2, 4),
        ("a not in place", &[0xf7, 0x50, 0], 2, 4),
    ];
    for is_field in PLACES {
        for (name, code, disp, past) in cases {
            let moved = |by: i8| -> &'static [u8] {
                let mut code = code.to_vec();
                code[disp] = code[disp].wrapping_add_signed(by);
                code.leak()
            };
            let own = if is_field { 8 } else { 0 };
            let (own, other) = (moved(own), moved(own + past));
            assert_gone(name, is_field, &|_| vec![Bytes(own)]);
            assert_kept(name, is_field, &|_| vec![Bytes(other)]);
        }
    }
}

/// Both paths count, and the one without the write keeps the class.
#[test]
fn a_write_that_may_not_happen_counts_as_one_path() {
    // mov edx, eax; mov edi, eax; mov eax, address; rep stosd; mov eax, edx
    let fill = |cells: &Cells, class: usize| {
        let first = Bytes(&[0x8b, 0xd0, 0x8b, 0xf8]);
        let last = Bytes(&[0xf3, 0xab, 0x8b, 0xc2]);
        vec![first, Address(0xb8, cells.vmts[class]), last]
    };
    assert_gone("a fill of another", false, &|cells| fill(cells, 2));
    assert_kept("a fill of its own", false, &|cells| fill(cells, 0));
    // push ebx; mov ebx, eax; mov ecx, address; cmpxchg [ebx], ecx; mov eax, ebx; pop ebx
    let change = |cells: &Cells, class: usize| {
        let first = Bytes(&[0x53, 0x8b, 0xd8]);
        let last = Bytes(&[0x0f, 0xb1, 0x0b, 0x8b, 0xc3, 0x5b]);
        vec![first, Address(0xb9, cells.vmts[class]), last]
    };
    assert_taken("a change to another", false, 8, &|cells| change(cells, 2));
    assert_kept("a change to its own", false, &|cells| change(cells, 1));
}

#[test]
fn a_write_at_a_place_that_is_not_known_counts_by_where_its_address_comes_from() {
    for is_field in PLACES {
        // mov dword [eax+ecx*4], 5
        assert_taken("an index in the object", is_field, 0, &|_| {
            vec![Bytes(&[0xc7, 0x04, 0x88, 5, 0, 0, 0])]
        });
        // mov dword [edx+ecx*4], 5
        assert_kept("an index in another", is_field, &|_| {
            vec![Bytes(&[0xc7, 0x04, 0x8a, 5, 0, 0, 0])]
        });
        // add ecx, eax; mov dword [ecx], 5
        assert_taken("a sum with the object", is_field, 2, &|_| {
            vec![Bytes(&[0x03, 0xc8, 0xc7, 0x01, 5, 0, 0, 0])]
        });
        // add ecx, edx; mov dword [ecx], 5
        assert_kept("a sum of others", is_field, &|_| {
            vec![Bytes(&[0x03, 0xca, 0xc7, 0x01, 5, 0, 0, 0])]
        });
        // mov ecx, 16; shl ecx, 8; mov dword [ecx], 5
        assert_taken("only numbers", is_field, 8, &|_| {
            vec![Bytes(&[
                0xb9, 16, 0, 0, 0, 0xc1, 0xe1, 8, 0xc7, 0x01, 5, 0, 0, 0,
            ])]
        });
        // mov dword [ecx], 5
        assert_kept("received", is_field, &|_| {
            vec![Bytes(&[0xc7, 0x01, 5, 0, 0, 0])]
        });
    }
}

/// A known index of zero says where the write is, and not that there is none.
#[test]
fn an_index_of_zero_is_at_the_place_of_its_base() {
    // xor ecx, ecx; mov [eax+ecx*4+8], eax, and the same at 12
    let field = |disp: u8| vec![Bytes(vec![0x31, 0xc9, 0x89, 0x44, 0x88, disp].leak())];
    assert_taken("the field", true, 2, &|_| field(8));
    assert_kept("another field", true, &|_| field(12));
    // xor ecx, ecx; test edx, edx; je past; mov dword [eax+ecx*4], address
    let table = |address: u32| {
        let first = Bytes(&[0x31, 0xc9, 0x85, 0xd2, 0x74, 7, 0xc7, 0x04]);
        vec![first, Address(0x88, address)]
    };
    assert_taken("another table", false, 6, &|cells| table(cells.vmts[2]));
    assert_kept("its own table", false, &|cells| table(cells.vmts[0]));
    // mov edx, eax; mov edi, eax; xor ecx, ecx; mov eax, address; rep stosd; mov eax, edx
    assert_kept("a fill of zero times", false, &|cells| {
        let first = Bytes(&[0x8b, 0xd0, 0x8b, 0xf8, 0x31, 0xc9]);
        let last = Bytes(&[0xf3, 0xab, 0x8b, 0xc2]);
        vec![first, Address(0xb8, cells.vmts[2]), last]
    });
}

/// One register that is added has the object as well as the other one.
#[test]
fn an_index_can_be_the_object() {
    for is_field in PLACES {
        // mov dword [ecx+eax], 5
        assert_gone("the index", is_field, &|_| {
            vec![Bytes(&[0xc7, 0x04, 0x01, 5, 0, 0, 0])]
        });
        // mov dword [ecx+edx], 5
        assert_kept("two others", is_field, &|_| {
            vec![Bytes(&[0xc7, 0x04, 0x11, 5, 0, 0, 0])]
        });
    }
    // add ecx, eax; mov ecx, [ecx+8]; mov dword [ecx], 5
    assert_kept("what is at a sum", true, &|_| {
        vec![Bytes(&[0x03, 0xc8, 0x8b, 0x49, 8, 0xc7, 0x01, 5, 0, 0, 0])]
    });
    // test edx, edx; je past; inc ecx, some times. Then shl ecx, 2; mov dword [ecx], 5
    let values = |count: usize| {
        let way = Bytes(&[0x85, 0xd2, 0x74, 1, 0x41]);
        let store = Bytes(&[0xc1, 0xe1, 2, 0xc7, 0x01, 5, 0, 0, 0]);
        [&vec![way; count][..], &[store]].concat()
    };
    assert_kept("a few values", false, &|_| values(3));
    assert_gone("more than are followed", false, &|_| values(8));
}

/// An address that went through a register that is not followed, or that the code makes of what it
/// loads, can be the one of any object. One that is loaded as it is has the names of its place.
#[test]
fn an_address_out_of_the_registers_followed_can_be_the_object() {
    // `code`, which gives ecx, and mov [ecx+8], ecx for the field or mov [ecx], ecx for the table
    let after = |code: &'static [u8], is_field: bool| {
        let store: &[u8] = if is_field {
            &[0x89, 0x49, 8]
        } else {
            &[0x89, 0x09]
        };
        move |_: &Cells| vec![Bytes(code), Bytes(store)]
    };
    let any: [(&str, &[u8]); 3] = [
        // movd ecx, mm0
        ("movd", &[0x0f, 0x7e, 0xc1]),
        // movd ecx, xmm0
        ("movd of sse", &[0x66, 0x0f, 0x7e, 0xc1]),
        // movbe ecx, [edx]
        ("movbe", &[0x0f, 0x38, 0xf0, 0x0a]),
    ];
    for is_field in PLACES {
        for (name, code) in any {
            assert_gone(name, is_field, &after(code, is_field));
        }
        // mov ecx, [edx]
        assert_kept("a load", is_field, &after(&[0x8b, 0x0a], is_field));
        // mov ebx, eax; push esi; mov esi, edx; lodsd; mov ecx, eax; pop esi; mov eax, ebx
        let string = &[
            0x8b, 0xd8, 0x56, 0x8b, 0xf2, 0xad, 0x8b, 0xc8, 0x5e, 0x8b, 0xc3,
        ];
        assert_kept("a string load", is_field, &after(string, is_field));
    }
    // What is in the field of the object, which the call is by. xor ecx, ecx; cmove ecx, [eax+at]
    // or add ecx, [eax+at]; mov [ecx], ecx; mov eax, [eax+8]
    let loaded = |code: [u8; 3], at: u8| {
        let code = Bytes(vec![0x33, 0xc9, code[0], code[1], code[2], at, 0x89, 0x09].leak());
        move |_: &Cells| vec![code]
    };
    let forms = [("cmov", [0x0f, 0x44, 0x48]), ("add", [0x90, 0x03, 0x48])];
    for (name, code) in forms {
        assert_gone(name, true, &loaded(code, 8));
        assert_kept(name, true, &loaded(code, 12));
    }
    // add ecx, fs:[eax+8], which is no place of the object
    assert_kept("another segment", true, &|_| {
        vec![Bytes(&[0x64, 0x03, 0x48, 8, 0x89, 0x09])]
    });
    // mov ecx, fs:[eax+8]
    assert_kept("a load of another segment", true, &|_| {
        vec![Bytes(&[0x64, 0x8b, 0x48, 8, 0x89, 0x09])]
    });
}

/// What a register with more definitions than are kept has is a value that the code makes.
#[test]
fn a_value_of_more_definitions_than_are_kept_is_not_of_the_field() {
    // jz +4; mov ecx, [edx]; jmp to what comes after all of them, and mov [eax+8], ecx
    let of_many = |count: usize| {
        let arm = |at: usize| [0x74, 4, 0x8b, 0x0a, 0xeb, (6 * (count - at - 1)) as u8];
        let arms: Vec<u8> = (0..count).flat_map(arm).collect();
        let code = [arms, vec![0x89, 0x48, 8]].concat();
        move |_: &Cells| vec![Bytes(code.clone().leak())]
    };
    // ECX as it came is one more.
    assert_kept("as many", true, &of_many(crate::dataflow::DEFINITIONS - 1));
    assert_gone("one more", true, &of_many(crate::dataflow::DEFINITIONS));
    // The same by lea edx, [ecx]; mov [eax+8], edx, instead of the last store.
    let copied = |count: usize| {
        let code = of_many(count);
        move |cells: &Cells| {
            let mut all = code(cells);
            let Some(Bytes(first)) = all.pop() else {
                unreachable!()
            };
            let arms = &first[..first.len() - 3];
            vec![Bytes([arms, &[0x8d, 0x11, 0x89, 0x50, 8]].concat().leak())]
        }
    };
    assert_kept(
        "a copy of as many",
        true,
        &copied(crate::dataflow::DEFINITIONS - 1),
    );
    assert_gone(
        "a copy of one more",
        true,
        &copied(crate::dataflow::DEFINITIONS),
    );
}

/// A value that comes from outside is one that the code makes when a number is added to it.
#[test]
fn a_sum_with_what_comes_from_outside_is_not_of_the_field() {
    // push [edx]; pop ecx; add ecx, `number`; mov [eax+8], ecx
    let put = |number: u8| {
        let code = vec![0xff, 0x32, 0x59, 0x83, 0xc1, number, 0x89, 0x48, 8];
        let code = Bytes(code.leak());
        move |_: &Cells| vec![code]
    };
    assert_kept("as it is", true, &put(0));
    assert_taken("another one", true, 6, &put(4));
    // mov ecx, [esp+64]; add ecx, `number`; push ecx; pop edx; mov [eax+8], edx
    let argument = |number: u8| {
        let code = vec![
            0x8b, 0x4c, 0x24, 64, 0x83, 0xc1, number, 0x51, 0x5a, 0x89, 0x50, 8,
        ];
        let code = Bytes(code.leak());
        move |_: &Cells| vec![code]
    };
    assert_kept("an argument", true, &argument(0));
    assert_taken("a sum with an argument", true, 9, &argument(4));
}

/// An address that has more names than are kept may be the object, and so may one of more loads or of
/// more definitions. The last one that fits is told apart from it.
#[test]
fn an_address_past_a_limit_can_be_the_object() {
    // mov dword [ecx], 5
    let write = Bytes(&[0xc7, 0x01, 5, 0, 0, 0]);
    let after = |each: Vec<Code<'static>>| move |_: &Cells| [&each[..], &[write]].concat();
    let same = |each: &'static [u8]| move |count: usize| vec![Bytes(each); count];
    // add ecx, [edx+at], each time at another place
    let sums = |count: usize| -> Part {
        let sum = |at: usize| Bytes(vec![0x03, 0x4a, 4 * at as u8].leak());
        (0..count).map(sum).collect()
    };
    // mov ecx, [ecx+8]; inc ecx; test edx, edx and a jump over inc ecx
    type Limit<'a> = (&'a str, usize, &'a dyn Fn(usize) -> Part);
    let limits: [Limit<'_>; 4] = [
        ("loads", 3, &same(&[0x8b, 0x49, 8])),
        ("followed", 32, &same(&[0x41])),
        ("definitions", 3, &same(&[0x85, 0xd2, 0x74, 1, 0x41])),
        ("names", 7, &sums),
    ];
    for is_field in PLACES {
        for (name, last, each) in limits {
            assert_kept(name, is_field, &after(each(last)));
            assert_gone(name, is_field, &after(each(last + 1)));
        }
    }
}

/// What a loop adds to an address leaves it from where it came.
#[test]
fn an_address_that_a_loop_changes_is_as_far_as_any_from_where_it_starts() {
    // `first`; `each`; dec edx; jne to `each`; mov dword [ecx], 5
    let turns = |first: &'static [u8], each: &'static [u8]| {
        let back = 0u8.wrapping_sub(each.len() as u8 + 3);
        let last = vec![0x4a, 0x75, back, 0xc7, 0x01, 5, 0, 0, 0];
        move |_: &Cells| vec![Bytes(first), Bytes(each), Bytes(last.clone().leak())]
    };
    // mov ecx, eax
    const OBJECT: &[u8] = &[0x8b, 0xc8];
    for is_field in PLACES {
        // add ecx, 4
        let add = &[0x83, 0xc1, 4];
        assert_kept("a received one", is_field, &turns(&[], add));
        assert_gone("the object", is_field, &turns(OBJECT, add));
        // mov ecx, [ecx+4], a list whose length is not known
        assert_gone("a list", is_field, &turns(&[], &[0x8b, 0x49, 4]));
    }
    // mov ebx, ecx; mov ecx, ebx, or lea ecx, [ecx], which add nothing, after lea ecx, [eax+12]
    for each in [&[0x8b, 0xd9, 0x8b, 0xcb][..], &[0x8d, 0x09]] {
        let copies = turns(&[0x53, 0x8d, 0x48, 12], each);
        assert_kept("another field", false, &|cells| {
            [&copies(cells)[..], &[Bytes(&[0x5b])]].concat()
        });
    }
}

/// A write finds the place whatever was added to its address on the way, in any number of steps.
#[test]
fn a_write_far_from_its_register_can_be_in_the_place() {
    // `code`, which gives ecx, and mov [ecx+disp], eax
    let after = |code: &'static [u8], disp: i8| {
        let store = Bytes(vec![0x89, 0x41, disp as u8].leak());
        move |_: &Cells| vec![Bytes(code), store]
    };
    // mov ecx, eax or nothing, and what adds to it
    const COPY: &[u8] = &[0x8b, 0xc8];
    let steps: [(&str, &[u8]); 4] = [
        // add ecx, [edx]
        ("a load", &[0x03, 0x0a]),
        // add ecx, edx
        ("a register", &[0x03, 0xca]),
        // neg ecx; sub ecx, 8; neg ecx
        (
            "through a calculation",
            &[0xf7, 0xd9, 0x83, 0xe9, 8, 0xf7, 0xd9],
        ),
        // the start, add ecx, 4; dec edx; jne to the start
        ("a loop", &[0x83, 0xc1, 4, 0x4a, 0x75, 0xfa]),
    ];
    for (name, step) in steps {
        let of_the_object: &'static [u8] = [COPY, step].concat().leak();
        for is_field in PLACES {
            assert_gone(name, is_field, &after(of_the_object, -8));
            assert_kept(name, is_field, &after(step, -8));
        }
    }
    // lea ecx, [eax+12]; sub ecx, 4, which is at 8
    const TWO: &[u8] = &[0x8d, 0x48, 12, 0x83, 0xe9, 4];
    for (is_field, own) in [(false, -8), (true, 0)] {
        assert_gone("two numbers", is_field, &after(TWO, own));
        assert_kept("two numbers", is_field, &after(TWO, own + 4));
        assert_kept("two numbers", is_field, &after(TWO, own - 4));
    }
}

/// The names that come back to an operation of a loop go on to the one that it started from, past the
/// others of the loop, and an address keeps as many as it has places when one of these comes first.
#[test]
fn what_a_loop_adds_is_told_by_its_first_operation() {
    // mov ecx, eax; the start, add ecx, 4; mov dword [ecx], 5; `next`; jne to the start
    let turns = |next: &'static [u8]| {
        let back = 0u8.wrapping_sub(next.len() as u8 + 11);
        let last = vec![0x75, back];
        move |_: &Cells| {
            let each = Bytes(&[0x83, 0xc1, 4, 0xc7, 0x01, 5, 0, 0, 0]);
            vec![
                Bytes(&[0x8b, 0xc8]),
                each,
                Bytes(next),
                Bytes(last.clone().leak()),
            ]
        }
    };
    // inc ecx, or add ecx, edx
    assert_gone("a number", false, &turns(&[0x41]));
    assert_gone("another register", false, &turns(&[0x03, 0xca]));
}

/// More places from one start than the names that are kept are any place from there, and say nothing of
/// another object.
#[test]
fn many_places_from_one_start_are_of_one_object() {
    // Three numbers that may be added to ecx, two to what edx has from there, and mov dword [edx], 5
    let code = |first: &'static [u8]| {
        let adds = |reg: u8, number: u8| vec![0x85, 0xc0, 0x74, 3, 0x83, reg, number];
        let second = vec![0x8d, 0x51, 64];
        let text = [
            &adds(0xc1, 1)[..],
            &adds(0xc1, 2),
            &second,
            &adds(0xc2, 8),
            &adds(0xc2, 16),
        ];
        let text = [first, &text.concat(), &[0xc7, 0x02, 5, 0, 0, 0]].concat();
        move |_: &Cells| vec![Bytes(text.clone().leak())]
    };
    assert_kept("a received one", false, &code(&[]));
    // mov ecx, eax
    assert_gone("the object", false, &code(&[0x8b, 0xc8]));
}

/// A write in the frame on one path is not only there when another path has more addresses than are
/// followed.
#[test]
fn a_write_in_the_frame_or_past_a_limit_can_be_in_the_object() {
    // push ecx; `count` times test eax, eax; je past; inc edx. Then lea ecx, [esp]; test eax, eax;
    // je past; lea ecx, [edx], and mov dword [ecx], 5; pop ecx
    let code = |count: usize| {
        let each = [0x85, 0xc0, 0x74, 1, 0x42].repeat(count);
        let either = [0x8d, 0x0c, 0x24, 0x85, 0xc0, 0x74, 2, 0x8d, 0x0a];
        let all = [&[0x51][..], &each, &either, &[0xc7, 0x01, 5, 0, 0, 0, 0x59]].concat();
        move |_: &Cells| vec![Bytes(all.clone().leak())]
    };
    assert_kept("a few", false, &code(3));
    assert_gone("more than are followed", false, &code(4));
}

/// A write that may be of more objects than are told is certain in none.
#[test]
fn a_write_by_an_address_past_a_limit_is_not_certain() {
    // After another table in the object, `count` times test eax, eax; je past; inc edx. Then
    // mov ecx, eax; test eax, eax; je past; lea ecx, [edx], and its own table put there
    let code = |count: usize| {
        move |cells: &Cells| {
            let each = Bytes(&[0x85, 0xc0, 0x74, 1, 0x42]);
            let either = Bytes(&[0x8b, 0xc8, 0x85, 0xc0, 0x74, 2, 0x8d, 0x0a, 0xc7]);
            let own = [either, Address(0x01, cells.vmts[0])];
            [&put(cells.vmts[2])[..], &vec![each; count], &own].concat()
        }
    };
    for count in [0, 4] {
        assert_gone("either", false, &code(count));
    }
}

/// What is put in a field is not of its class when it is not followed to where it comes from.
#[test]
fn a_value_past_a_limit_is_not_known_to_be_of_the_field() {
    // mov [eax+8], ecx, after what gives ecx
    let put = |each: &'static [u8], count: usize| {
        move |_: &Cells| [&vec![Bytes(each); count][..], &[Bytes(&[0x89, 0x48, 8])]].concat()
    };
    // test edx, edx and a jump over mov ecx, [edx+4]
    const MAYBE_LOAD: &[u8] = &[0x85, 0xd2, 0x74, 3, 0x8b, 0x4a, 4];
    assert_kept("definitions", true, &put(MAYBE_LOAD, 3));
    assert_gone("definitions", true, &put(MAYBE_LOAD, 4));
    // inc ecx; dec ecx
    const BACK: &[u8] = &[0x41, 0x49];
    assert_kept("followed", true, &put(BACK, 16));
    assert_gone("followed", true, &put(BACK, 17));
}

/// The object is in `[ebp-8]`, whose value the dataflow loses by the call. `stores` are before it.
/// `put` is what the function does then by ECX, which has that value.
fn lost(stores: &[Code<'static>], put: Code<'static>) -> Part {
    // mov ecx, [ebp-8]
    lost_by(Bytes(&[0x8b, 0x4d, 0xf8]), stores, put)
}

/// The same with the load of ECX by `load`.
fn lost_by(load: Code<'static>, stores: &[Code<'static>], put: Code<'static>) -> Part {
    // push ebx; push ebp; mov ebp, esp; add esp, -32; mov ebx, eax; mov [ebp-8], edx
    let first = Bytes(&[
        0x53, 0x55, 0x8b, 0xec, 0x83, 0xc4, 0xe0, 0x8b, 0xd8, 0x89, 0x55, 0xf8,
    ]);
    // lea edx, [ebp-4]; the call; the load; the write; mov eax, ebx
    let call = [Bytes(&[0x8d, 0x55, 0xfc]), UNKNOWN_CALL];
    let store = [load, put];
    let last = Bytes(&[0x8b, 0xc3, 0x8b, 0xe5, 0x5d, 0x5b]);
    [&[first][..], stores, &call, &store, &[last]].concat()
}

/// `mov [ecx+8], ebx`, which puts the object in its own field, and `mov dword [ecx+8], 0`.
const ITSELF: Code<'static> = Bytes(&[0x89, 0x59, 8]);
const NO_OBJECT: Code<'static> = Bytes(&[0xc7, 0x41, 8, 0, 0, 0, 0]);

/// What the function put there by EBP can be there still.
#[test]
fn a_place_of_the_frame_that_was_lost_can_have_what_was_stored_there() {
    // mov [ebp-8], eax, or edx, or al, and test edx, edx; je to what comes next
    let [object, other, part] = [[0x89, 0x45], [0x89, 0x55], [0x88, 0x45]];
    let store = |[op, reg]: [u8; 2]| Bytes(vec![op, reg, 0xf8].leak());
    const NEXT: Code<'static> = Bytes(&[0x85, 0xd2, 0x74, 0]);
    let gone: [(&str, Part); 3] = [
        ("the object", vec![store(object)]),
        ("in a block before", vec![store(object), NEXT]),
        (
            "on one way",
            vec![Bytes(&[0x85, 0xd2, 0x74, 3]), store(object)],
        ),
    ];
    for (name, stores) in gone {
        assert_gone(name, true, &|_| lost(&stores, ITSELF));
        assert_kept(name, true, &|_| lost(&stores, NO_OBJECT));
    }
    let kept: [(&str, Part); 5] = [
        ("another", vec![]),
        ("another after it", vec![store(object), store(other)]),
        ("in the next block", vec![store(object), NEXT, store(other)]),
        ("both before", vec![store(object), store(other), NEXT]),
        ("a part of it", vec![store(part)]),
    ];
    for (name, stores) in kept {
        assert_kept(name, true, &|_| lost(&stores, ITSELF));
    }
    // mov ecx, [edx+4]; mov [ebp-8], ecx. With more of them than are followed it can be anything.
    let others = |count: usize| {
        let load = Bytes(&[0x8b, 0x4a, 4]);
        [load, store([0x89, 0x4d]), NEXT].repeat(count)
    };
    assert_kept("followed", true, &|_| lost(&others(31), ITSELF));
    assert_gone("followed", true, &|_| lost(&others(32), ITSELF));
}

/// What a pointer to the frame reads is what the frame has there.
#[test]
fn a_load_by_a_pointer_to_the_frame_can_give_the_object() {
    for is_field in PLACES {
        // push eax or push edx; mov ecx, esp; mov ecx, [ecx]; mov [ecx+at], eax; pop ecx
        let by = |push: u8| {
            let at = if is_field { 8 } else { 0 };
            let code = [push, 0x8b, 0xcc, 0x8b, 0x09, 0x89, 0x41, at, 0x59];
            move |_: &Cells| vec![Bytes(code.to_vec().leak())]
        };
        assert_gone("the object", is_field, &by(0x50));
        assert_kept("another", is_field, &by(0x52));
    }
    // lea ecx, [ebp-8]; mov ecx, [ecx], after the call that loses it, and mov [ebp-8], eax before
    let load = Bytes(&[0x8d, 0x4d, 0xf8, 0x8b, 0x09]);
    let object = [Bytes(&[0x89, 0x45, 0xf8]), Bytes(&[0x85, 0xd2, 0x74, 0])];
    assert_gone("lost", true, &|_| lost_by(load, &object, ITSELF));
    assert_kept("lost", true, &|_| lost_by(load, &object, NO_OBJECT));
    assert_kept("another lost", true, &|_| lost_by(load, &[], ITSELF));
}

/// After a call that may leave ESP anywhere, a `pop` and a load by ESP can have all that was pushed.
#[test]
fn what_was_pushed_before_a_call_can_be_taken_after_it() {
    // push eax, push edx, or push dword [ebp-8], and test edx, edx; je to what comes next
    const OBJECT: Code<'static> = Bytes(&[0x50]);
    const OTHER: Code<'static> = Bytes(&[0x52]);
    const LOADED: Code<'static> = Bytes(&[0xff, 0x75, 0xf8]);
    const NEXT: Code<'static> = Bytes(&[0x85, 0xd2, 0x74, 0]);
    // mov [ebp-8], eax, and mov [esp], eax
    const STORED: Code<'static> = Bytes(&[0x89, 0x45, 0xf8]);
    const OVER: Code<'static> = Bytes(&[0x89, 0x04, 0x24]);
    // pop ecx, mov ecx, [esp] and mov ecx, [esp+4]
    for take in [&[0x59][..], &[0x8b, 0x0c, 0x24], &[0x8b, 0x4c, 0x24, 4]] {
        for (name, stores) in [
            ("the object", &[OBJECT][..]),
            ("in a block before", &[OBJECT, NEXT]),
            ("below another", &[OBJECT, OTHER]),
            ("from the frame", &[STORED, LOADED]),
            ("stored", &[OTHER, OVER]),
        ] {
            assert_gone(name, true, &|_| lost_by(Bytes(take), stores, ITSELF));
            assert_kept(name, true, &|_| lost_by(Bytes(take), stores, NO_OBJECT));
        }
        for (name, stores) in [
            ("another", &[OTHER][..]),
            ("another from the frame", &[LOADED]),
            ("the object in a variable", &[STORED, OTHER]),
        ] {
            assert_kept(name, true, &|_| lost_by(Bytes(take), stores, ITSELF));
        }
        // With more of them than are followed it can be anything. The function pushes two more.
        let others = |count: usize| vec![OTHER; count];
        assert_kept("followed", true, &|_| {
            lost_by(Bytes(take), &others(29), ITSELF)
        });
        assert_gone("followed", true, &|_| {
            lost_by(Bytes(take), &others(30), ITSELF)
        });
    }
}

/// A `pop` takes what the last `push` put at its place when the states do not say what that is.
#[test]
fn a_pop_takes_what_was_pushed_at_its_place() {
    // lea ecx, [eax+edx*4], or from edx; push ecx, and pop ecx; mov [ecx+8], eax
    const OBJECT: Code<'static> = Bytes(&[0x8d, 0x0c, 0x90, 0x51]);
    const OTHER: Code<'static> = Bytes(&[0x8d, 0x0c, 0x92, 0x51]);
    const POP: Code<'static> = Bytes(&[0x59]);
    const TAKE: Code<'static> = Bytes(&[0x59, 0x89, 0x41, 8]);
    const NEXT: Code<'static> = Bytes(&[0x85, 0xd2, 0x74, 0]);
    for (name, code) in [
        ("the object", &[OBJECT][..]),
        ("in a block before", &[OBJECT, NEXT]),
        ("after another", &[OTHER, POP, OBJECT]),
        ("below another", &[OBJECT, OTHER, POP]),
        ("below another in blocks", &[OBJECT, NEXT, OTHER, NEXT, POP]),
    ] {
        assert_gone(name, true, &|_| [code, &[TAKE]].concat());
    }
    for (name, code) in [
        ("another", &[OTHER][..]),
        ("after the object", &[OBJECT, POP, OTHER]),
        ("above the object", &[OBJECT, OTHER]),
        ("above the object in blocks", &[OBJECT, NEXT, OTHER, NEXT]),
        ("after the object in a block", &[OBJECT, POP, OTHER, NEXT]),
        // push 5; pop dword [edx+16]
        (
            "past another `pop`",
            &[OBJECT, POP, OTHER, Bytes(&[0x6a, 5, 0x8f, 0x42, 16])],
        ),
        // mov ecx, esp; mov esp, edx; mov esp, ecx
        (
            "after another stack",
            &[
                OBJECT,
                POP,
                OTHER,
                Bytes(&[0x8b, 0xcc, 0x8b, 0xe2, 0x8b, 0xe1]),
            ],
        ),
    ] {
        assert_kept(name, true, &|_| [code, &[TAKE]].concat());
    }
    // The same after a routine that removes no argument, which has a place of its own for its return.
    for (pushed, is_object) in [([OTHER, POP, OBJECT], true), ([OBJECT, POP, OTHER], false)] {
        let made = super::changed::made(&|_| {
            // pop ecx; mov [ecx], ecx
            let take = Bytes(&[0x59, 0x89, 0x09]);
            let after = vec![take, BACK, TABLE, BY_EDX, super::changed::POP];
            [[&[SAVE][..], &pushed].concat(), vec![RET], after]
        });
        match is_object {
            true => assert_untyped("past a routine", &made),
            false => super::changed::assert_kept("past a routine", &[0, 1], &made),
        }
    }
}

/// A variable is found when EBP comes back from another register.
#[test]
fn a_frame_that_comes_back_has_its_variables() {
    // mov [ebp-8], eax or edx; mov ecx, ebp; mov ebp, edx; mov ebp, ecx
    let back = |reg: u8| Bytes(vec![0x89, reg, 0xf8, 0x8b, 0xcd, 0x8b, 0xea, 0x8b, 0xe9].leak());
    let load = Bytes(&[0x8b, 0x4d, 0xf8]);
    assert_gone("the object", true, &|_| {
        lost_by(load, &[back(0x45)], ITSELF)
    });
    assert_kept("another", true, &|_| lost_by(load, &[back(0x55)], ITSELF));
    // mov [ebp-8], eax; mov ecx, ebp; lea ebp, [edx+edx*4]; mov [ebp-8], edx; mov ebp, ecx
    let apart = Bytes(&[
        0x89, 0x45, 0xf8, 0x8b, 0xcd, 0x8d, 0x6c, 0x92, 0, 0x89, 0x55, 0xf8, 0x8b, 0xe9,
    ]);
    // test edx, edx; je next, for the load to be in another block
    let next = Bytes(&[0x85, 0xd2, 0x74, 0]);
    for after in [&[apart][..], &[apart, next]] {
        assert_gone("over another place", true, &|_| {
            lost_by(load, after, ITSELF)
        });
    }
    // mov ecx, ebp; mov ebp, edx; mov ebp, ecx; mov [ebp-8], eax
    let then = Bytes(&[0x8b, 0xcd, 0x8b, 0xea, 0x8b, 0xe9, 0x89, 0x45, 0xf8]);
    assert_gone("once it is back", true, &|_| {
        lost_by(load, &[then, next], ITSELF)
    });
}

/// A `push` makes room for a variable that the function stores by EBP, and says nothing of what it
/// has.
#[test]
fn a_push_that_makes_room_is_not_what_the_variable_has() {
    // push eax; test edx, edx; je to what comes next, at [ebp-36]
    let room = [Bytes(&[0x50]), Bytes(&[0x85, 0xd2, 0x74, 0])];
    // mov [ebp-36], edx, and mov ecx, [ebp-36]
    let stored = Bytes(&[0x89, 0x55, 0xdc]);
    let load = Bytes(&[0x8b, 0x4d, 0xdc]);
    assert_gone("pushed", true, &|_| lost_by(load, &room, ITSELF));
    let both = [&room[..], &[stored, room[1]]].concat();
    assert_kept("stored", true, &|_| lost_by(load, &both, ITSELF));
    // In one block the last one of the two is there.
    let last = [stored, Bytes(&[0x83, 0xc4, 4]), room[0]];
    let last = [&[room[0]][..], &last].concat();
    assert_gone("pushed last", true, &|_| lost_by(load, &last, ITSELF));
    assert_kept("stored last", true, &|_| {
        lost_by(load, &[room[0], stored], ITSELF)
    });
}

/// What a routine writes by an argument is in what was pushed for it, also when the states do not
/// say what that is.
#[test]
fn an_argument_that_is_not_known_can_be_the_object() {
    for (from, is_object) in [(0xc3, true), (0xc1, false)] {
        let made = super::changed::made(&|cells| {
            // mov eax, ebx or mov eax, ecx; not eax; not eax; push eax
            let object = Bytes(vec![0x8b, from, 0xf7, 0xd0, 0xf7, 0xd0, 0x50].leak());
            // mov eax, [esp+4]; mov dword [eax], address; ret 4
            let argument = Bytes(&[0x8b, 0x44, 0x24, 4, 0xc7]);
            let routine = vec![argument, Address(0, cells.vmts[2]), Bytes(&[0xc2, 4, 0])];
            [vec![SAVE, object], routine, vec![BACK, TABLE, BY_EDX, POP]]
        });
        match is_object {
            true => assert_untyped("the object", &made),
            false => super::changed::assert_kept("another", &[0, 1], &made),
        }
    }
}

/// What a routine writes by an argument that was lost is not certain to be in what was pushed for it.
#[test]
fn a_write_by_an_argument_that_was_lost_is_not_certain() {
    for is_first in [false, true] {
        let made = super::changed::made(&|cells| {
            // push ebp; mov ebp, esp; add esp, -32, and mov dword [eax], the table of another class
            let first = [SAVE, Bytes(&[0x55, 0x8b, 0xec, 0x83, 0xc4, 0xe0])];
            let other = [Bytes(&[0xc7]), Address(0, cells.vmts[2])];
            // push eax; lea edx, [ebp-4]; the call; lea esp, [ebp-36]
            let object = Bytes(&[0x50, 0x8d, 0x55, 0xfc]);
            let lost = [object, UNKNOWN_CALL, Bytes(&[0x8d, 0x65, 0xdc])];
            let other = if is_first { &other[..] } else { &[] };
            // mov eax, [esp+4]; mov dword [eax], the table of its class; ret 4
            let argument = Bytes(&[0x8b, 0x44, 0x24, 4, 0xc7]);
            let routine = vec![argument, Address(0, cells.vmts[0]), Bytes(&[0xc2, 4, 0])];
            // mov esp, ebp; pop ebp
            let after = vec![Bytes(&[0x8b, 0xe5, 0x5d]), BACK, TABLE, BY_EDX, POP];
            [[&first[..], other, &lost].concat(), routine, after]
        });
        match is_first {
            true => assert_untyped("after another table", &made),
            false => super::changed::assert_kept("alone", &[0, 1], &made),
        }
    }
}

/// What is added at ESP to what a `push` put there is as far from it for who takes it by a `pop`.
#[test]
fn a_sum_in_the_stack_is_as_far_from_what_was_pushed() {
    // push eax or push edx; `add`; pop ecx; mov [ecx+at], eax
    let by = |push: u8, add: &'static [u8], at: u8| {
        let code = [&[push][..], add, &[0x59, 0x89, 0x41, at]].concat();
        move |_: &Cells| vec![Bytes(code.clone().leak())]
    };
    // add dword [esp], 8; sub dword [esp], 4, also with mov ecx, edx between them; add [esp], edx
    const FOUR: &[u8] = &[0x83, 0x04, 0x24, 8, 0x83, 0x2c, 0x24, 4];
    const APART: &[u8] = &[0x83, 0x04, 0x24, 8, 0x8b, 0xca, 0x83, 0x2c, 0x24, 4];
    const ANY: &[u8] = &[0x01, 0x14, 0x24];
    for (is_field, there) in [(false, 0xfc), (true, 4)] {
        for add in [FOUR, APART] {
            assert_gone("there", is_field, &by(0x50, add, there));
            assert_kept("past it", is_field, &by(0x50, add, there.wrapping_add(8)));
            assert_kept("another", is_field, &by(0x52, add, there));
        }
        // add dword [edx], 8, which is no sum of what was pushed
        let apart = &[0x83, 0x02, 8];
        let at = if is_field { 8 } else { 0 };
        assert_gone("a sum out of the stack", is_field, &by(0x50, apart, at));
        assert_kept(
            "past a sum out of the stack",
            is_field,
            &by(0x50, apart, at + 24),
        );
        // push edx; add dword [esp], 8, and mov [esp], eax, or pop ebx over an eax that was pushed
        let written = &[0x83, 0x04, 0x24, 8, 0x89, 0x04, 0x24];
        assert_gone("written after the sum", is_field, &by(0x52, written, at));
        let below = &[0x52, 0x83, 0x04, 0x24, 8, 0x5b];
        assert_gone("below the sum", is_field, &by(0x50, below, at));
        assert_gone("any", is_field, &by(0x50, ANY, 64));
        assert_kept("another any", is_field, &by(0x52, ANY, 64));
        // push edx; add dword [esp], 8; pop ecx, over an eax that was pushed before
        let over = &[0x52, 0x83, 0x04, 0x24, 8, 0x59];
        assert_kept("another one above", is_field, &by(0x50, over, there));
    }
}

/// What a loop puts there after the load is there in the next turn.
#[test]
fn a_loop_can_have_what_it_stores_after_the_load() {
    let turns = |store: &'static [u8]| {
        // push ebx; push esi; push ebp; mov ebp, esp; add esp, -32; mov ebx, eax; mov esi, edx;
        // mov [ebp-8], edx
        let first = Bytes(&[
            0x53, 0x56, 0x55, 0x8b, 0xec, 0x83, 0xc4, 0xe0, 0x8b, 0xd8, 0x8b, 0xf2, 0x89, 0x55,
            0xf8,
        ]);
        let call = [Bytes(&[0x8d, 0x55, 0xfc]), UNKNOWN_CALL];
        let put = [Bytes(&[0x8b, 0x4d, 0xf8]), ITSELF];
        let back = (size(&call) + size(&put) + 3 + 3) as u8;
        // dec esi; jne to the lea
        let again = Bytes(vec![0x4e, 0x75, back.wrapping_neg()].leak());
        // mov eax, ebx; mov esp, ebp; pop ebp; pop esi; pop ebx
        let last = Bytes(&[0x8b, 0xc3, 0x8b, 0xe5, 0x5d, 0x5e, 0x5b]);
        [&[first][..], &call, &put, &[Bytes(store), again, last]].concat()
    };
    // mov [ebp-8], ebx, or esi
    assert_gone("the object", true, &|_| turns(&[0x89, 0x5d, 0xf8]));
    assert_kept("another", true, &|_| turns(&[0x89, 0x75, 0xf8]));
}

/// What comes after the write does not bring the answer back, but a certain write there does.
#[test]
fn a_certain_write_on_every_path_brings_the_answer_back() {
    let put = |cells: &Cells, class: usize| put(cells.vmts[class]);
    assert_kept("its own after another", false, &|cells| {
        [put(cells, 2), put(cells, 0)].concat()
    });
    assert_taken("its own on one path", false, 0, &|cells| {
        [&put(cells, 2)[..], &[MAYBE], &put(cells, 0)].concat()
    });
    assert_gone("another after its own", false, &|cells| {
        [put(cells, 0), put(cells, 2)].concat()
    });
    // push ebx; mov ebx, eax; call [ecx]; mov eax, ebx; pop ebx
    let first = Bytes(&[0x53, 0x8b, 0xd8]);
    let call = [first, UNKNOWN_CALL, Bytes(&[0x8b, 0xc3, 0x5b])];
    assert_taken("a call after it", false, 0, &|cells| {
        [&put(cells, 2)[..], &call].concat()
    });
    // mov [eax+8], eax; mov [eax+8], ecx
    assert_kept("a received one in the field", true, &|_| {
        vec![Bytes(&[0x89, 0x40, 8, 0x89, 0x48, 8])]
    });
}

/// A write is certain by the value of its register, or by a name of the object that does not go
/// through memory.
#[test]
fn what_makes_a_write_certain() {
    let put = |reg: u8, table: u32| [Bytes(&[0xc7]), Address(reg, table)];
    // mov ecx, [eax+8]; mov [ecx], another; mov [ecx], its own; test edx, edx; je to the next
    // one; mov eax, ecx
    assert_kept_as(2, "one value in two blocks", &|cells| {
        let last = Bytes(&[0x85, 0xd2, 0x74, 0, 0x8b, 0xc1]);
        let puts = [put(1, cells.vmts[0]), put(1, cells.vmts[2])].concat();
        [&[Bytes(&[0x8b, 0x48, 8])][..], &puts, &[last]].concat()
    });
    // mov ecx, eax; mov eax, [ecx+8]; test edx, edx; je over mov eax, [ecx+8]; and the two
    assert_kept_as(2, "the same values in a block", &|cells| {
        let first = Bytes(&[
            0x8b, 0xc8, 0x8b, 0x41, 8, 0x85, 0xd2, 0x74, 3, 0x8b, 0x41, 8,
        ]);
        let puts = [put(0, cells.vmts[0]), put(0, cells.vmts[2])].concat();
        [&[first][..], &puts].concat()
    });
    // push ebx; mov ecx, [eax+8]; mov [eax+8], edx; mov ebx, [eax+8]; mov [ebx], another;
    // mov [ecx], its own; pop ebx. The field has another object by then.
    assert_taken("what the field had", true, 10, &|cells| {
        let first = Bytes(&[0x53, 0x8b, 0x48, 8, 0x89, 0x50, 8, 0x8b, 0x58, 8]);
        let puts = [put(3, cells.vmts[0]), put(1, cells.vmts[2])].concat();
        [&[first][..], &puts, &[Bytes(&[0x5b])]].concat()
    });
    // mov [eax], another; push ebx; mov ebx, eax; mov ecx, its own; cmpxchg [ebx], ecx; mov eax,
    // ebx; pop ebx
    assert_taken("one that may not happen", false, 0, &|cells| {
        let change = [
            Bytes(&[0x53, 0x8b, 0xd8]),
            Address(0xb9, cells.vmts[0]),
            Bytes(&[0x0f, 0xb1, 0x0b, 0x8b, 0xc3, 0x5b]),
        ];
        [&put(0, cells.vmts[2])[..], &change].concat()
    });
    // push ebx; mov ebx, eax; test edx, edx; je over mov dword [ebx], another; call [ecx]; mov
    // dword [ebx], its own; mov eax, ebx; pop ebx
    assert_kept("one after a call", false, &|cells| {
        let first = Bytes(&[0x53, 0x8b, 0xd8, 0x85, 0xd2, 0x74, 6]);
        let puts = [put(3, cells.vmts[2]), put(3, cells.vmts[0])];
        let last = Bytes(&[0x8b, 0xc3, 0x5b]);
        [&[first][..], &puts[0], &[UNKNOWN_CALL], &puts[1], &[last]].concat()
    });
}

/// A register that gets another object in each turn of a loop has the one of the last turn.
#[test]
fn a_write_to_the_object_of_another_turn_counts_by_how_it_was_named() {
    // push ebx; push esi; mov esi, eax; the start of a turn, mov ebx, [esi+8]; test edx, edx;
    // je out; mov ecx, [esi+8]; mov [ecx], another; mov [ebx], its own; jmp to the start; out,
    // mov eax, ebx; pop esi; pop ebx
    assert_taken("by what the field had", false, 14, &|cells| {
        let first = Bytes(&[
            0x53, 0x56, 0x8b, 0xf0, 0x8b, 0x5e, 8, 0x85, 0xd2, 0x74, 17, 0x8b, 0x4e, 8, 0xc7,
        ]);
        let puts = [Address(1, cells.vmts[0]), Bytes(&[0xc7])];
        let last = [Address(3, cells.vmts[2]), Bytes(&[0xeb, 0xe8])];
        let out = Bytes(&[0x8b, 0xc3, 0x5e, 0x5b]);
        [&[first][..], &puts, &last, &[out]].concat()
    });
}

/// A new object of each turn of a loop is not the one of the turn before.
#[test]
fn what_is_written_before_the_object_is_made_is_in_another_one() {
    let turns = |is_before: bool| {
        let made = shapes(Kind::default(), |cells| {
            let new = [
                Bytes(&[0xb2, 1]),
                Address(0xa1, cells.square),
                Call(cells.create),
            ];
            let put = [Bytes(&[0xc7]), Address(0, cells.vmts[2])];
            // push ebx; mov ebx, edx; the start of a turn, the new one; dec ebx; je out; the
            // write; jmp to the start; out, pop ebx. Or the write before the dec.
            let first = Bytes(&[0x53, 0x8b, 0xda]);
            let back = 0u8.wrapping_sub(size(&new) as u8 + 3 + 6 + 2);
            let (out, again) = (Bytes(&[0x4b, 0x74, 8]), Bytes(vec![0xeb, back].leak()));
            let ways = match is_before {
                true => vec![out, put[0], put[1], again],
                false => vec![out, Bytes(&[0x90; 6]), again, put[0], put[1]],
            };
            let last = [TABLE, BY_EDX, Bytes(&[0x5b]), RET];
            [&[first][..], &new, &ways, &last].concat()
        });
        made.answer(&VcallOptions::default()).level
    };
    assert_eq!([true, false].map(turns), ["conditional", "candidate"]);
}

/// Of two objects that the one of the call can be, a write to the one that was made again since is
/// left behind, and the other one goes on.
#[test]
fn an_object_made_again_leaves_only_its_own_writes_behind() {
    let turns = |base: u8| {
        let made = shapes(Kind::default(), |cells| {
            let new = [
                Bytes(&[0xb2, 1]),
                Address(0xa1, cells.square),
                Call(cells.create),
            ];
            // push ebx; push esi; mov ebx, edx; the start of a turn, a new one; mov esi, eax;
            // test ebx, ebx; je over another new one; dec ebx; je out; the write, by `base`; jmp to
            // the start; out
            let first = Bytes(&[0x53, 0x56, 0x8b, 0xda]);
            let skip = Bytes(vec![0x8b, 0xf0, 0x85, 0xdb, 0x74, size(&new) as u8].leak());
            let put = [Bytes(&[0xc7]), Address(base, cells.vmts[2])];
            let back = 0u8.wrapping_sub(2 * size(&new) as u8 + 6 + 3 + 6 + 2);
            let again = Bytes(vec![0xeb, back].leak());
            let out = Bytes(&[0x4b, 0x74, 8]);
            // pop esi; pop ebx
            let last = [TABLE, BY_EDX, Bytes(&[0x5e, 0x5b]), RET];
            [
                &[first][..],
                &new,
                &[skip],
                &new,
                &[out],
                &put,
                &[again],
                &last,
            ]
            .concat()
        });
        made.answer(&VcallOptions::default()).level
    };
    // By esi, the first one, and by eax, either of them.
    assert_eq!([6, 0].map(turns), ["conditional", "candidate"]);
}

/// A routine that leaves a part of the field, or the field as a part of something wider, puts no object
/// there.
#[test]
fn a_part_of_what_a_routine_leaves_is_no_object() {
    let made = |routine: &'static [u8]| {
        super::changed::made(&|_| {
            // push ebx; mov ebx, eax; the call; mov eax, ebx; mov eax, [eax+8]; the other call
            let last = vec![Bytes(&[0x8b, 0xc3]), FIELD, TABLE, BY_EDX, Bytes(&[0x5b])];
            [vec![Bytes(&[0x53, 0x8b, 0xd8])], vec![Bytes(routine)], last]
        })
    };
    let level = |routine| made(routine).answer(&VcallOptions::default()).level;
    // fistp qword [eax+4], or mov byte [eax+9], 5; ret
    assert_eq!(level(&[0xdf, 0x78, 4, 0xc3]), "candidate");
    assert_eq!(level(&[0xc6, 0x40, 9, 5, 0xc3]), "candidate");
}

/// What the body of a routine shows that it gives back in EAX is what the function has there.
#[test]
fn what_a_routine_gives_back_is_followed_through_it() {
    // An address in no section, where a routine puts a table.
    const NOWHERE: u32 = 0x0070_0000;
    // jmp past the table of an object that the file has, and push ebx; mov ebx, eax
    let first = |table: u32| [Bytes(&[0xeb, 5]), Address(0, table), SAVE];
    let object = |cells: &Cells| cells.start + 3;
    let last = [BACK, FIELD, TABLE, BY_EDX, POP];
    // mov [ebx+8], eax, and push eax; xor eax, eax; pop ecx; mov [ebx+8], ecx
    let straight = Bytes(&[0x89, 0x43, 8]);
    let by_stack = Bytes(&[0x50, 0x33, 0xc0, 0x59, 0x89, 0x4b, 8]);
    // push 0; mov [esp], eax; mov ecx, [esp]; pop edx; mov [ebx+8], ecx
    let by_variable = Bytes(&[
        0x6a, 0, 0x89, 0x04, 0x24, 0x8b, 0x0c, 0x24, 0x5a, 0x89, 0x4b, 8,
    ]);
    // push eax; test edx, edx; je past mov [esp], esi; mov ecx, [esp]; pop edx; mov [ebx+8], ecx
    let by_two_paths = Bytes(&[
        0x50, 0x85, 0xd2, 0x74, 3, 0x89, 0x34, 0x24, 0x8b, 0x0c, 0x24, 0x5a, 0x89, 0x4b, 8,
    ]);
    type Way<'a> = (&'a str, &'a dyn Fn(u32, u32) -> [Part; 2]);
    // What comes before the call and the routine, by the table of the object and its address.
    // test edx, edx; je past mov eax, address
    let maybe = Bytes(&[0x85, 0xd2, 0x74, 5]);
    let put_there = |table: u32| {
        let address = Bytes(NOWHERE.to_le_bytes().to_vec().leak());
        let table = Bytes(table.to_le_bytes().to_vec().leak());
        [Bytes(&[0xc7, 0x05]), address, table]
    };
    let ways: [Way<'_>; 5] = [
        ("a number", &|_, at| [vec![], vec![Address(0xb8, at)]]),
        ("what it received", &|_, at| {
            [vec![Address(0xb8, at)], vec![]]
        }),
        // mov eax, ecx
        ("one of the two", &|_, at| {
            [vec![Bytes(&[0x8b, 0xc1])], vec![maybe, Address(0xb8, at)]]
        }),
        ("an object", &|table, _| {
            let put = put_there(table);
            [vec![], [&put[..], &[Address(0xb8, NOWHERE)]].concat()]
        }),
        // mov eax, ecx; test edx, edx; je past the write, the address and its own return
        ("an object or what it received", &|table, _| {
            let maybe = Bytes(&[0x85, 0xd2, 0x74, 16]);
            let put = put_there(table);
            let routine = [&[maybe][..], &put, &[Address(0xb8, NOWHERE), RET]].concat();
            [vec![Bytes(&[0x8b, 0xc1])], routine]
        }),
    ];
    for (name, way) in ways {
        for store in [straight, by_stack, by_variable, by_two_paths] {
            let put = |class: usize| {
                super::changed::made(&|cells| {
                    let table = cells.vmts[class];
                    let [before, routine] = way(table, object(cells));
                    [
                        [&first(table)[..], &before].concat(),
                        with_return(&routine),
                        [&[store][..], &last].concat(),
                    ]
                })
            };
            super::changed::assert_kept(name, &[2], &put(2));
            assert_untyped(name, &put(0));
        }
    }
    // push 0; mov [esp], eax; mov ecx, [esp]; add ecx, 4; pop edx; mov [ebx+8], ecx, by an address
    // that the routine gives back as it came
    let past = Bytes(&[
        0x6a, 0, 0x89, 0x04, 0x24, 0x8b, 0x0c, 0x24, 0x83, 0xc1, 4, 0x5a, 0x89, 0x4b, 8,
    ]);
    let put = |class: usize| {
        super::changed::made(&|cells| {
            let before = [Address(0xb8, object(cells).wrapping_sub(4))];
            [
                [&first(cells.vmts[class])[..], &before].concat(),
                vec![RET],
                [&[past][..], &last].concat(),
            ]
        })
    };
    super::changed::assert_kept("past what it received", &[2], &put(2));
    assert_untyped("past what it received", &put(0));
    // As `by_two_paths`, with the object of the function on one path, mov [esp], ebx
    let itself_on_one = Bytes(&[
        0x50, 0x85, 0xd2, 0x74, 3, 0x89, 0x1c, 0x24, 0x8b, 0x0c, 0x24, 0x5a, 0x89, 0x4b, 8,
    ]);
    let by_number = super::changed::made(&|cells| {
        let routine = vec![Address(0xb8, object(cells)), RET];
        let after = [&[itself_on_one][..], &last].concat();
        [first(cells.vmts[2]).to_vec(), routine, after]
    });
    assert_untyped("its own object on one path", &by_number);
    // The object of the file, or one of the class of the field that the routine puts there.
    let either = |class: usize| {
        super::changed::made(&|cells| {
            let put = put_there(cells.vmts[2]);
            let routine = [
                &[Bytes(&[0x85, 0xd2, 0x74, 16])][..],
                &put,
                &[Address(0xb8, NOWHERE), RET],
            ];
            let before = [
                &first(cells.vmts[class])[..],
                &[Address(0xb8, object(cells))],
            ]
            .concat();
            let after = [&[straight][..], &last].concat();
            [before, with_return(&routine.concat()), after]
        })
    };
    super::changed::assert_kept("either of two", &[2], &either(2));
    assert_untyped("either of two", &either(0));
    // The object of the function put in its own field, as it is or 4 bytes past what is.
    let itself = |routine: &'static [u8], store: &'static [u8]| {
        super::changed::made(&|_| {
            let after = [&[Bytes(store)][..], &last].concat();
            [vec![SAVE], vec![Bytes(routine)], after]
        })
    };
    assert_untyped("its own object", &itself(&[0xc3], &[0x89, 0x43, 8]));
    // mov eax, [edx]; ret, which is not told, and add eax, 4, which makes another value of it
    let loads = &[0x8b, 0x02, 0xc3];
    super::changed::assert_kept("a load", &[2], &itself(loads, &[0x89, 0x43, 8]));
    let sum = &[0x83, 0xc0, 4, 0x89, 0x43, 8];
    assert_untyped("a sum with a load", &itself(loads, sum));
}

/// A write by what a routine gives back is in the object that it received or in one of the file.
#[test]
fn a_write_by_what_a_routine_gives_back_counts_by_its_body() {
    // push ebx; mov ebx, eax; the call; mov dword [eax], address; mov eax, ebx
    let made = |before: &'static [u8], routine: &'static [u8], class: usize| {
        super::changed::made(&|cells| {
            let after = [&put(cells.vmts[class])[..], &[BACK, TABLE, BY_EDX, POP]].concat();
            [
                vec![SAVE, Bytes(before)],
                with_return(&[Bytes(routine)]),
                after,
            ]
        })
    };
    let kept = |name, made| super::changed::assert_kept(name, &[0, 1], &made);
    assert_untyped("the object", &made(&[], &[], 2));
    kept("the object", made(&[], &[], 0));
    // mov eax, ecx
    let other = &[0x8b, 0xc1];
    kept("another one", made(other, &[], 2));
    // mov eax, [edx]
    kept("a load", made(&[], &[0x8b, 0x02], 2));
    // test edx, edx; je past; mov eax, 0x700000
    let either = &[0x85, 0xd2, 0x74, 5, 0xb8, 0, 0, 0x70, 0];
    assert_untyped("the object or a number", &made(&[], either, 2));
    // mov dword [0x700000], 0x401000; mov eax, 0x700000, whose address is not told
    let object = &[
        0xc7, 0x05, 0, 0, 0x70, 0, 0, 0x10, 0x40, 0, 0xb8, 0, 0, 0x70, 0,
    ];
    assert_untyped("one of the file", &made(other, object, 2));
    // The address of an object whose table is right, in the place of the table, by mov [ebx], eax
    let as_table = super::changed::made(&|cells| {
        let table = Bytes(cells.vmts[0].to_le_bytes().to_vec().leak());
        let object = [
            Bytes(&[0xc7, 0x05, 0, 0, 0x70, 0]),
            table,
            Bytes(&[0xb8, 0, 0, 0x70, 0]),
        ];
        let after = [Bytes(&[0x89, 0x03]), BACK, TABLE, BY_EDX, POP];
        [vec![SAVE], with_return(&object), after.to_vec()]
    });
    assert_untyped("an object for a table", &as_table);
}

/// A constructor that was read and does not give back its object puts none in a field.
#[test]
fn what_a_refused_constructor_gives_back_is_not_of_the_field() {
    // mov dl, 1; what gives the class; the call; mov [ebx+8], eax
    let made = |create: Option<&'static [u8]>, class: &dyn Fn(&Cells) -> Code<'static>| {
        let kind = Kind {
            create,
            ..Kind::default()
        };
        shapes(kind, |cells| {
            let new = [SAVE, class(cells), Bytes(&[0xb2, 1]), Call(cells.create)];
            let last = [
                Bytes(&[0x89, 0x43, 8]),
                BACK,
                FIELD,
                TABLE,
                BY_EDX,
                POP,
                RET,
            ];
            [&new[..], &last].concat()
        })
    };
    let known = |cells: &Cells| Address(0xa1, cells.other);
    let kept = |name, made| super::changed::assert_kept(name, &[2], &made);
    kept("one of the compiler", made(None, &known));
    // mov eax, [eax]; ret
    let loads = Some(&[0x8b, 0x00, 0xc3][..]);
    assert_untyped("a load", &made(loads, &known));
    // Nothing says what the object would be.
    kept(
        "of a class that is not known",
        made(loads, &|_| UNKNOWN_CALL),
    );
}

/// What the function takes from the place and puts back is what the place had.
#[test]
fn a_value_put_back_is_the_one_from_before() {
    // mov ecx, [ecx]; mov [eax], ecx
    assert_taken("of another object", false, 2, &|_| {
        vec![Bytes(&[0x8b, 0x09, 0x89, 0x08])]
    });
    // The maybe, mov [eax], another; push ebx; push esi; mov ebx, eax; mov esi, [eax]; call [ecx];
    // mov [ebx], esi; mov eax, ebx; pop esi; pop ebx
    assert_gone("kept over a call", false, &|cells| {
        let first = Bytes(&[0x53, 0x56, 0x8b, 0xd8, 0x8b, 0x30]);
        let last = Bytes(&[0x89, 0x33, 0x8b, 0xc3, 0x5e, 0x5b]);
        let put = [&[MAYBE][..], &put(cells.vmts[2])].concat();
        [&put[..], &[first, UNKNOWN_CALL, last]].concat()
    });
    // mov ecx, address - 4; add ecx, 4; mov [eax], ecx
    let sum = |address: u32| {
        let last = Bytes(&[0x83, 0xc1, 4, 0x89, 0x08]);
        vec![Address(0xb9, address.wrapping_sub(4)), last]
    };
    assert_kept("its own by a sum", false, &|cells| sum(cells.vmts[0]));
    assert_gone("another by a sum", false, &|cells| sum(cells.vmts[2]));
    // lea ecx, [edx+4]; push ecx; pop ecx; mov [eax+8], ecx
    assert_gone("a part of what was received", true, &|_| {
        vec![Bytes(&[0x8d, 0x4a, 4, 0x51, 0x59, 0x89, 0x48, 8])]
    });
    // push edx; pop ecx; mov [eax+8], ecx
    assert_kept("what was received", true, &|_| {
        vec![Bytes(&[0x52, 0x59, 0x89, 0x48, 8])]
    });
}

/// A push is a write in the object where ESP has its address.
#[test]
fn a_push_on_one_path_can_be_in_the_object() {
    // test edx, edx; je over mov ecx, esp; lea esp, [eax+4]; push address; mov esp, ecx
    let push = |cells: &Cells, class: usize| {
        let first = Bytes(&[0x85, 0xd2, 0x74, 12, 0x8b, 0xcc, 0x8d, 0x60, 4]);
        vec![
            first,
            Address(0x68, cells.vmts[class]),
            Bytes(&[0x8b, 0xe1]),
        ]
    };
    assert_taken("another", false, 9, &|cells| push(cells, 2));
    assert_kept("its own", false, &|cells| push(cells, 0));
}

/// `cmp dword [eax], address`, and a jump over the next `past` bytes.
fn test(cells: &Cells, class: usize, jump: u8, past: u8) -> Part {
    let jump = Bytes(vec![jump, past].leak());
    vec![Bytes(&[0x81]), Address(0x38, cells.vmts[class]), jump]
}

/// The jump goes past the call.
#[test]
fn a_test_of_the_table_says_what_the_object_has() {
    // jne past the call
    let test = |cells: &Cells, class: usize, jump: u8| test(cells, class, jump, 5);
    const JNE: u8 = 0x75;
    assert_taken("another", false, 0, &|cells| test(cells, 2, JNE));
    assert_kept("its own", false, &|cells| test(cells, 0, JNE));
    // je past the call, so the path that calls has any other one.
    assert_kept("not another", false, &|cells| test(cells, 2, 0x74));
    assert_kept("its own after another write", false, &|cells| {
        [&[MAYBE][..], &put(cells.vmts[2]), &test(cells, 0, JNE)].concat()
    });
    // mov ecx, [eax]; cmp ecx, address; jne past the call
    assert_taken("by a register", false, 2, &|cells| {
        let last = Bytes(&[0x75, 5]);
        vec![
            Bytes(&[0x8b, 0x08, 0x81]),
            Address(0xf9, cells.vmts[2]),
            last,
        ]
    });
}

/// The flags of the jump have to be the ones of the comparison, and the number a fixed one.
#[test]
fn a_jump_by_anything_else_says_nothing_of_the_table() {
    // cmp dword [eax], address; inc ecx; jne past the call
    assert_kept("other flags", false, &|cells| {
        let last = Bytes(&[0x41, 0x75, 5]);
        vec![Bytes(&[0x81]), Address(0x38, cells.vmts[2]), last]
    });
    // cmp dword [eax], 0; jne past the call
    assert_kept("no address", false, &|_| {
        vec![Bytes(&[0x83, 0x38, 0, 0x75, 5])]
    });
    // cmp dword [eax], address; jne to what comes next
    assert_kept("the same place by both ways", false, &|cells| {
        test(cells, 2, 0x75, 0)
    });
    // mov ecx, [eax]; xor ecx, address; test the register with itself; jne past the call
    let changed = |test: &'static [u8]| {
        move |cells: &Cells| {
            let first = Bytes(&[0x8b, 0x08, 0x81]);
            vec![first, Address(0xf1, cells.vmts[2]), Bytes(test)]
        }
    };
    assert_taken(
        "zero when equal",
        false,
        2,
        &changed(&[0x85, 0xc9, 0x75, 5]),
    );
    assert_kept("another zero", false, &changed(&[0x85, 0xd2, 0x75, 5]));
    // mov ecx, [cell]; cmp [eax], ecx; jne past the call
    let cell = |place: u32| {
        let compare = Bytes(&[0x39, 0x08, 0x75, 5]);
        vec![Bytes(&[0x8b]), Address(0x0d, place), compare]
    };
    assert_taken("a fixed cell", false, 6, &|cells| cell(cells.other));
    // The same cell, in a section that the program can write.
    let (seen, _) = made(false, &|cells| cell(cells.other)).with(|_, file| {
        let pe = u32::from_le_bytes(file[0x3c..0x40].try_into().unwrap()) as usize;
        let sections = pe + 24 + usize::from(file[pe + 20]);
        file[sections + 39] |= 0x80;
    });
    assert_eq!((seen.level, seen.form), ("conditional", "object"));
}

/// A function with more tests than are read may have any table at the object.
#[test]
fn a_test_past_the_limit_takes_the_answer() {
    // Each one goes on to what comes next, so only the first one that is not read tells something.
    let tests = |count: usize| {
        move |cells: &Cells| {
            let each = (0..count).map(|_| test(cells, 0, 0x75, 0));
            each.collect::<Vec<_>>().concat()
        }
    };
    for is_field in PLACES {
        assert_kept("all read", is_field, &tests(16));
        assert_taken("one more", is_field, 16 * 8 + 6, &tests(17));
    }
}

/// The object of the file may be the one that the function received or the one of its field.
#[test]
fn an_object_of_the_file_with_another_table_may_be_the_one_of_the_answer() {
    // mov ecx, address; mov [object], ecx
    let store =
        |place: u32, value: u32| [Address(0xb9, value), Bytes(&[0x89]), Address(0x0d, place)];
    let change = |cells: &Cells, was: usize, now: usize| {
        let object = cells.start + 3;
        let jump = [Bytes(&[0xeb, 5]), Address(0, cells.vmts[was])];
        [&jump[..], &store(object, cells.vmts[now])].concat()
    };
    for is_field in PLACES {
        let (own, other) = if is_field { (2, 0) } else { (0, 2) };
        assert_taken("another table", is_field, 12, &|cells| {
            change(cells, own, other)
        });
        assert_kept("its own", is_field, &|cells| change(cells, own, own));
        assert_kept("an object of another class", is_field, &|cells| {
            change(cells, other, other)
        });
    }
    // The same by a routine, with the address in the write or in a register.
    let by_register =
        |place: u32, value: u32| [Address(0xb9, place), Bytes(&[0xc7]), Address(1, value)];
    for write in [
        &store as &dyn Fn(u32, u32) -> [Code<'static>; 3],
        &by_register,
    ] {
        let made = |was: usize, now: usize| {
            super::changed::made(&|cells| {
                let jump = [Bytes(&[0xeb, 5]), Address(0, cells.vmts[was]), SAVE];
                let routine = write(cells.start + 3, cells.vmts[now]);
                let after = vec![BACK, TABLE, BY_EDX, POP];
                [jump.to_vec(), with_return(&routine), after]
            })
        };
        assert_untyped("another table by a routine", &made(0, 2));
        for (was, now) in [(0, 0), (2, 2)] {
            super::changed::assert_kept("by a routine", &[0, 1], &made(was, now));
        }
    }
    // The write has the address in it and a value that is not known, mov [object], ecx.
    let received = |cells: &Cells, class: usize| {
        let object = Address(0, cells.vmts[class]);
        let store = [Bytes(&[0x89]), Address(0x0d, cells.start + 3)];
        [&[Bytes(&[0xeb, 5]), object][..], &store].concat()
    };
    assert_taken("one not known", false, 7, &|cells| received(cells, 0));
    assert_kept("one not known in another", false, &|cells| {
        received(cells, 2)
    });
    // mov ecx, object-16; mov [ecx+16], edx
    assert_taken("past a register", false, 12, &|cells| {
        let object = Address(0, cells.vmts[0]);
        let near = Address(0xb9, (cells.start + 3).wrapping_sub(16));
        vec![Bytes(&[0xeb, 5]), object, near, Bytes(&[0x89, 0x51, 16])]
    });
    // The field of an object of the file, 8 bytes past its table.
    let field = |cells: &Cells, class: usize| {
        let object = [Address(0, cells.vmts[class]), Bytes(&[0; 8])];
        let jump = [&[Bytes(&[0xeb, 13])][..], &object].concat();
        let (place, value) = (cells.start + 3 + 8, cells.start);
        [&jump[..], &store(place, value)].concat()
    };
    assert_taken("its field", true, 20, &|cells| field(cells, 0));
    assert_kept("a field of another class", true, &|cells| field(cells, 2));
}

/// The work of the search with `count` times `each` before the call.
fn work(is_field: bool, each: &[Code<'static>], count: usize) -> u64 {
    let made = made(is_field, &|_| each.repeat(count));
    crate::dataflow::REACHED_WORK.set(0);
    made.answer(&VcallOptions::default());
    crate::dataflow::REACHED_WORK.get()
}

/// Twice the writes or the paths take about twice the work. Each load has all the writes before it
/// to go through.
#[test]
fn the_search_grows_with_the_code() {
    // mov dword [ecx], 5
    let write = Bytes(&[0xc7, 0x01, 5, 0, 0, 0]);
    // mov ecx, [ecx+8]
    let load = Bytes(&[0x8b, 0x49, 8]);
    // mov dword [edx+ecx*4], 5
    let index = Bytes(&[0xc7, 0x04, 0x8a, 5, 0, 0, 0]);
    // mov ecx, [eax]; mov [eax], ecx
    let own = Bytes(&[0x8b, 0x08, 0x89, 0x08]);
    let cases: [(&str, &[Code<'static>], u64); 5] = [
        ("writes", &[write], 2),
        ("paths", &[MAYBE, write], 2),
        ("loads", &[load, write], 4),
        ("indexes", &[index], 2),
        ("its own back", &[own], 4),
    ];
    for is_field in PLACES {
        for (name, each, times) in cases {
            let all = [25, 50, 100, 200].map(|count| work(is_field, each, count));
            assert!(all[2] > 0, "{name}");
            assert!(
                4 * all[3] <= 5 * times * all[2],
                "{is_field} {name}: {all:?}"
            );
        }
    }
}

/// What the function puts in its frame is listed once, and not for each `pop` that asks for it.
#[test]
fn the_places_of_the_frame_are_listed_once() {
    // mov esi, esi, and test edx, edx; je to what comes next
    let more = vec![Bytes(&[0x8b, 0xf6]); 400];
    const NEXT: Code<'static> = Bytes(&[0x85, 0xd2, 0x74, 0]);
    // lea ecx, [edx+edx*4]; push ecx; pop ecx; mov dword [ecx], 5
    let pop = Bytes(&[0x8d, 0x0c, 0x92, 0x51, 0x59, 0xc7, 0x01, 5, 0, 0, 0]);
    let spent = |more: &[Code<'static>], pops: usize| {
        let pops = [pop, NEXT].repeat(pops);
        // What makes the list go over the rest is after it.
        work(false, &[more, &[NEXT], &pops, &[NEXT]].concat(), 1)
    };
    let added = |pops| spent(&more, pops) - spent(&[], pops);
    let (one, many) = (added(1), added(16));
    assert!(one >= 3 * 400, "{one}");
    assert!(many <= one + one / 4, "{one} {many}");
}

/// The lists of a frame and their sort are paid, in one block or in many.
#[test]
fn the_lists_of_the_frame_are_paid() {
    const NEXT: Code<'static> = Bytes(&[0x85, 0xd2, 0x74, 0]);
    // push edx; pop eax, and a `pop` that asks for the lists, as in the test above
    let each = Bytes(&[0x52, 0x58]);
    let pop = Bytes(&[0x8d, 0x0c, 0x92, 0x51, 0x59, 0xc7, 0x01, 5, 0, 0, 0]);
    for (name, each) in [("one block", &[each][..]), ("many", &[each, NEXT])] {
        crate::dataflow::LISTED_FRAME.set((0, 0));
        work(
            false,
            &[&each.repeat(300)[..], &[NEXT, pop, NEXT]].concat(),
            1,
        );
        let (paid, taken) = crate::dataflow::LISTED_FRAME.get();
        assert!(taken > 300 * 40, "{name} {taken}");
        assert!(paid >= taken, "{name} {paid} {taken}");
    }
}
