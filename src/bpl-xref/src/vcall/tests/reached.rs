//! What some path of the function may leave in the places that an answer rests on.
//!
//! Each case that takes the answer away has a twin that keeps it.

use super::typed::{Cells, Kind, Shapes, shapes};
use super::*;

type Part = Vec<Code<'static>>;

/// `mov eax, [eax+8]`, a field that is declared as `TOther`.
const FIELD: Code<'static> = Bytes(&[0x8b, 0x40, 8]);
/// `test edx, edx` and a jump over the next 6 bytes when it is zero.
const MAYBE: Code<'static> = Bytes(&[0x85, 0xd2, 0x74, 6]);

/// What the object has as its table, and what its field has.
const PLACES: [bool; 2] = [false, true];

/// `first`, and then the call by the object or by what is in its field.
fn made(is_field: bool, first: &dyn Fn(&Cells) -> Part) -> Shapes {
    shapes(Kind::default(), |cells| {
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

/// `mov dword [eax], address`, in 6 bytes.
fn put(address: u32) -> Part {
    vec![Bytes(&[0xc7]), Address(0, address)]
}

/// `mov dword [eax+8], address`, in 7 bytes.
fn put_field(address: u32) -> Part {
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

/// The jump goes past the call.
#[test]
fn a_test_of_the_table_says_what_the_object_has() {
    // cmp dword [eax], address; jne past the call
    let test = |cells: &Cells, class: usize, jump: u8| -> Part {
        let jump: &'static [u8] = vec![jump, 5].leak();
        vec![
            Bytes(&[0x81]),
            Address(0x38, cells.vmts[class]),
            Bytes(jump),
        ]
    };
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
    let seen = made.answer(&VcallOptions::default());
    assert_eq!((seen.level, seen.form), ("conditional", "object"));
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
