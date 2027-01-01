//! A function, or a routine that it calls, that does with its stack, with its return address or with
//! the table of a class what the values do not follow. Each case has a twin that does not.

use super::changed::{BACK, POP, Part, SAVE, assert_kept};
use super::received::{BODY, Passing};
use super::returned::around;
use super::typed::{Cells, Kind, Shapes, cast_to, shapes};
use super::*;

/// `xor ecx, ecx`, which leaves no address for the call.
const CLEAR: Code<'static> = Bytes(&[0x33, 0xc9]);

/// A method that runs `before` and calls through its object.
fn own(before: &dyn Fn(&Cells) -> Part) -> Shapes {
    shapes(Kind::default(), |cells| {
        [&before(cells)[..], &[CLEAR, TABLE, BY_EDX, RET]].concat()
    })
}

fn assert_refused(name: &str, made: &Shapes, why: &str) {
    let seen = made.answer(&VcallOptions::default());
    assert_eq!(
        (seen.level, &seen.missing[..]),
        ("unknown", &["exact-flow"][..]),
        "{name}"
    );
    let text = made.text(false);
    assert!(text.contains(why), "{name}: {text}");
}

const ELSEWHERE: &str = "may return to another address";
const KEPT: &str = "keeps the address that it returns to";
const LOST: &str = "calculates with an address of its stack";
const CALLED: &str = "calls a routine by an address that it puts in a register";
/// What is said of a function that calls a routine refused for any of them.
const BY_ROUTINE: &str = "a routine that it calls may return with";

/// Each is run by the function itself and then by a routine that it calls.
#[test]
fn what_the_values_do_not_follow_of_the_stack_refuses_the_function() {
    let cases: [(&str, &str, &[u8], &[u8]); 23] = [
        // mov ecx, [ecx]; mov [esp], ecx, and mov ecx, [esp]; mov [esp], ecx
        (
            "a loaded return address",
            ELSEWHERE,
            &[0x8b, 0x09, 0x89, 0x0c, 0x24],
            &[0x8b, 0x0c, 0x24, 0x89, 0x0c, 0x24],
        ),
        // mov ecx, esp; add dword [ecx], edx, and add dword [ecx-8], edx
        (
            "one changed through a register",
            ELSEWHERE,
            &[0x8b, 0xcc, 0x01, 0x11],
            &[0x8b, 0xcc, 0x01, 0x51, 0xf8],
        ),
        // mov byte [esp+3], cl, and mov byte [esp+4], cl
        (
            "its last byte",
            ELSEWHERE,
            &[0x88, 0x4c, 0x24, 3],
            &[0x88, 0x4c, 0x24, 4],
        ),
        // mov [esp-3], ecx, and mov [esp-4], ecx
        (
            "its first byte",
            ELSEWHERE,
            &[0x89, 0x4c, 0x24, 0xfd],
            &[0x89, 0x4c, 0x24, 0xfc],
        ),
        // mov ecx, [esp]; mov [esp+2], ecx, and mov [esp+4], ecx
        (
            "itself two bytes after it",
            ELSEWHERE,
            &[0x8b, 0x0c, 0x24, 0x89, 0x4c, 0x24, 2],
            &[0x8b, 0x0c, 0x24, 0x89, 0x4c, 0x24, 4],
        ),
        // mov ecx, [esp]; mov [edx], ecx, and mov ecx, [esp+4]; mov [edx], ecx
        (
            "the return address in memory",
            KEPT,
            &[0x8b, 0x0c, 0x24, 0x89, 0x0a],
            &[0x8b, 0x4c, 0x24, 4, 0x89, 0x0a],
        ),
        // pop dword [edx]; sub esp, 4, and push ecx; pop dword [edx]
        (
            "the return address taken by a pop",
            KEPT,
            &[0x8f, 0x02, 0x83, 0xec, 4],
            &[0x51, 0x8f, 0x02],
        ),
        // mov ecx, esp; and ecx, -16, and and esp, -1 of a register of its own
        (
            "a mask",
            LOST,
            &[0x8b, 0xcc, 0x83, 0xe1, 0xf0],
            &[0x8b, 0xca, 0x83, 0xe1, 0xf0],
        ),
        // mov ecx, esp; xor ecx, 5, and mov ecx, esp; xor ecx, ecx
        (
            "an exclusive or",
            LOST,
            &[0x8b, 0xcc, 0x83, 0xf1, 5],
            &[0x8b, 0xcc, 0x33, 0xc9],
        ),
        // mov ecx, esp; xor edx, ecx, and mov ecx, esp; add ecx, 4
        (
            "an address mixed in another register",
            LOST,
            &[0x8b, 0xcc, 0x33, 0xd1],
            &[0x8b, 0xcc, 0x83, 0xc1, 4],
        ),
        // mov ecx, esp; ror ecx, 3, and mov ecx, esp; inc ecx; dec ecx
        (
            "a rotation",
            LOST,
            &[0x8b, 0xcc, 0xc1, 0xc9, 3],
            &[0x8b, 0xcc, 0x41, 0x49],
        ),
        // mov ecx, esp; shl ecx, 1, and mov ecx, edx; shl ecx, 1
        (
            "a shift",
            LOST,
            &[0x8b, 0xcc, 0xd1, 0xe1],
            &[0x8b, 0xca, 0xd1, 0xe1],
        ),
        // mov ecx, esp; add ecx, ecx, and mov ecx, esp; or ecx, ecx
        (
            "a doubling",
            LOST,
            &[0x8b, 0xcc, 0x03, 0xc9],
            &[0x8b, 0xcc, 0x0b, 0xc9],
        ),
        // mov ecx, esp; lea edx, [2*ecx], and lea edx, [ecx+8]
        (
            "a doubling by an address",
            LOST,
            &[0x8b, 0xcc, 0x8d, 0x14, 0x4d, 0, 0, 0, 0],
            &[0x8b, 0xcc, 0x8d, 0x51, 8],
        ),
        // mov ecx, esp; lea edx, [ecx+ecx], and lea edx, [ecx+eax]
        (
            "a sum of two addresses",
            LOST,
            &[0x8b, 0xcc, 0x8d, 0x14, 0x09],
            &[0x8b, 0xcc, 0x8d, 0x14, 0x01],
        ),
        // mov ecx, esp; cmp ecx, edx, and cmp eax, edx
        (
            "a comparison",
            LOST,
            &[0x8b, 0xcc, 0x3b, 0xca],
            &[0x8b, 0xcc, 0x3b, 0xc2],
        ),
        // mov ecx, esp; imul edx, ecx, 3, and imul edx, [ecx], 3
        (
            "a product",
            LOST,
            &[0x8b, 0xcc, 0x6b, 0xd1, 3],
            &[0x8b, 0xcc, 0x6b, 0x11, 3],
        ),
        // mov ecx, esp; neg ecx, and mov ecx, edx; neg ecx
        (
            "a negation",
            LOST,
            &[0x8b, 0xcc, 0xf7, 0xd9],
            &[0x8b, 0xca, 0xf7, 0xd9],
        ),
        // mov ecx, esp; sub edx, ecx, and mov ecx, esp; mov edx, esp; sub edx, ecx
        (
            "a subtraction from another value",
            LOST,
            &[0x8b, 0xcc, 0x2b, 0xd1],
            &[0x8b, 0xcc, 0x8b, 0xd4, 0x2b, 0xd1],
        ),
        // mov ecx, [esp+4*edx-64]; shl ecx, 1, and the load alone
        (
            "the bits of what may be an address",
            LOST,
            &[0x8b, 0x4c, 0x94, 0xc0, 0xd1, 0xe1],
            &[0x8b, 0x4c, 0x94, 0xc0],
        ),
        // mov ecx, CODE; call ecx, and mov ecx, [edx]; call ecx
        (
            "a call by a register",
            CALLED,
            &[0xb9, 0, 0x10, 0x40, 0, 0xff, 0xd1],
            &[0x8b, 0x0a, 0xff, 0xd1],
        ),
        // test edx, edx; mov ecx, CODE; je past mov ecx, CODE+1; call ecx, and the same with a load
        // after the two
        (
            "a call of one of two routines",
            CALLED,
            &[
                0x85, 0xd2, 0xb9, 0, 0x10, 0x40, 0, 0x74, 5, 0xb9, 1, 0x10, 0x40, 0, 0xff, 0xd1,
            ],
            &[
                0x85, 0xd2, 0xb9, 0, 0x10, 0x40, 0, 0x74, 5, 0xb9, 1, 0x10, 0x40, 0, 0x8b, 0x0a,
                0xff, 0xd1,
            ],
        ),
        // mov ecx, esp; mov [VARIABLE], ecx; mov ecx, [VARIABLE]; mov [ecx+edx], edx, and with
        // another variable
        (
            "an address taken back from a variable",
            LOST,
            &[
                0x8b, 0xcc, 0x89, 0x0d, 0, 0x90, 0x40, 0, 0x8b, 0x0d, 0, 0x90, 0x40, 0, 0x89, 0x14,
                0x11,
            ],
            &[
                0x8b, 0xcc, 0x89, 0x0d, 0, 0x90, 0x40, 0, 0x8b, 0x0d, 4, 0x90, 0x40, 0, 0x89, 0x14,
                0x11,
            ],
        ),
    ];
    // A call takes EAX, so the object waits in EBX.
    for (name, why, code, twin) in cases {
        let code: &'static [u8] = code.to_vec().leak();
        let twin: &'static [u8] = twin.to_vec().leak();
        let calls = why == CALLED;
        let whole = |code| match calls {
            true => vec![SAVE, Bytes(code), BACK, POP],
            false => vec![Bytes(code)],
        };
        // The virtual call leaves ESP unknown for the return of the method itself.
        if why != ELSEWHERE {
            assert_refused(name, &own(&|_| whole(code)), why);
            assert_kept(name, &[0, 1], &own(&|_| whole(twin)));
        }
        // mov [another], ecx, since a routine that writes nowhere does no harm by them.
        let last: &[u8] = match why {
            LOST => &[0x89, 0x0d, 0x10, 0x90, 0x40, 0],
            _ => &[],
        };
        assert_refused(name, &around(&[code, last].concat()), BY_ROUTINE);
        assert_kept(name, &[0, 1], &around(&[twin, last].concat()));
    }
}

/// With a frame the function finds its return address after any call.
#[test]
fn a_function_that_changes_its_return_address_has_no_answer() {
    let framed = |code: &'static [u8]| {
        shapes(Kind::default(), |_| {
            // push ebp; mov ebp, esp; the code; the call; mov esp, ebp; pop ebp
            let enter = Bytes(&[0x55, 0x8b, 0xec]);
            let leave = Bytes(&[0x8b, 0xe5, 0x5d]);
            vec![enter, Bytes(code), TABLE, BY_EDX, leave, RET]
        })
    };
    // mov ecx, [ecx]; mov [ebp+4], ecx
    assert_refused("changed", &framed(&[0x8b, 0x09, 0x89, 0x4d, 4]), ELSEWHERE);
    // mov ecx, [ecx]; mov [ebp+8], ecx
    assert_kept(
        "an argument",
        &[0, 1],
        &framed(&[0x8b, 0x09, 0x89, 0x4d, 8]),
    );
    // mov ecx, [esp]; mov dword [esp], 0; mov [esp], ecx, in a routine, which makes no call after it
    let back = &[
        0x8b, 0x0c, 0x24, 0xc7, 0x04, 0x24, 0, 0, 0, 0, 0x89, 0x0c, 0x24,
    ];
    assert_kept("put back", &[0, 1], &around(back));
}

/// Nobody read the routine that the caller calls by a register, so it may have changed what the
/// caller passes after it.
#[test]
fn a_caller_that_calls_by_a_known_register_passes_nothing_known() {
    let answer = |calls: &'static [u8]| {
        let mut made = Passing::new();
        let (start, site) = made.unnamed(&BODY);
        let [load, of, cast, ..] = cast_to(made.app.leaf.cell, made.cast);
        // mov ecx, CODE, before the cast and the call
        let known = Bytes(&[0xb9, 0, 0x10, 0x40, 0]);
        made.app
            .function(&[known, Bytes(calls), load, of, cast, Call(start), RET]);
        let seen = made.answer(site);
        (made, seen)
    };
    let (made, seen) = answer(&[]);
    assert_eq!((seen.level, seen.form), ("conditional", "object"));
    assert_eq!(seen.rows, [made.app.row(2, made.app.leaf)]);
    // call ecx
    let (made, seen) = answer(&[0xff, 0xd1]);
    made.assert_any(&seen);
}

/// A function that writes in the table of a class keeps the class and not what the slot has.
#[test]
fn a_write_in_the_table_of_a_class_takes_the_slot_away() {
    // mov dword [address], 0
    let write = |cells: &Cells, table: usize, disp: i32| {
        let at = cells.vmts[table].wrapping_add_signed(disp);
        vec![Bytes(&[0xc7]), Address(5, at), Bytes(&[0, 0, 0, 0])]
    };
    // mov ecx, address; mov [ecx+4], edx
    let by_register = |cells: &Cells| vec![Address(0xb9, cells.vmts[0]), Bytes(&[0x89, 0x51, 4])];
    let denied = |name: &str, made: &Shapes| {
        let seen = made.answer(&VcallOptions::default());
        assert_eq!((seen.level, seen.form), ("candidate", "object"), "{name}");
        assert_eq!(seen.missing, ["slot"], "{name}");
        assert_eq!(seen.rows, [made.row(0), made.row(1)], "{name}");
        let text = made.text(false);
        assert!(
            text.contains("writes in the table of a class at 0x"),
            "{name}: {text}"
        );
    };
    for table in 0..3 {
        denied("the slot", &own(&|cells| write(cells, table, 4)));
    }
    denied(
        "the end of the slot before",
        &own(&|cells| write(cells, 0, -3)),
    );
    denied("by a register", &own(&by_register));
    // What is read again without the frame of a constructor sees the write too.
    let without = refusing(&["constructor-frame", "declared-types"]);
    let seen = own(&|cells| write(cells, 0, 4)).answer(&without);
    assert!(seen.missing.contains(&"slot"), "{seen:?}");
    // The dword before the first slot is of the class and of no table.
    for table in 0..3 {
        let made = own(&|cells| write(cells, table, -4));
        assert_kept("before the table", &[0, 1], &made);
    }
    // mov ecx, address; mov ecx, [ecx+4]
    let read = own(&|cells| vec![Address(0xb9, cells.vmts[0]), Bytes(&[0x8b, 0x49, 4])]);
    assert_kept("a read", &[0, 1], &read);
    // The write, and `call [ecx]`, of which nothing is known.
    let made = shapes(Kind::default(), |cells| {
        [write(cells, 0, 4), vec![Site(&[0xff, 0x11]), RET]].concat()
    });
    let seen = made.answer(&VcallOptions::default());
    assert_eq!(seen.level, "unknown");
    assert!(!seen.missing.contains(&"slot"), "{seen:?}");
}

#[test]
fn a_table_has_at_least_its_first_slot() {
    let start = Va(0x40_9000);
    for (end, expected) in [(None, 4), (Some(0), 4), (Some(4), 4), (Some(12), 12)] {
        let range = table_range(start, end.map(|end| Va(start.0 + end)));
        assert_eq!(range, (0x40_9000, 0x40_9000 + expected), "{end:?}");
    }
}
