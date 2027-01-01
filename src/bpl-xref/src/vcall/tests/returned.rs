//! What a routine that the function calls gives back to it, by its body. A register or a count that
//! the body does not show brings no object.

use super::changed::{BACK, POP, SAVE, assert_kept, assert_untyped, made, with_return};
use super::places::{ENTER, KEEP, TAKE};
use super::typed::Shapes;
use super::*;

/// A method that keeps its object in EBX while the routine of `code` runs.
pub(super) fn around(code: &[u8]) -> Shapes {
    let code: &'static [u8] = code.to_vec().leak();
    made(&|_| {
        let last = vec![BACK, TABLE, BY_EDX, POP];
        [vec![SAVE], with_return(&[Bytes(code)]), last]
    })
}

/// A routine that gives EBX back on only some of its ways, or that shows no way at all, gives it
/// back on none.
#[test]
fn a_register_that_a_routine_may_lose_brings_no_object() {
    let cases: [(&str, &[u8], &[u8]); 6] = [
        // test ecx, ecx; je past the load; xor ebx, ebx, and the same with xor eax, eax
        (
            "a number on one way",
            &[0x85, 0xc9, 0x74, 2, 0x33, 0xdb],
            &[0x85, 0xc9, 0x74, 2, 0x33, 0xc0],
        ),
        // test ecx, ecx; je past the load; mov ebx, [ecx]
        (
            "a load on one way",
            &[0x85, 0xc9, 0x74, 2, 0x8b, 0x19],
            &[0x85, 0xc9, 0x74, 2, 0x8b, 0x01],
        ),
        // push ebx; mov ebx, ecx; pop ebx; not ebx, and the same without the last one
        (
            "a calculation",
            &[0x53, 0x8b, 0xd9, 0x5b, 0xf7, 0xd3],
            &[0x53, 0x8b, 0xd9, 0x5b],
        ),
        // push ebp; mov ebp, esp; call [ecx]; mov ebx, eax; mov esp, ebp; pop ebp, and mov ecx, eax
        (
            "the result of a call",
            &[0x55, 0x8b, 0xec, 0xff, 0x11, 0x8b, 0xd8, 0x8b, 0xe5, 0x5d],
            &[0x55, 0x8b, 0xec, 0xff, 0x11, 0x8b, 0xc8, 0x8b, 0xe5, 0x5d],
        ),
        // push ebx; mov ebx, ecx; mov [esp+4*edx], ecx; pop ebx, and mov [edx], ecx
        (
            "a write that may be over the saved one",
            &[0x53, 0x8b, 0xd9, 0x89, 0x0c, 0x94, 0x5b],
            &[0x53, 0x8b, 0xd9, 0x89, 0x0a, 0x5b],
        ),
        // mov [VARIABLE], ebx; mov ebx, [VARIABLE], and mov ecx, ebx; mov ebx, ecx
        (
            "one kept in a variable",
            &[0x89, 0x1d, 0, 0x90, 0x40, 0, 0x8b, 0x1d, 0, 0x90, 0x40, 0],
            &[0x8b, 0xcb, 0x8b, 0xd9],
        ),
    ];
    for (name, code, twin) in cases {
        assert_untyped(name, &around(code));
        assert_kept(name, &[0, 1], &around(twin));
    }
}

/// A method that keeps its object in its frame while the routine of `code` runs, and pushes after it.
fn kept_in_frame(code: &[u8]) -> Shapes {
    let code: &'static [u8] = code.to_vec().leak();
    made(&|_| {
        // push ecx
        let last = vec![
            Bytes(&[0x51]),
            TAKE,
            TABLE,
            BY_EDX,
            Bytes(&[0x8b, 0xe5, 0x5d]),
        ];
        [vec![ENTER, KEEP], with_return(&[Bytes(code)]), last]
    })
}

/// A routine that takes an element out of a set of the object writes in the dwords of the set. With
/// any other offset the bit may be of the table of the object, or of the EBP that the routine saved.
#[test]
fn a_routine_that_changes_a_bit_of_the_object_keeps_it() {
    // push ebp; mov ebp, esp; add esp, -8; mov [ebp-5], dl; mov [ebp-4], eax; mov al, [ebp-5]
    const START: &[u8] = &[
        0x55, 0x8b, 0xec, 0x83, 0xc4, 0xf8, 0x88, 0x55, 0xfb, 0x89, 0x45, 0xfc, 0x8a, 0x45, 0xfb,
    ];
    // mov edx, [ebp-4], and lea edx, [ebp-8]
    const OBJECT: &[u8] = &[0x8b, 0x55, 0xfc];
    const FRAME: &[u8] = &[0x8d, 0x55, 0xf8];
    // and eax, 0xff
    const BYTE: &[u8] = &[0x25, 0xff, 0, 0, 0];
    // btr [edx+4], eax, and btr [edx], eax
    const AFTER: &[u8] = &[0x0f, 0xb3, 0x42, 4];
    const TABLE_TOO: &[u8] = &[0x0f, 0xb3, 0x02];
    // pop ecx; pop ecx; pop ebp
    const END: &[u8] = &[0x59, 0x59, 0x5d];
    let routine = |parts: [&[u8]; 3]| kept_in_frame(&[START, &parts.concat(), END].concat());
    assert_kept("a set", &[0, 1], &routine([OBJECT, BYTE, AFTER]));
    for (name, parts) in [
        ("an offset with no bound", [OBJECT, &[], AFTER]),
        ("a set over the table", [OBJECT, BYTE, TABLE_TOO]),
        ("a set in the frame of the routine", [FRAME, BYTE, AFTER]),
    ] {
        assert_untyped(name, &routine(parts));
    }
}

/// After a routine whose returns leave the stack at two places, a write by the stack may be over the
/// place of an object.
#[test]
fn a_routine_with_two_counts_leaves_no_object_in_the_frame() {
    // test ecx, ecx; je past ret 4
    let counts = &[0x85, 0xc9, 0x74, 3, 0xc2, 4, 0];
    assert_untyped("two counts", &kept_in_frame(counts));
    // test ecx, ecx; je past add esp, 4; ret
    let depths = &[0x85, 0xc9, 0x74, 4, 0x83, 0xc4, 4, 0xc3];
    assert_untyped("two depths", &kept_in_frame(depths));
    // test ecx, ecx; je past ret
    let one = &[0x85, 0xc9, 0x74, 1, 0xc3];
    assert_kept("one count", &[0, 1], &kept_in_frame(one));
}
