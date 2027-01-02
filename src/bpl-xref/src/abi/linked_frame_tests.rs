//! The reading that tells whether a routine may link a frame, over routines assembled here.

use super::*;
use crate::cfg::{CfgLimits, CfgResource, DECODE_WORK, FlowCache, FlowOptions};
use crate::{Budget, ClassIndex, ExportTable, ImportTable, Limits};

#[allow(clippy::duplicate_mod)]
#[path = "../../tests/support/locate_images.rs"]
mod locate_images;

use locate_images::{BASE, Pe, TEXT_RVA};

/// The address of the routine read.
const START: u32 = BASE as u32 + TEXT_RVA;
/// `mov fs:[0], esp`.
const LINK: [u8; 7] = [0x64, 0x89, 0x25, 0, 0, 0, 0];
/// `pop dword fs:[0]`.
const UNLINK: [u8; 7] = [0x64, 0x8f, 0x05, 0, 0, 0, 0];
/// `mov fs:[0], eax`.
const STORE_EAX: [u8; 6] = [0x64, 0xa3, 0, 0, 0, 0];
/// `xor eax, eax`.
const ZERO_EAX: [u8; 2] = [0x33, 0xc0];
/// `mov fs:[eax], esp`.
const LINK_BY_EAX: [u8; 3] = [0x64, 0x89, 0x20];
/// `pop edx; mov fs:[eax], edx`.
const UNLINK_BY_EAX: [u8; 4] = [0x5a, 0x64, 0x89, 0x10];
const RET: [u8; 1] = [0xc3];

const OTHER: &str = "@Unit1@Other$qqrv";
const HANDLE_FINALLY: &str = "@System@@HandleFinally$qqrv";

/// What the reading of the routine of `code` says when the parent budget has `work`. `named` is
/// the offset and the name of another function that the image exports.
fn read_naming(code: &[u8], named: Option<(u32, &str)>, work: u64) -> Result<bool, CfgError> {
    read_by(&mut Walk::default(), code, named, work)
}

/// [`read_naming`] with the buffers of `walk`.
fn read_by(
    walk: &mut Walk,
    code: &[u8],
    named: Option<(u32, &str)>,
    work: u64,
) -> Result<bool, CfgError> {
    let mut pe = Pe::new();
    pe.code(TEXT_RVA, code);
    pe.export("@Unit1@Start$qqrv", TEXT_RVA);
    if let Some((offset, name)) = named {
        pe.export(name, TEXT_RVA + offset);
    }
    let data = pe.build();
    let mut own = Budget::default();
    let image = PeView::parse(&data, &mut own).unwrap();
    let exports = ExportTable::parse(&image, &mut own).unwrap();
    let imports = ImportTable::parse(&image, &mut own).unwrap();
    let classes = ClassIndex::discover(&image, &mut own).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut own).unwrap();
    let limits = CfgLimits::for_budget(&Budget::default(), 0x1000);
    let mut parent = Budget::new(Limits {
        work,
        ..Limits::default()
    });
    let mut budget = CfgBudget::new(&mut parent, limits);
    let start = Va(u64::from(START));
    may_link(&mut budget, &image, &index, &imports, start, false, walk)
}

fn says(parts: &[&[u8]]) -> bool {
    read_naming(&parts.concat(), None, Limits::default().work).unwrap()
}

/// The bytes that the returns remove are told when all of them agree and no way leaves by other
/// code, or by a stack that the routine takes from elsewhere.
#[test]
fn a_reading_tells_what_the_returns_remove() {
    const RET_8: [u8; 3] = [0xc2, 8, 0];
    // test eax, eax; je over what follows
    let either = |one: &[u8], other: &[u8]| {
        let over = [0x85, 0xc0, 0x74, one.len() as u8];
        [&over[..], one, other].concat()
    };
    let far_jump = [0xe9, 0, 0, 0x10, 0];
    let cases: [(&str, Vec<u8>, Option<u16>); 18] = [
        ("ret", RET.to_vec(), Some(0)),
        ("ret 8", RET_8.to_vec(), Some(8)),
        ("two equal returns", either(&RET_8, &RET_8), Some(8)),
        ("two that differ", either(&RET_8, &RET), None),
        ("a jump out on one way", either(&far_jump, &RET_8), None),
        // push ebp; mov ebp, esp; add esp, -8; mov esp, ebp; pop ebp
        (
            "a frame",
            [
                &[0x55, 0x8b, 0xec, 0x83, 0xc4, 0xf8, 0x8b, 0xe5, 0x5d][..],
                &RET_8,
            ]
            .concat(),
            Some(8),
        ),
        // push ebp; mov ebp, esp; push ebx; lea esp, [ebp-4]; pop ebx; leave
        (
            "a frame that lea gives back",
            [
                &[0x55, 0x8b, 0xec, 0x53, 0x8d, 0x65, 0xfc, 0x5b, 0xc9][..],
                &RET_8,
            ]
            .concat(),
            Some(8),
        ),
        ("jmp ecx", vec![0xff, 0xe1], None),
        ("jmp ecx on one way", either(&[0xff, 0xe1], &RET), None),
        (
            "a call that is not followed",
            [&[0xff, 0xd1][..], &RET].concat(),
            Some(0),
        ),
        ("jmp to itself", vec![0xeb, 0xfe], None),
        ("mov esp, eax", [&[0x8b, 0xe0][..], &RET].concat(), None),
        ("xchg esp, eax", [&[0x94][..], &RET].concat(), None),
        ("sub esp, eax", [&[0x2b, 0xe0][..], &RET].concat(), None),
        ("pop esp", [&[0x5c][..], &RET].concat(), None),
        // pop ecx; pop edx; push ecx
        (
            "an argument taken by pop",
            [&[0x59, 0x5a, 0x51][..], &RET].concat(),
            None,
        ),
        (
            "lea esp, [eax+4]",
            [&[0x8d, 0x60, 4][..], &RET].concat(),
            None,
        ),
        (
            "lea esp, [esp+eax]",
            [&[0x8d, 0x24, 0x04][..], &RET].concat(),
            None,
        ),
    ];
    // the buffers keep nothing of the routine read before
    let walk = &mut Walk::default();
    for (name, code, removed) in cases {
        let linked = read_by(walk, &code, None, Limits::default().work).unwrap();
        assert_eq!((linked, walk.removed()), (false, removed), "{name}");
    }
}

#[test]
fn each_way_that_returns_with_a_frame_linked_may_link() {
    assert!(says(&[&LINK, &RET]));
    assert!(says(&[&ZERO_EAX, &LINK_BY_EAX, &RET]));
    // `ds:` before the `fs:` that counts
    assert!(says(&[&ZERO_EAX, &[0x3e], &LINK_BY_EAX, &RET]));
    // mov eax, esp; mov fs:[0], eax
    assert!(says(&[&[0x8b, 0xc4], &STORE_EAX, &RET]));
    // lea ecx, [ebp-8]; mov fs:[0], ecx
    assert!(says(&[
        &[0x8d, 0x4d, 0xf8, 0x64, 0x89, 0x0d, 0, 0, 0, 0],
        &RET
    ]));
    // pop ebp; mov fs:[0], ebp, for EBP always holds an address of the stack
    assert!(says(&[&[0x5d, 0x64, 0x89, 0x2d, 0, 0, 0, 0], &RET]));
}

#[test]
fn a_frame_unlinked_before_each_return_is_not_one() {
    assert!(!says(&[&LINK, &UNLINK, &RET]));
    assert!(!says(&[&ZERO_EAX, &LINK_BY_EAX, &UNLINK_BY_EAX, &RET]));
    // an unlink of a frame that the routine did not link
    assert!(!says(&[&UNLINK, &RET]));
    // mov fs:[4], esp is away from the head of the chain
    assert!(!says(&[&[0x64, 0x89, 0x25, 4, 0, 0, 0], &RET]));
    // mov eax, fs:[0]; push dword fs:[0]; ret
    assert!(!says(&[
        &[0x64, 0xa1, 0, 0, 0, 0, 0x64, 0xff, 0x35, 0, 0, 0, 0, 0x58],
        &RET
    ]));
}

/// Whether `mov fs:[0], eax` after `code` puts back a saved link, under a frame that is linked.
fn puts_eax_back(code: &[u8]) -> bool {
    !says(&[&LINK, code, &STORE_EAX, &RET])
}

#[test]
fn what_is_read_from_memory_or_is_a_constant_puts_a_link_back() {
    for (name, code) in [
        ("mov eax, [ebp-4]", &[0x8b, 0x45, 0xfc][..]),
        ("pop eax", &[0x58]),
        (
            "mov ecx, [esp]; mov eax, ecx",
            &[0x8b, 0x0c, 0x24, 0x8b, 0xc1],
        ),
        ("mov eax, fs:[4]", &[0x64, 0xa1, 4, 0, 0, 0]),
        ("mov eax, 0", &[0xb8, 0, 0, 0, 0]),
        ("xor eax, eax", &[0x33, 0xc0]),
        ("sub eax, eax", &[0x2b, 0xc0]),
        ("and eax, 0", &[0x83, 0xe0, 0x00]),
        ("or eax, -1", &[0x83, 0xc8, 0xff]),
    ] {
        assert!(puts_eax_back(code), "{name}");
    }
    // the head read before the link is the one that the frame saved
    assert!(!says(&[&[0x64, 0xa1, 0, 0, 0, 0], &LINK, &STORE_EAX, &RET]));
}

#[test]
fn what_is_computed_or_not_known_may_link() {
    for (name, code) in [
        ("what the caller left", &[][..]),
        (
            "mov eax, ebp; add eax, [0]",
            &[0x8b, 0xc5, 0x03, 0x05, 0, 0, 0, 0],
        ),
        ("pop eax; add eax, 4", &[0x58, 0x83, 0xc0, 0x04]),
        ("mov eax, esp; and eax, -8", &[0x8b, 0xc4, 0x83, 0xe0, 0xf8]),
        ("pop eax; mov ax, [esp]", &[0x58, 0x66, 0x8b, 0x04, 0x24]),
        ("pop eax; cmove eax, [esp]", &[0x58, 0x0f, 0x44, 0x04, 0x24]),
        ("mov eax, ebp", &[0x8b, 0xc5]),
        (
            "pop eax; call of the next instruction",
            &[0x58, 0xe8, 0, 0, 0, 0],
        ),
        ("the head under the frame", &[0x64, 0xa1, 0, 0, 0, 0]),
        // xor ecx, ecx; mov eax, fs:[ecx]
        (
            "the head under the frame by a zero",
            &[0x33, 0xc9, 0x64, 0x8b, 0x01],
        ),
        ("an address that is not known", &[0x64, 0x8b, 0x01]),
        (
            "pop eax; mov [eax], ecx, which writes at what it puts back",
            &[0x58, 0x89, 0x08],
        ),
        ("pop eax; mov [ecx+eax*4], edx", &[0x58, 0x89, 0x14, 0x81]),
    ] {
        assert!(!puts_eax_back(code), "{name}");
    }
}

#[test]
fn a_write_at_an_address_that_is_not_known_may_link() {
    // pop edx; mov fs:[ecx], edx
    assert!(says(&[&[0x5a, 0x64, 0x89, 0x11], &RET]));
    // pop edx; mov fs:[ecx+4], edx
    assert!(says(&[&[0x5a, 0x64, 0x89, 0x51, 0x04], &RET]));
    // or ecx, -1; pop edx; mov fs:[ecx+1], edx
    assert!(says(&[
        &[0x83, 0xc9, 0xff, 0x5a, 0x64, 0x89, 0x51, 0x01],
        &RET
    ]));
    for zero in [[0x2b, 0xc9, 0x90], [0x83, 0xe1, 0x00]] {
        // link; `sub ecx, ecx` or `and ecx, 0`; pop edx; mov fs:[ecx], edx
        assert!(!says(&[&LINK, &zero, &[0x5a, 0x64, 0x89, 0x11], &RET]));
        // `sub ecx, ecx` or `and ecx, 0`; mov fs:[ecx], esp
        assert!(says(&[&zero, &[0x64, 0x89, 0x21], &RET]));
    }
}

#[test]
fn only_a_whole_dword_at_the_head_puts_a_link_back() {
    // each writes a part of the head, a constant or what was read, over a frame that is linked
    for (name, code) in [
        (
            "mov byte fs:[0], 0x70",
            &[0x64, 0xc6, 0x05, 0, 0, 0, 0, 0x70][..],
        ),
        (
            "mov word fs:[0], 0x7000",
            &[0x64, 0x66, 0xc7, 0x05, 0, 0, 0, 0, 0x00, 0x70],
        ),
        (
            "pop eax; mov fs:[0], ax",
            &[0x58, 0x64, 0x66, 0xa3, 0, 0, 0, 0],
        ),
        ("pop word fs:[0]", &[0x64, 0x66, 0x8f, 0x05, 0, 0, 0, 0]),
    ] {
        assert!(says(&[&LINK, code, &RET]), "{name}");
    }
    for (name, code) in [
        ("mov fs:[1], al", &[0x64, 0xa2, 1, 0, 0, 0]),
        ("mov fs:[-2], eax", &[0x64, 0xa3, 0xfe, 0xff, 0xff, 0xff]),
    ] {
        assert!(says(&[code, &RET]), "{name}");
    }
    // mov fs:[-4], eax ends where the head starts
    assert!(!says(&[&[0x64, 0xa3, 0xfc, 0xff, 0xff, 0xff], &RET]));
}

#[test]
fn a_write_that_is_neither_leaves_the_answer_to_the_flow() {
    // the base is not known to hold zero
    assert!(says(&[&LINK, &UNLINK_BY_EAX, &RET]));
    // xchg fs:[0], eax
    assert!(says(&[&[0x64, 0x87, 0x05, 0, 0, 0, 0], &RET]));
    // mov fs:[eax+4], esp, whose base is not known to hold zero
    assert!(says(&[&[0x64, 0x89, 0x60, 0x04], &RET]));
    // add fs:[0], eax
    assert!(says(&[&[0x64, 0x01, 0x05, 0, 0, 0, 0], &RET]));
    // mov fs:[0], 0
    let immediate = [0x64, 0xc7, 0x05, 0, 0, 0, 0, 0, 0, 0, 0];
    assert!(!says(&[&immediate, &RET]));
}

#[test]
fn a_zero_of_a_base_stops_at_a_call_and_at_a_branch() {
    // the same without a way between is an unlink
    assert!(!says(&[&ZERO_EAX, &LINK, &UNLINK_BY_EAX, &RET]));
    // call of the next instruction
    let call: &[u8] = &[0xe8, 0, 0, 0, 0];
    assert!(says(&[&ZERO_EAX, call, &UNLINK_BY_EAX, &RET]));
    // jmp to the next instruction
    assert!(says(&[&ZERO_EAX, &[0xeb, 0], &UNLINK_BY_EAX, &RET]));
    // test ecx, ecx; je to the next instruction
    assert!(says(&[
        &ZERO_EAX,
        &[0x85, 0xc9, 0x74, 0],
        &UNLINK_BY_EAX,
        &RET
    ]));
}

#[test]
fn a_zero_of_a_base_that_a_call_keeps_stops_at_it_too() {
    // xor ebx, ebx; link; call of the next instruction; pop edx; mov fs:[ebx], edx
    let call = [0xe8, 0, 0, 0, 0];
    assert!(says(&[
        &[0x33, 0xdb],
        &LINK,
        &call,
        &[0x5a, 0x64, 0x89, 0x13],
        &RET
    ]));
}

#[test]
fn a_link_inside_a_frame_may_link() {
    assert!(says(&[&LINK, &LINK, &UNLINK, &UNLINK, &RET]));
    // link; dec ecx; jne back to the link
    assert!(says(&[&LINK, &[0x49, 0x75, 0xf6], &UNLINK, &RET]));
}

#[test]
fn the_ways_that_join_keep_a_frame_of_any_of_them() {
    // test ecx, ecx; je over the unlink
    assert!(says(&[&LINK, &[0x85, 0xc9, 0x74, 7], &UNLINK, &RET]));
    // link; unlink; dec ecx; jne back to the link
    assert!(!says(&[&LINK, &UNLINK, &[0x49, 0x75, 0xef], &RET]));
}

#[test]
fn each_way_out_of_the_routine_is_looked_at() {
    let ways: [(&str, &[u8]); 4] = [
        ("ret", &[0xc3]),
        ("bytes that do not decode", &[0xff, 0xff]),
        ("a jump by a register", &[0xff, 0xe0]),
        ("a jump before the routine", &[0xeb, 0x80]),
    ];
    for (name, way) in ways {
        assert!(says(&[&LINK, way]), "{name}");
        assert!(!says(&[&LINK, &UNLINK, way]), "{name}");
    }
    // int3; ud2; retf; iretd; jmp 1b:0
    let lost = [
        &[0xcc][..],
        &[0x0f, 0x0b],
        &[0xcb],
        &[0xcf],
        &[0xea, 0, 0, 0, 0, 0x1b, 0],
    ];
    for way in lost {
        assert!(says(&[way]), "{way:x?}");
    }
}

#[test]
fn the_reading_follows_the_branches() {
    // jmp over a ret
    assert!(says(&[&[0xeb, 1, 0xc3], &LINK, &RET]));
    // test eax, eax; je over a ret
    assert!(says(&[&[0x85, 0xc0, 0x74, 1, 0xc3], &LINK, &RET]));
    // call of the ret after the link
    assert!(says(&[&[0xe8, 8, 0, 0, 0], &LINK, &RET]));
    // test eax, eax; jne over bytes that do not decode
    assert!(says(&[&[0x85, 0xc0, 0x75, 2, 0xff, 0xff], &LINK, &RET]));
}

#[test]
fn a_jump_to_another_function_leaves_the_routine() {
    // link; jmp to the unlink and the ret that another function starts with
    let code = [&LINK[..], &[0xeb, 0], &UNLINK, &RET].concat();
    let start = LINK.len() as u32 + 2;
    let read = |named| read_naming(&code, named, Limits::default().work).unwrap();
    assert!(!read(None));
    assert!(read(Some((start, OTHER))));
}

/// An opening of Delphi with the handler at `handler`, `push ebp; push handler; push fs:[eax];
/// mov fs:[eax], esp` after `xor eax, eax`.
fn opening(handler: u32) -> Vec<u8> {
    [
        &ZERO_EAX[..],
        &[0x55, 0x68],
        &handler.to_le_bytes(),
        &[0x64, 0xff, 0x30],
        &LINK_BY_EAX,
    ]
    .concat()
}

/// `xor eax, eax; pop edx; pop ecx; pop ecx; mov fs:[eax], edx`, the closing of a frame.
const CLOSING: [u8; 8] = [0x33, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10];

/// A frame at the offset `at` of a routine around the code `inner`, whose finally body is `body`
/// and a `ret` that returns to the code after the frame, and whose handler stub jumps to the
/// routine at the offset `routine` and then to `after`.
fn frame(at: u32, inner: &[u8], body: &[u8], routine: u32, after: &[u8]) -> Vec<u8> {
    closed_by(&CLOSING, at, inner, body, routine, after)
}

/// `pop dword fs:[0]; add esp, 8`, the other closing of a frame.
const CLOSING_POP: [u8; 10] = [0x64, 0x8f, 0x05, 0, 0, 0, 0, 0x83, 0xc4, 0x08];

/// [`frame`] with the closing `closing`.
fn closed_by(
    closing: &[u8],
    at: u32,
    inner: &[u8],
    body: &[u8],
    routine: u32,
    after: &[u8],
) -> Vec<u8> {
    let pushed = at + opening(0).len() as u32 + inner.len() as u32 + closing.len() as u32;
    let handler = pushed + 5 + body.len() as u32 + 1;
    let next = handler + 5 + after.len() as u32;
    [
        opening(START + handler),
        inner.to_vec(),
        closing.to_vec(),
        [&[0x68][..], &(START + next).to_le_bytes()].concat(),
        body.to_vec(),
        RET.to_vec(),
        jump_to(handler, routine),
        after.to_vec(),
    ]
    .concat()
}

/// `jmp rel32` at the offset `from` to the offset `to`.
fn jump_to(from: u32, to: u32) -> Vec<u8> {
    let rel = to.wrapping_sub(from + 5);
    [&[0xe9][..], &rel.to_le_bytes()].concat()
}

/// `jmp rel8` back to the finally body of [`frame`].
const TO_THE_BODY: [u8; 2] = [0xeb, 0xf8];

/// What the reading says of the routine that `code` writes with the offset of the routine that
/// its handler stubs jump to, a `ret` after it that the image exports as `name`.
fn read_framed(code: impl Fn(u32) -> Vec<u8>, name: &str) -> bool {
    let routine = code(0).len() as u32 + 1;
    let bytes = [code(routine), RET.to_vec(), RET.to_vec()].concat();
    read_naming(&bytes, Some((routine, name)), Limits::default().work).unwrap()
}

#[test]
fn only_the_handler_of_a_finally_frame_is_covered() {
    let finally = |routine| frame(0, &[], &[], routine, &TO_THE_BODY);
    assert!(!read_framed(finally, HANDLE_FINALLY));
    // the stub jumps to another routine, of the RTL or not
    assert!(read_framed(finally, OTHER));
    assert!(read_framed(finally, "@System@@HandleAnyException$qqrv"));
    // the jump after the stub goes on instead of back
    assert!(read_framed(
        |routine| frame(0, &[], &[], routine, &[0xeb, 0]),
        HANDLE_FINALLY
    ));
    // the code of an except block follows the stub
    assert!(read_framed(
        |routine| frame(0, &[], &[], routine, &RET),
        HANDLE_FINALLY
    ));
}

/// The finally frame at the offset 0 around one at the offset of its opening.
fn nested(inner: &[u8], routine: u32) -> Vec<u8> {
    let at = opening(0).len() as u32;
    let inner = frame(at, inner, &[], routine, &TO_THE_BODY);
    frame(0, &inner, &[], routine, &TO_THE_BODY)
}

#[test]
fn a_finally_frame_inside_a_finally_frame_is_counted() {
    assert!(!read_framed(|routine| nested(&[], routine), HANDLE_FINALLY));
    assert!(read_framed(|routine| nested(&[], routine), OTHER));
    // an except frame inside a finally one
    let at = opening(0).len() as u32;
    let except = |routine| {
        let inner = frame(at, &[], &[], routine, &RET);
        frame(0, &inner, &[], routine, &TO_THE_BODY)
    };
    assert!(read_framed(except, HANDLE_FINALLY));
}

/// The form of nested finally frames does not prove that the routine takes them out. The `ret`
/// before a stub ends a finally body only after the push of its continuation.
#[test]
fn a_routine_that_returns_from_a_finally_body_it_did_not_push_to_may_link() {
    let unclosed = |routine| {
        // two openings of one handler, the `ret` of its body and its stub
        let handler = 2 * opening(0).len() as u32 + 1;
        [
            opening(START + handler),
            opening(START + handler),
            RET.to_vec(),
            jump_to(handler, routine),
            vec![0xeb, 0xf8],
        ]
        .concat()
    };
    assert!(read_framed(unclosed, HANDLE_FINALLY));
}

#[test]
fn a_finally_body_that_returns_with_a_frame_more_may_link() {
    // the body opens a frame and returns, with the frames of the push and one more
    let code = |routine| {
        let end = |body: &[u8]| frame(0, &[], body, routine, &TO_THE_BODY);
        // the stub of the frame that the body opens, after the `ret` of the continuation
        let handler = end(&opening(0)).len() as u32 + 1;
        [
            end(&opening(START + handler)),
            RET.to_vec(),
            jump_to(handler, routine),
            vec![0xeb, 0xf8],
        ]
        .concat()
    };
    assert!(read_framed(code, HANDLE_FINALLY));
}

#[test]
fn the_return_of_a_finally_body_is_followed() {
    let more = |routine| {
        let framed = frame(0, &[], &[], routine, &TO_THE_BODY);
        [framed, LINK.to_vec()].concat()
    };
    assert!(read_framed(more, HANDLE_FINALLY));
}

/// The frame of [`closed_by`] at the offset 0, and after it `after`, to which the `jmp` of the
/// finally body's continuation goes.
fn followed_by(closing: &[u8], after: &[u8], routine: u32) -> Vec<u8> {
    let framed = closed_by(closing, 0, &[], &[], routine, &TO_THE_BODY);
    [&framed[..], after, &RET].concat()
}

#[test]
fn the_continuation_of_each_closing_is_read() {
    for closing in [&CLOSING[..], &CLOSING_POP] {
        let read = |after: &[u8]| {
            read_framed(
                |routine| followed_by(closing, after, routine),
                HANDLE_FINALLY,
            )
        };
        assert!(!read(&[]));
        assert!(read(&LINK));
    }
}

/// Without the push right after the closing the reading does not know where the `ret` of the
/// finally body goes.
#[test]
fn a_finally_body_that_returns_where_the_reading_did_not_see_may_link() {
    for closing in [&CLOSING[..], &CLOSING_POP] {
        // nop between the closing and the push
        let closing = [closing, &[0x90]].concat();
        let read = |after: &[u8]| {
            read_framed(
                |routine| followed_by(&closing, after, routine),
                HANDLE_FINALLY,
            )
        };
        assert!(read(&[]));
        assert!(read(&LINK));
    }
}

/// `mov dword fs:[0], -1`.
const CONSTANT: [u8; 11] = [0x64, 0xc7, 0x05, 0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff];

#[test]
fn a_link_put_back_after_a_constant_may_link() {
    // or eax, -1; mov fs:[0], eax
    for constant in [&CONSTANT[..], &[0x83, 0xc8, 0xff, 0x64, 0xa3, 0, 0, 0, 0]] {
        assert!(!says(&[constant, &LINK, &UNLINK, &RET]));
        assert!(!says(&[&LINK, constant, &RET]));
        assert!(says(&[&LINK, constant, &UNLINK, &RET]));
    }
}

/// The frame of an opening saves the link that only its closing puts back, which its push shows.
#[test]
fn another_write_takes_out_no_frame_of_an_opening() {
    for inner in [&CONSTANT[..], &UNLINK] {
        let code = |routine| frame(0, inner, &[], routine, &TO_THE_BODY);
        assert!(read_framed(code, HANDLE_FINALLY), "{inner:x?}");
    }
    // a constant in the place of the closing, with its push
    assert!(read_framed(
        |routine| closed_by(&CONSTANT, 0, &[], &[], routine, &TO_THE_BODY),
        HANDLE_FINALLY
    ));
}

/// A jump back to the start of the routine does not leave it, with a frame linked or not.
#[test]
fn a_jump_back_to_the_start_with_a_frame_linked_stays_inside() {
    // `pop dword fs:[0]; test eax, eax; je end; mov fs:[0], esp; jmp to the start; end: ret`
    assert!(!says(&[
        &UNLINK,
        &[0x85, 0xc0, 0x74, 9],
        &LINK,
        &[0xeb, 0xec],
        &RET
    ]));
}

/// The `ret` of a finally body goes to its continuation only with the frames of the push.
#[test]
fn a_finally_body_that_links_before_its_return_may_link() {
    assert!(read_framed(
        |routine| frame(0, &[], &LINK, routine, &TO_THE_BODY),
        HANDLE_FINALLY
    ));
}

/// A `ret` before the stub of a finally ends a finally body, which a way that pushed nothing
/// does not show the end of. Another `jmp` there makes it a plain `ret`.
#[test]
fn a_ret_before_a_finally_stub_alone_is_not_taken_to_leave() {
    let code = |routine| [RET.to_vec(), jump_to(1, routine), vec![0xeb, 0xf8]].concat();
    assert!(read_framed(code, HANDLE_FINALLY));
    assert!(!read_framed(code, OTHER));
}

/// The write that two ways reach is the one of the frame of an opening on the way that has it.
#[test]
fn a_frame_of_an_opening_on_one_way_alone_takes_its_closing() {
    let code = |routine| {
        // test eax, eax; je to the opening; mov fs:[0], esp; jmp to the unlink; the opening
        let handler = 4 + 7 + 2 + opening(0).len() as u32 + 7 + 2;
        [
            vec![0x85, 0xc0, 0x74, 9],
            LINK.to_vec(),
            vec![0xeb, opening(0).len() as u8],
            opening(START + handler),
            UNLINK.to_vec(),
            RET.to_vec(),
            RET.to_vec(),
            jump_to(handler, routine),
            vec![0xeb, 0xf8],
        ]
        .concat()
    };
    assert!(read_framed(code, HANDLE_FINALLY));
}

#[test]
fn a_constant_on_one_way_alone_is_kept_where_the_ways_join() {
    // `test eax, eax; je x; jmp m; x: mov fs:[0], esp; mov fs:[0], -1; m: link, unlink`
    assert!(says(&[
        &[0x85, 0xc0, 0x74, 2, 0xeb, 18],
        &LINK,
        &CONSTANT,
        &LINK,
        &UNLINK,
        &RET
    ]));
}

/// A finally body reached from two pushes, or from one and from a way that pushed nothing, is not
/// known to go back to either.
#[test]
fn a_finally_body_reached_without_its_push_too_may_link() {
    let code = |routine| {
        // `mov fs:[0], esp; pop dword fs:[0]; push next; body: ret; the stub; next: jmp body`
        [
            LINK.to_vec(),
            UNLINK.to_vec(),
            [&[0x68][..], &(START + 27).to_le_bytes()].concat(),
            RET.to_vec(),
            jump_to(20, routine),
            vec![0xeb, 0xf8],
            vec![0xeb, 0xf6],
        ]
        .concat()
    };
    assert!(read_framed(code, HANDLE_FINALLY));
}

#[test]
fn a_jump_by_a_table_may_link() {
    // jmp dword [eax*4 + 401000h]
    assert!(says(&[&[0xff, 0x24, 0x85, 0, 0x10, 0x40, 0]]));
}

#[test]
fn a_routine_longer_than_the_reading_may_link() {
    let nops = |count: usize| says(&[&vec![0x90; count], &RET]);
    assert!(!nops(READ_LIMIT - 1));
    assert!(nops(READ_LIMIT));
}

/// The readings count, and not the instructions. A loop that adds to what is known has them read
/// again.
#[test]
fn a_loop_read_again_counts_each_reading() {
    let nops = READ_LIMIT * 3 / 5;
    // xor eax, eax; nop...; jne to the first nop, which arrives there with no zero; ret
    let back = -(nops as i32 + 6);
    assert!(says(&[
        &ZERO_EAX,
        &vec![0x90; nops],
        &[0x0f, 0x85],
        &back.to_le_bytes(),
        &RET
    ]));
    // the same without the loop is read once
    assert!(!says(&[&ZERO_EAX, &vec![0x90; nops], &RET]));
}

/// The parent budget running out at any point of the reading is a refusal, never an answer.
#[test]
fn a_reading_that_the_parent_budget_stops_says_nothing() {
    for (code, says) in [
        ([&[0x90; 8][..], &LINK, &RET].concat(), true),
        ([&[0x90; 8][..], &RET].concat(), false),
    ] {
        let mut stops = 0;
        let answer = (0..100_000)
            .find_map(|work| match read_naming(&code, None, work) {
                Ok(answer) => Some(answer),
                Err(CfgError::Exhausted(CfgResource::ParentWork)) => {
                    stops += 1;
                    None
                }
                Err(other) => panic!("{work}: {other:?}"),
            })
            .unwrap();
        assert_eq!(answer, says);
        // each of the nine instructions read is paid with more than one unit
        assert!(stops > 9 * 40, "{stops}");
    }
}

#[test]
fn what_a_way_adds_to_an_instruction_has_it_read_again() {
    // xor eax, eax; link; pop edx; mov fs:[eax], edx
    let unlinked = [&ZERO_EAX[..], &LINK, &UNLINK_BY_EAX].concat();
    assert!(!says(&[&unlinked, &RET]));
    // test ecx, ecx; jne back to the unlink, which arrives there with no zero
    assert!(says(&[&unlinked, &[0x85, 0xc9, 0x75, 0xf8], &RET]));
    // test ecx, ecx; je over `xor eax, eax`; link; pop edx; mov fs:[eax], edx
    let zeroed_on_one_way = [0x85, 0xc9, 0x74, 2, 0x33, 0xc0];
    assert!(says(&[&zeroed_on_one_way, &LINK, &UNLINK_BY_EAX, &RET]));
}

#[test]
fn a_finally_frame_opened_over_and_over_may_link() {
    // the opening, and a jump back to it
    let code = |routine| {
        let handler = opening(0).len() as u32 + 2 + 1;
        let back = -(opening(0).len() as i8) - 2;
        [
            opening(START + handler),
            vec![0xeb, back as u8],
            RET.to_vec(),
            jump_to(handler, routine),
            vec![0xeb, 0xf8],
        ]
        .concat()
    };
    assert!(read_framed(code, HANDLE_FINALLY));
}

/// `depth` finally frames, one inside another.
fn deep(depth: u32, at: u32, routine: u32) -> Vec<u8> {
    if depth == 0 {
        return Vec::new();
    }
    let inner = deep(depth - 1, at + opening(0).len() as u32, routine);
    frame(at, &inner, &[], routine, &TO_THE_BODY)
}

#[test]
fn a_reading_counts_up_to_three_frames() {
    let read = |depth| read_framed(|routine| deep(depth, 0, routine), HANDLE_FINALLY);
    assert!(!read(u32::from(MAX_LINKED)));
    assert!(read(u32::from(MAX_LINKED) + 1));
}

#[test]
fn a_finally_body_is_read_as_its_handler_enters_it() {
    // jmp to itself. Only the handler reaches the body, which links a frame. The stub jumps back
    // over the `ret` to it
    let code = |routine| frame(0, &[0xeb, 0xfe], &LINK, routine, &[0xeb, 0xf1]);
    assert!(read_framed(code, HANDLE_FINALLY));
}

/// The body of the inner frame is reached first after the push of its continuation and then by a
/// jump that pushes none, from which its `ret` leaves the routine with the outer frame.
#[test]
fn a_way_that_pushed_nothing_into_a_finally_body_may_link() {
    let at = opening(0).len() as u32;
    let code = |routine| {
        // test ecx, ecx; jne to the other closing, which the stub of the inner frame ends
        let test = [0x85, 0xc9, 0x0f, 0x85, 0, 0, 0, 0];
        let inner_at = at + test.len() as u32;
        let inner = frame(inner_at, &[], &[], routine, &TO_THE_BODY);
        let body = inner.len() as u32 - 8;
        let around = |other: &[u8]| {
            let inner = [&test[..], &inner].concat();
            [
                frame(0, &inner, &[], routine, &TO_THE_BODY),
                RET.to_vec(),
                other.to_vec(),
            ]
            .concat()
        };
        let other_at = around(&[]).len() as u32;
        let jump_at = other_at + CLOSING.len() as u32;
        let other = [CLOSING.to_vec(), jump_to(jump_at, inner_at + body)].concat();
        let mut code = around(&other);
        let rel = other_at - inner_at;
        code[(inner_at - 4) as usize..inner_at as usize].copy_from_slice(&rel.to_le_bytes());
        code
    };
    assert!(read_framed(code, HANDLE_FINALLY));
}

#[test]
fn a_ret_that_no_stub_follows_leaves_the_routine_whatever_was_pushed() {
    let at = opening(0).len() as u32;
    let code = |routine| {
        // the outer frame around an inner one that is closed, followed by a push of the closing of
        // the outer one, as of an argument, and a `ret`
        let handler = 2 * at + CLOSING.len() as u32 + 5 + 1 + 1;
        let closing = handler + 5 + 2;
        [
            opening(START + handler),
            opening(START + handler),
            CLOSING.to_vec(),
            [&[0x68][..], &(START + closing).to_le_bytes()].concat(),
            // ret; nop, so that no stub follows the `ret`
            vec![0xc3, 0x90],
            jump_to(handler, routine),
            vec![0xeb, 0xf8],
            CLOSING.to_vec(),
            RET.to_vec(),
        ]
        .concat()
    };
    assert!(read_framed(code, HANDLE_FINALLY));
}

/// The least work of the parent budget with which the reading of `code` answers.
fn least_work(code: &[u8]) -> u64 {
    (0..100_000)
        .find(|&work| read_naming(code, None, work).is_ok())
        .unwrap()
}

#[test]
fn a_look_for_the_routine_of_a_handler_is_paid() {
    let decode = least_work(&[0x90, 0xc3]) - least_work(&[0xc3]);
    // a handler that is no stub, so the reading stops at the link after the look
    let looked = [opening(START), RET.to_vec()].concat();
    // `push eax` for `push ebp`: no opening and no look, so the `ret` is read
    let mut not_looked = looked.clone();
    not_looked[2] = 0x50;
    assert_eq!(
        least_work(&not_looked) + LOOK_WORK,
        least_work(&looked) + decode
    );
}

/// `mov eax, fs:[esi]`, and the same by `ds`, with the same length.
const LOAD_BY_FS: [u8; 3] = [0x64, 0x8b, 0x06];
const LOAD_BY_DS: [u8; 3] = [0x3e, 0x8b, 0x06];

/// Gives `ask` the flow of a routine with `frames` finally frames. It runs `apart`, which is a block
/// of its own, and the frames. Then it links another one, runs `linked` and takes it out.
fn with_frames<T>(
    frames: u32,
    apart: &[u8],
    linked: &[u8],
    ask: impl FnOnce(&PeView<'_>, &Flow) -> T,
) -> T {
    let write = |routine: u32| {
        // jmp to the next instruction
        let mut code = [apart, &[0xeb, 0]].concat();
        for _ in 0..frames {
            code.extend(frame(code.len() as u32, &[], &[], routine, &TO_THE_BODY));
        }
        // push dword fs:[0]
        code.extend([0x64, 0xff, 0x35, 0, 0, 0, 0]);
        code.extend(LINK);
        code.extend(linked);
        code.extend(UNLINK);
        code.extend(RET);
        code
    };
    let routine = write(0).len() as u32;
    let mut pe = Pe::new();
    pe.code(TEXT_RVA, &[write(routine), RET.to_vec()].concat());
    pe.export("@Unit1@Start$qqrv", TEXT_RVA);
    pe.export(HANDLE_FINALLY, TEXT_RVA + routine);
    let data = pe.build();
    let mut own = Budget::default();
    let image = PeView::parse(&data, &mut own).unwrap();
    let exports = ExportTable::parse(&image, &mut own).unwrap();
    let imports = ImportTable::parse(&image, &mut own).unwrap();
    let classes = ClassIndex::discover(&image, &mut own).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut own).unwrap();
    let mut budget = CfgBudget::new(&mut own, CfgLimits::default());
    let mut flows = FlowCache::new();
    let start = Va(u64::from(START));
    let options = FlowOptions::LOCATE;
    let flow = flows
        .get(&image, &index, &imports, start, options, &mut budget)
        .unwrap();
    assert_eq!(flow.exception_frames.len(), frames as usize);
    assert_ne!(flow.metrics.frame_orphans, 0);
    ask(&image, flow)
}

/// What it costs to look for a link that the routine of [`with_frames`] leaves, and the looks among
/// its frames.
fn looked(frames: u32, apart: &[u8], linked: &[u8]) -> (u64, u64) {
    with_frames(frames, apart, linked, |image, flow| {
        let mut own = Budget::default();
        let mut budget = CfgBudget::new(&mut own, CfgLimits::default());
        crate::LOOKED.set(0);
        let links = returns_linked(&mut budget, image, flow, &mut Walk::default());
        assert!(!links.unwrap());
        (budget.session_work(), crate::LOOKED.get())
    })
}

/// An instruction that goes through `fs` is looked for among all the frames of the flow, and each of
/// the two readings of its block pays one unit for four frames.
#[test]
fn the_looks_among_the_frames_are_paid() {
    for (frames, reads) in [(4, 200), (5, 200), (8, 200), (8, 400)] {
        let (paid, looks) = looked(frames, &[], &LOAD_BY_FS.repeat(reads));
        let (alone, few) = looked(frames, &[], &LOAD_BY_DS.repeat(reads));
        let (each, reads) = (u64::from(frames), reads as u64);
        assert!(looks - few >= each * reads, "{frames} {reads}");
        assert_eq!(
            paid - alone,
            2 * reads * each.div_ceil(4),
            "{frames} {reads}"
        );
    }
}

/// Each reading pays for the looks of a block before it decodes the block, where they are made.
#[test]
fn the_looks_among_the_frames_are_paid_before() {
    let reads = 7;
    let mut payments = Vec::new();
    with_frames(8, &[], &LOAD_BY_FS.repeat(reads), |image, flow| {
        let mut paid = 0;
        // A session with less than the next payment stops before it.
        for work in 0.. {
            let mut own = Budget::default();
            let limits = CfgLimits {
                session_work: work,
                ..CfgLimits::default()
            };
            let mut budget = CfgBudget::new(&mut own, limits);
            let links = returns_linked(&mut budget, image, flow, &mut Walk::default());
            if budget.session_work() != paid {
                payments.push(budget.session_work() - paid);
                paid = budget.session_work();
            }
            match links {
                Ok(links) => {
                    assert!(!links);
                    break;
                }
                Err(CfgError::Exhausted(CfgResource::SessionWork)) => {}
                Err(error) => panic!("{error:?}"),
            }
        }
    });
    // Besides the loads, the block has the push of the link, the link, what takes it out and the ret,
    // which is the only one without fs. Eight frames are two units.
    let reads = reads as u64;
    let (looks, decode) = (2 * (reads + 3), DECODE_WORK * (reads + 4));
    let before = payments.windows(2).filter(|pair| **pair == [looks, decode]);
    assert_eq!(before.count(), 2, "{payments:?}");
}

/// A block without the prefix of `fs` is read once and has no looks to pay for, and one with it is
/// read twice. Both readings pay for the bytes.
#[test]
fn a_block_without_fs_is_read_once() {
    let of = |code: &[u8]| looked(5, code, &[]).0;
    // mov eax, 65h; mov eax, 64h; and mov al, 65h; each with the jump that ends the block
    let (plain, named) = (of(&[0xb8, 0x65, 0, 0, 0]), of(&[0xb8, 0x64, 0, 0, 0]));
    assert_eq!(named - plain, 2 * DECODE_WORK + 2 * 2);
    assert_eq!(plain - of(&[0xb0, 0x65]), 2 * 3);
}
