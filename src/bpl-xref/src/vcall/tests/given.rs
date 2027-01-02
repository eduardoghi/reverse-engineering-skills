//! The calls through an object that the function keeps in an argument of the stack, whose address
//! a caller may give it in a register.

use super::received::Passing;
use super::typed::cast_to;
use super::*;

/// `push ebp; mov ebp, esp; mov [ebp+8], eax; mov dword ptr [edx], 5; mov eax, [ebp+8]`.
const KEPT: Code<'static> = Bytes(&[
    0x55, 0x8b, 0xec, 0x89, 0x45, 8, 0xc7, 2, 5, 0, 0, 0, 0x8b, 0x45, 8,
]);
/// `pop ebp; ret`.
const LEAVE: Code<'static> = Bytes(&[0x5d, 0xc3]);
/// `push 0`, then `mov edx, esp`, `lea edx, [esp+4]` or nothing, and `pop ecx; ret`.
const TO_THE_ARGUMENT: Code<'static> = Bytes(&[0x6a, 0, 0x8b, 0xd4]);
const PAST_IT: Code<'static> = Bytes(&[0x6a, 0, 0x8d, 0x54, 0x24, 4]);
const TO_NOTHING: Code<'static> = Bytes(&[0x6a, 0]);
const TAKES_IT: Code<'static> = Bytes(&[0x59, 0xc3]);

/// Calls `to` with a leaf in EAX and `given` before the call.
fn passes(made: &mut Passing, given: Code<'static>, to: u32) {
    let [load, of, cast, ..] = cast_to(made.app.leaf.cell, made.cast);
    let pieces = [load, of, cast, given, Call(to), TAKES_IT];
    made.app.function(&pieces);
}

/// `no-alias` says that the write through EDX does not reach the argument, and a caller shows that
/// it does.
#[test]
fn a_pointer_to_an_argument_takes_the_type_of_it_away() {
    let of = |given| {
        let mut made = Passing::new();
        let (start, site) = made.unnamed(&[KEPT, TABLE, BY_EDX, LEAVE]);
        for given in given {
            passes(&mut made, given, start);
        }
        made.answer(site).level
    };
    assert_eq!(of(vec![TO_NOTHING]), "conditional");
    assert_eq!(of(vec![PAST_IT]), "conditional");
    assert_eq!(of(vec![TO_THE_ARGUMENT]), "candidate");
    assert_eq!(of(vec![TO_NOTHING, TO_THE_ARGUMENT]), "candidate");
}

/// The same when the function only hands the object on, to one that has no argument.
#[test]
fn a_pointer_to_an_argument_takes_the_type_of_what_is_handed_on() {
    let of = |given, keeps: Code<'static>| {
        let mut made = Passing::new();
        let (last, site) = made.unnamed(&[TABLE, BY_EDX, RET]);
        let (start, _) = made.unnamed(&[keeps, Call(last), LEAVE]);
        passes(&mut made, given, start);
        made.answer(site).level
    };
    assert_eq!(of(TO_NOTHING, KEPT), "conditional");
    assert_eq!(of(PAST_IT, KEPT), "conditional");
    assert_eq!(of(TO_THE_ARGUMENT, KEPT), "candidate");
    // The function gives the other one the address of its own argument, which that one leaves alone.
    let hands = Bytes(&[
        0x55, 0x8b, 0xec, 0x89, 0x45, 8, 0xc7, 2, 5, 0, 0, 0, 0x8b, 0x45, 8, 0x8b, 0xd4,
    ]);
    assert_eq!(of(TO_NOTHING, hands), "conditional");
    // push ebp; mov dword ptr [edx], 5. The object stays in EAX.
    let stays = Bytes(&[0x55, 0xc7, 2, 5, 0, 0, 0]);
    assert_eq!(of(TO_THE_ARGUMENT, stays), "conditional");
}

/// The levels of the two calls of a function that keeps the object in two arguments, writes through
/// EDX and calls through each one, asked together and alone, with `given` before the call to it.
fn of_two(given: Code<'static>, body: [Code<'static>; 2]) -> [&'static str; 2] {
    let mut made = Passing::new();
    // push ebp; mov ebp, esp; mov [ebp+8], eax; mov [ebp+12], eax
    let keeps = Bytes(&[0x55, 0x8b, 0xec, 0x89, 0x45, 8, 0x89, 0x45, 12]);
    let [before, between] = body;
    // mov eax, [ebp+12]
    let second = Bytes(&[0x8b, 0x45, 12]);
    let pieces = [
        keeps, before, TABLE, BY_EDX, between, second, TABLE, BY_EDX, LEAVE,
    ];
    let (start, _) = made.unnamed(&pieces);
    let [load, of, cast, ..] = cast_to(made.app.leaf.cell, made.cast);
    // pop ecx; pop ecx; ret
    let takes = Bytes(&[0x59, 0x59, 0xc3]);
    made.app
        .function(&[load, of, cast, given, Call(start), takes]);
    let first = start + (9 + size(&before) + size(&TABLE)) as u32;
    let other = first + (size(&BY_EDX) + size(&between) + 3 + size(&TABLE)) as u32;
    let file = made.app.package.build();
    let sites = [first, other];
    let both = ask(&[&file], &sites, &VcallOptions::default()).answers;
    let alone = sites.map(|site| made.answer(site).level);
    for (both, alone) in both.into_iter().zip(alone) {
        assert_eq!(both.unwrap().level, alone);
    }
    alone
}

/// The bytes of a piece that has no address.
fn size(piece: &Code<'_>) -> usize {
    match piece {
        Bytes(bytes) | Site(bytes) => bytes.len(),
        _ => unreachable!("a piece with an address"),
    }
}

/// The caller changes one argument, and the call through the other one keeps its class, with both
/// asked in one run or each one alone.
#[test]
fn a_pointer_to_an_argument_leaves_the_type_of_another_one() {
    // mov dword ptr [edx], 5; mov eax, [ebp+8]
    let writes = Bytes(&[0xc7, 2, 5, 0, 0, 0, 0x8b, 0x45, 8]);
    let nothing = Bytes(&[]);
    // push 0; push 0, with lea edx, [esp] or [esp+4], and push 0 with one that is past both.
    let first = Bytes(&[0x6a, 0, 0x6a, 0, 0x8d, 0x14, 0x24]);
    let second = Bytes(&[0x6a, 0, 0x6a, 0, 0x8d, 0x54, 0x24, 4]);
    let past = Bytes(&[0x6a, 0, 0x6a, 0, 0x8d, 0x54, 0x24, 8]);
    let of = |given| of_two(given, [writes, nothing]);
    assert_eq!(of(first), ["candidate", "conditional"]);
    assert_eq!(of(second), ["conditional", "candidate"]);
    assert_eq!(of(past), ["conditional"; 2]);
}

/// Only a write on the way to the load counts, and not one after it or before the argument has
/// the object.
#[test]
fn a_write_past_the_load_leaves_its_type() {
    // push 0; push 0, with lea edx, [esp] or [esp+4]
    let first = Bytes(&[0x6a, 0, 0x6a, 0, 0x8d, 0x14, 0x24]);
    let second = Bytes(&[0x6a, 0, 0x6a, 0, 0x8d, 0x54, 0x24, 4]);
    let nothing = Bytes(&[]);
    // mov eax, [ebp+8]; mov dword ptr [edx], 5
    let after = Bytes(&[0x8b, 0x45, 8, 0xc7, 2, 5, 0, 0, 0]);
    assert_eq!(of_two(first, [after, nothing]), ["conditional"; 2]);
    let changed = of_two(second, [after, nothing]);
    assert_eq!(changed, ["conditional", "candidate"]);
    // mov ecx, eax; mov dword ptr [edx], 5; mov [ebp+8], ecx; mov eax, [ebp+8]
    let again = Bytes(&[
        0x8b, 0xc8, 0xc7, 2, 5, 0, 0, 0, 0x89, 0x4d, 8, 0x8b, 0x45, 8,
    ]);
    assert_eq!(of_two(first, [again, nothing]), ["conditional"; 2]);
}

/// The caller may give the address in the stack. What it writes over the place of it before the
/// call, or may write over it, is not there for the callee.
#[test]
fn a_pointer_that_comes_in_the_stack_takes_the_type_away() {
    let of = |given: &'static [u8]| {
        let mut made = Passing::new();
        // push ebp; mov ebp, esp; mov [ebp+8], eax; mov edx, [ebp+12]; mov dword ptr [edx], 5;
        // mov eax, [ebp+8]
        let writes = Bytes(&[
            0x55, 0x8b, 0xec, 0x89, 0x45, 8, 0x8b, 0x55, 12, 0xc7, 2, 5, 0, 0, 0, 0x8b, 0x45, 8,
        ]);
        let (start, site) = made.unnamed(&[writes, TABLE, BY_EDX, LEAVE]);
        let [load, of, cast, ..] = cast_to(made.app.leaf.cell, made.cast);
        // pop ecx; pop ecx; ret
        let takes = Bytes(&[0x59, 0x59, 0xc3]);
        let pieces = [load, of, cast, Bytes(given), Call(start), takes];
        made.app.function(&pieces);
        made.answer(site).level
    };
    // lea ecx, [esp-8]; push ecx; push 0
    assert_eq!(of(&[0x8d, 0x4c, 0x24, 0xf8, 0x51, 0x6a, 0]), "candidate");
    // The same, and mov dword ptr [esp+4], 0
    const OVER: &[u8] = &[
        0x8d, 0x4c, 0x24, 0xf8, 0x51, 0x6a, 0, 0xc7, 0x44, 0x24, 4, 0, 0, 0, 0,
    ];
    assert_eq!(of(OVER), "conditional");
    // The same, and mov dword ptr [ebx], 0
    const UNKNOWN: &[u8] = &[0x8d, 0x4c, 0x24, 0xf8, 0x51, 0x6a, 0, 0xc7, 3, 0, 0, 0, 0];
    assert_eq!(of(UNKNOWN), "conditional");
    // push 0; push 0; lea ecx, [esp]; push ecx; pop ecx
    const GONE: &[u8] = &[0x6a, 0, 0x6a, 0, 0x8d, 0x0c, 0x24, 0x51, 0x59];
    assert_eq!(of(GONE), "conditional");
}

/// The function says the class itself, and only the address is of its caller. A quota that ends the
/// reading of that one takes the class away, and the report counts the call.
#[test]
fn a_caller_that_a_quota_hides_leaves_no_type() {
    let of = |writes: u32, given: Code<'static>| {
        let mut made = Passing::new();
        let (last, site) = made.unnamed(&[TABLE, BY_EDX, RET]);
        let [load, of, cast, ..] = cast_to(made.app.leaf.cell, made.cast);
        let enter = Bytes(&[0x55, 0x8b, 0xec]);
        // mov [ebp+8], eax; mov edx, [ebp+12]; mov dword ptr [edx], 5; mov eax, [ebp+8]
        let keeps = Bytes(&[
            0x89, 0x45, 8, 0x8b, 0x55, 12, 0xc7, 2, 5, 0, 0, 0, 0x8b, 0x45, 8,
        ]);
        let (start, _) = made.unnamed(&[enter, load, of, cast, keeps, Call(last), LEAVE]);
        // mov [variable], esp
        let variables = (0..writes).flat_map(|at| {
            let [a, b, c, d] = (0x41_0000 + 4 * at).to_le_bytes();
            [0x89, 0x25, a, b, c, d]
        });
        let variables: Vec<_> = variables.collect();
        let takes = Bytes(&[0x59, 0x59, 0xc3]);
        made.app
            .function(&[Bytes(&variables), given, Call(start), takes]);
        let file = made.app.package.build();
        let run = ask(&[&file], &[site], &VcallOptions::default());
        let level = run.answers[0].as_ref().unwrap().level;
        (level, run.report.unread.sites)
    };
    // push 0; push 0, and lea ecx, [esp-8]; push ecx; push 0
    let nothing = Bytes(&[0x6a, 0, 0x6a, 0]);
    let argument = Bytes(&[0x8d, 0x4c, 0x24, 0xf8, 0x51, 0x6a, 0]);
    assert_eq!(of(0, nothing), ("conditional", 0));
    assert_eq!(of(0, argument), ("candidate", 0));
    assert_eq!(of(1_200, nothing), ("candidate", 1));
}

/// A write in the frame of the function itself, by an index that has a number, is through no address
/// that a caller gives.
#[test]
fn a_write_by_an_index_in_the_own_frame_leaves_the_type() {
    let mut made = Passing::new();
    // push ebp; mov ebp, esp; sub esp, 8; mov [ebp+8], eax; mov ecx, 1;
    // mov dword ptr [ebp+4*ecx-8], 5; mov eax, [ebp+8]
    let writes = Bytes(&[
        0x55, 0x8b, 0xec, 0x83, 0xec, 8, 0x89, 0x45, 8, 0xb9, 1, 0, 0, 0, 0xc7, 0x44, 0x8d, 0xf8,
        5, 0, 0, 0, 0x8b, 0x45, 8,
    ]);
    // mov esp, ebp; pop ebp; ret
    let leave = Bytes(&[0x8b, 0xe5, 0x5d, 0xc3]);
    let (start, site) = made.unnamed(&[writes, TABLE, BY_EDX, leave]);
    let [load, of, cast, ..] = cast_to(made.app.leaf.cell, made.cast);
    // lea ecx, [esp]; push ecx; push 0, and pop ecx; pop ecx; ret
    let given = Bytes(&[0x8d, 0x0c, 0x24, 0x51, 0x6a, 0]);
    let takes = Bytes(&[0x59, 0x59, 0xc3]);
    let pieces = [load, of, cast, given, Call(start), takes];
    made.app.function(&pieces);
    assert_eq!(made.answer(site).level, "conditional");
}

/// The write and the load are in blocks of their own, neither of them the first one, also with the
/// write in one of two paths or in a loop.
#[test]
fn a_write_in_another_block_takes_the_type_away() {
    let of = |given, body: Code<'static>| {
        let mut made = Passing::new();
        // push ebp; mov ebp, esp; mov [ebp+8], eax; jmp to the next one
        let keeps = Bytes(&[0x55, 0x8b, 0xec, 0x89, 0x45, 8, 0xeb, 0]);
        let loads = Bytes(&[0x8b, 0x45, 8]);
        let (start, site) = made.unnamed(&[keeps, body, loads, TABLE, BY_EDX, LEAVE]);
        passes(&mut made, given, start);
        made.answer(site).level
    };
    // mov dword ptr [edx], 5; jmp to the next one
    let straight = Bytes(&[0xc7, 2, 5, 0, 0, 0, 0xeb, 0]);
    // test ecx, ecx; je past the next one; mov dword ptr [edx], 5
    let one_path = Bytes(&[0x85, 0xc9, 0x74, 6, 0xc7, 2, 5, 0, 0, 0]);
    // mov dword ptr [edx], 5; dec ecx; jne to the first one
    let in_a_loop = Bytes(&[0xc7, 2, 5, 0, 0, 0, 0x49, 0x75, 0xf7]);
    for body in [straight, one_path, in_a_loop] {
        assert_eq!(of(TO_THE_ARGUMENT, body), "candidate");
        assert_eq!(of(PAST_IT, body), "conditional");
        assert_eq!(of(TO_NOTHING, body), "conditional");
    }
}

/// The value that an argument had goes with its supposition to another place of the frame.
#[test]
fn a_value_that_was_in_an_argument_is_denied_where_it_goes() {
    let of = |given, moves: Code<'static>| {
        let mut made = Passing::new();
        let keeps = Bytes(&[0x55, 0x8b, 0xec, 0x51, 0x89, 0x45, 8]);
        // mov eax, [ebp-4]
        let loads = Bytes(&[0x8b, 0x45, 0xfc]);
        // pop ecx; pop ebp; ret
        let leave = Bytes(&[0x59, 0x5d, 0xc3]);
        let (start, site) = made.unnamed(&[keeps, moves, loads, TABLE, BY_EDX, leave]);
        passes(&mut made, given, start);
        made.answer(site).level
    };
    // mov dword ptr [edx], 5; mov ecx, [ebp+8]; mov [ebp-4], ecx, and the same with the write last.
    let after = Bytes(&[0xc7, 2, 5, 0, 0, 0, 0x8b, 0x4d, 8, 0x89, 0x4d, 0xfc]);
    let before = Bytes(&[0x8b, 0x4d, 8, 0x89, 0x4d, 0xfc, 0xc7, 2, 5, 0, 0, 0]);
    assert_eq!(of(TO_THE_ARGUMENT, after), "candidate");
    assert_eq!(of(TO_THE_ARGUMENT, before), "conditional");
    assert_eq!(of(PAST_IT, after), "conditional");
}
