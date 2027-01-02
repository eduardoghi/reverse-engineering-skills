//! What the writes with more than one place do to the exception records of small programs.
//!
//! `FRAME OPEN` puts a record 40 bytes below the EBP of the function, at ESP. Its handler is at -36
//! and its EBP at -32, and the locals above it start at -28.

use super::exposure::blocks;
use super::frame::Paid;
use super::records::{found, found_in, found_within};
use crate::dataflow::Sets;
use crate::dataflow::domain::{EAX, ECX};
use crate::dataflow::left::{Left, Put, Received, Write};
use crate::dataflow::records::{self, Found, record_ceiling};
use crate::dataflow::solve::{self, Unmetered, VisitOrder};
use crate::dataflow::transfer::Op;

/// Where the record that `FRAME OPEN` leaves is, and its end, from the EBP of the function.
const RECORD: i32 = -40;
const END: i32 = -28;
/// `mov [ecx], eax`.
const BY_ECX: &str = "8901";

/// Whether the handler and the EBP of some record change in the blocks `parts`, one after the other.
fn changes(parts: &[&str], handler: &str) -> (bool, bool) {
    let found = after(parts, handler, Left::NOTHING);
    (found.handler.is_some(), !found.frames.is_empty())
}

/// What is found in the blocks `parts`, one after the other, when every callee leaves `left`.
fn after(parts: &[&str], handler: &str, left: Left) -> Found {
    either_way(parts, &|parts| found(parts, handler, left).unwrap())
}

/// The same in the blocks `texts`, with the ways of `edges`.
fn searched(texts: &[&str], edges: &[Vec<(u32, bool)>], left: Left) -> Found {
    either_way(texts, &|texts| found_within(texts, edges, left).unwrap())
}

/// What `of` finds in `texts`, which is the same after a write that makes the search look for the
/// places of every other one.
fn either_way(texts: &[&str], of: &dyn Fn(&[&str]) -> Found) -> Found {
    let found = of(texts);
    let loose: Vec<_> = texts.iter().map(|text| loosened(text)).collect();
    let again = of(&loose.iter().map(String::as_str).collect::<Vec<_>>());
    assert_eq!(
        found.handler.is_some(),
        again.handler.is_some(),
        "{texts:?}"
    );
    assert_eq!(found.frames, again.frames, "{texts:?}");
    found
}

/// `text` with a write by a pointer of two places after `FRAME`, far below every record. The registers
/// that it uses go back to what they had.
fn loosened(text: &str) -> String {
    let write = format!("FRAME 51 52 {} {BY_ECX} 5a 59", either(-400, -390));
    text.replace("FRAME", &write)
}

/// The same for a record that `text` runs with.
fn while_linked(text: &str) -> (bool, bool) {
    changes(&["FRAME OPEN", text], "90")
}

fn dword(number: i32) -> String {
    let bytes = number.to_le_bytes();
    bytes.map(|byte| format!("{byte:02x}")).concat()
}

/// `lea ecx, [ebp+low]`, `lea edx, [ebp+high]` and `cmovz ecx, edx`.
fn either(low: i32, high: i32) -> String {
    format!("8d8d{} 8d95{} 0f44ca", dword(low), dword(high))
}

/// A pointer that has one of two places changes the records at both and between them.
#[test]
fn a_pointer_of_two_places_goes_to_each() {
    let of = |low, high| while_linked(&format!("{} {BY_ECX}", either(low, high)));
    assert_eq!(of(-28, -20), (false, false));
    assert_eq!(of(-60, -44), (false, false));
    assert_eq!(of(-36, -20), (true, true));
    assert_eq!(of(-60, -40), (true, false));
    assert_eq!(of(-32, -20), (false, true));
    // Each place comes by a path of its own.
    let edges = [
        vec![(1, false), (2, false), (4, true)],
        vec![(3, false)],
        vec![(3, false)],
        vec![],
        vec![],
    ];
    let of = |one: i32, other: i32| {
        let [one, other] = [one, other].map(|at| format!("8d8d{}", dword(at)));
        let texts = ["FRAME OPEN", &one, &other, BY_ECX, "90"];
        let found = searched(&texts, &edges, Left::NOTHING);
        found.handler.is_some()
    };
    assert!(of(-36, -20));
    assert!(!of(-28, -20));
}

/// What the code says of a number bounds the place, and the bytes next to the record stay out.
#[test]
fn a_number_that_the_code_bounds_bounds_the_place() {
    // ESI has the number, and nothing is known of any register before.
    for (name, text, low, high) in [
        ("movzx esi, cl", "0fb6f1", 0, 255),
        ("movzx esi, cx", "0fb7f1", 0, 65535),
        ("movsx esi, cl", "0fbef1", -128, 127),
        ("and esi, 31", "83e61f", 0, 31),
        ("and esi, ecx, of a movzx", "0fb6c9 21ce", 0, 255),
        ("shr esi, 27", "c1ee1b", 0, 31),
        ("movzx, shr esi, 2", "0fb6f1 c1ee02", 0, 63),
        ("movzx, sar esi, 2", "0fb6f1 c1fe02", 0, 63),
        ("movzx, shl esi, 2", "0fb6f1 c1e602", 0, 1020),
        ("movzx, inc", "0fb6f1 46", 1, 256),
        ("movzx, dec", "0fb6f1 4e", -1, 254),
        ("movzx, add esi, 5", "0fb6f1 83c605", 5, 260),
        ("movzx, sub esi, 5", "0fb6f1 83ee05", -5, 250),
        ("movzx, lea esi, [esi*2+3]", "0fb6f1 8d347503000000", 3, 513),
        ("movzx, or esi, 256", "0fb6f1 81ce00010000", 256, 511),
        ("movzx, xor esi, 3", "0fb6f1 83f603", 0, 255),
        ("movzx esi, cl; mov si, dx", "0fb6f1 6689d6", 0, 65535),
        ("movzx ebx, mov esi, ebx", "0fb6d9 89de", 0, 255),
        // The code of the older compilers for a movzx, `xor ecx, ecx; mov cl, dl; mov esi, ecx`
        ("xor, mov cl, dl", "31c9 88d1 89ce", 0, 255),
        ("xor, mov ch, dl", "31c9 88d5 89ce", 0, 65280),
        ("xor, mov cx, dx", "31c9 6689d1 89ce", 0, 65535),
        ("movzx ecx, cx; mov cl, dl", "0fb7c9 88d1 89ce", 0, 65535),
        (
            "and ecx, 1; add ecx, 300; mov cl, dl",
            "83e101 81c12c010000 88d1 89ce",
            256,
            511,
        ),
        ("two of them", "0fb6f1 0fb7d2 0f44f2", 0, 65535),
    ] {
        // mov [ebp+esi+disp], al
        let of = |disp: i32| {
            let (handler, frame) = while_linked(&format!("{text} 888435{}", dword(disp)));
            handler || frame
        };
        assert!(!of(RECORD - 1 - high), "{name} below");
        assert!(of(RECORD - high), "{name} at its start");
        assert!(of(END - 1 - low), "{name} at its end");
        assert!(!of(END - low), "{name} above");
    }
}

/// An index of any value takes an address of the frame anywhere, and one over any other address says
/// nothing.
#[test]
fn an_index_that_nothing_bounds_goes_anywhere() {
    let any = (true, true);
    for (text, expected) in [
        // mov [ebp+esi+64], al, and the same over EBX
        ("88843540000000", any),
        ("88843340000000", (false, false)),
        // lea ecx, [ebp-20]; add ecx, esi
        ("8d4dec 01f1 8901", any),
        // lea ecx, [ebp-20]; sub ecx, esi
        ("8d4dec 29f1 8901", any),
        // mov ecx, esi; add ecx, ebp
        ("89f1 01e9 8901", any),
        // lea ecx, [ebp-20]; sub esi, ecx, the bytes between two addresses
        ("8d4dec 29ce 8906", (false, false)),
        // lea ecx, [ebp-16]; and ecx, -16, and with lea ecx, [ebp-20]; and ecx, 15
        ("8d4df0 83e1f0 8901", (false, true)),
        ("8d4dec 83e10f 8901", (false, false)),
        // lea ecx, [ebp-20]; xor esi, esi; sub esi, ecx; neg esi; mov [esi], eax
        ("8d4dec 31f6 29ce f7de 8906", any),
        // lea ecx, [ebp-20]; and ecx, 0xffffff, which may leave it as it is, and with 0xffff
        ("8d4dec 81e1ffffff00 8901", any),
        ("8d4dec 81e1ffff0000 8901", (false, false)),
        // lea ecx, [ebp-20]; lea ecx, [ecx*2]; shr ecx, 1
        ("8d4dec 8d0c4d00000000 d1e9 8901", any),
        // bts [ebp-20], esi, and with esi of a movzx
        ("0fab75ec", any),
        ("0fb6f1 0fab75ec", (false, false)),
        // bts [ebp-72], esi, whose last bit is in the dword at -44, and at -40
        ("0fb6f1 0fab75b8", (false, false)),
        ("0fb6f1 0fab75b9", (true, false)),
        // The bytes between two addresses are no address.
        // lea ecx, [ebp-20], or [ebp-60] by the flags; lea edx, [ebp-60]; sub ecx, edx; mov [ecx], eax
        ("8d4dec 8d55c4 0f44ca 29d1 8901", (false, false)),
    ] {
        assert_eq!(while_linked(text), expected, "{text}");
    }
}

/// A sum starts again past what a register holds, so two large numbers may leave the place as it was.
#[test]
fn a_sum_that_starts_again_goes_anywhere() {
    let of = |high, sums: &str| while_linked(&format!("{} {sums} {BY_ECX}", either(-28, high)));
    // add ecx, 0x80000000, twice, and add ecx, 0x7fffffff, twice, with add ecx, 2
    for sums in [
        "81c100000080 81c100000080",
        "81c1ffffff7f 81c1ffffff7f 83c102",
        // sub ecx, 0x80000000, twice, and lea ecx, [ecx-0x80000000], twice
        "81e900000080 81e900000080",
        "8d8900000080 8d8900000080",
        // add ecx, 0x7ffffff0, twice, and add ecx, 32
        "81c1f0ffff7f 81c1f0ffff7f 83c120",
    ] {
        assert_eq!(of(-36, sums), (true, true), "{sums}");
    }
    // add ecx, 4; sub ecx, 4
    assert_eq!(of(-20, "83c104 83e904"), (false, false));
    assert_eq!(of(-36, "83c104 83e904"), (true, true));
}

/// `rep stosd` goes up from EDI as many times as ECX may say.
#[test]
fn a_repeated_store_goes_up_as_far_as_its_count() {
    for (text, expected) in [
        // lea edi, [ebp-60]
        ("8d7dc4 f3ab", (true, true)),
        // lea edi, [ebp-28], above the record
        ("8d7de4 f3ab", (false, false)),
        // and ecx, 5, and ecx, 6 and ecx, 7
        ("83e105 8d7dc4 f3ab", (false, false)),
        ("83e107 8d7dc4 f3ab", (true, false)),
        // `mov [edi], eax` after it
        ("83e101 8d7dc0 f3ab 8907", (false, false)),
        ("83e107 8d7dc0 f3ab 8907", (true, false)),
        // lea edi, [ebp-1000], 508 bytes and 1016 bytes at most, and a count that may be negative
        ("83e17f 8dbd18fcffff f3ab", (false, false)),
        ("0fb6c9 8dbd18fcffff f3ab", (true, true)),
        ("0fbec9 8dbd18fcffff f3ab", (true, true)),
    ] {
        assert_eq!(while_linked(text), expected, "{text}");
    }
}

/// EDI after a repeated store is as far up as its count may take it.
#[test]
fn a_repeated_store_moves_its_pointer() {
    // mov edi, ecx; and ecx, 3; rep stosd, and mov [edi], eax or mov [edi+4], eax
    let of = |write: &str| {
        let text = format!("{} 89cf 83e103 f3ab {write}", either(-60, -56));
        while_linked(&text)
    };
    assert_eq!(of("8907"), (false, false));
    assert_eq!(of("894704"), (true, false));
}

/// A handler starts below its own record, so what it writes by ESP reaches the one outside only when
/// it says so.
#[test]
fn a_handler_writes_by_an_esp_below_its_record() {
    // The inner record is 12 bytes below the outer one.
    let of = |handler: &str| changes(&["FRAME OPEN", "OPEN", "90"], handler);
    for (handler, expected) in [
        // push eax; mov [esp-4], eax
        ("50", (false, false)),
        ("894424fc", (false, false)),
        // mov [esp+8], eax and mov [esp+12], eax
        ("89442408", (false, false)),
        ("8944240c", (true, false)),
        // add esp, 12; push eax, and with 16
        ("83c40c 50", (false, false)),
        ("83c410 50", (true, false)),
        // pop eax, three times and four, and lea esp, [esp+12] and lea esp, [esp+16]
        ("58 58 58 50", (false, false)),
        ("58 58 58 58 50", (true, false)),
        ("8d64240c 50", (false, false)),
        ("8d642410 50", (true, false)),
        // The callee writes from its return address down.
        ("83c40c known", (false, false)),
        ("83c410 known", (true, false)),
        // push 0; ret, a jump, leaves ESP where it was.
        ("83c40c 6a00 c3", (false, false)),
        // A callee that removes any number of bytes leaves the outer record there.
        ("lost 50", (false, false)),
        ("lost 890424", (true, false)),
    ] {
        assert_eq!(of(handler), expected, "{handler}");
    }
}

/// A constructor links a record on one of its paths, below the ESP of the other one, and then the
/// function opens its own at two places. A handler starts below that one, and so below the record
/// outside it by the size of one, on each path.
#[test]
fn a_handler_is_as_far_below_the_record_outside_as_its_own() {
    let of = |handler: &str, after: &str| {
        let texts = ["FRAME", "50 50 OPEN", "OPEN", handler, after, "90", "90"];
        let edges = [
            vec![(1, false), (2, false)],
            vec![(2, false), (6, true)],
            vec![(5, false), (3, true)],
            vec![(4, false), (6, true)],
            vec![],
            vec![],
            vec![],
        ];
        let found = searched(&texts, &edges, Left::NOTHING);
        found.handler.is_some()
    };
    // add esp, 12, and add esp, 16, before a call
    assert!(!of("83c40c known OPEN", "90"));
    assert!(of("83c410 known OPEN", "90"));
    // It opens a record of its own, and then `mov [esp-4], eax` or `mov [esp+4], eax`
    assert!(!of("OPEN", "894424fc"));
    assert!(of("OPEN", "89442404"));
    // The same when nothing says where the function opens its own, by `lost; push 0; push 0`
    let of = |handler: &str| {
        let found = after(
            &["FRAME OPEN", "lost 6a00 6a00 OPEN", "90"],
            handler,
            Left::NOTHING,
        );
        found.handler.is_some()
    };
    assert!(!of("83c40c known"));
    assert!(of("83c410 known"));
}

/// The body of a try/finally ends with `ret` or with `pop eax; jmp eax`. What the RTL runs goes back to
/// it there, and only the code that ran into the body goes on in the function.
#[test]
fn a_handler_goes_on_only_by_what_it_pushes() {
    // The block that follows starts with add esp and has push eax.
    let of = |ends: &str, more: u8| {
        let after = format!("83c4{more:02x} 50");
        let texts = ["FRAME OPEN", "OPEN", "90", ends, "90", &after];
        let edges = [
            vec![(1, false), (4, true)],
            vec![(2, false), (3, true)],
            vec![],
            vec![(5, false)],
            vec![],
            vec![],
        ];
        let found = searched(&texts, &edges, Left::NOTHING);
        found.handler.is_some()
    };
    for ends in ["c3", "58 ffe0", "6a00 59 c3"] {
        assert!(!of(ends, 16), "{ends}");
    }
    // push 0; ret, and push 0; pop eax; jmp eax
    for ends in ["6a00 c3", "6a00 58 ffe0"] {
        assert!(!of(ends, 12), "{ends}");
        assert!(of(ends, 16), "{ends}");
    }
    // mov [esp], eax; ret, and add esp, 4; ret, by what is above
    assert!(!of("890424 c3", 8));
    assert!(of("890424 c3", 12));
    assert!(of("83c404 c3", 12));
    // pop eax; nop, with no end of a finally body
    assert!(of("58 90", 12));
}

/// A `ret` that is the end of a finally body only on one of the paths to it can go to what the other
/// one pushed.
#[test]
fn a_handler_that_pushes_on_one_path_can_go_on() {
    // The `ret` comes after one of the two ways, and then add esp, 16; push eax.
    let of = |ways: [&str; 2]| {
        let texts = [
            "FRAME OPEN",
            "OPEN",
            "90",
            "90",
            "90",
            ways[0],
            ways[1],
            "c3",
            "83c410 50",
        ];
        let edges = [
            vec![(1, false), (4, true)],
            vec![(2, false), (3, true)],
            vec![],
            vec![(5, false), (6, false)],
            vec![],
            vec![(7, false)],
            vec![(7, false)],
            vec![(8, false)],
            vec![],
        ];
        let found = searched(&texts, &edges, Left::NOTHING);
        found.handler.is_some()
    };
    assert!(!of(["90", "90"]));
    // push 0
    assert!(of(["6a00", "90"]));
    assert!(of(["90", "6a00"]));
}

/// ESP after a callee that removes nobody knows how much is not above a record that is linked.
#[test]
fn a_callee_that_loses_esp_leaves_the_record() {
    // push 0; push 0
    assert_eq!(while_linked("6a00 6a00 lost 50"), (false, false));
    // mov [esp], eax
    assert_eq!(while_linked("6a00 6a00 lost 890424"), (true, false));
    // sub esp, 8; mov [esp], eax; mov [esp+4], eax, in the room below it, and mov [esp+8], eax
    let room = |write: &str| while_linked(&format!("6a00 6a00 lost 83ec08 {write}"));
    assert_eq!(room("890424 89442404"), (false, false));
    assert_eq!(room("89442408"), (true, false));
    // The caller removes the arguments, and nothing goes above the record by `add esp, 8; push eax`
    assert_eq!(while_linked("6a00 6a00 lost 83c408 50"), (false, false));
    // ESP that was above the record goes on there, by `lea esp, [ebp-20]`, the callee and `push eax`
    assert_eq!(while_linked("8d65ec lost 50"), (true, true));
    assert_eq!(while_linked("8d65d8 lost 50"), (false, false));
    // The same with and esp, -16, which takes at most 15 bytes
    assert_eq!(while_linked("8d65ec 83e4f0 50"), (true, true));
    assert_eq!(while_linked("8d65ec 83e4f0 known"), (true, true));
    assert_eq!(while_linked("83e4f0 50 known"), (false, false));
    // sub esp, ecx, the room of a local, and add esp, ecx
    assert_eq!(while_linked("29cc 50 known"), (false, false));
    assert_eq!(while_linked("01cc 50"), (true, true));
    // The path without sub esp, 8 has no room for `mov [esp], eax`
    let of = |write: &str| {
        let texts = ["FRAME OPEN", "lost", "83ec08", write, "90"];
        let edges = [
            vec![(1, false), (4, true)],
            vec![(2, false), (3, false)],
            vec![(3, false)],
            vec![],
            vec![],
        ];
        let found = searched(&texts, &edges, Left::NOTHING);
        found.handler.is_some()
    };
    assert!(of("890424"));
    assert!(!of("50"));
    // mov ecx, esp; mov [ecx-4], eax, by a register that says nothing of what is linked
    assert_eq!(while_linked("6a00 lost 89e1 8941fc"), (true, true));
}

/// Where ESP is not known, a word that the block pushed is the one that it takes back and the one
/// that a callee receives, and not another address that the function pushed.
#[test]
fn a_word_that_the_block_pushed_is_the_one_that_it_takes_back() {
    // ECX has an address that may be of the record, and then one of a local, by lea ecx, [ebp-24].
    let of = |local: &str, pushes: &str| {
        let text = format!(
            "lost {} 51 lost {local} {pushes} {BY_ECX}",
            either(-36, -20)
        );
        while_linked(&text).0
    };
    for (pushes, expected) in [
        // push ecx; xor ecx, ecx; pop ecx
        ("51 31c9 59", false),
        // push 0 and pop edx, and mov ecx, [esp+4]
        ("51 6a00 5a 59", false),
        ("51 6a00 8b4c2404", false),
        // mov esi, [eax] and mov [eax], esi, which are not of the frame
        ("51 8b30 59", false),
        ("51 8930 59", false),
        // Three pushes over it, and four
        ("51 6a00 6a00 6a00 8b4c240c", false),
        ("51 6a00 6a00 6a00 6a00 8b4c2410", true),
        ("51 6a00 6a00 6a00 6a00 5a 5a 5a 5a 59", true),
        // A word that the block did not push, or that is not one of them
        ("59", true),
        ("51 59 59", true),
        ("51 8b4c2402", true),
        ("51 8b4c24fc", true),
        // What may change it, by a callee, by mov [esp], esi, xchg [esp], esi, add [esp], esi and by
        // mov [ebp-60], esi
        ("51 known 59", true),
        ("51 893424 59", true),
        ("51 873424 59", true),
        ("51 013424 59", true),
        ("51 8975c4 59", true),
        // push cx; pop ecx, add esp, 4; push eax; pop ecx and sub esp, 4; pop ecx
        ("51 6651 59", true),
        ("51 51 83c404 59", true),
        ("51 83ec04 59", true),
        ("51 8d642400 59", true),
        // pop ax; pop ecx
        ("51 51 6658 59", true),
        // pop [ebp-60]
        ("51 51 8f45c4 59", true),
    ] {
        assert_eq!(of("8d4de8", pushes), expected, "{pushes}");
        // The same with lea ecx, [ebp-36], which is of the record. It counts either way.
        assert!(of(&either(-36, -20), pushes), "{pushes}");
    }
    // pop esp, which takes an address of two places
    let elsewhere = format!("51 {} 51 5c 59", either(-60, -52));
    assert!(of("8d4de8", &elsewhere));
    // The block before is not followed.
    let split = format!("lost {} 51 lost 8d4de8 51", either(-36, -20));
    let found = changes(&["FRAME OPEN", &split, &format!("59 {BY_ECX}")], "90");
    assert!(found.0);
    // A callee that leaves a number by the argument at `at`, by push ecx and pushes of 0
    let write = Write {
        disp: 0,
        size: 4,
        value: Some(Put::Number(5)),
        or_other: false,
    };
    let of = |at, local: &str, pushes: &str| {
        let text = format!("lost {} 51 {local} 51 {pushes} known", either(-36, -20));
        let left = Left::of(Received::Argument(at), &[write], false);
        after(&["FRAME OPEN", &text], "90", left).handler.is_some()
    };
    assert!(!of(8, "8d4de8", "6a00"));
    assert!(of(8, "8d4ddc", "6a00"));
    assert!(of(20, "8d4de8", "6a00 6a00 6a00 6a00"));
}

/// Code that takes ESP from another register may put it above the record, and then the pushes and
/// the calls write over it.
#[test]
fn an_esp_from_another_register_may_be_above_the_record() {
    // xchg ecx, esp and push eax
    let of = |low, high, after: &str| while_linked(&format!("{} 87cc {after}", either(low, high)));
    assert_eq!(of(-60, -40, "50"), (false, false));
    assert_eq!(of(-60, -36, "50"), (true, false));
    assert_eq!(of(-60, -40, "known"), (false, false));
    assert_eq!(of(-60, -36, "known"), (true, false));
    // lea esp, [ecx+4]; push eax
    let of = |low, high| while_linked(&format!("{} 8d6104 50", either(low, high)));
    assert_eq!(of(-60, -44), (false, false));
    assert_eq!(of(-60, -40), (true, false));
    // mov ebp, ecx; leave; push eax, where the pointer was
    let of = |low, high| while_linked(&format!("{} 89cd c9 50", either(low, high)));
    assert_eq!(of(-60, -44), (false, false));
    assert_eq!(of(-60, -36), (true, false));
    // A callee that removes any number of bytes only takes it up, by `lost; call`
    let of = |low, high| while_linked(&format!("{} 87cc lost known", either(low, high)));
    assert_eq!(of(-60, -44), (true, true));
    assert_eq!(while_linked("8d65c4 lost 50"), (false, false));
    // On one of two paths
    let of = |text: &str| {
        let texts = ["FRAME OPEN", "90", text, "50", "90"];
        let edges = [
            vec![(1, false), (4, true)],
            vec![(2, false), (3, false)],
            vec![(3, false)],
            vec![],
            vec![],
        ];
        let found = searched(&texts, &edges, Left::NOTHING);
        found.handler.is_some()
    };
    // mov esp, [ebp+8], and sub esp, 8
    assert!(of("8d4dec 01f1 89cc"));
    assert!(!of("83ec08"));
    // Only one of two paths links the record, below the ESP of the other one, as a constructor does.
    let of = |text: &str| {
        let texts = ["FRAME", "OPEN", text, "90"];
        let edges = [
            vec![(1, false), (2, false)],
            vec![(2, false), (3, true)],
            vec![],
            vec![],
        ];
        let found = searched(&texts, &edges, Left::NOTHING);
        found.handler.is_some()
    };
    assert!(!of("50 known"));
    assert!(of("8d4dec 0f44cc 89cc 50"));
    // `push 0; ret`, a jump, puts ESP back where it was for `mov [esp+4], eax` after `sub esp, 4`
    let of = |write: &str| {
        let texts = ["FRAME OPEN", "lost 6a00 6a00 c3", write, "90"];
        let edges = [
            vec![(1, false), (3, true)],
            vec![(2, false)],
            vec![],
            vec![],
        ];
        let found = searched(&texts, &edges, Left::NOTHING);
        found.handler.is_some()
    };
    assert!(!of("50 known"));
    assert!(of("89442404"));
    // lea esp, [ebp-20]; call, with the record still linked
    assert_eq!(while_linked("8d65ec known"), (true, true));
    assert_eq!(while_linked("8d65d8 known"), (false, false));
}

/// An address that the function puts in the memory is the one that it reads there, at any time.
#[test]
fn an_address_kept_in_the_memory_comes_back() {
    for (puts, takes) in [
        // mov [ebp-20], ecx and mov ecx, [ebp-20], a position
        ("894dec", "8b4dec"),
        // mov [0x404000], ecx, a variable
        ("890d00404000", "8b0d00404000"),
        // mov [ebx], ecx, an object, and the same through ESI
        ("890b", "8b0b"),
        ("890b", "8b0e"),
        // push ecx; pop ecx
        ("51", "59"),
        // xchg [ebx], ecx
        ("870b", "870b"),
        // push ecx; pop dword ptr [ebp-20]
        ("51 8f45ec", "8b4dec"),
        // pushad, whose ECX is at [esp+24], and popad
        ("60", "8b4c2418"),
        ("60", "61"),
        // xchg ecx, ebx, and xchg ebx, ecx
        ("87cb", "87d9"),
        ("87d9", "87cb"),
        // and esi, 4; mov [ebp+esi-24], ecx
        ("83e604 894c35e8", "8b4dec"),
    ] {
        // xor ecx, ecx comes between them.
        let of = |low, high| {
            let kept = format!("{} {puts} 31c9 {takes} {BY_ECX}", either(low, high));
            while_linked(&kept)
        };
        assert_eq!(of(-36, -20), (true, true), "{puts} {takes}");
        assert_eq!(of(-28, -16), (false, false), "{puts} {takes}");
    }
    // mov [ebp-20], ecx and mov ecx, [ebp+esi*4-20], by an index of any value
    let of = |low, high| {
        while_linked(&format!(
            "{} 894dec 31c9 8b4cb5ec {BY_ECX}",
            either(low, high)
        ))
    };
    assert_eq!(of(-36, -20), (true, true));
    assert_eq!(of(-28, -16), (false, false));
    // The same with and esi, 4, for [ebp+esi-24]. The address is at its last place and at its first.
    for (put, expected) in [("894dec", true), ("894de8", true), ("894de4", false)] {
        let text = format!("{} {put} 31c9 83e604 8b4c35e8 {BY_ECX}", either(-36, -20));
        assert_eq!(while_linked(&text).0, expected, "{put}");
    }
    // push ecx, by an ESP that is not known, and mov ecx, [ebp+esi*4]
    let of = |low, high| {
        while_linked(&format!(
            "lost {} 51 31c9 8b4cb500 {BY_ECX}",
            either(low, high)
        ))
    };
    assert_eq!(of(-36, -20), (true, true));
    assert_eq!(of(-28, -16), (false, false));
    // A position that moves, by `add dword ptr [ebp-20], 4`
    let moved = |high| format!("{} 894dec 8345ec04 8b4dec {BY_ECX}", either(-60, high));
    assert_eq!(while_linked(&moved(-48)), (true, true));
    // add dword ptr [ebp-20], esi
    let kept = format!("{} 894dec 0175ec 8b4dec {BY_ECX}", either(-60, -48));
    assert_eq!(while_linked(&kept), (true, true));
    // An address that nothing in the function put there
    assert_eq!(while_linked("8b0b 8901"), (false, false));
    assert_eq!(while_linked("8b4d08 8901"), (false, false));
}

/// `fs:[18h]` has the address of the block of the thread, whose first dword is `fs:[0]`.
#[test]
fn the_block_of_the_thread_links_a_record_too() {
    // mov eax, fs:[18h]
    let teb = "64a118000000";
    let alone = |text: &str| changes(&[text], "90");
    // mov [eax], ecx, without a record in the function
    assert_eq!(alone(&format!("{teb} 8908")), (true, false));
    assert_eq!(alone(&format!("{teb} 894804")), (false, false));
    assert_eq!(alone(&format!("{teb} 894803")), (true, false));
    assert_eq!(alone(&format!("{teb} 8948fc")), (false, false));
    // mov eax, fs:[2ch]
    assert_eq!(alone("64a12c000000 8908"), (false, false));
    // mov ecx, 18h; mov eax, fs:[ecx]
    assert_eq!(alone("b918000000 648b01 8908"), (true, false));
    // mov eax, [eax], the record of fs:[0]; mov [eax+4], ecx
    let by = |more: &str| while_linked(&format!("{teb} 8b00 {more}"));
    assert_eq!(by("894804"), (true, false));
    assert_eq!(by("89480c"), (false, false));
}

/// A pointer that a loop moves goes on in the direction that it moves in, and not in the other.
#[test]
fn a_loop_opens_only_the_end_that_moves() {
    let of = |start: i32, step: &str| {
        let texts = [
            "FRAME OPEN",
            &format!("8d8d{}", dword(start)),
            &format!("{BY_ECX} {step}"),
            "90",
            "90",
        ];
        let edges = [
            vec![(1, false), (4, true)],
            vec![(2, false)],
            vec![(2, false), (3, false)],
            vec![],
            vec![],
        ];
        let found = searched(&texts, &edges, Left::NOTHING);
        found.handler.is_some()
    };
    // add ecx, 4 and sub ecx, 4
    assert!(of(-60, "83c104"));
    assert!(!of(-28, "83c104"));
    assert!(of(-20, "83e904"));
    assert!(!of(-44, "83e904"));
}

/// The number of the turns of a loop is not known, and one that each turn makes again is.
#[test]
fn an_index_that_a_loop_moves_goes_anywhere() {
    let of = |turn: &str| {
        // mov esi, 0, and mov [ebp+esi-24], al
        let texts = [
            "FRAME OPEN",
            "be00000000",
            &format!("{turn} 884435e8 46"),
            "90",
            "90",
        ];
        let edges = [
            vec![(1, false), (4, true)],
            vec![(2, false)],
            vec![(2, false), (3, false)],
            vec![],
            vec![],
        ];
        let found = searched(&texts, &edges, Left::NOTHING);
        found.handler.is_some()
    };
    assert!(of(""));
    // and esi, 7
    assert!(!of("83e607"));
}

/// A turn of a loop reads what the turn before it put there.
#[test]
fn a_load_sees_what_comes_after_it() {
    let of = |high: i32, load: &str| {
        // mov edx, ecx; xor ecx, ecx, and then the load; mov [ecx], eax; mov [ebp-20], edx
        let start = format!("{} 89ca 31c9", either(-28, high));
        let texts = [
            "FRAME OPEN",
            &start,
            &format!("{load} {BY_ECX} 8955ec"),
            "90",
            "90",
        ];
        let edges = [
            vec![(1, false), (4, true)],
            vec![(2, false)],
            vec![(2, false), (3, false)],
            vec![],
            vec![],
        ];
        let found = searched(&texts, &edges, Left::NOTHING);
        found.handler.is_some()
    };
    // mov ecx, [ebp-20], and mov ecx, [ebp+esi*4]
    for load in ["8b4dec", "8b4cb500"] {
        assert!(of(-36, load), "{load}");
        assert!(!of(-20, load), "{load}");
    }
}

/// The record that `fs:[0]` gives is one of the frame, and so is one that only some paths link.
#[test]
fn the_first_record_moves_by_an_index() {
    // mov ecx, fs:[0]
    let first = "648b0d00000000";
    let writes = |bound: &str, disp: &str| format!("{first} {bound} 894431{disp}");
    // and esi, 4, and mov [ecx+esi+4], eax or mov [ecx+esi+12], eax
    assert_eq!(while_linked(&writes("83e604", "04")), (true, true));
    assert_eq!(while_linked(&writes("83e604", "0c")), (false, false));
    // and esi, 4; lea edx, [ecx+esi]; mov [edx+4], eax or mov [edx+12], eax
    let by_edx = |disp: &str| while_linked(&format!("{first} 83e604 8d1431 8942{disp}"));
    assert_eq!(by_edx("04"), (true, true));
    assert_eq!(by_edx("0c"), (false, false));
    let of = |text: &str| {
        let texts = ["FRAME", "OPEN", text, "90"];
        let edges = [
            vec![(1, false), (2, false)],
            vec![(2, false), (3, true)],
            vec![],
            vec![],
        ];
        let found = searched(&texts, &edges, Left::NOTHING);
        found.handler.is_some()
    };
    assert!(of(&writes("83e604", "04")));
    assert!(!of(&writes("83e604", "0c")));
}

/// A record that is opened at an ESP that is not known may be at any place, but not below ESP.
#[test]
fn a_record_without_a_place_is_near_what_goes_anywhere() {
    let of = |open: &str, text: &str| changes(&["FRAME OPEN", open, text], "90").0;
    // mov [esp+4], eax, and mov [esp-4], eax and push eax
    assert_eq!(
        changes(&["FRAME lost OPEN", "89442404"], "90"),
        (true, false)
    );
    assert_eq!(
        changes(&["FRAME lost OPEN", "89442408"], "90"),
        (true, true)
    );
    assert_eq!(
        changes(&["FRAME lost OPEN", "894424fc 50"], "90"),
        (false, false)
    );
    assert_eq!(
        changes(&["FRAME lost OPEN", "50 890424"], "90"),
        (false, false)
    );
    // mov [ebp+esi*4], eax, and mov [ecx], eax at two places that are not of the outer one, below the
    // ESP of the callee that loses it
    assert!(changes(&["FRAME lost OPEN", "8944b500"], "90").0);
    let far = format!("{} {BY_ECX}", either(-400, -300));
    assert!(of("lost OPEN", &far));
    assert!(!of("OPEN", &far));
    // At that ESP and above it only locals are. The highest one counts, after add esp, 8 too.
    for (start, low, expected) in [
        ("FRAME lost OPEN", -28, false),
        ("FRAME lost OPEN", -29, true),
        ("FRAME 50 lost OPEN", -29, false),
        ("FRAME 50 lost OPEN", -33, true),
        ("FRAME 50 50 lost 8d65e4 lost OPEN", -29, true),
        ("FRAME lost 8d65dc lost OPEN", -29, true),
    ] {
        let text = format!("{} {BY_ECX}", either(low, -20));
        let found = changes(&[start, &text], "90");
        assert_eq!(found, (expected, expected), "{start} {low}");
    }
    // A callee that leaves a number by the address that it receives in ECX
    let write = Write {
        disp: 0,
        size: 4,
        value: Some(Put::Number(5)),
        or_other: false,
    };
    let left = Left::of(Received::Register(ECX), &[write], false);
    for (low, expected) in [(-28, false), (-29, true)] {
        let text = format!("{} known", either(low, -20));
        let found = after(&["FRAME lost OPEN", &text], "90", left);
        assert_eq!(found.handler.is_some(), expected, "{low}");
    }
    // mov [ecx], eax; sub ecx, 4, in a loop that goes down from there
    let of = |open: &str| {
        let texts = [
            "FRAME OPEN",
            open,
            "8d8d9cffffff",
            "8901 83e904",
            "90",
            "90",
            "90",
        ];
        let edges = [
            vec![(1, false), (5, true)],
            vec![(2, false), (6, true)],
            vec![(3, false)],
            vec![(3, false), (4, false)],
            vec![],
            vec![],
            vec![],
        ];
        let found = searched(&texts, &edges, Left::NOTHING);
        found.handler.is_some()
    };
    assert!(of("lost OPEN"));
    assert!(!of("OPEN"));
}

/// A write at one known place, below the last ESP that is known, may be over a record that has none,
/// whatever loses ESP. A push and a write by ESP are not, and neither is one of a local.
#[test]
fn one_place_below_the_last_esp_is_over_a_record_without_a_place() {
    // A callee, and esp, -8, sub esp, eax and mov eax, esp; and eax, -8; mov esp, eax
    for loses in ["lost", "83e4f8", "29c4", "89e0 83e0f8 89c4"] {
        let start = format!("FRAME {loses} OPEN");
        for (low, expected) in [(-20, false), (-28, false), (-29, true), (-400, true)] {
            for write in [
                // mov [ebp+low], eax, and lea edi, [ebp+low]; stosd
                format!("8985{}", dword(low)),
                format!("8dbd{} ab", dword(low)),
                // and the second of two
                format!("8dbd{} ab ab", dword(low - 4)),
            ] {
                let expected = expected || write.ends_with("ab ab") && low - 4 < -28;
                let found = changes(&[&start, &write], "90");
                assert_eq!(found, (expected, expected), "{loses} {write}");
            }
        }
        // An ESP that comes from another register may be above the record.
        let by_esp = ["50 50", "83ec08 890424"].into_iter();
        for write in by_esp.filter(|_| !loses.ends_with("89c4")) {
            assert_eq!(changes(&[&start, write], "90"), (false, false), "{write}");
        }
    }
    // and esp, -8 as the last of its block
    let write = format!("8985{}", dword(-400));
    let found = changes(&["FRAME 83e4f8", "OPEN", &write], "90");
    assert_eq!(found, (true, true));
    // After a loss whose ESP comes back, and only with the record linked
    assert!(changes(&["FRAME lost 8d65dc lost OPEN", "8945e0"], "90").0);
    assert!(!changes(&["FRAME lost 8d65dc OPEN", "8945e0"], "90").0);
    assert!(!changes(&["FRAME lost 8945c0 OPEN", "90"], "90").0);
    // lea ecx, [ebp+low] and a callee that leaves a number there
    let write = Write {
        disp: 0,
        size: 4,
        value: Some(Put::Number(5)),
        or_other: false,
    };
    let left = Left::of(Received::Register(ECX), &[write], false);
    for (low, expected) in [(-28, false), (-29, true)] {
        let text = format!("8d8d{} known", dword(low));
        let found = after(&["FRAME lost OPEN", &text], "90", left);
        assert_eq!(found.handler.is_some(), expected, "{low}");
    }
}

/// A write of 8 or 16 bits of a register leaves no known place in it.
#[test]
fn a_part_of_an_address_takes_its_place_away() {
    // lea ecx, [ebp-24], which is of a local, before each
    let of = |writes: &str| {
        let of = |start: &str| while_linked(&format!("{start} 8d4de8 {writes} {BY_ECX}")).0;
        assert_eq!(of("90"), of("lost"), "{writes}");
        of("90")
    };
    for whole in ["90", "50 59", "50 6658"] {
        assert!(!of(whole), "{whole}");
    }
    for part in [
        // push eax; pop cx, and push ax; pop cx
        "50 6659",
        "6650 6659",
        // mov cx, ax; mov cl, al; mov ch, al; mov cx, [eax] and lea cx, [eax]
        "6689c1",
        "88c1",
        "88c5",
        "668b08",
        "668d08",
        // xchg cx, ax; xchg cx, [eax]; xadd cx, ax and cmpxchg cx, ax
        "6687c1",
        "668708",
        "660fc1c1",
        "660fb1c1",
        // sub cx, 84; inc cl; shl cx, 1; setz cl; cmovz cx, ax and movzx cx, al
        "6683e954",
        "fec1",
        "66d1e1",
        "0f94c1",
        "660f44c8",
        "660fb6c8",
    ] {
        assert!(of(part), "{part}");
    }
}

/// A record that is opened or closed after a callee that loses ESP leaves the one outside linked, and
/// only that one.
#[test]
fn a_callee_that_loses_esp_does_not_unlink() {
    // mov [ebp-36], eax, over the handler of the outer one
    let over = "8945dc";
    let of = |parts: &[&str]| changes(parts, "90").0;
    assert!(of(&["FRAME OPEN", "lost OPEN", over]));
    assert!(of(&["FRAME OPEN", "6a00 lost 90", over]));
    assert!(of(&["FRAME OPEN", "lost OPEN", "CLOSE", over]));
    assert!(!of(&["FRAME OPEN", "OPEN", "CLOSE", "CLOSE", over]));
    // pop dword ptr fs:[0]
    assert!(!of(&["FRAME OPEN", "6a00 lost 648f0500000000", over]));
}

/// What a callee leaves through a pointer of two places, and the record that a handler opens for
/// itself, which takes none out.
#[test]
fn a_callee_and_a_handler_with_a_record_of_its_own() {
    let write = Write {
        size: 4,
        ..Write::default()
    };
    let left = Left::of(Received::Register(EAX), &[write], false);
    let of = |low, high| {
        // mov eax, ecx
        let text = format!("{} 89c8 known", either(low, high));
        let found = after(&["FRAME OPEN", &text, "CLOSE"], "90", left);
        found.handler.is_some()
    };
    assert!(of(-36, -20));
    assert!(of(-60, -42));
    assert!(!of(-60, -44));
    assert!(!of(-28, -20));
    // The same 16 bytes up
    let left = Left::of(
        Received::Register(EAX),
        &[Write { disp: 16, ..write }],
        false,
    );
    let of = |low, high| {
        let text = format!("{} 89c8 known", either(low, high));
        let found = after(&["FRAME OPEN", &text, "CLOSE"], "90", left);
        found.handler.is_some()
    };
    assert!(of(-80, -56));
    assert!(!of(-80, -60));
    assert!(!of(-44, -36));
    // push ecx, the argument of the callee
    let left = Left::of(Received::Argument(4), &[write], false);
    let of = |low, high| {
        let text = format!("{} 51 known", either(low, high));
        let found = after(&["FRAME OPEN", &text, "CLOSE"], "90", left);
        found.handler.is_some()
    };
    assert!(of(-36, -20));
    assert!(!of(-28, -20));
    // mov eax, ecx; a callee that gives it back; mov [eax], ecx
    let of = |low, high| while_linked(&format!("{} 89c8 gives 8908", either(low, high)));
    assert_eq!(of(-36, -20), (true, true));
    assert_eq!(of(-28, -20), (false, false));
    // lea eax, [ebp-36] and a callee that puts there the handler that the record has, or another
    let over = |number: u32| {
        let value = Some(Put::Number(number));
        let write = Write { value, ..write };
        let left = Left::of(Received::Register(EAX), &[write], false);
        let found = after(&["FRAME OPEN", "8d45dc known", "CLOSE"], "90", left);
        found.handler.is_some()
    };
    assert!(over(0x40_4001));
    assert!(!over(0x40_4000));
    // The same by mov dword ptr [ebp-36], number
    assert!(while_linked("c745dc01404000").0);
    assert!(!while_linked("c745dc00404000").0);
    let of = |text: &str| {
        let texts = ["FRAME OPEN", "OPEN", "90", "OPEN", text, "90"];
        let edges = [
            vec![(1, false), (5, true)],
            vec![(2, false), (3, true)],
            vec![],
            vec![(4, false), (5, true)],
            vec![],
            vec![],
        ];
        let found = searched(&texts, &edges, Left::NOTHING);
        found.handler.is_some()
    };
    // mov [esp+28], eax, over the outer one, and push eax, below the record of the handler
    assert!(of("8944241c"));
    assert!(!of("50"));
}

/// The handler that jumps by `push 0` and `ret` writes by the ESP that it had before the push.
#[test]
fn a_jump_by_a_return_puts_esp_back() {
    let of = |handler: &str| {
        let texts = ["FRAME OPEN", "OPEN", "90", "90", handler, "50"];
        let edges = [
            vec![(1, false), (3, true)],
            vec![(2, false), (4, true)],
            vec![],
            vec![],
            vec![(5, false)],
            vec![],
        ];
        let found = searched(&texts, &edges, Left::NOTHING);
        found.handler.is_some()
    };
    // add esp, 16 and add esp, 12, and then push eax
    assert!(of("83c410 6a00 c3"));
    assert!(!of("83c40c 6a00 c3"));
    // ret 16 and ret 12 take it up too
    assert!(of("6a00 c21000"));
    assert!(!of("6a00 c20c00"));
}

/// The call that links the record of a constructor leaves ESP at it, on one of two paths.
#[test]
fn the_record_of_a_constructor_is_at_esp() {
    let of = |text: &str| {
        let texts = ["FRAME", "CREATE", text];
        let edges = [vec![(1, false), (2, false)], vec![(2, false)], vec![]];
        let program = blocks(&texts, &edges).program;
        let is_link = |op: &Op| matches!(op, Op::Call { .. });
        let call = program.ops.iter().position(is_link).unwrap() as u32;
        let mut sets = Sets::default();
        let order = VisitOrder::ReversePostorder;
        let fixpoint = solve::solve(&program, order, &mut Unmetered, &mut sets).unwrap();
        let found = records::search(&program, Some(call), &fixpoint, &sets, &mut Unmetered);
        found.unwrap().handler.is_some()
    };
    // push eax and a call, mov [esp+4], eax and mov [esp+16], eax
    assert!(!of("50 known"));
    assert!(of("89442404"));
    assert!(!of("89442410"));
    // and esi, 4, and mov [esp+esi+4], eax or mov [esp+esi+12], eax
    assert!(of("83e604 89443404"));
    assert!(!of("83e604 8944340c"));
}

/// The start of the function can be in a loop that takes ESP down in each turn, and the search ends.
#[test]
fn a_loop_over_the_start_of_the_function_ends() {
    let edges = [vec![(0, false), (1, false), (2, true)], vec![], vec![]];
    for first in ["50 FRAME OPEN", "FRAME OPEN 50 50"] {
        let found = searched(&[first, "90", "90"], &edges, Left::NOTHING);
        assert!(
            found.handler.is_none() && found.frames.is_empty(),
            "{first}"
        );
    }
}

/// A handler can take ESP up in each turn of a loop, and the search ends.
#[test]
fn a_loop_of_a_handler_that_takes_bytes_ends() {
    // pop eax in the handler
    let texts = ["FRAME OPEN", "90", "58", "90"];
    let edges = [
        vec![(1, false), (2, true)],
        vec![],
        vec![(2, false), (3, false)],
        vec![],
    ];
    let found = searched(&texts, &edges, Left::NOTHING);
    assert!(found.handler.is_none() && found.frames.is_empty());
}

/// ESP that a loop takes up again after the code took much room is followed in a few turns.
#[test]
fn a_loop_over_much_room_costs_little() {
    // sub esp, 0x100000, and add esp, 4; push eax; pop eax, in a loop
    let texts = [
        &format!("{} OPEN", loosened("FRAME")),
        "lost 81ec00001000",
        "83c404 50 58",
        "90",
        "90",
    ];
    let edges = [
        vec![(1, false), (4, true)],
        vec![(2, false)],
        vec![(2, false), (3, false)],
        vec![],
        vec![],
    ];
    let mut paid = Paid::default();
    found_in(&texts, &edges, Left::NOTHING, &mut paid).unwrap();
    let ops = blocks(&texts, &edges).program.ops.len() as u64;
    assert!(paid.units < record_ceiling(ops) / 8, "{}", paid.units);
}

/// A function where every write has one place, or goes below what is linked, pays for no pass.
#[test]
fn a_function_without_such_a_write_pays_little() {
    for text in [
        // push eax, and add esp, 4 and the push, by an ESP that is not known but not in a handler
        "50",
        "83c404 50",
        // mov [ebp-60], eax
        "8945c4",
    ] {
        let text = format!("{text} {}", "90 ".repeat(200));
        let parts = ["FRAME OPEN", "lost", &text, "90"];
        let edges = [
            vec![(1, false), (3, true)],
            vec![(2, false)],
            vec![],
            vec![],
        ];
        let of = |texts: &[&str]| {
            let mut paid = Paid::default();
            found_in(texts, &edges, Left::NOTHING, &mut paid).unwrap();
            paid.units
        };
        let loose = loosened(parts[0]);
        let (without, with) = (of(&parts), of(&[&loose, parts[1], parts[2], parts[3]]));
        assert!(with > without + 200, "{text} {without} {with}");
    }
}

/// A program with `count` loops, one after the other, each with a pointer in a variable of its own.
fn loops(count: u32) -> (Paid, u64) {
    let mut texts = vec!["FRAME OPEN".to_string()];
    let last = 2 * count + 1;
    let mut edges = vec![vec![(1, false), (last + 1, true)]];
    for at in 0..count {
        // mov [variable], ecx, with one of two places
        let variable = dword(0x40_4000 + 4 * at as i32);
        texts.push(format!("{} 890d{variable}", either(-28, -20)));
        // mov ecx, [variable]; add ecx, 4; mov [variable], ecx; mov [ecx], eax
        texts.push(format!("8b0d{variable} 83c104 890d{variable} {BY_ECX}"));
        let own = 2 * at + 2;
        edges.push(vec![(own, false)]);
        edges.push(vec![(own, false), (own + 1, false)]);
    }
    texts.extend(["90".to_string(), "90".to_string()]);
    edges.extend([Vec::new(), Vec::new()]);
    let texts: Vec<&str> = texts.iter().map(String::as_str).collect();
    let mut paid = Paid::default();
    found_in(&texts, &edges, Left::NOTHING, &mut paid).unwrap();
    let ops = blocks(&texts, &edges).program.ops.len();
    (paid, ops as u64)
}

/// The work and the memory grow with the function, whatever its loops do.
#[test]
fn the_costs_follow_the_function() {
    let sizes = [16, 64, 256].map(loops);
    for (paid, ops) in &sizes {
        assert!(
            paid.units < record_ceiling(*ops) / 4,
            "{} {ops}",
            paid.units
        );
    }
    for pair in sizes.windows(2) {
        let [(small, _), (large, _)] = pair else {
            unreachable!()
        };
        // The search in what is kept adds a logarithm.
        assert!(
            large.units <= 5 * small.units,
            "{} {}",
            small.units,
            large.units
        );
        assert!(
            large.held <= 4 * small.held,
            "{} {}",
            small.held,
            large.held
        );
    }
}
