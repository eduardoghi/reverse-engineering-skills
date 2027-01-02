//! The calls through an object that a function keeps in a place of its frame, after a routine that
//! leaves a number in the frame of its caller.

use super::places::{ENTER, GIVE, KEEP, LEAVE, TAKE};
use super::received::Passing;
use super::typed::cast_to;
use super::*;
use crate::cfg::{FLOW_LIMIT, MAX_BOUND_CHAIN, MAX_ON_ENTRIES, MAX_TABLE_ENTRIES};
use crate::class_images::BASE;
use crate::dataflow::MOST_LEFT;

/// The place of [`KEEP`] from the ESP of the routine that the function calls.
const KEPT: u32 = 0x1c;

/// The answer of a function that keeps its object, calls the routine of `code` and takes it back,
/// with how many answers a quota cut.
fn after(code: &[u8]) -> (Seen, String, u64) {
    then(code, &[])
}

/// [`after`], where the function runs `next` after the call.
fn then(code: &[u8], next: &[Code<'static>]) -> (Seen, String, u64) {
    around(&[], code, next)
}

/// [`then`], where the function runs `before` before the call.
fn around(before: &[Code<'static>], code: &[u8], next: &[Code<'static>]) -> (Seen, String, u64) {
    let mut made = Passing::new();
    let (routine, _) = made.unnamed(&[Bytes(code)]);
    let last = [TAKE, TABLE, BY_EDX, LEAVE];
    let all = [&[ENTER, KEEP], before, &[Call(routine)], next, &last].concat();
    let (start, site) = made.unnamed(&all);
    answer(made, start, site)
}

/// The answer of the call at `site` of the function at `start`, that receives an object in EAX.
fn answer(mut made: Passing, start: u32, site: u32) -> (Seen, String, u64) {
    made.passes(made.app.leaf, start);
    answer_in(&made.app.package.build(), site)
}

/// The answer of the call at `site` of `file`.
fn answer_in(file: &[u8], site: u32) -> (Seen, String, u64) {
    let mut budget = Budget::default();
    let view = PeView::parse(file, &mut budget).unwrap();
    let options = VcallOptions {
        json: false,
        ..VcallOptions::default()
    };
    let mut out = Vec::new();
    let sites = [Va(site.into())];
    let report = run_vcall(&mut out, &[&view], &sites, &options, &mut budget).unwrap();
    let text = String::from_utf8(out).unwrap();
    let cut = report.unread.sites + report.incomplete.sites + report.limited.sites;
    let seen = one(&[file], site, &VcallOptions::default());
    (seen, text, cut)
}

/// `mov dword [esp+at], value` for each, and `ret`.
fn stores(all: impl IntoIterator<Item = (u32, u32)>) -> Vec<u8> {
    let mut code = Vec::new();
    for (at, value) in all {
        code.extend([0xc7, 0x84, 0x24]);
        code.extend([at, value].map(u32::to_le_bytes).concat());
    }
    code.push(0xc3);
    code
}

/// A routine that leaves a number where its caller keeps the object takes the class away, whatever
/// the instruction and however the address is told. One that writes elsewhere, or that leaves what was
/// there, takes nothing.
#[test]
fn a_number_that_a_routine_leaves_in_the_frame_of_its_caller_takes_the_class_away() {
    let own = [
        // push ebp; mov ebp, esp; mov dword [ebp+20h], 5; pop ebp; ret
        &[0x55, 0x8b, 0xec, 0xc7, 0x45, 0x20, 5, 0, 0, 0, 0x5d, 0xc3][..],
        // push ebp; pop eax; mov dword [eax-8], 5; ret
        &[0x55, 0x58, 0xc7, 0x40, 0xf8, 5, 0, 0, 0, 0xc3],
        // mov eax, 5; xchg [esp+1Ch], eax; ret
        &[0xb8, 5, 0, 0, 0, 0x87, 0x44, 0x24, 0x1c, 0xc3],
        // mov ecx, 1; mov eax, 5; lea edi, [esp+1Ch]; rep stosd; ret
        &[
            0xb9, 1, 0, 0, 0, 0xb8, 5, 0, 0, 0, 0x8d, 0x7c, 0x24, 0x1c, 0xf3, 0xab, 0xc3,
        ],
    ];
    // pop ecx; add esp, 1Ch; push 5; sub esp, 18h; push ecx; ret
    let pushed = [
        0x59, 0x83, 0xc4, 0x1c, 0x6a, 5, 0x83, 0xec, 0x18, 0x51, 0xc3,
    ];
    let whole = stores([(KEPT, 5)]);
    // One value or the other. test eax, eax; je over the first store and its ret
    let branch = [&[0x85, 0xc0, 0x74, 12], &whole[..], &stores([(KEPT, 6)])].concat();
    for code in own
        .into_iter()
        .chain([&pushed[..], &whole, &stores([(KEPT, 0)]), &branch])
    {
        let (seen, text, cut) = after(code);
        assert_eq!((seen.level, cut), ("candidate", 0), "{code:02x?}");
        assert_eq!(seen.missing, ["object-type"]);
        assert!(text.contains("left another value"), "{text}");
    }
    // the answer says what took the class away from a place that the dataflow lost since
    let (seen, text, _) = then(&whole, &[GIVE, UNKNOWN_CALL]);
    assert_eq!(seen.level, "candidate");
    assert!(text.contains("left another value"), "{text}");
    let near = stores([(KEPT - 4, 5), (KEPT + 4, 5)]);
    // mov eax, [esp+1Ch]; mov dword [esp+1Ch], 5; mov [esp+1Ch], eax; ret
    let back = [
        &[0x8b, 0x44, 0x24, 0x1c][..],
        &whole[..11],
        &[0x89, 0x44, 0x24, 0x1c, 0xc3],
    ]
    .concat();
    // mov ecx, 0; mov eax, 5; lea edi, [esp+1Ch]; rep stosd; ret
    let mut none = own[3].to_vec();
    none[1] = 0;
    for code in [&[0xc3][..], &near, &back, &none] {
        let (seen, text, cut) = after(code);
        assert_eq!((seen.level, cut), ("conditional", 0), "{code:02x?}");
        assert!(!text.contains("left another value"), "{text}");
    }
}

/// A routine that may change the place where its caller keeps the object takes the class away, though
/// some path does not, and though nothing tells what it puts there. One that leaves the place as it
/// was takes nothing.
#[test]
fn a_routine_that_may_change_the_place_of_the_object_takes_the_class_away() {
    // lea eax, [ebp-4], the place after the one of the object
    const PLACE: Code<'static> = Bytes(&[0x8d, 0x45, 0xfc]);
    let whole = stores([(KEPT, 5)]);
    // test ecx, ecx; je over the store, and the ret
    let maybe = [&[0x85, 0xc9, 0x74, 11], &whole[..]].concat();
    let by_stack = [
        &maybe[..],
        // mov edx, [edx]; mov [esp+1Ch], edx; ret
        &[0x8b, 0x12, 0x89, 0x54, 0x24, 0x1c, 0xc3],
        // or byte [esp+1Dh], 1; ret
        &[0x80, 0x4c, 0x24, 0x1d, 1, 0xc3],
        // mov eax, 5; lea edi, [esp+1Ch]; rep stosd; ret, as many times as ECX says
        &[0xb8, 5, 0, 0, 0, 0x8d, 0x7c, 0x24, 0x1c, 0xf3, 0xab, 0xc3],
    ];
    for code in by_stack {
        let (seen, text, cut) = after(code);
        assert_eq!((seen.level, cut), ("candidate", 0), "{code:02x?}");
        assert!(text.contains("left another value"), "{text}");
    }
    // mov [esp+1Ch], edx; ret, whose value is the one of EDX before the call
    let (seen, _, cut) = after(&[0x89, 0x54, 0x24, 0x1c, 0xc3]);
    assert_eq!((seen.level, cut), ("candidate", 0));
    let by_address = [
        // mov [eax-4], edx; ret
        &[0x89, 0x50, 0xfc, 0xc3][..],
        // test ecx, ecx; je over mov [eax-4], edx; ret
        &[0x85, 0xc9, 0x74, 3, 0x89, 0x50, 0xfc, 0xc3],
        // mov [eax+ecx*4-4], edx; ret
        &[0x89, 0x54, 0x88, 0xfc, 0xc3],
        // push edx; pop [eax-4]; ret
        &[0x52, 0x8f, 0x40, 0xfc, 0xc3],
        // cmpxchg [eax-4], edx; ret
        &[0x0f, 0xb1, 0x50, 0xfc, 0xc3],
    ];
    for code in by_address {
        let (seen, _, cut) = around(&[PLACE], code, &[]);
        assert_eq!((seen.level, cut), ("candidate", 0), "{code:02x?}");
    }
    let honest = [
        &[0xc3][..],
        // mov ecx, [eax-4]; mov [eax-4], edx; mov [eax-4], ecx; ret
        &[0x8b, 0x48, 0xfc, 0x89, 0x50, 0xfc, 0x89, 0x48, 0xfc, 0xc3],
        // mov [eax], edx; mov [eax-8], edx; ret
        &[0x89, 0x10, 0x89, 0x50, 0xf8, 0xc3],
        // and ecx, 3; mov [eax+ecx*4-20], edx; ret
        &[0x83, 0xe1, 3, 0x89, 0x54, 0x88, 0xec, 0xc3],
    ];
    let asked = |code| {
        let (seen, text, cut) = around(&[PLACE], code, &[]);
        assert_eq!((seen.level, cut), ("conditional", 0), "{code:02x?}: {text}");
        seen.assumed
    };
    for code in honest {
        assert_eq!(asked(code), asked(honest[0]), "{code:02x?}");
    }
}

/// A routine that puts in the place the object that its caller passes gives it to the place, when
/// every path does and nothing else that it writes may be there.
#[test]
fn a_routine_that_puts_an_object_in_a_place_gives_it_the_class() {
    // mov [ebp-12], eax; mov dword [ebp-8], 0; lea ecx, [ebp-4]; lea eax, [ebp-4]; mov edx, [ebp-12]
    const EMPTY: Code<'static> = Bytes(&[
        0x89, 0x45, 0xf4, 0xc7, 0x45, 0xf8, 0, 0, 0, 0, 0x8d, 0x4d, 0xfc, 0x8d, 0x45, 0xfc, 0x8b,
        0x55, 0xf4,
    ]);
    let ask = |first: Code<'static>, code: &[u8]| {
        let mut made = Passing::new();
        let (routine, _) = made.unnamed(&[Bytes(code)]);
        let (other, _) = made.unnamed(&[Bytes(&[0xc7, 0x00, 5, 0, 0, 0, 0xc3])]);
        // lea eax, [ebp-4]; mov dword [eax], 5; ret, for the other one, whose list comes with the one of the first
        let next = Bytes(&[0x8d, 0x45, 0xfc]);
        let all = [
            ENTER,
            first,
            Call(routine),
            next,
            Call(other),
            TAKE,
            TABLE,
            BY_EDX,
            LEAVE,
        ];
        let (start, site) = made.unnamed(&all);
        let (seen, text, cut) = answer(made, start, site);
        assert_eq!(cut, 0, "{text}");
        seen.level
    };
    // mov [eax-4], edx; ret
    let puts = [0x89, 0x50, 0xfc, 0xc3];
    // test ebx, ebx; je over mov [eax-4], edx; ret
    let maybe = [0x85, 0xdb, 0x74, 3, 0x89, 0x50, 0xfc, 0xc3];
    // mov [eax-4], edx; mov dword [ecx-4], 5; ret
    let both = [0x89, 0x50, 0xfc, 0xc7, 0x41, 0xfc, 5, 0, 0, 0, 0xc3];
    assert_eq!(ask(EMPTY, &puts), "conditional");
    assert_eq!(ask(EMPTY, &maybe), "candidate");
    assert_eq!(ask(EMPTY, &both), "candidate");
    // mov [ecx-4], edx; mov dword [eax-4], 5; ret
    let other = [0x89, 0x51, 0xfc, 0xc7, 0x40, 0xfc, 5, 0, 0, 0, 0xc3];
    assert_eq!(ask(EMPTY, &other), "candidate");
    // mov [eax-4], edx; mov [ebx], ecx; ret, where nothing says what EBX is
    let foreign = [0x89, 0x50, 0xfc, 0x89, 0x0b, 0xc3];
    assert_eq!(ask(EMPTY, &foreign), "candidate");
    // mov [ebp-8], eax; mov edx, eax; lea eax, [ebp-4], where the place has the same object
    const SAME: Code<'static> = Bytes(&[0x89, 0x45, 0xf8, 0x8b, 0xd0, 0x8d, 0x45, 0xfc]);
    assert_eq!(ask(SAME, &puts), "conditional");
    assert_eq!(ask(SAME, &maybe), "conditional");
}

/// A number put over a block that was just cleared is told whatever else is put there, and when they
/// are too many the answer says that a ceiling cut them.
#[test]
fn a_number_over_a_cleared_block_takes_the_class_away() {
    // movups [esp+at], xmm0 over the 160 bytes from the place of the object on, and mov dword
    // [esp+at], 5 in every other dword but that one, which gets what the caller passes in ECX
    let after = |count: u32, last: &[u8], next: &[Code<'static>]| {
        let blocks = (0..10_u32).flat_map(|at| {
            [
                &[0x0f, 0x11, 0x84, 0x24][..],
                &(KEPT + 16 * at).to_le_bytes(),
            ]
            .concat()
        });
        let mut code: Vec<u8> = blocks.collect();
        let numbers = stores((1..=count).map(|at| (KEPT + 8 * (at % 20) + 4 * (at / 20), 5)));
        code.extend(&numbers[..numbers.len() - 1]);
        code.extend(last);
        code.push(0xc3);
        // mov ecx, 5; mov edx, eax
        around(&[Bytes(&[0xb9, 5, 0, 0, 0, 0x8b, 0xd0])], &code, next)
    };
    let same = [0x89, 0x54, 0x24, KEPT as u8]; // mov [esp+1Ch], edx
    let given = [0x89, 0x4c, 0x24, KEPT as u8]; // mov [esp+1Ch], ecx
    for count in [0, 1, 7, 15, 16, 17, 19] {
        let (seen, text, cut) = after(count, &given, &[]);
        assert_eq!((seen.level, cut), ("candidate", 0), "{count}: {text}");
        assert!(text.contains("left another value"), "{text}");
        // the object that the place has
        let (seen, text, cut) = after(count, &same, &[]);
        assert_eq!((seen.level, cut), ("conditional", 0), "{count}: {text}");
    }
    // Then the farthest numbers are left out, and only who reads one of them needs it.
    // mov ecx, [ebp+at], where the first is the place of a number that is told
    let told = Bytes(&[0x8b, 0x8d, 4, 0, 0, 0]);
    let cut = Bytes(&[0x8b, 0x8d, 0x90, 0, 0, 0]);
    for (at, (next, is_cut)) in [(None, false), (Some(told), false), (Some(cut), true)]
        .into_iter()
        .enumerate()
    {
        let next: Vec<_> = next.into_iter().collect();
        let (seen, text, cut) = after(36, &same, &next);
        assert_eq!(
            (seen.level == "conditional", cut),
            (!is_cut, u64::from(is_cut)),
            "{at}: {text}"
        );
        assert_eq!(after(36, &given, &next).0.level, "candidate");
    }
    // mov [esp+at], ecx in one between those, which the caller reads by mov ecx, [ebp+84h]
    let place = (KEPT + 0x8c).to_le_bytes();
    let last = [&same[..], &[0x89, 0x8c, 0x24], &place].concat();
    let next = Bytes(&[0x8b, 0x8d, 0x84, 0, 0, 0]);
    let (seen, text, cut) = after(36, &last, &[next]);
    assert_eq!((seen.level, cut), ("conditional", 0), "{text}");
}

/// What a routine clears after it put a value there reaches no return, so it is no reason to keep the
/// class. What it puts after it cleared the place does.
#[test]
fn a_value_that_a_routine_clears_later_keeps_no_class() {
    let given: &[u8] = &[0x89, 0x54, 0x24, 0x1c]; // mov [esp+1Ch], edx
    let wide: &[u8] = &[0x0f, 0x11, 0x44, 0x24, 0x1c]; // movups [esp+1Ch], xmm0
    let number: &[u8] = &[0xc7, 0x44, 0x24, 0x1c, 5, 0, 0, 0]; // mov dword [esp+1Ch], 5
    let some: &[u8] = &[0x85, 0xc9, 0x74, 1, 0x90]; // test ecx, ecx; je +1; nop
    let over: &[u8] = &[0x85, 0xc9, 0x74, 4]; // test ecx, ecx; je +4
    let turn: &[u8] = &[0x49, 0x75, 0xf9]; // dec ecx; jne to the write
    // mov edx, eax, with the object that the place has
    let same: &[Code<'static>] = &[Bytes(&[0x8b, 0xd0])];
    let level = |code: &[&[u8]]| {
        let code = [&code.concat()[..], &[0xc3]].concat();
        around(same, &code, &[]).0.level
    };
    for last in [wide, number] {
        assert_eq!(level(&[given, some, last]), "candidate");
        assert_eq!(level(&[over, given, last]), "candidate");
        assert_eq!(level(&[given, turn, last]), "candidate");
        assert_eq!(level(&[given, some, given, some, last]), "candidate");
        assert_eq!(level(&[last, some, given]), "conditional");
        assert_eq!(level(&[last, over, given]), "candidate");
    }
}

/// A routine that leaves an argument on some of its paths and another one on the rest takes the class
/// away unless both are the object.
#[test]
fn a_routine_that_leaves_one_of_two_values_takes_the_class_away() {
    let wide: &[u8] = &[0x0f, 0x11, 0x44, 0x24, 0x1c]; // movups [esp+1Ch], xmm0
    // test eax, eax; je +6; mov [esp+1Ch], ecx; jmp +4; mov [esp+1Ch], edx; ret
    let either: &[u8] = &[
        0x85, 0xc0, 0x74, 6, 0x89, 0x4c, 0x24, 0x1c, 0xeb, 4, 0x89, 0x54, 0x24, 0x1c, 0xc3,
    ];
    const ECX_OF: Code<'static> = Bytes(&[0xb9, 5, 0, 0, 0]);
    const EDX_OF: Code<'static> = Bytes(&[0xba, 6, 0, 0, 0]);
    // mov ecx, eax and mov edx, eax, with the object
    const ECX_SAME: Code<'static> = Bytes(&[0x8b, 0xc8]);
    const EDX_SAME: Code<'static> = Bytes(&[0x8b, 0xd0]);
    for code in [either.to_vec(), [wide, either].concat()] {
        let level = |before: &[Code<'static>]| {
            let (seen, text, cut) = around(before, &code, &[]);
            assert_eq!(cut, 0, "{text}");
            seen.level
        };
        assert_eq!(level(&[ECX_OF, EDX_OF]), "candidate");
        assert_eq!(level(&[ECX_SAME, EDX_OF]), "candidate");
        assert_eq!(level(&[ECX_OF, EDX_SAME]), "candidate");
        assert_eq!(level(&[ECX_OF]), "candidate");
        assert_eq!(level(&[ECX_SAME, EDX_SAME]), "conditional");
    }
}

/// `push ebp; pop eax; mov dword [eax-8], 5; ret`, by the EBP that the routine receives.
const BY_EBP: &[u8] = &[0x55, 0x58, 0xc7, 0x40, 0xf8, 5, 0, 0, 0, 0xc3];

/// A routine that writes by an address that rests on the convention of an earlier call leaves its
/// number there under that name, as a store of the function itself does. The answer says it, and is
/// the same when it is asked with the one of another call, that rests on less.
#[test]
fn a_number_left_under_a_hypothesis_takes_the_class_away_and_says_it() {
    let step = "under abi-assumed, the call at";
    let denied = |(seen, text, cut): (Seen, String, u64)| {
        assert_eq!((seen.level, cut), ("candidate", 0), "{text}");
        assert_eq!(seen.missing, ["object-type"]);
        assert!(text.contains(step), "{text}");
    };
    denied(around(&[UNKNOWN_CALL], BY_EBP, &[]));
    let (_, text, _) = after(BY_EBP);
    assert!(text.contains("left another value"), "{text}");
    assert!(!text.contains("under "), "{text}");
    // mov dword [ebp-8], 5, by the function itself
    let own = Bytes(&[0xc7, 0x45, 0xf8, 5, 0, 0, 0]);
    let (seen, ..) = around(&[UNKNOWN_CALL], &[0xc3], &[own]);
    assert_eq!(seen.level, "candidate");
    // mov dword [eax-0Ch], 5, which takes nothing
    let mut near = BY_EBP.to_vec();
    near[4] = 0xf4;
    let (seen, text, _) = around(&[UNKNOWN_CALL], &near, &[]);
    assert_eq!(seen.level, "conditional", "{text}");

    // by the ESP that a routine with a call gives back
    for (at, level) in [(KEPT, "candidate"), (KEPT - 4, "conditional")] {
        let mut made = Passing::new();
        let (first, _) = made.unnamed(&[UNKNOWN_CALL, RET]);
        let (routine, _) = made.unnamed(&[Bytes(&stores([(at, 5)]))]);
        let calls = [ENTER, KEEP, Call(first), Call(routine)];
        let (start, site) = made.unnamed(&[&calls[..], &[TAKE, TABLE, BY_EDX, LEAVE]].concat());
        let (seen, text, _) = answer(made, start, site);
        assert_eq!(seen.level, level, "{text}");
        assert_eq!(text.contains(step), at == KEPT, "{text}");
    }

    let mut made = Passing::new();
    let (routine, _) = made.unnamed(&[Bytes(BY_EBP)]);
    let first = [ENTER, KEEP, TAKE, TABLE, BY_EDX];
    let second = [Call(routine), TAKE, TABLE, BY_EDX, LEAVE];
    let (start, last) = made.unnamed(&[&first[..], &second].concat());
    // after the 14 bytes of the first four pieces
    let sites = [start + 14, last];
    made.passes(made.app.leaf, start);
    let file = made.app.package.build();
    let options = VcallOptions::default();
    let together = ask(&[&file], &sites, &options).answers;
    let together: Vec<Seen> = together.into_iter().map(Result::unwrap).collect();
    let apart = sites.map(|site| one(&[&file], site, &options));
    assert_eq!(together, apart);
    let levels = apart.map(|seen| seen.level);
    assert_eq!(levels, ["conditional", "candidate"]);
}

/// A routine that writes by the ESP of a caller that does not know it may write over any position,
/// unless it writes in the arguments that it removes.
#[test]
fn a_number_left_by_an_unknown_stack_pointer_leaves_nothing_supposed() {
    // mov dword [esp+4], 5; ret 4
    let mut own = stores([(4, 5)]);
    own.pop();
    own.extend([0xc2, 4, 0]);
    let mut above = stores([(8, 5)]);
    above.pop();
    above.extend([0xc2, 4, 0]);
    // test eax, eax; je over the first of the two, that remove different counts
    let mut counts = vec![0x85, 0xc0, 0x74, above.len() as u8];
    counts.extend(&above);
    counts.extend(&above);
    let last = counts.len() - 2;
    counts[last] = 8;
    // mov dword [edx+1Ch], 5; ret, where nothing says that EDX is an address of the frame
    let foreign = vec![0xc7, 0x42, KEPT as u8, 5, 0, 0, 0, 0xc3];
    for (code, level) in [
        (stores([(KEPT, 5)]), "candidate"),
        (stores([(4, 5)]), "candidate"),
        (above, "candidate"),
        (counts, "candidate"),
        (own, "conditional"),
        (foreign, "conditional"),
        (vec![0xc3], "conditional"),
        // mov [esp+8], edx; ret 4 and mov [esp+4], edx; ret 4
        (vec![0x89, 0x54, 0x24, 8, 0xc2, 4, 0], "candidate"),
        (vec![0x89, 0x54, 0x24, 4, 0xc2, 4, 0], "conditional"),
        // test eax, eax; je over mov [esp+1Ch], edx; ret
        (
            vec![0x85, 0xc0, 0x74, 4, 0x89, 0x54, 0x24, KEPT as u8, 0xc3],
            "candidate",
        ),
    ] {
        let (seen, text, cut) = around(&[UNKNOWN_CALL], &code, &[]);
        assert_eq!((seen.level, cut), (level, 0), "{code:02x?} {text}");
        let told = text.contains(" writes at a place of the frame that is not known, and may");
        assert_eq!(told, level == "candidate", "{text}");
    }
    // more values than a summary holds
    let far = (0..=MOST_LEFT as u32).map(|at| (KEPT + 4 * at, 5));
    let (seen, text, cut) = around(&[UNKNOWN_CALL], &stores(far), &[]);
    assert_eq!(cut, 1, "{text}");
    assert_ne!(seen.level, "conditional");
}

/// A write in a variable of the module or in the block of the thread is in no frame, so it does not
/// hide the number that the routine left before it. Neither does one by an address that is not known.
#[test]
fn a_write_out_of_every_frame_hides_no_number() {
    let mut store = stores([(KEPT, 5)]);
    store.pop();
    let cell = 0x40_1000_u32.to_le_bytes();
    let global = [&[0xc7, 0x05][..], &cell, &[6, 0, 0, 0]].concat(); // mov dword [cell], 6
    let by_ecx = [&[0xb9][..], &cell, &[0x89, 0x11]].concat(); // mov ecx, cell; mov [ecx], edx
    // xor ecx, ecx; mov fs:[ecx+14h], edx
    let thread = vec![0x31, 0xc9, 0x64, 0x89, 0x51, 0x14];
    let foreign = vec![0x89, 0x11]; // mov [ecx], edx
    for (code, level) in [
        (global, "candidate"),
        (by_ecx, "candidate"),
        (thread, "candidate"),
        (foreign, "candidate"),
    ] {
        let (seen, text, cut) = after(&[&store[..], &code, &[0xc3]].concat());
        assert_eq!((seen.level, cut), (level, 0), "{code:02x?} {text}");
    }
}

/// A routine with an exception frame whose handler never returns, before which it leaves
/// a number. The handler goes by `stub`, and `rest` puts what is after that.
fn protected(package: &mut Package, stub: &str, rest: &dyn Fn(&mut Package)) -> u32 {
    let handle = package.method();
    package.export(stub, handle);
    let raise = package.method();
    package.export("@System@@RaiseAgain$qqrv", raise);
    package.align();
    // push ebp; mov ebp, esp; mov dword [ebp+20h], 5; xor eax, eax; push ebp; push handler
    let start = package.put(&[
        0x55, 0x8b, 0xec, 0xc7, 0x45, 0x20, 5, 0, 0, 0, 0x33, 0xc0, 0x55, 0x68,
    ]);
    let handler = package.pointer(0);
    // push fs:[eax]; mov fs:[eax], esp; nop
    package.put(&[0x64, 0xff, 0x30, 0x64, 0x89, 0x20, 0x90]);
    // xor eax, eax; pop edx; pop ecx; pop ecx; mov fs:[eax], edx; jmp over the handler
    package.put(&[0x33, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10, 0xe9]);
    let over = package.dword(0);
    let jump = |package: &mut Package, op: u8, to: u32| {
        let at = package.put(&[op]);
        package.put(&to.wrapping_sub(at + 5).to_le_bytes());
        at
    };
    let at = jump(package, 0xe9, handle);
    package.patch(handler, at);
    rest(package);
    jump(package, 0xe8, raise);
    package.patch(over, package.here() - (over + 4));
    package.leave_unrelocated(over);
    // pop ebp; ret
    package.put(&[0x5d, 0xc3]);
    start
}

/// The write that closes an exception frame is in the block of the thread, so it hides nothing.
#[test]
fn the_end_of_an_exception_frame_hides_no_number() {
    let kept = |routine, _: &Passing| vec![ENTER, KEEP, Call(routine), TAKE, TABLE, BY_EDX, LEAVE];
    let any = "@System@@HandleAnyException$qqrv";
    let routine: Routine<'_> = &|package| protected(package, any, &|_| ());
    let (seen, text, cut) = calling(routine, &kept);
    assert_eq!((seen.level, cut), ("candidate", 0), "{text}");
    assert!(text.contains(" left another value in the frame"), "{text}");
}

/// A table of an `on` with more entries than one may have leaves the frame of a routine unknown, so
/// nothing shows that it returns without a frame linked, and the answer says why.
#[test]
fn an_answer_says_that_a_limit_hides_whether_a_callee_links_a_frame() {
    let kept = |routine, _: &Passing| vec![ENTER, KEEP, Call(routine), TAKE, TABLE, BY_EDX, LEAVE];
    let on = |entries: u32| {
        let table = move |package: &mut Package| {
            let end = package.dword(entries) + 4 + 8 * entries;
            for _ in 0..entries {
                // any class, and the code after the table
                package.pointer(BASE + 0x1000);
                package.pointer(end);
            }
        };
        let any = "@System@@HandleOnException$qqrv";
        calling(&|package| protected(package, any, &table), &kept)
    };
    let (seen, text, cut) = on(MAX_ON_ENTRIES);
    assert_eq!((seen.level, cut), ("candidate", 0), "{text}");
    let (seen, text, cut) = on(MAX_ON_ENTRIES + 1);
    assert_eq!((seen.level, cut), ("incomplete", 1), "{text}");
    assert!(text.contains("quota OnEntries"), "{text}");
}

/// A jump to other code ends a routine as a return does, whether or not something shows that a
/// function starts there. That code keeps the frame of the caller by the convention.
#[test]
fn a_routine_that_ends_in_a_jump_leaves_what_it_wrote_before() {
    let kept = |routine, _: &Passing| vec![ENTER, KEEP, Call(routine), TAKE, TABLE, BY_EDX, LEAVE];
    let write = stores([(KEPT, 5)]);
    let write = &write[..write.len() - 1];
    // sub esp, 4; the write; no add
    let moved = [
        &[0x83, 0xec, 4][..],
        &stores([(KEPT + 4, 5)])[..write.len()],
    ]
    .concat();
    // test ecx, ecx; je over the write
    let maybe = [&[0x85, 0xc9, 0x74, write.len() as u8][..], write].concat();
    // test ecx, ecx; je to the other routine; the write; ret
    let either = |package: &mut Package, other: u32, code: &[u8]| {
        let start = package.put(&[0x85, 0xc9, 0x0f, 0x84]);
        package.put(&other.wrapping_sub(start + 8).to_le_bytes());
        package.put(code);
        package.put(&[0xc3]);
        start
    };
    let jump = |package: &mut Package, other: u32, code: &[u8]| {
        let start = package.put(code);
        let at = package.put(&[0xe9]);
        package.put(&other.wrapping_sub(at + 5).to_le_bytes());
        start
    };
    for named in [false, true] {
        let ends = |put: &dyn Fn(&mut Package, u32) -> u32| {
            let routine: Routine<'_> = &|package| {
                let other = package.method();
                if named {
                    package.export("@App@Other$qqrv", other);
                }
                package.align();
                put(package, other)
            };
            let (seen, text, cut) = calling(routine, &kept);
            let told = text.contains(" left another value in the frame");
            // The callers of a function after a flow that is not exact give no class.
            let honest = if named { "conditional" } else { "candidate" };
            let level = if told { "candidate" } else { honest };
            assert_eq!((seen.level, cut), (level, 0), "{text}");
            told
        };
        assert!(ends(&|package, other| jump(package, other, write)));
        // a routine that is only the jump, to one that writes and to one that does not
        let whole = stores([(KEPT, 5)]);
        for (code, leaves) in [(&whole[..], true), (&[0xc3][..], false)] {
            let only = ends(&|package, _| {
                let other = package.put(code);
                if named {
                    package.export("@App@Real$qqrv", other);
                }
                package.align();
                jump(package, other, &[])
            });
            assert_eq!(only, leaves);
        }
        let on_one_path = ends(&|package, other| jump(package, other, &maybe));
        assert!(on_one_path);
        if named {
            // That code gets another stack pointer than a return would give, after the write.
            let moved = ends(&|package, other| jump(package, other, &moved));
            assert!(moved);
        }
        let before = ends(&|package, other| either(package, other, write));
        assert!(before);
        let after = ends(&|package, other| {
            let code = [write, &[0x85, 0xc9, 0x0f, 0x84]].concat();
            let start = package.put(&code);
            package.put(
                &other
                    .wrapping_sub(start + code.len() as u32 + 4)
                    .to_le_bytes(),
            );
            package.put(&[0xc3]);
            start
        });
        assert!(after);
    }
}

/// The shapes by which a body gets a number and the place where it leaves it.
#[test]
fn a_routine_leaves_a_number_however_it_gets_there() {
    // push ebp; mov ebp, esp; the code; and mov esp, ebp; pop ebp; ret
    let framed = |code: &[u8]| {
        let leave = [0x8b, 0xe5, 0x5d, 0xc3];
        [&[0x55, 0x8b, 0xec][..], code, &leave].concat()
    };
    // lea esp, [ebp+24h]; push 5
    let raised = framed(&[0x8d, 0x65, 0x24, 0x6a, 5]);
    // lea esp, [ebp-24h]; push 5
    let lowered = framed(&[0x8d, 0x65, 0xdc, 0x6a, 5]);
    // lea ecx, [esp+1Ch]; mov dword [ecx*1], 5; ret
    let indexed = vec![
        0x8d, 0x4c, 0x24, KEPT as u8, 0xc7, 0x04, 0x0d, 0, 0, 0, 0, 5, 0, 0, 0, 0xc3,
    ];
    // or ecx, -1; mov [esp+1Ch], ecx; ret
    let ones = vec![0x83, 0xc9, 0xff, 0x89, 0x4c, 0x24, KEPT as u8, 0xc3];
    for (code, level) in [
        (raised, "candidate"),
        (lowered, "conditional"),
        (indexed, "candidate"),
        (ones, "candidate"),
    ] {
        let (seen, text, cut) = after(&code);
        assert_eq!((seen.level, cut), (level, 0), "{code:02x?} {text}");
    }
}

/// After a call of its own a routine still knows its frame, a saved register and what it keeps there
/// under the convention, which the caller supposes too. It does not know its ESP. A call after the
/// write is not taken to put back what was there.
#[test]
fn a_routine_that_calls_another_leaves_a_number_after_the_call() {
    let call = [0xff, 0xd2]; // call edx
    let write = [0xc7, 0x45, KEPT as u8 + 4, 5, 0, 0, 0]; // mov dword [ebp+20h], 5
    let framed = |code: &[&[u8]]| {
        let leave = [0x8b, 0xe5, 0x5d, 0xc3];
        [&[0x55, 0x8b, 0xec][..], &code.concat(), &leave].concat()
    };
    // push ebx; mov ebx, 5; the call; mov [ebp+20h], ebx; mov ebx, [ebp-4]
    let kept = framed(&[
        &[0x53, 0xbb, 5, 0, 0, 0],
        &call,
        &[0x89, 0x5d, 0x20, 0x8b, 0x5d, 0xfc],
    ]);
    let by_esp = [&call[..], &stores([(KEPT, 5)])].concat();
    for (code, level) in [
        (framed(&[&call, &write]), "candidate"),
        (kept, "candidate"),
        (framed(&[&write, &call]), "candidate"),
        (by_esp, "conditional"),
    ] {
        let (seen, text, cut) = after(&code);
        assert_eq!((seen.level, cut), (level, 0), "{code:02x?} {text}");
    }
}

/// The answer after a routine that calls the one of `inner` between `before` and `after`.
fn nested(inner: &[u8], before: &[u8], last: &[u8]) -> (Seen, String, u64) {
    let routine = |package: &mut Package| {
        let inner = package.put(inner);
        apart(package);
        let code = [Bytes(before), Call(inner), Bytes(last)];
        super::put(package, &code).0
    };
    calling(&routine, &|routine, _| {
        [ENTER, KEEP, Call(routine), TAKE, TABLE, BY_EDX, LEAVE].to_vec()
    })
}

/// A routine knows its ESP after a call of one whose returns all remove the same bytes, so it leaves
/// what it puts by ESP in the frame of its caller. It leaves nothing by an ESP that they do not
/// tell.
#[test]
fn a_routine_knows_its_stack_after_one_whose_returns_tell_what_they_remove() {
    const PUSH: [u8; 1] = [0x52]; // push edx
    let pop = |at: u32| [&[0x5a][..], &stores([(at, 5)])].concat(); // pop edx
    let ret_4 = [0xc2, 4, 0];
    // test eax, eax; je over the first return
    let either = |one: &[u8], other: &[u8]| {
        let over = [0x85, 0xc0, 0x74, one.len() as u8];
        [&over[..], one, other].concat()
    };
    for (name, inner, before, last, level) in [
        ("ret", vec![0xc3], &PUSH[..], pop(KEPT), "candidate"),
        (
            "the place above",
            vec![0xc3],
            &PUSH,
            pop(KEPT + 4),
            "conditional",
        ),
        (
            "ret 4",
            ret_4.to_vec(),
            &PUSH,
            stores([(KEPT, 5)]),
            "candidate",
        ),
        (
            "ret 4, a place above",
            ret_4.to_vec(),
            &PUSH,
            pop(KEPT),
            "conditional",
        ),
        (
            "two equal returns",
            either(&[0xc3], &[0xc3]),
            &PUSH,
            pop(KEPT),
            "candidate",
        ),
        (
            "two that differ",
            either(&[0xc3], &ret_4),
            &PUSH,
            pop(KEPT),
            "conditional",
        ),
    ] {
        let (seen, text, cut) = nested(&inner, before, &last);
        assert_eq!((seen.level, cut), (level, 0), "{name}: {text}");
    }
}

/// A routine that calls nothing and leaves ESP where nobody can tell may leave it over the frame of
/// its caller, where the caller writes next. That takes away only what a write by the stack may
/// change.
#[test]
fn a_routine_that_moves_the_stack_of_its_caller_leaves_nothing_supposed_of_the_next_push() {
    // pop ecx; sub esp, eax; push ecx; ret
    let moves = [0x59, 0x2b, 0xe0, 0x51, 0xc3];
    // push ecx; pop ecx; ret
    let keeps = [0x51, 0x59, 0xc3];
    // push 5; add esp, 4
    let push = [Bytes(&[0x6a, 5, 0x83, 0xc4, 4])];
    for (code, next, level) in [
        (&moves[..], &[][..], "conditional"),
        (&moves, &push, "candidate"),
        (&keeps, &push, "conditional"),
    ] {
        let (seen, text, cut) = then(code, next);
        assert_eq!((seen.level, cut), (level, 0), "{code:02x?} {text}");
    }
}

/// A routine that leaves more values than its summary holds may have left one anywhere, and the
/// answer says that a ceiling cut it.
#[test]
fn an_answer_says_that_the_summary_of_a_callee_is_cut() {
    let from = |count: usize, step: u32| {
        let far = (0..count).map(|at| (KEPT + 4 + step * at as u32, 5));
        after(&stores(far))
    };
    let (seen, text, cut) = from(MOST_LEFT, 8);
    assert_eq!((seen.level, cut), ("conditional", 0), "{text}");
    // mov dword [edx+at], 5 for each, where EDX is no address of the frame
    let mut foreign: Vec<u8> = (0..=MOST_LEFT as u8)
        .flat_map(|at| [0xc7, 0x42, 4 * at, 5, 0, 0, 0])
        .collect();
    foreign.push(0xc3);
    let (seen, text, cut) = after(&foreign);
    assert_eq!((seen.level, cut), ("conditional", 0), "{text}");
    for count in [MOST_LEFT + 1, 2 * MOST_LEFT] {
        let (seen, text, cut) = from(count, 8);
        assert_eq!(cut, 1, "{text}");
        assert_ne!(seen.level, "conditional");
        // The ones that follow each other are told without their values.
        let (seen, text, cut) = from(count, 4);
        assert_eq!((seen.level, cut), ("conditional", 0), "{text}");
    }
}

/// A routine whose body a quota does not let read gives no answer that hides it. A smaller one with
/// the same store takes the class away.
#[test]
fn an_answer_says_that_a_quota_refused_the_body_of_a_callee() {
    let body = |size: usize| {
        let mut code = vec![0x90; size];
        code.extend(stores([(KEPT, 5)]));
        after(&code)
    };
    let (seen, text, cut) = body(1_000);
    assert_eq!((seen.level, cut), ("candidate", 0), "{text}");
    let (seen, text, cut) = body(40_000);
    assert_eq!((seen.level, cut), ("incomplete", 1), "{text}");
}

/// What puts a routine and gives its start.
type Routine<'r> = &'r dyn Fn(&mut Package) -> u32;
/// The code of a function that calls the routine at an address.
type Caller<'c> = &'c dyn Fn(u32, &Passing) -> Vec<Code<'static>>;

/// The answer of the function that `code` gives for the start of `routine`, as [`after`] gives it.
fn calling(routine: Routine<'_>, code: Caller<'_>) -> (Seen, String, u64) {
    let mut made = Passing::new();
    let package = &mut made.app.package;
    package.align();
    let routine = routine(package);
    apart(package);
    let (start, site) = made.unnamed(&code(routine, &made));
    answer(made, start, site)
}

/// Puts `first` and a jump over `distance` bytes to a store in the place of [`KEEP`].
fn far(package: &mut Package, first: &[u8], distance: u32) -> u32 {
    far_to(package, first, distance, &stores([(KEPT, 5)]))
}

fn far_to(package: &mut Package, first: &[u8], distance: u32, code: &[u8]) -> u32 {
    let start = package.put(&[first, &[0xe9]].concat());
    package.dword(distance);
    package.leave_unrelocated(start + first.len() as u32 + 1);
    package.put(&vec![0xcc; distance as usize]);
    package.put(code);
    start
}

/// Puts `code` and, after `distance` bytes, a jump back to it.
fn behind(package: &mut Package, distance: u32, code: &[u8]) -> u32 {
    let to = package.put(code);
    package.put(&vec![0xcc; distance as usize]);
    super::put(package, &[Jump(to)]).0
}

/// A routine that is called or, when `is_called`, one that only calls it.
fn itself_or_who_calls(package: &mut Package, routine: u32, is_called: bool) -> u32 {
    if !is_called {
        return routine;
    }
    apart(package);
    super::put(package, &[Call(routine), RET]).0
}

/// The code of a function that keeps its object in EBX over a call of `routine`.
fn in_ebx(routine: u32, _: &Passing) -> Vec<Code<'static>> {
    // push ebx; mov ebx, eax; the call; mov eax, ebx; and pop ebx; ret
    let [keep, hand] = [Bytes(&[0x53, 0x8b, 0xd8]), Bytes(&[0x8b, 0xc3])];
    let leave = Bytes(&[0x5b, 0xc3]);
    vec![keep, Call(routine), hand, TABLE, BY_EDX, leave]
}

/// Puts a jump through a table of `entries` to the same store.
fn table(package: &mut Package, entries: u32) -> u32 {
    // cmp ecx, last; ja over the jump; jmp [ecx*4+table]
    let start = package.put(&[0x81, 0xf9]);
    package.dword(entries - 1);
    package.put(&[0x77, 7, 0xff, 0x24, 0x8d]);
    let at = package.dword(0);
    let next = package.put(&stores([(KEPT, 5)]));
    package.align();
    package.patch(at, package.here());
    for _ in 0..entries {
        package.pointer(next);
    }
    start
}

/// Puts a bounded jump through a table to the same store, with `between` instructions after its test.
fn chained(package: &mut Package, between: u32) -> u32 {
    // cmp ecx, 1; ja over the jump; nop; jmp [ecx*4+table]
    let start = package.put(&[0x83, 0xf9, 1, 0x77, between as u8 + 7]);
    package.put(&vec![0x90; between as usize]);
    package.put(&[0xff, 0x24, 0x8d]);
    let at = package.dword(0);
    let next = package.put(&stores([(KEPT, 5)]));
    package.align();
    package.patch(at, package.here());
    package.pointer(next);
    package.pointer(next);
    start
}

/// `mov ecx, edx`. A routine that only jumps is read as where it goes.
const OTHER: &[u8] = &[0x8b, 0xca];

/// Three routines of which a limit leaves a part out, with the name of each.
const CUT: [(Routine<'static>, &str); 3] = [
    (&|package| far(package, OTHER, FLOW_LIMIT), "Span"),
    (
        &|package| table(package, MAX_TABLE_ENTRIES + 1),
        "TableEntries",
    ),
    // The compare, the branch and the jump count too.
    (
        &|package| chained(package, MAX_BOUND_CHAIN - 2),
        "BoundSearch",
    ),
];

/// A jump past the reach of a flow and a table with more entries than one may have hide the rest of
/// a routine as a quota does, and the answer says it. A nearer jump and a smaller table are read.
#[test]
fn an_answer_says_that_the_reach_of_a_flow_cut_the_body_of_a_callee() {
    let kept = |routine, _: &Passing| vec![ENTER, KEEP, Call(routine), TAKE, TABLE, BY_EDX, LEAVE];
    let whole: [Routine<'_>; 4] = [
        &|package| far(package, OTHER, FLOW_LIMIT - 0x100),
        &|package| far(package, &[], FLOW_LIMIT),
        &|package| table(package, MAX_TABLE_ENTRIES),
        &|package| chained(package, MAX_BOUND_CHAIN - 3),
    ];
    for routine in whole {
        let (seen, text, cut) = calling(routine, &kept);
        assert_eq!((seen.level, cut), ("candidate", 0), "{text}");
    }
    let in_ebp = |routine, _: &Passing| {
        // as `in_ebx`, with EBP
        let [keep, hand] = [Bytes(&[0x55, 0x8b, 0xe8]), Bytes(&[0x8b, 0xc5])];
        let leave = Bytes(&[0x5d, 0xc3]);
        vec![keep, Call(routine), hand, TABLE, BY_EDX, leave]
    };
    for (routine, limit) in CUT {
        for code in [kept, in_ebx, in_ebp] {
            let (seen, text, cut) = calling(routine, &code);
            assert_eq!((seen.level, cut), ("incomplete", 1), "{text}");
            assert!(text.contains(&format!("quota {limit}")), "{text}");
        }
    }
}

/// Every answer after the call depends on the part that is not read, which may give back another
/// EBP, remove any number of bytes or return with an exception frame linked. One before the call is
/// refused with them.
#[test]
fn a_part_left_out_of_a_callee_takes_every_answer_of_its_callers() {
    // The class comes from a cast, and is kept in the frame.
    let object = |made: &Passing| {
        let [load, of, cast, ..] = cast_to(made.app.leaf.cell, made.cast);
        [load, of, cast, KEEP, TAKE, TABLE, BY_EDX]
    };
    let before =
        |routine, made: &Passing| [&[ENTER], &object(made)[..], &[Call(routine), LEAVE]].concat();
    let constant = |routine, made: &Passing| {
        let table = Address(0xba, made.app.leaf.vmt);
        vec![ENTER, Call(routine), table, BY_EDX, LEAVE]
    };
    let later =
        |routine, made: &Passing| [&[ENTER, Call(routine)], &object(made)[..], &[LEAVE]].concat();
    let read: [Routine<'_>; 2] = [
        &|package| far(package, OTHER, FLOW_LIMIT - 0x100),
        &|package| far(package, &[], FLOW_LIMIT),
    ];
    let codes: [Caller<'_>; 3] = [&before, &constant, &later];
    for code in codes {
        for routine in read {
            let (whole, text, cut) = calling(routine, code);
            assert_eq!((whole.level, cut), ("conditional", 0), "{text}");
        }
        for (routine, _) in CUT {
            let (seen, text, cut) = calling(routine, code);
            assert_eq!((seen.level, cut), ("incomplete", 1), "{text}");
        }
    }
}

/// `xor ebx, ebx; ret`.
const CLEARS: &[u8] = &[0x33, 0xdb, 0xc3];
/// `pop ecx; xor eax, eax; push ebp; push ecx; push fs:[eax]; mov fs:[eax], esp; jmp ecx`.
const LINKS: &[u8] = &[
    0x59, 0x33, 0xc0, 0x55, 0x51, 0x64, 0xff, 0x30, 0x64, 0x89, 0x20, 0xff, 0xe1,
];
/// What a routine does, with the level of the answer when the function calls it and when another
/// routine does.
const CODES: [(&[u8], [&str; 2]); 4] = [
    // push ebx; pop ebx; ret
    (&[0x53, 0x5b, 0xc3], ["conditional"; 2]),
    (CLEARS, ["candidate", "conditional"]),
    // xor ebp, ebp; ret
    (&[0x33, 0xed, 0xc3], ["conditional"; 2]),
    (LINKS, ["unknown", "conditional"]),
];

/// The code of a routine that only jumps is where it goes, however far that is. All that it does to
/// who calls it, directly or by another routine, is known there.
#[test]
fn a_routine_that_only_jumps_is_the_code_where_it_goes() {
    for (code, levels) in CODES {
        for is_called in [false, true] {
            let ahead = [0, FLOW_LIMIT, 2 * FLOW_LIMIT].map(|distance| (false, distance));
            let back = [0, FLOW_LIMIT].map(|distance| (true, distance));
            let seen = [&ahead[..], &back].concat();
            let seen: Vec<_> = seen
                .into_iter()
                .map(|(is_behind, distance)| {
                    let routine = |package: &mut Package| {
                        let start = match is_behind {
                            true => behind(package, distance, code),
                            false => far_to(package, &[], distance, code),
                        };
                        // No other code is in the reach of the routine, whatever the distance.
                        package.put(&vec![0xcc; FLOW_LIMIT as usize]);
                        itself_or_who_calls(package, start, is_called)
                    };
                    let (seen, text, cut) = calling(&routine, &in_ebx);
                    assert_eq!(cut, 0, "{text}");
                    (seen.level, seen.missing, seen.assumed)
                })
                .collect();
            assert_eq!(
                seen[0].0,
                levels[usize::from(is_called)],
                "{code:x?} {is_called}"
            );
            for other in &seen[1..] {
                assert_eq!(&seen[0], other, "{code:x?} {is_called}");
            }
        }
    }
}

/// Where the header of the last section of `file` is, the address of the section and its bytes.
fn last_section(file: &[u8]) -> (usize, u32, usize) {
    let at = file.windows(5).position(|name| name == b".more").unwrap();
    let field = |of: usize| u32::from_le_bytes(file[at + of..][..4].try_into().unwrap());
    (at, BASE + field(12), field(20) as usize)
}

/// Makes `code` all that the last section of `file` has.
fn fill_the_last_section(file: &mut Vec<u8>, code: &[u8]) {
    let (at, start, data) = last_section(file);
    let size = code.len() as u32;
    let image = (start - BASE + size).next_multiple_of(0x1000);
    // the virtual size, the size in the file, the flags of code and the size of the image
    let sizes = [(at + 8, size), (at + 16, size), (at + 36, 0x6000_0020)];
    let header = u32::from_le_bytes(file[0x3c..0x40].try_into().unwrap()) as usize;
    for (at, value) in sizes.into_iter().chain([(header + 0x50, image)]) {
        file[at..][..4].copy_from_slice(&value.to_le_bytes());
    }
    file.truncate(data);
    file.extend(code);
}

/// The answer of the function that calls a routine, or one that calls it, which is a jump to `code`
/// in another section, with `part` after the jump, given the distance from there to the part.
fn in_another_section(
    part: &[u8],
    code: &dyn Fn(u32) -> Vec<u8>,
    is_called: bool,
) -> (Seen, String, u64) {
    // The function that asks is before the routine, out of its reach.
    let made = |asked, distance| {
        let mut made = Passing::new();
        made.app.package.more_sections = 1;
        let (caller, site) = made.unnamed(&in_ebx(asked, &made));
        made.passes(made.app.leaf, caller);
        let package = &mut made.app.package;
        apart(package);
        package.align();
        let start = package.put(&[0xe9]);
        package.dword(distance);
        package.leave_unrelocated(start + 1);
        package.put(part);
        let asked = itself_or_who_calls(package, start, is_called);
        (package.build(), asked, start + 5, site)
    };
    let (file, asked, next, _) = made(BASE, 0);
    let distance = last_section(&file).1 - next;
    let (mut file, .., site) = made(asked, distance);
    let mut code = code(distance.wrapping_neg());
    code.resize(0x200, 0xcc);
    fill_the_last_section(&mut file, &code);
    answer_in(&file, site)
}

/// The code of a routine that only jumps to another section is there, near as the section may be,
/// and no flow holds what it does after it comes back.
#[test]
fn a_routine_that_only_jumps_to_another_section_is_the_code_there() {
    for is_called in [false, true] {
        for (code, levels) in CODES {
            let near = |package: &mut Package| {
                let start = far_to(package, &[], 0, code);
                package.put(&vec![0xcc; FLOW_LIMIT as usize]);
                itself_or_who_calls(package, start, is_called)
            };
            let (near, ..) = calling(&near, &in_ebx);
            let (seen, text, cut) = in_another_section(&[], &|_| code.to_vec(), is_called);
            let told = (seen.level, cut);
            assert_eq!(
                told,
                (levels[usize::from(is_called)], 0),
                "{code:x?} {text}"
            );
            assert_eq!(seen.assumed, near.assumed, "{code:x?} {is_called}");
        }
        // jmp
        let back = |to: u32| [&[0xe9][..], &to.wrapping_sub(5).to_le_bytes()].concat();
        let (seen, text, cut) = in_another_section(LINKS, &back, is_called);
        assert_eq!((seen.level, cut), ("incomplete", 1), "{is_called} {text}");
    }
}

/// The code of a routine that only jumps may end its section with a call that does not return. What
/// comes after the call is no code, so the routine does not come back.
#[test]
fn a_routine_that_ends_its_section_from_far_does_not_come_back() {
    let made = |distance: u32, is_called, routine, asked| {
        let mut made = Passing::new();
        made.app.package.more_sections = 1;
        // jmp to itself
        let (stops, _) = made.unnamed(&[Bytes(&[0xeb, 0xfe])]);
        let (caller, site) = made.unnamed(&in_ebx(asked, &made));
        made.passes(made.app.leaf, caller);
        // The routine starts the last section.
        let asked = itself_or_who_calls(&mut made.app.package, routine, is_called);
        let mut file = made.app.package.build();
        let start = last_section(&file).1;
        let mut code = [&[0xe9][..], &distance.to_le_bytes()].concat();
        code.resize(code.len() + distance as usize, 0xcc);
        code.extend(OTHER);
        code.push(0xe8);
        let next = start + code.len() as u32 + 4;
        code.extend(stops.wrapping_sub(next).to_le_bytes());
        fill_the_last_section(&mut file, &code);
        (file, start, asked, site)
    };
    for is_called in [false, true] {
        let [near, far] = [0, FLOW_LIMIT].map(|distance| {
            let (_, start, ..) = made(distance, is_called, BASE, BASE);
            let (_, _, asked, _) = made(distance, is_called, start, BASE);
            let (file, .., site) = made(distance, is_called, start, asked);
            let (seen, text, cut) = answer_in(&file, site);
            assert_eq!((seen.level, cut), ("conditional", 0), "{distance} {text}");
            (seen.missing, seen.assumed)
        });
        assert_eq!(near, far, "{is_called}");
    }
}

/// No flow holds a routine that jumps far and comes back to what follows the jump, so the limit is
/// the answer. A flow of one that jumps near holds both parts.
#[test]
fn a_routine_that_comes_back_from_far_is_cut() {
    // nothing; mov ecx, edx; and ret after a jump that is taken when eax is zero
    let ways: [(&[u8], &[u8]); 3] = [
        (&[], &[0xe9]),
        (OTHER, &[0xe9]),
        (&[0x85, 0xc0], &[0x0f, 0x84]),
    ];
    for (first, jump) in ways {
        for (part, near, is_called) in [
            (CLEARS, "candidate", false),
            (LINKS, "unknown", false),
            (LINKS, "conditional", true),
        ] {
            for distance in [0, FLOW_LIMIT] {
                let routine = |package: &mut Package| {
                    let start = package.put(&[0xe9]);
                    package.dword(part.len() as u32 + distance);
                    package.leave_unrelocated(start + 1);
                    let back = package.put(part);
                    package.put(&vec![0xcc; distance as usize]);
                    package.put(&[first, jump].concat());
                    let at = package.here();
                    package.dword(back.wrapping_sub(at + 4));
                    package.leave_unrelocated(at);
                    package.put(&[0xc3]);
                    package.put(&vec![0xcc; FLOW_LIMIT as usize]);
                    itself_or_who_calls(package, start, is_called)
                };
                let (seen, text, cut) = calling(&routine, &in_ebx);
                let told = match distance {
                    0 => (near, 0),
                    _ => ("incomplete", 1),
                };
                assert_eq!((seen.level, cut), told, "{jump:x?} {is_called} {text}");
            }
        }
    }
}

/// The limit is the answer too when a routine only jumps to an exported one that comes back.
#[test]
fn a_routine_that_jumps_to_one_that_comes_back_is_cut() {
    for (distance, told) in [(0, ("conditional", 0)), (FLOW_LIMIT, ("incomplete", 1))] {
        let routine = |package: &mut Package| {
            let start = package.put(&[0xe9]);
            package.dword(CLEARS.len() as u32 + distance);
            package.leave_unrelocated(start + 1);
            package.export("@App@Comes$qqrv", start);
            let back = package.put(CLEARS);
            package.put(&vec![0xcc; distance as usize]);
            super::put(package, &[Jump(back)]);
            package.put(&vec![0xcc; FLOW_LIMIT as usize]);
            super::put(package, &[Jump(start)]).0
        };
        let (seen, text, cut) = calling(&routine, &in_ebx);
        assert_eq!((seen.level, cut), told, "{text}");
    }
}

/// The code of such a routine that goes on far ahead does not come back. A routine that calls it
/// keeps what it says of the frames, as when it calls one that goes on there itself.
#[test]
fn a_routine_that_goes_on_from_far_does_not_come_back() {
    let onward = [&[0xe9][..], &FLOW_LIMIT.to_le_bytes()].concat();
    for first in [&[][..], OTHER] {
        let code = [first, &onward].concat();
        let routine = |package: &mut Package| {
            let start = far_to(package, &[], FLOW_LIMIT, &code);
            package.leave_unrelocated(package.here() - 4);
            package.put(&vec![0xcc; FLOW_LIMIT as usize]);
            package.put(&[0xc3]);
            itself_or_who_calls(package, start, true)
        };
        let (seen, text, cut) = calling(&routine, &in_ebx);
        assert_eq!((seen.level, cut), ("conditional", 0), "{first:x?} {text}");
    }
}

/// The code where routines only jump is read once however many they are, and what is said of each
/// does not depend on which was asked first.
#[test]
fn the_code_where_routines_only_jump_is_read_once() {
    let asked = |routines: usize, size: usize, is_called: bool, is_reversed: bool| {
        let mut made = Passing::new();
        let package = &mut made.app.package;
        package.align();
        let code = [&OTHER.repeat(size)[..], &[0xc3]].concat();
        let to = package.put(&code);
        package.put(&vec![0xcc; FLOW_LIMIT as usize]);
        let routines: Vec<_> = (0..routines)
            .map(|_| {
                let start = super::put(package, &[Jump(to)]).0;
                let start = itself_or_who_calls(package, start, is_called);
                apart(package);
                start
            })
            .collect();
        let mut sites: Vec<_> = routines
            .iter()
            .map(|&routine| {
                let (start, site) = made.unnamed(&in_ebx(routine, &made));
                made.passes(made.app.leaf, start);
                site
            })
            .collect();
        if is_reversed {
            sites.reverse();
        }
        let file = made.app.package.build();
        let (out, work, _) = spent(&[&file], &sites, false, Budget::default().limits());
        let text = String::from_utf8(out).unwrap();
        let mut lines: Vec<_> = text.lines().map(str::to_owned).collect();
        lines.sort();
        (lines, work)
    };
    for is_called in [false, true] {
        // The work that a longer code adds.
        let [one, many] = [1, 6].map(|routines| {
            asked(routines, 200, is_called, false).1 - asked(routines, 100, is_called, false).1
        });
        assert!(many < one + one / 2, "{is_called} {one} {many}");
        let [first, last] = [false, true].map(|reversed| asked(6, 100, is_called, reversed));
        assert_eq!(first, last, "{is_called}");
    }
}

/// A jump to before the routine and one out of its section leave its flow with no limit in the way.
#[test]
fn a_jump_that_no_reach_would_follow_is_no_limit() {
    let kept = |routine, _: &Passing| vec![ENTER, KEEP, Call(routine), TAKE, TABLE, BY_EDX, LEAVE];
    let back: Routine<'_> = &|package| {
        let store = stores([(KEPT, 5)]);
        package.put(&store);
        // mov ecx, edx, since a routine that only jumps is read as where it goes; jmp
        let start = package.put(&[0x8b, 0xca, 0xeb]);
        package.put(&[(-4 - store.len() as i32) as u8]);
        start
    };
    let out: Routine<'_> = &|package| {
        let start = package.put(&[0x8b, 0xca, 0xe9]);
        package.dword(4 * FLOW_LIMIT);
        package.leave_unrelocated(start + 3);
        start
    };
    for routine in [back, out] {
        let (seen, text, cut) = calling(routine, &kept);
        assert_eq!(cut, 0, "{text}");
        assert_ne!(seen.level, "incomplete");
    }
}

/// A jump past the reach of a flow to another section leaves no limit in the way either, since no
/// reach takes a flow out of the section where it starts.
#[test]
fn a_jump_to_another_section_is_no_limit() {
    let made = |distance| {
        let mut made = Passing::new();
        let package = &mut made.app.package;
        package.more_sections = 1;
        package.align();
        // mov ecx, edx; jmp
        let routine = package.put(&[0x8b, 0xca, 0xe9]);
        package.dword(distance);
        package.leave_unrelocated(routine + 3);
        package.put(&vec![0xcc; FLOW_LIMIT as usize]);
        apart(package);
        let kept = [ENTER, KEEP, Call(routine), TAKE, TABLE, BY_EDX, LEAVE];
        let (start, site) = made.unnamed(&kept);
        (made, routine, start, site)
    };
    let last = |mut made: Passing, start| {
        made.passes(made.app.leaf, start);
        let file = made.app.package.build();
        let view = PeView::parse(&file, &mut Budget::default()).unwrap();
        BASE + view.sections().last().unwrap().rva.0
    };
    let (first, routine, start, _) = made(0);
    let distance = last(first, start) - (routine + 7);
    assert!(distance > FLOW_LIMIT);
    let (second, _, start, site) = made(distance);
    let (seen, text, cut) = answer(second, start, site);
    assert_eq!(cut, 0, "{text}");
    assert_ne!(seen.level, "incomplete");
}

/// EBP keeps the object when only the places that a routine writes are too many.
#[test]
fn a_limit_of_the_places_is_told_only_of_the_frame() {
    let in_ebp = |routine, _: &Passing| {
        // push ebp; mov ebp, eax; the call; mov eax, ebp; and pop ebp; ret
        let [keep, hand] = [Bytes(&[0x55, 0x8b, 0xe8]), Bytes(&[0x8b, 0xc5])];
        let leave = Bytes(&[0x5d, 0xc3]);
        vec![keep, Call(routine), hand, TABLE, BY_EDX, leave]
    };
    let many: Routine<'_> =
        &|package| package.put(&stores((0..=MOST_LEFT as u32).map(|at| (0x40 + 4 * at, 5))));
    let (seen, text, cut) = calling(many, &in_ebp);
    assert_eq!((seen.level, cut), ("conditional", 0), "{text}");
}

/// A number that a function keeps in its frame costs no second reading when no routine that it
/// calls leaves any.
#[cfg(target_pointer_width = "64")]
#[test]
fn the_cost_of_a_number_of_the_frame() {
    let costs = [vec![0xc3], stores([(KEPT, 5)])].map(|code| {
        let mut made = Passing::new();
        let (routine, _) = made.unnamed(&[Bytes(&code)]);
        // mov dword [ebp-8], 5
        let keep = Bytes(&[0xc7, 0x45, 0xf8, 5, 0, 0, 0]);
        let all = [ENTER, Call(routine), keep, TAKE, TABLE, BY_EDX, LEAVE];
        let (_, site) = made.unnamed(&all);
        let file = made.app.package.build();
        spent(&[&file], &[site], false, Budget::default().limits()).1
    });
    assert_eq!(costs, [22_960, 26_126]);
}
