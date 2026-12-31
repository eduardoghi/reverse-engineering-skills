//! The calls through an object that a function keeps in a place of its frame, after a routine that
//! leaves a number in the frame of its caller.

use super::places::{ENTER, GIVE, KEEP, LEAVE, TAKE};
use super::received::Passing;
use super::*;
use crate::cfg::{FLOW_LIMIT, MAX_TABLE_ENTRIES};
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
    let file = made.app.package.build();
    let mut budget = Budget::default();
    let view = PeView::parse(&file, &mut budget).unwrap();
    let options = VcallOptions {
        json: false,
        ..VcallOptions::default()
    };
    let mut out = Vec::new();
    let sites = [Va(site.into())];
    let report = run_vcall(&mut out, &[&view], &sites, &options, &mut budget).unwrap();
    let text = String::from_utf8(out).unwrap();
    let cut = report.unread.sites + report.incomplete.sites;
    (made.answer(site), text, cut)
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
/// the instruction and however the address is told. One that writes elsewhere, or that may leave
/// what was there, takes nothing.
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
    // mov [esp+1Ch], edx; ret, of a value that may be the one that was there
    let unknown = [0x89, 0x54, 0x24, 0x1c, 0xc3];
    // mov eax, [esp+1Ch]; mov dword [esp+1Ch], 5; mov [esp+1Ch], eax; ret
    let back = [
        &[0x8b, 0x44, 0x24, 0x1c][..],
        &whole[..11],
        &[0x89, 0x44, 0x24, 0x1c, 0xc3],
    ]
    .concat();
    // test eax, eax; je over the store, and the ret
    let maybe = [&[0x85, 0xc0, 0x74, 11], &whole[..]].concat();
    // mov ecx, 0; mov eax, 5; lea edi, [esp+1Ch]; rep stosd; ret
    let mut none = own[3].to_vec();
    none[1] = 0;
    // mov eax, 5; lea edi, [esp+1Ch]; rep stosd; ret, as many times as ECX says
    let some = &own[3][5..];
    for code in [&[0xc3][..], &near, &unknown, &back, &maybe, &none, some] {
        let (seen, text, cut) = after(code);
        assert_eq!((seen.level, cut), ("conditional", 0), "{code:02x?}");
        assert!(!text.contains("left another value"), "{text}");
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
    ] {
        let (seen, text, cut) = around(&[UNKNOWN_CALL], &code, &[]);
        assert_eq!((seen.level, cut), (level, 0), "{code:02x?} {text}");
    }
    // more values than a summary holds
    let far = (0..=MOST_LEFT as u32).map(|at| (KEPT + 4 * at, 5));
    let (seen, text, cut) = around(&[UNKNOWN_CALL], &stores(far), &[]);
    assert_eq!(cut, 1, "{text}");
    assert_ne!(seen.level, "conditional");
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
    let from = |count: usize| {
        let far = (0..count).map(|at| (KEPT + 4 + 4 * at as u32, 5));
        after(&stores(far))
    };
    let (seen, text, cut) = from(MOST_LEFT);
    assert_eq!((seen.level, cut), ("conditional", 0), "{text}");
    // mov dword [edx+at], 5 for each, where EDX is no address of the frame
    let mut foreign: Vec<u8> = (0..=MOST_LEFT as u8)
        .flat_map(|at| [0xc7, 0x42, 4 * at, 5, 0, 0, 0])
        .collect();
    foreign.push(0xc3);
    let (seen, text, cut) = after(&foreign);
    assert_eq!((seen.level, cut), ("conditional", 0), "{text}");
    for count in [MOST_LEFT + 1, 2 * MOST_LEFT] {
        let (seen, text, cut) = from(count);
        assert_eq!(cut, 1, "{text}");
        assert_ne!(seen.level, "conditional");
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

/// The answer of a function that calls the routine that `write` puts and gives the start of, as
/// [`after`] gives it.
fn calling(write: impl FnOnce(&mut Package) -> u32) -> (Seen, String, u64) {
    let mut made = Passing::new();
    let package = &mut made.app.package;
    package.align();
    let routine = write(package);
    let all = [ENTER, KEEP, Call(routine), TAKE, TABLE, BY_EDX, LEAVE];
    let (start, site) = made.unnamed(&all);
    answer(made, start, site)
}

/// A jump past the reach of a flow and a table with more entries than one may have hide the rest of
/// a routine as a quota does, and the answer says it. A nearer jump and a smaller table are read.
#[test]
fn an_answer_says_that_the_reach_of_a_flow_cut_the_body_of_a_callee() {
    let store = stores([(KEPT, 5)]);
    let far = |distance: u32| {
        calling(|package| {
            // jmp over the bytes
            let start = package.put(&[0xe9]);
            package.dword(distance);
            package.leave_unrelocated(start + 1);
            package.put(&vec![0xcc; distance as usize]);
            package.put(&store);
            start
        })
    };
    let table = |entries: u32| {
        calling(|package| {
            // cmp ecx, last; ja over the jump; jmp [ecx*4+table]
            let start = package.put(&[0x81, 0xf9]);
            package.dword(entries - 1);
            package.put(&[0x77, 7, 0xff, 0x24, 0x8d]);
            let at = package.dword(0);
            let next = package.put(&store);
            package.align();
            package.patch(at, package.here());
            for _ in 0..entries {
                package.pointer(next);
            }
            start
        })
    };
    for (seen, text, cut) in [far(FLOW_LIMIT - 0x100), table(MAX_TABLE_ENTRIES)] {
        assert_eq!((seen.level, cut), ("candidate", 0), "{text}");
    }
    // A jump to before the routine leaves its flow without passing its reach.
    let (seen, text, cut) = calling(|package| {
        package.put(&store);
        // mov ecx, edx, since a routine that only jumps is read as where it goes; jmp
        let start = package.put(&[0x8b, 0xca, 0xeb]);
        package.put(&[(-4 - store.len() as i32) as u8]);
        start
    });
    assert_eq!(cut, 0, "{text}");
    assert_ne!(seen.level, "incomplete");
    for ((seen, text, cut), quota) in [
        (far(FLOW_LIMIT), "Span"),
        (table(MAX_TABLE_ENTRIES + 1), "Edges"),
    ] {
        assert_eq!((seen.level, cut), ("incomplete", 1), "{text}");
        assert!(text.contains(quota), "{text}");
    }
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
    assert_eq!(costs, [22_545, 25_159]);
}
