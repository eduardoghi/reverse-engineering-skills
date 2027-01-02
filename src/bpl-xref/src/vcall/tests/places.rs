//! The calls through an object that a function keeps in a place of its frame, after an address of
//! the frame left it.

use super::received::{BODY, CLOSED, Passing, is_first};
use super::typed::{Kind, Shapes, cast_to, shapes};
use super::*;
use crate::dataflow::LOST_AS_LOADS;
use crate::dataflow::frame::{PARTS, PRETENDED_LOCAL_CEILING};

/// `push ebp; mov ebp, esp; add esp, -20h` and `mov esp, ebp; pop ebp; ret`.
pub(super) const ENTER: Code<'static> = Bytes(&[0x55, 0x8b, 0xec, 0x83, 0xc4, 0xe0]);
pub(super) const LEAVE: Code<'static> = Bytes(&[0x8b, 0xe5, 0x5d, 0xc3]);
/// `mov [ebp-8], eax` and `mov eax, [ebp-8]`.
pub(super) const KEEP: Code<'static> = Bytes(&[0x89, 0x45, 0xf8]);
pub(super) const TAKE: Code<'static> = Bytes(&[0x8b, 0x45, 0xf8]);
/// `lea edx, [ebp-4]`, before a call that nothing is known of.
pub(super) const GIVE: Code<'static> = Bytes(&[0x8d, 0x55, 0xfc]);
/// `mov eax, [eax+8]`.
const FIELD: Code<'static> = Bytes(&[0x8b, 0x40, 8]);
/// `mov dword [ebp-8], 0; test ecx, ecx; je` over [`KEEP`].
const NIL: Code<'static> = Bytes(&[0xc7, 0x45, 0xf8, 0, 0, 0, 0, 0x85, 0xc9, 0x74, 3]);
/// What a place rests on. Nothing says how much of the stack the call takes, so the last one too.
const FRAME: [&str; 3] = ["private-locals", "upward-blocks", "stack-below-locals"];

fn method(pieces: &[Code<'static>]) -> Shapes {
    shapes(Kind::default(), |_| {
        [&[ENTER][..], pieces, &[TABLE, BY_EDX, LEAVE]].concat()
    })
}

/// The object is the one that was stored, and what the pass over the frame supposes is in the
/// answer. Without any of it the answer is the one of a place that nothing is known of.
#[test]
fn a_place_that_the_dataflow_lost_has_the_class_of_what_was_stored() {
    let object = [KEEP, GIVE, UNKNOWN_CALL, TAKE];
    let field = [&object[..], &[FIELD]].concat();
    let nil = [NIL, KEEP, GIVE, UNKNOWN_CALL, TAKE];
    let field_name = &["declared-types", "published-field"][..];
    for (pieces, classes, declared) in [
        (&object[..], &[0, 1][..], &["declared-types"][..]),
        (&field, &[2], field_name),
        (&nil, &[0, 1], &["declared-types"]),
    ] {
        let made = method(pieces);
        let seen = made.answer(&VcallOptions::default());
        assert_eq!((seen.level, seen.form), ("conditional", "object"));
        for name in declared.iter().chain(&FRAME) {
            assert!(seen.assumed.contains(name), "{name} in {:?}", seen.assumed);
        }
        let rows: Vec<_> = classes.iter().map(|&at| made.row(at)).collect();
        assert_eq!(seen.rows, rows);
        for name in FRAME {
            let refused = made.answer(&refusing(&[name]));
            assert_eq!(refused.level, "candidate");
            assert_eq!(refused.missing, ["object-type"], "{name}");
            assert!(FRAME.iter().all(|name| !refused.assumed.contains(name)));
        }
    }
}

/// A place that a store of something else reaches too, or one that the block given away can
/// cover, gives no class.
#[test]
fn a_place_that_may_have_something_else_has_no_class() {
    // test ecx, ecx; je over the next one
    let number = [
        KEEP,
        Bytes(&[0x85, 0xc9, 0x74, 7]),
        // mov dword [ebp-8], 5
        Bytes(&[0xc7, 0x45, 0xf8, 5, 0, 0, 0]),
        GIVE,
        UNKNOWN_CALL,
        TAKE,
    ];
    // lea edx, [ebp-0Ch]
    let below = [KEEP, Bytes(&[0x8d, 0x55, 0xf4]), UNKNOWN_CALL, TAKE];
    // Zero alone is no object.
    let zero = [
        Bytes(&[0xc7, 0x45, 0xf8, 0, 0, 0, 0]),
        GIVE,
        UNKNOWN_CALL,
        TAKE,
    ];
    for pieces in [&number[..], &below, &zero] {
        let seen = method(pieces).answer(&VcallOptions::default());
        assert_eq!(seen.level, "candidate");
        assert_eq!(seen.missing, ["object-type"]);
    }
}

/// What a caller hands on through its frame rests on that too, and a function whose callers nobody
/// knows keeps the class that its own frame gives.
#[test]
fn the_callers_and_the_frame_give_one_class() {
    for keep in [&[KEEP][..], &[NIL, KEEP]] {
        let mut made = Passing::new();
        let (start, site) = made.unnamed(&BODY);
        let hand = [GIVE, UNKNOWN_CALL, TAKE, Call(start), LEAVE];
        let (middle, _) = made.unnamed(&[&[ENTER][..], keep, &hand].concat());
        made.passes(made.app.leaf, middle);
        let seen = made.answer(site);
        assert_eq!((seen.level, seen.missing.len()), ("conditional", 0));
        assert_eq!(seen.rows, [made.app.row(2, made.app.leaf)]);
        for name in CLOSED.iter().chain(&FRAME) {
            assert!(seen.assumed.contains(name), "{name} in {:?}", seen.assumed);
        }
        let file = made.app.package.build();
        for name in CLOSED.iter().chain(&FRAME) {
            made.assert_any(&one(&[&file], site, &refusing(&[name])));
        }
    }
}

/// `test edx, edx; je` over the cast and its store, when the object may also be the one received.
#[test]
fn a_list_without_a_caller_leaves_the_class_of_a_place() {
    let made = |mixed: bool| {
        let mut made = Passing::new();
        let [load, of, cast, ..] = cast_to(made.app.leaf.cell, made.cast);
        let before = [KEEP, Bytes(&[0x85, 0xd2, 0x74, 14])];
        let after = [
            load,
            of,
            cast,
            KEEP,
            GIVE,
            UNKNOWN_CALL,
            TAKE,
            TABLE,
            BY_EDX,
            LEAVE,
        ];
        let before = if mixed { &before[..] } else { &[] };
        let site = made
            .app
            .function(&[&[ENTER][..], before, &after].concat())
            .1;
        (made.answer(site), made)
    };
    let (seen, own) = made(false);
    assert_eq!((seen.level, seen.missing.len()), ("conditional", 0));
    assert_eq!(seen.rows, [own.app.row(2, own.app.leaf)]);
    assert!(CLOSED.iter().all(|name| !seen.assumed.contains(name)));
    // Part of this one is what nobody is seen to pass.
    let (seen, own) = made(true);
    own.assert_any(&seen);
}

/// The callers are read for what a place holds only when what they rest on is accepted, and the
/// frame only when what it rests on is.
#[test]
fn what_is_refused_is_not_read_for_a_place() {
    let _direct = crate::vcall::Direct::new();
    let mut made = Passing::new();
    let hand = [ENTER, KEEP, GIVE, UNKNOWN_CALL, TAKE, TABLE, BY_EDX, LEAVE];
    let (start, site) = made.unnamed(&hand);
    for _ in 0..40 {
        made.passes(made.app.leaf, start);
    }
    let file = made.app.package.build();
    let run = |names: &[&str]| {
        let mut budget = Budget::default();
        let view = PeView::parse(&file, &mut budget).unwrap();
        let sites = [Va(site.into())];
        let mut out = Vec::new();
        run_vcall(&mut out, &[&view], &sites, &refusing(names), &mut budget).unwrap();
        (budget.used().work, String::from_utf8(out).unwrap())
    };
    let (all, text) = run(&[]);
    assert!(text.contains("by the 40 branches to it"), "{text}");
    for name in CLOSED {
        let (frame, text) = run(&[name]);
        assert!(all > frame + 40 * 100, "{name} {all} {frame}");
        assert!(!text.contains("was not all read"), "{text}");
        let (none, refused) = run(&[name, "private-locals"]);
        assert!(frame > none, "{name} {frame} {none}");
        assert_eq!(text, refused);
    }
}

/// The frame of a caller is not read either when what it rests on is refused, so no ceiling of that
/// reading shows in the answer.
#[test]
fn what_is_refused_is_not_read_for_a_caller() {
    let _direct = crate::vcall::Direct::new();
    let mut made = Passing::new();
    let (start, site) = made.unnamed(&BODY);
    let hand = [ENTER, KEEP, GIVE, UNKNOWN_CALL, TAKE, Call(start), LEAVE];
    let (middle, _) = made.unnamed(&hand);
    made.passes(made.app.leaf, middle);
    let file = made.app.package.build();
    for (names, unread) in [(&[][..], 1), (&["private-locals"], 0)] {
        let mut budget = Budget::default();
        let view = PeView::parse(&file, &mut budget).unwrap();
        let sites = [Va(site.into())];
        PRETENDED_LOCAL_CEILING.set(0);
        let report = run_vcall(
            &mut Vec::new(),
            &[&view],
            &sites,
            &refusing(names),
            &mut budget,
        );
        PRETENDED_LOCAL_CEILING.set(u64::MAX);
        assert_eq!(report.unwrap().unread.sites, unread, "{names:?}");
    }
}

/// A method whose object is at `[ebp-8]`. It gives the address of `[ebp-10h]` to a callee, and its
/// `finally` clears the string at `[ebp-place]`.
fn clearing(place: i8) -> Shapes {
    clearing_after(place, None)
}

/// The same, where the callee is `routine` when it is known.
fn clearing_after(place: i8, routine: Option<&'static [u8]>) -> Shapes {
    let kind = Kind {
        cleans: true,
        create: routine,
        ..Kind::default()
    };
    shapes(kind, |cells| {
        // A call of a known routine is three bytes longer.
        let more = if routine.is_some() { 3 } else { 0 };
        let [handler, end] = [0x3a, 0x41].map(|at| cells.start + at + more);
        let place = match place {
            8 => &[0x8d, 0x45, 0xf8][..],
            12 => &[0x8d, 0x45, 0xf4],
            20 => &[0x8d, 0x45, 0xec],
            _ => unreachable!(),
        };
        vec![
            ENTER,
            KEEP,
            // xor eax, eax; push ebp; push handler; push dword fs:[eax]; mov fs:[eax], esp
            Bytes(&[0x31, 0xc0, 0x55]),
            Address(0x68, handler),
            Bytes(&[0x64, 0xff, 0x30, 0x64, 0x89, 0x20]),
            // lea edx, [ebp-10h]
            Bytes(&[0x8d, 0x55, 0xf0]),
            match routine {
                Some(_) => Call(cells.create),
                None => UNKNOWN_CALL,
            },
            TAKE,
            TABLE,
            BY_EDX,
            // xor eax, eax; pop edx; pop ecx; pop ecx; mov fs:[eax], edx; push end
            Bytes(&[0x31, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10]),
            Address(0x68, end),
            // The body, the handler, which goes on to the body, and the epilogue.
            Bytes(place),
            Call(cells.clear),
            RET,
            Jump(cells.finally),
            Bytes(&[0xeb, 0xf0]),
            LEAVE,
        ]
    })
}

/// A block given away stops at the variable that the function clears above it, so the object that
/// is past it keeps its class, under one more name. Without the name the answer is the one of a
/// function that clears nothing there, and costs less.
#[test]
fn an_object_past_a_variable_that_the_function_clears_keeps_its_class() {
    let _direct = crate::vcall::Direct::new();
    let name = "cleanup-bounds";
    let run = |made: &Shapes, options: &VcallOptions| {
        let file = made.package.build();
        let mut budget = Budget::default();
        let view = PeView::parse(&file, &mut budget).unwrap();
        let mut out = Vec::new();
        run_vcall(
            &mut out,
            &[&view],
            &[Va(made.site.into())],
            options,
            &mut budget,
        )
        .unwrap();
        (String::from_utf8(out).unwrap(), budget.used().work)
    };
    for place in [8, 12] {
        let made = clearing(place);
        let seen = made.answer(&VcallOptions::default());
        assert_eq!(
            (seen.level, seen.form),
            ("conditional", "object"),
            "{place}"
        );
        assert_eq!(seen.rows, [made.row(0), made.row(1)]);
        assert!(seen.assumed.contains(&name), "{:?}", seen.assumed);
        let refused = made.answer(&refusing(&[name]));
        assert_eq!(refused.level, "candidate");
        assert_eq!(refused.missing, ["object-type"]);
        assert!(!refused.assumed.contains(&name));
        let ((_, with), (_, without)) = (
            run(&made, &VcallOptions::default()),
            run(&made, &refusing(&[name])),
        );
        assert!(with > without, "{with} {without}");
    }
    // What is cleared below the block says nothing of what is above it.
    let made = clearing(20);
    let seen = made.answer(&VcallOptions::default());
    assert_eq!(
        (seen.level, &*seen.missing),
        ("candidate", &["object-type"][..])
    );
    let texts = [&[][..], &[name]].map(|names| run(&made, &refusing(names)).0);
    assert_eq!(texts[0], texts[1]);
}

/// How far a routine gets past the address that it receives is what is supposed of whoever has it, also
/// when its writes do not say where they end.
#[test]
fn a_write_with_no_known_end_stays_in_the_block_that_was_given() {
    let _direct = crate::vcall::Direct::new();
    // mov dword [edx+ecx*4], 5; ret, and the same after movzx ecx, cl
    let any: &[u8] = &[0xc7, 0x04, 0x8a, 5, 0, 0, 0, 0xc3];
    let byte: &[u8] = &[0x0f, 0xb6, 0xc9, 0xc7, 0x04, 0x8a, 5, 0, 0, 0, 0xc3];
    for routine in [any, byte] {
        let level = |place| {
            let made = clearing_after(place, Some(routine));
            let seen = made.answer(&VcallOptions::default());
            (seen.level, seen.assumed.contains(&"cleanup-bounds"))
        };
        assert_eq!(level(12), ("conditional", true), "{routine:x?}");
        assert_eq!(level(20), ("candidate", false), "{routine:x?}");
    }
}

/// What is in a place is read when every site has its answer. A quota that ends there leaves each
/// one as it was, but for what says so, and never takes a place for one that has nothing.
#[test]
fn a_quota_in_the_frame_leaves_every_first_answer() {
    let _direct = crate::vcall::Direct::new();
    let _rest = crate::vcall::entered::Skipped::new();
    // mov [ebp-0Ch], eax and mov eax, [ebp-0Ch]
    let again = [
        Bytes(&[0x89, 0x45, 0xf4]),
        GIVE,
        UNKNOWN_CALL,
        Bytes(&[0x8b, 0x45, 0xf4]),
    ];
    let once = [KEEP, GIVE, UNKNOWN_CALL, TAKE];
    let twice = [&once[..], &[FIELD], &again].concat();
    for made in [method(&once), method(&twice), clearing(12)] {
        let file = made.package.build();
        let site = [Va(made.site.into())];
        let mut free = Budget::default();
        let view = PeView::parse(&file, &mut free).unwrap();
        let free = free.limits();
        for json in [false, true] {
            let run = |limits, accepted| {
                let mut budget = Budget::new(limits);
                let options = VcallOptions {
                    json,
                    accepted,
                    ..VcallOptions::default()
                };
                let then = |report: VcallReport, solved: &Solved<'_, '_>, places: &[usize]| {
                    let mut out = Vec::new();
                    write::write(&mut out, solved, places, json).unwrap();
                    let unread = solved.place(places[0]).unread;
                    Ok(((String::from_utf8(out).unwrap(), unread), report))
                };
                let (one, report) = solve(&[&view], &site, &options, &mut budget, then).unwrap();
                (one, report, budget.used())
            };
            let (whole, _, used) = run(free, Assumptions::ALL);
            assert!(whole.0.contains("private-locals"), "{}", whole.0);
            let (first, _, before) = run(free, refusing(&["private-locals"]).accepted);
            let mut unread = 0;
            let step = ((used.work - before.work) / 1500).max(1) as usize;
            for work in (before.work..used.work).step_by(step).chain([used.work]) {
                let limits = crate::Limits { work, ..free };
                let (cut, report, _) = run(limits, Assumptions::ALL);
                assert_eq!(report.incomplete.sites, 0, "{work}");
                let is_cut = is_first(&cut, &whole, &first, json);
                assert_eq!(is_cut, report.unread.sites == 1, "{work}");
                unread += u32::from(is_cut);
            }
            assert!(unread > 100, "{unread}");
        }
    }
}

/// The ceiling of the pass over one function can end with part of the answers found, when there is
/// quota for everything else. The site then has its first answer and the quota too.
#[test]
fn a_pass_that_ends_with_part_of_the_answers_is_told_in_the_site() {
    let _rest = crate::vcall::entered::Skipped::new();
    // mov [ebp-0Ch], eax and mov eax, [ebp-0Ch]
    let again = [
        Bytes(&[0x89, 0x45, 0xf4]),
        GIVE,
        UNKNOWN_CALL,
        Bytes(&[0x8b, 0x45, 0xf4]),
    ];
    let twice = [&[KEEP, GIVE, UNKNOWN_CALL, TAKE, FIELD][..], &again].concat();
    let made = method(&twice);
    let file = made.package.build();
    let site = [Va(made.site.into())];
    for json in [false, true] {
        let run = |ceiling, accepted| {
            PRETENDED_LOCAL_CEILING.set(ceiling);
            let before = PARTS.get();
            let mut budget = Budget::default();
            let view = PeView::parse(&file, &mut budget).unwrap();
            let options = VcallOptions {
                json,
                accepted,
                ..VcallOptions::default()
            };
            let then = |report: VcallReport, solved: &Solved<'_, '_>, places: &[usize]| {
                let mut out = Vec::new();
                write::write(&mut out, solved, places, json).unwrap();
                let unread = solved.place(places[0]).unread;
                Ok(((String::from_utf8(out).unwrap(), unread), report))
            };
            let (one, report) = solve(&[&view], &site, &options, &mut budget, then).unwrap();
            PRETENDED_LOCAL_CEILING.set(u64::MAX);
            (one, report, PARTS.get() - before)
        };
        let (whole, _, parts) = run(u64::MAX, Assumptions::ALL);
        assert_eq!(parts, 0);
        let (first, ..) = run(u64::MAX, refusing(&["private-locals"]).accepted);
        let (mut ceiling, mut inside) = (0, 0);
        loop {
            let (cut, report, parts) = run(ceiling, Assumptions::ALL);
            let is_cut = is_first(&cut, &whole, &first, json);
            assert_eq!(is_cut, report.unread.sites == 1, "{ceiling}");
            assert!(is_cut || parts == 0, "{ceiling}");
            if !is_cut {
                break;
            }
            inside += parts;
            ceiling += 1;
        }
        assert!(inside > 0, "{ceiling}");
    }
}

/// What the places of the frame cost in the answers, to the unit. Nothing of it is paid when the
/// answers may not rest on them. The steps to find a kept answer depend on its hash, which has the
/// bits of the suppositions, so a new one before others moves the work by a few units.
#[cfg(target_pointer_width = "64")]
#[test]
fn the_costs_of_the_places_in_the_answers() {
    let _direct = crate::vcall::Direct::new();
    let _rest = crate::vcall::entered::Skipped::new();
    let costs = |file: &[u8], site: u32, refused: &[&str]| {
        let without = [refused, &["private-locals"]].concat();
        let [first, whole] = [&without[..], refused].map(|names| {
            let mut budget = Budget::default();
            let view = PeView::parse(file, &mut budget).unwrap();
            let sites = [Va(site.into())];
            let mut out = Vec::new();
            run_vcall(&mut out, &[&view], &sites, &refusing(names), &mut budget).unwrap();
            budget.used()
        });
        let memory = whole.memory_bytes - first.memory_bytes;
        [whole.work - first.work, memory]
    };
    let place = [KEEP, GIVE, UNKNOWN_CALL, TAKE];
    let both = [NIL, KEEP, GIVE, UNKNOWN_CALL, TAKE, FIELD];
    let [place, both] = [&place[..], &both].map(|pieces| {
        let made = method(pieces);
        costs(&made.package.build(), made.site, &[])
    });
    // The callers are not read when what they rest on is refused.
    let mut made = Passing::new();
    let hand = [ENTER, KEEP, GIVE, UNKNOWN_CALL, TAKE, TABLE, BY_EDX, LEAVE];
    let (start, site) = made.unnamed(&hand);
    made.passes(made.app.leaf, start);
    let file = made.app.package.build();
    let received = [&[][..], &["indexed-owners"]].map(|names| costs(&file, site, names));
    assert_eq!([place, both], [[9209, 30210], [10501, 34071]]);
    assert_eq!(received, [[28504, 112354], [2681, 17413]]);
}

/// A list ends at a place that the dataflow lost, and does not go on to who gave the EBP of the
/// load. That only saves work. The answer without what the frame rests on is the one of a load
/// from any address, to the byte.
#[test]
fn a_list_that_ends_at_a_lost_place_only_saves_work() {
    let _direct = crate::vcall::Direct::new();
    // test ecx, ecx; je over the load that comes next
    let maybe = Bytes(&[0x85, 0xc9, 0x74, 3]);
    let shapes = [
        &[KEEP, GIVE, UNKNOWN_CALL, TAKE][..],
        &[KEEP, GIVE, UNKNOWN_CALL, TAKE, FIELD],
        &[NIL, KEEP, GIVE, UNKNOWN_CALL, TAKE],
        &[GIVE, UNKNOWN_CALL, TAKE],
        // What the call gave reaches the site too.
        &[KEEP, GIVE, UNKNOWN_CALL, maybe, TAKE],
        &[KEEP, GIVE, UNKNOWN_CALL, maybe, TAKE, FIELD],
    ];
    for pieces in shapes {
        let made = method(pieces);
        let file = made.package.build();
        for json in [false, true] {
            let run = |as_loads| {
                LOST_AS_LOADS.set(as_loads);
                let mut budget = Budget::default();
                let view = PeView::parse(&file, &mut budget).unwrap();
                let options = VcallOptions {
                    json,
                    ..refusing(&["private-locals"])
                };
                let mut out = Vec::new();
                let site = [Va(made.site.into())];
                run_vcall(&mut out, &[&view], &site, &options, &mut budget).unwrap();
                LOST_AS_LOADS.set(false);
                (String::from_utf8(out).unwrap(), budget.used().work)
            };
            let (ends, less) = run(false);
            let (goes, more) = run(true);
            assert_eq!(ends, goes);
            assert!(less < more, "{less} {more} {ends}");
        }
    }
}

/// The answer says which instruction stored what each load of the frame reads, in both formats, and
/// whether the value was in another place before.
#[test]
fn a_step_tells_the_stores_of_a_place() {
    // mov ecx, [ebp-8] and mov [ebp-10h], ecx, then mov eax, [ebp-10h]
    let moves = Bytes(&[0x8b, 0x4d, 0xf8, 0x89, 0x4d, 0xf0]);
    let last = Bytes(&[0x8b, 0x45, 0xf0]);
    // test edx, edx; je over the next one, and mov ecx, eax and mov [ebp-8], ecx
    let maybe = Bytes(&[0x85, 0xd2, 0x74, 5]);
    let other = Bytes(&[0x89, 0xc1, 0x89, 0x4d, 0xf8]);
    let own = "mov eax, dword ptr [ebp - 8]";
    let keep = ("eax", "mov dword ptr [ebp - 8], eax", 6);
    let copy = ("ecx", "mov dword ptr [ebp - 8], ecx", 15);
    for (pieces, load, at, stores, moved) in [
        (
            &[KEEP, GIVE, UNKNOWN_CALL, TAKE][..],
            own,
            14,
            &[keep][..],
            "",
        ),
        (
            &[KEEP, GIVE, UNKNOWN_CALL, TAKE, FIELD],
            own,
            14,
            &[keep],
            "",
        ),
        (
            &[KEEP, maybe, other, GIVE, UNKNOWN_CALL, TAKE],
            own,
            23,
            &[keep, copy],
            "",
        ),
        (
            &[KEEP, GIVE, UNKNOWN_CALL, moves, GIVE, UNKNOWN_CALL, last],
            "mov eax, dword ptr [ebp - 0x10]",
            25,
            &[("ecx", "mov dword ptr [ebp - 0x10], ecx", 17)],
            ", some of it by way of another place of the frame",
        ),
    ] {
        let made = method(pieces);
        let start = made.answer(&VcallOptions::default()).function.unwrap().0;
        let file = made.package.build();
        for json in [false, true] {
            let text = written(&file, &[made.site], json);
            // The JSON has the steps of the answer and those of each alternative.
            let times = if json { 2 } else { 1 };
            assert_eq!(
                text.matches(" stored").count(),
                times * stores.len(),
                "{text}"
            );
            for (reg, store, by) in stores {
                let line = format!(
                    "{load} at 0x{:08x} reads the {reg} that {store} at 0x{:08x} stored{moved}{}",
                    start + at,
                    start + by,
                    if json { "\"" } else { "\n" }
                );
                assert!(text.contains(&line), "{line} in {text}");
            }
        }
        let refused = VcallOptions {
            json: false,
            ..refusing(&["private-locals"])
        };
        let mut out = Vec::new();
        let mut budget = Budget::default();
        let view = PeView::parse(&file, &mut budget).unwrap();
        let site = [Va(made.site.into())];
        run_vcall(&mut out, &[&view], &site, &refused, &mut budget).unwrap();
        assert!(!String::from_utf8(out).unwrap().contains(" stored"));
    }
}
