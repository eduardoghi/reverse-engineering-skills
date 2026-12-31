//! What the second examination of an address adds, the calls of the functions
//! that only a call or a jump gives and the branches in them.

use super::received::{BODY, CLOSED, HAND, KEEP, LEAVE, Passing, each_of};
use super::typed::cast_to;
use super::*;

pub(super) const NAME: &str = "called-start";
/// `push ebp; mov ebp, esp`, and what undoes it.
pub(super) const PROLOGUE: Code<'static> = Bytes(&[0x55, 0x8b, 0xec]);
pub(super) const EPILOGUE: Code<'static> = Bytes(&[0x5d, 0xc3]);

/// A function after constants that end as none does, so that only the call of an
/// exported one says that it starts there.
pub(super) fn called(app: &mut App, pieces: &[Code<'_>]) -> (u32, u32) {
    app.package.align();
    app.package.put(b"\x0bABCDEFGHIJK");
    let pieces = [&[PROLOGUE][..], pieces, &[EPILOGUE]].concat();
    let made = put(&mut app.package, &pieces);
    app.function(&[Call(made.0), RET]);
    made
}

/// One whose call goes by the table of `TLeaf`.
fn called_with_table(app: &mut App) -> (u32, u32) {
    let leaf = app.leaf.vmt;
    called(app, &[Address(0xba, leaf), BY_EDX])
}

fn unowned(answer: &Answered) -> &str {
    match answer {
        Err(text) if text.starts_with("no owner was found") => text,
        other => panic!("{other:?}"),
    }
}

#[test]
fn an_answer_of_a_function_found_only_by_its_caller_supposes_it() {
    let mut app = App::new();
    let (start, site) = called_with_table(&mut app);
    let file = app.package.build();
    let seen = one(&[&file], site, &VcallOptions::default());
    assert_eq!((seen.level, seen.form), ("conditional", "class-table"));
    assert_eq!(seen.assumed, [NAME]);
    assert_eq!(seen.function, Some(Va(start.into())));
    assert_eq!(seen.rows, [app.row(2, app.leaf)]);

    let refused = ask(&[&file], &[site], &refusing(&[NAME]));
    let text = unowned(&refused.answers[0]);
    assert!(text.ends_with("was left out (called-start)"), "{text}");
    assert_eq!(refused.report.incomplete.sites, 0);
}

/// The flow of such a start before the call does not reach it. Without the second examination the
/// error still says that a start was left out.
#[test]
fn a_call_without_a_function_says_what_was_refused() {
    let mut app = App::new();
    called(&mut app, &[RET]);
    app.package.align();
    app.package.put(b"\x0bABCDEFGHIJK");
    let (_, site) = put(&mut app.package, &[TABLE, BY_EDX, RET]);
    let file = app.package.build();
    let [whole, refused] = [VcallOptions::default(), refusing(&[NAME])]
        .map(|options| ask(&[&file], &[site], &options).answers.remove(0));
    assert!(!unowned(&whole).contains(NAME));
    assert!(unowned(&refused).ends_with("was left out (called-start)"));
}

/// What the flow of such a function does not say rests on its start too, when
/// it has a trap and when it leaves a path open.
#[test]
fn an_answer_that_says_nothing_of_the_register_supposes_the_start() {
    let mut app = App::new();
    // test ecx, ecx; je over ud2 or jmp eax
    let trap = Bytes(&[0x85, 0xc9, 0x74, 2, 0x0f, 0x0b]);
    let open = Bytes(&[0x85, 0xc9, 0x74, 2, 0xff, 0xe0]);
    let [trap, open] = [trap, open].map(|body| called(&mut app, &[body, TABLE, BY_EDX]));
    let file = app.package.build();
    let step = format!("the flow of 0x{:08x} is partial", open.0);
    for ((_, site), step) in [
        (trap, "(it has a trap, and what runs after it"),
        (open, &step),
    ] {
        let seen = one(&[&file], site, &VcallOptions::default());
        assert_eq!((seen.level, seen.missing), ("unknown", vec!["exact-flow"]));
        assert_eq!(seen.assumed, [NAME]);
        let text = written(&file, &[site], false);
        assert!(text.contains(step), "{text}");
    }
}

/// Without such a start before the address none was left out, whatever others
/// were.
#[test]
fn a_site_without_a_start_left_out_answers_the_same_when_it_is_refused() {
    let mut app = App::new();
    for _ in 0..6 {
        app.function(&[RET]);
    }
    app.package.align();
    app.package.put(b"\x0bABCDEFGHIJK");
    let (_, site) = put(&mut app.package, &[TABLE, BY_EDX, RET]);
    called_with_table(&mut app);
    let file = app.package.build();
    let [all, refused] = [VcallOptions::default(), refusing(&[NAME])]
        .map(|options| ask(&[&file], &[site], &options).answers.remove(0));
    assert!(!unowned(&all).contains(NAME));
    assert_eq!(all, refused);
}

/// The callers of such a function say what it receives, but nothing shows that
/// they are all, since what comes before it may run into it.
#[test]
fn the_callers_of_a_called_start_say_what_it_receives() {
    let mut made = Passing::new();
    made.app.package.align();
    made.app.package.put(b"\x0bABCDEFGHIJK");
    let body = [&[PROLOGUE], &BODY[..2], &[EPILOGUE]].concat();
    let (start, site) = made.unnamed(&body);
    made.passes(made.app.leaf, start);
    let seen = made.answer(site);
    assert_eq!(
        (seen.level, &seen.missing[..]),
        ("candidate", &["every-caller"][..])
    );
    assert_eq!(
        seen.assumed,
        [&["declared-types"][..], &CLOSED, &[NAME]].concat()
    );
    assert_eq!(seen.rows, [made.app.row(2, made.app.leaf)]);
    // Without the callers it is still the call of that function.
    let file = made.app.package.build();
    let refused = one(&[&file], site, &refusing(&CLOSED));
    assert_eq!((refused.level, refused.assumed), ("candidate", vec![NAME]));
    assert_eq!(refused.missing, ["object-type"]);
}

/// Every kind of site that the second examination may change, and one that it
/// does not.
fn every_kind() -> (Vec<u8>, Vec<u32>) {
    let (made, sites) = kinds();
    (made.app.package.build(), sites)
}

fn kinds() -> (Passing, Vec<u32>) {
    let mut made = Passing::new();
    made.app.package.align();
    made.app.package.put(b"\x0bABCDEFGHIJK");
    let body = [&[PROLOGUE], &BODY[..2], &[EPILOGUE]].concat();
    let (start, passed) = made.unnamed(&body);
    made.passes(made.app.leaf, start);
    let (_, table) = called_with_table(&mut made.app);
    let (_, more) = called_with_table(&mut made.app);
    let leaf = made.app.leaf.vmt;
    let (_, plain) = made.app.function(&[Address(0xba, leaf), BY_EDX, RET]);
    (made, vec![passed, table, more, plain])
}

/// The order of the sites, their repetition and the size of the lots change
/// nothing, neither for those sites nor for those that the first examination
/// gives an owner. One of these has its class from the callers. Two have a branch
/// in a called start, by which their list stays open, and one of the two hands on
/// to the other what it receives, as that start does to it.
#[test]
fn the_answers_of_called_starts_depend_on_no_other_site() {
    let (mut made, mut sites) = kinds();
    let leaf = made.app.leaf;
    let (known, by_callers) = made.unnamed(&BODY);
    made.passes(leaf, known);
    let (lower, last) = made.unnamed(&BODY);
    let [load, of, cast, ..] = cast_to(leaf.cell, made.cast);
    let once = [KEEP, TABLE, BY_EDX];
    let hands = |to| [HAND, Call(to), load, of, cast, Call(lower)];
    let (upper, middle) = made.unnamed(&[&once[..], &hands(lower), &[LEAVE]].concat());
    made.app.package.align();
    made.app.package.put(b"\x0bABCDEFGHIJK");
    let pop = Bytes(&[0x5b]);
    let body = [&[PROLOGUE], &once[..], &hands(upper), &[pop, EPILOGUE]].concat();
    let (start, first) = made.unnamed(&body);
    made.passes(leaf, start);
    made.passes(leaf, upper);
    sites.extend([by_callers, last, middle, first]);
    assert!(sites.is_sorted());
    let file = made.app.package.build();
    let asked = |sites: &[u32], lot| {
        let options = VcallOptions {
            lot,
            ..VcallOptions::default()
        };
        ask(&[&file], sites, &options).answers
    };
    let alone: Vec<_> = sites
        .iter()
        .map(|&site| asked(&[site], 8).remove(0))
        .collect();
    let seen = |at: usize| alone[at].as_ref().unwrap();
    for (at, level) in [(0, "candidate"), (4, "conditional")] {
        assert_eq!(seen(at).level, level);
        assert_eq!(seen(at).assumed.contains(&NAME), at == 0);
        assert_eq!(seen(at).missing.contains(&"every-caller"), at == 0);
        assert!(CLOSED.iter().all(|name| seen(at).assumed.contains(name)));
    }
    assert_eq!(seen(3).level, "conditional");
    for at in [5, 6, 7] {
        assert_eq!(
            (seen(at).level, &seen(at).missing[..]),
            ("candidate", &["every-caller"][..])
        );
        assert_eq!(seen(at).assumed.contains(&NAME), at == 7);
    }

    let count = sites.len();
    let ascending: Vec<usize> = (0..count).collect();
    let mut orders = vec![ascending.clone(), ascending.iter().rev().copied().collect()];
    // Each one first, with the others after it, and those that come before it
    // once more at the end.
    orders.extend((0..count).map(|from| (from..2 * count).map(|at| at % count).collect()));
    // Each one twice in a row.
    orders.push(ascending.iter().flat_map(|&at| [at, at]).collect());
    for lot in [1, 2, 8] {
        for order in &orders {
            let those: Vec<_> = order.iter().map(|&at| sites[at]).collect();
            let expected: Vec<_> = order.iter().map(|&at| alone[at].clone()).collect();
            assert_eq!(asked(&those, lot), expected, "{lot} {order:?}");
        }
    }
}

/// A quota may end in any part. What the first examination answers is never
/// lost to the second one, and a site that it leaves without an owner says that
/// no owner was found only when it was examined whole.
#[test]
fn a_quota_of_the_second_examination_takes_no_answer_away() {
    let _direct = crate::vcall::Direct::new();
    let _rest = crate::vcall::entered::Skipped::new();
    let (file, sites) = every_kind();
    let mut free = Budget::default();
    let image = PeView::parse(&file, &mut free).unwrap();
    let run = |limits, json, accepted| {
        let options = VcallOptions {
            json,
            accepted,
            ..VcallOptions::default()
        };
        each_of(&image, &sites, limits, &options)
    };
    let limits = free.limits();
    let work = |work| crate::Limits { work, ..limits };
    let memory = |memory_bytes| crate::Limits {
        memory_bytes,
        ..limits
    };
    let without = refusing(&[NAME]).accepted;
    for json in [false, true] {
        let (first, _, before) = run(limits, json, without);
        let (whole, _, after) = run(limits, json, Assumptions::ALL);
        let changed = whole.iter().zip(&first).filter(|(a, b)| a != b).count();
        assert_eq!(changed, 3);
        let works = (0..=after.work).step_by(37).map(work);
        let memories = (0..=after.memory_bytes).step_by(97).map(memory);
        let (mut kept, mut cut_owner, mut done) = (0, 0, 0);
        for limits in works.chain(memories) {
            let (cut, report, _) = run(limits, json, Assumptions::ALL);
            // Refusing the pass does the first part of the work and no more.
            let (alone, _, _) = run(limits, json, without);
            let enough = limits.work >= before.work && limits.memory_bytes >= before.memory_bytes;
            let mut said = 0;
            for (at, (out, cause)) in cut.iter().enumerate() {
                let incomplete = out.contains("incomplete");
                assert!(!out.contains("no owner was found"), "{limits:?} {out}");
                if (out, cause) == (&whole[at].0, &whole[at].1) {
                    done += 1;
                } else if incomplete {
                    cut_owner += u32::from(alone[at].0.contains("no owner was found"));
                    said += 1;
                    if enough {
                        assert!(
                            first[at].0.contains("no owner was found"),
                            "{limits:?} {out}"
                        );
                    }
                } else {
                    // The first answer, with the quota said.
                    assert!(cause.is_some(), "{limits:?} {out}");
                    kept += 1;
                    said += 1;
                }
            }
            assert_eq!(report.incomplete.sites + report.unread.sites, said);
        }
        assert!(kept > 0 && cut_owner > 0 && done > 0, "{kept} {cut_owner}");
    }
}

/// With an owner for every site the pass reads each one once to see that, and
/// nothing else.
#[test]
fn a_pass_with_nothing_to_examine_costs_one_look_at_each_site() {
    let _direct = crate::vcall::Direct::new();
    let mut made = Passing::new();
    let (start, site) = made.unnamed(&BODY);
    made.passes(made.app.leaf, start);
    let leaf = made.app.leaf.vmt;
    let (_, plain) = made.app.function(&[Address(0xba, leaf), BY_EDX, RET]);
    let file = made.app.package.build();
    let mut free = Budget::default();
    let image = PeView::parse(&file, &mut free).unwrap();
    let used = |accepted| {
        let options = VcallOptions {
            accepted,
            ..VcallOptions::default()
        };
        each_of(&image, &[site, plain], free.limits(), &options).2
    };
    let (without, with) = (used(refusing(&[NAME]).accepted), used(Assumptions::ALL));
    assert_eq!(with.work - without.work, 2);
    assert_eq!(with.memory_bytes, without.memory_bytes);
}

/// A site that the pass examined is searched among all of its sites for each
/// time that it was asked, once to have its place, once to be counted and once
/// to be written, and pays for the three.
#[test]
fn a_site_of_the_pass_pays_for_its_searches_each_time_that_it_is_asked() {
    let _direct = crate::vcall::Direct::new();
    const ASKED: usize = 64;
    // What one more question costs the pass when the others are of so many
    // sites. The lists depend on how many the questions are.
    let another = |functions: usize| {
        let mut app = App::new();
        let sites: Vec<_> = (0..functions)
            .map(|_| called_with_table(&mut app).1)
            .collect();
        let file = app.package.build();
        let mut free = Budget::default();
        let image = PeView::parse(&file, &mut free).unwrap();
        let pass = |questions: usize| {
            let asked: Vec<_> = sites.iter().copied().cycle().take(questions).collect();
            let [with, without] = [VcallOptions::default(), refusing(&[NAME])]
                .map(|options| each_of(&image, &asked, free.limits(), &options).2.work);
            with - without
        };
        pass(ASKED + 1) - pass(ASKED)
    };
    let searches = 3 * (search_work(ASKED) - search_work(2));
    assert!(searches > 0);
    assert_eq!(another(ASKED) - another(2), searches);
}
