//! The variables that a function clears, in programs with the form that the compiler gives them.
//! A function may also clear a field of a record by itself. The supposition is then false, and the
//! answer has to list it.

use super::exposure::{Solution, blocks};
use super::interpreter::Sample;
use super::locals::{Watched, locals_in};
use crate::cfg::{ExceptionFrame, FRAME_CONT_UNREACHED, FrameKind, search_work};
use crate::dataflow::frame::classes;
use crate::dataflow::frame::cleanup::{
    Cleanup, Extent, Managed, ManagedCall, ManagedType, Managing, TYPE_WORK, TypeAt,
};
use crate::dataflow::frame::events;
use crate::dataflow::frame::exposure::Pass;
use crate::dataflow::frame::solve::{self as locals, Frame, Local, LocalSite, StoredFrom};
use crate::dataflow::frame::space::Space;
use crate::dataflow::hypotheses::{Hypothesis, HypothesisSet};
use crate::dataflow::solve::Unmetered;
use crate::dataflow::state::{SPENT, spend};
use crate::dataflow::transfer::Op;
use crate::program::Supposition;
use crate::test_alloc;

/// `push ebp; mov ebp, esp; add esp, -64`, so EBP is 4 below the entry.
const FRAME: &str = "55 89e5 83c4c0";
/// `push` of an address, `ret`, and `mov esp, ebp; pop ebp; ret`.
const LEAVE: &str = "6800404000";
const EPILOGUE: &str = "89ec 5d c3";
/// `mov dword ptr [ebp-4], 5` and `mov ecx, [ebp-4]`.
const SET: &str = "c745fc05000000";
const READ: &str = "8b4dfc";
/// `lea eax, [ebp-12]`.
const TWELVE: &str = "8d45f4";
/// `mov edx, [0x402000]` and the next two, a record of twelve bytes, one of four and a string.
const RECORD: &str = "8b1500204000";
const SMALL: &str = "8b1504204000";
const STRING: &str = "8b1508204000";
/// `mov edx, [0x40200c]`, the cell of a type of another module.
const ELSEWHERE: &str = "8b150c204000";

fn routine(word: &str) -> Option<Managed> {
    Some(match word {
        "clear4" => Managed::Clear(Extent::Bytes(4)),
        "clear16" => Managed::Clear(Extent::Bytes(16)),
        "clears" => Managed::Clear(Extent::Dwords),
        "finalize" => Managed::Clear(Extent::Type),
        "finalizes" => Managed::Clear(Extent::Types),
        "initialize" => Managed::Change(Extent::Type),
        "initializes" => Managed::Change(Extent::Types),
        "copy" => Managed::Copy(Extent::Type),
        "copies" => Managed::Copy(Extent::Types),
        _ => return None,
    })
}

/// Does the work that reading a type takes at most.
fn types(at: TypeAt) -> Option<ManagedType> {
    spend(TYPE_WORK);
    let (size, record) = match at {
        TypeAt::Cell(0x40_2000) | TypeAt::Record(0x40_3000) => (12, true),
        TypeAt::Cell(0x40_2004) | TypeAt::Record(0x40_3004) => (4, true),
        TypeAt::Cell(0x40_2008) => (4, false),
        _ => return None,
    };
    Some(ManagedType { size, record })
}

/// A program with the calls of `text` to the routines of managed values. The words of [`routine`]
/// are calls that remove nothing.
fn program(texts: &[&str], succs: &[Vec<(u32, bool)>]) -> (Sample, Vec<(u32, Managed)>) {
    let calls = [
        "known", "cleans", "lost", "links", "nested", "guessed", "keeps", "takes",
    ];
    let mut order = Vec::new();
    let plain: Vec<String> = texts
        .iter()
        .map(|text| {
            let words = text.split_whitespace().map(|word| match routine(word) {
                Some(found) => {
                    order.push(Some(found));
                    "known"
                }
                None => {
                    if calls.contains(&word) {
                        order.push(None);
                    }
                    word
                }
            });
            words.collect::<Vec<_>>().join(" ")
        })
        .collect();
    let plain: Vec<&str> = plain.iter().map(String::as_str).collect();
    let sample = blocks(&plain, succs);
    let sites = sample.program.ops.iter().zip(&sample.program.sites);
    let sites = sites.filter(|(op, _)| matches!(op, Op::Call { .. }));
    let calls = sites.zip(order);
    let calls = calls.filter_map(|((_, &site), routine)| Some((site, routine?)));
    let calls = calls.collect();
    (sample, calls)
}

/// A function whose only `try` has `body` and whose `finally` has `last`, with this `epilogue`.
fn function(body: &str, last: &str, epilogue: &str) -> (Sample, Vec<(u32, Managed)>) {
    let texts = [
        &format!("{FRAME} OPEN"),
        &*format!("{body} CLOSE {LEAVE}"),
        &format!("{last} c3"),
        epilogue,
    ];
    let succs = [
        vec![(1, false), (2, true)],
        vec![(2, false)],
        vec![(3, false)],
        vec![],
    ];
    let (mut sample, calls) = program(&texts, &succs);
    // The push of EBP of the record, after `xor eax, eax`.
    sample.program.blocks[0].saves_ebp = Some(4);
    (sample, calls)
}

/// Makes the only frame of `solution` a `finally` of the blocks from `body` to `last`.
fn finally(solution: &mut Solution<'_>, sample: &Sample, body: usize, last: usize, cont: usize) {
    let program = &sample.program;
    let start = |block: usize| program.sites[program.blocks[block].first_op as usize];
    let end = program.blocks[last].first_op + program.blocks[last].ops - 1;
    solution.frames[0] = ExceptionFrame {
        kind: FrameKind::Finally,
        body_rva: start(body),
        terminal_rva: program.sites[end as usize],
        cont_rva: start(cont),
        ..solution.frames[0]
    };
}

fn solve<'s>(
    (sample, calls): &'s (Sample, Vec<(u32, Managed)>),
    change: impl FnOnce(&mut Solution<'s>),
) -> Solution<'s> {
    let managing = Managing {
        calls,
        types: &types,
    };
    let mut solution = Solution::managing(sample, managing);
    change(&mut solution);
    solution.clean(managing);
    solution
}

/// What the only load of `body`, its last instruction, finds in a function with this `finally`.
fn found(body: &str, last: &str) -> Local {
    let parts = function(body, last, EPILOGUE);
    let solution = solve(&parts, |solution| finally(solution, &parts.0, 2, 2, 3));
    at_end(&solution, body)
}

fn at_end(solution: &Solution<'_>, body: &str) -> Local {
    let words = body.split_whitespace().count() as u32;
    let op = solution.sample.program.blocks[1].first_op + words - 1;
    let local = locals_in(solution, &[op], &mut Unmetered).pop().unwrap();
    local.expect("a load at a known position").unwrap()
}

/// Whether the load has the constant that the function stored, and whether that rests on what the
/// function clears.
fn kept(local: &Local) -> (bool, bool) {
    let five = matches!(
        local.sites.single(),
        Some(LocalSite::Stored(_, StoredFrom::Constant(5)))
    );
    let rests = local
        .sites
        .rest
        .program
        .contains(Supposition::CleanupBounds);
    (five, rests)
}

/// The function gives the address of [`TWELVE`] to a callee and reads what is at
/// [`READ`].
#[test]
fn a_block_ends_at_a_variable_that_the_function_clears() {
    let body = format!("{SET} {TWELVE} known {READ}");
    let at = |place: &str, rest: &str| format!("8d45{place} {rest}");
    let (yes, no) = ((true, true), (false, false));
    let cases: &[(&str, String, (bool, bool))] = &[
        ("nothing", "90".into(), no),
        // The function clears a field of the block by itself, or the whole block at once.
        ("a field in the middle", at("f8", "clear4"), yes),
        ("a field at the start", at("f4", "clear4"), yes),
        (
            "the whole record",
            at("f4", &format!("{RECORD} finalize")),
            no,
        ),
        ("ten in a group", at("f4", "ba0a000000 clears"), no),
        ("three in a group", at("f4", "ba03000000 clears"), no),
        ("two in a group", at("f4", "ba02000000 clears"), yes),
        // The position is variables of its own, or their first or last byte.
        ("the position itself", at("fc", "clear4"), yes),
        ("the byte at [ebp-1]", at("ff", "clear4"), no),
        ("up to [ebp-6]", at("f3", "ba02000000 clears"), yes),
        ("up to [ebp-5]", at("f0", "ba03000000 clears"), yes),
        ("up to [ebp-4]", at("f1", "ba03000000 clears"), no),
        // Where the address is not in what the function clears.
        ("below it", at("f0", "clear4"), no),
        ("above the position", at("00", "clear4"), no),
        // A type or a number that is not read leaves the start alone.
        (
            "a type elsewhere",
            at("f8", &format!("{ELSEWHERE} finalize")),
            yes,
        ),
        (
            "the same at the address",
            at("f4", &format!("{ELSEWHERE} finalize")),
            no,
        ),
        ("a number elsewhere", at("f8", "89da clears"), yes),
        ("the same at the address", at("f4", "89da clears"), no),
        // Groups with the record of a type.
        (
            "a small record",
            at("f4", &format!("{SMALL} finalize")),
            yes,
        ),
        (
            "two small records",
            at("f4", &format!("b902000000 {SMALL} finalizes")),
            yes,
        ),
        (
            "three small records",
            at("f4", &format!("b903000000 {SMALL} finalizes")),
            no,
        ),
        (
            "a number of records elsewhere",
            at("f8", &format!("89d9 {SMALL} finalizes")),
            yes,
        ),
        // mov ebx, 4 and mov edx, [ebx+0x402004], which is the cell of another type.
        (
            "a cell by a register",
            at("f4", "bb04000000 8b9304204000 finalize"),
            no,
        ),
        // mov edx, fs:[0x402004] and mov dx, [0x402004]
        (
            "a cell of another segment",
            at("f4", "648b1504204000 finalize"),
            no,
        ),
        ("a half of a cell", at("f4", "668b1504204000 finalize"), no),
        (
            "a record by its address",
            at("f4", "ba00304000 finalize"),
            no,
        ),
        (
            "a small record by its address",
            at("f4", "ba04304000 finalize"),
            yes,
        ),
        ("nothing in a group", at("f8", "31d2 clears"), no),
        // The address is not known, or is not in EAX.
        ("another address", "89d8 clear4".into(), no),
        ("an address in EDX", "8d55f8 89d8 clear4".into(), no),
        // What the function does not clear.
        ("initialize", at("f8", &format!("{SMALL} initialize")), no),
        ("a call of another routine", at("f8", "known"), no),
        (
            "initialize, with a variable that is cleared",
            at("f8", &format!("{SMALL} initialize 8d45c0 clear4")),
            no,
        ),
        // The second of two.
        ("two variables", at("ec", "clear4 8d45f8 clear4"), yes),
    ];
    for (what, last, expected) in cases {
        assert_eq!(kept(&found(&body, last)), *expected, "{what}");
    }
}

/// The answer names what the places and the sizes rest on, and only when the areas matter to it.
#[test]
fn only_what_the_areas_spare_rests_on_them() {
    let clean = "8d45f8 clear4";
    let on = |body: &str| found(body, clean).sites.rest;
    let ebp = |body: &str| on(body).hypotheses.contains(Hypothesis::EbpHandler);
    // The address of the position leaves after the last call, that of [ebp-4] is above it, and
    // [ebp-32] is below [ebp-12].
    for (what, body, cleaned) in [
        ("no address left", format!("{SET} known {READ}"), false),
        ("one below", format!("{SET} {TWELVE} known {READ}"), true),
        (
            "one above",
            "c745f005000000 8d45fc known 8b4df0".into(),
            false,
        ),
        (
            "a position below",
            format!("c745e005000000 {TWELVE} known 8b4de0"),
            false,
        ),
    ] {
        let rest = on(&body);
        assert_eq!(
            rest.program.contains(Supposition::CleanupBounds),
            cleaned,
            "{what}"
        );
        assert_eq!(ebp(&body), cleaned, "{what}");
        assert!(rest.program.contains(Supposition::PrivateLocals), "{what}");
    }
}

/// A pointer that the function reads back from the memory is one of those that left.
#[test]
fn a_pointer_that_comes_back_ends_at_the_same_place() {
    // lea eax, [ebp-12]; mov ds:[0x2000], eax; mov ebx, ds:[0x2000]; mov [ebx], ecx.
    let body = format!("{SET} {TWELVE} a300200000 8b1d00200000 890b {READ}");
    assert_eq!(kept(&found(&body, "8d45f8 clear4")), (true, true));
    assert_eq!(kept(&found(&body, "90")), (false, false));
}

/// What says that the routine takes more or less than a variable leaves no area at all.
#[test]
fn what_contradicts_the_areas_takes_them_all() {
    let body = |before: &str| format!("{before} {SET} {TWELVE} known {READ}");
    let (yes, no) = ((true, true), (false, false));
    // mov ecx, [0x402000]
    let copied = "8b0d00204000";
    let direct = "8d45f8 clear4".to_string();
    let cases: &[(&str, String, String, (bool, bool))] = &[
        ("nothing", "90".into(), direct.clone(), yes),
        // A record from [ebp-12], with the string that is cleared by itself in the middle.
        (
            "a record that is initialized",
            format!("{TWELVE} {RECORD} initialize"),
            direct.clone(),
            no,
        ),
        (
            "records that are initialized",
            format!("8d45dc b904000000 {RECORD} initializes"),
            direct.clone(),
            no,
        ),
        (
            "a record that is copied there",
            format!("{TWELVE} {copied} copy"),
            direct.clone(),
            no,
        ),
        (
            "a record that is copied from there",
            format!("8d55f4 89d8 {copied} copy"),
            direct.clone(),
            no,
        ),
        (
            "records that are copied",
            format!("{TWELVE} {copied} copies"),
            direct.clone(),
            no,
        ),
        (
            "a record that starts there and is not read",
            format!("8d45f8 {ELSEWHERE} initialize"),
            direct.clone(),
            no,
        ),
        // Those that say nothing against it.
        (
            "a record below",
            format!("8d45ec {RECORD} initialize"),
            direct.clone(),
            yes,
        ),
        (
            "strings",
            format!("8d45f4 b903000000 {STRING} initializes"),
            direct.clone(),
            yes,
        ),
        (
            "a record that is not read below",
            format!("{TWELVE} {ELSEWHERE} initialize"),
            direct.clone(),
            yes,
        ),
        (
            "a group that is not read",
            format!("8d45f8 b902000000 {ELSEWHERE} initializes"),
            direct.clone(),
            yes,
        ),
        // The type of the same record, and of one of a group.
        (
            "the same record",
            format!("8d45f8 {SMALL} initialize"),
            format!("8d45f8 {SMALL} finalize"),
            yes,
        ),
        (
            "one of the group",
            format!("8d45f8 {SMALL} initialize"),
            format!("{TWELVE} b902000000 {SMALL} finalizes"),
            yes,
        ),
        (
            "a record around the one cleared",
            format!("{TWELVE} {RECORD} initialize"),
            format!("8d45f8 {SMALL} finalize"),
            no,
        ),
        (
            "a record cleared as a string",
            format!("8d45f8 {SMALL} initialize"),
            direct.clone(),
            no,
        ),
        (
            "a record cleared by the type of a string",
            format!("8d45f8 {SMALL} initialize"),
            format!("8d45f8 {STRING} finalize"),
            no,
        ),
        (
            "a record longer than the one cleared there",
            format!("{TWELVE} {RECORD} initialize"),
            format!("{TWELVE} {SMALL} finalize"),
            no,
        ),
        (
            "two records that end with the one cleared",
            format!("{TWELVE} b902000000 {SMALL} initializes"),
            format!("8d45f8 {SMALL} finalize"),
            no,
        ),
        (
            "a record over one that is cleared and not read",
            format!("{TWELVE} {RECORD} initialize"),
            format!("8d45f8 {ELSEWHERE} finalize"),
            no,
        ),
        // Two areas, one over the other or the same.
        (
            "the start of the block twice, once without its size",
            "90".into(),
            format!("{TWELVE} 89da clears {TWELVE} clear4"),
            yes,
        ),
        (
            "a group that passes the whole frame",
            "90".into(),
            "8d45ec ba0000ff7f clears 8d45f8 clear4".into(),
            no,
        ),
        (
            "one over the other",
            "90".into(),
            "8d45f8 clear4 8d45fa clear4".into(),
            no,
        ),
        (
            "two sizes",
            "90".into(),
            "8d45f8 clear4 8d45f8 clear16".into(),
            no,
        ),
        (
            "the same twice",
            "90".into(),
            "8d45f8 clear4 8d45f8 clear4".into(),
            yes,
        ),
        (
            "the same, once without its size",
            "90".into(),
            "8d45f8 89da clears 8d45f8 clear4".into(),
            yes,
        ),
        (
            "the same as a string and a record",
            "90".into(),
            format!("8d45f8 {ELSEWHERE} finalize 8d45f8 clear4"),
            no,
        ),
        (
            "one after the other",
            "90".into(),
            "8d45f4 clear4 8d45f8 clear4".into(),
            yes,
        ),
    ];
    for (what, before, last, expected) in cases {
        assert_eq!(kept(&found(&body(before), last)), *expected, "{what}");
    }
}

/// Only a `finally` that goes in a straight line to an epilogue clears the variables.
#[test]
fn only_the_last_finally_clears_whole_variables() {
    let body = format!("{SET} {TWELVE} known {READ}");
    let clear = "8d45f8 clear4";
    let of = |epilogue: &str, change: &dyn Fn(&mut ExceptionFrame)| {
        let parts = function(&body, clear, epilogue);
        let solution = solve(&parts, |solution| {
            finally(solution, &parts.0, 2, 2, 3);
            change(&mut solution.frames[0]);
        });
        kept(&at_end(&solution, &body)).0
    };
    let same = |_: &mut ExceptionFrame| {};
    for (what, epilogue, last) in [
        ("mov esp, ebp; pop ebp; ret", EPILOGUE, true),
        ("leave; ret 8", "c9 c20800", true),
        ("a result", "0fb645f7 5f 5e 5b 89ec 5d c3", true),
        ("eight operations", "58 58 58 58 58 58 58 c3", true),
        ("nine operations", "58 58 58 58 58 58 58 58 c3", false),
        ("a store", "8945f0 89ec 5d c3", false),
        ("a call", "known 89ec 5d c3", false),
        ("pop dword ptr [eax]", "8f00 5d c3", false),
        ("no return", "89ec 5d", false),
        ("another record", "OPEN", false),
    ] {
        assert_eq!(of(epilogue, &same), last, "{what}");
    }
    type Change = fn(&mut ExceptionFrame);
    let changes: [(&str, Change); 5] = [
        ("an except", |frame| frame.kind = FrameKind::Except),
        ("not in the flow", |frame| {
            frame.flags |= FRAME_CONT_UNREACHED
        }),
        ("no continuation", |frame| frame.cont_rva = 0),
        ("no body", |frame| frame.body_rva -= 1),
        ("another end", |frame| frame.terminal_rva += 1),
    ];
    for (what, change) in changes {
        assert!(!of(EPILOGUE, &change), "{what}");
    }
    // Blocks of the body, with where they go.
    let line = |texts: [&str; 2], first: Vec<(u32, bool)>, start: usize| {
        let texts = [
            &format!("{FRAME} OPEN"),
            &*format!("{body} CLOSE {LEAVE}"),
            texts[0],
            texts[1],
            EPILOGUE,
        ];
        let succs = [
            vec![(1, false), (2, true)],
            vec![(2, false)],
            first,
            vec![(4, false)],
            vec![],
        ];
        let mut parts = program(&texts, &succs);
        parts.0.program.blocks[0].saves_ebp = Some(4);
        let solution = solve(&parts, |solution| finally(solution, &parts.0, start, 3, 4));
        kept(&at_end(&solution, &body)).0
    };
    let two = [clear, "90 c3"];
    assert!(line(two, vec![(3, false)], 2));
    assert!(line(["90", "8d45f8 clear4 c3"], vec![(3, false)], 2));
    // The call before the body, where another one starts.
    assert!(!line(two, vec![(3, false)], 3));
    assert!(!line(two, vec![(3, false), (4, false)], 2));
    assert!(!line(two, vec![(4, false), (3, false)], 2));
    assert!(!line(two, vec![(3, true)], 2));
}

/// Two records with one body clear the same.
#[test]
fn a_body_of_two_records_is_read() {
    let body = format!("{SET} {TWELVE} known {READ}");
    let parts = function(&body, "8d45f8 clear4", EPILOGUE);
    let solution = solve(&parts, |solution| {
        finally(solution, &parts.0, 2, 2, 3);
        let same = solution.frames[0];
        solution.frames.push(same);
    });
    assert_eq!(solution.cleanup.len(), 1);
    assert!(kept(&at_end(&solution, &body)).0);
}

/// What the function clears tells nothing of what is above the EBP that it saved.
#[test]
fn an_area_that_passes_the_saved_frame_pointer_ends_there() {
    // mov dword ptr [ebp+8], 5; the address of [ebp-12]; mov ecx, [ebp+8].
    let body = format!("c7450805000000 {TWELVE} known 8b4d08");
    let last = format!("{TWELVE} ba0a000000 clears");
    assert_eq!(kept(&found(&body, &last)), kept(&found(&body, "90")));
    assert!(kept(&found(&body, &last)).0);
}

/// Each way out of the function may have a `finally` of its own.
#[test]
fn every_last_finally_is_read() {
    let texts = [
        &format!("{FRAME} OPEN"),
        &*format!("90 CLOSE {LEAVE}"),
        "8d45f8 clear4 c3",
        "8d45ec clear4 c3",
        EPILOGUE,
    ];
    let next = |to| vec![(to, false)];
    let succs = [
        vec![(1, false), (2, true)],
        next(2),
        next(3),
        next(4),
        vec![],
    ];
    let mut parts = program(&texts, &succs);
    parts.0.program.blocks[0].saves_ebp = Some(4);
    let solution = solve(&parts, |solution| {
        finally(solution, &parts.0, 3, 3, 4);
        let last = solution.frames[0];
        finally(solution, &parts.0, 2, 2, 4);
        solution.frames.push(last);
    });
    assert_eq!(solution.cleanup.len(), 2);
}

/// The line of a body ends where another body starts, in any order of the frames.
#[test]
fn the_order_of_the_frames_changes_no_area() {
    let texts = [
        &format!("{FRAME} OPEN"),
        "8d45ec clear4",
        "8d45f8 clear4 c3",
        EPILOGUE,
    ];
    let next = |to| vec![(to, false)];
    let succs = [vec![(1, false), (2, true)], next(2), next(3), vec![]];
    let mut parts = program(&texts, &succs);
    parts.0.program.blocks[0].saves_ebp = Some(4);
    for bodies in [[1, 2], [2, 1]] {
        let solution = solve(&parts, |solution| {
            finally(solution, &parts.0, bodies[0], 2, 3);
            let first = solution.frames[0];
            finally(solution, &parts.0, bodies[1], 2, 3);
            solution.frames.push(first);
        });
        assert_eq!(solution.cleanup.len(), 1, "{bodies:?}");
    }
}

/// The work of reading the areas grows with the function, is paid before it is done, and so are
/// the bytes.
#[test]
fn the_areas_pay_for_their_work_and_bytes() {
    // lea eax, [ebp-8]; call; for each of `count` variables, and as many frames.
    let of = |count: usize, frames: usize| {
        let clear: String = (0..count)
            .map(|at| {
                let place: String = (-16 - 4 * at as i32)
                    .to_le_bytes()
                    .iter()
                    .map(|byte| format!("{byte:02x}"))
                    .collect();
                format!("8d85{place} {SMALL} finalize ")
            })
            .collect();
        let parts = function("90", &clear, EPILOGUE);
        let solution = solve(&parts, |solution| {
            finally(solution, &parts.0, 2, 2, 3);
            let one = solution.frames[0];
            solution.frames.resize(frames, one);
        });
        let code = solution.code();
        // The list of the calls, with the events.
        SPENT.with(|spent| spent.set(0));
        let mut reading = Watched::over(0);
        test_alloc::start();
        let solved = code.solved;
        let events = events::read(
            code.program,
            solved,
            code.notes,
            &solution.frames,
            &parts.1,
            &mut reading,
        );
        let report = test_alloc::stop();
        reading.check();
        assert!(report.worst_excess <= 0, "{report:?}");
        let events = events.unwrap();
        assert_eq!(events.managed().len(), count);
        let space = Space::of(code, &mut Unmetered).unwrap();
        let classes = classes::classes(code, &space, &mut Unmetered).unwrap();
        let held = solution.events.heap_bytes() + space.heap_bytes() + classes.heap_bytes();
        SPENT.with(|spent| spent.set(0));
        crate::LOOKED.set(0);
        let mut meter = Watched::over(held);
        test_alloc::start();
        let cleanup = Cleanup::of(code, &solution.frames, &types, held, &mut meter);
        let report = test_alloc::stop();
        meter.check();
        assert!(report.worst_excess <= 0, "{report:?}");
        assert_eq!(cleanup.unwrap().len(), count);
        let done = SPENT.with(|spent| spent.get()) + crate::LOOKED.get();
        assert!(done <= meter.units, "{done} of {}", meter.units);
        meter.units
    };
    for (what, sizes) in [
        ("calls", [(200, 1), (400, 1), (800, 1)]),
        ("frames", [(1, 1_000), (1, 2_000), (1, 4_000)]),
    ] {
        let [once, twice, four] = sizes.map(|(count, frames)| of(count, frames));
        assert!(
            (four - twice) * 10 <= (twice - once) * 23,
            "{what}, {once} {twice} {four}"
        );
    }
}

/// The calls in blocks that nothing reaches are passed over, and that is paid too. The bytes of
/// the list are those of the calls given.
#[test]
fn the_calls_that_are_not_reached_are_paid() {
    let sample = blocks(&["90 c3"], &[vec![]]);
    let solution = Solution::of(&sample);
    let code = solution.code();
    let read = |count: usize| {
        let calls = vec![(0, Managed::Clear(Extent::Bytes(4))); count];
        SPENT.with(|spent| spent.set(0));
        let mut meter = Watched::over(0);
        let (frames, solved) = (&solution.frames, code.solved);
        let events = events::read(code.program, solved, code.notes, frames, &calls, &mut meter);
        meter.check();
        events.unwrap().heap_bytes()
    };
    let list = (50_000 * size_of::<ManagedCall>()) as u64;
    assert_eq!(read(50_000), read(0) + list);
}

/// Each address that leaves is searched among the areas, which stay until the end of the pass.
#[test]
fn the_pass_pays_for_the_areas_that_it_has() {
    let exits = 200;
    let text = format!(
        "55 89e5 81ec00200000 {} {READ}",
        "8d45f4 known ".repeat(exits)
    );
    let sample = blocks(&[&text], &[vec![]]);
    let last = sample.program.ops.len() as u32 - 1;
    let run = |count: i32| {
        let areas: Vec<_> = (0..count)
            .map(|at| (4 * at - 8_000, 4 * at - 7_996))
            .collect();
        let mut solution = Solution::of(&sample);
        solution.cleanup = Cleanup::chosen(&areas, HypothesisSet::EMPTY);
        SPENT.with(|spent| spent.set(0));
        let mut meter = Watched::over(0);
        let code = solution.code();
        let space = Space::of(code, &mut meter).unwrap();
        let classes = classes::classes(code, &space, &mut meter).unwrap();
        let pass = Pass::new(code, &space, &classes, &solution.cleanup, &mut meter).unwrap();
        let frame = Frame::new(code, &space, &pass, 0, &mut meter).unwrap();
        locals::locals(&frame, &[last], &mut meter).unwrap();
        meter.check();
        (meter.units, meter.held(), solution.cleanup.heap_bytes())
    };
    let ((few, less, one), (many, more, all)) = (run(1), run(1_000));
    let search = search_work(1_000) - search_work(1);
    assert!(many - few >= exits as u64 * search, "{few} {many}");
    assert!(more - less >= all - one, "{less} {more}");
}

/// Lines that meet are gone over once, however many bodies start in them.
#[test]
fn many_bodies_in_one_line_are_linear() {
    let of = |count: usize, bodies: usize| {
        let mut texts = vec![format!("{FRAME} OPEN")];
        texts.resize(count, "90".into());
        texts.push("8d45f8 clear4".into());
        texts.push(EPILOGUE.into());
        let texts: Vec<&str> = texts.iter().map(String::as_str).collect();
        let last = texts.len() as u32 - 1;
        let succs: Vec<_> = (0..=last)
            .map(|at| {
                if at == last {
                    vec![]
                } else {
                    vec![(at + 1, false)]
                }
            })
            .collect();
        let parts = program(&texts, &succs);
        let solution = solve(&parts, |solution| {
            // The last ones first, so that they are not in order.
            for at in (1..bodies).rev() {
                // Each one ends where no line gets.
                finally(solution, &parts.0, at, at, last as usize);
                solution.frames[0].terminal_rva = 0;
                let one = solution.frames[0];
                solution.frames.push(one);
            }
        });
        let mut meter = Watched::over(0);
        SPENT.with(|spent| spent.set(0));
        crate::LOOKED.set(0);
        test_alloc::start();
        let cleanup = Cleanup::of(solution.code(), &solution.frames, &types, 0, &mut meter);
        let report = test_alloc::stop();
        assert!(report.worst_excess <= 0, "{report:?}");
        assert_eq!(cleanup.unwrap().len(), 0);
        meter.check();
        let done = SPENT.with(|spent| spent.get()) + crate::LOOKED.get();
        assert!(done <= meter.units, "{done} of {}", meter.units);
        meter.units
    };
    // One body that no other shares the line with.
    of(4_000, 2);
    let [once, twice, four] = [200, 400, 800].map(|count| of(count, count));
    assert!(
        (four - twice) * 10 <= (twice - once) * 23,
        "{once} {twice} {four}"
    );
}

/// The hypotheses of the areas are those of the addresses, the numbers and the types.
#[test]
fn the_areas_rest_on_what_their_calls_receive() {
    // EBP rests on the handler, and on each call that it passes.
    let (abi, handler) = (Hypothesis::AbiAssumed, Hypothesis::EbpHandler);
    let of = |last: &str| {
        let parts = function("90", last, EPILOGUE);
        let solution = solve(&parts, |solution| finally(solution, &parts.0, 2, 2, 3));
        assert_eq!(solution.cleanup.len(), 1, "{last}");
        solution.cleanup.hypotheses.iter().collect::<Vec<_>>()
    };
    assert_eq!(of("8d45f8 clear4"), [handler]);
    // This call keeps EBP by its body and EBX, which has the number, only by the convention.
    assert_eq!(of("guessed 8d45f8 clear4"), [handler]);
    assert_eq!(of("bb02000000 guessed 89da 8d45f8 clears"), [abi, handler]);
    // The number and the type are in registers that a call keeps.
    assert_eq!(of("bb02000000 89da 8d45f8 clears"), [handler]);
    for last in [
        "bb02000000 known 89da 8d45f8 clears",
        "8b1d00204000 known 89da 8d45f8 finalize",
        "bb02000000 known 89d9 8b1500204000 8d45f8 finalizes",
    ] {
        assert_eq!(of(last), [abi, handler], "{last}");
    }
    assert_eq!(
        of("bb02000000 known 89d9 8b1500204000 8d45f8 finalize"),
        [abi, handler]
    );
}
