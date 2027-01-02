//! How far a list of callers looks for what runs a branch into the middle of one of them.
//!
//! In each program `F` calls `X` at `P`, and other code goes there with another value, or would
//! if something ran it. Next to a program where it runs is the one where it does not.

use std::collections::BTreeMap;

use bpl_xref::analysis::Analysis;
use bpl_xref::callers::{CallerState, OpenCause};
use bpl_xref::case::run_case;
use bpl_xref::cfg::{CfgLimits, CfgResource};
use bpl_xref::locate::Exhaustion;
use bpl_xref::{Budget, PeView, Va};

#[path = "support/assembly.rs"]
mod assembly;
#[path = "support/class_images.rs"]
mod class_images;
#[path = "support/locate_images.rs"]
mod locate_images;

use assembly::assemble;
use class_images::{BASE, put32};
use locate_images::OPTIONAL;

const CALLED: CallerState = CallerState::Open(OpenCause::InsideCalled);
const JUMPED: CallerState = CallerState::Open(OpenCause::InsideJumped);
const POINTED: CallerState = CallerState::Open(OpenCause::InsidePointed);
const CLOSED: CallerState = CallerState::Closed;
/// So large that a session has room for the whole work of a flow.
const LARGE: u32 = 0x80_0000;

const fn limited(by: CfgResource) -> CallerState {
    CallerState::Refused(Exhaustion::Cfg(by))
}

/// The function whose call another code gets to, its callee and a relocated dword.
const F: &str = "align; F: call L; short P; int3 1; P: call X; ret
    align; X: ret; align; L: ret; align; N0: ret; align; N1: ret; align; N2: ret; align; N3: ret; align; D: dd D";
/// Functions without a name, which leave the ones before them far from what comes after.
const APART: &str = "align; W0: ret; align; W1: ret; align; W2: ret; align; W3: ret
    align; W4: ret; align";
/// The same with a name.
const NAMED: &str = "align; Y0: ret; align; Y1: ret; align; Y2: ret; align; Y3: ret
    align; Y4: ret; align";
/// `mov eax, 5` and the jump to the call.
const ENTERS: &str = "db b8 05 00 00 00; jmp P";
/// A function whose exception frame has the handler at `E.h`, up to where the frame ends.
const FRAME: &str = "align; E: db 31 c0 55 68; dd E.h; db 64 ff 30 64 89 20; nop 1
    db 31 c0 5a 59 59 64 89 10";
const HANDLE_ON: &str = "@System@@HandleOnException$qqrv";
const HANDLE_ANY: &str = "@System@@HandleAnyException$qqrv";
const HANDLE_FINALLY: &str = "@System@@HandleFinally$qqrv";
const RAISE: &str = "@System@@RaiseExcept$qqrv";

/// The file of `program` and its labels. The labels that start with `F`, `E`, `Y` or `@` and have
/// no point are exported.
fn file(program: &str) -> (Vec<u8>, BTreeMap<String, u32>) {
    let labels = assemble(program, &[], LARGE).1;
    let named = |name: &&str| name.starts_with(['F', 'E', 'Y', '@']) && !name.contains('.');
    let name = |label: &str| match label.strip_prefix('@') {
        Some(_) => label.to_owned(),
        None => format!("@Unit@{label}$qqrv"),
    };
    let names = labels.keys().map(String::as_str).filter(named);
    let names: Vec<_> = names.map(|label| (label, name(label))).collect();
    assemble(program, &names, LARGE)
}

fn ask(data: &[u8], callees: &[u32]) -> Vec<CallerState> {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let states = callees.iter().map(|&at| {
        let set = analysis.callers(Va(u64::from(at))).unwrap();
        set.state()
    });
    states.collect()
}

/// Asks who calls each one of `states` alone, and all of them in both orders. No question changes
/// the answer of another one.
#[track_caller]
fn check_all(program: &str, states: &[(&str, CallerState)]) {
    let (data, labels) = file(program);
    let (mut callees, mut expected): (Vec<_>, Vec<_>) = states
        .iter()
        .map(|&(callee, state)| (labels[callee], state))
        .unzip();
    for (callee, state) in callees.iter().zip(&expected) {
        assert_eq!(ask(&data, &[*callee]), [*state], "{program}\n{labels:x?}");
    }
    for _ in 0..2 {
        assert_eq!(ask(&data, &callees), expected, "{program}");
        callees.reverse();
        expected.reverse();
    }
}

#[track_caller]
fn check(program: &str, state: CallerState) {
    check_all(program, &[("X", state)]);
}

/// The routine that enters is called by an arm of `F` itself.
#[test]
fn what_the_function_itself_calls_runs() {
    for (called, state) in [("R", JUMPED), ("E", CLOSED)] {
        let program = format!(
            "align; F: cmp ecx, 1; ja P0; table ecx T; P0: call L; short P; int3 1
             P: call X; ret; F.a: call {called}; ret; F.b: ret; align; T: dd F.a F.b
             align; X: ret; align; L: ret; align; int3 1; R: nop 1; {ENTERS}; align; E: ret
             align; N0: ret; align; N1: ret; align; N2: ret; align; N3: ret"
        );
        check(&program, state);
    }
}

/// The index has no start for the routine, whose flow is exact. It calls another one before it
/// enters.
#[test]
fn a_call_to_an_exact_routine_without_a_start_runs_all_of_it() {
    for (before, state) in [("nop 1", JUMPED), ("ret; int3 1", CLOSED)] {
        let program = format!(
            "align; E: {before}; call R; ret; {APART}; ret; nop 1; R: call T; {ENTERS}
             {F}; align; T: ret"
        );
        check(&program, state);
    }
}

/// The call to the routine is looked at first as what comes before the jump of `E`, past which
/// only an exact flow counts, and then as what runs the routine.
#[test]
fn an_instruction_that_was_seen_past_a_call_is_seen_again() {
    let program = |e: &str| {
        format!(
            "align; ret; nop 1; R: call T; db b8 05 00 00 00; R.s: jmp P; {F}; align; T: ret; {e}"
        )
    };
    // `test edx, edx; je E.b; jmp ecx`.
    let open = "db 85 d2; jz E.b; db ff e1; E.b: call R; jmp R.s";
    check(&program(&format!("align; E: {open}")), JUMPED);
    check(&program(&format!("align; E: ret; int3 1; {open}")), CLOSED);
    let table = "align; E: db 85 d2; jz E.g; db ff e2; E.g: cmp ecx, 1; ja E.f; table ecx T1
        E.f: ret; E.a: call R; jmp R.s; E.b: ret; align; T1: dd E.a E.b";
    check(&program(table), JUMPED);
}

/// Only the whole flow of the routine would say that its call returns. Its limit is told when the
/// routine runs, and not when something certain opens the list.
#[test]
fn the_limit_of_a_routine_is_told_when_it_runs() {
    let cut = "R1: call T; blocks 33000; jmp J";
    let blocks = limited(CfgResource::Blocks);
    for (e, state) in [
        ("call R1; ret", blocks),
        ("ret; int3 1; call R1; ret", CLOSED),
        ("call R2; ret", JUMPED),
        ("call R1; call R2; ret", JUMPED),
        ("call R2; call R1; ret", JUMPED),
    ] {
        let program = format!(
            "align; ret; nop 1; R2: call T; db b8 05 00 00 00; J: jmp P; {cut}
             {F}; align; T: ret; align; E: {e}"
        );
        check(&program, state);
    }
    // The same when two arms of the function itself call them.
    for (first, second, state) in [
        ("R1", "R2", JUMPED),
        ("R2", "R1", JUMPED),
        ("R1", "E", blocks),
    ] {
        let program = format!(
            "align; ret; nop 1; R2: call T; db b8 05 00 00 00; J: jmp P; {cut}
             align; F: cmp ecx, 1; ja P0; table ecx T1; P0: call L; short P; int3 1
             P: call X; ret; F.a: call {first}; ret; F.b: call {second}; ret
             align; T1: dd F.a F.b; align; X: ret; align; L: ret; align; E: ret
             align; N0: ret; align; N1: ret; align; N2: ret; align; N3: ret; align; T: ret"
        );
        check(&program, state);
    }
}

/// Past a call that may not return, the first search takes only an exact flow. The second one finds
/// the jump when something runs what comes before it.
#[test]
fn past_a_call_the_flow_need_not_be_exact() {
    // `test edx, edx; je E.c; jmp ecx`.
    let open = "db 85 d2; jz E.c; db ff e1; E.c:";
    let program = |e: &str, called: &str| {
        format!("{F}; align; T: ret; align; E: {e}; ret; {APART}; E2: {open} {called} {ENTERS}")
    };
    // The exact one calls the other after another call.
    let hidden = |text: String| text.replace("E2", "R2");
    check(&hidden(program("call T; call E2", "")), JUMPED);
    check(&hidden(program("call E2", "call T;")), JUMPED);
    check(&program("jmp E2", "call T;"), JUMPED);
    check(&hidden(program("ret; int3 1; call E2", "call T;")), CLOSED);
    // This one never returns, whatever the flow says.
    let raises = format!("{F}; align; {RAISE}: ret; align; E: call {RAISE}; {ENTERS}");
    check(&raises, CLOSED);
}

#[test]
fn the_entry_of_the_loader_and_what_an_export_names_run() {
    let far = format!("{F}; align; E: ret; {NAMED}; ENTRY: nop 1; {ENTERS}").replace("ENTRY", "I");
    check(&far, CLOSED);
    let (mut data, labels) = file(&far);
    put32(&mut data, OPTIONAL + 16, labels["I"] - BASE);
    assert_eq!(ask(&data, &[labels["X"]]), [JUMPED]);
    // `test edx, edx; je E.c; jmp ecx`.
    let named = format!("{F}; align; E: db 85 d2; jz E.c; db ff e1; {NAMED}; E.c: {ENTERS}");
    check(&named, JUMPED);
}

/// Only a call that nothing runs tells of this start, so its flow says whether it is a function.
#[test]
fn the_limit_of_a_start_that_only_a_call_gives_is_told() {
    for (before, state) in [
        ("", limited(CfgResource::Blocks)),
        // `test edx, edx; je R.t; jmp ecx`, open without the limit as well.
        ("db 85 d2; jz R.t; db ff e1; R.t:", CLOSED),
    ] {
        let program = format!(
            "{F}; align; E: ret; int3 1; call R; ret
             align; R: {before} blocks 33000; jmp R.c; {NAMED}; R.c: {ENTERS}"
        );
        check(&program, state);
    }
}

/// The bytes of a call to the middle of `F` are inside an instruction of `E`, which is exact. The
/// limit cuts short a flow that may have code there and that a `jmp ecx` leaves open as well.
#[test]
fn a_limit_that_may_hide_a_call_inside_an_instruction_is_told() {
    for (count, last, state) in [
        (33000, "db b8 05 00 00 00; jmp C", CALLED),
        (33000, "ret", limited(CfgResource::Blocks)),
        (33, "db b8 05 00 00 00; jmp C", CALLED),
        (33, "ret", CLOSED),
    ] {
        // `test edx, edx; je E.o; jmp ecx`, and `mov dword [imm32], imm32` with the call. One to an
        // aligned address would make it the start of another caller.
        let f = F.replace("int3 1", "int3 2");
        let program = format!(
            "{f}; align; E1: db 85 d2; jz E1.o; db ff e1; E1.o: blocks {count}; {last}
             align; E2: nop 1; db c7 05; C: call P; nop 3; ret"
        );
        check(&program, state);
    }
}

/// `E` calls another function and then jumps to before its own start, where its flow does not go.
/// The second search finds what an open path leaves out of the first one.
#[test]
fn a_jump_to_before_a_function_leaves_the_rest_of_its_flow_exact() {
    let blocks = limited(CfgResource::Blocks);
    for (body, state) in [
        (format!("call T; {ENTERS}"), JUMPED),
        // `test edx, edx`.
        (
            format!("call T; db 85 d2; jz E.o; {ENTERS}; E.o: ret"),
            JUMPED,
        ),
        // The jump is to code that enters, past another call.
        ("call T; jmp B".to_owned(), JUMPED),
        ("ret; int3 1; call T; jmp B".to_owned(), CLOSED),
        // `jmp ecx` and an invalid instruction by another path.
        (
            format!("db 85 d2; jz E.o; db ff e1; E.o: call T; {ENTERS}"),
            JUMPED,
        ),
        (
            format!("db 85 d2; jz E.o; db 0f 0b; E.o: call T; {ENTERS}"),
            JUMPED,
        ),
        (
            format!("db 85 d2; jz E.o; db 0f 04; E.o: call T; {ENTERS}"),
            JUMPED,
        ),
        // The same after a jump to before the function, which its status then tells of.
        (
            format!("db 85 d2; jz N3; jz E.o; db 0f 04; E.o: call T; {ENTERS}"),
            JUMPED,
        ),
        // Only the limit leaves more than the jump out.
        ("call T; blocks 33000; jmp B".to_owned(), blocks),
        (
            "db 85 d2; jz N3; call T; blocks 33000; jmp B".to_owned(),
            blocks,
        ),
        (
            "db 85 d2; jz E.o; db ff e1; E.o: call T; blocks 33000; jmp B".to_owned(),
            JUMPED,
        ),
    ] {
        let program = format!("{F}; align; T: ret; int3 1; B: call T; {ENTERS}; align; E: {body}");
        check(&program, state);
    }
    // The cells of a table, in a section that is longer than a flow may be.
    let table = format!(
        "{F}; align; T: ret; align; T1: dd N2 N3; align
         E: cmp ecx, 1; ja E.f; table ecx T1; E.f: call T; {ENTERS}; int3 262144"
    );
    check(&table, JUMPED);
}

#[test]
fn a_branch_is_followed_back_at_any_distance() {
    let again = NAMED.replace('Y', "Yy");
    for program in [
        format!("jmp E.a; {NAMED}; E.a: db 43; jmp E.c; {again}; E.c: {ENTERS}"),
        // `test ecx, ecx; je +2; ret`.
        format!("jmp E.a; {NAMED}; E.a: db 85 c9 74 02; ret; int3 1; {ENTERS}"),
        // A segment prefix before the jump.
        format!("jmp E.c; {NAMED}; E.c: db b8 05 00 00 00; db 2e; jmp P"),
    ] {
        check(&format!("{F}; align; E: {program}"), JUMPED);
        check(&format!("{F}; align; E: ret; int3 1; {program}"), CLOSED);
    }
}

#[test]
fn an_exception_frame_is_followed_back() {
    let handler = |name: &str| format!("align; {name}: ret");
    let (on, any) = (handler(HANDLE_ON), handler(HANDLE_ANY));
    let finally = handler(HANDLE_FINALLY);
    for program in [
        format!(
            "{on}; {FRAME}; jmp E.d; E.h: jmp {HANDLE_ON}; db 01 00 00 00; dd D E.c; E.d: ret
             {NAMED}; E.c: {ENTERS}"
        ),
        format!("{any}; {FRAME}; jmp E.d; {NAMED}; E.h: jmp {HANDLE_ANY}; {ENTERS}; E.d: ret"),
        // `pop ecx` where the `push` of the `finally` leads to.
        format!(
            "{finally}; {FRAME}; db 68; dd E.c; E.b: nop 1; ret
             E.h: jmp {HANDLE_FINALLY}; jmp E.b; {NAMED}; E.c: db 59; {ENTERS}"
        ),
    ] {
        check(&format!("{F}; {program}"), JUMPED);
        let dead = program.replacen("E: ", "E: ret; int3 1; ", 1);
        check(&format!("{F}; {dead}"), CLOSED);
    }
    // `mov ecx, E.r`, which only takes the address, with a dword before it as a class and its
    // handler.
    let taken = format!(
        "{F}; {finally}; {FRAME}; db 68; dd E.d; E.b: nop 1; ret
         E.h: jmp {HANDLE_FINALLY}; jmp E.b; E.d: nop 2; db b9; dd E.r; ret; int3 1
         E.r: nop 1; {ENTERS}"
    );
    check(&taken, CLOSED);
    // The bytes after the table of the clauses run into the jump, and no code goes to the table.
    let data = format!(
        "{F}; {on}; {FRAME}; jmp E.d; E.h: jmp {HANDLE_ON}; db 01 00 00 00 00 00 00 00; dd E.o
         db c0; {ENTERS}; int3 1; E.d: ret; int3 64; E.o: ret"
    );
    check(&data, CLOSED);
}

#[test]
fn a_jump_table_is_followed_back_from_any_of_its_cells() {
    let apart = "align; int3 32";
    for (check_of_it, jump, cells) in [
        ("cmp ecx, 1; ja E.f", "T1", "E.c E.f"),
        // `cmp ecx, 5; jb E.f`.
        (
            "db 83 f9 05 0f 82; E.x: db 00 00 00 00; cmp ecx, 6; ja E.f",
            "T1-20",
            "E.c E.f",
        ),
        // `cmp ecx, -2; jl +0`.
        (
            "db 83 f9 fe 7c 00; cmp ecx, 1; jg E.f",
            "T1+8",
            "E.c E.f E.f E.f",
        ),
        // `and ecx, 7`.
        (
            "cmp ecx, 5; ja E.f; db 83 e1 07; jz E.f",
            "T1-4",
            "E.c E.f E.f E.f E.f",
        ),
    ] {
        let body = format!(
            "{check_of_it}; db ff 24 8d; dd {jump}; E.f: ret; {NAMED}
             {apart}; T1: dd {cells}; {apart}; E.c: {ENTERS}"
        );
        check(&format!("{F}; align; E: {body}"), JUMPED);
        check(&format!("{F}; align; E: ret; int3 1; {body}"), CLOSED);
    }
}

/// The search takes at most the work of one flow, which this run needs more than.
#[test]
fn the_limit_of_the_search_is_told() {
    let program = |count: u32| format!("{F}; align; E: db b8 05 00 00 00; nop {count}; jmp P");
    check(&program(1_000), JUMPED);
    check(&program(300_000), limited(CfgResource::FlowWork));
}

/// `F` and `F2` call each one its own callee, and what a search for one of them finds dead may
/// run for the other one.
#[test]
fn what_led_to_nothing_for_one_function_is_looked_at_for_another() {
    let second = "align; F2: call L; short P2; int3 1; P2: call X2; ret; align; X2: ret";
    let framed = |body: &str| {
        format!(
            "{second}; align; L: ret; align; N0: ret; align; N1: ret; align; N2: ret; align
             N3: ret; align; {HANDLE_FINALLY}: ret; align
             F: db 55 8b ec 31 c0 55 68; dd F.h; db 64 ff 30 64 89 20; call L
             db 31 c0 5a 59 59 64 89 10 68; dd F.d; F.c: nop 1; {body}; call L; short P; int3 1
             P: call X; ret; F.h: jmp {HANDLE_FINALLY}; jmp F.c; F.d: db 5d; ret; align; X: ret"
        )
    };
    let enters_second = "db b8 05 00 00 00; jmp P2";
    // The frame of `F` itself leads to a routine that enters `F2`.
    let first = format!(
        "{}; int3 1; nop 1; call G; ret; align; G: {enters_second}",
        framed("call G")
    );
    check_all(&first, &[("X", CLOSED), ("X2", JUMPED)]);
    let own = framed("nop 1");
    check_all(&own, &[("X", CLOSED), ("X2", CLOSED)]);
    // Another function opens a frame with the handler of `F`.
    let shared = format!(
        "{own}; align; E: db 31 c0 55 68; dd F.h; db 64 ff 30 64 89 20; nop 1
         db 31 c0 5a 59 59 64 89 10; ret"
    );
    check_all(&shared, &[("X", JUMPED), ("X2", CLOSED)]);
    // The address after the table of `F` is in the same row, so the search takes the table as what
    // leads there, but not for `F`, whose flow has all that it reads.
    let row = format!(
        "{second}; align; F: cmp ecx, 1; ja P0; table ecx T1; P0: call L; short P; int3 1
         P: call X; ret; F.a: ret; F.b: ret; align; X: ret; align; L: ret; align; N0: ret
         align; N1: ret; align; N2: ret; align; N3: ret; align; T1: dd F.a F.b A; int3 1
         A: db b8 05 00 00 00; jz P; jmp P2"
    );
    check_all(&row, &[("X", CLOSED), ("X2", JUMPED)]);
    // A limit cuts what goes to both.
    let cut = format!(
        "int3 1; call G; ret; align; G: blocks 33000; jmp G.c; {NAMED}
         G.c: db b8 05 00 00 00; jz P; jmp P2; {F}; {second}"
    );
    let blocks = limited(CfgResource::Blocks);
    check_all(&cut, &[("X", blocks), ("X2", blocks)]);
}

/// Two jumps through a table, and a routine that goes to both, which only an arm of the second one
/// calls, past a call that may not return, so only the second search finds it when its flow is not
/// exact. Another function calls the first one, far from where it starts.
#[test]
fn the_order_of_the_sites_of_a_case_changes_no_answer() {
    let program = |called: &str, open: &str, more: &str| {
        format!(
            "align; F1: db 31 f6; cmp ecx, 2; ja F1.n; S1: table ecx T1; F1.n: ret
             F1.a: call T; call T; ret; F1.b: ret; F1.c: ret; align; T1: dd F1.a F1.b F1.c
             align; F2: db 31 f6; cmp ecx, 3; ja F2.n; db 83 e1 07; jz F2.n
             S2: table ecx T2-4; F2.n: ret; F2.a: call T; call {called}; ret; F2.b: ret
             F2.c: ret; align; T2: dd F2.a F2.b F2.c; align; T: ret
             align; R: {open} db b9 02 00 00 00 85 f6; jz R.o; jmp S1; R.o: jmp S2
             align; N0: ret; align; N1: ret; align; N2: ret; align; N3: ret
             {more}"
        )
    };
    let claim = "no other value comes by the paths of the flow";
    let read = |program: &str, order: &[&str]| {
        let (data, labels) = file(program);
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        let site = |name: &&str| ((*name).to_owned(), Va(u64::from(labels[*name])));
        let sites: Vec<_> = order.iter().map(site).collect();
        let mut out = Vec::new();
        run_case(&mut out, &mut analysis, &sites).unwrap();
        String::from_utf8(out).unwrap()
    };
    let calls = "align; E: blocks 33000; db b9 09 00 00 00; call S1; ret";
    // `test edi, edi; je +2; jmp edx`.
    let open = "db 85 ff 74 02 ff e2;";
    for (called, open, more, claims) in [
        ("R", open, "", [false, false]),
        ("R", "", "", [false, false]),
        ("T", "", "", [true, true]),
        ("T", "", calls, [false, true]),
    ] {
        let program = program(called, open, more);
        let alone = ["S1", "S2"].map(|site| read(&program, &[site]));
        assert_eq!(read(&program, &["S1", "S2"]), alone.concat(), "{called}");
        assert_eq!(
            read(&program, &["S2", "S1"]),
            [&*alone[1], &alone[0]].concat()
        );
        let says = [0, 1].map(|at| alone[at].contains(claim));
        assert_eq!(says, claims, "{}{}", alone[0], alone[1]);
    }
}

/// `E0` jumps to the call of `X` and to `E.a`, a branch of a function with a jump through a table,
/// one from its middle and the other from its end. What gets to its end is more than a search may
/// look at, and so is the flow of `E0`. The list needs only the way from `E0`, and the map tells the
/// limit also when `E1` goes to `E.a` for certain.
#[test]
fn a_map_that_is_partial_and_a_list_of_callers_take_nothing_from_each_other() {
    let work = CfgResource::FlowWork;
    for (middle, end, state) in [("P", "J", JUMPED), ("J", "P", limited(work))] {
        let program = format!(
            "{F}; align; D0: ret; align; E: cmp eax, 1; E.a: ja D0; S: table eax TS; A: ret; B: ret
             align; TS: dd A B; align; J0: ret; J: jmp E.a; {NAMED}; {APART}
             E0: nop 45000; jz {middle}; nop 45000; jmp {end}; align; E1: jmp J; align; Z: ret"
        );
        let (data, labels) = file(&program);
        let at = |label: &str| Va(u64::from(labels[label]));
        let sites = [("S".to_owned(), at("S"))];
        for order in ["case", "callers", "case callers", "callers case"] {
            let mut budget = Budget::default();
            let view = PeView::parse(&data, &mut budget).unwrap();
            let mut analysis = Analysis::new(&view, &mut budget);
            for asked in order.split(' ') {
                if asked == "callers" {
                    let found = analysis.callers(at("X")).unwrap().state();
                    assert_eq!(found, state, "{order}, {middle}");
                    continue;
                }
                let report = run_case(&mut Vec::new(), &mut analysis, &sites).unwrap();
                let limit = Some(Exhaustion::Cfg(work));
                assert_eq!(report.unsearched_cause, limit, "{order}, {middle}");
            }
        }
    }
}

/// The bytes before the jump to `E.a` are of no function. A search that looks at 80,000 of them
/// ends before its limit, and one that looks at 200,000 does not, whatever the search for the
/// callers of `X` kept before, which are the bytes of `E0` or of `Q0`.
#[test]
fn what_other_searches_keep_brings_no_search_nearer_to_its_limit() {
    let work = Exhaustion::Cfg(CfgResource::FlowWork);
    let far = APART.replace('W', "V");
    for (other, state) in [("E0", JUMPED), ("int3 1; Q0", CLOSED)] {
        for (count, limit) in [(80_000, None), (200_000, Some(work))] {
            let program = format!(
                "{F}; align; D0: ret; align; E: cmp eax, 1; E.a: ja D0; S: table eax TS; A: ret
                 B: ret; align; TS: dd A B; {NAMED}; {APART}; {other}: nop 40000; jmp P
                 {far}; int3 1; Q1: nop {count}; jmp E.a; align; Z: ret"
            );
            let (data, labels) = file(&program);
            let at = |label: &str| Va(u64::from(labels[label]));
            for after in [false, true] {
                let mut budget = Budget::default();
                let view = PeView::parse(&data, &mut budget).unwrap();
                let mut analysis = Analysis::new(&view, &mut budget);
                if after {
                    assert_eq!(analysis.callers(at("X")).unwrap().state(), state, "{other}");
                }
                let sites = [("S".to_owned(), at("S"))];
                let report = run_case(&mut Vec::new(), &mut analysis, &sites).unwrap();
                assert_eq!(report.unsearched_cause, limit, "{other}, {count}, {after}");
            }
        }
    }
}

/// `F` with 200 bytes that no flow has between its two parts, and who may go to them.
fn parted(between: &str, more: &str) -> String {
    format!(
        "align; F: call L; jmp P; {between}; P: nop 4; call X; ret; align; X: ret; align; L: ret
         align; N0: ret; align; N1: ret; align; N2: ret; align; N3: ret; align; D: dd D
         {NAMED}; {more}"
    )
}

/// `test edx, edx; je E.o; jmp ecx`, which leaves the flow of `E` open.
const OPEN: &str = "db 85 d2; jz E.o; db ff e1; E.o:";

/// Each one that runs into the second part from farther back than the first search looks, and next
/// to it the same code that nothing runs.
#[test]
fn who_runs_into_a_part_from_far_before_it_opens_the_list() {
    let nops = "M: nop 200";
    let past_a_call = format!("{OPEN} call T; jmp M");
    for (between, e, state) in [
        (nops, "db b8 05 00 00 00; jmp M", JUMPED),
        (nops, "db b8 05 00 00 00; jz M; ret", JUMPED),
        // `mov ecx`, whose number is the first bytes of the part, also after a `ret` inside of
        // another instruction.
        ("M: nop 199; db b9", "jmp M", JUMPED),
        ("M: nop 194; db 05; ret; nop 3; db b9", "jmp M", JUMPED),
        // After a call, in a flow that is not exact.
        (nops, &past_a_call, JUMPED),
        // `call [C]`, `jmp [C]` and `push [C]; ret`.
        (nops, "db ff 15; dd C; ret", POINTED),
        (nops, "db ff 25; dd C", POINTED),
        (nops, "db ff 35; dd C; ret", POINTED),
        // `push M; ret`, `mov eax, M; jmp eax`, `mov ecx, [C]; call ecx` and `mov eax, [C]; jmp eax`.
        (nops, "db 68; dd M; ret", POINTED),
        (nops, "db b8; dd M; db ff e0", POINTED),
        (nops, "db 8b 0d; dd C; db ff d1; ret", POINTED),
        (nops, "db a1; dd C; db ff e0", POINTED),
        // `mov eax, M` that goes on into a `jmp eax` which was read before it.
        (
            nops,
            "jz E.a; jmp E.j; E.a: db b8; dd M; E.j: db ff e0",
            POINTED,
        ),
        // `imul ecx, ecx, 1` leaves nothing known of the bounds.
        (
            nops,
            "cmp ecx, 1; ja N0; db 6b c9 01; table ecx C-8",
            POINTED,
        ),
        // The last value of the index is the first one with a cell.
        (nops, "cmp ecx, 2; ja N0; table ecx C-8", POINTED),
    ] {
        let program = |e: &str| {
            let more = format!("align; T: ret; align; C0: dd D D; C: dd M; dd D; align; E: {e}");
            parted(between, &more)
        };
        check(&program(e), state);
        check(&program(&format!("ret; int3 1; {e}")), CLOSED);
    }
}

/// A function that only its prologue gives may not run, so its table leads there only for who is
/// known to run it.
#[test]
fn a_table_of_a_function_that_nothing_runs_leaves_the_list_closed() {
    // `push ebp; mov ebp, esp`, and `test edx, edx; je +2; jmp ecx`, which leaves the flow open.
    let reader = "align; Q: db 55 8b ec 85 d2 74 02 ff e1; cmp ecx, 2; ja N0; table ecx C-8";
    for (e, state) in [
        ("call Q; ret", POINTED),
        ("ret; int3 1; call Q; ret", CLOSED),
    ] {
        let more = format!("align; C0: dd D D; C: dd M; dd D; {reader}; align; E: {e}");
        check(&parted("M: nop 200", &more), state);
    }
}

/// The same code when it does not go to the address that it has, or not on into the part.
#[test]
fn what_does_not_go_on_into_a_part_leaves_the_list_closed() {
    let nops = "M: nop 200";
    for (between, e) in [
        ("M: nop 100; ret; nop 99", "jmp M"),
        (&format!("M: nop 100; call {RAISE}; nop 95"), "jmp M"),
        // `mov ecx, [C]` and `mov ecx, M`, which no jump uses.
        (nops, "db 8b 0d; dd C; ret"),
        (nops, "db b9; dd M; ret"),
        // `mov eax, [C]; mov eax, ecx; jmp eax`.
        (nops, "db a1; dd C; db 8b c1 ff e0"),
        // `push M; pop eax; ret`.
        (nops, "db 68; dd M; db 58; ret"),
        // The bounds of the index leave the cell out, by `cmp ecx, 1` and by `cmp ecx, 3; jb E.o`.
        (nops, "cmp ecx, 1; ja N0; table ecx C-8"),
        (
            nops,
            "cmp ecx, 4; ja N0; jmp E.a; E.o: ret; E.a: cmp ecx, 3; db 72 f7; table ecx C-8",
        ),
    ] {
        let program = parted(
            between,
            &format!("align; {RAISE}: ret; align; C0: dd D D; C: dd M; dd D D; align; E: {e}"),
        );
        check(&program, CLOSED);
    }
}

/// The bytes after the number of `mov al` are the ones of a `ret`, inside of the first instruction of
/// the part, so who gets there does not go on into it.
#[test]
fn who_leaves_from_inside_of_a_part_does_not_run_into_it() {
    for (number, state) in [("c3", CLOSED), ("90", JUMPED)] {
        let program = parted("M: nop 199; db b0", "align; E: jmp M");
        let first = format!("P: db b8 {number} 90 90 90");
        check(&program.replace("P: nop 4", &first), state);
    }
}

/// The jump by a table comes after a `ret` of its function, so reading this one does not get to it,
/// and any cell of its row counts.
#[test]
fn a_table_that_no_reading_gets_to_counts_by_its_row() {
    let more = "align; C0: dd D D; C: dd M; dd D
         align; Z: ret; int3 1; V: table ecx C-8; align; E: jmp V";
    check(&parted("M: nop 200", more), POINTED);
}

/// Each path to a jump is read by what it knows, also when it gets to code that another one was in.
/// `D` is a cell with no code of the part, and the one of `M` is read only by the bounds of a path.
#[test]
fn a_jump_by_a_table_is_read_by_what_each_path_knows() {
    // and ecx, 1 and mov ecx, 4; jb, jbe, jl, jle, jg and jge are by the distance that follows.
    let (few, four) = ("db 83 e1 01", "db b9 04 00 00 00");
    let two = |first: &str, second: &str| {
        format!("db 85 d2; jz E.b; {first}; jmp E.j; E.b: {second}; E.j: table ecx K")
    };
    let within = |bounds: &str| format!("E: {bounds}; table ecx K; E.o: ret");
    for (cells, code, state) in [
        // The table ends at the null dword, unless a path says how long it is.
        ("dd D D; nop 8; dd M", two(few, few), CLOSED),
        ("dd D D; nop 8; dd M", two(few, four), POINTED),
        ("dd D D; nop 8; dd M", two(four, few), POINTED),
        ("dd D D; nop 8; dd M", two(few, "db 83 e1 07"), POINTED),
        // All of them in a row, which only a jump that no path tells about would have.
        ("dd D D D D M", two(few, few), CLOSED),
        ("dd D D D D M", two(few, "db 31 c9"), POINTED),
    ] {
        let more = format!("align; K: {cells}; align; E: {code}");
        check(&parted("M: nop 200", &more), state);
    }
    // The branch that is taken bounds the index too.
    for (number, state) in [(3, CLOSED), (4, POINTED)] {
        let code = within(&format!("cmp ecx, {number}; db 76 01; ret"));
        let more = format!("align; K: dd D D; nop 8; dd M; align; {code}");
        check(&parted("M: nop 200", &more), state);
    }
    // By signed numbers, from -1 on, with the base one cell past the first one.
    for (number, state) in [(2, CLOSED), (3, POINTED)] {
        let low = "cmp ecx, 4294967295; db 7d 01; ret";
        let high = format!("cmp ecx, {number}; db 7e 01; ret");
        let code = within(&format!("{low}; {high}")).replace("K;", "K+4;");
        let more = format!("align; K: dd D D; nop 8; dd M; align; {code}");
        check(&parted("M: nop 200", &more), state);
    }
    // By signed numbers with no lowest one, which still reads the cells from zero on, and a cell of
    // the row counts unless something says the lowest.
    let (low, short) = ("cmp ecx, 0; db 7d 01; ret; ", "dd D D; nop 8; dd M");
    for (cells, low, number, state) in [
        (short, "", 3, CLOSED),
        (short, "", 4, POINTED),
        ("dd D D D D M", low, 1, CLOSED),
        ("dd D D D D M", "", 1, POINTED),
    ] {
        let code = within(&format!("{low}cmp ecx, {number}; db 7e 01; ret"));
        let more = format!("align; K: {cells}; align; {code}");
        check(&parted("M: nop 200", &more), state);
    }
    // lea eax, [ecx+1]; cmp eax, 4, which bounds ecx from -1 on.
    for (number, state) in [(3, CLOSED), (4, POINTED)] {
        let code = within(&format!("db 8d 41 01; cmp eax, {number}; ja N0"));
        let more = format!(
            "align; K: dd D D; nop 8; dd M; align; {}",
            code.replace("K;", "K+4;")
        );
        check(&parted("M: nop 200", &more), state);
    }
    // mov eax, ecx or xor eax, eax by either path, and cmp eax, 1, which bounds ecx by the first.
    let (copy, other) = ("db 8b c1", "db 31 c0");
    for (first, second, state) in [
        (copy, copy, CLOSED),
        (copy, other, POINTED),
        (other, copy, POINTED),
    ] {
        let code = two(first, second).replace("E.j:", "E.j: cmp eax, 1; ja N0;");
        let more = format!("align; K: dd D D D D M; align; E: {code}");
        check(&parted("M: nop 200", &more), state);
    }
    // mov eax, D or M and jmp eax, by either path.
    for (first, second, state) in [("D", "D", CLOSED), ("D", "M", POINTED), ("M", "D", POINTED)] {
        let more = format!(
            "align; E: db b8; dd {first}; db 85 d2; jz E.j; db b8; dd {second}; E.j: db ff e0"
        );
        check(&parted("M: nop 200", &more), state);
    }
}

/// Each branch bounds the index by its number or by the one next to it, when it is taken and when it
/// is not.
#[test]
fn each_branch_bounds_the_index_of_a_table() {
    // The branch and the highest index, or the lowest one, that each way leaves when 4 is compared.
    let high = [
        (0x76, 0x77, 4),
        (0x72, 0x73, 3),
        (0x7e, 0x7f, 4),
        (0x7c, 0x7d, 3),
    ];
    let low = [
        (0x73, 0x72, 4),
        (0x77, 0x76, 5),
        (0x7d, 0x7c, 4),
        (0x7f, 0x7e, 5),
    ];
    let check_at = |first: &str, branch: u8, is_taken: bool, cell: u32, state| {
        // To the table over a ret, or to the ret over a jmp to the table.
        let skip = match is_taken {
            true => format!("db {branch:02x} 01; ret"),
            false => format!("db {branch:02x} 02 eb 01; ret"),
        };
        let more = format!(
            "align; K: nop {}; dd M; nop {}; align; E: {first}; cmp ecx, 4; {skip}; table ecx K",
            4 * cell,
            4 * (8 - cell)
        );
        check(&parted("M: nop 200", &more), state);
    };
    for (ways, is_high) in [(high, true), (low, false)] {
        for (taken, not_taken, limit) in ways {
            let out = if is_high { limit + 1 } else { limit - 1 };
            for (cell, state) in [(limit, POINTED), (out, CLOSED)] {
                // and ecx, 7
                check_at("db 83 e1 07", taken, true, cell, state);
                check_at("db 83 e1 07", not_taken, false, cell, state);
            }
        }
    }
}

/// What a call may change bounds nothing after it, and neither does a copy of it.
#[test]
fn a_call_forgets_the_bounds_of_what_it_may_change() {
    // and ecx, 1, and mov ebx, ecx; and ebx, 1, whose register the call keeps
    for (bound, table, state) in [
        ("db 83 e1 01", "table ecx K", POINTED),
        ("db 8b d9 83 e3 01", "db ff 24 9d; dd K", CLOSED),
    ] {
        let more =
            format!("align; T: ret; align; K: dd D D D D M; align; E: {bound}; call T; {table}");
        check(&parted("M: nop 200", &more), state);
    }
}

/// A table has as many cells as its index may say up to a limit, and that there are more is told.
#[test]
fn a_bound_past_the_most_cells_is_told() {
    let long = limited(CfgResource::TableEntries);
    for (most, state) in [(65535, POINTED), (65536, long)] {
        let more =
            format!("align; K: dd D D; nop 8; dd M; align; E: cmp ecx, {most}; ja N0; table ecx K");
        check(&parted("M: nop 200", &more), state);
    }
}

/// Each path to the jump has an address of its own, and the first one is read last. When it is one
/// more than are kept, that is told.
#[test]
fn the_paths_to_a_jump_are_read_up_to_a_limit() {
    let program = |paths: usize, of: usize| {
        let arm = |at: usize| {
            let to = if at == of {
                "M".to_owned()
            } else {
                format!("A{at}")
            };
            format!(
                "cmp ecx, {at}; jz E.{at}; jmp E.n{at}; E.{at}: db b8; dd {to}; jmp E.j; E.n{at}: "
            )
        };
        let arms: String = (0..paths).map(arm).collect();
        let ends: String = (0..paths).map(|at| format!("A{at}: ret; ")).collect();
        let more = format!("align; {ends}; align; E: {arms} ret; E.j: db ff e0");
        parted("M: nop 200", &more)
    };
    check(&program(16, usize::MAX), CLOSED);
    check(&program(16, 0), POINTED);
    check(&program(16, 15), POINTED);
    check(&program(17, 0), limited(CfgResource::BoundSearch));
    check(&program(17, 16), POINTED);
}

/// Numbers that are no addresses, in a register or in the stack, do not make the paths to a place
/// different once nothing bounds an index there.
#[test]
fn numbers_of_many_paths_reach_no_limit() {
    // mov eax, number and push number
    for code in ["b8", "68"] {
        let arm = |at: usize| {
            format!(
                "db 85 d2; jz E.{at}; jmp E.n{at}; E.{at}: db {code} {at:02x} 00 00 00; jmp E.j; E.n{at}: "
            )
        };
        let arms: String = (0..40).map(arm).collect();
        let more = format!("align; K: dd D D; nop 8; dd M; align; E: {arms} ret; E.j: table ecx K");
        check(&parted("M: nop 200", &more), CLOSED);
    }
}

/// What a path pushed is given up after the ones of five others, and the `ret` may go to it.
#[test]
fn an_address_that_many_paths_push_may_be_gone_to() {
    for (push, state) in [
        ("db 68; dd M", POINTED),
        ("db ff 35; dd C", POINTED),
        ("db 68; dd D", CLOSED),
        ("db ff 35; dd C+4", CLOSED),
    ] {
        // Each path to `E.j` has another bound of ecx, and the first one, which is read last, pushes
        // what counts.
        let arm = |at: usize| {
            let pushed = if at == 0 { push } else { "db 68; dd D" };
            let bound = format!("db 83 e1 {:02x}", 64 >> at);
            format!(
                "db 85 d2; jz E.{at}; jmp E.n{at}; E.{at}: {bound}; {pushed}; jmp E.j; E.n{at}: "
            )
        };
        let arms: String = (0..6).map(arm).collect();
        let more = format!("align; C: dd M D; align; E: {arms} ret; E.j: ret");
        check(&parted("M: nop 200", &more), state);
    }
}

/// The code that a `ret` goes to is read, however many paths pushed another address. Each `ret` takes
/// its own address, and as much more as it says.
#[test]
fn the_code_that_a_return_goes_to_is_read() {
    // mov eax, M; jmp eax
    let ends = ["db b8; dd M; db ff e0", "cmp ecx, 2; ja N0; table ecx K"];
    for (paths, end) in [1, 4, 5, 6, 17]
        .map(|paths| ends.map(|end| (paths, end)))
        .concat()
    {
        let arm = |at: usize| {
            let to = if at == 0 {
                "E.c".to_owned()
            } else {
                format!("E.r{at}")
            };
            format!("db 85 d2; jz E.{at}; jmp E.n{at}; E.{at}: db 68; dd {to}; jmp E.j; E.n{at}: ")
        };
        let arms: String = (0..paths).map(arm).collect();
        let rets: String = (1..paths).map(|at| format!("E.r{at}: ret; ")).collect();
        for (end, state) in [(end, POINTED), ("ret", CLOSED)] {
            let more = format!(
                "align; K: dd D; nop 4; dd M; align; E: {arms} ret; E.j: ret; {rets} E.c: {end}"
            );
            check(&parted("M: nop 200", &more), state);
        }
    }
    // and ecx, 1, which says nothing of the code that the `ret` goes to after mov ecx, edx
    let arm = |at: usize| {
        format!(
            "db 85 d2; jz E.{at}; jmp E.n{at}; E.{at}: db 83 e1 01; db 68; dd E.r{at}; jmp E.j; E.n{at}: "
        )
    };
    let arms: String = (0..5).map(arm).collect();
    let rets: String = (1..5).map(|at| format!("E.r{at}: ret; ")).collect();
    for (end, state) in [("M", POINTED), ("D", CLOSED)] {
        let more = format!(
            "align; K: dd D D {end}; align; E: {arms} ret; E.j: db 8b ca; ret; {rets} E.r0: {}",
            ends[1]
        );
        check(&parted("M: nop 200", &more), state);
    }
    // push M; push E.a, and with one more dword between them that only the second one leaves there
    for (pushed, first, state) in [
        ("", "ret", POINTED),
        ("db 6a 01; ", "ret", CLOSED),
        ("", "db c2 02 00", CLOSED),
        ("db 6a 01; ", "db c2 04 00", POINTED),
        ("db 6a 01; db 6a 01; ", "db c2 08 00", POINTED),
        ("db 6a 01; ", "db c2 08 00", CLOSED),
    ] {
        let more = format!("align; E: db 68; dd M; {pushed}db 68; dd E.a; {first}; E.a: ret");
        check(&parted("M: nop 200", &more), state);
    }
}

/// The code that a `ret` may go to is read with nothing known besides what each path to it knows. An
/// index that is not bounded has no cell after the gap of the table, and a bounded one has.
#[test]
fn a_supposed_reading_does_not_stand_for_a_bounded_one() {
    // push E.t or a `ret` and pop eax; ret, and by another path and ecx, 6
    let arm = |at: usize| {
        let to = if at == 0 {
            "E.t".to_owned()
        } else {
            format!("E.r{at}")
        };
        format!("db 85 d2; jz E.{at}; jmp E.n{at}; E.{at}: db 68; dd {to}; jmp E.j; E.n{at}: ")
    };
    let arms: String = (0..5).map(arm).collect();
    let rets: String = (1..5).map(|at| format!("E.r{at}: ret; ")).collect();
    let pushed = |to: &str| {
        format!(
            "align; K: dd D; nop 4; dd D D; dd {to}; align; E: db 85 d2; jz E.b; {arms} ret; E.j: db 58; ret
             {rets} E.b: db 83 e1 06; jmp E.t; E.t: table ecx K"
        )
    };
    // A function with loops, where the address of the `jmp` itself is pushed.
    let drawn = |to: &str| {
        format!(
            "align; T: ret; align; nop 8; K: dd E.i16; nop 4; dd D; dd E.i5; dd {to}; nop 12; align
             E: cmp ecx, 4; db 73 05; jmp E.i14; E.i1: db 83 e1 06; E.i2: table ecx K; db 58
             E.i4: cmp eax, 3; db 76 05; jmp E.i9; E.i5: db 68; dd E.i4
             E.i6: cmp ecx, 4; db 73 05; jmp E.i16; db 58; db 83 e9 00; E.i9: db 8d 49 ff
             db 8b 04 8d; dd K; db 85 d2; jz E.i6; cmp ecx, 5; db 7d 05; jmp E.i4; db 83 e1 06
             E.i14: db 8d 49 02; table ecx K; E.i16: db 68; dd E.i2; table ecx K; ret"
        )
    };
    for (to, state) in [("M", POINTED), ("D", CLOSED)] {
        check(&parted("M: nop 200", &pushed(to)), state);
        check(&parted("M: nop 200", &drawn(to)), state);
    }
}

/// From the fifth path with other bounds on, nothing bounds the index, and the row of the table counts.
#[test]
fn the_bounds_of_many_paths_are_given_up() {
    for (paths, state) in [(4, CLOSED), (5, POINTED)] {
        // and ecx, `most`, with less in each path that is read before
        let arm = |at: usize| {
            let most = 7 - at;
            format!(
                "db 85 d2; jz E.{at}; jmp E.n{at}; E.{at}: db 83 e1 {most:02x}; jmp E.j; E.n{at}: "
            )
        };
        let arms: String = (0..paths).map(arm).collect();
        let more =
            format!("align; K: dd D D D D D D D D M; align; E: {arms} ret; E.j: table ecx K");
        check(&parted("M: nop 200", &more), state);
    }
}

/// The row of a table counts when a path to its jump does not say the lowest index, and when the
/// reading of the function was cut at another jump.
#[test]
fn a_jump_that_some_path_does_not_tell_goes_to_its_row() {
    // and ecx, 1 by one path, and cmp ecx, 1; jle by the other one, with or without the lowest
    for (low, state) in [("", POINTED), ("cmp ecx, 0; db 7d 01; ret; ", CLOSED)] {
        let more = format!(
            "align; K: dd D D D D M; align
             E: db 85 d2; jz E.b; db 83 e1 01; jmp E.j
             E.b: {low}cmp ecx, 1; db 7e 01; ret; E.j: table ecx K"
        );
        check(&parted("M: nop 200", &more), state);
    }
    // A table with no address in the first 16 cells, and one that starts with it.
    for (before, state) in [("nop 64", POINTED), ("dd D", CLOSED)] {
        let more = format!(
            "align; Z: {before}; dd D; nop 4; align; K: dd D D D D M; align
             E: db 85 d2; jz E.b; table ecx Z; E.b: db 83 e1 01; table ecx K"
        );
        check(&parted("M: nop 200", &more), state);
    }
}

/// Without bounds the cells of a table end at the first dword that is no address. When the first one
/// is none, 16 are read, and that there are more is told.
#[test]
fn a_table_without_bounds_ends_with_its_row() {
    for (cells, state) in [
        ("dd D D D M", POINTED),
        ("dd D D; nop 4; dd M", CLOSED),
        ("nop 60; dd M", POINTED),
        ("nop 64; dd M", limited(CfgResource::TableEntries)),
    ] {
        let more = format!("align; K: {cells}; align; E: table ecx K");
        check(&parted("M: nop 200", &more), state);
    }
}

/// `xor eax, eax; push ebp; push H; push fs:[eax]; mov fs:[eax], esp`, where the code past the jump
/// at `H` has the address, and the same without the frame.
#[test]
fn the_code_of_an_exception_frame_is_of_its_function() {
    for (links, state) in [
        ("64 ff 30 64 89 20", POINTED),
        ("90 90 90 90 90 90", CLOSED),
    ] {
        let more = format!(
            "align; T: ret; align; C: dd M; align
             E: db 31 c0 55 68; dd H; db {links}; ret; H: jmp T; db a1; dd C; db ff e0"
        );
        check(&parted("M: nop 200", &more), state);
    }
}

/// The base of a table that is an unbroken row of addresses is found however far the cell is.
#[test]
fn a_cell_far_in_the_row_of_a_table_counts_when_the_bounds_reach_it() {
    for (most, state) in [(1100, POINTED), (1099, CLOSED)] {
        let more =
            format!("align; K: dd 1100 D; dd M; align; E: cmp ecx, {most}; ja N0; table ecx K");
        check(&parted("M: nop 200", &more), state);
    }
}

/// The base of a table is looked for up to 4,096 bytes before the cell.
#[test]
fn the_base_of_a_table_is_looked_for_up_to_a_limit() {
    for (cell, state) in [(1024, POINTED), (1025, CLOSED)] {
        let more = format!(
            "align; B: nop 4100; align; C: dd M; align
             E: cmp ecx, {cell}; ja N0; cmp ecx, {cell}; db 0f 82 00 00 00 00
             table ecx C-{}",
            4 * cell
        );
        check(&parted("M: nop 200", &more), state);
    }
}

/// The work of a list, and its state when one search may take `flow_work`.
fn within(data: &[u8], callees: &[u32], flow_work: Option<u64>) -> (Vec<CallerState>, u64) {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut limits = CfgLimits::for_budget(&budget, data.len() as u64);
    limits.flow_work = flow_work.unwrap_or(limits.flow_work);
    let mut analysis = Analysis::with_session_limits(&view, &mut budget, limits);
    let states = callees.iter().map(|&at| {
        let set = analysis.callers(Va(u64::from(at))).unwrap();
        set.state()
    });
    let states = states.collect();
    (states, analysis.budget().used().work)
}

/// The search ends at the last unit that it may take, and one less is a limit that is told.
#[test]
fn a_search_from_a_part_tells_its_limit_to_the_unit() {
    let (data, labels) = file(&parted("M: nop 3000", "align; E: jmp M"));
    let ask = |work: u64| within(&data, &[labels["X"]], Some(work)).0[0];
    // The flows themselves take less than this.
    let (mut less, mut enough) = (20_000, 4_000_000);
    assert_eq!(
        (ask(less), ask(enough)),
        (limited(CfgResource::FlowWork), JUMPED)
    );
    while enough - less > 1 {
        let middle = less.midpoint(enough);
        match ask(middle) {
            JUMPED => enough = middle,
            state => {
                assert_eq!(state, limited(CfgResource::FlowWork), "{middle}");
                less = middle;
            }
        }
    }
    assert!(enough > 100_000, "{enough}");
}

/// No limit leaves the list closed over a branch that the second search finds.
#[test]
fn a_search_from_a_branch_tells_its_limit() {
    let (data, labels) = file(&format!(
        "{F}; align; T: ret; align; E: call R2; ret; {APART}; R2: {} call T; {ENTERS}",
        OPEN.replace("E.o", "R2.o")
    ));
    let mut seen = [0; 2];
    for work in (1_000..40_000).step_by(97) {
        let state = within(&data, &[labels["X"]], Some(work)).0[0];
        let is_found = state == JUMPED;
        assert!(
            is_found || state == limited(CfgResource::FlowWork),
            "{work} {state:?}"
        );
        seen[usize::from(is_found)] += 1;
    }
    assert!(seen[0] > 0 && seen[1] > 0, "{seen:?}");
}

/// Twice as many bytes before a part, or as many functions with the address, take about twice the
/// work.
#[test]
fn the_work_of_a_search_from_a_part_grows_as_what_it_reads() {
    let far = |count: u32| parted(&format!("M: nop {count}"), "align; E: ret");
    let many = |count: u32| {
        let one = "db a1; dd C; ret; align;";
        let readers = one.repeat(count as usize / 20);
        parted(
            "M: nop 200",
            &format!("align; C: dd M; align; E: ret; align; {readers}"),
        )
    };
    for (name, program) in [
        ("bytes", &far as &dyn Fn(u32) -> String),
        ("readers", &many),
    ] {
        let [first, second, third] = [2_000, 4_000, 8_000].map(|count| {
            let (data, labels) = file(&program(count));
            let (states, work) = within(&data, &[labels["X"]], None);
            assert_eq!(states, [CLOSED], "{name}");
            work
        });
        let (once, twice) = (second - first, third - second);
        assert!(2 * twice <= 5 * once, "{name}: {first} {second} {third}");
    }
}

/// What reading a function took is not of the limit of the search that needed it first, so no
/// limit makes one list depend on the other.
#[test]
fn a_function_that_was_read_for_a_list_changes_no_limit_of_another() {
    let more = "align; F2: call L; jmp P2; M2: nop 150; P2: nop 4; call X2; ret; align; X2: ret
         align; C: dd M; C2: dd M2; align; E: blocks 200; cmp ecx, 1; ja N0; table ecx C";
    let (data, labels) = file(&parted("M: nop 150", more));
    let both = [labels["X"], labels["X2"]];
    let mut seen = [0; 2];
    for work in (4_000..60_000).step_by(1_301) {
        let alone = both.map(|callee| within(&data, &[callee], Some(work)).0[0]);
        assert_eq!(within(&data, &both, Some(work)).0, alone, "{work}");
        let turned = within(&data, &[both[1], both[0]], Some(work)).0;
        assert_eq!(turned, [alone[1], alone[0]], "{work}");
        seen[usize::from(alone[0] == POINTED)] += 1;
    }
    assert!(seen[0] > 0 && seen[1] > 0, "{seen:?}");
}
