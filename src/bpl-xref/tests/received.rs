#![forbid(unsafe_code)]
//! What a function receives, by what its callers pass, over generated
//! images. The names are synthetic.

use bpl_xref::analysis::Analysis;
use bpl_xref::callers::{CLOSED, OpenCause, Param, Received, ReceivedState};
use bpl_xref::dataflow::{EAX, HypothesisSet};
use bpl_xref::program::ProgramSet;
use bpl_xref::values::{Location, Point, SymbolKind, Value, ValueQuery};
use bpl_xref::{Budget, Limits, PeView, Va};

#[path = "support/locate_images.rs"]
mod locate_images;
use locate_images::*;

const F: u32 = 0x1200;
const G: u32 = 0x1100;
const H: u32 = 0x1140;
const K: u32 = 0x1180;

fn va(rva: u32) -> Va {
    Va(BASE + u64::from(rva))
}

/// The instruction `opcode rel32` at `site` to `target`.
fn branch(opcode: &[u8], site: u32, target: u32) -> Vec<u8> {
    let end = site + opcode.len() as u32 + 4;
    let mut bytes = opcode.to_vec();
    bytes.extend_from_slice(&target.wrapping_sub(end).to_le_bytes());
    bytes
}

fn call(site: u32, target: u32) -> Vec<u8> {
    branch(&[0xe8], site, target)
}

fn put(pe: &mut Pe, at: u32, parts: &[&[u8]]) -> u32 {
    let mut rva = at;
    for part in parts {
        pe.code(rva, part);
        rva += part.len() as u32;
    }
    rva
}

/// `mov eax, value; call target; ret` at `at`, exported.
fn passes(pe: &mut Pe, at: u32, value: u32, target: u32) {
    let mut load = vec![0xb8];
    load.extend_from_slice(&value.to_le_bytes());
    put(pe, at, &[&load, &call(at + 5, target), &[0xc3]]);
    pe.export(&format!("@Unit@At{at:x}$qqrv"), at);
}

/// An image where a relocation names no function and F is `mov ecx, eax;
/// ret`.
fn image() -> Pe {
    let mut pe = Pe::new();
    pe.relocations.push(0x4010);
    pe.data[0x10..0x14].copy_from_slice(&(BASE as u32 + 0x4020).to_le_bytes());
    pe.code(F, &[0x89, 0xc1, 0xc3]);
    pe
}

/// Four functions right before F, so that the flows before them are no
/// neighbours of F.
fn fence(pe: &mut Pe) {
    for at in [0x11c0, 0x11d0, 0x11e0, 0x11f0] {
        pe.code(at, &[0xc3])
            .export(&format!("@Unit@B{at:x}$qqrv"), at);
    }
}

fn ask_under(data: &[u8], limits: Limits, param: Param) -> Received {
    let mut budget = Budget::new(limits);
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    analysis.received(va(F), param).unwrap()
}

fn ask(pe: &Pe, param: Param) -> Received {
    let found = ask_under(&pe.build(), Limits::default(), param);
    let every = found.every(HypothesisSet::ALL, CLOSED);
    assert_eq!(every.is_some(), found.state() == ReceivedState::Every);
    assert!(found.every(HypothesisSet::ALL, ProgramSet::EMPTY).is_none());
    found
}

/// The caller of each part and its value.
fn values(found: &Received) -> Vec<(u32, Value)> {
    let part = |part: &bpl_xref::callers::Part| {
        let caller = (part.caller.0 - BASE) as u32;
        (caller, *part.answer.assert().unwrap())
    };
    found.known().iter().map(part).collect()
}

#[test]
fn a_function_receives_what_each_caller_passes() {
    let mut pe = image();
    passes(&mut pe, G, 5, F);
    passes(&mut pe, H, 7, F);
    let found = ask(&pe, Param::Eax);
    assert_eq!(found.state(), ReceivedState::Every);
    assert_eq!(values(&found), [(G, Value::Const(5)), (H, Value::Const(7))]);
    let part = found.known()[0];
    assert_eq!((part.callee, part.site), (va(F), va(G + 5)));
    // EDX is what the callers received, and they are exported.
    let found = ask(&pe, Param::Edx);
    let (parts, passed) = found.every(HypothesisSet::EMPTY, CLOSED).unwrap();
    assert!(parts.is_empty());
    let passed: Vec<_> = passed
        .iter()
        .map(|one| (one.function, one.param, one.cause))
        .collect();
    let exported = |at| (va(at), Param::Edx, OpenCause::Exported);
    assert_eq!(passed, [exported(G), exported(H)]);
}

/// A caller that calls a routine that returns with an exception frame that it links has no
/// value, so a closed list does not give what the function receives with it.
#[test]
fn a_caller_refused_for_a_linked_frame_gives_no_part() {
    const LINKER: u32 = 0x11b0;
    // mov fs:[0], esp; ret, or ret alone
    let linker: &[u8] = &[0x64, 0x89, 0x25, 0, 0, 0, 0, 0xc3];
    for links in [false, true] {
        let mut pe = image();
        pe.code(LINKER, if links { linker } else { &[0xc3] });
        // without them the flow of a linking LINKER, which is not exact, leaves the list of F open
        fence(&mut pe);
        passes(&mut pe, G, 5, F);
        // call LINKER; mov eax, 7; call F; ret
        let seven = [0xb8, 7, 0, 0, 0];
        put(
            &mut pe,
            H,
            &[&call(H, LINKER), &seven, &call(H + 10, F), &[0xc3]],
        );
        pe.export("@Unit@H$qqrv", H);
        let found = ask(&pe, Param::Eax);
        if links {
            assert_eq!(found.state(), ReceivedState::Unnamed { site: va(H + 10) });
        } else {
            assert_eq!(found.state(), ReceivedState::Every);
            assert_eq!(values(&found), [(G, Value::Const(5)), (H, Value::Const(7))]);
        }
    }
}

/// What the known callers of an open list pass is told, and never as
/// everything.
#[test]
fn an_open_list_gives_some_of_the_values() {
    let mut pe = image();
    passes(&mut pe, G, 5, F);
    pe.code(0x1500, &call(0x1500, F));
    let found = ask(&pe, Param::Eax);
    assert_eq!(
        found.state(),
        ReceivedState::Open(OpenCause::SiteUnverified)
    );
    assert_eq!(values(&found), [(G, Value::Const(5))]);
    let mut pe = image();
    passes(&mut pe, G, 5, F);
    pe.export("@Unit@F$qqrv", F);
    let found = ask(&pe, Param::Eax);
    assert_eq!(found.state(), ReceivedState::Open(OpenCause::Exported));
    assert!(found.known().is_empty());
}

/// H has a known caller and may have others, so its callers are not asked.
#[test]
fn a_caller_with_an_open_list_is_named_without_its_callers() {
    let mut pe = image();
    passes(&mut pe, G, 5, H);
    pe.code(0x1500, &call(0x1500, H));
    put(&mut pe, H, &[&call(H, F), &[0xc3]]);
    let found = ask(&pe, Param::Eax);
    let (parts, passed) = found.every(HypothesisSet::EMPTY, CLOSED).unwrap();
    assert!(parts.is_empty(), "{parts:?}");
    let passed: Vec<_> = passed.iter().map(|one| (one.function, one.cause)).collect();
    assert_eq!(passed, [(va(H), OpenCause::SiteUnverified)]);
}

/// G passes 5 to H, which hands it on to F, in a register or another one.
#[test]
fn a_caller_that_hands_on_is_asked_what_it_received() {
    for (before, param) in [(&[][..], Param::Eax), (&[0x89, 0xc2], Param::Edx)] {
        let mut pe = image();
        passes(&mut pe, G, 5, H);
        let at = put(&mut pe, H, &[before]);
        put(&mut pe, at, &[&call(at, F), &[0xc3]]);
        let found = ask(&pe, param);
        assert_eq!(found.state(), ReceivedState::Every);
        assert_eq!(values(&found), [(G, Value::Const(5))]);
        let part = found.known()[0];
        assert_eq!((part.callee, part.param), (va(H), Param::Eax));
    }
}

/// Each branch and each register of a caller is asked for by itself.
#[test]
fn every_branch_and_register_of_a_caller_counts() {
    let mut pe = image();
    let mov = |register: u8, value: u8| [0xb8 + register, value, 0, 0, 0];
    put(
        &mut pe,
        G,
        &[
            &mov(0, 5),
            &call(G + 5, F),
            &mov(0, 7),
            &call(G + 15, F),
            &[0xc3],
        ],
    );
    pe.export("@Unit@G$qqrv", G);
    let found = ask(&pe, Param::Eax);
    assert_eq!(found.state(), ReceivedState::Every);
    assert_eq!(values(&found), [(G, Value::Const(5)), (G, Value::Const(7))]);

    let of_h = |code: &[u8]| {
        let mut pe = image();
        let site = put(&mut pe, H, &[code]);
        pe.code(site, &[&call(site, F)[..], &[0xc3]].concat());
        put(
            &mut pe,
            G,
            &[
                &mov(0, 5),
                &mov(1, 8),
                &mov(2, 9),
                &call(G + 15, H),
                &[0xc3],
            ],
        );
        pe.export("@Unit@G$qqrv", G);
        let found = ask(&pe, Param::Eax);
        assert_eq!(found.state(), ReceivedState::Every);
        let of_h = found.known().iter().filter(|part| part.callee == va(H));
        let mut parts: Vec<_> = of_h
            .map(|part| (part.param, *part.answer.assert().unwrap()))
            .collect();
        parts.sort_by_key(|part| part.0);
        parts
    };
    let (eax, ecx, edx) = (
        (Param::Eax, Value::Const(5)),
        (Param::Ecx, Value::Const(8)),
        (Param::Edx, Value::Const(9)),
    );
    // `test edx, edx; je +2; mov eax, ecx`.
    let mut both = vec![eax, ecx];
    both.sort_by_key(|part| part.0);
    assert_eq!(of_h(&[0x85, 0xd2, 0x74, 2, 0x89, 0xc8]), both);
    // `push edx; call F; pop eax`, with F called again after it.
    let twice = [&[0x52][..], &call(H + 1, F), &[0x58]].concat();
    let mut both = vec![eax, edx];
    both.sort_by_key(|part| part.0);
    assert_eq!(of_h(&twice), both);
}

/// A set where only one side is what the caller received is a part, and the
/// caller is asked for that side.
#[test]
fn a_set_with_the_entry_of_the_caller_is_followed_too() {
    let mut pe = image();
    passes(&mut pe, G, 5, H);
    // `test edx, edx; je +5; mov eax, 9; call F; ret`
    put(&mut pe, H, &[&[0x85, 0xd2, 0x74, 5, 0xb8, 9, 0, 0, 0]]);
    put(&mut pe, H + 9, &[&call(H + 9, F), &[0xc3]]);
    let found = ask(&pe, Param::Eax);
    assert_eq!(found.state(), ReceivedState::Every);
    let values = values(&found);
    assert!(matches!(values[0], (H, Value::Set(_))), "{values:?}");
    assert_eq!(values[1..], [(G, Value::Const(5))]);
}

/// `test eax, eax; je +N; [dec eax;] call F; ret`.
#[test]
fn recursion_adds_nothing_unless_it_changes_the_value() {
    let mut pe = image();
    passes(&mut pe, G, 5, F);
    put(
        &mut pe,
        F,
        &[&[0x85, 0xc0, 0x74, 5], &call(F + 4, F), &[0xc3]],
    );
    let found = ask(&pe, Param::Eax);
    assert_eq!(found.state(), ReceivedState::Every);
    assert_eq!(values(&found), [(G, Value::Const(5))]);

    let mut pe = image();
    passes(&mut pe, G, 5, F);
    put(
        &mut pe,
        F,
        &[&[0x85, 0xc0, 0x74, 6, 0x48], &call(F + 5, F), &[0xc3]],
    );
    let site = va(F + 5);
    assert_eq!(
        ask(&pe, Param::Eax).state(),
        ReceivedState::Unnamed { site }
    );
}

/// F and another function only call each other, so nothing enters them.
#[test]
fn a_cycle_without_an_outside_caller_receives_nothing() {
    let mut pe = image();
    put(&mut pe, F, &[&call(F, 0x1240), &[0xc3]]);
    put(&mut pe, 0x1240, &[&call(0x1240, F), &[0xc3]]);
    let found = ask(&pe, Param::Eax);
    assert_eq!(found.state(), ReceivedState::Nothing);
    assert!(found.known().is_empty());
}

/// A value that has no name ends the answer.
#[test]
fn a_value_without_a_name_ends_the_answer() {
    let mut pe = image();
    passes(&mut pe, G, 5, F);
    pe.export("@Unit@H$qqrv", H);
    // `add eax, edx` and `and al, -2`, which leaves one bit known.
    for code in [[0x01, 0xd0], [0x24, 0xfe]] {
        put(&mut pe, H, &[&code, &call(H + 2, F), &[0xc3]]);
        let site = va(H + 2);
        let found = ask(&pe, Param::Eax);
        assert_eq!(found.state(), ReceivedState::Unnamed { site });
        // What the caller before it passes is still one of the values.
        assert_eq!(values(&found), [(G, Value::Const(5))]);
    }
}

/// `test edx, edx; je +1; int3; mov eax, 5; call F; ret`. The flow is exact
/// and holds the call, and what goes on after a trap is not modeled.
#[test]
fn a_caller_whose_flow_states_no_facts_ends_the_answer() {
    let mut pe = image();
    fence(&mut pe);
    let site = put(
        &mut pe,
        H,
        &[&[0x85, 0xd2, 0x74, 1, 0xcc, 0xb8, 5, 0, 0, 0]],
    );
    put(&mut pe, site, &[&call(site, F), &[0xc3]]);
    pe.export("@Unit@H$qqrv", H);
    let site = va(site);
    let found = ask(&pe, Param::Eax);
    assert_eq!(found.state(), ReceivedState::Unnamed { site });
}

/// A load is a value with a name, whatever is there.
#[test]
fn a_load_is_a_part() {
    let mut pe = image();
    // `mov eax, [edx]; call F; ret`
    put(&mut pe, H, &[&[0x8b, 0x02], &call(H + 2, F), &[0xc3]]);
    pe.export("@Unit@H$qqrv", H);
    let found = ask(&pe, Param::Eax);
    assert_eq!(found.state(), ReceivedState::Every);
    assert_eq!(values(&found), [(H, Value::LoadOf { site: va(H) })]);
}

/// `loop` takes one from ECX as it jumps, and leaves the others.
#[test]
fn the_register_that_a_loop_changes_has_no_name() {
    let mut pe = image();
    // A call makes F a start.
    passes(&mut pe, G, 1, F);
    fence(&mut pe);
    // `mov ecx, 3; mov eax, 5; loop F; ret`
    let loops = |pe: &mut Pe, opcode: u8| {
        let end = put(pe, K, &[&[0xb9, 3, 0, 0, 0, 0xb8, 5, 0, 0, 0]]);
        put(pe, end, &[&[opcode, (F - (end + 2)) as u8, 0xc3]]);
        pe.export("@Unit@K$qqrv", K);
        end
    };
    let site = loops(&mut pe, 0xe2);
    let site = va(site);
    assert_eq!(
        ask(&pe, Param::Ecx).state(),
        ReceivedState::Unnamed { site }
    );
    assert!(ask(&pe, Param::Ecx).known().is_empty());
    let both = [(G, Value::Const(1)), (K, Value::Const(5))];
    assert_eq!(values(&ask(&pe, Param::Eax)), both);
    // `jecxz` changes nothing.
    loops(&mut pe, 0xe3);
    assert_eq!(values(&ask(&pe, Param::Ecx)), [(K, Value::Const(3))]);
}

/// The answer rests on what kept the register in a caller that only hands it
/// on, which is in no part.
#[test]
fn the_hypotheses_of_a_caller_that_hands_on_count() {
    let mut pe = image();
    let kept = |pe: &mut Pe, across: bool| {
        passes(pe, G, 5, H);
        // `push ebx; mov ebx, eax; [call [mem];] mov eax, ebx; call F; pop
        // ebx; ret`
        let mut at = put(pe, H, &[&[0x53, 0x89, 0xc3]]);
        if across {
            at = put(pe, at, &[&[0xff, 0x15, 0x20, 0x40, 0x40, 0]]);
        }
        at = put(pe, at, &[&[0x89, 0xd8]]);
        put(pe, at, &[&call(at, F), &[0x5b, 0xc3]]);
    };
    kept(&mut pe, false);
    let found = ask(&pe, Param::Eax);
    assert_eq!(values(&found), [(G, Value::Const(5))]);
    assert_eq!(found.values(), HypothesisSet::EMPTY);
    assert!(found.every(HypothesisSet::EMPTY, CLOSED).is_some());
    let mut pe = image();
    kept(&mut pe, true);
    let found = ask(&pe, Param::Eax);
    assert_eq!(found.state(), ReceivedState::Every);
    assert_eq!(values(&found), [(G, Value::Const(5))]);
    assert_ne!(found.values(), HypothesisSet::EMPTY);
    assert_ne!(found.reach(), HypothesisSet::EMPTY);
    assert!(found.every(HypothesisSet::EMPTY, CLOSED).is_none());
    assert!(found.every(found.values(), CLOSED).is_some());
}

/// `mov eax, F - 4; add eax, 4; call eax` enters F with its own address,
/// and no scan sees it. That is why a closed list always supposes something.
#[test]
fn a_computed_address_escapes_the_scan() {
    let mut pe = image();
    passes(&mut pe, G, 5, F);
    let mut load = vec![0xb8];
    load.extend_from_slice(&(BASE as u32 + F - 4).to_le_bytes());
    put(&mut pe, H, &[&load, &[0x83, 0xc0, 4, 0xff, 0xd0, 0xc3]]);
    pe.relocations.push(H + 1);
    pe.export("@Unit@H$qqrv", H);
    assert_eq!(values(&ask(&pe, Param::Eax)), [(G, Value::Const(5))]);
    let data = pe.build();
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let query = ValueQuery {
        function: va(H),
        point: Point::Before(va(H + 8)),
        location: Location::Reg(EAX),
    };
    let found = analysis.values(&[query]).unwrap().answers[0];
    assert!(matches!(
        found.assert(),
        Some(Value::Symbol(symbol)) if symbol.va == va(F) && symbol.kind == SymbolKind::Code
    ));
}

/// H jumps into the middle of G, past the instruction that sets EAX, from
/// after it and from before it.
#[test]
fn a_caller_entered_in_its_middle_does_not_answer_alone() {
    for (caller, other) in [(G, H), (H, G)] {
        let mut pe = image();
        // No export, but a call makes it a start.
        put(
            &mut pe,
            caller,
            &[&[0xb8, 5, 0, 0, 0], &call(caller + 5, F), &[0xc3]],
        );
        passes(&mut pe, K, 1, caller);
        let jump = branch(&[0xe9], other + 5, caller + 5);
        put(&mut pe, other, &[&[0xb8, 7, 0, 0, 0], &jump]);
        pe.export("@Unit@Other$qqrv", other);
        let found = ask(&pe, Param::Eax);
        let values = values(&found);
        let both = values.contains(&(other, Value::Const(7)));
        assert!(found.state() != ReceivedState::Every || both, "{found:?}");
        // The flow of a jump backwards has the call only when it reaches it.
        assert_eq!(both, other < caller, "{found:?}");
    }
}

/// Whatever quota ends the search, the answer is the whole one or a refusal.
#[test]
fn a_quota_never_gives_everything_with_a_part_missing() {
    let mut pe = image();
    passes(&mut pe, G, 5, H);
    put(&mut pe, H, &[&call(H, F), &[0xc3]]);
    passes(&mut pe, K, 7, F);
    let data = pe.build();
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let before = budget.used();
    let mut analysis = Analysis::new(&view, &mut budget);
    let whole = analysis.received(va(F), Param::Eax).unwrap();
    let after = analysis.budget().used();
    let whole = (whole.state(), values(&whole));
    assert_eq!(whole.1, [(K, Value::Const(7)), (G, Value::Const(5))]);
    let mut refused = 0;
    let mut check = |limits| {
        let found = ask_under(&data, limits, Param::Eax);
        if (found.state(), values(&found)) != whole {
            assert!(
                matches!(found.state(), ReceivedState::Refused(_)),
                "{found:?}"
            );
            assert!(found.every(HypothesisSet::ALL, CLOSED).is_none());
            refused += 1;
        }
    };
    for work in (before.work..after.work).step_by(211) {
        check(Limits {
            work,
            ..Limits::default()
        });
    }
    for memory_bytes in (before.memory_bytes..after.memory_bytes).step_by(509) {
        check(Limits {
            memory_bytes,
            ..Limits::default()
        });
    }
    assert!(refused > 100, "{refused}");
}

/// Each function is asked once for each register, however many callers hand
/// it on, so a ladder of them costs as its length.
#[test]
fn a_ladder_of_callers_is_climbed_once() {
    // Each step calls the next one twice, so the paths to F double.
    let spent = |steps: u32| {
        let mut pe = image();
        let at = |step: u32| 0x1300 + 0x10 * step;
        for step in 0..steps {
            let next = if step == 0 { F } else { at(step - 1) };
            // `push eax; call next; pop eax; call next; ret`
            put(
                &mut pe,
                at(step),
                &[
                    &[0x50],
                    &call(at(step) + 1, next),
                    &[0x58],
                    &call(at(step) + 7, next),
                    &[0xc3],
                ],
            );
        }
        passes(&mut pe, G, 5, at(steps - 1));
        let data = pe.build();
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        analysis.callers(va(G)).unwrap();
        let before = analysis.budget().used().work;
        let found = analysis.received(va(F), Param::Eax).unwrap();
        assert_eq!(found.state(), ReceivedState::Every);
        assert_eq!(values(&found), [(G, Value::Const(5))]);
        analysis.budget().used().work - before
    };
    let (short, long) = (spent(10), spent(40));
    assert!(long < 6 * short, "{short} {long}");
}

#[test]
fn the_registers_of_the_convention_are_the_parameters() {
    let regs = Param::ALL.map(Param::reg);
    assert_eq!(regs.map(Param::of), Param::ALL.map(Some));
    let others = (0..8).filter(|reg| Param::of(*reg).is_none()).count();
    assert_eq!(others, 5);
}

/// What a question costs, to the unit, so that nothing is read or kept without
/// its charge.
#[cfg(target_pointer_width = "64")]
#[test]
fn the_cost_of_what_a_function_receives() {
    let mut pe = image();
    passes(&mut pe, G, 5, H);
    // A set with what H received, and a caller that is exported.
    put(&mut pe, H, &[&[0x85, 0xd2, 0x74, 5, 0xb8, 9, 0, 0, 0]]);
    put(&mut pe, H + 9, &[&call(H + 9, F), &[0xc3]]);
    put(&mut pe, K, &[&call(K, F), &call(K + 5, F), &[0xc3]]);
    pe.export("@Unit@K$qqrv", K);
    // One caller with more branches than a lot has.
    let mut code = Vec::new();
    for n in 0..200u32 {
        code.push(0xb8);
        code.extend(n.to_le_bytes());
        code.extend(call(0x1400 + 10 * n + 5, F));
    }
    code.push(0xc3);
    pe.code(0x1400, &code);
    pe.export("@Unit@Many$qqrv", 0x1400);
    let data = pe.build();
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    analysis.callers(va(F)).unwrap();
    let mut costs = Vec::new();
    for param in [Param::Eax, Param::Edx] {
        let used = |analysis: &mut Analysis<'_, '_>| {
            let used = analysis.budget().used();
            let (stats, _) = analysis.session_stats().unwrap();
            let session = stats.construction_work + stats.query_work;
            [used.work, used.memory_bytes, session]
        };
        let before = used(&mut analysis);
        analysis.received(va(F), param).unwrap();
        let after = used(&mut analysis);
        costs.push([0, 1, 2].map(|at| after[at] - before[at]));
    }
    assert_eq!(costs, [[57941, 354335, 9047], [41830, 273892, 1853]]);
}
