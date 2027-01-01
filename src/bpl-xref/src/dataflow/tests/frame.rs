//! The events of the frame in programs written for them, in flows built from images, and the
//! work and the memory that they take.

use super::super::domain::{EAX, EBP, EBX, ECX, EDI, EDX, ESI, ESP, Sets};
use super::super::effects::{CallSummary, ConservativeEffects, StackDelta};
use super::super::frame::events::{
    self, Event, EventKind, Events, Mover, Noting, Received, Solved, Source, Spot, Way, Written,
};
use super::super::hypotheses::{Hypothesis, HypothesisSet};
use super::super::left;
use super::super::solve::{self, Fixpoint, Meter, Program, Unmetered, VisitOrder};
use super::super::state::{MAX_KEYS, SPENT, State, search_work};
use super::super::transfer::RANK_SPAN;
use super::super::{Unobserved, Writes, analyse_with, work_ceiling};
use super::engine::{self, exception_images as exc};
use super::interpreter::{Sample, build, notes_of};
use crate::cfg::{CfgBudget, CfgLimits, CfgResource};
use crate::locate::Exhaustion;

const CALL: &[u8] = &[0xe8, 0, 0, 0, 0];
const MOVSD: &[u8] = &[0xa5];
const STD: &[u8] = &[0xfd];
const CLD: &[u8] = &[0xfc];

fn sample(blocks: &[&[&[u8]]], succs: &[Vec<(u32, bool)>], summaries: Vec<CallSummary>) -> Sample {
    let block = |block: &&[&[u8]]| block.iter().map(|bytes| bytes.to_vec()).collect();
    let blocks: Vec<Vec<Vec<u8>>> = blocks.iter().map(block).collect();
    build(&blocks, succs, summaries)
}

fn solve_sample(program: &Program, sets: &mut Sets) -> Fixpoint {
    solve::solve(program, VisitOrder::ReversePostorder, &mut Unmetered, sets).expect("unmetered")
}

fn solved<'a>(program: &'a Program, fixpoint: &'a Fixpoint, sets: &'a Sets) -> Solved<'a> {
    Solved {
        summaries: &program.summaries,
        writes: &program.writes,
        changed: fixpoint.changed(),
        changes: &program.changes,
        states: &fixpoint.entry,
        keys: &fixpoint.keys,
        sets,
    }
}

fn read(sample: &Sample, meter: &mut dyn Meter) -> Result<Events, Exhaustion> {
    let mut sets = Sets::default();
    let fixpoint = solve_sample(&sample.program, &mut sets);
    let solved = solved(&sample.program, &fixpoint, &sets);
    events::read(&sample.program, solved, &notes_of(sample), &[], &[], meter)
}

/// How many values the program leaves for certain, where the blocks without successors return, with
/// the work of the search.
fn left_by(blocks: &[&[&[u8]]], succs: &[Vec<(u32, bool)>]) -> (usize, u64) {
    let mut sample = sample(blocks, succs, vec![]);
    for (block, succs) in sample.program.blocks.iter_mut().zip(succs) {
        block.return_pop = succs.is_empty().then_some(0);
    }
    let mut sets = Sets::default();
    let fixpoint = solve_sample(&sample.program, &mut sets);
    let mut parent = crate::Budget::default();
    let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
    let (states, keys) = (&fixpoint.entry, &fixpoint.keys);
    let left = left::left(
        &mut budget,
        &sample.program,
        states,
        keys,
        &sets,
        &[],
        &mut Writes::default(),
    );
    let count = left.expect("within the quotas").writes().len();
    drop(budget);
    (count, parent.used().work)
}

/// The blocks of a body that writes are read once, and each search of what it leaves is paid
/// for by the places and the writes.
#[test]
fn the_costs_of_what_a_body_leaves() {
    // mov ecx, 5; mov [eax+8], ecx; mov [eax+12], ecx
    const NUMBER: &[u8] = &[0xb9, 5, 0, 0, 0];
    const ONE: &[u8] = &[0x89, 0x48, 8];
    const OTHER: &[u8] = &[0x89, 0x48, 12];
    const RET: &[u8] = &[0xc3];
    let work = |code: &[&[u8]]| left_by(&[code], &[vec![]]);
    let costs = [
        work(&[ONE, OTHER, RET]),
        work(&[NUMBER, CALL, ONE, OTHER, RET]),
        work(&[NUMBER, ONE, RET]),
        work(&[NUMBER, ONE, OTHER, RET]),
    ];
    assert_eq!(costs, [(2, 132), (0, 59), (1, 70), (2, 137)]);
}

/// A body may write in many places, and each write is paid for by the searches of the places and
/// not by every one of them.
#[test]
fn the_cost_of_a_write_does_not_grow_with_the_places() {
    let work = |count: u32| {
        // mov dword [eax+disp], 5
        let store = |at: u32| [&[0xc7, 0x80][..], &(4 * at).to_le_bytes(), &[5, 0, 0, 0]].concat();
        let stores: Vec<Vec<u8>> = (0..count).map(store).collect();
        let code: Vec<&[u8]> = stores
            .iter()
            .map(Vec::as_slice)
            .chain([&[0xc3][..]])
            .collect();
        left_by(&[&code], &[vec![]]).1 / u64::from(count)
    };
    // Past 512 there are no more places.
    for count in [512, 1024, 4096] {
        let each = work(count);
        assert!(each < 224, "{count} writes, {each} units each");
    }
}

/// A handler may start before any write of the block that it guards, so what that block leaves is
/// not certain when the handler returns too.
#[test]
fn a_handler_that_returns_has_no_write_of_its_block() {
    // mov dword [eax+8], 5
    const FIVE: &[u8] = &[0xc7, 0x40, 8, 5, 0, 0, 0];
    const RET: &[u8] = &[0xc3];
    for (exceptional, count) in [(false, 1), (true, 0)] {
        let succs = [vec![(1, false), (2, exceptional)], vec![], vec![]];
        assert_eq!(left_by(&[&[FIVE], &[RET], &[RET]], &succs).0, count);
    }
}

/// The record of the last exception frame is the one of the entry only when nothing in the body
/// may have put another one there.
#[test]
fn a_record_that_the_body_may_have_changed_is_not_the_one_of_its_entry() {
    // mov ecx, fs:[0]; mov dword [ecx+8], 5
    const LOAD: &[u8] = &[0x64, 0x8b, 0x0d, 0, 0, 0, 0];
    const FIVE: &[u8] = &[0xc7, 0x41, 8, 5, 0, 0, 0];
    for (first, count) in [
        // mov fs:[4], eax; mov fs:[2], eax; mov fs:[edx], eax
        (&[0x64, 0x89, 0x05, 4, 0, 0, 0][..], 1),
        (&[0x64, 0x89, 0x05, 2, 0, 0, 0], 0),
        (&[0x64, 0x89, 0x02], 0),
    ] {
        assert_eq!(
            left_by(&[&[first, LOAD, FIVE, &[0xc3]]], &[vec![]]).0,
            count
        );
    }
}

/// A write in the block of the thread is out of every frame only when its offset rests on nothing
/// that a caller does not suppose too.
#[test]
fn a_write_at_a_supposed_offset_of_the_thread_may_be_in_the_frame() {
    // mov dword [esp+4], 14h; mov [edx], ecx; mov ecx, [esp+4]; mov dword [eax+8], 5;
    // mov fs:[ecx], eax; ret
    const PUT: &[u8] = &[0xc7, 0x44, 0x24, 4, 0x14, 0, 0, 0];
    const STORE: &[u8] = &[0x89, 0x0a];
    const FIVE: &[u8] = &[0xc7, 0x40, 8, 5, 0, 0, 0];
    let after = [
        &[0x8b, 0x4c, 0x24, 4][..],
        FIVE,
        &[0x64, 0x89, 0x01],
        &[0xc3],
    ];
    let sure = [&[PUT][..], &after].concat();
    // The store may be over the number.
    let supposed = [&[PUT, STORE][..], &after].concat();
    assert_eq!(
        [sure, supposed].map(|code| left_by(&[&code], &[vec![]]).0),
        [1, 0]
    );
}

/// The events of one block after `push ebp`, `mov ebp, esp` and `sub esp, 32`, by operation of
/// `code`.
fn framed(code: &[&[u8]], summaries: Vec<CallSummary>) -> Vec<Vec<Event>> {
    let open: [&[u8]; 3] = [&[0x55], &[0x89, 0xe5], &[0x83, 0xec, 32]];
    let sample = sample(&[&[&open, code].concat()], &[vec![]], summaries);
    let events = read(&sample, &mut Unmetered).expect("unmetered");
    let of = |op: usize| {
        let here = events.of(0).iter().filter(|one| one.op as usize == op + 3);
        here.copied().collect()
    };
    (0..code.len()).map(of).collect()
}

/// The place of the only write of an operation.
fn write(events: &[Event]) -> Spot {
    let mut writes = events.iter().filter_map(|event| match event.kind {
        EventKind::Write { spot, .. } => Some(spot),
        _ => None,
    });
    let spot = writes.next().expect("a write");
    assert_eq!(writes.next(), None);
    spot
}

fn first_read(events: &[Event]) -> Spot {
    let mut reads = events.iter().filter_map(|event| match event.kind {
        EventKind::Read { spot, .. } => Some(spot),
        _ => None,
    });
    reads.next().expect("a read")
}

/// Somewhere in the frame, through the register.
fn lost(reg: u8) -> Spot {
    Spot::Through {
        regs: 1 << reg,
        outside: false,
        from: Some(0),
    }
}

const HEAP: Spot = Spot::Through {
    regs: 1 << ESI,
    outside: true,
    from: Some(0),
};

/// `lea edi, [ebp+offset]`. EBP is 4 below the entry stack pointer.
fn lea_edi(offset: i8) -> [u8; 3] {
    [0x8d, 0x7d, offset as u8]
}

fn lea_esi(offset: i8) -> [u8; 3] {
    [0x8d, 0x75, offset as u8]
}

/// A copy with one `movsd` has an exact place, and the ones after it two, whichever way the
/// direction flag points.
#[test]
fn a_run_of_string_instructions_has_two_places() {
    let events = framed(&[&lea_edi(-20), MOVSD, MOVSD, MOVSD], vec![]);
    assert_eq!(write(&events[1]), Spot::At(-24));
    assert_eq!(write(&events[2]), Spot::Either(-28, -20));
    assert_eq!(write(&events[3]), Spot::Either(-32, -16));
    // ESI had no exact value to start from, and the dataflow proves nothing of what it leaves.
    assert_eq!(first_read(&events[1]), HEAP);
    assert_eq!(first_read(&events[3]), lost(ESI));
    let events = framed(&[STD, &lea_edi(-16), MOVSD, MOVSD, CLD, MOVSD], vec![]);
    assert_eq!(write(&events[2]), Spot::At(-20));
    assert_eq!(write(&events[3]), Spot::Either(-24, -16));
    // The flag may have changed, so the sum of the moves says nothing more.
    assert_eq!(write(&events[5]), lost(EDI));
    let events = framed(&[&lea_edi(-20), MOVSD, STD, MOVSD, MOVSD], vec![]);
    assert_eq!(write(&events[1]), Spot::At(-24));
    assert_eq!(write(&events[3]), lost(EDI));
    assert_eq!(write(&events[4]), lost(EDI));
}

/// Each instruction moves its registers by its own size, and only those that it uses.
#[test]
fn a_run_adds_the_size_of_each_instruction() {
    let (movsw, movsb): (&[u8], &[u8]) = (&[0x66, 0xa5], &[0xa4]);
    let (stosd, lodsd, scasb): (&[u8], &[u8], &[u8]) = (&[0xab], &[0xad], &[0xae]);
    let code = [
        &lea_edi(-16),
        &lea_esi(-32),
        MOVSD,
        movsw,
        movsb,
        stosd,
        lodsd,
        scasb,
        MOVSD,
    ];
    let events = framed(&code, vec![]);
    let around = |at: i32, moved: i32| Spot::Either(at - moved, at + moved);
    let places = |at: usize| (first_read(&events[at]), write(&events[at]));
    assert_eq!(places(2), (Spot::At(-36), Spot::At(-20)));
    assert_eq!(places(3), (around(-36, 4), around(-20, 4)));
    assert_eq!(places(4), (around(-36, 6), around(-20, 6)));
    assert_eq!(write(&events[5]), around(-20, 7));
    assert_eq!(first_read(&events[6]), around(-36, 7));
    assert_eq!(first_read(&events[7]), around(-20, 11));
    assert_eq!(places(8), (around(-36, 11), around(-20, 12)));
    let size = events[3].iter().find_map(|event| match event.kind {
        EventKind::Write { size, .. } => Some(size),
        _ => None,
    });
    assert_eq!(size, Some(2));
}

/// A run ends with any other write of the register, with the direction flag, with a call and
/// with the block. An exact value starts another one.
#[test]
fn a_run_ends_with_what_may_move_the_register_otherwise() {
    let ends: [(&str, &[u8]); 8] = [
        ("movsd of SI and DI", &[0x67, 0xa5]),
        ("rep movsd", &[0xf3, 0xa5]),
        ("inc edi", &[0x47]),
        ("mov edi, ebx", &[0x89, 0xdf]),
        ("xchg edi, ebx", &[0x87, 0xdf]),
        ("mov di, 0", &[0x66, 0xbf, 0, 0]),
        ("std", STD),
        ("popfd", &[0x9d]),
    ];
    for (name, bytes) in ends {
        let events = framed(&[&lea_edi(-20), MOVSD, bytes, MOVSD], vec![]);
        let after = write(&events[3]);
        let ended = matches!(after, Spot::Through { regs, .. } if regs == 1 << EDI);
        assert!(ended, "{name} {after:?}");
    }
    // What does not write the register leaves the run, a repeated load included.
    let stays: [(&str, &[u8]); 3] = [
        ("inc ebx", &[0x43]),
        ("mov ebx, edi", &[0x89, 0xfb]),
        ("rep lodsd", &[0xf3, 0xad]),
    ];
    for (name, bytes) in stays {
        let events = framed(&[&lea_edi(-20), MOVSD, bytes, MOVSD], vec![]);
        assert_eq!(write(&events[3]), Spot::Either(-28, -20), "{name}");
    }
    // The callee keeps EDI under the convention, and the flag is not in it.
    let kept = CallSummary {
        stack: StackDelta::CalleePops(0),
        ..ConservativeEffects::SUMMARY
    };
    let events = framed(&[&lea_edi(-20), MOVSD, CALL, MOVSD], vec![kept]);
    assert_eq!(write(&events[3]), lost(EDI));
    // A copy of the register does not take the run with it.
    let store: &[u8] = &[0x89, 0x03]; // mov [ebx], eax
    let events = framed(&[&lea_edi(-20), MOVSD, &[0x89, 0xfb], store], vec![]);
    assert_eq!(write(&events[3]), lost(EBX));
    let events = framed(&[&lea_edi(-20), MOVSD, &lea_edi(-8), MOVSD, MOVSD], vec![]);
    assert_eq!(write(&events[3]), Spot::At(-12));
    assert_eq!(write(&events[4]), Spot::Either(-16, -8));
    let open: [&[u8]; 4] = [&[0x55], &[0x89, 0xe5], &lea_edi(-20), MOVSD];
    let two = sample(&[&open, &[MOVSD]], &[vec![(1, false)], vec![]], vec![]);
    let events = read(&two, &mut Unmetered).unwrap();
    assert_eq!(write(events.of(1)), lost(EDI));
}

/// The value of a load has the size of the instruction, and its address the registers that the
/// dataflow resolves. A known index may be negative.
#[test]
fn a_known_index_has_an_exact_place() {
    let index: &[u8] = &[0xba, 0xfc, 0xff, 0xff, 0xff]; // mov edx, -4
    let load: &[u8] = &[0x8b, 0x4c, 0x95, 0]; // mov ecx, [ebp+edx*4]
    let events = framed(&[index, load, &[0x8b, 0x4c, 0x85, 0]], vec![]);
    assert_eq!(first_read(&events[1]), Spot::At(-20));
    // An unknown one may go down.
    let unknown = Spot::Through {
        regs: 1 << EBP | 1 << EAX,
        outside: false,
        from: None,
    };
    assert_eq!(first_read(&events[2]), unknown);
}

/// Where an access through a pointer starts from it.
#[test]
fn an_access_starts_at_a_distance_from_its_registers() {
    let through = |bytes: &[u8]| match write(&framed(&[bytes], vec![])[0]) {
        Spot::Through { regs, from, .. } => (regs, from),
        other => panic!("{other:?}"),
    };
    let (ebx, ecx) = (1 << EBX, 1 << ECX);
    assert_eq!(through(&[0x89, 0x03]), (ebx, Some(0)));
    assert_eq!(through(&[0x89, 0x43, 4]), (ebx, Some(4)));
    assert_eq!(through(&[0x89, 0x43, 0xfc]), (ebx, Some(-4)));
    assert_eq!(through(&[0x89, 0x04, 0x0b]), (ebx | ecx, None));
    // bts [ebx], ecx, fxsave [ebx] and mov [0x404000], eax.
    assert_eq!(through(&[0x0f, 0xab, 0x0b]), (ebx | ecx, None));
    let saved = framed(&[&[0x0f, 0xae, 0x03]], vec![]);
    let known = |spot| matches!(spot, Spot::Through { from: Some(_), .. });
    assert!(!known(write(&saved[0])));
    assert_eq!(through(&[0xa3, 0, 0x40, 0x40, 0]), (0, Some(0x40_4000)));
    // clzero, which the operation does not place.
    let cleared = framed(&[&[0x0f, 0x01, 0xfc]], vec![]);
    assert_eq!(write(&cleared[0]), Spot::Unknown);
}

/// The dataflow proves a pointer out of the frame only until an address escapes, under the
/// hypotheses of the memory.
#[test]
fn a_pointer_is_outside_until_an_address_escapes() {
    let store: &[u8] = &[0x89, 0x0e]; // mov [esi], ecx
    let kept = CallSummary {
        stack: StackDelta::CalleePops(0),
        ..ConservativeEffects::SUMMARY
    };
    let clear: [&[u8]; 2] = [&[0x31, 0xc0], &[0x31, 0xd2]];
    let fixed: &[u8] = &[0xa3, 0, 0x40, 0x40, 0]; // mov [0x404000], eax
    let code = [
        store,
        clear[0],
        clear[1],
        CALL,
        store,
        &lea_esi(-8),
        store,
        fixed,
    ];
    let events = framed(&code, vec![kept]);
    let of = |at: usize| {
        events[at]
            .iter()
            .find(|one| matches!(one.kind, EventKind::Write { .. }))
    };
    assert_eq!(write(&events[0]), HEAP);
    assert!(of(0).unwrap().hypotheses.is_empty());
    let hypotheses = of(4).unwrap().hypotheses;
    assert_eq!(write(&events[4]), HEAP);
    assert!(hypotheses.contains(Hypothesis::AbiAssumed));
    assert_eq!(write(&events[6]), Spot::At(-12));
    // The address needs no hypothesis, and that no other code keeps one of the frame does.
    let no_register = Spot::Through {
        regs: 0,
        outside: true,
        from: Some(0x40_4000),
    };
    assert_eq!(write(&events[7]), no_register);
    assert!(of(7).unwrap().hypotheses.contains(Hypothesis::AbiAssumed));
    let escape: &[u8] = &[0x89, 0x2e]; // mov [esi], ebp
    let events = framed(&[escape, store], vec![]);
    assert_eq!(write(&events[0]), HEAP);
    assert_eq!(write(&events[1]), lost(ESI));
}

/// A call that keeps the registers of the convention, whose stack delta is measured.
fn measured() -> CallSummary {
    CallSummary {
        stack: StackDelta::CalleePops(0),
        stack_hypotheses: HypothesisSet::of(Hypothesis::RtlMeasured),
        ..ConservativeEffects::SUMMARY
    }
}

/// `fs:` and `gs:` are no stack position, and only an offset that no hypothesis is behind is
/// known.
#[test]
fn another_segment_has_places_of_its_own() {
    let zero: &[u8] = &[0x31, 0xc0];
    let load = |code: &[&[u8]]| {
        let events = framed(code, vec![measured()]);
        first_read(events.last().unwrap())
    };
    assert_eq!(load(&[&[0x64, 0xa1, 4, 0, 0, 0]]), Spot::Thread(Some(4)));
    assert_eq!(load(&[&[0x65, 0xa1, 4, 0, 0, 0]]), Spot::OtherSegment);
    // mov ecx, fs:[eax+4], and mov ecx, fs:[eax*4+4] with 2 in EAX.
    let based: &[u8] = &[0x64, 0x8b, 0x48, 4];
    assert_eq!(load(&[based]), Spot::Thread(None));
    assert_eq!(load(&[zero, based]), Spot::Thread(Some(4)));
    let scaled: &[u8] = &[0x64, 0x8b, 0x0c, 0x85, 4, 0, 0, 0];
    let two: &[u8] = &[0xb8, 2, 0, 0, 0];
    assert_eq!(load(&[two, scaled]), Spot::Thread(Some(12)));
    // Zero in EBX, which the call keeps only under the convention.
    let kept: &[u8] = &[0x64, 0x8b, 0x4b, 4];
    assert_eq!(load(&[&[0x31, 0xdb], kept]), Spot::Thread(Some(4)));
    assert_eq!(load(&[&[0x31, 0xdb], CALL, kept]), Spot::Thread(None));
    // mov edx, fs:[4] with an address of 16 bits, and in `gs:`.
    assert_eq!(load(&[&[0x64, 0x67, 0x8b, 0x16, 4, 0]]), Spot::Thread(None));
    assert_eq!(load(&[&[0x65, 0x67, 0x8b, 0x16, 4, 0]]), Spot::OtherSegment);
    // movsd from fs:[si] writes in the plain segment.
    let copy: &[u8] = &[0x64, 0x67, 0xa5];
    assert_eq!(load(&[copy]), Spot::Thread(None));
    assert_eq!(write(&framed(&[copy], vec![])[0]), Spot::Unknown);
}

/// Past the block of the thread a write may reach the stack.
#[test]
fn a_write_through_fs_stays_in_the_block_only_at_a_known_offset() {
    let zero: &[u8] = &[0x31, 0xdb];
    let store = |code: &[&[u8]]| write(framed(code, vec![measured()]).last().unwrap());
    // mov fs:[n], eax.
    let at = |offset: u32| {
        let mut code = vec![0x64, 0xa3];
        code.extend(offset.to_le_bytes());
        code
    };
    assert_eq!(store(&[&at(0x14)]), Spot::Thread(Some(0x14)));
    assert_eq!(store(&[&at(0xffc)]), Spot::Thread(Some(0xffc)));
    for offset in [0xffd, 0x1000, u32::MAX - 3] {
        assert_eq!(store(&[&at(offset)]), Spot::Unknown, "{offset:#x}");
    }
    // mov fs:[ebx+4], eax, with EBX unknown, zero and zero only under the convention.
    let based: &[u8] = &[0x64, 0x89, 0x43, 4];
    assert_eq!(store(&[based]), Spot::Unknown);
    assert_eq!(store(&[zero, based]), Spot::Thread(Some(4)));
    assert_eq!(store(&[zero, CALL, based]), Spot::Unknown);
    // mov gs:[14h], eax.
    let other: &[u8] = &[0x65, 0xa3, 0x14, 0, 0, 0];
    assert_eq!(store(&[other]), Spot::OtherSegment);
}

/// Each event has the hypotheses of every value that it was read from.
#[test]
fn an_event_lists_the_hypotheses_of_what_it_tells() {
    let of = |events: &[Event], wanted: fn(&EventKind) -> bool| {
        let mut found = events.iter().filter(|event| wanted(&event.kind));
        found.next().expect("an event").hypotheses
    };
    let (rtl, abi) = (Hypothesis::RtlMeasured, Hypothesis::AbiAssumed);
    let from_esp: &[u8] = &[0x8d, 0x44, 0x24, 4]; // lea eax, [esp+4]
    let code = [CALL, &lea_edi(-20), MOVSD, MOVSD, from_esp, &[0x50], CALL];
    let events = framed(&code, vec![measured(); 2]);
    let is_call = |kind: &EventKind| matches!(kind, EventKind::Call { .. });
    let is_stack = |kind: &EventKind| matches!(kind, EventKind::Stack { .. });
    let is_write = |kind: &EventKind| matches!(kind, EventKind::Write { .. });
    let is_exit = |kind: &EventKind| matches!(kind, EventKind::Exit { .. });
    // ESP is known before the first call, and how much it removes is measured.
    assert_eq!(of(&events[0], is_call), HypothesisSet::of(rtl));
    // EBP, which the call kept, places both writes of the run.
    assert_eq!(write(&events[3]), Spot::Either(-28, -20));
    for at in [2, 3] {
        assert_eq!(of(&events[at], is_write), HypothesisSet::of(abi));
    }
    // An address from ESP, whatever EBP holds.
    assert_eq!(of(&events[5], is_exit), HypothesisSet::of(rtl));
    assert_eq!(of(&events[5], is_stack), HypothesisSet::of(rtl));
}

/// A call into the frame of its caller says so, with what it removes.
#[test]
fn a_call_tells_what_its_summary_does() {
    let summary = CallSummary {
        stack: StackDelta::CalleePops(12),
        caller_frame: true,
        ..measured()
    };
    let events = framed(&[CALL], vec![summary]);
    let calls: Vec<_> = events[0]
        .iter()
        .filter(|event| matches!(event.kind, EventKind::Call { .. }))
        .map(|event| event.kind)
        .collect();
    let call = EventKind::Call {
        esp: Some(-36),
        pops: Some(12),
        caller_frame: true,
        anywhere: false,
        cut: None,
    };
    assert_eq!(calls, [call]);
}

/// The eight values of a callee part the bytes around them, and each of the 17 parts is an event.
#[test]
fn a_call_writes_each_part_of_what_its_callee_leaves() {
    let bytes = |disp, size, value| left::Write {
        disp,
        size,
        value,
        or_other: false,
    };
    let five = Some(left::Put::Number(5));
    let values = (1..=8).map(|at| bytes(8 * at, 4, five));
    let all: Vec<_> = values.chain([bytes(4, 68, None)]).collect();
    let summary = CallSummary {
        left: left::Left::of(left::Received::Register(ESP), &all, false),
        ..measured()
    };
    let program = sample(&[&[CALL]], &[vec![]], vec![summary]).program;
    let events = framed(&[CALL], vec![summary]).swap_remove(0);
    // The callee has ESP 40 bytes below the entry.
    for at in 1..=17 {
        let part = (Spot::At(4 * at - 40), 4);
        let is_part = |event: &&Event| match event.kind {
            EventKind::Write { spot, size, .. } => (spot, size) == part,
            _ => false,
        };
        assert_eq!(events.iter().filter(is_part).count(), 1, "{at}");
    }
    assert!(events.len() <= events::most(&program.ops[0], &program.summaries));
}

/// The callee that links the record of a constructor writes the 16 bytes where ESP is and opens it,
/// after what it receives. The two instructions that take the record out are plain ones.
#[test]
fn a_constructor_opens_a_record_with_its_call() {
    let create = CallSummary {
        stack: StackDelta::LinksFrame,
        ..measured()
    };
    let room: &[u8] = &[0x83, 0xc4, 0xf0]; // add esp, -16
    let unlink: &[u8] = &[0x64, 0x8f, 0x05, 0, 0, 0, 0]; // pop dword fs:[0]
    let lea_eax: &[u8] = &[0x8d, 0x45, 0xf8]; // lea eax, [ebp-8]
    let of = |code: &[&[u8]], at| {
        let program = sample(&[code], &[vec![]], vec![create; 2]).program;
        let events = framed(code, vec![create; 2]).swap_remove(at);
        assert!(events.len() <= events::most(&program.ops[at], &program.summaries));
        let mut kinds = events.into_iter().map(|event| event.kind);
        let first = kinds.find(|kind| matches!(kind, EventKind::Call { .. }));
        first.into_iter().chain(kinds).collect::<Vec<_>>()
    };
    let record = |esp, spot| {
        [
            EventKind::Call {
                esp,
                pops: None,
                caller_frame: false,
                anywhere: false,
                cut: None,
            },
            EventKind::Write {
                spot,
                size: 16,
                value: Written::Changed,
                pushed: true,
                saves_frame: false,
            },
            EventKind::Open {
                frame: None,
                at: esp,
            },
            EventKind::Stack {
                from: esp,
                to: None,
                by: Mover::Call(0),
            },
        ]
    };
    assert_eq!(
        of(&[room, lea_eax, CALL], 2),
        record(Some(-52), Spot::At(-52))
    );
    // A second one, where ESP is no longer known.
    let lost = Spot::Through {
        regs: 1 << ESP,
        outside: false,
        from: Some(0),
    };
    assert_eq!(of(&[room, CALL, room, CALL], 3), record(None, lost));
    let events = framed(&[room, CALL, unlink, &[0x83, 0xc4, 0x0c]], vec![create]);
    let anywhere = (
        Way::Memory,
        Source {
            load: true,
            ..from(&[])
        },
        Received::Anywhere,
    );
    assert_eq!(exits(&events[2]), [anywhere]);
    let moves = |by| EventKind::Stack {
        from: None,
        to: None,
        by: Mover::Step(by),
    };
    let last = [2, 3].map(|at: usize| events[at].last().unwrap().kind);
    assert_eq!(last, [moves(4), moves(12)]);
}

/// After `popad` every register may have an address. Each push of `pushad` has an exit and a
/// write, in the order of the registers, and a call has three exits.
#[test]
fn the_operations_with_the_most_events() {
    let code: [&[u8]; 3] = [&[0x61], &[0x60], CALL];
    let events = framed(&code, vec![measured()]);
    let program = sample(&[&code], &[vec![]], vec![measured()]).program;
    let most = [0, 1, 2].map(|op| events::most(&program.ops[op], &program.summaries));
    assert_eq!(most, [9, 17, 5]);
    assert_eq!([events[0].len(), events[1].len()], [9, 17]);
    let written: Vec<_> = events[1]
        .iter()
        .filter_map(|event| match event.kind {
            EventKind::Write { spot, value, .. } => Some((spot, value)),
            _ => None,
        })
        .collect();
    let order = [EAX, ECX, EDX, EBX, ESP, EBP, ESI, EDI];
    let expected: Vec<_> = (1..)
        .zip(order)
        .map(|(at, reg)| (Spot::At(-4 - 4 * at), Written::Register(reg)))
        .collect();
    assert_eq!(written, expected);
    let sources: Vec<_> = exits(&events[1]).into_iter().map(|exit| exit.1).collect();
    assert_eq!(sources, order.map(|reg| from(&[reg])));
    assert_eq!(exits(&events[2]).len(), 3);
    assert_eq!(events[2].len(), 4);
    // `bt` with the bit in a register reads anywhere, and with a fixed one at its address.
    let far = framed(&[&[0x0f, 0xa3, 0x4d, 0xf8]], vec![]);
    let near = framed(&[&[0x0f, 0xba, 0x65, 0xf8, 1]], vec![]);
    assert_eq!((far[0].len(), first_read(&far[0])), (1, Spot::Unknown));
    assert_eq!((near[0].len(), first_read(&near[0])), (1, Spot::At(-12)));
}

fn exits(events: &[Event]) -> Vec<(Way, Source, Received)> {
    let exit = |event: &Event| match event.kind {
        EventKind::Exit { way, source, value } => Some((way, source, value)),
        _ => None,
    };
    events.iter().filter_map(exit).collect()
}

fn from(regs: &[u8]) -> Source {
    Source {
        regs: regs.iter().fold(0, |mask, reg| mask | 1 << reg),
        ..Source::default()
    }
}

const LOADED: Source = Source {
    regs: 0,
    load: true,
    own: false,
};

/// What leaves, by which way, and what the dataflow knows of it.
#[test]
fn an_address_leaves_in_memory_in_other_state_and_in_a_call() {
    let exact = Received::Exact;
    let lea: &[u8] = &[0x8d, 0x45, 0xf8]; // lea eax, [ebp-8]
    for (name, bytes, expected) in [
        (
            "mov [ebx], eax",
            &[0x89, 0x03][..],
            (Way::Memory, from(&[EAX]), exact(-12)),
        ),
        (
            "mov [ebp-4], eax",
            &[0x89, 0x45, 0xfc],
            (Way::Memory, from(&[EAX]), exact(-12)),
        ),
        ("push eax", &[0x50], (Way::Memory, from(&[EAX]), exact(-12))),
        ("push ebp", &[0x55], (Way::Memory, from(&[EBP]), exact(-4))),
        (
            "xchg [ebx], eax",
            &[0x87, 0x03],
            (Way::Memory, from(&[EAX]), exact(-12)),
        ),
        ("stosd", &[0xab], (Way::Memory, from(&[EAX]), exact(-12))),
        (
            "mov fs:[4], eax",
            &[0x64, 0xa3, 4, 0, 0, 0],
            (Way::Memory, from(&[EAX]), exact(-12)),
        ),
        (
            "mov fs:[0], eax",
            &[0x64, 0xa3, 0, 0, 0, 0],
            (Way::Memory, from(&[EAX]), exact(-12)),
        ),
        (
            "xchg fs:[0], eax",
            &[0x64, 0x87, 0x05, 0, 0, 0, 0],
            (Way::Memory, from(&[EAX]), exact(-12)),
        ),
        (
            "pop dword fs:[0]",
            &[0x64, 0x8f, 0x05, 0, 0, 0, 0],
            (Way::Memory, LOADED, Received::Anywhere),
        ),
        (
            "mov gs:[0], eax",
            &[0x65, 0xa3, 0, 0, 0, 0],
            (Way::Memory, from(&[EAX]), exact(-12)),
        ),
        (
            "mov [ebx], al",
            &[0x88, 0x03],
            (Way::Memory, from(&[EAX]), Received::Anywhere),
        ),
        (
            "movbe [ebx], eax",
            &[0x0f, 0x38, 0xf1, 0x03],
            (Way::Memory, from(&[EAX]), Received::Anywhere),
        ),
        (
            "stosb",
            &[0xaa],
            (Way::Memory, from(&[EAX]), Received::Anywhere),
        ),
        (
            "add [ebx], eax",
            &[0x01, 0x03],
            (
                Way::Memory,
                Source {
                    load: true,
                    ..from(&[EAX])
                },
                Received::Anywhere,
            ),
        ),
        (
            "movd xmm0, eax",
            &[0x66, 0x0f, 0x6e, 0xc0],
            (Way::State, from(&[EAX]), Received::Anywhere),
        ),
        (
            "fld dword [ebp-32]",
            &[0xd9, 0x45, 0xe0],
            (Way::State, LOADED, Received::Anywhere),
        ),
        (
            "push dword [ebp-32]",
            &[0xff, 0x75, 0xe0],
            (Way::Memory, LOADED, Received::Anywhere),
        ),
        ("popfd", &[0x9d], (Way::State, LOADED, Received::Anywhere)),
        (
            "fnstenv [ebx]",
            &[0xd9, 0x33],
            (
                Way::Memory,
                Source {
                    own: true,
                    ..Source::default()
                },
                Received::Anywhere,
            ),
        ),
    ] {
        let events = framed(&[lea, bytes], vec![]);
        assert_eq!(exits(&events[1]), [expected], "{name}");
        assert_eq!(exits(&events[0]), [], "{name}");
    }
    for (name, bytes) in [
        ("mov ecx, eax", &[0x89, 0xc1][..]),
        ("add ecx, eax", &[0x01, 0xc1]),
        ("cmp [ebx], eax", &[0x39, 0x03]),
        ("mov ecx, [eax]", &[0x8b, 0x08]),
        ("mov dword [eax], 5", &[0xc7, 0x00, 5, 0, 0, 0]),
        ("push 5", &[0x6a, 5]),
        ("mov [ebx], ebx", &[0x89, 0x1b]),
        ("fld dword [ebx]", &[0xd9, 0x03]),
    ] {
        assert_eq!(exits(&framed(&[lea, bytes], vec![])[1]), [], "{name}");
    }
    // The registers of a call, and only them.
    let edx: &[u8] = &[0x89, 0xe2]; // mov edx, esp
    let summary = ConservativeEffects::SUMMARY;
    let events = framed(&[lea, edx, &lea_esi(-8), CALL], vec![summary]);
    let callee = |reg, offset| (Way::Callee(reg), from(&[reg]), exact(offset));
    assert_eq!(exits(&events[3]), [callee(EAX, -12), callee(EDX, -36)]);
    let call = EventKind::Call {
        esp: Some(-36),
        pops: None,
        caller_frame: false,
        anywhere: false,
        cut: None,
    };
    assert_eq!(events[3][2].kind, call);
    // EBP is no longer known, and the address still is.
    let events = framed(&[lea, &[0x89, 0xdd], &[0x50]], vec![]);
    let unknown = Received::Exact(-12);
    assert_eq!(exits(&events[2]), [(Way::Memory, from(&[EAX]), unknown)]);
}

/// Every offset that EBP holds before some operation, and any offset past four of them.
#[test]
fn the_places_of_ebp_are_told() {
    let of = |code: &[&[u8]]| {
        let open: [&[u8]; 3] = [&[0x55], &[0x89, 0xe5], &[0x90]];
        let sample = sample(&[&[&open, code].concat()], &[vec![]], vec![]);
        read(&sample, &mut Unmetered).expect("unmetered")
    };
    let has = |events: &Events, offsets: &[i32]| {
        let all = offsets.iter().map(|&offset| events.frame_at(offset));
        all.collect::<Vec<_>>()
    };
    let up: &[u8] = &[0x8d, 0x6d, 4]; // lea ebp, [ebp+4]
    let nop: &[u8] = &[0x90];
    let clear: &[u8] = &[0x31, 0xed]; // xor ebp, ebp
    assert_eq!(has(&of(&[]), &[-4, 0, -8]), [true, false, false]);
    assert_eq!(has(&of(&[clear, nop]), &[-4, 0]), [true, false]);
    let offsets = [-4, 0, 4, 8, 12, -100];
    assert_eq!(
        has(&of(&[up, up, up, nop]), &offsets),
        [true, true, true, true, false, false]
    );
    // The last one that comes back is the first.
    let back: &[u8] = &[0x8d, 0x6d, 0xf4]; // lea ebp, [ebp-12]
    assert!(!of(&[up, up, up, back, nop]).frame_at(12));
    assert_eq!(has(&of(&[up, up, up, up, nop]), &offsets), [true; 6]);
}

/// A value that the dataflow proves to be no address, under a hypothesis, tells which.
#[test]
fn a_proof_under_a_hypothesis_is_told() {
    let summary = ConservativeEffects::SUMMARY;
    let clear: [&[u8]; 3] = [&[0x31, 0xc0], &[0x31, 0xc9], &[0x31, 0xd2]];
    // mov [esi], ebx after a call that keeps EBX.
    let events = framed(
        &[clear[0], clear[1], clear[2], CALL, &[0x89, 0x1e]],
        vec![summary],
    );
    assert_eq!(
        exits(&events[4]),
        [(Way::Memory, from(&[EBX]), Received::NotFrame)]
    );
    let exit = events[4][0];
    assert_eq!(exit.hypotheses, HypothesisSet::of(Hypothesis::AbiAssumed));
    // The exit comes before the write.
    assert!(matches!(events[4][1].kind, EventKind::Write { .. }));
}

/// The one move of ESP of an operation.
fn stack(bytes: &[&[u8]]) -> Option<(Option<i32>, Option<i32>, Mover)> {
    let events = framed(bytes, vec![ConservativeEffects::SUMMARY; 2]);
    let last = events.last().unwrap().last()?;
    match last.kind {
        EventKind::Stack { from, to, by } => Some((from, to, by)),
        _ => None,
    }
}

#[test]
fn the_moves_of_esp_tell_who_moved_it() {
    for (name, bytes, to, by) in [
        ("push eax", &[0x50][..], Some(-40), Mover::Step(-4)),
        ("pop eax", &[0x58], Some(-32), Mover::Step(4)),
        ("pushad", &[0x60], Some(-68), Mover::Step(-32)),
        ("popad", &[0x61], Some(-4), Mover::Step(32)),
        ("ret", &[0xc3], Some(-32), Mover::Step(4)),
        ("ret 8", &[0xc2, 8, 0], Some(-24), Mover::Step(12)),
        ("dec esp", &[0x4c], Some(-37), Mover::Step(-1)),
        ("add esp, 8", &[0x83, 0xc4, 8], Some(-28), Mover::Step(8)),
        (
            "lea esp, [esp-4]",
            &[0x8d, 0x64, 0x24, 0xfc],
            Some(-40),
            Mover::Step(-4),
        ),
        ("mov esp, ebp", &[0x89, 0xec], Some(-4), Mover::Frame),
        (
            "lea esp, [ebp-12]",
            &[0x8d, 0x65, 0xf4],
            Some(-16),
            Mover::Frame,
        ),
        ("leave", &[0xc9], Some(0), Mover::Frame),
        ("sub esp, eax", &[0x29, 0xc4], None, Mover::Other),
        ("and esp, -16", &[0x83, 0xe4, 0xf0], None, Mover::Other),
        ("not esp", &[0xf7, 0xd4], None, Mover::Other),
        ("pop esp", &[0x5c], None, Mover::Other),
        ("mov esp, eax", &[0x89, 0xc4], None, Mover::Other),
        ("mov sp, ax", &[0x66, 0x89, 0xc4], None, Mover::Other),
        ("xchg esp, eax", &[0x94], None, Mover::Other),
        (
            "lea esp, [ebp+eax]",
            &[0x8d, 0x64, 0x05, 0],
            None,
            Mover::Other,
        ),
        ("enter 8, 0", &[0xc8, 8, 0, 0], None, Mover::Other),
        ("call", CALL, None, Mover::Call(0)),
        ("bound eax, [ebx]", &[0x62, 0x03], None, Mover::Other),
    ] {
        assert_eq!(stack(&[bytes]), Some((Some(-36), to, by)), "{name}");
    }
    for bytes in [&[0x89, 0x04, 0x24][..], &[0x8b, 0xc4], &[0x3b, 0xe0]] {
        assert_eq!(stack(&[bytes]), None);
    }
    // sub esp, eax with a known EAX is a step.
    let known = stack(&[&[0xb8, 8, 0, 0, 0], &[0x29, 0xc4]]);
    assert_eq!(known, Some((Some(-36), Some(-44), Mover::Step(-8))));
    // The same address by a copy is no step.
    let same = stack(&[&[0x89, 0xe0], &[0x89, 0xc4]]);
    assert_eq!(same, Some((Some(-36), Some(-36), Mover::Other)));
    // From an unknown place to another, each move is told with what is known of it.
    let step = |amount| Some((None, None, Mover::Step(amount)));
    assert_eq!(stack(&[CALL, &[0x50]]), step(-4));
    assert_eq!(stack(&[CALL, &[0x59]]), step(4));
    assert_eq!(stack(&[CALL, &[0x44]]), step(1));
    assert_eq!(stack(&[CALL, &[0x83, 0xc4, 8]]), step(8));
    assert_eq!(stack(&[CALL, &[0x8d, 0x64, 0x24, 8]]), step(8));
    let other = Some((None, None, Mover::Other));
    assert_eq!(stack(&[CALL, &[0x29, 0xc4]]), other);
    let frame = Some((None, None, Mover::Frame));
    assert_eq!(stack(&[&[0x89, 0xdd], CALL, &[0x89, 0xec]]), frame);
    assert_eq!(stack(&[CALL, CALL]), Some((None, None, Mover::Call(0))));
}

/// The first program reads `fs:[0]` through ES. The selector went there by a push
/// and a pop.
#[test]
fn a_write_of_a_segment_register_is_told() {
    let change = |code: &[&[u8]]| {
        let sample = sample(&[code], &[vec![]], vec![]);
        read(&sample, &mut Unmetered).unwrap().segments_change()
    };
    // push fs, pop es and mov eax, es:[0].
    let load: &[u8] = &[0x26, 0xa1, 0, 0, 0, 0];
    assert!(change(&[&[0x0f, 0xa0], &[0x07], load]));
    // mov ds, ax and lds eax, [ebx].
    assert!(change(&[&[0x8e, 0xd8]]));
    assert!(change(&[&[0xc5, 0x03]]));
    assert!(!change(&[&[0x0f, 0xa0], &[0x58], load]));
    assert!(!change(&[&[0x8c, 0xd8], &[0x64, 0x89, 0x20]]));
    // Only what may run counts.
    let sample = sample(&[&[&[0x90]], &[&[0x07]]], &[vec![], vec![]], vec![]);
    assert!(!read(&sample, &mut Unmetered).unwrap().segments_change());
}

/// After a call that loses ESP the function gives the address of a local away, pops above it and
/// opens a record there. The pop is told with its amount.
#[test]
fn a_rise_from_an_unknown_place_is_told() {
    let code: [&[u8]; 9] = [
        CALL,
        &[0x8d, 0x45, 0xf0], // lea eax, [ebp-16]
        CALL,
        &[0x59],
        &[0x31, 0xc0],
        &[0x55],
        &[0x68, 0, 0, 0x40, 0],
        &[0x64, 0xff, 0x30],
        &[0x64, 0x89, 0x20],
    ];
    let events = framed(&code, vec![ConservativeEffects::SUMMARY; 2]);
    let rises: Vec<usize> = (0..code.len())
        .filter(|&at| {
            let rise = |event: &Event| {
                matches!(event.kind, EventKind::Stack { by: Mover::Step(up), .. } if up > 0)
            };
            events[at].iter().any(rise)
        })
        .collect();
    assert_eq!(rises, [3]);
}

/// What each store leaves, and that a push says that it is one.
#[test]
fn a_write_tells_what_it_leaves() {
    let written = |bytes: &[u8]| {
        let events = framed(&[bytes], vec![]);
        let write = events[0].iter().find_map(|event| match event.kind {
            EventKind::Write { value, pushed, .. } => Some((value, pushed)),
            _ => None,
        });
        write.unwrap()
    };
    for (name, bytes, expected) in [
        (
            "mov [ebp-4], ebx",
            &[0x89, 0x5d, 0xfc][..],
            (Written::Register(EBX), false),
        ),
        (
            "mov dword [ebp-4], 7",
            &[0xc7, 0x45, 0xfc, 7, 0, 0, 0],
            (Written::Constant(7), false),
        ),
        (
            "xchg [ebp-4], ebx",
            &[0x87, 0x5d, 0xfc],
            (Written::Register(EBX), false),
        ),
        ("pop [ebp-4]", &[0x8f, 0x45, 0xfc], (Written::Loaded, false)),
        ("push [ebp-4]", &[0xff, 0x75, 0xfc], (Written::Loaded, true)),
        ("push ebx", &[0x53], (Written::Register(EBX), true)),
        ("push 7", &[0x6a, 7], (Written::Constant(7), true)),
        ("push ds", &[0x1e], (Written::Changed, true)),
        ("pushfd", &[0x9c], (Written::Changed, true)),
        ("push word 7", &[0x66, 0x6a, 7], (Written::Changed, true)),
        (
            "mov word [ebp-4], 7",
            &[0x66, 0xc7, 0x45, 0xfc, 7, 0],
            (Written::Changed, false),
        ),
        ("push bx", &[0x66, 0x53], (Written::Changed, true)),
        (
            "mov [ebp-4], bx",
            &[0x66, 0x89, 0x5d, 0xfc],
            (Written::Changed, false),
        ),
        (
            "mov [ebp-4], bl",
            &[0x88, 0x5d, 0xfc],
            (Written::Changed, false),
        ),
        (
            "xchg [ebp-4], bl",
            &[0x86, 0x5d, 0xfc],
            (Written::Changed, false),
        ),
        (
            "add [ebp-4], ebx",
            &[0x01, 0x5d, 0xfc],
            (Written::Changed, false),
        ),
        ("stosd", &[0xab], (Written::Changed, false)),
        (
            "fst dword [ebp-4]",
            &[0xd9, 0x55, 0xfc],
            (Written::Changed, false),
        ),
    ] {
        assert_eq!(written(bytes), expected, "{name}");
    }
    // The address of a pop into memory uses ESP after the pop.
    let events = framed(&[&[0x8f, 0x44, 0x24, 4]], vec![]);
    assert_eq!(write(&events[0]), Spot::At(-28));
    assert_eq!(first_read(&events[0]), Spot::At(-36));
    // The EBP of the caller is saved once, and the one of the frame is another.
    let saves = |sample: &Sample| -> Vec<bool> {
        let events = read(sample, &mut Unmetered).unwrap();
        let saves = |event: &Event| match event.kind {
            EventKind::Write { saves_frame, .. } => Some(saves_frame),
            _ => None,
        };
        events.of(0).iter().filter_map(saves).collect()
    };
    let twice = sample(
        &[&[&[0x55], &[0x53], &[0x89, 0xe5], &[0x55]]],
        &[vec![]],
        vec![],
    );
    assert_eq!(saves(&twice), [true, false, false]);
}

/// An operation that gives the control to other code has one event, and ESP is lost.
#[test]
fn other_code_may_do_anything() {
    // bound, and mov ds, ax, after which no address says which memory it reaches.
    for code in [&[0x62, 0x03][..], &[0x8e, 0xd8]] {
        let events = framed(&[&lea_edi(-20), MOVSD, code, MOVSD], vec![]);
        let kinds: Vec<_> = events[2].iter().map(|event| event.kind).collect();
        let moved = EventKind::Stack {
            from: Some(-36),
            to: None,
            by: Mover::Other,
        };
        assert_eq!(kinds, [EventKind::Handover, moved], "{code:02x?}");
        assert_eq!(write(&events[3]), lost(EDI), "{code:02x?}");
    }
}

/// A block that the dataflow does not reach has no event.
#[test]
fn an_unreached_block_has_no_event() {
    let push: &[u8] = &[0x50];
    let edges = [vec![(2, false)], vec![(2, false)], vec![]];
    let sample = sample(&[&[push], &[push, push], &[push]], &edges, vec![]);
    let events = read(&sample, &mut Unmetered).unwrap();
    assert!(events.of(1).is_empty());
    let ops = |block: usize| {
        events
            .of(block)
            .iter()
            .map(|event| event.op)
            .collect::<Vec<_>>()
    };
    assert_eq!(ops(0), [0, 0]);
    assert_eq!(ops(2), [3, 3]);
}

/// The events of the flow of `data` and what the frames of the flow say of it.
fn of_flow(data: &[u8], check: impl FnOnce(&crate::cfg::Flow, &Program, &Events)) {
    engine::with_flow(
        data,
        engine::options(true, true),
        engine::large(),
        |setup, flow, budget| {
            let mut unobserved = Unobserved;
            let mut noting = Noting {
                notes: Vec::new(),
                other: &mut unobserved,
            };
            let (result, _) = analyse_with(
                budget,
                &setup.view,
                flow,
                None,
                &ConservativeEffects,
                engine::FULL,
                &mut noting,
                |_, program, solution, noting| {
                    SPENT.with(|spent| spent.set(0));
                    let mut paid = Paid::default();
                    let events = events::read(
                        program,
                        Solved::of(solution),
                        &noting.notes,
                        &flow.exception_frames,
                        &[],
                        &mut paid,
                    );
                    assert!(SPENT.with(|spent| spent.get()) <= paid.units);
                    SPENT.with(|spent| spent.set(0));
                    // Each opening pays for the search of its frame.
                    let mut without = Paid::default();
                    let solved = Solved::of(solution);
                    events::read(program, solved, &noting.notes, &[], &[], &mut without).unwrap();
                    let frames = flow.exception_frames.len();
                    let searches = frames as u64 * search_work(frames);
                    assert_eq!(paid.units, without.units + searches);
                    let bound = work_ceiling(program.ops.len() as u64);
                    assert!(paid.units <= bound + (RANK_SPAN + MAX_KEYS) as u64);
                    check(flow, program, &events.expect("no ceiling"));
                },
            )
            .unwrap();
            assert!(result.facts().is_some(), "{result:?}");
        },
    );
}

/// A record opened and closed by the compiler. Neither step is an exit, and the read of
/// `fs:[0]` says which offset it has.
#[test]
fn a_record_opens_and_closes_without_an_exit() {
    let mut code = exc::Code::new(exc::Mode::Signature);
    // push ebp; mov ebp, esp; mov [ebp-4], ebx before the opening, and a nested one inside.
    let start = code.at(exc::TEXT_RVA, &[0x55, 0x8b, 0xec, 0x51]);
    let mut inner = 0;
    let layout = exc::finally(&mut code, start, exc::Terminal::Ret, |code, pc| {
        let layout = exc::finally(code, pc, exc::Terminal::Ret, exc::nop);
        inner = layout.open;
        layout.cont
    });
    code.at(layout.cont, &[0x8b, 0xe5, 0x5d, 0xc3]);
    let data = exc::image(&code, None);
    of_flow(&data, |flow, program, events| {
        assert_eq!(flow.exception_frames.len(), 2);
        let all: Vec<Event> = (0..program.blocks.len())
            .flat_map(|block| events.of(block).to_vec())
            .collect();
        let opens: Vec<_> = all
            .iter()
            .filter_map(|event| match event.kind {
                EventKind::Open { frame, at } => {
                    let open = flow.exception_frames[usize::from(frame.unwrap())];
                    let site = program.sites[event.op as usize - 3];
                    assert_eq!(open.open_rva, site);
                    Some((site, at))
                }
                _ => None,
            })
            .collect();
        // EBP at -4, the local at -8, and each record has 12 bytes.
        assert_eq!(opens, [(layout.open, Some(-20)), (inner, Some(-32))]);
        let closes: Vec<_> = all
            .iter()
            .filter_map(|event| match event.kind {
                EventKind::Close { at } => Some(at),
                _ => None,
            })
            .collect();
        assert_eq!(closes[0], Some(-32));
        assert_eq!(closes.len(), 2);
        assert_eq!(exits(&all), []);
        let heads = all.iter().filter(|event| {
            matches!(
                event.kind,
                EventKind::Read {
                    spot: Spot::Thread(Some(0)),
                    ..
                }
            )
        });
        assert_eq!(heads.count(), 2);
    });
}

/// The same four instructions without a frame of the flow are four plain ones, and what they
/// push leaves.
#[test]
fn an_opening_that_the_flow_does_not_know_leaves() {
    let open: [&[u8]; 5] = [
        &[0x31, 0xc0],
        &[0x55],
        &[0x68, 0, 0, 0x40, 0],
        &[0x64, 0xff, 0x30],
        &[0x64, 0x89, 0x20],
    ];
    let events = framed(&open, vec![]);
    assert_eq!(exits(&events[1]).len(), 1);
    assert!(
        events[4]
            .iter()
            .all(|event| !matches!(event.kind, EventKind::Open { .. }))
    );
    // Closed with an address that is not known to be zero, or with other registers, it is no
    // close, and what it leaves in `fs:[0]` goes out.
    let pops: [&[u8]; 3] = [&[0x5a], &[0x59], &[0x59]];
    let closes = |first: &[u8], pops: [&[u8]; 3], last: &[u8]| {
        let events = framed(&[first, pops[0], pops[1], pops[2], last], vec![]);
        let close = events[4].iter().find_map(|event| match event.kind {
            EventKind::Close { at } => Some(at),
            _ => None,
        });
        (close, exits(&events[4]).len())
    };
    let (zero, unlink): (&[u8], &[u8]) = (&[0x31, 0xc0], &[0x64, 0x89, 0x10]);
    assert_eq!(closes(zero, pops, unlink), (Some(Some(-36)), 0));
    let plain = (None, 1);
    assert_eq!(closes(&[0x90], pops, unlink), plain);
    assert_eq!(closes(zero, [&[0x5a], &[0x59], &[0x5b]], unlink), plain);
    assert_eq!(closes(zero, [&[0x5a], &[0x5b], &[0x59]], unlink), plain);
    // EDX is still that of the caller.
    assert_eq!(closes(zero, [&[0x5b], &[0x59], &[0x59]], unlink), (None, 0));
    assert_eq!(closes(zero, pops, &[0x65, 0x89, 0x10]), plain);
    assert_eq!(closes(zero, pops, &[0x64, 0x89, 0x08]), plain);
    // mov fs:[eax+4], edx, and with the zero in EBX.
    assert_eq!(closes(zero, pops, &[0x64, 0x89, 0x50, 4]), plain);
    assert_eq!(closes(&[0x31, 0xdb], pops, &[0x64, 0x89, 0x13]), plain);
}

/// Charges, checking before each payment that the work done is at most what was paid.
#[derive(Default)]
pub(super) struct Paid {
    pub units: u64,
    pub ceiling: Option<u64>,
    pub held: u64,
}

impl Meter for Paid {
    fn charge(&mut self, units: u64) -> Result<(), Exhaustion> {
        assert!(SPENT.with(|spent| spent.get()) <= self.units);
        if self
            .ceiling
            .is_some_and(|ceiling| self.units + units > ceiling)
        {
            return Err(Exhaustion::Cfg(CfgResource::Dataflow));
        }
        self.units += units;
        Ok(())
    }

    fn hold(&mut self, bytes: u64) -> Result<(), Exhaustion> {
        self.held = self.held.max(bytes);
        Ok(())
    }
}

/// The work of the dataflow of `sample` and that of its events, whose bytes fit what was held.
fn work_of(sample: &Sample) -> (u64, u64) {
    let program = &sample.program;
    let mut sets = Sets::default();
    let mut dataflow = Paid::default();
    let order = VisitOrder::ReversePostorder;
    SPENT.with(|spent| spent.set(0));
    let fixpoint = solve::solve(program, order, &mut dataflow, &mut sets).expect("no ceiling");
    SPENT.with(|spent| spent.set(0));
    let mut paid = Paid::default();
    let solved = solved(program, &fixpoint, &sets);
    let notes = notes_of(sample);
    let events = events::read(program, solved, &notes, &[], &[], &mut paid).expect("no ceiling");
    let done = SPENT.with(|spent| spent.get());
    assert!(done <= paid.units, "{done} > {}", paid.units);
    let steps = |(block, state): (&solve::Block, &State)| match state.reached() {
        true => u64::from(block.ops),
        false => 0,
    };
    let steps: u64 = program.blocks.iter().zip(&fixpoint.entry).map(steps).sum();
    assert!(
        done + 8 * steps <= paid.units,
        "{done} {steps} {}",
        paid.units
    );
    assert_eq!(paid.held, events::most_bytes(program, solved));
    // The replay has two lists of the positions while an operation rewrites one.
    let lists = fixpoint.entry.iter().map(State::heap_bytes).max();
    assert!(events.heap_bytes() + 2 * lists.unwrap_or(0) + RANK_SPAN as u64 <= paid.held);
    (dataflow.units, paid.units)
}

/// `size` rounds over `keys` positions, `apart` bytes from one another, with the frame out.
fn many_positions(size: usize, keys: i32, apart: i32) -> Sample {
    let mut code: Vec<Vec<u8>> = vec![vec![0x55], vec![0x89, 0xe5]];
    let place = |op: u8, key: i32| {
        let offset = -apart * (1 + key);
        [&[op, 0x85][..], &offset.to_le_bytes()].concat()
    };
    code.push(vec![0x89, 0x2b]); // mov [ebx], ebp
    for round in 0..size {
        for key in 0..keys {
            // mov [ebp+offset], eax; push [ebp+offset]; mov [ebx], ecx
            code.push(place(0x89, key));
            let other = (key + round as i32) % keys;
            let offset = -apart * (1 + other);
            code.push([&[0xff, 0xb5][..], &offset.to_le_bytes()].concat());
            code.push(vec![0x58]);
            if key % 16 == 0 {
                code.push(vec![0x89, 0x0b]);
            }
        }
    }
    build(&[code], &[vec![]], vec![])
}

/// The events cost at most the ceiling of the dataflow and the table of the ranks, whenever the
/// dataflow is within its own, for positions close together and far apart, in two sizes.
#[test]
fn the_work_of_the_events_is_linear_and_bounded() {
    let mut random = super::interpreter::Random(0x2f8c_61d5_0b9e_7a34);
    let mut most = 0.0f64;
    let mut within = 0;
    let mut check = |sample: &Sample, table: usize| {
        let ops = sample.program.ops.len() as u64;
        let (dataflow, events) = work_of(sample);
        assert!(events <= dataflow + table as u64, "{events} {dataflow}");
        if dataflow <= work_ceiling(ops) {
            within += 1;
            let bound = work_ceiling(ops) + (RANK_SPAN + MAX_KEYS) as u64;
            assert!(events <= bound, "{events} of {ops}");
            most = most.max(events as f64 / bound as f64);
        }
        events
    };
    for _ in 0..1_500 {
        let sample = super::interpreter::random_sample(&mut random);
        check(&sample, RANK_SPAN + MAX_KEYS);
    }
    let most_keys = MAX_KEYS as i32;
    // The positions of the last two span more offsets than the table has, so that every lookup
    // is a search and there is no table to pay.
    let mut whole = Vec::new();
    for (keys, apart) in [(4, 4), (100, 4), (most_keys, 4), (100, 64), (most_keys, 64)] {
        let table = if apart == 4 { RANK_SPAN + MAX_KEYS } else { 0 };
        let sizes = [4, 8, 16].map(|size| many_positions(size, keys, apart));
        let [once, twice, four] = sizes.each_ref().map(|sample| check(sample, table));
        whole.push(four);
        let ops = sizes[2].program.ops.len();
        eprintln!("{keys} positions {apart} apart, {four} for {ops} operations");
        // Twice the rounds cost at most twice as much, apart from what the start costs.
        let (first, second) = (twice - once, four - twice);
        let linear = second * 20 <= 2 * first * 21;
        assert!(linear, "{keys} {apart}, {once} {twice} {four}");
    }
    // The table spares the searches.
    assert!(whole[1] < whole[3] && whole[2] < whole[4], "{whole:?}");
    eprintln!("at most {most:.3} of the bound in {within} flows");
    assert!(within > 1_000);
}

/// A quota stops the pass before it does any work past it.
#[test]
fn a_quota_stops_the_events_whole() {
    let sample = many_positions(2, 20, 4);
    let mut sets = Sets::default();
    let fixpoint = solve_sample(&sample.program, &mut sets);
    let notes = notes_of(&sample);
    let read = |ceiling| {
        SPENT.with(|spent| spent.set(0));
        let mut meter = Paid {
            ceiling,
            ..Paid::default()
        };
        let solved = solved(&sample.program, &fixpoint, &sets);
        let result = events::read(&sample.program, solved, &notes, &[], &[], &mut meter);
        assert!(SPENT.with(|spent| spent.get()) <= meter.units);
        (result.is_ok(), meter.units)
    };
    let (whole, units) = read(None);
    assert!(whole);
    for ceiling in (0..units).step_by(7) {
        assert!(!read(Some(ceiling)).0, "{ceiling} of {units}");
    }
    assert_eq!(read(Some(units)), (true, units));
}
