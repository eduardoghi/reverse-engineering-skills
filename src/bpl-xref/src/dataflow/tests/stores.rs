//! What a write leaves behind when the address that places it rests on a hypothesis.

use super::super::domain::{self, EAX, EBP, EBX, ECX, EDX, ESI, ESP, Kind, OriginKind, Value};
use super::super::effects::{CallFlow, CallSummary, Preservation, StackDelta};
use super::super::hypotheses::{Hypothesis, HypothesisSet};
use super::super::state::State;
use super::super::transfer;
use super::lattice::op;
use crate::x86::GprMask;

const BODY: HypothesisSet = HypothesisSet::of(Hypothesis::AbiBodyUnderAbi);
const MEASURED: HypothesisSet = HypothesisSet::of(Hypothesis::RtlMeasured);

/// A call that keeps every saved register on `evidence` and removes no argument, a count that
/// rests on `stack`.
fn callee(evidence: Preservation, stack: HypothesisSet) -> CallSummary {
    CallSummary {
        clobbers: GprMask(0b1101),
        result: GprMask(1),
        preserved: [EBX, ESI, domain::EDI, EBP].map(|reg| (reg, evidence)),
        stack: StackDelta::CalleePops(0),
        flow: CallFlow::Returns,
        stack_hypotheses: stack,
    }
}

fn run(state: &mut State, code: &[&[u8]], callee: CallSummary, keys: &[i32]) {
    for bytes in code {
        transfer::apply_test(state, &op(bytes), 0x1000, &[callee], keys);
    }
}

/// A callee that gives EBP back 8 bytes lower makes `mov [ebp-4], 1` overwrite `[esp]`, so what
/// `[esp]` gives lists the evidence that EBP is kept.
#[test]
fn a_write_through_a_kept_frame_pointer_marks_the_other_positions() {
    let keys = [-12, -8, -4, 4];
    let mut state = State::entry();
    let code: [&[u8]; 6] = [
        &[0x55],                               // push ebp
        &[0x89, 0xe5],                         // mov ebp, esp
        &[0x83, 0xec, 0x08],                   // sub esp, 8
        &[0xe8, 0, 0, 0, 0],                   // call
        &[0xc7, 0x04, 0x24, 7, 0, 0, 0],       // mov dword [esp], 7
        &[0xc7, 0x44, 0x24, 0x0c, 5, 0, 0, 0], // mov dword [esp+12], 5
    ];
    run(
        &mut state,
        &code,
        callee(Preservation::BodyProvenUnderAbi, HypothesisSet::EMPTY),
        &keys,
    );
    assert_eq!(state.slot(0, &keys), Value::constant(7));
    // mov dword [ebp-4], 1
    let write: &[u8] = &[0xc7, 0x45, 0xfc, 1, 0, 0, 0];
    run(
        &mut state,
        &[write, &[0x8b, 0x04, 0x24]],
        callee(Preservation::Assumed, HypothesisSet::EMPTY),
        &keys,
    );
    assert_eq!(state.reg(EAX), Value::constant(7).assuming(BODY));
    assert_eq!(state.slot(1, &keys), Value::constant(1).assuming(BODY));
    for index in 0..keys.len() {
        assert!(
            state
                .slot(index, &keys)
                .hypotheses()
                .contains(Hypothesis::AbiBodyUnderAbi),
            "{index}"
        );
    }
}

/// `push` and the return address of a `call` are written through ESP, which rests on the count
/// of bytes that an earlier callee removes.
#[test]
fn a_push_marks_the_other_positions_with_what_the_stack_pointer_rests_on() {
    let keys = [-16, -12, -8, -4];
    let filled = || {
        let mut state = State::entry();
        let code: [&[u8]; 7] = [
            &[0x55],                         // push ebp
            &[0x89, 0xe5],                   // mov ebp, esp
            &[0x6a, 0],                      // push 0
            &[0x6a, 0],                      // push 0
            &[0xe8, 0, 0, 0, 0],             // call
            &[0xc7, 0x45, 0xf8, 8, 0, 0, 0], // mov dword [ebp-8], 8
            &[0xc7, 0x45, 0xfc, 9, 0, 0, 0], // mov dword [ebp-4], 9
        ];
        run(
            &mut state,
            &code,
            callee(Preservation::BodyProven, MEASURED),
            &keys,
        );
        assert_eq!(state.slot(2, &keys), Value::constant(9));
        state
    };
    for bytes in [
        &[0x6a, 1][..],                  // push 1
        &[0x66, 0x6a, 1],                // push word 1
        &[0x9c],                         // pushfd
        &[0xff, 0x75, 0xfc],             // push dword [ebp-4]
        &[0xc7, 0x04, 0x24, 1, 0, 0, 0], // mov dword [esp], 1
        &[0xe8, 0, 0, 0, 0],             // call
    ] {
        let mut state = filled();
        run(
            &mut state,
            &[bytes],
            callee(Preservation::BodyProven, HypothesisSet::EMPTY),
            &keys,
        );
        let local = state.slot(2, &keys);
        assert_eq!(local.kind(), Kind::Const(9), "{bytes:02x?}");
        assert!(
            local.hypotheses().contains(Hypothesis::RtlMeasured),
            "{bytes:02x?} {local:?}"
        );
    }
}

/// A value that is no frame address only under a hypothesis, stored through an address that
/// rests on another one, is a frame address at an unknown place when both are false.
#[test]
fn a_write_through_an_assumed_address_marks_the_memory_with_it() {
    let keys = [-8, -4];
    let loaded = |stored: Value, at: Value| {
        let mut state = State::entry();
        state.regs[usize::from(EBP)] = at;
        state.regs[usize::from(EDX)] = stored;
        state.regs[usize::from(EBX)] = Value::constant(0x40_2000);
        // mov [ebp], edx; mov eax, [ebx]
        run(
            &mut state,
            &[&[0x89, 0x55, 0], &[0x8b, 0x03]],
            callee(Preservation::Assumed, HypothesisSet::EMPTY),
            &keys,
        );
        let eax = state.reg(EAX);
        assert!(matches!(
            eax.kind(),
            Kind::Origin {
                kind: OriginKind::Load,
                frame: false,
                ..
            }
        ));
        eax.hypotheses()
    };
    let at = Value::entry(ESP, -8);
    let top = Value::top(MEASURED);
    assert_eq!(loaded(top, at.assuming(BODY)), BODY);
    // one of the two is enough to know the memory
    assert_eq!(loaded(top, at), HypothesisSet::EMPTY);
    assert_eq!(
        loaded(Value::constant(1), at.assuming(BODY)),
        HypothesisSet::EMPTY
    );
    // a frame address under no hypothesis needs only the address
    assert_eq!(loaded(Value::entry(ESP, 0), at.assuming(BODY)), BODY);
}

/// `clzero` clears the aligned line that holds its address, which may start below it, so every
/// position becomes unknown, also when the address is an object of the caller, above the frame.
#[test]
fn a_line_cleared_by_its_address_reaches_every_position() {
    let keys = [-64, -12, -8, -4, 4];
    for at in [
        Value::entry(ESP, -8),
        Value::entry(ESP, 32),
        Value::entry(EBX, 0),
        Value::top(HypothesisSet::EMPTY),
    ] {
        for bytes in [&[0x0f, 0x01, 0xfc][..], &[0x67, 0x0f, 0x01, 0xfc]] {
            let mut state = State::entry();
            state.regs[usize::from(ESP)] = Value::entry(ESP, -64);
            state.regs[usize::from(EAX)] = at;
            for index in 0..keys.len() {
                state.set_slot(index, Value::constant(7), &keys);
            }
            run(
                &mut state,
                &[bytes],
                callee(Preservation::Assumed, HypothesisSet::EMPTY),
                &keys,
            );
            for index in 0..keys.len() {
                let kind = state.slot(index, &keys).kind();
                assert!(
                    matches!(kind, Kind::Top | Kind::TopF),
                    "{at:?} {index} {kind:?}"
                );
            }
        }
    }
}

/// The known limit of the README. The carry copies an address of the frame bit by bit, and the
/// engine takes the copy for no address of the frame. The processor gives 5 in ECX here.
#[test]
fn an_address_copied_through_the_carry_is_the_known_limit() {
    let keys = [-8, -4];
    let none = callee(Preservation::Assumed, HypothesisSet::EMPTY);
    let mut state = State::entry();
    let start: [&[u8]; 4] = [
        &[0x83, 0xec, 0x08],             // sub esp, 8
        &[0xc7, 0x04, 0x24, 1, 0, 0, 0], // mov dword [esp], 1
        &[0x8d, 0x0c, 0x24],             // lea ecx, [esp]
        &[0x31, 0xc0],                   // xor eax, eax
    ];
    run(&mut state, &start, none, &keys);
    for _ in 0..32 {
        // add ecx, ecx; adc eax, eax
        run(&mut state, &[&[0x01, 0xc9], &[0x11, 0xc0]], none, &keys);
    }
    assert!(!state.reg(EAX).may_be_frame());
    // mov dword [eax], 5; mov ecx, [esp]
    run(
        &mut state,
        &[&[0xc7, 0x00, 5, 0, 0, 0], &[0x8b, 0x0c, 0x24]],
        none,
        &keys,
    );
    assert_eq!(state.reg(ECX), Value::constant(1));
}
