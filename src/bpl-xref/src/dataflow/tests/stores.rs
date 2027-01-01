//! What a write leaves behind when the address that places it rests on a hypothesis.

use super::super::domain::{self, EAX, EBP, EBX, ECX, EDX, ESI, ESP, Kind, OriginKind, Value};
use super::super::effects::{CallFlow, CallSummary, Preservation, StackDelta};
use super::super::hypotheses::{Hypothesis, HypothesisSet};
use super::super::left::{Left, Put, Received, Write};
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
        caller_frame: false,
        proof: HypothesisSet::EMPTY,
        left: crate::dataflow::Left::NOTHING,
        may: crate::dataflow::MayLeave::NOTHING,
        writes_nothing: false,
        moves_stack: false,
        gives_eax: crate::dataflow::GivesBack::Unknown,
        uses: GprMask(0),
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

/// What [`Hypothesis::PrivateFrame`] says does not happen. The carry copies an address of the frame
/// bit by bit, and the engine takes the copy for no address of the frame. The processor gives 5 in
/// ECX here.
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
    let private = HypothesisSet::of(Hypothesis::PrivateFrame);
    assert_eq!(state.reg(ECX), Value::constant(1).assuming(private));
}

/// The same limit through the status word of the FPU, 16 bits at a time.
#[test]
fn an_address_copied_through_the_status_word_is_the_known_limit() {
    let keys = [-28, -24];
    let none = callee(Preservation::Assumed, HypothesisSet::EMPTY);
    let mut state = State::entry();
    let code: [&[u8]; 6] = [
        &[0x83, 0xec, 0x1c],       // sub esp, 28
        &[0x31, 0xc0],             // xor eax, eax
        &[0x8d, 0x0c, 0x24],       // lea ecx, [esp]
        &[0x89, 0x4c, 0x24, 0x04], // mov [esp+4], ecx
        &[0xd9, 0x24, 0x24],       // fldenv [esp]
        &[0xdf, 0xe0],             // fnstsw ax
    ];
    run(&mut state, &code, none, &keys);
    assert!(state.slot(1, &keys).may_be_frame());
    assert!(!state.reg(EAX).may_be_frame());
}

/// XMM registers, MXCSR, the address of an operand of the FPU, the rights of the protection
/// keys and the address of a profiling block may hold a frame address or a part of one, and the
/// decoder does not list that the instructions that save them read them.
#[test]
fn the_saved_state_of_the_processor_may_hold_a_frame_address() {
    let keys = [-600, -8, -4];
    let none = callee(Preservation::Assumed, HypothesisSet::EMPTY);
    for bytes in [
        &[0x0f, 0xae, 0x03][..], // fxsave [ebx]
        &[0x0f, 0xae, 0x23],     // xsave [ebx]
        &[0x0f, 0xc7, 0x23],     // xsavec [ebx]
        &[0x0f, 0xae, 0x33],     // xsaveopt [ebx]
        &[0xd9, 0x33],           // fnstenv [ebx], 28 and 14 bytes
        &[0x66, 0xd9, 0x33],
        &[0xdd, 0x33], // fnsave [ebx], 108 and 94 bytes
        &[0x66, 0xdd, 0x33],
        &[0x0f, 0xae, 0x1b],       // stmxcsr [ebx]
        &[0xc5, 0xf8, 0xae, 0x1b], // vstmxcsr [ebx]
    ] {
        let mut state = State::entry();
        state.regs[usize::from(EBX)] = Value::constant(0x40_2000);
        // mov eax, [ebx+20]
        run(&mut state, &[bytes, &[0x8b, 0x43, 20]], none, &keys);
        assert!(state.escaped, "{bytes:02x?}");
        assert!(state.reg(EAX).may_be_frame(), "{bytes:02x?}");

        let mut state = State::entry();
        state.regs[usize::from(EBX)] = Value::entry(ESP, -600);
        state.set_slot(0, Value::constant(7), &keys);
        run(&mut state, &[bytes], none, &keys);
        assert!(state.slot(0, &keys).may_be_frame(), "{bytes:02x?}");
    }
    for (bytes, reg) in [
        (&[0x0f, 0x01, 0xee][..], EAX),         // rdpkru
        (&[0x8f, 0xe9, 0x78, 0x12, 0xca], EDX), // slwpcb edx
    ] {
        let mut state = State::entry();
        for at in [EAX, ECX, EDX] {
            state.regs[usize::from(at)] = Value::constant(0);
        }
        run(&mut state, &[bytes], none, &keys);
        assert!(state.reg(reg).may_be_frame(), "{bytes:02x?}");
    }
}

/// Any value that is no frame address, in the 32 bits or in the low 16 of a register whose high
/// half is zero.
fn unknown(word: bool) -> Kind {
    if word {
        Kind::Bits {
            mask: 0xffff_0000,
            value: 0,
        }
    } else {
        Kind::Top
    }
}

/// Without its feature a processor runs `rdsspd` as no operation, and `tzcnt` and `lzcnt` as
/// `bsf` and `bsr`, which keep the destination when the source is zero. An old processor may
/// keep the high half of the register of `sldt`.
#[test]
fn an_instruction_that_may_keep_its_destination_joins_the_old_value() {
    let none = callee(Preservation::Assumed, HypothesisSet::EMPTY);
    for bytes in [
        &[0xf3, 0x0f, 0x1e, 0xc9][..],   // rdsspd ecx
        &[0xf3, 0x0f, 0xbc, 0xc8],       // tzcnt ecx, eax
        &[0x66, 0xf3, 0x0f, 0xbc, 0xc8], // tzcnt cx, ax
        &[0xf3, 0x0f, 0xbd, 0xc8],       // lzcnt ecx, eax
        &[0x66, 0xf3, 0x0f, 0xbd, 0xc8], // lzcnt cx, ax
        &[0x0f, 0xbc, 0xc8],             // bsf ecx, eax
        &[0x66, 0x0f, 0xbc, 0xc8],       // bsf cx, ax
        &[0x0f, 0xbd, 0xc8],             // bsr ecx, eax
        &[0x66, 0x0f, 0xbd, 0xc8],       // bsr cx, ax
        &[0x0f, 0x00, 0xc1],             // sldt ecx
    ] {
        let after = |old: Value| {
            let mut state = State::entry();
            state.regs[usize::from(EAX)] = Value::constant(0);
            state.regs[usize::from(ECX)] = old;
            run(&mut state, &[bytes], none, &[]);
            state.reg(ECX)
        };
        assert!(after(Value::entry(ESP, -4)).may_be_frame(), "{bytes:02x?}");
        let found = after(Value::constant(5).assuming(BODY));
        assert_eq!(found.kind(), unknown(bytes[0] == 0x66), "{bytes:02x?}");
        assert_eq!(found.hypotheses(), BODY, "{bytes:02x?}");
    }
}

/// The manual leaves these results undefined, so the engine states no value for them.
#[test]
fn an_undefined_result_is_no_known_value() {
    let none = callee(Preservation::Assumed, HypothesisSet::EMPTY);
    for bytes in [
        &[0x66, 0x0f, 0xc9][..],       // bswap cx
        &[0x66, 0x0f, 0xa4, 0xc1, 17], // shld cx, ax, 17
        &[0x66, 0x0f, 0xac, 0xc1, 17], // shrd cx, ax, 17
        &[0x66, 0x0f, 0xa5, 0xc1],     // shld cx, ax, cl
        &[0x66, 0x0f, 0xad, 0xc1],     // shrd cx, ax, cl
    ] {
        let mut state = State::entry();
        state.regs[usize::from(EAX)] = Value::constant(0);
        state.regs[usize::from(ECX)] = Value::constant(17);
        run(&mut state, &[bytes], none, &[]);
        // bswap may change the high half too
        let word = bytes[2] != 0xc9;
        assert_eq!(state.reg(ECX).kind(), unknown(word), "{bytes:02x?}");
    }
}

/// Which arguments a callee reads rests on the count of bytes it removes, so the claim that it
/// received no frame address does too. When the callee removes 4 bytes more than the count, it
/// may return the address that the function pushed, or one that an earlier callee left in a
/// dword that no position covers, and the write through it changes the local.
#[test]
fn what_a_call_gives_back_lists_the_evidence_of_the_count() {
    let pushed: &[&[u8]] = &[
        &[0x83, 0xec, 4],    // sub esp, 4
        &[0x8d, 0x45, 0xfc], // lea eax, [ebp-4]
        &[0x50],             // push eax
        &[0x6a, 0],          // push 0
    ];
    let left: &[&[u8]] = &[
        &[0x83, 0xec, 8],                // sub esp, 8
        &[0xc7, 0x45, 0xfc, 0, 0, 0, 0], // mov dword [ebp-4], 0
    ];
    for (bytes, before, keys) in [
        (4, pushed, &[-20, -16, -12, -8, -4][..]),
        (0, left, &[-16, -8, -4]),
    ] {
        for (stack, wanted) in [
            (HypothesisSet::EMPTY, HypothesisSet::EMPTY),
            (MEASURED, MEASURED),
        ] {
            let wanted = wanted.with(Hypothesis::AbiAssumed);
            let summary = CallSummary {
                stack: StackDelta::CalleePops(bytes),
                ..callee(Preservation::BodyProven, stack)
            };
            let mut state = State::entry();
            // push ebp; mov ebp, esp
            run(&mut state, &[&[0x55], &[0x89, 0xe5]], summary, keys);
            run(&mut state, before, summary, keys);
            let call: [&[u8]; 4] = [
                &[0x31, 0xc0],       // xor eax, eax
                &[0x31, 0xc9],       // xor ecx, ecx
                &[0x31, 0xd2],       // xor edx, edx
                &[0xe8, 0, 0, 0, 0], // call
            ];
            run(&mut state, &call, summary, keys);
            assert!(!state.escaped);
            assert_eq!(state.memory, wanted, "{bytes}");
            for reg in [EAX, ECX, EDX] {
                assert!(!state.reg(reg).may_be_frame());
                assert_eq!(state.reg(reg).hypotheses(), wanted, "{bytes} {reg}");
            }
            let write: [&[u8]; 3] = [
                &[0xc7, 0x45, 0xfc, 1, 0, 0, 0], // mov dword [ebp-4], 1
                &[0xc7, 0x00, 5, 0, 0, 0],       // mov dword [eax], 5
                &[0x8b, 0x55, 0xfc],             // mov edx, [ebp-4]
            ];
            run(&mut state, &write, summary, keys);
            assert_eq!(
                state.reg(EDX),
                Value::constant(1).assuming(wanted.with(Hypothesis::PrivateFrame)),
                "{bytes}"
            );
        }
    }
}

/// Whether a position is still above ESP rests on the hypotheses of ESP, which its value does
/// not list. The next `push` or `call`, which would write there, makes it list them.
#[test]
fn a_push_or_a_call_after_a_measured_count_marks_the_positions_that_stay() {
    let keys = [-16, -12, -8, -4];
    let call: &[u8] = &[0xe8, 0, 0, 0, 0];
    let summary = callee(Preservation::BodyProven, MEASURED);
    let mut state = State::entry();
    let code: [&[u8]; 9] = [
        &[0x55],          // push ebp
        &[0x89, 0xe5],    // mov ebp, esp
        &[0x83, 0xec, 8], // sub esp, 8
        &[0x31, 0xc0],    // xor eax, eax
        &[0x31, 0xc9],    // xor ecx, ecx
        &[0x31, 0xd2],    // xor edx, edx
        call,
        &[0xc7, 0x45, 0xf8, 2, 0, 0, 0], // mov dword [ebp-8], 2
        &[0xc7, 0x45, 0xfc, 3, 0, 0, 0], // mov dword [ebp-4], 3
    ];
    run(&mut state, &code, summary, &keys);
    // add esp, 4
    run(&mut state, &[&[0x83, 0xc4, 4]], summary, &keys);
    assert_eq!(state.slot(2, &keys), Value::constant(3));
    for next in [&[0x6a, 0][..], call] {
        let mut after = state.clone();
        // push 0, or a callee that removes nothing on proof of its body
        run(
            &mut after,
            &[next],
            callee(Preservation::BodyProven, HypothesisSet::EMPTY),
            &keys,
        );
        assert!(
            after
                .slot(2, &keys)
                .hypotheses()
                .contains(Hypothesis::RtlMeasured),
            "{next:02x?}"
        );
    }
}

/// A body that writes a saved register on some paths only leaves its old value on the others,
/// so a frame address there stays possible, under what the old value rests on. The callee
/// receives EAX, ECX and EDX, so there a frame address already makes the frame escape.
#[test]
fn a_destroyed_register_may_hold_its_old_value() {
    let keys = [-8, -4];
    let summary = CallSummary {
        clobbers: GprMask(0xbf),
        ..callee(Preservation::Assumed, HypothesisSet::EMPTY)
    };
    let abi = HypothesisSet::of(Hypothesis::AbiAssumed);
    let after = |reg: u8, old: Value| {
        let mut state = State::entry();
        for at in [EAX, EBX, ECX, EDX, ESI, domain::EDI, EBP] {
            state.regs[usize::from(at)] = Value::constant(0);
        }
        state.regs[usize::from(reg)] = old;
        // push 1; push 0; call
        let code: [&[u8]; 3] = [&[0x6a, 1], &[0x6a, 0], &[0xe8, 0, 0, 0, 0]];
        run(&mut state, &code, summary, &keys);
        state
    };
    for reg in [EBX, ESI, domain::EDI, EBP] {
        let state = after(reg, Value::entry(ESP, -4).assuming(BODY));
        assert_eq!(state.reg(reg), Value::top_f(abi.union(BODY)), "{reg}");
        assert!(!state.escaped, "{reg}");
        assert_eq!(state.slot(1, &keys).kind(), Kind::Const(1), "{reg}");
        // a value that is no frame address stays none, under what says so
        let state = after(reg, Value::constant(5).assuming(MEASURED));
        assert_eq!(state.reg(reg), Value::top(abi.union(MEASURED)), "{reg}");
    }
    for reg in [EAX, ECX, EDX] {
        let state = after(reg, Value::entry(ESP, -4).assuming(BODY));
        assert!(state.escaped, "{reg}");
        for at in [EAX, ECX, EDX] {
            assert!(state.reg(at).may_be_frame(), "{reg} {at}");
            assert!(
                state
                    .reg(at)
                    .hypotheses()
                    .contains(Hypothesis::AbiBodyUnderAbi)
            );
        }
        assert!(state.slot(1, &keys).may_be_frame(), "{reg}");
    }
}

/// What a callee leaves by an address that rests on a hypothesis is a store under it, when every
/// position rests on the same after the call. By an address that rests on anything else it leaves
/// nothing.
#[test]
fn what_a_callee_leaves_lists_what_its_address_rests_on() {
    let keys = [-12, -10, -4];
    let write = Write {
        disp: 0,
        size: 4,
        value: Some(Put::Number(5)),
        ..Write::default()
    };
    let left = Left::of(Received::Register(EBP), &[write], false);
    let shared = HypothesisSet::of(Hypothesis::AbiAssumed).with(Hypothesis::PrivateFrame);
    for (rests, number) in [
        (HypothesisSet::EMPTY, true),
        (shared, true),
        (MEASURED, true),
        (BODY, false),
        (HypothesisSet::of(Hypothesis::NoAlias), false),
    ] {
        let mut state = State::entry();
        state.regs[usize::from(ESP)] = Value::entry(ESP, -16);
        state.regs[usize::from(EBP)] = Value::entry(ESP, -12).assuming(rests);
        for (index, value) in [1, 2, 3].into_iter().enumerate() {
            state.set_slot(index, Value::constant(value), &keys);
        }
        let callee = CallSummary {
            left,
            ..callee(Preservation::BodyProven, MEASURED)
        };
        run(&mut state, &[&[0xe8, 0, 0, 0, 0]], callee, &keys);
        let [written, over, other] = [0, 1, 2].map(|index| state.slot(index, &keys));
        let all = shared.union(MEASURED);
        assert_eq!(other, Value::constant(3).assuming(all), "{rests:?}");
        if number {
            assert_eq!(written, Value::constant(5).assuming(rests));
            assert_eq!(over, Value::top(all));
        } else {
            assert_eq!(written, Value::constant(1).assuming(all));
            assert_eq!(over, Value::constant(2).assuming(all));
        }
    }
}

/// The address that a callee receives in an argument is read by the ESP of the call.
#[test]
fn what_a_callee_leaves_by_an_argument_lists_what_the_stack_pointer_rests_on() {
    let keys = [-16, -12];
    let write = Write {
        disp: 0,
        size: 4,
        value: Some(Put::Number(5)),
        ..Write::default()
    };
    let mut state = State::entry();
    state.regs[usize::from(ESP)] = Value::entry(ESP, -16).assuming(BODY);
    state.set_slot(0, Value::entry(ESP, -12), &keys);
    let callee = CallSummary {
        left: Left::of(Received::Argument(4), &[write], false),
        ..callee(Preservation::BodyProven, HypothesisSet::EMPTY)
    };
    run(&mut state, &[&[0xe8, 0, 0, 0, 0]], callee, &keys);
    assert_eq!(state.slot(1, &keys), Value::constant(5).assuming(BODY));
}

/// What a callee received and leaves on some paths, with a number on the others, is no value that the
/// caller has there. It is what was there when that is what the caller passes.
#[test]
fn what_a_callee_leaves_on_some_paths_is_not_known() {
    let keys = [-12];
    let left = |or_other| {
        let write = Write {
            disp: 0,
            size: 4,
            value: Some(Put::Received(Received::Register(EDX), 0)),
            or_other,
        };
        Left::of(Received::Register(EBP), &[write], false)
    };
    let after = |or_other, passed| {
        let mut state = State::entry();
        state.regs[usize::from(ESP)] = Value::entry(ESP, -16);
        state.regs[usize::from(EBP)] = Value::entry(ESP, -12);
        state.regs[usize::from(EDX)] = Value::constant(passed);
        state.set_slot(0, Value::constant(1), &keys);
        let callee = CallSummary {
            left: left(or_other),
            ..callee(Preservation::BodyProven, HypothesisSet::EMPTY)
        };
        run(&mut state, &[&[0xe8, 0, 0, 0, 0]], callee, &keys);
        state.slot(0, &keys).kind()
    };
    assert_eq!(after(false, 5), Kind::Const(5));
    assert!(matches!(after(true, 5), Kind::Top));
    for or_other in [false, true] {
        assert_eq!(after(or_other, 1), Kind::Const(1));
    }
}

/// What a callee leaves where its paths differ is another value when the caller knows each one and
/// none is what was there. A value inside bytes of which only the change is told is told apart.
#[test]
fn a_callee_leaves_every_value_of_a_place() {
    let keys = [-20, -16, -12];
    let from = |reg, or_other| Write {
        disp: 4,
        size: 4,
        value: Some(Put::Received(Received::Register(reg), 0)),
        or_other,
    };
    let around = Write {
        disp: 0,
        size: 12,
        ..Write::default()
    };
    let after = |writes: &[Write], edx, ebx| {
        let mut state = State::entry();
        state.regs[usize::from(ESP)] = Value::entry(ESP, -24);
        state.regs[usize::from(EBP)] = Value::entry(ESP, -20);
        state.regs[usize::from(EDX)] = edx;
        state.regs[usize::from(EBX)] = ebx;
        for slot in 0..keys.len() {
            state.set_slot(slot, Value::constant(1), &keys);
        }
        let callee = CallSummary {
            left: Left::of(Received::Register(EBP), writes, false),
            ..callee(Preservation::BodyProven, HypothesisSet::EMPTY)
        };
        run(&mut state, &[&[0xe8, 0, 0, 0, 0]], callee, &keys);
        [0, 1, 2].map(|slot| state.slot(slot, &keys).kind())
    };
    let [one, five, six] = [1, 5, 6].map(Value::constant);
    let unknown = Value::entry(ESI, 0);
    let both = [from(EDX, true), from(EBX, true)];
    let [kept, other] = [Kind::Const(1), Kind::Top];
    assert_eq!(after(&both, five, six), [kept, other, kept]);
    for (edx, ebx) in [(five, one), (one, five), (five, unknown), (unknown, five)] {
        assert_eq!(after(&both, edx, ebx), [kept; 3]);
        let writes = [around, both[0], both[1]];
        assert_eq!(after(&writes, edx, ebx), [other, kept, other]);
    }
    let writes = [around, from(EDX, false)];
    assert_eq!(after(&writes, five, six), [other, Kind::Const(5), other]);
    assert_eq!(after(&writes, one, six), [other, kept, other]);
}

/// The dwords with a value are told apart from the bytes around them, each byte once.
#[test]
fn what_is_left_around_the_values_is_told_once() {
    let value = |disp, value| Write {
        disp,
        size: 4,
        value: Some(value),
        or_other: false,
    };
    let bytes = |disp, size| Write {
        disp,
        size,
        ..Write::default()
    };
    let number = value(0, Put::Number(7));
    let given = value(8, Put::Received(Received::Register(EDX), 0));
    let parts = |writes: &[Write]| {
        let left = Left::of(Received::Register(EBP), writes, false);
        let parts = left.parts(&mut |_| Ok(())).unwrap();
        let parts: Vec<Write> = parts.places().flatten().copied().collect();
        assert!(parts.len() <= left.most_parts());
        parts
    };
    let around = [bytes(-4, 4), bytes(4, 4), bytes(12, 4)];
    assert_eq!(
        parts(&[number, bytes(-4, 20), given, bytes(40, 3)]),
        [number, around[0], around[1], around[2], given, bytes(40, 3)]
    );
    // Nothing is around one that ends or starts with a value.
    assert_eq!(parts(&[number, bytes(0, 4)]), [number]);
    assert_eq!(parts(&[number, given]), [number, given]);
}
