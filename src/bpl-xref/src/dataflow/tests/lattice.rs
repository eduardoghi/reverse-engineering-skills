//! The domain is a lattice of finite height, and every transfer is monotone.

use super::super::domain::{
    self, EAX, EBP, EBX, ECX, EDX, ESP, GPRS, Kind, OriginKind, VALUE_HEIGHT, Value,
};
use super::super::effects::{CallFlow, CallSummary, ConservativeEffects, Preservation, StackDelta};
use super::super::hypotheses::{Hypothesis, HypothesisSet};
use super::super::sample;
use super::super::solve::xorshift;
use super::super::state::{MAX_KEYS, State};
use super::super::transfer::{self, Mem, Op, Place};
use crate::Va;
use crate::semantics::ops;
use crate::x86::{GprMask, decode_bytes};

pub(super) fn op(bytes: &[u8]) -> Op {
    let instruction = decode_bytes(bytes, Va(0x40_1000)).expect("valid instruction");
    assert_eq!(usize::from(instruction.len), bytes.len(), "{bytes:02x?}");
    transfer::lower(&instruction, || 0)
}

#[test]
fn values_states_and_operations_stay_small() {
    assert_eq!(size_of::<Value>(), 12);
    assert!(size_of::<State>() <= 128, "{}", size_of::<State>());
    assert!(size_of::<Op>() <= 32, "{}", size_of::<Op>());
}

#[test]
fn bits_are_normalized() {
    assert_eq!(
        Value::new(Kind::Bits { mask: 0, value: 5 }, HypothesisSet::EMPTY).kind(),
        Kind::Top
    );
    assert_eq!(
        Value::new(
            Kind::Bits {
                mask: u32::MAX,
                value: 5
            },
            HypothesisSet::EMPTY
        )
        .kind(),
        Kind::Const(5)
    );
    assert_eq!(
        Value::new(
            Kind::Bits {
                mask: 0xff,
                value: 0x1234
            },
            HypothesisSet::EMPTY
        )
        .kind(),
        Kind::Bits {
            mask: 0xff,
            value: 0x34
        }
    );
    let bot = Value::new(Kind::Bot, HypothesisSet::ALL);
    assert_eq!(bot, Value::BOT);
    assert_eq!(bot.assuming(HypothesisSet::ALL), Value::BOT);
}

/// Join is commutative, associative, idempotent and the least upper bound,
/// with hypotheses, and the order agrees with it.
#[test]
fn join_is_a_least_upper_bound() {
    let mut random = 0x9e37_79b9_7f4a_7c15;
    let mut values = vec![Value::BOT];
    for _ in 0..96 {
        values.push(sample::value(&mut random));
    }
    for _ in 0..60_000 {
        let pick = |random: &mut u64| values[(xorshift(random) % values.len() as u64) as usize];
        let (a, b, c) = (pick(&mut random), pick(&mut random), pick(&mut random));
        let ab = a.join(b);
        assert_eq!(ab, b.join(a), "{a:?} {b:?}");
        assert_eq!(ab.join(c), a.join(b.join(c)), "{a:?} {b:?} {c:?}");
        assert_eq!(a.join(a), a);
        assert!(a.leq(ab) && b.leq(ab), "{a:?} {b:?} {ab:?}");
        assert_eq!(a.leq(b), ab == b, "{a:?} {b:?}");
        assert_eq!(ab.hypotheses(), a.hypotheses().union(b.hypotheses()));
        // Least. Every upper bound of both is above the join.
        if a.leq(c) && b.leq(c) {
            assert!(ab.leq(c), "{a:?} {b:?} {c:?}");
        }
        assert!(Value::BOT.leq(a));
        assert_eq!(Value::BOT.join(a), a);
    }
}

/// A frame address joined with anything else is `TopF`, and `Top` and
/// `Bits` never hold one.
#[test]
fn frame_addresses_only_join_to_any_value() {
    let frame = Value::entry(ESP, -8);
    for other in [
        Value::constant(4),
        Value::entry(EAX, 0),
        Value::entry(ESP, -4),
        Value::new(Kind::Top, HypothesisSet::EMPTY),
        Value::new(
            Kind::Bits {
                mask: 0xff00,
                value: 0,
            },
            HypothesisSet::EMPTY,
        ),
    ] {
        assert_eq!(frame.join(other).kind(), Kind::TopF, "{other:?}");
    }
    assert!(!Value::entry(ESP, 0).leq(Value::new(Kind::Top, HypothesisSet::EMPTY)));
    assert!(Value::entry(EBP, 0).leq(Value::new(Kind::Top, HypothesisSet::EMPTY)));
}

/// No chain of strict rises of one value is longer than `VALUE_HEIGHT`, and
/// the longest one reaches it.
#[test]
fn values_rise_at_most_their_height() {
    let mut random = 7u64;
    for _ in 0..2_000 {
        let mut value = Value::BOT;
        let mut rises = 0;
        for _ in 0..200 {
            let next = value.join(sample::value(&mut random));
            if next != value {
                rises += 1;
                value = next;
            }
        }
        assert!(rises <= VALUE_HEIGHT, "{rises}");
    }
    // Bot, Const, sets of two to four numbers, 29 masks of Bits from 29 bits
    // down to one, Top, TopF, and the seven hypotheses one at a time.
    let mut chain = vec![Value::BOT, Value::constant(0)];
    for count in 2..=4 {
        chain.push((1..count).fold(Value::constant(0), |set, c| set.join(Value::constant(c))));
    }
    for bits in 3..32 {
        chain.push(Value::new(
            Kind::Bits {
                mask: u32::MAX << bits,
                value: 0,
            },
            HypothesisSet::EMPTY,
        ));
    }
    chain.push(Value::new(Kind::Top, HypothesisSet::EMPTY));
    chain.push(Value::top_f(HypothesisSet::EMPTY));
    let mut set = HypothesisSet::EMPTY;
    for hypothesis in Hypothesis::ALL {
        set = set.with(hypothesis);
        chain.push(Value::top_f(set));
    }
    for pair in chain.windows(2) {
        assert!(pair[0].leq(pair[1]) && pair[0] != pair[1], "{pair:?}");
    }
    assert_eq!(chain.len() as u32 - 1, VALUE_HEIGHT);
}

/// One instruction of each form that the transfer models, and some that it
/// leaves to the generic rule.
pub(super) fn catalog() -> Vec<Vec<u8>> {
    let mut forms: Vec<Vec<u8>> = vec![
        vec![0xb8, 0x78, 0x56, 0x34, 0x12],    // mov eax, 0x12345678
        vec![0x89, 0xd8],                      // mov eax, ebx
        vec![0x89, 0xe5],                      // mov ebp, esp
        vec![0x89, 0xec],                      // mov esp, ebp
        vec![0x8b, 0x45, 0xf8],                // mov eax, [ebp-8]
        vec![0x89, 0x45, 0xf8],                // mov [ebp-8], eax
        vec![0xb0, 0x05],                      // mov al, 5
        vec![0xb4, 0x05],                      // mov ah, 5
        vec![0x66, 0xb8, 0x34, 0x12],          // mov ax, 0x1234
        vec![0x88, 0xe0],                      // mov al, ah
        vec![0x88, 0xc4],                      // mov ah, al
        vec![0x8a, 0x03],                      // mov al, [ebx]
        vec![0x01, 0xd8],                      // add eax, ebx
        vec![0x83, 0xc0, 0x08],                // add eax, 8
        vec![0x83, 0xe8, 0x08],                // sub eax, 8
        vec![0x29, 0xd8],                      // sub eax, ebx
        vec![0x29, 0xc0],                      // sub eax, eax
        vec![0x31, 0xc0],                      // xor eax, eax
        vec![0x31, 0xd8],                      // xor eax, ebx
        vec![0x83, 0xe0, 0xfc],                // and eax, -4
        vec![0x25, 0xff, 0x00, 0x00, 0x00],    // and eax, 0xff
        vec![0x83, 0xc8, 0x01],                // or eax, 1
        vec![0x09, 0xc0],                      // or eax, eax
        vec![0x21, 0xc0],                      // and eax, eax
        vec![0x83, 0xf0, 0x03],                // xor eax, 3
        vec![0x04, 0x05],                      // add al, 5
        vec![0x80, 0xec, 0x05],                // sub ah, 5
        vec![0x30, 0xc0],                      // xor al, al
        vec![0x40],                            // inc eax
        vec![0x48],                            // dec eax
        vec![0xf7, 0xd8],                      // neg eax
        vec![0xf7, 0xd0],                      // not eax
        vec![0xc1, 0xe0, 0x04],                // shl eax, 4
        vec![0xc1, 0xe8, 0x04],                // shr eax, 4
        vec![0xc1, 0xf8, 0x04],                // sar eax, 4
        vec![0xd3, 0xe0],                      // shl eax, cl
        vec![0xd1, 0xe0],                      // shl eax, 1
        vec![0xc0, 0xf8, 0x03],                // sar al, 3
        vec![0xc0, 0xfc, 0x03],                // sar ah, 3
        vec![0x66, 0xc1, 0xf8, 0x03],          // sar ax, 3
        vec![0x8d, 0x44, 0x24, 0x08],          // lea eax, [esp+8]
        vec![0x8d, 0x45, 0xf8],                // lea eax, [ebp-8]
        vec![0x8d, 0x04, 0x0b],                // lea eax, [ebx+ecx]
        vec![0x8d, 0x44, 0x8b, 0xf8],          // lea eax, [ebx+ecx*4-8]
        vec![0x8d, 0x04, 0x8d, 0x10, 0, 0, 0], // lea eax, [ecx*4+0x10]
        vec![0x0f, 0xb6, 0xc3],                // movzx eax, bl
        vec![0x0f, 0xb6, 0xc7],                // movzx eax, bh
        vec![0x0f, 0xbe, 0xc3],                // movsx eax, bl
        vec![0x0f, 0xb7, 0xc3],                // movzx eax, bx
        vec![0x0f, 0xbf, 0xc3],                // movsx eax, bx
        vec![0x0f, 0xb6, 0x03],                // movzx eax, byte [ebx]
        vec![0x66, 0x0f, 0xb6, 0xc3],          // movzx ax, bl
        vec![0x0f, 0x44, 0xc3],                // cmove eax, ebx
        vec![0x0f, 0x45, 0x03],                // cmovne eax, [ebx]
        vec![0x66, 0x0f, 0x44, 0xc3],          // cmove ax, bx
        vec![0x0f, 0x94, 0xc0],                // sete al
        vec![0x0f, 0x94, 0xc4],                // sete ah
        vec![0x87, 0xd8],                      // xchg eax, ebx
        vec![0x86, 0xe0],                      // xchg al, ah
        vec![0x87, 0x03],                      // xchg [ebx], eax
        vec![0x99],                            // cdq
        vec![0x50],                            // push eax
        vec![0x6a, 0x01],                      // push 1
        vec![0xff, 0x33],                      // push dword [ebx]
        vec![0x58],                            // pop eax
        vec![0x5c],                            // pop esp
        vec![0x8f, 0x03],                      // pop dword [ebx]
        vec![0x60],                            // pushad
        vec![0x61],                            // popad
        vec![0x9c],                            // pushfd
        vec![0x9d],                            // popfd
        vec![0x0f, 0xa0],                      // push fs
        vec![0x66, 0x0f, 0xa0],                // push fs, 16 bits
        vec![0x0f, 0xa1],                      // pop fs
        vec![0x66, 0x50],                      // push ax
        vec![0x66, 0x58],                      // pop ax
        vec![0xc9],                            // leave
        vec![0xc8, 0x08, 0x00, 0x00],          // enter 8, 0
        vec![0xc3],                            // ret
        vec![0xc2, 0x08, 0x00],                // ret 8
        vec![0xe8, 0, 0, 0, 0],                // call
        vec![0xff, 0xd0],                      // call eax
        vec![0xff, 0x15, 0, 0x20, 0x40, 0],    // call [0x402000]
        vec![0x0f, 0xaf, 0xc3],                // imul eax, ebx
        vec![0xf6, 0xe3],                      // mul bl
        vec![0xf7, 0xe3],                      // mul ebx
        vec![0xf7, 0xf3],                      // div ebx
        vec![0x98],                            // cwde
        vec![0x66, 0x98],                      // cbw
        vec![0x66, 0x99],                      // cwd
        vec![0x0f, 0xa3, 0x55, 0xf8],          // bt [ebp-8], edx
        vec![0x0f, 0xab, 0x55, 0xf8],          // bts [ebp-8], edx
        vec![0xf0, 0x0f, 0xb3, 0x14, 0x24],    // lock btr [esp], edx
        vec![0x66, 0x0f, 0xbb, 0x55, 0xf8],    // btc word [ebp-8], dx
        vec![0x0f, 0xab, 0x13],                // bts [ebx], edx
        vec![0x0f, 0xba, 0x6d, 0xf8, 0x25],    // bts dword [ebp-8], 37
        vec![0xf3, 0xab],                      // rep stosd
        vec![0xf3, 0xa5],                      // rep movsd
        vec![0xac],                            // lodsb
        vec![0xa4],                            // movsb
        vec![0x83, 0xe4, 0xf0],                // and esp, -16
        vec![0x29, 0xc4],                      // sub esp, eax
        vec![0x83, 0xc4, 0x08],                // add esp, 8
        vec![0x83, 0xec, 0x08],                // sub esp, 8
        vec![0x8d, 0x65, 0xf4],                // lea esp, [ebp-12]
        vec![0x11, 0xd8],                      // adc eax, ebx
        vec![0xc1, 0xc0, 0x03],                // rol eax, 3
        vec![0x0f, 0xc8],                      // bswap eax
        vec![0x9f],                            // lahf
        vec![0xdf, 0xe0],                      // fnstsw ax
        vec![0x64, 0x8b, 0x05, 0, 0, 0, 0],    // mov eax, fs:[0]
        vec![0x64, 0x89, 0x20],                // mov fs:[eax], esp
        vec![0x64, 0xa1, 0x2c, 0, 0, 0],       // mov eax, fs:[2Ch]
        vec![0x64, 0x8b, 0x03],                // mov eax, fs:[ebx]
        vec![0x64, 0x8b, 0x43, 0x2c],          // mov eax, fs:[ebx+2Ch]
        vec![0x64, 0x0f, 0xb7, 0x43, 0x2c],    // movzx eax, word fs:[ebx+2Ch]
        vec![0x67, 0x64, 0xa1, 0x04, 0x00],    // mov eax, fs:[4], 16 bits
        vec![0x67, 0x64, 0xa3, 0x04, 0x00],    // mov fs:[4], eax, 16 bits
        vec![0x64, 0x89, 0x83, 0, 0x10, 0, 0], // mov fs:[ebx+1000h], eax
        vec![0x64, 0xff, 0x33],                // push dword fs:[ebx]
        vec![0x64, 0x03, 0x03],                // add eax, fs:[ebx]
        vec![0x64, 0xad],                      // lodsd fs:
        vec![0x65, 0x8b, 0x03],                // mov eax, gs:[ebx]
        vec![0x65, 0x89, 0x03],                // mov gs:[ebx], eax
        vec![0x07],                            // pop es
        vec![0x8e, 0xd8],                      // mov ds, eax
        vec![0x39, 0xd8],                      // cmp eax, ebx
        vec![0x85, 0xc0],                      // test eax, eax
        vec![0x90],                            // nop
        vec![0xe2, 0xfe],                      // loop
        vec![0x0f, 0xc1, 0xd8],                // xadd eax, ebx
        vec![0x0f, 0xb1, 0x0b],                // cmpxchg [ebx], ecx
        vec![0x8c, 0xd8],                      // mov eax, ds
        vec![0x0f, 0xa2],                      // cpuid
        vec![0x66, 0x0f, 0x6e, 0xc4],          // movd xmm0, esp
        vec![0x66, 0x0f, 0x7e, 0xc2],          // movd edx, xmm0
        vec![0x0f, 0x7e, 0xc0],                // movd eax, mm0
        vec![0x0f, 0x20, 0xc0],                // mov eax, cr0
        vec![0xd3, 0xe8],                      // shr eax, cl
        vec![0xd3, 0xf8],                      // sar eax, cl
        vec![0x66, 0xd3, 0xe0],                // shl ax, cl
        vec![0xd2, 0xe4],                      // shl ah, cl
    ];
    // Every register as the operand of the main forms.
    for reg in 0..8u8 {
        forms.push(vec![0xb8 + reg, 1, 0, 0, 0]);
        forms.push(vec![0x89, 0xc0 | (reg << 3) | 1]);
        forms.push(vec![0x89, 0xc8 | reg]);
        forms.push(vec![0x83, 0xc0 | reg, 0x10]);
        forms.push(vec![0x83, 0xe0 | reg, 0xf0]);
        forms.push(vec![0x50 + reg]);
        forms.push(vec![0x58 + reg]);
    }
    forms
}

pub(super) fn summaries() -> Vec<CallSummary> {
    vec![
        ConservativeEffects::SUMMARY,
        CallSummary {
            clobbers: GprMask(0b1101),
            result: GprMask(0b1001),
            preserved: [
                (domain::EBX, Preservation::Measured),
                (domain::ESI, Preservation::BodyProven),
                (domain::EDI, Preservation::BodyProvenUnderAbi),
                (EBP, Preservation::Assumed),
            ],
            stack: StackDelta::CalleePops(8),
            flow: CallFlow::Returns,
            stack_hypotheses: HypothesisSet::of(Hypothesis::RtlMeasured),
            caller_frame: false,
            proof: HypothesisSet::EMPTY,
            left: crate::dataflow::Left::NOTHING,
            may: crate::dataflow::MayLeave::NOTHING,
            writes_nothing: false,
            moves_stack: false,
            gives_eax: crate::dataflow::GivesBack::Unknown,
            uses: GprMask(0),
        },
        CallSummary {
            stack: StackDelta::CalleePops(0),
            flow: CallFlow::Returns,
            caller_frame: true,
            ..ConservativeEffects::SUMMARY
        },
    ]
}

/// A less precise input never gives a more precise output, at every form
/// of the catalog and from many random states.
#[test]
fn every_transfer_is_monotone() {
    let summaries = summaries();
    let mut random = 0x2545_f491_4f6c_dd1d;
    let forms = catalog();
    for bytes in &forms {
        let instruction = decode_bytes(bytes, Va(0x40_1000)).expect("valid instruction");
        for summary in 0..=summaries.len() as u32 {
            let op = transfer::lower(&instruction, || summary);
            for _ in 0..300 {
                let mut low = State::entry();
                for reg in 0..GPRS {
                    if xorshift(&mut random).is_multiple_of(2) {
                        low.regs[reg] = sample::value(&mut random);
                    }
                    if low.regs[reg].is_bot() {
                        low.regs[reg] = Value::constant(0);
                    }
                }
                let mut high = sample::degrade_test(&low, &[], &mut random);
                assert!(low.leq_test(&high, &[]));
                let before = (low.clone(), high.clone());
                transfer::apply_test(&mut low, &op, 0x1000, &summaries, &[]);
                transfer::apply_test(&mut high, &op, 0x1000, &summaries, &[]);
                assert!(
                    low.leq_test(&high, &[]),
                    "{bytes:02x?} {op:?}\n in  {:?}\n in  {:?}\n out {low:?}\n out {high:?}",
                    before.0,
                    before.1
                );
                assert!(low.reached() && high.reached());
            }
        }
    }
}

/// The positions of the flows that [`every_transfer_is_monotone_with_positions`]
/// draws, locals and incoming arguments.
pub(super) const KEYS: [i32; 7] = [-16, -12, -8, -4, 0, 4, 8];

/// A random reached state over [`KEYS`], ESP mostly a frame address, the
/// positions sometimes forgotten at once and some written, the escape and
/// the memory hypotheses random.
fn positioned(random: &mut u64) -> State {
    positioned_on(random, &KEYS)
}

/// [`positioned`] over `keys`.
fn positioned_on(random: &mut u64, keys: &[i32]) -> State {
    let mut state = State::entry();
    for reg in 0..GPRS {
        if xorshift(random).is_multiple_of(2) {
            state.regs[reg] = sample::value(random);
        }
        if state.regs[reg].is_bot() {
            state.regs[reg] = Value::constant(0);
        }
    }
    for reg in [ESP, EBP] {
        if !xorshift(random).is_multiple_of(4) {
            let delta = 4 * (xorshift(random) % 8) as i32 - 20;
            state.regs[usize::from(reg)] = Value::entry(ESP, delta);
        }
    }
    if xorshift(random).is_multiple_of(3) {
        let locals = HypothesisSet::from_bits((xorshift(random) >> 5) as u8 & 0x3f);
        let args = HypothesisSet::from_bits((xorshift(random) >> 5) as u8 & 0x3f);
        state.forget(keys, locals, args);
    }
    for index in 0..keys.len() {
        if xorshift(random).is_multiple_of(2) {
            let value = sample::value(random);
            if !value.is_bot() {
                state.set_slot(index, value, keys);
            }
        }
    }
    state.escaped = xorshift(random).is_multiple_of(4);
    state.memory = HypothesisSet::from_bits((xorshift(random) >> 9) as u8 & 0x3f);
    state
}

/// The forms of [`catalog`] and those that move ESP, write the stack or
/// rebuild ESP from another register, with the positions of a flow.
#[test]
fn every_transfer_is_monotone_with_positions() {
    let summaries = summaries();
    let mut random = 0x9e37_79b9_7f4a_7c15;
    let mut forms = catalog();
    forms.extend([
        vec![0x89, 0xec],             // mov esp, ebp
        vec![0x8b, 0xe5],             // mov esp, ebp
        vec![0xc9],                   // leave
        vec![0x89, 0x45, 0xf8],       // mov [ebp-8], eax
        vec![0x89, 0x44, 0x24, 0x04], // mov [esp+4], eax
        vec![0x8b, 0x45, 0xf8],       // mov eax, [ebp-8]
        vec![0x89, 0x03],             // mov [ebx], eax
        vec![0x8b, 0x03],             // mov eax, [ebx]
        vec![0x88, 0x45, 0xfa],       // mov [ebp-6], al
        vec![0x83, 0xc4, 0x08],       // add esp, 8
        vec![0x83, 0xec, 0x08],       // sub esp, 8
        vec![0xf3, 0xab],             // rep stosd
        vec![0xf3, 0xa5],             // rep movsd
        vec![0xc2, 0x04, 0x00],       // ret 4
    ]);
    for bytes in &forms {
        let instruction = decode_bytes(bytes, Va(0x40_1000)).expect("valid instruction");
        for summary in 0..=summaries.len() as u32 {
            let op = transfer::lower(&instruction, || summary);
            for _ in 0..200 {
                let mut low = positioned(&mut random);
                let mut high = sample::degrade_test(&low, &KEYS, &mut random);
                assert!(low.leq_test(&high, &KEYS));
                let before = (low.clone(), high.clone());
                transfer::apply_test(&mut low, &op, 0x1000, &summaries, &KEYS);
                transfer::apply_test(&mut high, &op, 0x1000, &summaries, &KEYS);
                assert!(
                    low.leq_test(&high, &KEYS),
                    "{bytes:02x?} {op:?}\n in  {:?}\n in  {:?}\n out {low:?}\n out {high:?}",
                    before.0,
                    before.1
                );
            }
        }
    }
}

/// `mov esp, ebp` from an unknown ESP leaves every position below the new
/// one unknown, as a rise from a known ESP does, so the lower state stays
/// below.
#[test]
fn a_stack_pointer_rebuilt_from_an_unknown_one_drops_the_positions_below() {
    let keys = [-16, -12, -8, -4];
    let mut low = state(&[(ESP, Value::entry(ESP, -16)), (EBP, Value::entry(ESP, -4))]);
    low.set_slot(1, Value::constant(7), &keys);
    let mut high = low.clone();
    high.regs[usize::from(ESP)] = Value::top_f(HypothesisSet::EMPTY);
    assert!(low.leq_test(&high, &keys));
    let summaries = summaries();
    for out in [&mut low, &mut high] {
        transfer::apply_test(out, &op(&[0x89, 0xec]), 0x1000, &summaries, &keys);
    }
    assert_eq!(high.reg(ESP), Value::entry(ESP, -4));
    assert_eq!(high.slot(1, &keys).kind(), Kind::TopF);
    assert!(low.leq_test(&high, &keys));
}

/// A state whose positions were all forgotten, by a transfer or for a handler, is in its
/// form on every layout, so an equal entry joins it for the registers alone.
#[test]
fn a_forgotten_state_is_in_its_form() {
    let mut random = 0x0f06_0771;
    for keys in layouts() {
        for _ in 0..200 {
            let hyp = |random: &mut u64| HypothesisSet::from_bits((xorshift(random) >> 7) as u8);
            let mut forgotten = positioned_on(&mut random, &keys);
            let (locals, args) = (hyp(&mut random), hyp(&mut random));
            forgotten.forget(&keys, locals, args);
            for state in [forgotten, State::havoc(false, None, &keys)] {
                let mut form = state.clone();
                form.normalize(&keys);
                assert_eq!(form, state, "{keys:?}");
                let mut paid = 0;
                let changed = domain::with_test_sets(|sets| {
                    let mut arena = domain::Arena::Building(sets);
                    form.join_paid(&state, &keys, &mut arena, &mut |units| {
                        paid += units;
                        Ok::<(), ()>(())
                    })
                });
                assert_eq!((changed, paid), (Ok(false), GPRS as u64), "{keys:?}");
            }
        }
    }
}

/// Joins in either order give the same state, the same value at every
/// location and the same form, so the fixed points of two visit orders
/// compare equal.
#[test]
fn joins_give_one_form_whatever_the_order() {
    let mut random = 0x0123_4567_89ab_cdef;
    for _ in 0..4000 {
        let a = positioned(&mut random);
        let b = positioned(&mut random);
        let mut ab = a.clone();
        let mut ba = b.clone();
        domain::with_test_sets(|sets| {
            let mut arena = domain::Arena::Building(sets);
            ab.join_from(&b, &KEYS, &mut arena);
            ba.join_from(&a, &KEYS, &mut arena);
            let mut again = ab.clone();
            assert!(!again.join_from(&a, &KEYS, &mut arena), "{a:?}\n{b:?}");
        });
        assert_eq!(ab, ba, "{a:?}\n{b:?}");
    }
}

/// A frame address pushed as the only argument reaches the callee whatever
/// it removes. One that removes 4 bytes receives it as its argument; one
/// that removes none (the caller removes the arguments) or an unknown
/// amount may read it too. So the escape turns on, and a store through a
/// pointer that memory gives later may change the position.
#[test]
fn a_frame_address_pushed_as_an_argument_reaches_the_callee() {
    let keys = [-12, -8, -4];
    let callee = |stack| CallSummary {
        clobbers: GprMask(0b1101),
        result: GprMask(0b0001),
        preserved: [
            (domain::EBX, Preservation::BodyProven),
            (domain::ESI, Preservation::BodyProven),
            (domain::EDI, Preservation::BodyProven),
            (EBP, Preservation::BodyProven),
        ],
        stack,
        flow: CallFlow::Returns,
        stack_hypotheses: HypothesisSet::EMPTY,
        caller_frame: false,
        proof: HypothesisSet::EMPTY,
        left: crate::dataflow::Left::NOTHING,
        may: crate::dataflow::MayLeave::NOTHING,
        writes_nothing: false,
        moves_stack: false,
        gives_eax: crate::dataflow::GivesBack::Unknown,
        uses: GprMask(0),
    };
    for (stack, caller_pops) in [
        (StackDelta::CalleePops(0), true),
        (StackDelta::CalleePops(4), false),
        (StackDelta::Unknown, false),
        (StackDelta::LinksFrame, false),
    ] {
        let summaries = [callee(stack)];
        let mut out = state(&[(ESP, Value::entry(ESP, -8))]);
        let before: [&[u8]; 4] = [
            &[0xc7, 0x44, 0x24, 0x04, 5, 0, 0, 0], // mov dword [esp+4], 5
            &[0x8d, 0x44, 0x24, 0x04],             // lea eax, [esp+4]
            &[0x50],                               // push eax
            &[0x31, 0xc0],                         // xor eax, eax
        ];
        for bytes in before {
            transfer::apply_test(&mut out, &op(bytes), 0x1000, &summaries, &keys);
        }
        assert_eq!(out.slot(2, &keys), Value::constant(5));
        assert!(!out.escaped());
        transfer::apply_test(
            &mut out,
            &Op::Call { summary: 0 },
            0x1000,
            &summaries,
            &keys,
        );
        assert!(out.escaped(), "{stack:?}");
        let mut after: Vec<&[u8]> = Vec::new();
        if caller_pops {
            after.push(&[0x83, 0xc4, 0x04]); // add esp, 4
        }
        after.push(&[0x8b, 0x15, 0x00, 0x20, 0x40, 0x00]); // mov edx, [0x402000]
        after.push(&[0xc7, 0x02, 9, 0, 0, 0]); // mov dword [edx], 9
        for bytes in after {
            transfer::apply_test(&mut out, &op(bytes), 0x1000, &summaries, &keys);
        }
        assert!(out.reg(EDX).may_be_frame(), "{stack:?}");
        assert_eq!(out.slot(2, &keys).kind(), Kind::TopF, "{stack:?}");
    }
}

/// A pair of states over `keys` for the joins. Half of the pairs share the
/// base of `a` with some positions changed, written as the transfers write
/// them, so the paths over the lists run; the others are two random states,
/// often of different bases. Some sides are unreached or equal.
fn join_pair(random: &mut u64, round: usize, keys: &[i32]) -> (State, State) {
    let a = match round % 8 {
        0 => State::UNREACHED,
        _ => positioned_on(random, keys),
    };
    let b = match round % 16 {
        1 => State::UNREACHED,
        2 => a.clone(),
        3 | 5 | 7 | 9 | 11 | 13 if a.reached() => {
            let mut b = a.clone();
            for index in 0..keys.len() {
                if xorshift(random).is_multiple_of(3) {
                    let value = sample::value(random);
                    if !value.is_bot() {
                        b.set_slot(index, value, keys);
                    }
                }
            }
            if xorshift(random).is_multiple_of(4) {
                b.regs[usize::from(EAX)] = Value::entry(ESP, -8);
                b.escaped = true;
            }
            b
        }
        _ => positioned_on(random, keys),
    };
    (a, b)
}

/// The layouts of the joins. The keys of [`KEYS`], none, and [`MAX_KEYS`] of them all
/// locals, all incoming arguments, one of a side and the others of the other, and half
/// and half.
pub(super) fn layouts() -> Vec<Vec<i32>> {
    let most = MAX_KEYS as i32;
    let from = |first: i32| {
        (0..most)
            .map(|index| 4 * (first + index))
            .collect::<Vec<_>>()
    };
    vec![
        KEYS.to_vec(),
        Vec::new(),
        from(-most),
        from(0),
        from(1 - most),
        from(-1),
        from(-most / 2),
    ]
}

/// Pairs over `keys` whose lists hold every key. Both full of constants that differ, a
/// full copy into an unreached state, a list whose last local holds what the base gives
/// once the base is another one, with the incoming arguments listed or not, and a list
/// left with room by the positions it dropped.
fn full_pairs(keys: &[i32]) -> Vec<(State, State)> {
    let hyp = HypothesisSet::from_bits;
    let full = |shift: u32| {
        let mut state = State::entry();
        state.forget(keys, hyp(1), hyp(1));
        for index in 0..keys.len() {
            state.set_slot(index, Value::constant(index as u32 + shift), keys);
        }
        state
    };
    let mut stale = full(0);
    let last_local = keys.iter().rposition(|&key| key < 0);
    if let Some(index) = last_local {
        stale.set_slot(index, Value::top_f(hyp(2)), keys);
        let mut other = State::entry();
        other.forget(keys, hyp(2), hyp(1));
        stale.base = other.base;
    }
    let mut stale_locals = stale.clone();
    for (index, &key) in keys.iter().enumerate() {
        if key >= 0 {
            stale_locals.set_slot(index, Value::top_f(hyp(1)), keys);
        }
    }
    let mut roomy = full(0);
    for index in (0..keys.len()).step_by(2) {
        roomy.set_slot(index, Value::top_f(hyp(1)), keys);
    }
    vec![
        (full(0), full(1)),
        (State::UNREACHED, full(0)),
        (State::UNREACHED, stale.clone()),
        (State::UNREACHED, stale_locals.clone()),
        (full(1), stale_locals),
        (full(1), stale),
        (roomy.clone(), full(2)),
        (State::UNREACHED, roomy.clone()),
        (roomy, State::UNREACHED),
    ]
}

/// The join over the lists gives the state, the change and the sets that
/// joining every key gives, on pairs with `Origin`, sets, `TopF`, escapes
/// and hypotheses, and so does `α` after it.
#[test]
fn the_join_over_the_lists_equals_the_join_of_every_key() {
    let mut random = 0x0dd5_eed5;
    let (mut sparse, mut apart) = (0, 0);
    for keys in layouts() {
        let rounds = if keys == KEYS { 20_000 } else { 1_000 };
        let mut pairs: Vec<_> = (0..rounds)
            .map(|round| join_pair(&mut random, round, &keys))
            .collect();
        pairs.extend(full_pairs(&keys));
        for (a, b) in pairs {
            let both = a.reached() && b.reached();
            if keys == KEYS {
                sparse += usize::from(both && a.base == b.base && a.slots != b.slots);
                apart += usize::from(both && a.base != b.base);
            }
            let (mut fast, mut slow) = (a.clone(), a.clone());
            let (changed, reference) = domain::with_test_sets(|sets| {
                let before = sets.len();
                let reference = slow.join_reference(&b, &keys, &mut domain::Arena::Building(sets));
                let interned = sets.len() - before;
                let changed = fast.join_from(&b, &keys, &mut domain::Arena::Building(sets));
                assert_eq!(sets.len() - before, interned, "the same sets");
                (changed, reference)
            });
            assert_eq!(fast, slow, "{a:?}\n{b:?}");
            assert_eq!(changed, reference, "{a:?}\n{b:?}");
            // the bytes that the memory ceiling counts, the exact capacity of the list
            assert!(fast.slots_are_exact(), "{fast:?}");
            fast.abstract_loop(&keys);
            slow.alpha_reference(&keys);
            assert_eq!(fast, slow);
            assert!(fast.slots_are_exact(), "{fast:?}");
            // `α` on a list as the transfers leave it, which may hold room, and which a
            // clone would not keep
            let (mut slow, mut fast) = (b.clone(), b);
            fast.abstract_loop(&keys);
            slow.alpha_reference(&keys);
            assert_eq!(fast, slow);
            assert!(fast.slots_are_exact(), "{fast:?}");
        }
    }
    assert!(sparse > 3000 && apart > 3000, "{sparse} {apart}");
}

/// The join over the lists on chosen pairs. Bases that differ only in the
/// hypotheses of the keys that no list holds, on one side or both, an
/// incoming argument forgotten on one side, and a copy into an unreached
/// state whose list holds a key equal to what its base gives.
#[test]
fn the_join_over_the_lists_follows_the_keys_no_list_holds() {
    let hyp = |bits: u8| HypothesisSet::from_bits(bits);
    let forgotten = |locals: u8, args: u8| {
        let mut state = State::entry();
        state.forget(&KEYS, hyp(locals), hyp(args));
        state
    };
    let mut cases = vec![
        (forgotten(1, 0), forgotten(2, 0)),
        (forgotten(0, 1), forgotten(0, 2)),
        (forgotten(1, 1), forgotten(1, 1)),
        (State::entry(), forgotten(0, 4)),
        (forgotten(0, 4), State::entry()),
    ];
    // every local listed, so the change of the base of the locals reaches no key
    let mut listed = forgotten(1, 0);
    let mut other = forgotten(2, 0);
    for index in 0..4 {
        listed.set_slot(index, Value::constant(index as u32), &KEYS);
        other.set_slot(index, Value::constant(index as u32), &KEYS);
    }
    cases.push((listed, other));
    // the first locals listed, and the first incoming argument not, so the change of a
    // base reaches the keys after them or before them
    let mut prefix = forgotten(1, 1);
    let mut other = forgotten(2, 1);
    for index in [0, 1, 5, 6] {
        prefix.set_slot(index, Value::constant(index as u32), &KEYS);
        other.set_slot(index, Value::constant(index as u32), &KEYS);
    }
    cases.push((prefix.clone(), other.clone()));
    let mut locals = forgotten(1, 1);
    for index in [0, 1, 2, 3, 5, 6] {
        locals.set_slot(index, Value::constant(index as u32), &KEYS);
    }
    let mut args = forgotten(1, 2);
    for index in [0, 1, 2, 3, 5, 6] {
        args.set_slot(index, Value::constant(index as u32), &KEYS);
    }
    cases.push((locals, args));
    let mut one = forgotten(1, 0);
    one.set_slot(2, Value::constant(7), &KEYS);
    cases.push((one.clone(), forgotten(2, 0)));
    cases.push((forgotten(2, 0), one));
    // a listed key that holds what the base gives once the base is another one
    let mut stale = forgotten(1, 0);
    stale.set_slot(0, Value::top_f(hyp(2)), &KEYS);
    stale.base = forgotten(2, 0).base;
    cases.push((State::UNREACHED, stale));
    for (a, b) in cases {
        let (mut fast, mut slow) = (a.clone(), a.clone());
        let (changed, reference) = domain::with_test_sets(|sets| {
            let reference = slow.join_reference(&b, &KEYS, &mut domain::Arena::Building(sets));
            let changed = fast.join_from(&b, &KEYS, &mut domain::Arena::Building(sets));
            (changed, reference)
        });
        assert_eq!(fast, slow, "{a:?}\n{b:?}");
        assert_eq!(changed, reference, "{a:?}\n{b:?}");
    }
}

/// The work paid before each step of a join and before `α` is never below
/// the work that step does, counted apart, on every layout and with lists of
/// up to [`MAX_KEYS`] positions, and exceeds the whole work only by what the
/// walks of the form may skip and by the keys that both lists hold.
#[test]
fn a_join_and_alpha_are_charged_at_least_the_work_they_do() {
    use super::super::state::SPENT;
    let spent = || SPENT.with(|spent| spent.get());
    let mut random = 0x5eed_0fa1;
    for keys in layouts() {
        let rounds = if keys == KEYS { 8000 } else { 1000 };
        let mut pairs: Vec<_> = (0..rounds)
            .map(|round| join_pair(&mut random, round, &keys))
            .collect();
        pairs.extend(full_pairs(&keys));
        let all = keys.len() as u64;
        for (mut a, b) in pairs {
            let lists = (a.slots.len() + b.slots.len()) as u64;
            SPENT.with(|spent| spent.set(0));
            // the work since the last payment never passes that payment
            let (mut charged, mut paid, mut mark) = (0, 0, 0);
            domain::with_test_sets(|sets| {
                a.join_paid(
                    &b,
                    &keys,
                    &mut domain::Arena::Building(sets),
                    &mut |units| {
                        assert!(spent() - mark <= paid, "{} > {paid}", spent() - mark);
                        (paid, mark) = (units, spent());
                        charged += units;
                        Ok::<(), ()>(())
                    },
                )
                .unwrap();
            });
            let done = spent();
            assert!(
                done - mark <= paid,
                "{} > {paid}\n{a:?}\n{b:?}",
                done - mark
            );
            assert!(done <= charged, "{done} > {charged}\n{a:?}\n{b:?}");
            assert!(
                charged - done <= 2 * all + 3 * lists + 6,
                "{done} {charged}"
            );
            let (charged, listed) = (a.alpha_work(), a.slots.len() as u64);
            SPENT.with(|spent| spent.set(0));
            a.abstract_loop(&keys);
            let done = spent();
            assert!(done <= charged, "{done} > {charged}");
            if a.reached() {
                assert!(charged - done <= listed, "{done} {charged}");
            }
        }
    }
}

/// A store through a pointer that is not a frame address. Before an escape
/// every position keeps its value, the locals under `PrivateFrame` and the
/// hypotheses of the address and the incoming arguments under `NoAlias` too. After one every
/// position may change, the incoming arguments under `NoAlias` as well.
#[test]
fn a_store_outside_the_frame_keeps_or_smashes_the_positions_by_the_escape() {
    let keys = [-8, -4, 4];
    let summaries = summaries();
    let assumed = HypothesisSet::of(Hypothesis::AbiAssumed);
    let private = assumed.with(Hypothesis::PrivateFrame);
    let alias = private.with(Hypothesis::NoAlias);
    for escaped in [false, true] {
        let mut out = state(&[
            (ESP, Value::entry(ESP, -8)),
            (EDX, Value::new(Kind::Top, assumed)),
        ]);
        out.set_slot(1, Value::constant(5), &keys);
        out.set_slot(2, Value::constant(6), &keys);
        out.escaped = escaped;
        // mov dword [edx], 9
        transfer::apply_test(
            &mut out,
            &op(&[0xc7, 0x02, 9, 0, 0, 0]),
            0x1000,
            &summaries,
            &keys,
        );
        let (local, arg) = (out.slot(1, &keys), out.slot(2, &keys));
        if escaped {
            assert_eq!(local, Value::new(Kind::Top, private));
            assert_eq!(arg, Value::new(Kind::Top, alias));
        } else {
            assert_eq!(local, Value::new(Kind::Const(5), private));
            assert_eq!(arg, Value::new(Kind::Const(6), alias));
        }
    }
}

/// The stack rising from `a` to `b` leaves the positions in `[a, b)` any
/// value and keeps the others, by `add esp`, `pop`, `leave` and `ret N`.
#[test]
fn a_rising_stack_leaves_the_positions_it_passes_unknown() {
    let keys = [-16, -12, -8, -4];
    let summaries = summaries();
    let filled = |esp: i32, ebp: Option<i32>| {
        let mut values = vec![(ESP, Value::entry(ESP, esp))];
        if let Some(ebp) = ebp {
            values.push((EBP, Value::entry(ESP, ebp)));
        }
        let mut out = state(&values);
        for index in 0..keys.len() {
            out.set_slot(index, Value::constant(index as u32 + 1), &keys);
        }
        out
    };
    let cases: [(&[u8], i32, Option<i32>, usize); 4] = [
        (&[0x83, 0xc4, 0x08], -16, None, 2), // add esp, 8
        (&[0x58], -16, None, 1),             // pop eax
        (&[0xc9], -16, Some(-12), 2),        // leave
        (&[0xc2, 0x04, 0x00], -12, None, 3), // ret 4
    ];
    for (bytes, esp, ebp, dead) in cases {
        let mut out = filled(esp, ebp);
        transfer::apply_test(&mut out, &op(bytes), 0x1000, &summaries, &keys);
        for (index, &key) in keys.iter().enumerate() {
            let value = out.slot(index, &keys);
            if key >= esp && index < dead {
                assert_eq!(value.kind(), Kind::TopF, "{bytes:02x?} {key}");
            } else {
                assert_eq!(
                    value,
                    Value::constant(index as u32 + 1),
                    "{bytes:02x?} {key}"
                );
            }
        }
    }
}

fn state(values: &[(u8, Value)]) -> State {
    let mut state = State::entry();
    for &(reg, value) in values {
        state.regs[usize::from(reg)] = value;
    }
    state
}

fn run(bytes: &[&[u8]], start: State) -> State {
    let summaries = summaries();
    let mut state = start;
    for bytes in bytes {
        transfer::apply_test(&mut state, &op(bytes), 0x1000, &summaries, &[]);
    }
    state
}

fn bits(mask: u32, value: u32) -> Kind {
    Kind::Bits { mask, value }
}

#[test]
fn partial_writes_keep_the_other_bits() {
    let top = Value::new(Kind::Top, HypothesisSet::EMPTY);
    let mov_al = [0xb0u8, 0x05];
    let mov_ah = [0xb4u8, 0x05];
    let mov_ax = [0x66u8, 0xb8, 0x34, 0x12];
    let cases: [(Value, &[u8], Kind); 9] = [
        (
            Value::constant(0x1122_3344),
            &mov_al,
            Kind::Const(0x1122_3305),
        ),
        (
            Value::constant(0x1122_3344),
            &mov_ah,
            Kind::Const(0x1122_0544),
        ),
        (
            Value::constant(0x1122_3344),
            &mov_ax,
            Kind::Const(0x1122_1234),
        ),
        (Value::entry(EAX, 0), &mov_al, bits(0xff, 5)),
        (Value::entry(EAX, 0), &mov_ah, bits(0xff00, 0x500)),
        (Value::entry(EAX, 0), &mov_ax, bits(0xffff, 0x1234)),
        (top, &mov_al, bits(0xff, 5)),
        // A partial write over a frame address is any value.
        (Value::entry(ESP, -8), &mov_al, Kind::TopF),
        (Value::top_f(HypothesisSet::EMPTY), &mov_ax, Kind::TopF),
    ];
    for (start, bytes, expected) in cases {
        let out = run(&[bytes], state(&[(EAX, start)]));
        assert_eq!(out.reg(EAX).kind(), expected, "{start:?} {bytes:02x?}");
    }
    // `xor eax, eax; mov al, [ebx]` loads a byte from memory that holds no
    // frame address while the escape is off.
    let out = run(&[&[0x31, 0xc0], &[0x8a, 0x03]], State::entry());
    assert_eq!(out.reg(EAX).kind(), bits(0xffff_ff00, 0));
    // `xchg al, ah` swaps the two bytes.
    let out = run(
        &[&[0x86, 0xe0]],
        state(&[(EAX, Value::constant(0xaabb_ccdd))]),
    );
    assert_eq!(out.reg(EAX).kind(), Kind::Const(0xaabb_ddcc));
    // `mul bl` writes AX implicitly. The low 16 bits are lost, the high
    // ones kept.
    let out = run(
        &[&[0xf6, 0xe3]],
        state(&[(EAX, Value::constant(0x1234_5678))]),
    );
    assert_eq!(out.reg(EAX).kind(), bits(0xffff_0000, 0x1234_0000));
    // `cdq` of a known sign.
    let out = run(&[&[0x99]], state(&[(EAX, Value::constant(0x8000_0000))]));
    assert_eq!(out.reg(EDX).kind(), Kind::Const(u32::MAX));
    let out = run(
        &[&[0x99]],
        state(&[(EAX, Value::new(bits(0x8000_0000, 0), HypothesisSet::EMPTY))]),
    );
    assert_eq!(out.reg(EDX).kind(), Kind::Const(0));
    // `sar al, 3` shifts the sign of AL in.
    let out = run(
        &[&[0xc0, 0xf8, 0x03]],
        state(&[(EAX, Value::constant(0x0000_0080))]),
    );
    assert_eq!(out.reg(EAX).kind(), Kind::Const(0x0000_00f0));
}

/// Arithmetic over a frame address keeps it exact only for adding and
/// subtracting a constant. Every other operation gives `TopF`.
#[test]
fn frame_arithmetic_is_exact_or_any_value() {
    let frame = state(&[(EAX, Value::entry(ESP, -8))]);
    let exact: [(&[u8], i32); 5] = [
        (&[0x83, 0xc0, 0x08], 0),   // add eax, 8
        (&[0x83, 0xe8, 0x04], -12), // sub eax, 4
        (&[0x40], -7),              // inc eax
        (&[0x48], -9),              // dec eax
        (&[0x8d, 0x40, 0xfc], -12), // lea eax, [eax-4]
    ];
    for (bytes, delta) in &exact {
        let out = run(&[bytes], frame.clone());
        assert_eq!(
            out.reg(EAX).kind(),
            Kind::Entry {
                reg: ESP,
                delta: *delta
            },
            "{bytes:02x?}"
        );
    }
    let any: [&[u8]; 13] = [
        &[0x83, 0xe0, 0xfc],             // and eax, -4
        &[0x83, 0xc8, 0x01],             // or eax, 1
        &[0x83, 0xf0, 0x03],             // xor eax, 3
        &[0xf7, 0xd8],                   // neg eax
        &[0xf7, 0xd0],                   // not eax
        &[0xc1, 0xe0, 0x01],             // shl eax, 1
        &[0xc1, 0xe8, 0x01],             // shr eax, 1
        &[0x0f, 0xaf, 0xc3],             // imul eax, ebx
        &[0x8d, 0x04, 0x00],             // lea eax, [eax+eax]
        &[0x8d, 0x04, 0x85, 0, 0, 0, 0], // lea eax, [eax*4]
        &[0x01, 0xd8],                   // add eax, ebx
        &[0x11, 0xd8],                   // adc eax, ebx
        &[0x0f, 0xc8],                   // bswap eax
    ];
    for bytes in any {
        let out = run(&[bytes], frame.clone());
        assert_eq!(out.reg(EAX).kind(), Kind::TopF, "{bytes:02x?}");
    }
    // The difference of two frame addresses is a number.
    let out = run(
        &[&[0x29, 0xd8]],
        state(&[(EAX, Value::entry(ESP, -8)), (EBX, Value::entry(ESP, -20))]),
    );
    assert_eq!(out.reg(EAX).kind(), Kind::Const(12));
}

/// A byte of a frame address is a number that leads nowhere, until it is put together with another.
#[test]
fn a_byte_of_a_frame_address_is_bounded() {
    for start in [Value::entry(ESP, -8), Value::top_f(HypothesisSet::EMPTY)] {
        let after = |code: &[&[u8]]| run(code, state(&[(EAX, start)])).reg(EAX).kind();
        for (code, expected) in [
            (&[&[0x25, 0xff, 0, 0, 0][..]][..], Kind::Byte), // and eax, 0xff
            (&[&[0x83, 0xe0, 0x1f]], Kind::Byte),            // and eax, 31
            (&[&[0x25, 0xff, 1, 0, 0]], Kind::TopF),         // and eax, 0x1ff
            (&[&[0x0f, 0xb6, 0xc0]], Kind::Byte),            // movzx eax, al
            (&[&[0x0f, 0xb6, 0xc4]], Kind::Byte),            // movzx eax, ah
            (&[&[0x0f, 0xb7, 0xc0]], Kind::TopF),            // movzx eax, ax
            (&[&[0x0f, 0xbe, 0xc0]], Kind::TopF),            // movsx eax, al
            // mov ecx, 0xff; and ecx, eax; mov eax, ecx
            (
                &[&[0xb9, 0xff, 0, 0, 0], &[0x23, 0xc8], &[0x8b, 0xc1]],
                Kind::Byte,
            ),
            // mov ecx, eax; xor eax, eax; mov al, cl, and the same with mov ah, cl
            (&[&[0x8b, 0xc8], &[0x33, 0xc0], &[0x8a, 0xc1]], Kind::Byte),
            (&[&[0x8b, 0xc8], &[0x33, 0xc0], &[0x8a, 0xe1]], Kind::TopF),
            // movzx eax, al, and then shl eax, 8, add eax, ecx, and or eax, 1
            (&[&[0x0f, 0xb6, 0xc0], &[0xc1, 0xe0, 8]], Kind::TopF),
            (&[&[0x0f, 0xb6, 0xc0], &[0x03, 0xc1]], Kind::TopF),
            (&[&[0x0f, 0xb6, 0xc0], &[0x83, 0xc8, 1]], Kind::TopF),
        ] {
            assert_eq!(after(code), expected, "{start:?} {code:02x?}");
        }
    }
    let byte = Value::new(Kind::Byte, HypothesisSet::EMPTY);
    assert!(byte.may_be_frame());
    // At the head of a loop `Bits` is `Top`, which is not below a byte.
    assert_eq!(domain::alpha(byte).kind(), Kind::TopF);
    for (other, expected) in [
        (Value::constant(0xff), Kind::Byte),
        (Value::constant(0x100), Kind::TopF),
        (Value::new(bits(!0x7f, 0), HypothesisSet::EMPTY), Kind::Byte),
        (Value::entry(EBX, 0), Kind::TopF),
        (Value::top(HypothesisSet::EMPTY), Kind::TopF),
    ] {
        assert_eq!(byte.join(other).kind(), expected, "{other:?}");
        assert_eq!(other.leq(byte), expected == Kind::Byte, "{other:?}");
    }
}

/// A bit offset of a byte stays out of the frame only from an address that the function received.
#[test]
fn a_bit_offset_of_a_byte_stays_near_what_was_received() {
    let none = HypothesisSet::EMPTY;
    let loaded = Kind::Origin {
        site: 0x1000,
        kind: OriginKind::Load,
        frame: false,
    };
    let (received, passed) = (
        Value::entry(EBX, 8),
        Kind::Arg {
            offset: 4,
            delta: 0,
        },
    );
    for (base, bit, expected) in [
        (received, Kind::Byte, Place::Other),
        (Value::new(passed, none), Kind::Byte, Place::Other),
        (received, Kind::TopF, Place::AnyFrame),
        (received, Kind::Top, Place::Other),
        (Value::new(loaded, none), Kind::Byte, Place::AnyFrame),
        (Value::constant(0x40_2000), Kind::Byte, Place::AnyFrame),
        (Value::top(none), Kind::Byte, Place::AnyFrame),
        (Value::entry(ESP, -40), Kind::Byte, Place::AnyFrame),
    ] {
        let start = state(&[(EBX, base), (ECX, Value::new(bit, none))]);
        let mem = transfer::stored(&op(&[0x0f, 0xab, 0x0b])).unwrap(); // bts [ebx], ecx
        let place = domain::with_test_sets(|sets| transfer::place(&start, mem, sets).0);
        assert_eq!(place, expected, "{base:?} {bit:?}");
    }
}

/// Base and index operands. A frame address as index, scaled or not, and as
/// base with an unknown index gives `TopF`. A known index keeps the base.
#[test]
fn frame_addresses_as_base_and_index() {
    let regs = state(&[
        (ECX, Value::entry(ESP, -16)),
        (EDX, Value::constant(8)),
        (EBX, Value::entry(EBX, 0)),
    ]);
    let cases: [(&[u8], Kind); 8] = [
        (
            &[0x8d, 0x41, 0xf8],
            Kind::Entry {
                reg: ESP,
                delta: -24,
            },
        ), // lea eax, [ecx-8]
        (
            &[0x8d, 0x04, 0x11],
            Kind::Entry {
                reg: ESP,
                delta: -8,
            },
        ), // lea eax, [ecx+edx]
        (
            &[0x8d, 0x44, 0x91, 0xfc],
            Kind::Entry {
                reg: ESP,
                delta: 12,
            },
        ), // lea eax, [ecx+edx*4-4]
        (&[0x8d, 0x04, 0x0b], Kind::TopF), // lea eax, [ebx+ecx]
        (&[0x8d, 0x44, 0x8b, 0x08], Kind::TopF), // lea eax, [ebx+ecx*4+8]
        (&[0x8d, 0x04, 0x19], Kind::TopF), // lea eax, [ecx+ebx]
        (&[0x8d, 0x44, 0x99, 0xf8], Kind::TopF), // lea eax, [ecx+ebx*4-8]
        (&[0x8b, 0x04, 0x99], Kind::TopF), // mov eax, [ecx+ebx*4]
    ];
    for (bytes, expected) in cases {
        let out = run(&[bytes], regs.clone());
        assert_eq!(out.reg(EAX).kind(), expected, "{bytes:02x?}");
    }
    // A frame address stored in memory turns the escape on, so what memory
    // gives back may be a frame address. Without positions the stack is
    // any value.
    let out = run(&[&[0x89, 0x0b], &[0x8b, 0x03]], regs.clone()); // mov [ebx], ecx; mov eax, [ebx]
    assert!(out.escaped());
    assert_eq!(
        out.reg(EAX).kind(),
        Kind::Origin {
            site: 0x1000,
            kind: OriginKind::Load,
            frame: true
        }
    );
    let out = run(&[&[0x51], &[0x58]], regs.clone()); // push ecx; pop eax
    assert_eq!(out.reg(EAX).kind(), Kind::TopF);
    // A chain of `lea` keeps the exact address.
    let out = run(
        &[
            &[0x8d, 0x44, 0x24, 0x08],
            &[0x8d, 0x48, 0xfc],
            &[0x8d, 0x51, 0x10],
        ],
        State::entry(),
    );
    assert_eq!(
        out.reg(EDX).kind(),
        Kind::Entry {
            reg: ESP,
            delta: 0x14
        }
    );
}

#[test]
fn the_stack_pointer_follows_pushes_pops_and_frames() {
    let out = run(
        &[
            &[0x55],
            &[0x89, 0xe5],
            &[0x83, 0xec, 0x10],
            &[0x53],
            &[0x5b],
            &[0xc9],
        ],
        State::entry(),
    );
    assert_eq!(out.reg(ESP).kind(), Kind::Entry { reg: ESP, delta: 0 });
    assert_eq!(out.reg(EBP).kind(), Kind::TopF);
    // 500 pushes of constants.
    let push: &[u8] = &[0x6a, 0x01];
    let out = run(&vec![push; 500], State::entry());
    assert_eq!(
        out.reg(ESP).kind(),
        Kind::Entry {
            reg: ESP,
            delta: -2000
        }
    );
    for bytes in [
        &[0x83u8, 0xe4, 0xf0][..],
        &[0x29, 0xc4],
        &[0xc8, 0x08, 0, 0],
    ] {
        let out = run(&[bytes], State::entry());
        assert_eq!(out.reg(ESP).kind(), Kind::TopF, "{bytes:02x?}");
    }
    let out = run(&[&[0x60], &[0x61]], State::entry());
    assert_eq!(out.reg(ESP).kind(), Kind::Entry { reg: ESP, delta: 0 });
    assert_eq!(out.reg(EAX).kind(), Kind::TopF);
    let out = run(&[&[0xc2, 0x08, 0x00]], State::entry());
    assert_eq!(
        out.reg(ESP).kind(),
        Kind::Entry {
            reg: ESP,
            delta: 12
        }
    );
}

/// String instructions write their registers from the accesses, and an
/// address register that may be a frame address makes them any value.
#[test]
fn string_instructions_use_the_generic_rule() {
    let frame_edi = state(&[
        (domain::EDI, Value::entry(ESP, -64)),
        (ECX, Value::constant(4)),
    ]);
    let out = run(&[&[0xf3, 0xab]], frame_edi.clone()); // rep stosd
    assert_eq!(out.reg(domain::EDI).kind(), Kind::TopF);
    assert_eq!(out.reg(ECX).kind(), Kind::TopF);
    // With no frame address in the registers nor in memory, the count
    // stays free of them.
    let out = run(&[&[0xf3, 0xa5]], State::entry()); // rep movsd
    assert_eq!(out.reg(ECX).kind(), Kind::Top);
}

/// The bit offset in a register moves the access away from a frame address, may be one
/// itself, and gives its hypotheses to the address. An offset in the instruction and the one
/// of `bt`, which writes nothing, do not.
#[test]
fn a_bit_offset_in_a_register_moves_the_access() {
    let assumed = HypothesisSet::of(Hypothesis::AbiAssumed);
    let start = state(&[
        (EBX, Value::constant(0x40_2000)),
        (ECX, Value::constant(3).assuming(assumed)),
        (EDX, Value::top_f(HypothesisSet::EMPTY)),
    ]);
    let written = |bytes: &[u8]| {
        let transfer::Op::Generic {
            store: Some(mem), ..
        } = op(bytes)
        else {
            panic!("{bytes:02x?} writes no memory");
        };
        let place = domain::with_test_sets(|sets| transfer::place(&start, mem, sets));
        (mem.size, place)
    };
    let none = HypothesisSet::EMPTY;
    for (bytes, wanted) in [
        // bts [esp], ecx, bts [ebx], ecx and bts [ebx], edx
        (
            &[0x0f, 0xab, 0x0c, 0x24][..],
            (0, (Place::AnyFrame, assumed)),
        ),
        (&[0x0f, 0xab, 0x0b], (0, (Place::Other, assumed))),
        (&[0x0f, 0xab, 0x13], (0, (Place::AnyFrame, none))),
        // bts word [esp], cx and bts dword [esp], 37
        (
            &[0x66, 0x0f, 0xab, 0x0c, 0x24],
            (0, (Place::AnyFrame, assumed)),
        ),
        (&[0x0f, 0xba, 0x2c, 0x24, 37], (4, (Place::Frame(0), none))),
        // bts fs:[0], edx
        (
            &[0x64, 0x0f, 0xab, 0x15, 0, 0, 0, 0],
            (0, (Place::Thread(None), none)),
        ),
    ] {
        assert_eq!(written(bytes), wanted, "{bytes:02x?}");
    }
    // bt [esp], ecx
    assert!(matches!(
        op(&[0x0f, 0xa3, 0x0c, 0x24]),
        transfer::Op::Generic {
            load: Some(mem),
            store: None,
            ..
        } if mem.size == 4
    ));
}

/// Only a write that is all below ESP at the entry, at a place that needs no hypothesis, is in
/// the frame that nobody else has.
#[test]
fn a_write_in_the_own_frame_is_known_from_any_other() {
    let assumed = HypothesisSet::of(Hypothesis::AbiAssumed);
    let start = |esp| {
        state(&[
            (ESP, Value::entry(ESP, esp)),
            (EBP, Value::entry(ESP, -4).assuming(assumed)),
            (EBX, Value::entry(ESP, -4)),
        ])
    };
    let own = |bytes: &[u8], esp| {
        let mem = transfer::stored(&op(bytes)).unwrap();
        domain::with_test_sets(|sets| transfer::is_own(&start(esp), mem, sets))
    };
    for (bytes, esp, wanted) in [
        // push eax, push ax and pushad
        (&[0x50][..], 0, true),
        (&[0x50], 4, false),
        (&[0x66, 0x50], 0, true),
        (&[0x66, 0x50], 2, false),
        (&[0x60], 0, true),
        (&[0x60], 4, false),
        // mov [esp], eax, xchg [esp], eax and mov [esp], al
        (&[0x89, 0x04, 0x24], -4, true),
        (&[0x89, 0x04, 0x24], 0, false),
        (&[0x87, 0x04, 0x24], -4, true),
        (&[0x88, 0x04, 0x24], -1, true),
        (&[0x88, 0x04, 0x24], 0, false),
        // pop [esp], which takes the address after ESP moves, and pop [ebx]
        (&[0x8f, 0x04, 0x24], -8, true),
        (&[0x8f, 0x04, 0x24], -4, false),
        (&[0x8f, 0x03], -8, true),
        // mov [ebp], eax, mov [ecx], eax and bts [esp], ecx
        (&[0x89, 0x45, 0], -8, false),
        (&[0x89, 0x01], -8, false),
        (&[0x0f, 0xab, 0x0c, 0x24], -8, false),
    ] {
        assert_eq!(own(bytes, esp), wanted, "{bytes:02x?} at {esp}");
    }
    let call = Op::Call { summary: 0 };
    assert_eq!(transfer::stored(&call), Some(Mem::UNKNOWN));
    // mov eax, [esp] and pop eax
    for bytes in [&[0x8b, 0x04, 0x24][..], &[0x58]] {
        assert_eq!(transfer::stored(&op(bytes)), None, "{bytes:02x?}");
    }
}

#[test]
fn calls_destroy_keep_and_mark_hypotheses() {
    let summaries = summaries();
    let start = state(&[
        (EBX, Value::constant(1)),
        (domain::ESI, Value::constant(2)),
        (domain::EDI, Value::constant(3)),
        (EBP, Value::entry(ESP, -4)),
        (EAX, Value::entry(ESP, -16)),
    ]);
    let mut out = start.clone();
    transfer::apply_test(&mut out, &Op::Call { summary: 0 }, 0x1000, &summaries, &[]);
    // A call that may not return marks the reach, not the values.
    assert!(out.needs_return());
    let assumed = HypothesisSet::of(Hypothesis::AbiAssumed);
    // EAX gives the callee a frame address, which it may return.
    let result = Kind::Origin {
        site: 0x1000,
        kind: domain::OriginKind::CallResult,
        frame: true,
    };
    assert_eq!(out.reg(EAX), Value::new(result, assumed));
    for reg in [ECX, EDX] {
        assert_eq!(out.reg(reg), Value::top_f(assumed), "{reg}");
    }
    assert_eq!(out.reg(ESP), Value::top_f(HypothesisSet::EMPTY));
    assert_eq!(out.reg(EBX), Value::new(Kind::Const(1), assumed));
    assert_eq!(
        out.reg(EBP),
        Value::new(
            Kind::Entry {
                reg: ESP,
                delta: -4
            },
            assumed
        )
    );
    let mut out = start.clone();
    transfer::apply_test(&mut out, &Op::Call { summary: 1 }, 0x1000, &summaries, &[]);
    assert_eq!(
        out.reg(EBX),
        Value::new(Kind::Const(1), HypothesisSet::of(Hypothesis::RtlMeasured))
    );
    assert_eq!(out.reg(domain::ESI), Value::constant(2));
    assert_eq!(
        out.reg(domain::EDI),
        Value::new(
            Kind::Const(3),
            HypothesisSet::of(Hypothesis::AbiBodyUnderAbi)
        )
    );
    assert_eq!(
        out.reg(ESP),
        Value::new(
            Kind::Entry { reg: ESP, delta: 8 },
            HypothesisSet::of(Hypothesis::RtlMeasured)
        )
    );
    // A register in neither list, or in both, is destroyed.
    let contradiction = CallSummary {
        clobbers: GprMask(0b1101 | 0b10),
        preserved: [
            (EBX, Preservation::Assumed),
            (EBX, Preservation::Measured),
            (domain::EDI, Preservation::Assumed),
            (EBP, Preservation::Assumed),
        ],
        ..summaries[1]
    };
    let mut out = start.clone();
    transfer::apply_test(
        &mut out,
        &Op::Call { summary: 0 },
        0x1000,
        &[contradiction],
        &[],
    );
    // What it leaves there rests on the count of the arguments it reads.
    let assumed = HypothesisSet::of(Hypothesis::AbiAssumed).with(Hypothesis::RtlMeasured);
    assert_eq!(out.reg(EBX), Value::top_f(assumed));
    assert_eq!(out.reg(domain::ESI), Value::top_f(assumed));
    assert_eq!(
        out.reg(domain::EDI),
        Value::new(Kind::Const(3), HypothesisSet::of(Hypothesis::AbiAssumed))
    );
    // A call that the flow holds no reference for destroys everything.
    let mut out = start.clone();
    transfer::apply_test(
        &mut out,
        &Op::Call {
            summary: transfer::NO_SUMMARY,
        },
        0x1000,
        &summaries,
        &[],
    );
    for reg in 0..GPRS as u8 {
        assert_eq!(out.reg(reg).kind(), Kind::TopF, "{reg}");
    }
    // Preservation adds its hypothesis and nothing else.
    assert!(Preservation::BodyProven.hypotheses().is_empty());
}

/// Values for the dependency test, without hypotheses, a few of each kind
/// and the counts that decide shortcuts.
fn plain(random: &mut u64) -> Value {
    match xorshift(random) % 5 {
        0 => Value::constant(0),
        1 => Value::constant(1),
        2 => Value::entry(ESP, -4 * (xorshift(random) % 4) as i32),
        _ => {
            let value = sample::value(random);
            Value::new(value.kind(), HypothesisSet::EMPTY)
        }
    }
}

/// When the abstract value that one register holds before an instruction
/// changes the abstract result in another, the result depends on it, and
/// with that register marked by a hypothesis the result must list it, in
/// both states. Every form of the catalog, with every summary, from random
/// states, every register against every other.
#[test]
fn every_operand_that_decides_a_result_lists_its_hypothesis() {
    let summaries = summaries();
    let mark = HypothesisSet::of(Hypothesis::AbiBodyUnderAbi);
    let mut random = 0x0123_4567_89ab_cdef;
    let mut dependencies = 0u64;
    for bytes in catalog() {
        let instruction = decode_bytes(&bytes, Va(0x40_1000)).expect("valid instruction");
        for summary in 0..=summaries.len() as u32 {
            let op = transfer::lower(&instruction, || summary);
            for _ in 0..40 {
                let mut base = State::entry();
                for reg in 0..GPRS {
                    base.regs[reg] = plain(&mut random);
                }
                for reg in 0..GPRS as u8 {
                    let mut other = base.clone();
                    other.regs[usize::from(reg)] = plain(&mut random);
                    let (mut a, mut b) = (base.clone(), other.clone());
                    transfer::apply_test(&mut a, &op, 0x1000, &summaries, &[]);
                    transfer::apply_test(&mut b, &op, 0x1000, &summaries, &[]);
                    let mut marked = [base.clone(), other.clone()];
                    for state in &mut marked {
                        state.regs[usize::from(reg)] = state.reg(reg).assuming(mark);
                        transfer::apply_test(state, &op, 0x1000, &summaries, &[]);
                    }
                    for out in 0..GPRS as u8 {
                        if a.reg(out).kind() == b.reg(out).kind() {
                            continue;
                        }
                        dependencies += 1;
                        for state in &marked {
                            assert!(
                                state
                                    .reg(out)
                                    .hypotheses()
                                    .contains(Hypothesis::AbiBodyUnderAbi),
                                "{bytes:02x?} {op:?}: register {out} depends on {reg} \
                                 ({:?} against {:?}) and lists {:?}",
                                base.reg(reg),
                                other.reg(reg),
                                state.reg(out)
                            );
                        }
                    }
                }
            }
        }
    }
    assert!(dependencies > 100_000, "{dependencies}");
}

/// A shift by a count of zero keeps the value, which then depends on the
/// count being zero.
#[test]
fn a_shift_by_zero_lists_the_hypotheses_of_its_count() {
    let assumed = HypothesisSet::of(Hypothesis::AbiAssumed);
    let start = state(&[
        (EAX, Value::constant(5)),
        (ECX, Value::new(Kind::Const(0), assumed)),
    ]);
    for bytes in [
        &[0xd3u8, 0xe0][..],
        &[0xd3, 0xe8],
        &[0xd2, 0xe4],
        &[0x66, 0xd3, 0xe0],
    ] {
        let out = run(&[bytes], start.clone());
        assert_eq!(
            out.reg(EAX),
            Value::new(Kind::Const(5), assumed),
            "{bytes:02x?}"
        );
    }
}

/// A value that passes through a register outside the general ones may be
/// a frame address.
#[test]
fn registers_outside_the_general_ones_give_any_value() {
    // movd xmm0, esp; movd edx, xmm0
    let out = run(
        &[&[0x66, 0x0f, 0x6e, 0xc4], &[0x66, 0x0f, 0x7e, 0xc2]],
        State::entry(),
    );
    assert_eq!(out.reg(EDX).kind(), Kind::TopF);
    for bytes in [
        &[0x0f, 0x7e, 0xc0][..], // movd eax, mm0
        &[0x8c, 0xd8],           // mov eax, ds
        &[0x0f, 0x20, 0xc0],     // mov eax, cr0
    ] {
        let out = run(&[bytes], State::entry());
        assert_eq!(out.reg(EAX).kind(), Kind::TopF, "{bytes:02x?}");
    }
}

/// A `push` of any segment register gives a value that may be a frame address
/// to a slot of 32 bits, which it does not fill, and a `pop` of one reads the
/// slot and writes no memory, in the operation that the flow reads.
#[test]
fn a_segment_register_fills_only_a_slot_of_a_word() {
    let push = |delta, src| transfer::Op::Push { delta, src };
    for code in [
        &[0x06][..],
        &[0x0e],
        &[0x16],
        &[0x1e],
        &[0x0f, 0xa0],
        &[0x0f, 0xa8],
    ] {
        assert_eq!(op(code), push(-4, Some(transfer::Src::Unknown)));
        assert_eq!(op(&[&[0x66], code].concat()), push(-2, None));
    }
    assert_eq!(op(&[0x9c]), push(-4, None));
    for code in [&[0x07][..], &[0x17], &[0x1f], &[0x0f, 0xa1], &[0x0f, 0xa9]] {
        for (bytes, size) in [(code.to_vec(), 4), ([&[0x66], code].concat(), 2)] {
            let instruction = decode_bytes(&bytes, Va(0x40_1000)).unwrap();
            let found = ops::lower(&instruction, || 0);
            assert!(
                matches!(
                    found,
                    transfer::Op::Generic {
                        load: Some(mem),
                        store: None,
                        ..
                    } if mem.size == size
                ),
                "{bytes:02x?} {found:?}"
            );
        }
    }
}
