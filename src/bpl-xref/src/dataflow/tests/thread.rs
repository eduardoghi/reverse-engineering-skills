//! The block of the thread, which `fs:` addresses, `gs:` and the segment registers.

use super::super::domain::{self, Arena, EAX, EBP, EBX, ECX, GPRS, Kind, OriginKind, Value};
use super::super::effects::{CallFlow, CallSummary, Preservation, StackDelta};
use super::super::hypotheses::{Hypothesis, HypothesisSet};
use super::super::solve::{self, Unmetered, VisitOrder};
use super::super::state::State;
use super::super::transfer::{self, Cx, Op};
use super::interpreter::build;
use super::lattice::op;
use crate::x86::GprMask;

const NONE: HypothesisSet = HypothesisSet::EMPTY;
const ASSUMED: HypothesisSet = HypothesisSet::of(Hypothesis::AbiAssumed);
const SITE: u32 = 0x1000;

/// What a load at [`SITE`] gives, a frame address or not.
fn loaded(frame: bool) -> Kind {
    Kind::Origin {
        site: SITE,
        kind: OriginKind::Load,
        frame,
    }
}

/// Whether nothing is known of `value`, but at most that it is no frame address.
fn unknown(value: Value) -> bool {
    matches!(value.kind(), Kind::Top | Kind::TopF)
}

/// The state after `code`, from the entry of a function.
fn after(code: &[&[u8]], keys: &[i32]) -> State {
    let mut state = State::entry();
    for bytes in code {
        transfer::apply_test(&mut state, &op(bytes), SITE, &[], keys);
    }
    state
}

/// The block has the limits of the stack, the last exception record and its own address, and only
/// the pointer to the thread variables is surely none of them.
#[test]
fn a_load_from_the_block_of_the_thread_may_give_a_frame_address() {
    let zero: &[u8] = &[0x31, 0xdb]; // xor ebx, ebx
    let cases: [(&str, &[&[u8]], bool); 14] = [
        ("fs:[0]", &[&[0x64, 0xa1, 0, 0, 0, 0]], true),
        ("fs:[4]", &[&[0x64, 0xa1, 4, 0, 0, 0]], true),
        ("fs:[18h]", &[&[0x64, 0xa1, 0x18, 0, 0, 0]], true),
        ("fs:[28h]", &[&[0x64, 0xa1, 0x28, 0, 0, 0]], true),
        ("fs:[29h]", &[&[0x64, 0xa1, 0x29, 0, 0, 0]], true),
        ("fs:[2Ch]", &[&[0x64, 0xa1, 0x2c, 0, 0, 0]], false),
        ("fs:[2Dh]", &[&[0x64, 0xa1, 0x2d, 0, 0, 0]], true),
        ("fs:[30h]", &[&[0x64, 0xa1, 0x30, 0, 0, 0]], true),
        ("fs:[ebx]", &[&[0x64, 0x8b, 0x03]], true),
        ("fs:[ebx+2Ch]", &[&[0x64, 0x8b, 0x43, 0x2c]], true),
        ("zero, fs:[ebx]", &[zero, &[0x64, 0x8b, 0x03]], true),
        (
            "zero, fs:[ebx+2Ch]",
            &[zero, &[0x64, 0x8b, 0x43, 0x2c]],
            false,
        ),
        // With an address of 16 bits.
        ("fs:[4]", &[&[0x67, 0x64, 0xa1, 4, 0]], true),
        ("fs:[2Ch]", &[&[0x67, 0x64, 0xa1, 0x2c, 0]], true),
    ];
    for (text, code, frame) in cases {
        let value = after(code, &[]).reg(EAX);
        assert_eq!(value, Value::new(loaded(frame), NONE), "{text}");
    }
    // After an escape the thread variables may lie in the frame too.
    let mut state = State::entry();
    state.escaped = true;
    let variables = op(&[0x64, 0xa1, 0x2c, 0, 0, 0]);
    transfer::apply_test(&mut state, &variables, SITE, &[], &[]);
    assert_eq!(state.reg(EAX).kind(), loaded(true));
    // The offset holds only under the convention.
    let mut state = State::entry();
    state.regs[usize::from(EBX)] = Value::constant(0x2c).assuming(ASSUMED);
    transfer::apply_test(&mut state, &op(&[0x64, 0x8b, 0x03]), SITE, &[], &[]);
    assert_eq!(state.reg(EAX), Value::new(loaded(true), ASSUMED));
}

/// Every instruction that reads the block sees the mark, and an address loaded from it leads to
/// others.
#[test]
fn a_value_from_the_block_of_the_thread_keeps_its_mark() {
    let push: &[&[u8]] = &[&[0x64, 0xff, 0x35, 4, 0, 0, 0], &[0x58]]; // push fs:[4], pop eax
    let cases: [(&str, &[&[u8]]); 6] = [
        ("push", push),
        ("add", &[&[0x64, 0x03, 0x05, 4, 0, 0, 0]]),
        ("imul", &[&[0x64, 0x6b, 0x05, 4, 0, 0, 0, 1]]),
        ("lods", &[&[0x64, 0xad]]),
        ("rep lods", &[&[0xf3, 0x64, 0xad]]),
        // mov eax, fs:[18h] and mov eax, [eax+4]
        ("self", &[&[0x64, 0xa1, 0x18, 0, 0, 0], &[0x8b, 0x40, 4]]),
    ];
    for (text, code) in cases {
        let value = after(code, &[-4]).reg(EAX);
        assert!(value.may_be_frame(), "{text} {value:?}");
    }
    // A copy of the block to other memory takes such an address out of the frame.
    let copies: [(&str, &[u8], bool); 4] = [
        ("movs fs:", &[0x64, 0xa5], true),
        ("rep movs fs:", &[0xf3, 0x64, 0xa5], true),
        ("movs", &[0xa5], false),
        ("rep movs", &[0xf3, 0xa5], false),
    ];
    for (text, copy, escapes) in copies {
        assert_eq!(after(&[copy], &[]).escaped, escapes, "{text}");
    }
}

/// The locals after a store of a constant at [`SITE`], and whether each is still 7.
fn stored(bytes: &[u8], ebx: Value) -> (State, [Value; 3]) {
    let keys = [-8, -4, 4];
    let mut state = State::entry();
    state.regs[usize::from(EBX)] = ebx;
    state.regs[usize::from(EAX)] = Value::constant(1);
    for index in 0..keys.len() {
        state.set_slot(index, Value::constant(7), &keys);
    }
    transfer::apply_test(&mut state, &op(bytes), SITE, &[], &keys);
    let values = [0, 1, 2].map(|index| state.slot(index, &keys));
    (state, values)
}

/// A store that stays in the block changes no position. Any other one through `fs:`, and every
/// one through `gs:`, may change them all.
#[test]
fn a_store_through_a_segment_reaches_the_stack_unless_it_stays_in_the_block() {
    let seven = Value::constant(7);
    let any = Value::top_f(NONE);
    let to = |offset: u32| [&[0x64, 0xa3], &offset.to_le_bytes()[..]].concat();
    let wide = |offset: u32| [&[0x64, 0xdd, 0x1d], &offset.to_le_bytes()[..]].concat();
    let ebx: &[u8] = &[0x64, 0x89, 0x03]; // mov fs:[ebx], eax
    let saved: &[u8] = &[0x64, 0x0f, 0xae, 0x05, 0, 0, 0, 0]; // fxsave fs:[0]
    let cases: [(&str, Vec<u8>, Value, bool); 12] = [
        ("fs:[0]", to(0), any, true),
        ("fs:[0FFCh]", to(0xffc), any, true),
        ("fs:[0FFDh]", to(0xffd), any, false),
        ("fs:[1000h]", to(0x1000), any, false),
        ("fs:[-4]", to(0xffff_fffc), any, false),
        ("eight bytes at fs:[0FF8h]", wide(0xff8), any, true),
        ("eight bytes at fs:[0FFCh]", wide(0xffc), any, false),
        ("512 bytes at fs:[0]", saved.to_vec(), any, false),
        ("fs:[ebx]", ebx.to_vec(), any, false),
        ("fs:[ebx], 0", ebx.to_vec(), Value::constant(0), true),
        ("gs:[0]", vec![0x65, 0xa3, 0, 0, 0, 0], any, false),
        ("fs:[4], 16 bits", vec![0x67, 0x64, 0xa3, 4, 0], any, false),
    ];
    for (text, bytes, base, kept) in cases {
        let (state, values) = stored(&bytes, base);
        for (at, value) in values.into_iter().enumerate() {
            if kept {
                assert_eq!(value, seven, "{text} {at}");
            } else {
                assert!(unknown(value), "{text} {at} {value:?}");
            }
        }
        // The state of the x87 may have an address, and the other stores are of a constant.
        let of_x87 = matches!(bytes[1], 0xdd | 0x0f);
        assert_eq!(state.escaped, of_x87, "{text}");
    }
    // An offset that holds under the convention keeps the positions under it.
    let (state, values) = stored(ebx, Value::constant(0).assuming(ASSUMED));
    assert_eq!(values, [seven.assuming(ASSUMED); 3]);
    assert_eq!(state.memory, ASSUMED);
    // A frame address in the block has escaped.
    assert!(after(&[&[0x64, 0x89, 0x25, 0, 0, 0, 0]], &[]).escaped);
}

/// `gs:` is flat on a 64-bit Windows, so it reaches the frame that its address names.
#[test]
fn a_load_through_gs_may_give_any_position() {
    for bytes in [
        &[0x65, 0xa1, 0x2c, 0, 0, 0][..], // mov eax, gs:[2Ch]
        &[0x65, 0x8b, 0x03],              // mov eax, gs:[ebx]
        &[0x65, 0x8b, 0x04, 0x24],        // mov eax, gs:[esp]
    ] {
        assert_eq!(after(&[bytes], &[0]).reg(EAX).kind(), Kind::TopF);
    }
    // Not even from an address that keeps its site.
    let code: [&[u8]; 2] = [&[0x64, 0x8b, 0x1d, 4, 0, 0, 0], &[0x65, 0x8b, 0x03]];
    assert_eq!(after(&code, &[]).reg(EAX).kind(), Kind::TopF);
}

/// After a write to a segment register no address says which memory it reaches, and the flow,
/// which reads the operations of [`crate::semantics::ops::lower`], is not told so.
#[test]
fn a_write_to_a_segment_register_forgets_every_value() {
    let keys = [-8, -4, 4];
    let writes: [(&str, &[u8]); 11] = [
        ("pop es", &[0x07]),
        ("pop ss", &[0x17]),
        ("pop ds", &[0x1f]),
        ("pop fs", &[0x0f, 0xa1]),
        ("pop gs", &[0x0f, 0xa9]),
        ("mov es, eax", &[0x8e, 0xc0]),
        ("mov ds, [ebx]", &[0x8e, 0x1b]),
        ("les eax, [ebx]", &[0xc4, 0x03]),
        ("lds eax, [ebx]", &[0xc5, 0x03]),
        ("lss eax, [ebx]", &[0x0f, 0xb2, 0x03]),
        ("lgs eax, [ebx]", &[0x0f, 0xb5, 0x03]),
    ];
    for (text, bytes) in writes {
        let mut state = State::entry();
        for index in 0..keys.len() {
            state.set_slot(index, Value::constant(7), &keys);
        }
        transfer::apply_test(&mut state, &op(bytes), SITE, &[], &keys);
        for reg in 0..GPRS as u8 {
            assert_eq!(state.reg(reg).kind(), Kind::TopF, "{text} {reg}");
        }
        for index in 0..keys.len() {
            assert_eq!(state.slot(index, &keys).kind(), Kind::TopF, "{text}");
        }
        assert!(state.escaped, "{text}");
        let instruction = crate::x86::decode_bytes(bytes, crate::Va(0x40_1000)).unwrap();
        assert!(!instruction.hands_over(), "{text}");
        let read = crate::semantics::ops::lower(&instruction, || 0);
        assert!(
            !matches!(
                read,
                Op::Generic {
                    incomplete: true,
                    ..
                }
            ),
            "{text}"
        );
    }
    for bytes in [
        &[0x06][..],         // push es
        &[0x8c, 0xd8],       // mov eax, ds
        &[0xff, 0x1b],       // call far [ebx]
        &[0x0f, 0x05],       // syscall
        &[0x0f, 0x34],       // sysenter
        &[0xcb],             // retf
        &[0x26, 0x8b, 0x03], // mov eax, es:[ebx]
    ] {
        let read = op(bytes);
        assert!(
            !matches!(
                read,
                Op::Generic {
                    incomplete: true,
                    ..
                }
            ),
            "{bytes:02x?} {read:?}"
        );
    }
}

/// ECX at the end of a function that puts 5 in a local, walks down from the address that `top`
/// leaves in EDX to a mark that it wrote next to it, and writes 9 there, itself or in a callee.
fn walked(top: &[&[u8]], callee: bool) -> Value {
    let enter: [&[u8]; 5] = [
        &[0x55],                                     // push ebp
        &[0x89, 0xe5],                               // mov ebp, esp
        &[0x83, 0xec, 0x18],                         // sub esp, 24
        &[0xc7, 0x45, 0xf0, 5, 0, 0, 0],             // mov dword [ebp-16], 5
        &[0xc7, 0x45, 0xec, 0x78, 0x56, 0x34, 0x12], // mov dword [ebp-20], 12345678h
    ];
    let walk: [&[u8]; 3] = [
        &[0x83, 0xea, 4],                      // sub edx, 4
        &[0x81, 0x3a, 0x78, 0x56, 0x34, 0x12], // cmp dword [edx], 12345678h
        &[0x75, 0xf5],                         // jne
    ];
    let write: &[&[u8]] = if callee {
        &[&[0x89, 0xd0], &[0xe8, 0, 0, 0, 0]] // mov eax, edx and call
    } else {
        &[&[0xc7, 0x42, 4, 9, 0, 0, 0]] // mov dword [edx+4], 9
    };
    let read: &[u8] = &[0x8b, 0x4d, 0xf0]; // mov ecx, [ebp-16]
    let owned = |parts: &[&[&[u8]]]| -> Vec<Vec<u8>> {
        parts.concat().iter().map(|bytes| bytes.to_vec()).collect()
    };
    let summary = CallSummary {
        clobbers: GprMask(0b1101),
        result: GprMask(1),
        preserved: [EBX, domain::ESI, domain::EDI, EBP].map(|reg| (reg, Preservation::BodyProven)),
        stack: StackDelta::CalleePops(0),
        flow: CallFlow::Returns,
        stack_hypotheses: NONE,
        caller_frame: false,
        proof: HypothesisSet::EMPTY,
        left: crate::dataflow::Left::NOTHING,
        may: crate::dataflow::MayLeave::NOTHING,
        writes_nothing: false,
        moves_stack: false,
        gives_eax: crate::dataflow::GivesBack::Unknown,
        uses: GprMask(0),
    };
    let sample = build(
        &[
            owned(&[&enter, top]),
            owned(&[&walk]),
            owned(&[write, &[read]]),
        ],
        &[vec![(1, false)], vec![(1, false), (2, false)], vec![]],
        if callee { vec![summary] } else { vec![] },
    );
    let program = &sample.program;
    let mut sets = domain::Sets::default();
    let order = VisitOrder::ReversePostorder;
    let fixpoint = solve::solve(program, order, &mut Unmetered, &mut sets).expect("unmetered");
    let mut state = fixpoint.entry[2].clone();
    let block = &program.blocks[2];
    for (op, &site) in program.ops(block).iter().zip(program.sites(block)) {
        let mut cx = Cx {
            summaries: &program.summaries,
            writes: &program.writes,
            changed: 0,
            changes: &program.changes,
            keys: &fixpoint.keys,
            arena: Arena::Reading(&sets),
            pay: &mut |_| Ok(()),
            ranks: None,
        };
        transfer::apply(&mut state, op, site, &mut cx).expect("no quota");
    }
    state.reg(ECX)
}

/// A function that reaches its own local from the limit of the stack changes it, whichever way it
/// reads that limit.
#[test]
fn a_walk_from_the_limit_of_the_stack_changes_a_local() {
    let ways: [(&str, &[&[u8]]); 4] = [
        ("mov edx, fs:[4]", &[&[0x64, 0x8b, 0x15, 4, 0, 0, 0]]),
        ("16 bits", &[&[0x64, 0x67, 0x8b, 0x16, 4, 0]]),
        (
            "push fs, pop es and mov edx, es:[4]",
            &[&[0x0f, 0xa0], &[0x07], &[0x26, 0x8b, 0x15, 4, 0, 0, 0]],
        ),
        (
            "push es, push fs, pop es, mov edx, es:[4] and pop es",
            &[
                &[0x06],
                &[0x0f, 0xa0],
                &[0x07],
                &[0x26, 0x8b, 0x15, 4, 0, 0, 0],
                &[0x07],
            ],
        ),
    ];
    for (text, top) in ways {
        for callee in [false, true] {
            let value = walked(top, callee);
            assert!(unknown(value), "{text} {callee} {value:?}");
        }
    }
    // The thread variables lead to no local.
    let variables: &[&[u8]] = &[&[0x64, 0x8b, 0x15, 0x2c, 0, 0, 0]];
    for callee in [false, true] {
        assert_eq!(walked(variables, callee).kind(), Kind::Const(5), "{callee}");
    }
}

/// The engine supposes that EBP, as the function receives it, an argument and what other memory
/// holds are no address of the frame. Here each one leads to the local, as when the caller passes an
/// EBP or an argument below its own ESP and when an earlier call left the address of its local in a
/// global. The local is said to be as it was, under [`Hypothesis::PrivateFrame`].
#[test]
fn an_address_of_the_frame_that_is_received_or_loaded_is_supposed_not_to_be_one() {
    let received: &[&[u8]] = &[&[0x8b, 0x55, 0]]; // mov edx, [ebp], where the prologue saved EBP
    let argument: &[&[u8]] = &[&[0x8b, 0x55, 8]]; // mov edx, [ebp+8]
    let global: &[&[u8]] = &[&[0x8b, 0x15, 0, 0x40, 0x40, 0]]; // mov edx, [404000h]
    for (text, top) in [
        ("EBP", received),
        ("an argument", argument),
        ("a global", global),
    ] {
        let private = HypothesisSet::of(Hypothesis::PrivateFrame);
        let kept = Value::constant(5).assuming(private);
        assert_eq!(walked(top, false), kept, "{text}");
    }
}
