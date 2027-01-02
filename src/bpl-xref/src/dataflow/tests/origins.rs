//! The loads and the calls that keep an `Origin` which may be a frame address are monotone in
//! every input that they read, each taken through every ordered pair of its values with the
//! others fixed.
//!
//! The states of the product of the inputs are ordered input by input, and between two
//! ordered states there is a path that raises one input at a time and stays in the product.
//! So a transfer monotone on the pairs that differ in one input is monotone on the product.

use super::super::domain::{
    self, EAX, EBP, EBX, ECX, EDX, ESP, Kind, OriginKind, Value, with_test_sets,
};
use super::super::effects::{CallFlow, CallSummary, ConservativeEffects, StackDelta, UNKNOWN_CALL};
use super::super::hypotheses::{Hypothesis, HypothesisSet};
use super::super::state::{Keys, State};
use super::super::transfer::{self, Op};
use super::lattice::{self, summaries};
use crate::x86::GprMask;

const SITE: u32 = 0x1000;

fn origin(site: u32, kind: OriginKind, frame: bool) -> Kind {
    Kind::Origin { site, kind, frame }
}

/// Values of every kind, the origins of the site of the transfer and of another one, of both
/// kinds and with both marks, and a set that holds the origin of one of them.
fn values() -> Vec<Value> {
    let none = HypothesisSet::EMPTY;
    let mut kinds = vec![
        Kind::Const(0),
        Kind::Const(0x40_2000),
        Kind::Entry {
            reg: ESP,
            delta: -8,
        },
        Kind::Entry {
            reg: ESP,
            delta: -6,
        },
        Kind::Entry { reg: ESP, delta: 4 },
        Kind::Entry {
            reg: ESP,
            delta: 64,
        },
        Kind::Entry { reg: EBX, delta: 0 },
        Kind::Arg {
            offset: 4,
            delta: 0,
        },
        Kind::Bits {
            mask: 0xff,
            value: 1,
        },
        Kind::Top,
        Kind::TopF,
    ];
    for site in [SITE, 0x2000] {
        for kind in [OriginKind::Load, OriginKind::CallResult] {
            for frame in [false, true] {
                kinds.push(origin(site, kind, frame));
            }
        }
    }
    let set = Value::constant(0).join(Value::new(origin(0x2000, OriginKind::Load, false), none));
    assert!(matches!(set.kind(), Kind::Set(_)));
    kinds.push(set.kind());
    let assumed = HypothesisSet::of(Hypothesis::AbiAssumed);
    kinds
        .into_iter()
        .flat_map(|kind| [none, assumed].map(|set| Value::new(kind, set)))
        .collect()
}

/// The positions of a state over `keys`, as the entry has them, forgotten, written with
/// known values, with values that may be frame addresses, and joins of those.
fn positions(keys: &Keys) -> Vec<State> {
    if keys.is_empty() {
        return vec![State::entry()];
    }
    let set = HypothesisSet::of;
    let mut written = State::entry();
    let mut frames = State::entry();
    for index in 0..keys.len() {
        written.set_slot(index, Value::constant(index as u32), keys);
        let kind = match index % 3 {
            0 => origin(0x2000, OriginKind::Load, true),
            1 => Kind::Entry { reg: ESP, delta: 4 },
            _ => Kind::Const(9),
        };
        frames.set_slot(index, Value::new(kind, set(Hypothesis::NoAlias)), keys);
    }
    let mut forgotten = State::entry();
    forgotten.forget(keys, set(Hypothesis::NoAlias), set(Hypothesis::EbpHandler));
    let mut all = vec![State::entry(), written, frames, forgotten];
    for (a, b) in [(0, 1), (1, 2), (1, 3), (2, 3)] {
        let mut joined = all[a].clone();
        with_test_sets(|sets| {
            joined.join_from(&all[b], keys, &mut domain::Arena::Building(sets));
        });
        all.push(joined);
    }
    let mut top = State::entry();
    top.forget(keys, HypothesisSet::ALL, HypothesisSet::ALL);
    all.push(top);
    all
}

/// One input of a transfer.
#[derive(Clone)]
enum Input {
    Reg(u8, Vec<Value>),
    Escaped,
    Memory,
    Reach,
}

impl Input {
    fn len(&self) -> usize {
        match self {
            Input::Reg(_, values) => values.len(),
            Input::Escaped | Input::Reach => 2,
            Input::Memory => 3,
        }
    }

    fn set(&self, state: &mut State, at: usize) {
        match self {
            Input::Reg(reg, values) => state.regs[usize::from(*reg)] = values[at],
            Input::Escaped => state.escaped = at == 1,
            // the mark is lower when set
            Input::Reach => state.needs_return = at == 0,
            Input::Memory => {
                state.memory = [
                    HypothesisSet::EMPTY,
                    HypothesisSet::of(Hypothesis::AbiBodyUnderAbi),
                    HypothesisSet::ALL,
                ][at];
            }
        }
    }
}

/// Counts of a check, the pairs compared and those whose output holds an origin of the site
/// that may be a frame address, with a lower or a higher output of another kind.
#[derive(Debug, Default)]
struct Counts {
    pairs: u64,
    from_below: u64,
    to_above: u64,
}

/// Checks `op` on every pair of ordered states over `inputs` and `positions` that differ in
/// one of them.
fn check(op: &Op, keys: &Keys, callees: &[CallSummary], inputs: &[Input], counts: &mut Counts) {
    let slots = positions(keys);
    let radices: Vec<usize> = std::iter::once(slots.len())
        .chain(inputs.iter().map(Input::len))
        .collect();
    let total: usize = radices.iter().product();
    let state = |mut index: usize| {
        let mut state = slots[index % radices[0]].clone();
        index /= radices[0];
        for (input, radix) in inputs.iter().zip(&radices[1..]) {
            input.set(&mut state, index % radix);
            index /= radix;
        }
        state
    };
    let before: Vec<State> = (0..total).map(state).collect();
    let after: Vec<State> = before
        .iter()
        .map(|state| {
            let mut out = state.clone();
            transfer::apply_test(&mut out, op, SITE, callees, keys);
            out
        })
        .collect();
    let named = |state: &State| {
        state.regs.iter().any(|value| {
            matches!(
                value.kind(),
                Kind::Origin {
                    site: SITE,
                    frame: true,
                    ..
                }
            )
        })
    };
    with_test_sets(|sets| {
        for low in 0..total {
            let mut stride = 1;
            for &radix in &radices {
                let digit = low / stride % radix;
                for other in (0..radix).filter(|&other| other != digit) {
                    let high = low - digit * stride + other * stride;
                    if !before[low].leq(&before[high], keys, sets) {
                        continue;
                    }
                    counts.pairs += 1;
                    assert!(
                        after[low].leq(&after[high], keys, sets),
                        "{op:?} {keys:?}\n in  {:?}\n in  {:?}\n out {:?}\n out {:?}",
                        before[low],
                        before[high],
                        after[low],
                        after[high]
                    );
                    counts.from_below += u64::from(!named(&after[low]) && named(&after[high]));
                    counts.to_above += u64::from(named(&after[low]) && !named(&after[high]));
                }
                stride *= radix;
            }
        }
    });
}

/// The positions of the checks, locals and arguments, only locals, and none.
fn layouts() -> [&'static Keys; 3] {
    [&[-8, -4, 0, 4], &[-8, -4], &[]]
}

/// Every form that loads, through a base of every value, of every size, with an index, with
/// a bit offset in a register, with a displacement and through ESP and EBP, in every escape, memory and positions.
#[test]
fn every_load_is_monotone_in_each_input() {
    let through_ebx: [&[u8]; 22] = [
        &[0x8b, 0x03],                   // mov eax, [ebx]
        &[0x8b, 0x43, 0x08],             // mov eax, [ebx+8]
        &[0x8b, 0x1b],                   // mov ebx, [ebx]
        &[0x8b, 0x23],                   // mov esp, [ebx]
        &[0x8a, 0x03],                   // mov al, [ebx]
        &[0x66, 0x8b, 0x03],             // mov ax, [ebx]
        &[0x0f, 0xb6, 0x03],             // movzx eax, byte [ebx]
        &[0x0f, 0xbf, 0x03],             // movsx eax, word [ebx]
        &[0x03, 0x03],                   // add eax, [ebx]
        &[0x23, 0x03],                   // and eax, [ebx]
        &[0x0f, 0x44, 0x03],             // cmove eax, [ebx]
        &[0x0f, 0xaf, 0x03],             // imul eax, [ebx]
        &[0x87, 0x03],                   // xchg [ebx], eax
        &[0xff, 0x33],                   // push dword [ebx]
        &[0x8b, 0x04, 0x0b],             // mov eax, [ebx+ecx]
        &[0x8b, 0x04, 0x8b],             // mov eax, [ebx+ecx*4]
        &[0x64, 0x8b, 0x03],             // mov eax, fs:[ebx]
        &[0x8b, 0x04, 0x1d, 0, 0, 0, 0], // mov eax, [ebx*1]
        &[0x0f, 0xab, 0x0b],             // bts [ebx], ecx
        &[0x0f, 0xb3, 0x0b],             // btr [ebx], ecx
        &[0x0f, 0xbb, 0x0b],             // btc [ebx], ecx
        &[0x66, 0x0f, 0xab, 0x0b],       // bts word [ebx], cx
    ];
    let mut counts = Counts::default();
    let base = |reg| {
        vec![
            Input::Reg(reg, values()),
            Input::Escaped,
            Input::Memory,
            Input::Reach,
        ]
    };
    for keys in layouts() {
        for bytes in through_ebx {
            let mut start = base(EBX);
            // the stack pointer decides what the push reaches
            start.push(Input::Reg(
                ESP,
                vec![Value::entry(ESP, -4), Value::top_f(HypothesisSet::EMPTY)],
            ));
            // an index or a bit offset may be the frame address that the base is not
            if matches!(
                bytes,
                [0x8b, 0x04, 0x0b | 0x8b] | [.., 0x0f, 0xab | 0xb3 | 0xbb, 0x0b]
            ) {
                start[4] = Input::Reg(
                    ECX,
                    vec![
                        Value::constant(4),
                        Value::entry(ESP, -8),
                        Value::new(origin(0x2000, OriginKind::Load, true), HypothesisSet::EMPTY),
                        Value::top(HypothesisSet::EMPTY),
                        Value::top_f(HypothesisSet::EMPTY),
                    ],
                );
            }
            check(&lattice::op(bytes), keys, &[], &start, &mut counts);
        }
        // pop eax, popad, ret through ESP
        for bytes in [&[0x58u8][..], &[0x61], &[0xc3]] {
            check(&lattice::op(bytes), keys, &[], &base(ESP), &mut counts);
        }
        // leave, mov eax, [ebp-8]
        for bytes in [&[0xc9u8][..], &[0x8b, 0x45, 0xf8]] {
            check(&lattice::op(bytes), keys, &[], &base(EBP), &mut counts);
        }
    }
    eprintln!("{counts:?}");
    assert!(counts.pairs > 1_000_000, "{counts:?}");
    assert!(
        counts.from_below > 1_000 && counts.to_above > 1_000,
        "{counts:?}"
    );
}

/// Every call, with the effects of the tests and one of each stack effect, in the stack
/// pointer, a register that gives the callee its argument, one it keeps, the escape, the
/// memory and the positions.
#[test]
fn every_call_is_monotone_in_each_input() {
    let mut callees = summaries();
    for (stack, flow) in [
        (StackDelta::CalleePops(0), CallFlow::Returns),
        (StackDelta::CalleePops(4), CallFlow::MayNotReturn),
        (StackDelta::CalleePops(64), CallFlow::NoReturn),
        (StackDelta::Unknown, CallFlow::Returns),
        (StackDelta::LinksFrame, CallFlow::MayNotReturn),
    ] {
        for result in [0, 1, 0b1001] {
            callees.push(CallSummary {
                stack,
                flow,
                result: GprMask(result),
                stack_hypotheses: HypothesisSet::of(Hypothesis::RtlMeasured),
                ..ConservativeEffects::SUMMARY
            });
        }
    }
    callees.push(UNKNOWN_CALL);
    let none = HypothesisSet::EMPTY;
    let assumed = HypothesisSet::of(Hypothesis::AbiAssumed);
    let few = |kinds: &[Kind]| {
        kinds
            .iter()
            .flat_map(|&kind| [none, assumed].map(|set| Value::new(kind, set)))
            .collect::<Vec<_>>()
    };
    let loaded = |frame| origin(SITE, OriginKind::CallResult, frame);
    let stack = few(&[
        Kind::Entry {
            reg: ESP,
            delta: -8,
        },
        Kind::Entry { reg: ESP, delta: 4 },
        loaded(false),
        loaded(true),
        Kind::Top,
        Kind::TopF,
    ]);
    let given = few(&[
        Kind::Const(1),
        Kind::Entry {
            reg: ESP,
            delta: -4,
        },
        loaded(false),
        loaded(true),
        Kind::Top,
        Kind::TopF,
    ]);
    let mut counts = Counts::default();
    for keys in layouts() {
        for summary in 0..=callees.len() as u32 {
            // each argument register alone with the stack, and then the register that a
            // call keeps
            for (reg, values) in [(EAX, &given), (ECX, &given), (EDX, &given), (EBX, &stack)] {
                let inputs = [
                    Input::Reg(ESP, stack.clone()),
                    Input::Reg(reg, values.clone()),
                    Input::Escaped,
                    Input::Memory,
                ];
                check(&Op::Call { summary }, keys, &callees, &inputs, &mut counts);
            }
        }
    }
    eprintln!("{counts:?}");
    assert!(counts.pairs > 1_000_000, "{counts:?}");
    assert!(counts.from_below > 1_000, "{counts:?}");
}
