//! The pass of the definitions. What it says of each operation against the transfer of the
//! dataflow, the shapes of code where a definition could be named wrong, and its charges. The
//! interpreter checks its answers on concrete executions.

use super::super::defs::{
    self, Asked, DEFINITIONS, DefSite, Defined, Definitions, Effect, FUNCTION, definition_ceiling,
};
use super::super::domain::{
    EAX, EBP, EBX, ECX, EDI, EDX, ESI, ESP, GPRS, Gpr, Kind, OriginKind, Part, ShiftOp, Value,
};
use super::super::effects::{CallFlow, CallSummary, ConservativeEffects, Preservation, StackDelta};
use super::super::hypotheses::{Hypothesis, HypothesisSet};
use super::super::points::Located;
use super::super::solve::{Meter, Program, Unmetered, VisitOrder, xorshift};
use super::super::state::SPENT;
use super::super::transfer::{self, BinOp, Mem, NO_REG, Op, Segment, Src, UnOp, View};
use super::interpreter::build;
use super::lattice::layouts;
use super::transfers::{apply, callees, op_on, state_on};
use crate::Va;
use crate::cfg::{search_work, sort_work};
use crate::locate::Exhaustion;
use crate::x86::{FlowControl, GprMask, decode_bytes};

const SITES: u32 = 0x1000;

/// What the operation numbered from `SITES` leaves in each register, the register it was copied
/// from at the start or `None` for a definition of its own, with the hypotheses added.
fn effect(op: &Op, summaries: &[CallSummary]) -> [(Option<Gpr>, HypothesisSet); GPRS] {
    let mut effect = Effect::NONE;
    effect.step(op, SITES * 8, summaries);
    let mut out = [(None, HypothesisSet::EMPTY); GPRS];
    for (reg, held) in effect.regs.iter().enumerate() {
        out[reg] = if held.id < FUNCTION {
            (Some(held.id as Gpr), held.hypotheses)
        } else {
            // A definition is named by the register that it wrote.
            assert_eq!(held.id, SITES * 8 + reg as u32);
            assert!(held.hypotheses.is_empty());
            (None, HypothesisSet::EMPTY)
        };
    }
    out
}

/// The registers that the instruction defines, and those that hold another register after it with
/// that one.
fn of(bytes: &[u8]) -> (Vec<Gpr>, Vec<(Gpr, Gpr)>) {
    let instruction = decode_bytes(bytes, Va(0x40_1000)).expect("valid instruction");
    assert_eq!(usize::from(instruction.len), bytes.len(), "{bytes:02x?}");
    let op = transfer::lower(&instruction, || 0);
    let (mut defined, mut copied) = (Vec::new(), Vec::new());
    for (reg, (from, hypotheses)) in (0..GPRS as Gpr).zip(effect(&op, &[])) {
        assert!(hypotheses.is_empty());
        match from {
            None => defined.push(reg),
            Some(from) if from != reg => copied.push((reg, from)),
            Some(_) => {}
        }
    }
    (defined, copied)
}

/// One instruction or more for each operation, and each form that writes a part of a register,
/// may not write it, writes several or none.
#[test]
fn each_instruction_defines_the_registers_that_it_writes() {
    let all: Vec<Gpr> = (0..GPRS as Gpr).collect();
    let cases: Vec<(&[u8], &[Gpr])> = vec![
        (&[0x90], &[]),                         // nop
        (&[0xb8, 1, 0, 0, 0], &[EAX]),          // mov eax, 1
        (&[0x8b, 0x43, 0x04], &[EAX]),          // mov eax, [ebx+4]
        (&[0xb0, 1], &[EAX]),                   // mov al, 1
        (&[0x88, 0xc4], &[EAX]),                // mov ah, al
        (&[0x66, 0x89, 0xc8], &[EAX]),          // mov ax, cx
        (&[0x89, 0x03], &[]),                   // mov [ebx], eax
        (&[0x01, 0xc8], &[EAX]),                // add eax, ecx
        (&[0x31, 0xc0], &[EAX]),                // xor eax, eax
        (&[0x21, 0xc0], &[]),                   // and eax, eax
        (&[0x09, 0xc0], &[]),                   // or eax, eax
        (&[0x20, 0xc0], &[]),                   // and al, al
        (&[0x21, 0xc8], &[EAX]),                // and eax, ecx
        (&[0x85, 0xc0], &[]),                   // test eax, eax
        (&[0x01, 0x03], &[]),                   // add [ebx], eax
        (&[0x42], &[EDX]),                      // inc edx
        (&[0xc1, 0xe2, 0x02], &[EDX]),          // shl edx, 2
        (&[0x8d, 0x4b, 0x04], &[ECX]),          // lea ecx, [ebx+4]
        (&[0x0f, 0xb6, 0xc9], &[ECX]),          // movzx ecx, cl
        (&[0x0f, 0xbe, 0x0b], &[ECX]),          // movsx ecx, byte [ebx]
        (&[0x0f, 0x44, 0xc1], &[EAX]),          // cmovz eax, ecx
        (&[0x0f, 0x94, 0xc0], &[EAX]),          // setz al
        (&[0x86, 0xc8], &[EAX, ECX]),           // xchg al, cl
        (&[0x86, 0xe0], &[EAX]),                // xchg al, ah
        (&[0x87, 0x03], &[EAX]),                // xchg [ebx], eax
        (&[0x99], &[EDX]),                      // cdq
        (&[0x50], &[ESP]),                      // push eax
        (&[0x9c], &[ESP]),                      // pushfd
        (&[0x60], &[ESP]),                      // pushad
        (&[0x5b], &[EBX, ESP]),                 // pop ebx
        (&[0x5c], &[ESP]),                      // pop esp
        (&[0x66, 0x5b], &[EBX, ESP]),           // pop bx
        (&[0x8f, 0x03], &[ESP]),                // pop [ebx]
        (&[0x61], &all),                        // popad
        (&[0xc9], &[ESP, EBP]),                 // leave
        (&[0xc3], &[ESP]),                      // ret
        (&[0xf7, 0xe1], &[EAX, EDX]),           // mul ecx
        (&[0x0f, 0xb1, 0x0b], &[EAX]),          // cmpxchg [ebx], ecx
        (&[0x0f, 0xc1, 0xc8], &[EAX, ECX]),     // xadd eax, ecx
        (&[0x0f, 0xa2], &[EAX, EBX, ECX, EDX]), // cpuid
        (&[0xf3, 0xa5], &[ECX, ESI, EDI]),      // rep movsd
        (&[0xac], &[EAX, ESI]),                 // lodsb
        (&[0x0f, 0xbd, 0xc1], &[EAX]),          // bsr eax, ecx
        (&[0x0f, 0xc8], &[EAX]),                // bswap eax
        (&[0xf4], &all),                        // hlt
        (&[0x62, 0x0b], &all),                  // bound ecx, [ebx]
    ];
    for (bytes, defined) in cases {
        assert_eq!(of(bytes), (defined.to_vec(), vec![]), "{bytes:02x?}");
    }
    // Copies of 32 bits. mov ecx, eax, mov eax, eax and xchg eax, edx.
    assert_eq!(of(&[0x89, 0xc1]), (vec![], vec![(ECX, EAX)]));
    assert_eq!(of(&[0x89, 0xc0]), (vec![], vec![]));
    assert_eq!(of(&[0x92]), (vec![], vec![(EAX, EDX), (EDX, EAX)]));
}

/// A call keeps what its effect keeps, under the hypothesis of each evidence, and defines the
/// rest, a register that it keeps and destroys and ESP included.
#[test]
fn a_call_defines_every_register_that_it_does_not_keep() {
    let summary = CallSummary {
        clobbers: GprMask(1 << EAX | 1 << ECX | 1 << EDI),
        result: GprMask(1 << EAX),
        preserved: [
            (EBX, Preservation::Assumed),
            (ESI, Preservation::BodyProvenUnderAbi),
            (EDI, Preservation::BodyProven),
            (EBP, Preservation::BodyProven),
        ],
        stack: StackDelta::CalleePops(0),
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
    let none = (None, HypothesisSet::EMPTY);
    let kept = |reg, preservation: Preservation| (Some(reg), preservation.hypotheses());
    assert_eq!(
        effect(&Op::Call { summary: 0 }, &[summary]),
        [
            none,
            kept(EBX, Preservation::Assumed),
            none,
            none,
            kept(ESI, Preservation::BodyProvenUnderAbi),
            none,
            none,
            kept(EBP, Preservation::BodyProven),
        ]
    );
    // Two evidences of one register, and the measured one.
    let twice = CallSummary {
        clobbers: GprMask(0),
        result: GprMask(0),
        preserved: [
            (EBX, Preservation::Assumed),
            (EBX, Preservation::Measured),
            (ESP, Preservation::BodyProven),
            (ESI, Preservation::Measured),
        ],
        ..summary
    };
    let found = effect(&Op::Call { summary: 0 }, &[twice]);
    let both = HypothesisSet::of(Hypothesis::AbiAssumed).with(Hypothesis::RtlMeasured);
    assert_eq!(found[usize::from(EBX)], (Some(EBX), both));
    assert_eq!(found[usize::from(ESI)], kept(ESI, Preservation::Measured));
    for reg in [EAX, ECX, EDX, EDI, ESP, EBP] {
        assert_eq!(found[usize::from(reg)], none, "{reg}");
    }
    // A call without a summary keeps nothing and may not return.
    let mut unknown = Effect::NONE;
    unknown.step(&Op::Call { summary: 7 }, SITES * 8, &[]);
    assert!(unknown.needs_return && unknown.regs.iter().all(|held| held.id >= FUNCTION));
    for flow in [
        CallFlow::Returns,
        CallFlow::MayNotReturn,
        CallFlow::NoReturn,
    ] {
        let mut effect = Effect::NONE;
        effect.step(
            &Op::Call { summary: 0 },
            0,
            &[CallSummary { flow, ..summary }],
        );
        assert_eq!(effect.needs_return, flow != CallFlow::Returns);
    }
}

fn view(random: &mut u64) -> View {
    let part = [Part::Full, Part::Full, Part::Low16, Part::Low8, Part::High8]
        [(xorshift(random) % 5) as usize];
    let regs = if matches!(part, Part::Low8 | Part::High8) {
        4
    } else {
        8
    };
    View {
        reg: (xorshift(random) % regs) as Gpr,
        part,
    }
}

/// A random operation on registers alone or from memory, of the kinds that `op_on` leaves out.
fn register_op(random: &mut u64) -> Op {
    let (dst, from) = (view(random), view(random));
    let src = match xorshift(random) % 4 {
        0 => Src::Imm((xorshift(random) % 9) as u32),
        1 => Src::Load(Mem {
            base: (xorshift(random) % 8) as u8,
            index: NO_REG,
            scale: 1,
            size: 4,
            bit: NO_REG,
            segment: Segment::Flat,
            prefixed: false,
            disp: 8,
        }),
        2 => Src::Reg(dst),
        _ => Src::Reg(from),
    };
    match xorshift(random) % 12 {
        0 | 1 => Op::Move { dst, src },
        2 => Op::Binary {
            op: [BinOp::Add, BinOp::Sub, BinOp::And, BinOp::Or, BinOp::Xor]
                [(xorshift(random) % 5) as usize],
            dst,
            src,
        },
        3 => Op::Unary {
            op: [UnOp::Inc, UnOp::Dec, UnOp::Neg, UnOp::Not][(xorshift(random) % 4) as usize],
            dst,
        },
        4 => Op::Shift {
            op: [ShiftOp::Shl, ShiftOp::Shr, ShiftOp::Sar][(xorshift(random) % 3) as usize],
            dst,
            count: src,
        },
        5 => Op::Lea {
            dst: dst.reg,
            base: from.reg,
            index: NO_REG,
            scale: 1,
            disp: (xorshift(random) % 3) as u32,
        },
        6 => Op::Extend {
            signed: xorshift(random).is_multiple_of(2),
            width: 8,
            dst,
            src,
        },
        7 => Op::CondMove { dst, src },
        8 => Op::SetCond { dst },
        9 | 10 => Op::Xchg { a: dst, b: from },
        _ => Op::Cdq,
    }
}

/// The variant of an operation, without a wildcard so that a new one asks for its case here.
fn variant(op: &Op) -> usize {
    match op {
        Op::Generic { .. } => 0,
        Op::Move { .. } => 1,
        Op::Store { .. } => 2,
        Op::Binary { .. } => 3,
        Op::Unary { .. } => 4,
        Op::Shift { .. } => 5,
        Op::Lea { .. } => 6,
        Op::Extend { .. } => 7,
        Op::CondMove { .. } => 8,
        Op::SetCond { .. } => 9,
        Op::Xchg { .. } => 10,
        Op::XchgMem { .. } => 11,
        Op::Cdq => 12,
        Op::Push { .. } => 13,
        Op::PushAll { .. } => 14,
        Op::Pop { .. } => 15,
        Op::PopAll { .. } => 16,
        Op::Leave => 17,
        Op::Call { .. } => 18,
        Op::Ret { .. } => 19,
    }
}

/// Every operation against the transfer of the dataflow, which is written apart. Where the pass
/// says that a register holds what another one held, the value is that value with exactly the
/// hypotheses that the pass lists. So a register whose value the transfer changes is defined.
#[test]
fn the_pass_moves_a_definition_only_where_the_transfer_moves_the_value() {
    let callees = callees();
    let mut random = 0x9b05_688c_2b3e_6c1f;
    let mut counts = [(0u64, 0u64); 20];
    for keys in layouts() {
        for _ in 0..3000 {
            let mut state = state_on(&mut random, &keys);
            // Most registers hold a value of their own, without hypotheses, so that a wrong
            // register or a lost hypothesis shows.
            for reg in 0..GPRS as Gpr {
                if reg != ESP && !xorshift(&mut random).is_multiple_of(4) {
                    let own = Kind::Origin {
                        site: 0x100 + u32::from(reg),
                        kind: super::super::OriginKind::Load,
                        frame: false,
                    };
                    state.regs[usize::from(reg)] = Value::new(own, HypothesisSet::EMPTY);
                }
            }
            let op = if xorshift(&mut random).is_multiple_of(2) {
                op_on(&mut random, &state, &keys, callees.len())
            } else {
                register_op(&mut random)
            };
            let before = state.regs;
            apply(&mut state, &op, &keys, &callees, None, &mut |_| Ok(()));
            let count = &mut counts[variant(&op)];
            for (reg, (from, hypotheses)) in effect(&op, &callees).into_iter().enumerate() {
                match from {
                    Some(from) => {
                        let expected = before[usize::from(from)].assuming(hypotheses);
                        assert_eq!(state.regs[reg], expected, "{reg} {op:?}");
                        count.0 += 1;
                    }
                    None => count.1 += 1,
                }
            }
        }
    }
    let without = |side: fn(&(u64, u64)) -> u64| -> Vec<usize> {
        (0..counts.len())
            .filter(|&at| side(&counts[at]) == 0)
            .collect()
    };
    let nothing = Op::Store {
        mem: Mem {
            base: ESP,
            index: NO_REG,
            scale: 1,
            size: 4,
            bit: NO_REG,
            segment: Segment::Flat,
            prefixed: false,
            disp: 0,
        },
        src: Src::Unknown,
    };
    assert_eq!(
        without(|count| count.0),
        [variant(&Op::PopAll { delta: 32 })],
        "{counts:?}"
    );
    assert_eq!(without(|count| count.1), [variant(&nothing)], "{counts:?}");
}

/// The definitions of `reg` before the instruction `op` of `block`, with their hypotheses.
fn before(sample: &Program, block: u32, op: u32, reg: Gpr) -> (Definitions, HypothesisSet, bool) {
    let located = [Located::Start {
        block,
        op,
        control: FlowControl::Next,
    }];
    let asked = [Asked {
        point: 0,
        after: false,
        reg,
    }];
    let mut out = [None];
    defs::solve_definitions(
        sample,
        &sample.summaries,
        0,
        VisitOrder::ReversePostorder,
        &located,
        &asked,
        &mut out,
        &mut Unmetered,
    )
    .expect("unmetered");
    let found = out[0].expect("a reached point");
    (found.definitions, found.values, found.needs_return)
}

fn code(blocks: &[&[&[u8]]]) -> Vec<Vec<Vec<u8>>> {
    let block = |block: &&[&[u8]]| block.iter().map(|bytes| bytes.to_vec()).collect();
    blocks.iter().map(block).collect()
}

const NOP: &[u8] = &[0x90];
const LOAD: &[u8] = &[0x8b, 0x03]; // mov eax, [ebx]
const CALL: &[u8] = &[0xe8, 0, 0, 0, 0];

fn one(site: DefSite) -> Definitions {
    Definitions::One(site)
}

fn operation(sample: &Program, op: usize, reg: Gpr) -> DefSite {
    DefSite::Operation(Va(u64::from(sample.sites[op])), reg)
}

/// A definition inside a loop reaches the next turn beside the one from before the loop. After
/// it runs again only its last execution is left, and a copy made before it holds the turn
/// before, so the copy never has that definition alone.
#[test]
fn a_copy_from_the_turn_before_is_not_the_last_definition() {
    // mov ecx, eax; mov eax, [ebx]; nop, again and again
    let blocks = code(&[&[NOP], &[&[0x89, 0xc1], LOAD, NOP], &[NOP]]);
    let edges = [vec![(1, false)], vec![(1, false), (2, false)], vec![]];
    let sample = build(&blocks, &edges, vec![]).program;
    let load = operation(&sample, 2, EAX);
    assert_eq!(before(&sample, 1, 2, EAX).0, one(load));
    let two = |found: Definitions| match found {
        Definitions::Few(sites) => sites.as_slice().to_vec(),
        other => panic!("{other:?}"),
    };
    for (block, op, reg) in [(1, 0, EAX), (1, 1, ECX), (1, 2, ECX), (2, 0, ECX)] {
        let found = before(&sample, block, op, reg).0;
        assert_eq!(
            two(found),
            [DefSite::Entry(EAX), load],
            "{block} {op} {reg}"
        );
        assert_eq!(found.single(), None);
    }
    // After the loop the load of the last turn is the only one.
    assert_eq!(before(&sample, 2, 0, EAX).0, one(load));
}

/// The entry of a handler and an `xchg [ebx], eax` that starts it share the address and the
/// register, and are two definitions.
#[test]
fn the_entry_of_a_handler_is_not_its_first_instruction() {
    let blocks = code(&[&[LOAD], &[&[0x87, 0x03], NOP], &[NOP]]);
    let edges = [
        vec![(1, true), (2, false)],
        vec![(1, false), (2, false)],
        vec![],
    ];
    let sample = build(&blocks, &edges, vec![]).program;
    let start = Va(u64::from(sample.sites[1]));
    let (handler, exchange) = (
        DefSite::HandlerEntry(start, EAX),
        DefSite::Operation(start, EAX),
    );
    assert_eq!(before(&sample, 1, 1, EAX).0, one(exchange));
    assert_eq!(
        before(&sample, 1, 1, EBX).0,
        one(DefSite::HandlerEntry(start, EBX))
    );
    match before(&sample, 1, 0, EAX).0 {
        Definitions::Few(sites) => assert_eq!(sites.as_slice(), [handler, exchange]),
        other => panic!("{other:?}"),
    }
    // The handler never sees the load of the block that it protects.
    assert_ne!(
        before(&sample, 1, 0, EAX).0.single(),
        Some(operation(&sample, 0, EAX))
    );
}

/// Up to [`DEFINITIONS`] of them are listed, in order, and one more makes the register unknown
/// without any hypothesis, whatever each path added.
#[test]
fn more_definitions_than_an_answer_lists_are_unknown() {
    for paths in 1..=DEFINITIONS + 2 {
        // Each path loads EAX, and the last also calls a routine that keeps EBX and EAX.
        let keeps = CallSummary {
            clobbers: GprMask(0),
            result: GprMask(0),
            preserved: [
                (EAX, Preservation::Assumed),
                (EBX, Preservation::BodyProven),
                (ESI, Preservation::Measured),
                (EDI, Preservation::BodyProvenUnderAbi),
            ],
            ..ConservativeEffects::SUMMARY
        };
        let mut blocks = vec![vec![NOP.to_vec()]];
        let mut edges = vec![(1..=paths as u32).map(|to| (to, false)).collect::<Vec<_>>()];
        for path in 1..=paths {
            let last = path == paths;
            let call = last.then(|| CALL.to_vec());
            blocks.push([LOAD.to_vec()].into_iter().chain(call).collect());
            edges.push(vec![(paths as u32 + 1, false)]);
        }
        blocks.push(vec![NOP.to_vec(), CALL.to_vec(), NOP.to_vec()]);
        edges.push(vec![]);
        let sample = build(&blocks, &edges, vec![keeps, keeps]).program;
        let (found, values, needs_return) = before(&sample, paths as u32 + 1, 0, EAX);
        let loads: Vec<DefSite> = (1..=paths).map(|op| operation(&sample, op, EAX)).collect();
        match found {
            Definitions::One(site) => assert_eq!(loads, [site]),
            Definitions::Few(sites) => assert_eq!(sites.as_slice(), loads),
            Definitions::Unknown => assert!(paths > DEFINITIONS),
        }
        assert_eq!(found == Definitions::Unknown, paths > DEFINITIONS);
        let assumed = HypothesisSet::of(Hypothesis::AbiAssumed);
        let expected = if paths > DEFINITIONS {
            HypothesisSet::EMPTY
        } else {
            assumed
        };
        assert_eq!(values, expected, "{paths}");
        // Nor does another call that keeps the register give a hypothesis to an unknown one.
        let later = before(&sample, paths as u32 + 1, 2, EAX);
        assert_eq!((later.0, later.1), (found, expected), "{paths}");
        // The other paths arrive without the call.
        assert_eq!(needs_return, paths == 1);
        // The same definition on every path keeps the hypothesis of one of them.
        for (reg, hypothesis) in [
            (EBX, HypothesisSet::EMPTY),
            (ESI, HypothesisSet::of(Hypothesis::RtlMeasured)),
            (EDI, HypothesisSet::of(Hypothesis::AbiBodyUnderAbi)),
        ] {
            let (found, values, _) = before(&sample, paths as u32 + 1, 0, reg);
            assert_eq!((found, values), (one(DefSite::Entry(reg)), hypothesis));
        }
    }
}

/// A path without the call that may not return reaches the blocks after a loop also when it
/// brings no other definition, as after a `popad`.
#[test]
fn the_reach_alone_brings_a_block_back() {
    let blocks = code(&[&[NOP], &[CALL], &[&[0x61]], &[NOP], &[NOP], &[NOP]]);
    for first in [vec![(1, false), (3, false)], vec![(3, false), (1, false)]] {
        for next in [vec![(3, false), (4, false)], vec![(4, false), (3, false)]] {
            let edges = [
                first.clone(),
                vec![(2, false)],
                next,
                vec![(2, false)],
                vec![(5, false)],
                vec![],
            ];
            let sample = build(&blocks, &edges, vec![ConservativeEffects::SUMMARY]).program;
            let (found, _, needs_return) = before(&sample, 5, 0, EAX);
            assert_eq!(
                (found, needs_return),
                (one(operation(&sample, 2, EAX)), false)
            );
            assert!(!before(&sample, 1, 0, EAX).2);
        }
    }
}

/// A hypothesis stays with the value when it is copied, and goes when the register is defined.
#[test]
fn a_hypothesis_follows_the_value_that_rests_on_it() {
    // call; mov ecx, ebx; xchg ecx, edx; mov ebx, [ebx]; nop
    let blocks = code(&[&[CALL, &[0x89, 0xd9], &[0x87, 0xca], &[0x8b, 0x1b], NOP]]);
    let sample = build(&blocks, &[vec![]], vec![ConservativeEffects::SUMMARY]).program;
    let assumed = HypothesisSet::of(Hypothesis::AbiAssumed);
    let none = HypothesisSet::EMPTY;
    let held = |reg| before(&sample, 0, 4, reg);
    assert_eq!(held(EDX), (one(DefSite::Entry(EBX)), assumed, true));
    assert_eq!(held(ESI), (one(DefSite::Entry(ESI)), assumed, true));
    assert_eq!(held(ECX), (one(operation(&sample, 0, EDX)), none, true));
    assert_eq!(held(EBX), (one(operation(&sample, 3, EBX)), none, true));
    assert_eq!(held(EAX), (one(operation(&sample, 0, EAX)), none, true));
}

/// Counts what was paid, and checks before each payment that the work done apart is at most it.
#[derive(Default)]
struct Paid {
    units: u64,
    ceiling: Option<u64>,
}

impl Meter for Paid {
    fn charge(&mut self, units: u64) -> Result<(), Exhaustion> {
        assert!(SPENT.with(|spent| spent.get()) <= self.units);
        if self
            .ceiling
            .is_some_and(|ceiling| self.units + units > ceiling)
        {
            return Err(Exhaustion::Cfg(crate::cfg::CfgResource::Dataflow));
        }
        self.units += units;
        Ok(())
    }
}

/// The work paid and done for every register at every point of `sample`, and the visits.
fn work_of(sample: &Program, ceiling: Option<u64>) -> Result<(u64, u64, u64), Exhaustion> {
    let mut paid = Paid { units: 0, ceiling };
    SPENT.with(|spent| spent.set(0));
    let solved = defs::solve_definitions(
        sample,
        &sample.summaries,
        0,
        VisitOrder::ReversePostorder,
        &[],
        &[],
        &mut [],
        &mut paid,
    )?;
    let visits = solved.visits;
    let done = SPENT.with(|spent| spent.get());
    assert!(done <= paid.units, "{done} > {}", paid.units);
    Ok((paid.units, done, visits))
}

/// A loop whose turns carry each register to the next, with `size` blocks in the body.
fn large_loop(size: usize) -> Program {
    let body: Vec<Vec<u8>> = [
        &[0x89, 0xc1][..], // mov ecx, eax
        &[0x89, 0xd0],     // mov eax, edx
        &[0x89, 0xda],     // mov edx, ebx
        &[0x8b, 0x1e],     // mov ebx, [esi]
    ]
    .iter()
    .map(|bytes| bytes.to_vec())
    .collect();
    let mut blocks = vec![vec![NOP.to_vec()]];
    let mut edges = vec![vec![(1, false)]];
    for at in 1..=size as u32 {
        blocks.push(body.clone());
        let next = if at == size as u32 { 1 } else { at + 1 };
        edges.push(vec![(next, false), (next, false)]);
    }
    build(&blocks, &edges, vec![]).program
}

fn many_calls(size: usize) -> Program {
    let blocks: Vec<Vec<Vec<u8>>> = (0..size)
        .map(|_| vec![CALL.to_vec(), LOAD.to_vec()])
        .collect();
    let edges: Vec<Vec<(u32, bool)>> = (1..=size as u32)
        .map(|next| {
            (next < size as u32)
                .then_some((next, false))
                .into_iter()
                .collect()
        })
        .collect();
    build(&blocks, &edges, vec![ConservativeEffects::SUMMARY; size]).program
}

/// `size` protected blocks in a row, each with a handler that goes back to the first block.
fn many_handlers(size: usize) -> Program {
    let blocks = vec![vec![LOAD.to_vec()]; 2 * size];
    let edges: Vec<Vec<(u32, bool)>> = (0..2 * size as u32)
        .map(|at| match at.checked_sub(size as u32) {
            Some(_) => vec![(0, false)],
            None if at + 1 == size as u32 => vec![(at + size as u32, true)],
            None => vec![(at + 1, false), (at + size as u32, true)],
        })
        .collect();
    build(&blocks, &edges, vec![]).program
}

/// Every step is paid before it runs, and twice the code costs twice the work, in one long loop,
/// in many calls and in many handlers.
#[test]
fn the_work_is_paid_first_and_grows_with_the_code() {
    for (name, make) in [
        ("loop", large_loop as fn(usize) -> Program),
        ("calls", many_calls),
        ("handlers", many_handlers),
    ] {
        let (small, large) = (make(200), make(400));
        let (paid, done, visits) = work_of(&small, None).unwrap();
        let (twice, _, more) = work_of(&large, None).unwrap();
        eprintln!("{name} paid {paid} and {twice}, done {done}, visits {visits} and {more}");
        assert!(twice <= 2 * paid + 64 && more <= 2 * visits, "{name}");
        // Most of what is paid is done.
        assert!(3 * done >= paid, "{name}");
        // Any ceiling below the need stops the pass, and the need itself does not.
        for ceiling in [0, 1, paid / 2, paid - 1] {
            let stopped = work_of(&small, Some(ceiling));
            assert_eq!(
                stopped,
                Err(Exhaustion::Cfg(crate::cfg::CfgResource::Dataflow))
            );
        }
        assert!(work_of(&small, Some(paid)).is_ok());
    }
}

/// The loads are paid before each step too, an answer with as many as it can have included, and
/// a block is read up to its last load only.
#[test]
fn the_loads_are_paid_first_and_read_only_their_blocks() {
    // Four blocks that load ecx, each through another register, and a common end. In the next
    // block a load of eax after many instructions, and nothing asked of the last block.
    let load = |reg: u8| vec![NOP.to_vec(), vec![0x8b, 0x08 | reg], vec![0x90]];
    let mut blocks = vec![vec![NOP.to_vec()]];
    blocks.extend([0, 1, 2, 3].map(load));
    let mut common = vec![NOP.to_vec(); 40];
    common.extend([LOAD.to_vec(), NOP.to_vec()]);
    blocks.push(common);
    blocks.push(vec![LOAD.to_vec(); 40]);
    let to = |at| vec![(at, false)];
    let edges = [
        vec![(1, false), (2, false), (3, false), (4, false)],
        to(5),
        to(5),
        to(5),
        to(5),
        to(6),
        vec![],
    ];
    let sample = build(&blocks, &edges, vec![]).program;
    let start = |block, op| Located::Start {
        block,
        op,
        control: FlowControl::Next,
    };
    let located = [start(5, 0), start(5, 41)];
    let asked = [(0, ECX), (1, EAX), (1, ECX)].map(|(point, reg)| Asked {
        point,
        after: false,
        reg,
    });
    let mut found = [None; 3];
    let run = |ceiling, found: &mut [Option<Defined>; 3]| {
        let solved = defs::solve_definitions(
            &sample,
            &sample.summaries,
            0,
            VisitOrder::ReversePostorder,
            &located,
            &asked,
            found,
            &mut Unmetered,
        )
        .unwrap();
        let mut paid = Paid { units: 0, ceiling };
        SPENT.with(|spent| spent.set(0));
        let mut loads = Vec::new();
        defs::follow_loads(
            &sample,
            &sample.summaries,
            0,
            &solved,
            found,
            &mut loads,
            &mut paid,
        )?;
        assert!(SPENT.with(|spent| spent.get()) <= paid.units);
        Ok((loads, paid.units))
    };
    let (loads, paid) = run(None, &mut found).unwrap();
    let sites: Vec<_> = loads.iter().map(|load| (load.site, load.base)).collect();
    let site = |op: usize| Va(u64::from(sample.sites[op]));
    let expected = [(2, EAX), (5, ECX), (8, EDX), (11, EBX), (53, EBX)];
    assert_eq!(sites, expected.map(|(op, reg)| (site(op), reg)));
    // The registers asked, a search for each of their nine definitions and their sort, a search
    // for each of the five blocks, the five loads and the steps before the load of each block.
    let steps = 4 + 40;
    let searches = 9 * search_work(sample.ops.len()) + 5 * search_work(sample.blocks.len());
    let expected = 3
        + searches
        + sort_work(9)
        + 5 * defs::ASKED_WORK
        + steps * defs::step_work(&sample.ops[0]);
    assert_eq!(paid, expected);
    // One register may have as many loads as definitions.
    let one = |found: &[Option<Defined>]| found[0].map(|found| found.definitions.sites().len());
    assert_eq!(one(&found), Some(defs::most_loads(1)));
    for ceiling in 0..paid {
        assert_eq!(
            run(Some(ceiling), &mut found),
            Err(Exhaustion::Cfg(crate::cfg::CfgResource::Dataflow))
        );
    }
}

/// Only a load of a whole register through one register, neither ESP nor EBP, is followed.
#[test]
fn only_a_load_through_one_register_is_followed() {
    let followed = |bytes: &[u8]| {
        let sample = build(&code(&[&[bytes, NOP]]), &[vec![]], vec![]).program;
        let located = [Located::Start {
            block: 0,
            op: 1,
            control: FlowControl::Next,
        }];
        let asked: Vec<Asked> = (0..GPRS as Gpr)
            .map(|reg| Asked {
                point: 0,
                after: false,
                reg,
            })
            .collect();
        let mut found = vec![None; asked.len()];
        let solved = defs::solve_definitions(
            &sample,
            &sample.summaries,
            0,
            VisitOrder::ReversePostorder,
            &located,
            &asked,
            &mut found,
            &mut Unmetered,
        )
        .unwrap();
        let mut loads = Vec::new();
        defs::follow_loads(
            &sample,
            &sample.summaries,
            0,
            &solved,
            &found,
            &mut loads,
            &mut Unmetered,
        )
        .unwrap();
        loads
            .iter()
            .map(|load| (load.base, load.offset, load.found.definitions))
            .collect::<Vec<_>>()
    };
    let entry = |reg| one(DefSite::Entry(reg));
    assert_eq!(followed(&[0x8b, 0x03]), [(EBX, 0, entry(EBX))]);
    assert_eq!(followed(&[0x8b, 0x40, 0xf8]), [(EAX, -8, entry(EAX))]);
    for (name, bytes) in [
        ("mov eax, [ebx+ecx]", &[0x8b, 0x04, 0x0b][..]),
        ("mov eax, [esp]", &[0x8b, 0x04, 0x24]),
        ("mov eax, [ebp-4]", &[0x8b, 0x45, 0xfc]),
        ("mov eax, [address]", &[0xa1, 0, 0, 0x40, 0]),
        ("mov eax, fs:[ebx]", &[0x64, 0x8b, 0x03]),
        ("mov ax, [ebx]", &[0x66, 0x8b, 0x03]),
        ("mov al, [ebx]", &[0x8a, 0x03]),
        ("movzx eax, byte [ebx]", &[0x0f, 0xb6, 0x03]),
        ("lea eax, [ebx]", &[0x8d, 0x03]),
        ("mov eax, ebx", &[0x89, 0xd8]),
        ("xchg eax, [ebx]", &[0x87, 0x03]),
        ("add eax, [ebx]", &[0x03, 0x03]),
    ] {
        assert_eq!(followed(bytes), [], "{name}");
    }
}

/// The ceiling grows by its weight per instruction from its constant and saturates.
#[test]
fn the_ceiling_of_the_pass_saturates() {
    use super::super::{DEFINITION_WORK_PER_FLOW, DEFINITION_WORK_PER_INSTRUCTION};
    assert_eq!(definition_ceiling(0), DEFINITION_WORK_PER_FLOW);
    assert_eq!(
        definition_ceiling(1000),
        1000 * DEFINITION_WORK_PER_INSTRUCTION + DEFINITION_WORK_PER_FLOW
    );
    assert_eq!(definition_ceiling(u64::MAX), u64::MAX);
}

/// Where the dataflow says what gave the value, what was stored has to come from there.
#[test]
fn what_was_stored_has_to_be_what_the_dataflow_names() {
    use crate::dataflow::defs::agrees;
    let origin = |site| {
        let kind = Kind::Origin {
            site,
            kind: OriginKind::Load,
            frame: false,
        };
        Value::new(kind, HypothesisSet::EMPTY)
    };
    let stored = |sites: &[u64]| {
        let sites: Vec<_> = sites
            .iter()
            .map(|&site| DefSite::Operation(Va(0x40_0000 + site), EAX))
            .collect();
        Definitions::of(&sites)
    };
    let entry = Definitions::One(DefSite::Entry(EAX));
    let number = Value::new(Kind::Const(5), HypothesisSet::EMPTY);
    let two = [origin(1), origin(2)];
    for (atoms, from, nil, agree) in [
        (&two[..1], stored(&[1]), false, Some(true)),
        (&two[..1], stored(&[1]), true, Some(false)),
        (&two[..1], stored(&[2]), false, Some(false)),
        (&two[..1], stored(&[1, 2]), false, Some(false)),
        (&two[..1], entry, false, Some(false)),
        (&two, stored(&[1, 2]), false, Some(true)),
        (&two, stored(&[2]), false, Some(true)),
        (&two, stored(&[2, 3]), false, Some(false)),
        (
            &[Value::any(false, HypothesisSet::EMPTY)],
            entry,
            true,
            None,
        ),
        (&[two[0], number], stored(&[3]), false, None),
    ] {
        assert_eq!(agrees(atoms, 0x40_0000, from, nil), agree, "{atoms:?}");
    }
}
