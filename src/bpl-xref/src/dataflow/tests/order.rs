//! What makes the fixed point the same for every visit order. A transfer depends on the
//! values of the positions, not on how the state keeps them, and rises with them.

use super::super::audit_program;
use super::super::domain::{self, Arena, EAX, EBP, EBX, ESI, Kind, Sets, Value};
use super::super::effects::{CallFlow, CallSummary, Preservation, StackDelta};
use super::super::hypotheses::HypothesisSet;
use super::super::sample;
use super::super::solve::{self, Meter, Unmetered, VisitOrder};
use super::super::state::State;
use super::super::transfer;
use super::interpreter::build;
use super::lattice::layouts;
use super::transfers::{apply, callees, op_on, state_on};
use crate::cfg::CfgResource;
use crate::locate::Exhaustion;
use crate::x86::GprMask;

/// The bytes of a block, one instruction each.
fn code(block: &[&[u8]]) -> Vec<Vec<u8>> {
    block.iter().map(|bytes| bytes.to_vec()).collect()
}

/// Two paths into the third block, one through `up`. The entry states, the union of the
/// hypotheses are the same in every order. The last block reads a position that is any value,
/// under no hypothesis of the store that a later one replaced.
fn same_in_every_order(blocks: [&[&[u8]]; 4], calls: Vec<CallSummary>) {
    let edges = [
        vec![(1, false), (2, false)],
        vec![(2, false)],
        vec![(3, false)],
        vec![],
    ];
    let sample = build(&blocks.map(code), &edges, calls);
    let mut sets = Sets::default();
    let mut solved = |order| solve::solve(&sample.program, order, &mut Unmetered, &mut sets);
    let first = solved(VisitOrder::ReversePostorder).expect("unmetered");
    assert_eq!(first.keys.len(), 1);
    for order in [VisitOrder::Postorder]
        .into_iter()
        .chain((1..60).map(VisitOrder::Shuffled))
    {
        let other = solved(order).expect("unmetered");
        assert_eq!(other.entry, first.entry, "{order:?}");
        assert_eq!(other.hypotheses, first.hypotheses, "{order:?}");
    }
    for seed in 1..60 {
        let audit = audit_program(&sample.program, seed, &mut Unmetered).expect("unmetered");
        assert_eq!(audit.order_divergences, 0, "{seed}");
        assert_eq!(audit.monotone_violations, 0, "{seed}");
        assert!(audit.idempotent, "{seed}");
    }
    let mut last = first.entry[3].clone();
    for op in sample.program.ops(&sample.program.blocks[3]) {
        transfer::apply_test(&mut last, op, 0x1000, &[], &first.keys);
    }
    assert_eq!(last.reg(EAX), Value::top_f(HypothesisSet::EMPTY));
}

/// The only position is an incoming argument. One path lists `NoAlias` on it, the other makes
/// the frame escape, and both then write it before ESP is lost.
#[test]
fn an_argument_written_after_a_store_elsewhere_drops_the_hypotheses_of_the_store() {
    same_in_every_order(
        [
            &[&[0x89, 0xe5]], // mov ebp, esp
            &[
                &[0x8d, 0x54, 0x24, 0x0c],       // lea edx, [esp+12]
                &[0x64, 0x89, 0x15, 0, 0, 0, 0], // mov fs:[0], edx
            ],
            &[
                &[0xc7, 0x05, 4, 0x40, 0x40, 0, 1, 0, 0, 0], // mov dword [0x404004], 1
                &[0xc7, 0x45, 8, 8, 0, 0, 0],                // mov dword [ebp+8], 8
                &[0x89, 0xc4],                               // mov esp, eax
            ],
            &[
                &[0x8b, 0x45, 8], // mov eax, [ebp+8]
            ],
        ],
        Vec::new(),
    );
}

/// The only position is a local, which EBX, kept under a hypothesis, addresses on one path
/// only. Both paths then write it through EBP before ESP is lost.
#[test]
fn a_local_written_after_a_store_under_a_hypothesis_drops_that_hypothesis() {
    let kept = |reg| (reg, Preservation::BodyProven);
    let callee = CallSummary {
        clobbers: GprMask(0b1101),
        result: GprMask(1),
        preserved: [
            (EBX, Preservation::BodyProvenUnderAbi),
            kept(ESI),
            kept(5),
            kept(EBP),
        ],
        stack: StackDelta::CalleePops(0),
        flow: CallFlow::Returns,
        stack_hypotheses: HypothesisSet::EMPTY,
        caller_frame: false,
    };
    same_in_every_order(
        [
            &[
                &[0x83, 0xec, 4],    // sub esp, 4
                &[0x89, 0xe3],       // mov ebx, esp
                &[0x89, 0xe5],       // mov ebp, esp
                &[0xe8, 0, 0, 0, 0], // call
            ],
            &[&[0x03, 0x1d, 0, 0x40, 0x40, 0]], // add ebx, [0x404000]
            &[
                &[0xc7, 0x03, 1, 0, 0, 0],    // mov dword [ebx], 1
                &[0xc7, 0x45, 0, 8, 0, 0, 0], // mov dword [ebp], 8
                &[0x89, 0xf4],                // mov esp, esi
            ],
            &[
                &[0x8b, 0x45, 0], // mov eax, [ebp]
            ],
        ],
        vec![callee],
    );
}

/// A block that writes every position of a side and then loses ESP gives a higher state from
/// a higher one, whatever the state lists.
#[test]
fn a_block_that_writes_a_whole_side_stays_monotone() {
    let blocks = [
        code(&[
            &[0x55],           // push ebp
            &[0x89, 0xe5],     // mov ebp, esp
            &[0x83, 0xec, 16], // sub esp, 16
            &[0x9c],           // pushfd
            &[0x31, 0xc0],     // xor eax, eax
        ]),
        code(&[
            &[0xc9],                            // leave
            &[0xc7, 0x45, 0xf8, 2, 0, 0, 0],    // mov dword [ebp-8], 2
            &[0xc7, 0x44, 0x24, 4, 8, 0, 0, 0], // mov dword [esp+4], 8
            &[0xc9],                            // leave
        ]),
        code(&[
            &[0x61],                   // popad
            &[0x8f, 0x45, 0xfc],       // pop dword [ebp-4]
            &[0x0f, 0xc7, 0x4d, 0xf8], // cmpxchg8b [ebp-8]
            &[0xc7, 0x03, 5, 0, 0, 0], // mov dword [ebx], 5
        ]),
        code(&[
            &[0x89, 0x55, 0xf8],    // mov [ebp-8], edx
            &[0xd9, 0x7d, 0xfe],    // fnstcw [ebp-2]
            &[0x64, 0x8b, 0x45, 0], // mov eax, fs:[ebp]
            &[0x8b, 0x75, 8],       // mov esi, [ebp+8]
        ]),
    ];
    let edges = [vec![(1, false)], vec![(2, false)], vec![(3, false)], vec![]];
    let sample = build(&blocks, &edges, Vec::new());
    let mut sets = Sets::default();
    let found = solve::solve(
        &sample.program,
        VisitOrder::ReversePostorder,
        &mut Unmetered,
        &mut sets,
    )
    .expect("unmetered");
    let mut random = 0x1357_9bdf;
    for _ in 0..4000 {
        for (at, block) in sample.program.blocks.iter().enumerate() {
            let mut low = found.entry[at].clone();
            let mut high = sample::degrade_test(&low, &found.keys, &mut random);
            for op in sample.program.ops(block) {
                transfer::apply_test(&mut low, op, 0x1000, &[], &found.keys);
                transfer::apply_test(&mut high, op, 0x1000, &[], &found.keys);
                assert!(
                    low.leq_test(&high, &found.keys),
                    "{op:?}\n{low:?}\n{high:?}"
                );
            }
        }
    }
}

/// Two states with the same values, one as writes left it and the other in the form that the
/// joins give, are still equal in every value after each transfer.
#[test]
fn a_transfer_depends_on_the_values_and_not_on_what_the_state_lists() {
    let callees = callees();
    let mut random = 0x0b5e_55ed;
    let mut other_base = 0u32;
    for keys in layouts() {
        for _ in 0..1500 {
            let mut state: State = state_on(&mut random, &keys);
            let mut form = state.clone();
            form.normalize(&keys);
            other_base += u32::from(form.base != state.base);
            for _ in 0..6 {
                if !state.reached() {
                    break;
                }
                let op = op_on(&mut random, &state, &keys, callees.len());
                for copy in [&mut state, &mut form] {
                    apply(copy, &op, &keys, &callees, None, &mut |_| Ok(()));
                }
                assert_eq!(state.regs, form.regs, "{op:?}");
                assert_eq!(state.memory, form.memory, "{op:?}");
                assert_eq!(state.escaped, form.escaped, "{op:?}");
                for index in 0..keys.len() {
                    assert_eq!(state.slot(index, &keys), form.slot(index, &keys), "{op:?}");
                }
            }
        }
    }
    assert!(other_base > 1000, "{other_base}");
}

/// The most bytes that a solution held, and the most that it may.
struct Held {
    most: u64,
    ceiling: u64,
}

impl Meter for Held {
    fn charge(&mut self, _units: u64) -> Result<(), Exhaustion> {
        Ok(())
    }

    fn hold(&mut self, bytes: u64) -> Result<(), Exhaustion> {
        self.most = self.most.max(bytes);
        if bytes > self.ceiling {
            return Err(Exhaustion::Cfg(CfgResource::Dataflow));
        }
        Ok(())
    }
}

/// The sets of a block that no other follows are held too, and a solution
/// that they take above the ceiling ends.
#[test]
fn the_sets_of_a_visit_that_changes_no_successor_are_held() {
    let block: Vec<Vec<u8>> = (0..64u8)
        .flat_map(|at| {
            [
                vec![0xb8, 2 * at, 0, 0, 0],     // mov eax, 2 * at
                vec![0xb9, 2 * at + 1, 0, 0, 0], // mov ecx, 2 * at + 1
                vec![0x0f, 0x45, 0xc1],          // cmovne eax, ecx
            ]
        })
        .collect();
    let sample = build(&[block], &[vec![]], Vec::new());
    let solve = |ceiling| {
        let mut sets = Sets::default();
        let mut meter = Held { most: 0, ceiling };
        let order = VisitOrder::ReversePostorder;
        let found = solve::solve(&sample.program, order, &mut meter, &mut sets).is_ok();
        (found, meter.most, sets)
    };
    let (found, most, sets) = solve(u64::MAX);
    assert!(found);
    assert_eq!(sets.len(), 64);
    assert!(most >= sets.bytes());
    assert!(!solve(most - 1).0);
}

/// Solutions with an arena each are compared by the atoms of their sets,
/// whose numbers change with the order of the visits.
#[test]
fn states_of_two_arenas_are_the_same_by_their_atoms() {
    let pair = |sets: &mut Sets, first: u32| {
        let mut arena = Arena::Building(sets);
        let constant = |value| Value::new(Kind::Const(value), HypothesisSet::EMPTY);
        domain::join(constant(first), constant(first + 1), &mut arena)
    };
    let (mut sets, mut others) = (Sets::default(), Sets::default());
    let (one, two) = (pair(&mut sets, 1), pair(&mut sets, 5));
    let (second, first) = (pair(&mut others, 5), pair(&mut others, 1));
    assert_ne!(one, first);
    let state = |value| {
        let mut state = State::entry();
        state.regs[EAX as usize] = value;
        state
    };
    assert!(state(one).same(&sets, &state(first), &others));
    assert!(state(two).same(&sets, &state(second), &others));
    assert!(!state(one).same(&sets, &state(second), &others));
    assert!(!state(one).same(&sets, &State::entry(), &others));
    let weaker = Value::new(first.kind(), HypothesisSet::from_bits(1));
    assert!(!state(one).same(&sets, &state(weaker), &others));
}
