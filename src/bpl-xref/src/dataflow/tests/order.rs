//! What makes the fixed point the same for every visit order. A transfer depends on the
//! values of the positions, not on how the state keeps them, and rises with them.

use super::super::audit_program;
use super::super::domain::{self, Arena, EAX, EBP, EBX, ESI, Kind, Sets, Value};
use super::super::effects::{CallFlow, CallSummary, Preservation, StackDelta};
use super::super::hypotheses::HypothesisSet;
use super::super::sample;
use super::super::solve::{self, Meter, Unmetered, VisitOrder};
use super::super::state::{MAX_KEYS, State, search_work};
use super::super::transfer;
use super::interpreter::build;
use super::lattice::layouts;
use super::transfers::{apply, callees, op_on, state_on};
use crate::cfg::{CfgResource, sort_work};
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
        proof: HypothesisSet::EMPTY,
        left: crate::dataflow::Left::NOTHING,
        may: crate::dataflow::MayLeave::NOTHING,
        writes_nothing: false,
        moves_stack: false,
        gives_eax: crate::dataflow::GivesBack::Unknown,
        uses: GprMask(0),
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

/// The bytes that a solution held at each time, with the most of them, and the
/// most that it may.
#[derive(Default)]
struct Held {
    most: u64,
    each: Vec<u64>,
    ceiling: u64,
}

impl Meter for Held {
    fn charge(&mut self, _units: u64) -> Result<(), Exhaustion> {
        Ok(())
    }

    fn hold(&mut self, bytes: u64) -> Result<(), Exhaustion> {
        self.most = self.most.max(bytes);
        self.each.push(bytes);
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
        let mut meter = Held {
            ceiling,
            ..Held::default()
        };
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

/// The positions are those next to the entry ESP, the lower one of two that are
/// as near, and the list of all of them is paid for and held.
#[test]
fn the_positions_that_a_flow_names_are_sorted_for_what_was_paid() {
    const PUSHES: i32 = 3000;
    // The offsets of the entry ESP that each push reads and writes.
    let read = |at: i32| 4 * ((at * 1021) % PUSHES - 40);
    let write = |at: i32| -4 * (at + 2);
    let mut block = vec![vec![0x55], vec![0x8b, 0xec]]; // push ebp; mov ebp, esp
    block.extend((0..PUSHES).map(|at| {
        let mut push = vec![0xff, 0xb5]; // push dword [ebp+disp]
        push.extend((read(at) + 4).to_le_bytes());
        push
    }));
    let sample = build(&[block], &[vec![]], Vec::new());
    let solve = |ceiling| {
        let mut meter = Held {
            ceiling,
            ..Held::default()
        };
        let order = VisitOrder::ReversePostorder;
        crate::LOOKED.set(0);
        let found = solve::solve(&sample.program, order, &mut meter, &mut Sets::default());
        (found, meter, crate::LOOKED.get())
    };
    let (found, held, looked) = solve(u64::MAX);
    let most = held.most;
    let found = found.expect("unmetered");
    let mut keys: Vec<i32> = (0..PUSHES).flat_map(|at| [read(at), write(at)]).collect();
    keys.push(-4);
    let all = keys.len();
    keys.sort_unstable();
    keys.dedup();
    let distinct = keys.len();
    keys.sort_by_key(|key| (key.unsigned_abs(), *key));
    keys.truncate(MAX_KEYS);
    keys.sort_unstable();
    assert_eq!(found.keys, keys);
    assert_eq!(found.phases.found_keys as usize, distinct);
    let sort = all as u64 + sort_work(all);
    let steps = solve::STEP_WORK * found.phases.first.steps;
    let near = search_work(distinct) + MAX_KEYS as u64;
    assert_eq!(found.phases.key_work, steps + sort + near);
    assert!(looked > 0 && looked <= sort, "{looked} for {sort}");
    // Each list with the one that takes its items, and then the last one with
    // half of what it has.
    let mut lists = vec![64];
    while lists[lists.len() - 1] < all {
        lists.push(2 * lists[lists.len() - 1]);
    }
    let last = lists[lists.len() - 1] + all / 2;
    let bytes: Vec<u64> = std::iter::once(64)
        .chain(lists.windows(2).map(|two| two[0] + two[1]))
        .chain([last])
        .map(|items| (items * size_of::<i32>()) as u64)
        .collect();
    let paid = held.each.windows(bytes.len()).any(|held| {
        let states = held[0].checked_sub(bytes[0]);
        states.is_some_and(|states| {
            held.iter()
                .zip(&bytes)
                .all(|(&all, one)| all == states + one)
        })
    });
    assert!(paid, "{bytes:?} of {:?}", held.each);
    assert!(solve(most).0.is_ok());
    assert!(solve(most - 1).0.is_err());
}
