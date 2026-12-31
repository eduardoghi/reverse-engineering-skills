//! The reach mark against a search of the graph, apart from the fixed point.

use super::super::audit_program;
use super::super::effects::CallFlow;
use super::super::solve::{self, Program, Unmetered, VisitOrder};
use super::super::transfer::{self, Op};
use super::interpreter::{Random, random_sample};

/// Whether some path from the entry to each operation, handlers included, goes past no call that
/// may not return, by block and operation. An edge leaves the end of its block.
fn free_paths(program: &Program) -> Vec<Vec<bool>> {
    let stops = |op: &Op| match *op {
        Op::Call { summary } => program.summaries[summary as usize].flow != CallFlow::Returns,
        _ => false,
    };
    let mut free = vec![false; program.blocks.len()];
    let mut next = vec![program.entry as usize];
    while let Some(at) = next.pop() {
        if std::mem::replace(&mut free[at], true) {
            continue;
        }
        let block = &program.blocks[at];
        if !program.ops(block).iter().any(stops) {
            next.extend(program.succs(block).iter().map(|succ| succ.target as usize));
        }
    }
    let blocks = program.blocks.iter().zip(free);
    blocks
        .map(|(block, free)| {
            let ops = program.ops(block);
            let first = ops.iter().position(stops).unwrap_or(ops.len());
            (0..ops.len()).map(|op| free && op <= first).collect()
        })
        .collect()
}

/// A point of an execution depends on the return of a call exactly when every path to it goes
/// past one that may not return.
#[test]
fn the_reach_mark_is_the_absence_of_a_path_without_calls() {
    let mut random = Random(0x9b05_688c_2b3e_6c1f);
    let (mut marked, mut free, mut opened) = (0, 0, 0);
    for seed in 0..3_000 {
        let program = random_sample(&mut random).program;
        let expected = free_paths(&program);
        let mut sets = Default::default();
        let order = VisitOrder::ReversePostorder;
        let solved = solve::solve(&program, order, &mut Unmetered, &mut sets).unwrap();
        for (at, block) in program.blocks.iter().enumerate() {
            let mut state = solved.entry[at].clone();
            if !state.reached() {
                assert!(!expected[at].contains(&true));
                continue;
            }
            for (op, expected) in program.ops(block).iter().zip(&expected[at]) {
                assert_eq!(!state.needs_return(), *expected, "{seed} {at}");
                if *expected {
                    free += 1
                } else {
                    marked += 1
                }
                transfer::apply_test(&mut state, op, 0x1000, &program.summaries, &solved.keys);
            }
            let called = !solved.entry[at].needs_return() && state.needs_return();
            opened += u32::from(called && program.succs(block).iter().any(|succ| succ.exceptional));
        }
        if seed < 300 {
            let audit = audit_program(&program, seed, &mut Unmetered).unwrap();
            assert!(audit.idempotent && audit.order_divergences == 0, "{seed}");
        }
    }
    // Blocks that call and then open a frame among them.
    assert!(
        marked > 0 && free > 0 && opened > 0,
        "{marked} {free} {opened}"
    );
}
