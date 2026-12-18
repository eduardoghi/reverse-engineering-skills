//! Worklist fixed point over the blocks of one flow.
//!
//! The state of each block is kept at its entry. A visit applies the
//! micro-operations of the block to a copy of that state and joins the
//! result into every successor, `havoc` for an exception handler edge. A
//! successor whose entry changed is queued again. Every change raises an
//! entry strictly in a lattice of height `GPRS * VALUE_HEIGHT + 1` (the
//! registers and the reach mark), so a block is visited at most that many
//! times plus one, whatever the visit order, and the result is the least
//! fixed point, the same for every order.
//!
//! Each visit also unites the hypotheses of the state after every
//! operation. A state of an earlier visit is below the final one at the same
//! point, so the union over all visits is the union over every point of the
//! fixed point.
//!
//! Work is charged before each visit, the steps of its operations and the
//! comparisons of its joins, so a quota stops the iteration before any
//! state is computed past it and no partial state is ever a result.

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use super::domain::{ESP, GPRS, Kind, VALUE_HEIGHT, Value};
use super::effects::CallSummary;
use super::hypotheses::HypothesisSet;
use super::state::State;
use super::transfer::{Op, apply, known_esp};
use crate::locate::Exhaustion;

/// Work of one transfer step.
pub(crate) const STEP_WORK: u64 = 8;
/// Work of comparing one register in a join.
pub(crate) const JOIN_WORK: u64 = 1;
/// Work of ordering one block and one successor.
pub(crate) const ORDER_WORK: u64 = 1;
/// Work of checking one block and one successor for a stack conflict.
pub(crate) const CHECK_WORK: u64 = 1;

/// Strict rises of a block entry state, which bound its visits.
pub const STATE_HEIGHT: u32 = GPRS as u32 * VALUE_HEIGHT + 1;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Block {
    pub first_op: u32,
    pub ops: u32,
    pub first_succ: u32,
    pub succs: u32,
    /// Bytes that the `ret` ending the block removes beyond the return
    /// address, when the block returns from the function. A finally terminal
    /// returns into its continuation and has none.
    pub return_pop: Option<u16>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Succ {
    pub target: u32,
    /// An exception handler edge, which delivers `havoc`.
    pub exceptional: bool,
}

/// The micro-operations and successors of one flow.
#[derive(Debug, Default)]
pub(crate) struct Program {
    pub blocks: Vec<Block>,
    pub ops: Vec<Op>,
    pub succs: Vec<Succ>,
    pub entry: u32,
    pub summaries: Vec<CallSummary>,
}

impl Program {
    pub fn ops(&self, block: &Block) -> &[Op] {
        &self.ops[block.first_op as usize..(block.first_op + block.ops) as usize]
    }

    pub fn succs(&self, block: &Block) -> &[Succ] {
        &self.succs[block.first_succ as usize..(block.first_succ + block.succs) as usize]
    }

    /// The state after the operations of `block` from `entry`.
    pub fn exit(&self, block: &Block, entry: &State) -> State {
        let mut seen = HypothesisSet::EMPTY;
        self.exit_seen(block, entry, &mut seen)
    }

    /// `exit`, uniting into `seen` the hypotheses of the state at every
    /// point of the block.
    pub fn exit_seen(&self, block: &Block, entry: &State, seen: &mut HypothesisSet) -> State {
        let mut state = *entry;
        *seen = seen.union(state.hypotheses());
        for op in self.ops(block) {
            apply(&mut state, op, &self.summaries);
            *seen = seen.union(state.hypotheses());
        }
        state
    }
}

/// Order in which the worklist takes the queued blocks. The fixed point does
/// not depend on it.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum VisitOrder {
    /// Reverse postorder of a depth-first search from the entry.
    #[default]
    ReversePostorder,
    /// Postorder, the reverse of the default.
    Postorder,
    /// A pseudorandom priority per block from the seed.
    Shuffled(u64),
}

/// Charges the work of the dataflow before it is done.
pub(crate) trait Meter {
    fn charge(&mut self, units: u64) -> Result<(), Exhaustion>;
}

/// A meter that never refuses, for the tests.
#[cfg(test)]
pub(crate) struct Unmetered;

#[cfg(test)]
impl Meter for Unmetered {
    fn charge(&mut self, _units: u64) -> Result<(), Exhaustion> {
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Counts {
    /// Transfer steps, one per operation applied.
    pub steps: u64,
    pub block_visits: u64,
    /// Joins into a successor entry.
    pub joins: u64,
    /// Most visits of one block.
    pub max_block_visits: u32,
}

#[derive(Debug)]
pub(crate) struct Fixpoint {
    pub entry: Vec<State>,
    /// ESP after the operations of each block, from its last visit.
    pub exit_esp: Vec<Value>,
    pub counts: Counts,
    /// Union of the hypotheses of every point of every reached block.
    pub hypotheses: HypothesisSet,
}

/// Priority of each block in `order`, lower first. Blocks that the search
/// does not reach keep `u64::MAX`.
fn priorities(
    program: &Program,
    order: VisitOrder,
    meter: &mut dyn Meter,
) -> Result<Vec<u64>, Exhaustion> {
    let n = program.blocks.len();
    meter.charge(ORDER_WORK * (n as u64 + program.succs.len() as u64))?;
    let mut seen = vec![false; n];
    let mut post = Vec::with_capacity(n);
    let mut stack: Vec<(u32, u32)> = Vec::with_capacity(n);
    let entry = program.entry;
    seen[entry as usize] = true;
    stack.push((entry, 0));
    while let Some(&(at, next)) = stack.last() {
        let block = &program.blocks[at as usize];
        if next < block.succs {
            let target = program.succs[(block.first_succ + next) as usize].target;
            if let Some(top) = stack.last_mut() {
                top.1 += 1;
            }
            if !seen[target as usize] {
                seen[target as usize] = true;
                stack.push((target, 0));
            }
        } else {
            post.push(at);
            stack.pop();
        }
    }
    let mut priority = vec![u64::MAX; n];
    let mut seed = match order {
        VisitOrder::Shuffled(seed) => seed | 1,
        _ => 1,
    };
    let count = post.len() as u64;
    for (position, &block) in post.iter().enumerate() {
        let position = position as u64;
        priority[block as usize] = match order {
            VisitOrder::ReversePostorder => count - 1 - position,
            VisitOrder::Postorder => position,
            VisitOrder::Shuffled(_) => xorshift(&mut seed) >> 1,
        };
    }
    Ok(priority)
}

pub(crate) fn xorshift(seed: &mut u64) -> u64 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed
}

/// The least fixed point of `program` from the entry state.
pub(crate) fn solve(
    program: &Program,
    order: VisitOrder,
    meter: &mut dyn Meter,
) -> Result<Fixpoint, Exhaustion> {
    let n = program.blocks.len();
    let priority = priorities(program, order, meter)?;
    let mut entry = vec![State::UNREACHED; n];
    let mut exit_esp = vec![Value::BOT; n];
    let mut visits = vec![0u32; n];
    let mut queued = vec![false; n];
    let mut queue = BinaryHeap::with_capacity(n);
    let mut counts = Counts::default();
    let start = program.entry as usize;
    entry[start] = State::entry();
    queued[start] = true;
    queue.push(Reverse((priority[start], program.entry)));
    let mut hypotheses = HypothesisSet::EMPTY;
    while let Some(Reverse((_, at))) = queue.pop() {
        let at = at as usize;
        queued[at] = false;
        let block = &program.blocks[at];
        meter.charge(
            STEP_WORK * u64::from(block.ops) + JOIN_WORK * GPRS as u64 * u64::from(block.succs),
        )?;
        visits[at] += 1;
        counts.block_visits += 1;
        counts.max_block_visits = counts.max_block_visits.max(visits[at]);
        counts.steps += u64::from(block.ops);
        let exit = program.exit_seen(block, &entry[at], &mut hypotheses);
        exit_esp[at] = exit.reg(ESP);
        // A handler may run from any point of the block, so it is reached
        // only if the entry of the block is.
        let havoc = State::havoc(entry[at].needs_return);
        for succ in program.succs(block) {
            counts.joins += 1;
            let incoming = if succ.exceptional { &havoc } else { &exit };
            let target = succ.target as usize;
            if entry[target].join_from(incoming) && !queued[target] {
                queued[target] = true;
                queue.push(Reverse((priority[target], succ.target)));
            }
        }
    }
    Ok(Fixpoint {
        entry,
        exit_esp,
        counts,
        hypotheses,
    })
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct StackCheck {
    /// Returns whose ESP is known and is not the entry ESP.
    pub unbalanced_returns: u32,
    /// Blocks with two normal predecessors whose final ESP are known and
    /// differ.
    pub conflicting_joins: u32,
    /// Returns whose ESP is not known.
    pub unknown_returns: u32,
    /// Reached blocks whose entry ESP is not known.
    pub unknown_entries: u32,
}

impl StackCheck {
    pub fn conflict(&self) -> bool {
        self.unbalanced_returns > 0 || self.conflicting_joins > 0
    }
}

/// Stack conflicts of the final states. They are computed once the fixed
/// point is reached, so no visit order decides them.
pub(crate) fn check_stack(
    program: &Program,
    fixpoint: &Fixpoint,
    meter: &mut dyn Meter,
) -> Result<StackCheck, Exhaustion> {
    let n = program.blocks.len();
    meter.charge(CHECK_WORK * (n as u64 + program.succs.len() as u64))?;
    let mut check = StackCheck::default();
    let mut first: Vec<Option<Kind>> = vec![None; n];
    let mut conflicted = vec![false; n];
    for (at, block) in program.blocks.iter().enumerate() {
        if !fixpoint.entry[at].reached() {
            continue;
        }
        if known_esp(fixpoint.entry[at].reg(ESP)).is_none() {
            check.unknown_entries += 1;
        }
        let exit = fixpoint.exit_esp[at];
        if let Some(pop) = block.return_pop {
            let at_return = Value::new(
                super::domain::add(exit.kind(), Kind::Const((-4 - i32::from(pop)) as u32)),
                exit.hypotheses(),
            );
            match known_esp(at_return) {
                Some(Kind::Entry { reg: ESP, delta: 0 }) => {}
                Some(_) => check.unbalanced_returns += 1,
                None => check.unknown_returns += 1,
            }
        }
        let Some(known) = known_esp(exit) else {
            continue;
        };
        for succ in program.succs(block).iter().filter(|succ| !succ.exceptional) {
            let target = succ.target as usize;
            match first[target] {
                None => first[target] = Some(known),
                Some(other) if other != known && !conflicted[target] => {
                    conflicted[target] = true;
                    check.conflicting_joins += 1;
                }
                Some(_) => {}
            }
        }
    }
    Ok(check)
}

/// Bytes that `solve` and `check_stack` allocate for `blocks` blocks, an
/// upper bound charged before they run.
pub(crate) fn solver_bytes(blocks: u64) -> u64 {
    let per_block = size_of::<State>()
        + size_of::<Value>()
        + size_of::<u32>()
        + size_of::<bool>()
        + size_of::<Reverse<(u64, u32)>>()
        + size_of::<u64>()
        + size_of::<bool>()
        + size_of::<u32>()
        + size_of::<(u32, u32)>()
        + size_of::<Option<Kind>>()
        + size_of::<bool>();
    blocks.saturating_mul(per_block as u64)
}

/// Bytes of the state of the fixed point proper, the entry state and the
/// final ESP of each block, which the ceiling of the flow bounds.
pub(crate) fn state_bytes(blocks: u64) -> u64 {
    blocks.saturating_mul((size_of::<State>() + size_of::<Value>()) as u64)
}
