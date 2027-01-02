//! Counts over the points of a solution, for the measures of the probes.
//!
//! The census replays each reached block once from its final entry, as the
//! points do, and joins the exits of the predecessors of each loop head again
//! without `alpha` to count what `alpha` gave up. It runs after the analysis
//! and reserves its memory as temporary memory of the session, but charges no
//! work, so the work of the analysis stays what it was.

use super::Solution;
use super::domain::{Arena, ESP, GPRS, Kind, Value};
use super::hypotheses::Hypothesis;
use super::solve::{self, Program};
use super::state::State;
use super::transfer::{self, Cx, Place};
use crate::cfg::CfgBudget;

/// The counts of one solution.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Census {
    /// Reached instructions.
    pub points: u64,
    /// Points whose ESP is not a known frame address.
    pub esp_unknown: u64,
    /// Points whose ESP is `TopF`.
    pub esp_any: u64,
    /// Points after a frame address escaped.
    pub escaped: u64,
    /// Accesses to memory through a frame address.
    pub frame_accesses: u64,
    /// Those that no position follows, an unknown place or an offset outside
    /// the keys.
    pub outside_keys: u64,
    /// Register values at the points that say something (not `TopF`).
    pub values: u64,
    /// Those that list `AbiAssumed`.
    pub abi_values: u64,
    /// Locations of the loop heads that the join without `alpha` leaves a
    /// set or `Bits` and `alpha` makes `Top`.
    pub alpha_losses: u64,
    /// Loop heads.
    pub loop_heads: u64,
}

/// Bytes of one state with every position.
fn state_size(keys: usize) -> usize {
    size_of::<State>() + size_of::<Vec<(u8, Value)>>() + keys * size_of::<(u8, Value)>()
}

/// The census of `solution`, the solution of `program`. `None` when the
/// session has no room for its temporary memory.
pub(crate) fn census(
    budget: &mut CfgBudget<'_>,
    program: &Program,
    solution: &Solution,
) -> Option<Census> {
    let keys = solution.keys();
    let heads = solve::loop_heads(program);
    let bytes = (heads.len() * size_of::<bool>()
        + heads.iter().filter(|&&head| head).count() * state_size(keys.len())
        + program.blocks.len() * size_of::<Option<State>>()
        + state_size(keys.len())) as u64;
    budget.reserve_temp(bytes).ok()?;
    let mut census = Census {
        loop_heads: heads.iter().filter(|&&head| head).count() as u64,
        ..Census::default()
    };
    let mut joined: Vec<Option<State>> = vec![None; program.blocks.len()];
    let entries = &solution.states;
    for (at, block) in program.blocks.iter().enumerate() {
        let mut state = entries[at].clone();
        if !state.reached() {
            continue;
        }
        // The census only measures, so its replays are not charged.
        let mut cx = Cx {
            summaries: &solution.summaries,
            writes: &solution.writes,
            changed: 0,
            keys,
            changes: &solution.changes,
            arena: Arena::Reading(solution.sets()),
            pay: &mut |_| Ok(()),
            ranks: None,
        };
        for (op, &site) in program.ops(block).iter().zip(program.sites(block)) {
            count(&mut census, &state, op, &cx);
            transfer::apply(&mut state, op, site, &mut cx).ok()?;
        }
        for succ in program.succs(block) {
            let target = succ.target as usize;
            if !heads[target] || succ.exceptional {
                continue;
            }
            let slot = joined[target].get_or_insert(State::UNREACHED);
            slot.join_from(&state, keys, &mut Arena::Reading(solution.sets()));
        }
    }
    for (at, state) in joined.iter().enumerate() {
        let Some(state) = state else { continue };
        let entry = &entries[at];
        if !entry.reached() || !state.reached() {
            continue;
        }
        let locations = (0..GPRS as u8)
            .map(|reg| state.reg(reg))
            .chain((0..keys.len()).map(|index| state.slot(index, keys)));
        census.alpha_losses += locations
            .filter(|value| matches!(value.kind(), Kind::Set(_) | Kind::Bits { .. }))
            .count() as u64;
    }
    drop(joined);
    budget.release_temp(bytes, crate::cfg::FaultSite::DataflowTemp);
    Some(census)
}

fn count(census: &mut Census, state: &State, op: &transfer::Op, cx: &Cx<'_>) {
    census.points += 1;
    let esp = state.reg(ESP).kind();
    census.esp_unknown += u64::from(!matches!(esp, Kind::Entry { reg: ESP, .. }));
    census.esp_any += u64::from(esp == Kind::TopF);
    census.escaped += u64::from(state.escaped());
    for reg in 0..GPRS as u8 {
        let value: Value = state.reg(reg);
        if value.kind() != Kind::TopF && !value.is_bot() {
            census.values += 1;
            census.abi_values += u64::from(value.hypotheses().contains(Hypothesis::AbiAssumed));
        }
    }
    transfer::memory_operands(op, |mem| {
        match transfer::place(state, mem, cx.arena.sets()).0 {
            Place::Frame(offset) => {
                census.frame_accesses += 1;
                census.outside_keys += u64::from(cx.keys.binary_search(&offset).is_err());
            }
            Place::AnyFrame => {
                census.frame_accesses += 1;
                census.outside_keys += 1;
            }
            Place::Other | Place::Thread(_) => {}
        }
    });
}
