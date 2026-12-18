//! Register states at a point.

use super::domain::{GPRS, Gpr, Kind, Value};
use super::hypotheses::{Hypothesis, HypothesisSet};

/// The eight registers at one point, and whether the point is reached only
/// if a call that may not return returns. A point that no execution reaches
/// has every register `Bot`, and a reached point has none.
///
/// The reach mark is not a hypothesis of the values. A value at a point
/// speaks only of the executions that reach the point, so it does not depend
/// on a call returning. The mark is true when every path from the entry
/// crosses such a call, the join is their conjunction, and `true` is the
/// lower element.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct State {
    pub(crate) regs: [Value; GPRS],
    pub(crate) needs_return: bool,
}

impl State {
    pub const UNREACHED: State = State {
        regs: [Value::BOT; GPRS],
        needs_return: true,
    };

    /// The state at the function entry, each register its own entry value.
    pub fn entry() -> State {
        State {
            regs: std::array::from_fn(|reg| Value::entry(reg as Gpr, 0)),
            needs_return: false,
        }
    }

    /// The state that an exception handler receives from a block whose entry
    /// has the reach mark `needs_return`. The RTL gives control with every
    /// register undefined, the frame pointer included until its restoration
    /// is measured.
    pub fn havoc(needs_return: bool) -> State {
        State {
            regs: [Value::top_f(HypothesisSet::EMPTY); GPRS],
            needs_return,
        }
    }

    pub fn reached(&self) -> bool {
        !self.regs[0].is_bot()
    }

    pub fn reg(&self, reg: Gpr) -> Value {
        self.regs[usize::from(reg)]
    }

    /// Joins `other` into `self`, and tells whether `self` changed.
    pub fn join_from(&mut self, other: &State) -> bool {
        let mut changed = false;
        if self.needs_return && !other.needs_return {
            self.needs_return = false;
            changed = true;
        }
        for (mine, theirs) in self.regs.iter_mut().zip(other.regs.iter()) {
            let joined = mine.join(*theirs);
            if joined != *mine {
                *mine = joined;
                changed = true;
            }
        }
        changed
    }

    pub fn leq(&self, other: &State) -> bool {
        (self.needs_return || !other.needs_return)
            && self
                .regs
                .iter()
                .zip(other.regs.iter())
                .all(|(mine, theirs)| mine.leq(*theirs))
    }

    /// Union of the hypotheses of every register.
    pub fn hypotheses(&self) -> HypothesisSet {
        self.regs.iter().fold(HypothesisSet::EMPTY, |set, value| {
            set.union(value.hypotheses())
        })
    }

    /// Whether every path to the point crosses a call that may not return.
    /// An unreached point is the lower element and has the mark too, so a
    /// consumer reads `reached` first.
    pub fn needs_return(&self) -> bool {
        self.needs_return
    }

    /// The hypotheses that a claim that the point is reached depends on,
    /// `Returns` when the reach mark is set.
    pub fn reach_hypotheses(&self) -> HypothesisSet {
        if self.needs_return {
            HypothesisSet::of(Hypothesis::Returns)
        } else {
            HypothesisSet::EMPTY
        }
    }
}

/// The registers before one instruction, as [`super::Solution::state_before`]
/// computes them. `is_fact` tells whether they come from an exact solution or
/// from a diagnostic.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StateView {
    pub(crate) state: State,
    pub(crate) exact: bool,
}

impl StateView {
    /// Whether the values are facts, from an `Exact` result. A view of a
    /// diagnostic solution is never a fact.
    pub fn is_fact(&self) -> bool {
        self.exact
    }

    /// The reach mark of the point, meaningful only when `reached`.
    pub fn needs_return(&self) -> bool {
        self.state.needs_return()
    }

    pub fn reach_hypotheses(&self) -> HypothesisSet {
        self.state.reach_hypotheses()
    }

    pub fn reached(&self) -> bool {
        self.state.reached()
    }

    pub fn reg(&self, reg: Gpr) -> Value {
        self.state.reg(reg)
    }

    pub fn kind(&self, reg: Gpr) -> Kind {
        self.state.reg(reg).kind()
    }

    pub fn state(&self) -> &State {
        &self.state
    }
}
