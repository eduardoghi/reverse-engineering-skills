//! Register states at a point.

use super::domain::{GPRS, Gpr, Kind, Value};
use super::hypotheses::HypothesisSet;

/// The eight registers at one point. A point that no execution reaches has
/// every register `Bot`, and a reached point has none.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct State {
    pub(crate) regs: [Value; GPRS],
}

impl State {
    pub const UNREACHED: State = State {
        regs: [Value::BOT; GPRS],
    };

    /// The state at the function entry, each register its own entry value.
    pub fn entry() -> State {
        State {
            regs: std::array::from_fn(|reg| Value::entry(reg as Gpr, 0)),
        }
    }

    /// The state that an exception handler receives. The RTL gives control
    /// with every register undefined, the frame pointer included until its
    /// restoration is measured.
    pub fn havoc() -> State {
        State {
            regs: [Value::top_f(HypothesisSet::EMPTY); GPRS],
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
        self.regs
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
}

/// The registers before one instruction, as [`super::Solution::state_before`]
/// computes them.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StateView {
    pub(crate) state: State,
}

impl StateView {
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
