//! Why the definitions of a list have no type.

use super::answers::Id;
use crate::denial::Denial;
use crate::{Budget, Result};

/// All that the looks at what the function writes change, so one of them that is not to last is made
/// over a copy and leaves nothing behind.
#[derive(Default)]
pub(super) struct Reasons {
    /// The place in `stopped` of the reason of each definition, its own or that of one that it
    /// needs.
    pub(super) of: Vec<Option<u32>>,
    /// The definitions with a reason of their own.
    pub(super) stopped: Vec<(Id, u32)>,
    /// What the code shows against each of the last ones of `stopped`, in their order.
    pub(super) denied: Vec<Denial>,
}

impl Reasons {
    /// No reason for any of `count` definitions, whose work the caller charges.
    pub(super) fn start(&mut self, count: usize, budget: &mut Budget) -> Result<()> {
        let Self {
            of,
            stopped,
            denied,
        } = self;
        stopped.clear();
        denied.clear();
        of.clear();
        budget.allocate(of, count)?;
        of.resize(count, None);
        Ok(())
    }

    /// Makes it the same as `other`.
    pub(super) fn copy(&mut self, other: &Self, budget: &mut Budget) -> Result<()> {
        let Self {
            of,
            stopped,
            denied,
        } = other;
        copy(&mut self.of, of, budget)?;
        copy(&mut self.stopped, stopped, budget)?;
        copy(&mut self.denied, denied, budget)
    }

    /// The answer that says why the definition at `at` has no type, and the one that it comes from.
    pub(super) fn get(&self, at: usize) -> Option<(Id, u32)> {
        self.of[at].map(|reason| self.stopped[reason as usize])
    }

    /// What denies the definition at `at` itself, and not one that it needs.
    pub(super) fn denial(&self, at: usize) -> Option<Denial> {
        let reason = self.of[at]? as usize;
        let first = self.stopped.len() - self.denied.len();
        let own = self.stopped[reason].1 as usize == at;
        reason
            .checked_sub(first)
            .filter(|_| own)
            .map(|at| self.denied[at])
    }
}

fn copy<T: Copy>(to: &mut Vec<T>, from: &[T], budget: &mut Budget) -> Result<()> {
    to.clear();
    budget.work(from.len() as u64)?;
    budget.allocate(to, from.len())?;
    to.extend_from_slice(from);
    Ok(())
}
