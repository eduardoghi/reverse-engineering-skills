//! The different answers of a function, each one kept once.

use std::hash::{DefaultHasher, Hash, Hasher};

use super::super::{TypeAnswer, TypeEvidence};
use super::kept::Kept;
use crate::{Budget, Result};

/// The place of an answer in its [`Answers`]. The same answer has the same
/// one.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Id(u32);

#[derive(Default)]
pub(super) struct Answers(Kept<TypeAnswer>);

impl Answers {
    pub(super) fn clear(&mut self, budget: &mut Budget) -> Result<()> {
        self.0.clear(budget)
    }

    pub(super) fn get(&self, id: Id) -> &TypeAnswer {
        self.0.get(id.0)
    }

    pub(super) fn keep(&mut self, answer: TypeAnswer, budget: &mut Budget) -> Result<Id> {
        if let Some(id) = self.0.find(hash(&answer), |kept| *kept == answer, budget)? {
            return Ok(Id(id));
        }
        Ok(Id(self.0.add(answer, hash, budget)?))
    }
}

fn hash(answer: &TypeAnswer) -> u64 {
    let mut hasher = DefaultHasher::new();
    answer.hint().map(|(found, _)| found).hash(&mut hasher);
    match answer.evidence() {
        TypeEvidence::Proven(basis) => basis.hash(&mut hasher),
        TypeEvidence::Candidate { missing, basis } => (missing, basis).hash(&mut hasher),
        TypeEvidence::Unknown(why) => why.hash(&mut hasher),
        other => std::mem::discriminant(&other).hash(&mut hasher),
    }
    hasher.finish()
}
