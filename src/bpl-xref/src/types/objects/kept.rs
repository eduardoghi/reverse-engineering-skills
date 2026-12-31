//! What is kept once and found again.

use std::hash::{DefaultHasher, Hash, Hasher};

use super::super::{Missing, TypeAnswer};
use super::{Role, Through};
use crate::dataflow::{Gpr, Pointed};
use crate::images::ImageVa;
use crate::{Budget, Result, Va};

/// Items that are found by their hash.
pub(super) struct Kept<T> {
    items: Vec<T>,
    /// Where each item is, from its hash on, twice as many as the items at
    /// least.
    slots: Vec<u32>,
}

const FREE: u32 = u32::MAX;

/// How many slots the first table has.
const FIRST: usize = 16;

impl<T> Default for Kept<T> {
    fn default() -> Self {
        Self {
            items: Vec::new(),
            slots: Vec::new(),
        }
    }
}

impl<T: Copy> Kept<T> {
    pub(super) fn clear(&mut self, budget: &mut Budget) -> Result<()> {
        budget.work(self.slots.len() as u64 / 16)?;
        self.items.clear();
        self.slots.fill(FREE);
        Ok(())
    }

    pub(super) fn get(&self, id: u32) -> &T {
        &self.items[id as usize]
    }

    /// The place of the item with this `hash` that `is` says to be the one.
    pub(super) fn find(
        &self,
        hash: u64,
        is: impl Fn(&T) -> bool,
        budget: &mut Budget,
    ) -> Result<Option<u32>> {
        if self.slots.is_empty() {
            return Ok(None);
        }
        let mut at = hash as usize & (self.slots.len() - 1);
        loop {
            budget.work(1)?;
            crate::look();
            match self.slots[at] {
                FREE => return Ok(None),
                id if is(self.get(id)) => return Ok(Some(id)),
                _ => at = (at + 1) & (self.slots.len() - 1),
            }
        }
    }

    /// Keeps an item that is not there, whose hash is `hash(&item)`.
    pub(super) fn add(
        &mut self,
        item: T,
        hash: impl Fn(&T) -> u64,
        budget: &mut Budget,
    ) -> Result<u32> {
        if 2 * (self.items.len() + 1) > self.slots.len() {
            let size = (2 * self.slots.len()).max(FIRST);
            budget.work((size + 2 * self.items.len()) as u64)?;
            budget.allocate(&mut self.slots, size)?;
            self.slots.clear();
            self.slots.resize(size, FREE);
            for id in 0..self.items.len() {
                let hash = hash(&self.items[id]);
                self.put(id as u32, hash, budget)?;
            }
        }
        let id = self.items.len() as u32;
        budget.push(&mut self.items, item)?;
        self.put(id, hash(&item), budget)?;
        Ok(id)
    }

    fn put(&mut self, id: u32, hash: u64, budget: &mut Budget) -> Result<()> {
        let mut at = hash as usize & (self.slots.len() - 1);
        while self.slots[at] != FREE {
            budget.work(1)?;
            crate::look();
            at = (at + 1) & (self.slots.len() - 1);
        }
        self.slots[at] = id;
        Ok(())
    }
}

/// A routine by what leads to it.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum Routine {
    /// Its code in the images.
    Code(ImageVa),
    /// The slot of its import. No image has its code.
    Slot(ImageVa),
    /// The jump through that slot. As code, what the names of this address say
    /// is asked, and here what the import does.
    Jump(ImageVa),
}

/// What is known of the routines that were asked about, since one can have any
/// number of records and be called from anywhere.
#[derive(Default)]
pub(super) struct Routines {
    roles: Kept<(Routine, Role)>,
    entries: Kept<((ImageVa, Gpr), TypeAnswer)>,
    passed: Kept<((ImageVa, Gpr), Passed)>,
}

/// What the callers of a routine that declares nothing pass in a register.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Passed {
    /// The type of all of it. It has none when that of one part is not known.
    pub answer: TypeAnswer,
    /// How many branches to the routine were read.
    pub branches: u32,
    /// The one with the lowest address, `None` without any.
    pub first: Option<Va>,
    /// The variables of other modules that part of its type comes from.
    pub through: Option<Through>,
    /// The addresses of its frame that one of them gives the routine. Only the question that is for
    /// ESP asks them all.
    pub(crate) given: Pointed,
}

impl Passed {
    /// Whether a caller that was not found may pass something else.
    pub fn is_open(&self) -> bool {
        let missing = self.answer.missing();
        missing.is_some_and(|missing| missing.contains(Missing::EveryCaller))
    }
}

impl Routines {
    pub(super) fn role(&self, asked: Routine, budget: &mut Budget) -> Result<Option<Role>> {
        let found = self
            .roles
            .find(hash(&asked), |(of, _)| *of == asked, budget)?;
        Ok(found.map(|id| self.roles.get(id).1))
    }

    pub(super) fn keep_role(
        &mut self,
        asked: Routine,
        role: Role,
        budget: &mut Budget,
    ) -> Result<()> {
        self.roles
            .add((asked, role), |(asked, _)| hash(asked), budget)?;
        Ok(())
    }

    /// What the routine has in a register as it starts.
    pub(super) fn entry(
        &self,
        asked: (ImageVa, Gpr),
        budget: &mut Budget,
    ) -> Result<Option<TypeAnswer>> {
        let found = self
            .entries
            .find(hash(&asked), |(of, _)| *of == asked, budget)?;
        Ok(found.map(|id| self.entries.get(id).1))
    }

    pub(super) fn keep_entry(
        &mut self,
        asked: (ImageVa, Gpr),
        answer: TypeAnswer,
        budget: &mut Budget,
    ) -> Result<()> {
        self.entries
            .add((asked, answer), |(asked, _)| hash(asked), budget)?;
        Ok(())
    }

    /// What the callers of the routine pass in a register, once they were read.
    pub(super) fn passed(
        &self,
        asked: (ImageVa, Gpr),
        budget: &mut Budget,
    ) -> Result<Option<&Passed>> {
        let found = self
            .passed
            .find(hash(&asked), |(of, _)| *of == asked, budget)?;
        Ok(found.map(|id| &self.passed.get(id).1))
    }

    pub(super) fn keep_passed(
        &mut self,
        asked: (ImageVa, Gpr),
        passed: Passed,
        budget: &mut Budget,
    ) -> Result<()> {
        self.passed
            .add((asked, passed), |(asked, _)| hash(asked), budget)?;
        Ok(())
    }
}

pub(super) fn hash(of: &impl Hash) -> u64 {
    let mut hasher = DefaultHasher::new();
    of.hash(&mut hasher);
    hasher.finish()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Items of one hash are looked at one by one, and each look is paid.
    #[test]
    fn a_search_pays_for_each_item_in_its_way() {
        const COUNT: u32 = 100;
        let mut kept = Kept::default();
        let mut budget = Budget::default();
        for item in 0..COUNT {
            let found = kept.find(0, |&other| other == item, &mut budget).unwrap();
            assert_eq!(found, None);
            assert_eq!(kept.add(item, |_| 0, &mut budget).unwrap(), item);
        }
        let paid = |item| {
            let mut budget = Budget::default();
            let found = kept.find(0, |&other| other == item, &mut budget).unwrap();
            (found, budget.used().work)
        };
        assert_eq!(paid(0), (Some(0), 1));
        assert_eq!(paid(COUNT - 1), (Some(COUNT - 1), u64::from(COUNT)));
        assert_eq!(paid(COUNT), (None, u64::from(COUNT) + 1));
        kept.clear(&mut Budget::default()).unwrap();
        let mut budget = Budget::default();
        assert_eq!(kept.find(0, |_| true, &mut budget).unwrap(), None);
    }

    /// The code at an address, the slot there and the jump there are three
    /// questions, also where the search for one passes by another.
    #[test]
    fn an_address_is_three_questions() {
        use crate::Va;
        use crate::program::ProgramSet;
        const KINDS: [fn(ImageVa) -> Routine; 3] = [Routine::Code, Routine::Slot, Routine::Jump];
        let at = |va| ImageVa {
            image: 0,
            va: Va(va),
        };
        for one in KINDS {
            for other in KINDS {
                if one(at(0)) == other(at(0)) {
                    continue;
                }
                let place = |of: Routine| hash(&of) as usize % FIRST;
                // Both start the search at one place of the first table.
                let va = (0..)
                    .find(|&va| place(one(at(va))) == place(other(at(va))))
                    .unwrap();
                let budget = &mut Budget::default();
                let mut routines = Routines::default();
                let cast = Role::AsClass(ProgramSet::EMPTY);
                routines.keep_role(one(at(va)), cast, budget).unwrap();
                assert_eq!(routines.role(other(at(va)), budget).unwrap(), None);
            }
        }
    }

    /// The same address in another image, or another register of it, is
    /// another question, also where the search for one passes by the other.
    #[test]
    fn each_routine_of_each_image_is_kept_apart() {
        use crate::Va;
        use crate::dataflow::{EAX, EDX};
        use crate::program::{ProgramSet, Supposition};
        use crate::types::Unknown;
        let budget = &mut Budget::default();
        let mut routines = Routines::default();
        let role = |image: usize, slot| {
            let cast = [Supposition::Declared, Supposition::GivenModules][usize::from(slot)];
            [Role::Other, Role::AsClass(ProgramSet::of(cast))][image]
        };
        let answer = |image: usize, reg| {
            let whys = [
                [Unknown::NoSelf, Unknown::NoField],
                [Unknown::NoValue, Unknown::NoResult],
            ];
            TypeAnswer::unknown(whys[image][usize::from(reg == EDX)])
        };
        for va in (0..400).map(Va) {
            for image in [0, 1] {
                let code = ImageVa { image, va };
                for (slot, routine) in [Routine::Code(code), Routine::Slot(code)]
                    .into_iter()
                    .enumerate()
                {
                    assert_eq!(routines.role(routine, budget).unwrap(), None);
                    let role = role(image, slot == 1);
                    routines.keep_role(routine, role, budget).unwrap();
                }
                for reg in [EAX, EDX] {
                    assert_eq!(routines.entry((code, reg), budget).unwrap(), None);
                    let answer = answer(image, reg);
                    routines.keep_entry((code, reg), answer, budget).unwrap();
                }
            }
        }
        for va in (0..400).map(Va) {
            for image in [0, 1] {
                let code = ImageVa { image, va };
                for (slot, routine) in [Routine::Code(code), Routine::Slot(code)]
                    .into_iter()
                    .enumerate()
                {
                    let found = routines.role(routine, budget).unwrap();
                    assert_eq!(found, Some(role(image, slot == 1)));
                }
                for reg in [EAX, EDX] {
                    let found = routines.entry((code, reg), budget).unwrap();
                    assert_eq!(found, Some(answer(image, reg)));
                }
            }
        }
    }
}
