//! What the code shows against the answers, as [`Denial`]s.
//!
//! They are found with nothing refused, whatever the caller refuses, and kept by the site and apart
//! from its answer, so an answer cannot state what one of them denies wherever it came from. A new
//! kind of [`Contrary`] has its words in [`told`] and nowhere else.

use std::cmp::Ordering;

use super::{Assumptions, Missing, Solved, unless_spent};
use crate::case::exhaustion_text;
use crate::cfg::{CfgResource, search_work};
use crate::denial::{Contrary, Denial};
use crate::locate::Exhaustion;
use crate::sorting::sort_by_key;
use crate::{Budget, Error};

/// The most of one answer that are shown as contradictions, and the most of the others.
pub(super) const SHOWN: usize = 4;

/// More bytes than one takes in either format, with its step, but for the name of its module, and
/// more than the step takes that counts the ones left out.
const BYTES: u64 = 1024;

/// What `what` does at `place`, in words, and what an answer lacks once that is shown.
fn told(what: Contrary, place: &str) -> (Missing, String) {
    match what {
        Contrary::Table(number) => {
            let value = number.map_or("a value".to_owned(), |number| format!("0x{number:08x}"));
            let text = format!(
                "the instruction at {place} leaves {value} where the object has the address of its \
                 table, which is that of no class that it can have"
            );
            (Missing::ObjectType, text)
        }
        Contrary::Unfollowed(number) => {
            let value = number.map_or("a value".to_owned(), |number| format!("0x{number:08x}"));
            let text = format!(
                "the function writes {value} in a way that is not followed, where the object may have \
                 the address of its table"
            );
            (Missing::ObjectType, text)
        }
        Contrary::Field(number) => {
            let text = format!(
                "the instruction at {place} leaves in a field the address 0x{number:08x}, of an \
                 object of a class that the field cannot have"
            );
            (Missing::ObjectType, text)
        }
        Contrary::OtherTable => {
            let text = format!(
                "the instruction at {place} may leave where the object has the address of its table \
                 something that is not known to be that of its class"
            );
            (Missing::ObjectType, text)
        }
        Contrary::OtherObject => {
            let text = format!(
                "the instruction at {place} may leave in the field of the object something that is \
                 not of its class"
            );
            (Missing::ObjectType, text)
        }
    }
}

/// What an answer lacks when the code shows `denial`.
pub(super) fn missing(denial: &Denial) -> Missing {
    told(denial.what, "").0
}

/// The step that tells of `denial`, whose address is `place`, and of the `limit` without which the
/// answer would have none.
pub(super) fn step(denial: &Denial, place: &str, limit: Option<Exhaustion>) -> String {
    let (_, mut text) = told(denial.what, place);
    if let Some(limit) = limit {
        text = format!(
            "the search for where an address or a value comes from stopped at the limit {}, so {text}",
            exhaustion_text(limit)
        );
    }
    if !denial.is_certain {
        text.push_str(" (possible, not certain on every way)");
    }
    text
}

/// What cannot hold together.
pub(super) fn assumptions(denial: &Denial) -> Assumptions {
    Assumptions {
        values: denial.values,
        program: denial.program,
    }
}

/// Those of one site that are shown, and how many others there are.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Denials<'t>(&'t [(usize, Denial)]);

impl<'t> Denials<'t> {
    fn of(self, is_certain: bool) -> &'t [(usize, Denial)] {
        let certain = self.0.partition_point(|(_, one)| one.is_certain);
        match is_certain {
            true => &self.0[..certain],
            false => &self.0[certain..],
        }
    }

    /// The contradictions.
    pub fn certain(self) -> impl Iterator<Item = &'t Denial> {
        self.of(true).iter().take(SHOWN).map(|(_, one)| one)
    }

    pub fn shown(self) -> impl Iterator<Item = &'t Denial> {
        let others = self.of(false).iter().take(SHOWN).map(|(_, one)| one);
        self.certain().chain(others)
    }

    /// The limit that alone gives them, `None` when one of them does not need it.
    pub fn limit(self) -> Option<Exhaustion> {
        let is_by_limit = !self.0.is_empty() && self.0.iter().all(|(_, one)| one.by_limit);
        is_by_limit.then_some(Exhaustion::Cfg(CfgResource::AddressSearch))
    }

    /// How many contradictions and how many of the others are not shown.
    pub fn left_out(self) -> [usize; 2] {
        [true, false].map(|is_certain| self.of(is_certain).len().saturating_sub(SHOWN))
    }
}

/// All those of a run.
#[derive(Default)]
pub(super) struct Denied {
    /// By the position of the site in the first trace, and those of each one in the order in which
    /// they are shown.
    all: Vec<(usize, Denial)>,
    /// The bytes paid for.
    #[cfg(test)]
    pub paid: u64,
}

impl Denied {
    /// Those of the site at `at`.
    pub fn of(&self, at: usize) -> Denials<'_> {
        let first = self.all.partition_point(|&(site, _)| site < at);
        let count = self.all[first..].partition_point(|&(site, _)| site == at);
        Denials(&self.all[first..][..count])
    }

    /// The work of [`Denied::of`].
    pub fn search_work(&self) -> u64 {
        2 * search_work(self.all.len())
    }

    /// Those that the traces of `solved` have, of the sites asked as `ascending` has them.
    /// They were found, so no quota takes them away. One that ends here only leaves the work for a
    /// budget of its own, which the sites bound.
    pub fn gather(
        solved: &Solved<'_, '_>,
        ascending: &[usize],
        budget: &mut Budget,
    ) -> Result<Self, Error> {
        let mut stop: Option<Exhaustion> = None;
        let gathered = Self::fill(solved, ascending, budget);
        match unless_spent(&mut stop, gathered)? {
            Some(denied) => Ok(denied),
            None => Self::fill(solved, ascending, &mut Budget::default()),
        }
    }

    fn fill(
        solved: &Solved<'_, '_>,
        ascending: &[usize],
        budget: &mut Budget,
    ) -> Result<Self, Error> {
        let mut denied = Self::default();
        solved.each_denial(budget, &mut |at, denial, budget: &mut Budget| {
            budget.push(&mut denied.all, (at, denial))
        })?;
        if denied.all.is_empty() {
            return Ok(denied);
        }
        denied.settle(budget)?;
        // One search of each site to be counted, one to be compared and one to be written.
        let sites = 3 * (solved.traced.sites.len() + ascending.len()) as u64;
        budget.work(sites * denied.search_work())?;
        // A character of a name takes at most 6 bytes, and it is in the item and in its step.
        let price = |denial: &Denial| {
            let module = solved.lists.module(denial.at.image);
            BYTES + 12 * module.map_or(0, <[u8]>::len) as u64
        };
        let mut paid = 0;
        for &at in ascending {
            paid += denied.of(at).shown().map(price).sum::<u64>();
        }
        budget.work(paid)?;
        #[cfg(test)]
        {
            denied.paid = paid;
        }
        Ok(denied)
    }

    /// Puts them in order, the contradictions of a site first and those with fewer names before the
    /// others, and drops the ones that say no more than another one.
    pub(super) fn settle(&mut self, budget: &mut Budget) -> Result<(), Error> {
        let names = Assumptions::ALL.names().count() as u64;
        // The names of two that have as many are compared too.
        for _ in 0..=names {
            budget.sort(self.all.len())?;
        }
        sort_by_key(&mut self.all, budget, |&(at, denial)| Ordered(at, denial))?;
        let mut kept = 0;
        // The site looked at, and where its first one is.
        let (mut last, mut first) = (None, 0);
        for at in 0..self.all.len() {
            let (site, one) = self.all[at];
            if last.replace(site) != Some(site) {
                first = kept;
            }
            budget.work((kept - first) as u64 + 1)?;
            let told = self.all[first..kept].iter_mut().find(|(_, other)| {
                let has_all = assumptions(other).is_subset(assumptions(&one));
                // The certain ones come first, so the other one is certain too.
                *other == one.only_by_limit(other.by_limit) || (one.is_certain && has_all)
            });
            match told {
                Some((_, other)) => other.by_limit &= one.by_limit,
                None => {
                    self.all[kept] = (site, one);
                    kept += 1;
                }
            }
        }
        self.all.truncate(kept);
        Ok(())
    }
}

#[cfg(test)]
impl Denied {
    pub fn from_list(all: Vec<(usize, Denial)>) -> Self {
        Self { all, paid: 0 }
    }

    pub fn list(&self) -> &[(usize, Denial)] {
        &self.all
    }
}

/// The order of the denials of a run.
struct Ordered(usize, Denial);

impl Ord for Ordered {
    fn cmp(&self, other: &Self) -> Ordering {
        let key = |Ordered(at, one): &Self| {
            let names = assumptions(one).names().count();
            (*at, !one.is_certain, names)
        };
        let names = |Ordered(_, one): &Self| assumptions(one).names();
        let module = |Ordered(_, one): &Self| (one.at, one.what);
        key(self)
            .cmp(&key(other))
            .then_with(|| names(self).cmp(names(other)))
            .then_with(|| module(self).cmp(&module(other)))
    }
}

impl PartialOrd for Ordered {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq for Ordered {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl Eq for Ordered {}
