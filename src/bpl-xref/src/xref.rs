use std::cmp::Ordering;

use crate::cfg::search_work;
use crate::sorting::sort_by_key;
use crate::strings::{for_each_section_bytes, in_code};
use crate::symbols::{Relocations, TableState, TableStatus};
use crate::{Budget, Error, PeView, Result, Va};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReferenceSource {
    Relocation,
    CodeScan,
}

pub struct ReferenceIndex {
    source: ReferenceSource,
    entries: Vec<(Va, Va)>,
    cache: Vec<(Va, Vec<Va>)>,
    status: TableStatus,
}

impl ReferenceIndex {
    pub fn build(image: &PeView<'_>, budget: &mut Budget) -> Result<Self> {
        let mut entries = Vec::new();
        let status = Relocations::scan_highlow(image, budget, |budget, patched| {
            if let Some(value) = patched.value(budget)? {
                budget.push(&mut entries, (Va(u64::from(value)), patched.va()))?;
            }
            Ok(())
        })?;
        if status.state() == TableState::Absent {
            return Ok(Self {
                source: ReferenceSource::CodeScan,
                entries,
                cache: Vec::new(),
                status,
            });
        }
        budget.sort(entries.len())?;
        sort_by_key(&mut entries, budget, |&item| item)?;
        entries.dedup();
        Ok(Self {
            source: ReferenceSource::Relocation,
            entries,
            cache: Vec::new(),
            status,
        })
    }

    pub fn status(&self) -> &TableStatus {
        &self.status
    }

    pub fn source(&self) -> ReferenceSource {
        self.source
    }

    pub fn is_cached(&self, target: Va) -> bool {
        self.cache
            .binary_search_by_key(&target, |&(key, _)| key)
            .is_ok()
    }

    pub fn cache_is_sorted(&self) -> bool {
        self.cache.windows(2).all(|pair| pair[0].0 < pair[1].0)
    }

    pub fn references(
        &mut self,
        image: &PeView<'_>,
        targets: &[Va],
        budget: &mut Budget,
    ) -> Result<Vec<(Va, Va)>> {
        let mut refs = Vec::new();
        match self.source {
            ReferenceSource::Relocation => {
                let lookup = search_work(self.entries.len());
                for &target in targets {
                    budget.work(lookup)?;
                    let start = self.entries.partition_point(|&(key, _)| {
                        crate::look();
                        key < target
                    });
                    for &(_, site) in self.entries[start..]
                        .iter()
                        .take_while(|&&(key, _)| key == target)
                    {
                        budget.push(&mut refs, (site, target))?;
                    }
                }
            }
            ReferenceSource::CodeScan => {
                self.prepare_targets(image, targets, budget)?;
                let lookup = search_work(self.cache.len());
                for &target in targets {
                    budget.work(lookup)?;
                    let index = self
                        .cache
                        .binary_search_by_key(&target, looked_at)
                        .expect("prepared target");
                    for &site in &self.cache[index].1 {
                        budget.push(&mut refs, (site, target))?;
                    }
                }
            }
        }
        budget.sort(refs.len())?;
        sort_by_key(&mut refs, budget, |&(site, _)| site)?;
        budget.work(refs.len() as u64)?;
        refs.dedup();
        Ok(refs)
    }

    /// Whether the dword at `at` is relocated and has the address `target`.
    pub(crate) fn has(&self, target: Va, at: Va, budget: &mut Budget) -> Result<bool> {
        budget.work(search_work(self.entries.len()))?;
        Ok(self.entries.binary_search(&(target, at)).is_ok())
    }

    /// Whether a relocated dword has the address `target`.
    pub(crate) fn is_relocated(&self, target: Va, budget: &mut Budget) -> Result<bool> {
        budget.work(search_work(self.entries.len()))?;
        let first = self.entries.partition_point(|&(value, _)| value < target);
        Ok(self
            .entries
            .get(first)
            .is_some_and(|&(value, _)| value == target))
    }

    /// The relocated dwords with an address from `from` up to `to`, by the
    /// address and then by where the dword is.
    pub(crate) fn relocated_between(
        &self,
        from: Va,
        to: Va,
        budget: &mut Budget,
    ) -> Result<&[(Va, Va)]> {
        if self.source != ReferenceSource::Relocation {
            return Err(Error::Malformed("addresses without relocations"));
        }
        budget.work(2 * search_work(self.entries.len()))?;
        let first = self.entries.partition_point(|&(value, _)| value < from);
        let last = self.entries.partition_point(|&(value, _)| value < to);
        let found = &self.entries[first..last.max(first)];
        budget.work(found.len() as u64)?;
        Ok(found)
    }

    /// The first address from `from` on that a relocated dword has.
    pub(crate) fn next_relocated(&self, from: Va, budget: &mut Budget) -> Result<Option<Va>> {
        budget.work(search_work(self.entries.len()))?;
        let next = self.entries.partition_point(|&(value, _)| value < from);
        Ok(self.entries.get(next).map(|&(value, _)| value))
    }

    pub fn prepare_targets(
        &mut self,
        image: &PeView<'_>,
        targets: &[Va],
        budget: &mut Budget,
    ) -> Result<()> {
        if self.source == ReferenceSource::Relocation {
            return Ok(());
        }
        let cache_lookup = search_work(self.cache.len());
        let mut missing = Vec::new();
        for &target in targets {
            budget.work(cache_lookup)?;
            if self.cache.binary_search_by_key(&target, looked_at).is_err() {
                budget.push(&mut missing, target)?;
            }
        }
        if missing.is_empty() {
            return Ok(());
        }
        budget.sort(missing.len())?;
        sort_by_key(&mut missing, budget, |&item| item)?;
        missing.dedup();
        let mut prepared: Vec<(Va, Vec<Va>)> = Vec::new();
        for &target in &missing {
            budget.push(&mut prepared, (target, Vec::new()))?;
        }
        for_each_section_bytes(image, true, budget, |budget, va, bytes| {
            if bytes.len() < 4 {
                return Ok(());
            }
            let lookup = u64::from(missing.len().max(1).ilog2() + 1);
            budget.work((bytes.len() as u64).saturating_mul(lookup))?;
            for offset in 0..=bytes.len() - 4 {
                let raw = &bytes[offset..offset + 4];
                let value = Va(u64::from(u32::from_le_bytes([
                    raw[0], raw[1], raw[2], raw[3],
                ])));
                if let Some(position) = place_of(&missing, value) {
                    budget.push(&mut prepared[position].1, Va(va.0 + offset as u64))?;
                }
            }
            Ok(())
        })?;
        for (_, sites) in &mut prepared {
            budget.sort(sites.len())?;
            sort_by_key(sites, budget, |&item| item)?;
            budget.work(sites.len() as u64)?;
            sites.dedup();
        }
        // Nothing is refused once the cache changes, so it stays in order. Both
        // lists are, and the last one of the two goes to the last free place.
        let mut before = self.cache.len();
        let all = before.saturating_add(prepared.len());
        budget.allocate(&mut self.cache, all)?;
        budget.work(all as u64)?;
        self.cache.resize_with(all, || (Va(0), Vec::new()));
        for place in (0..all).rev() {
            let Some(next) = prepared.last() else {
                break;
            };
            if before > 0 && self.cache[before - 1].0 > next.0 {
                before -= 1;
                self.cache.swap(before, place);
            } else if let Some(next) = prepared.pop() {
                self.cache[place] = next;
            }
        }
        Ok(())
    }

    pub fn references_with_kind(
        &mut self,
        image: &PeView<'_>,
        targets: &[Va],
        budget: &mut Budget,
    ) -> Result<Vec<(bool, Va)>> {
        let refs = self.references(image, targets, budget)?;
        let mut result = Vec::new();
        for (site, _) in refs {
            budget.push(&mut result, (in_code(image, site), site))?;
        }
        Ok(result)
    }

    pub fn references_with_target(
        &mut self,
        image: &PeView<'_>,
        targets: &[Va],
        budget: &mut Budget,
    ) -> Result<Vec<(bool, Va, Va)>> {
        let refs = self.references(image, targets, budget)?;
        let mut result = Vec::new();
        for (site, target) in refs {
            budget.push(&mut result, (in_code(image, site), site, target))?;
        }
        Ok(result)
    }
}

/// The place of `value` in `targets`, in ascending order. It looks at no more
/// than `⌊log2 n⌋ + 1` of them, one less than the search of the standard library
/// for most lengths, which counts here for each byte of the code.
fn place_of(targets: &[Va], value: Va) -> Option<usize> {
    let (mut low, mut high) = (0, targets.len());
    while low < high {
        let middle = low + (high - low) / 2;
        crate::look();
        match value.cmp(&targets[middle]) {
            Ordering::Less => high = middle,
            Ordering::Greater => low = middle + 1,
            Ordering::Equal => return Some(middle),
        }
    }
    None
}

/// The target of an entry of the cache that a search looks at.
fn looked_at(entry: &(Va, Vec<Va>)) -> Va {
    crate::look();
    entry.0
}

#[cfg(test)]
#[allow(clippy::duplicate_mod)]
#[path = "../tests/support/locate_images.rs"]
mod locate_images;

#[cfg(test)]
mod tests {
    use super::locate_images::Pe;
    use super::*;

    /// Prepares `targets` with `cached` others already in the cache, and gives
    /// the work of it and the looks at the lists.
    fn prepare(cached: u64, targets: u64) -> (u64, u64) {
        let data = Pe::new().build();
        let mut budget = Budget::default();
        let image = PeView::parse(&data, &mut budget).unwrap();
        let mut index = ReferenceIndex::build(&image, &mut budget).unwrap();
        assert_eq!(index.source(), ReferenceSource::CodeScan);
        // No bytes of the image have these values, and the zeros are below.
        let list = |from: u64, count: u64| -> Vec<Va> {
            (0..count)
                .map(|at| Va(0xf000_0000 + from + 2 * at))
                .collect()
        };
        index
            .prepare_targets(&image, &list(1, cached), &mut budget)
            .unwrap();
        let before = budget.used().work;
        crate::LOOKED.set(0);
        index
            .prepare_targets(&image, &list(0, targets), &mut budget)
            .unwrap();
        assert!(index.cache_is_sorted());
        (budget.used().work - before, crate::LOOKED.get())
    }

    /// Every byte of the code pays for the looks at the targets that its search
    /// makes, and the join of the two lists for each entry of both.
    #[test]
    fn a_scan_pays_for_its_looks_and_for_its_place_in_the_cache() {
        for targets in [1u64, 2, 3, 4, 7, 8, 200] {
            let (alone, looked) = prepare(0, targets);
            assert!(looked <= alone, "{targets}: {looked} for {alone}");
            for cached in [1u64, 7, 300] {
                let searches = search_work(cached as usize) - search_work(0);
                assert_eq!(
                    prepare(cached, targets).0 - alone,
                    targets * searches + cached
                );
            }
        }
    }
}
