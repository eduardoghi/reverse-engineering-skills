use std::cmp::Ordering;

use crate::cfg::search_work;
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
        entries.sort_unstable();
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
        refs.sort_unstable_by_key(|&(site, _)| site);
        budget.work(refs.len() as u64)?;
        refs.dedup();
        Ok(refs)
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
        missing.sort_unstable();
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
            sites.sort_unstable();
            budget.work(sites.len() as u64)?;
            sites.dedup();
        }
        let final_len = self.cache.len().saturating_add(prepared.len());
        budget.allocate(&mut self.cache, final_len)?;
        budget.work(prepared.len() as u64)?;
        budget.sort(final_len)?;
        for entry in prepared {
            self.cache.push(entry);
        }
        self.cache.sort_unstable_by_key(|&(key, _)| key);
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
