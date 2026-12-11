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
        let status = Relocations::scan_highlow(image, budget, |budget, rva| {
            let va = Va(image.image_base().0 + u64::from(rva.0));
            if let Some(value) = read_u32_va(image, va, budget)? {
                budget.push(&mut entries, (Va(u64::from(value)), va))?;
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

    pub fn references(
        &mut self,
        image: &PeView<'_>,
        targets: &[Va],
        budget: &mut Budget,
    ) -> Result<Vec<(Va, Va)>> {
        let mut refs = Vec::new();
        match self.source {
            ReferenceSource::Relocation => {
                for &target in targets {
                    let start = self.entries.partition_point(|&(key, _)| key < target);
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
                for &target in targets {
                    let index = self
                        .cache
                        .binary_search_by_key(&target, |&(key, _)| key)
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

    fn prepare_targets(
        &mut self,
        image: &PeView<'_>,
        targets: &[Va],
        budget: &mut Budget,
    ) -> Result<()> {
        let mut missing = Vec::new();
        for &target in targets {
            if self
                .cache
                .binary_search_by_key(&target, |&(key, _)| key)
                .is_err()
                && missing.binary_search(&target).is_err()
            {
                budget.push(&mut missing, target)?;
            }
        }
        if missing.is_empty() {
            return Ok(());
        }
        budget.sort(missing.len())?;
        missing.sort_unstable();
        missing.dedup();
        budget.sort(missing.len())?;
        for &target in &missing {
            let index = self.cache.partition_point(|&(key, _)| key < target);
            budget.push(&mut self.cache, (target, Vec::new()))?;
            if index != self.cache.len() - 1 {
                let last = self.cache.pop().expect("pushed entry");
                self.cache.insert(index, last);
            }
        }
        for_each_section_bytes(image, true, budget, |budget, va, bytes| {
            if bytes.len() < 4 {
                return Ok(());
            }
            let lookup = u64::from((missing.len().max(1) as u64).ilog2() + 1);
            budget.work((bytes.len() as u64).saturating_mul(lookup))?;
            for offset in 0..=bytes.len() - 4 {
                let raw = &bytes[offset..offset + 4];
                let value = Va(u64::from(u32::from_le_bytes([
                    raw[0], raw[1], raw[2], raw[3],
                ])));
                if let Ok(position) = missing.binary_search(&value) {
                    let index = self
                        .cache
                        .binary_search_by_key(&missing[position], |&(key, _)| key)
                        .expect("cache entry");
                    budget.push(&mut self.cache[index].1, Va(va.0 + offset as u64))?;
                }
            }
            Ok(())
        })?;
        for (_, sites) in &mut self.cache {
            budget.sort(sites.len())?;
            sites.sort_unstable();
            budget.work(sites.len() as u64)?;
            sites.dedup();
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

fn read_u32_va(image: &PeView<'_>, va: Va, budget: &mut Budget) -> Result<Option<u32>> {
    let Some(rva) = image.va_to_rva(va) else {
        return Ok(None);
    };
    match image.read(rva, 4, budget) {
        Ok(raw) => Ok(Some(u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]))),
        Err(Error::Malformed(_)) => Ok(None),
        Err(err) => Err(err),
    }
}
