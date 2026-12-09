use std::mem::size_of;

use object::endian::{LittleEndian as LE, U16, U32, U64};
use object::pe;

use super::advance;
use crate::image::{MAX_NAME, head};
use crate::{Budget, Error, PeKind, PeView, Result, Rva};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ImportTarget<'a> {
    Name { hint: u16, name: &'a [u8] },
    Ordinal(u16),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Import<'a> {
    pub slot: Rva,
    pub target: ImportTarget<'a>,
    module: u32,
}

pub struct ImportTable<'a> {
    modules: Vec<&'a [u8]>,
    imports: Vec<Import<'a>>,
    by_slot: Vec<u32>,
}

impl<'a> ImportTable<'a> {
    pub fn parse(image: &PeView<'a>, budget: &mut Budget) -> Result<Self> {
        let mut result = Self {
            modules: Vec::new(),
            imports: Vec::new(),
            by_slot: Vec::new(),
        };
        let Some(dir) = image.directory(pe::IMAGE_DIRECTORY_ENTRY_IMPORT)? else {
            return Ok(result);
        };
        const WIDTH: usize = size_of::<pe::ImageImportDescriptor>();
        let span = image.tail(dir.rva)?;
        let declared = dir.size as usize;
        if declared >= WIDTH && declared > span.len() {
            return Err(Error::Malformed("import directory exceeds file region"));
        }
        // Some linkers leave Size zero or too small. In this case inspect at
        // most one descriptor and still require the complete record.
        let count = (declared / WIDTH).max(1);
        let mut terminated = false;
        for index in 0..count {
            let raw = span
                .get(index * WIDTH..)
                .ok_or(Error::Malformed("import descriptor span"))?;
            let descriptor =
                head::<pe::ImageImportDescriptor>(raw, budget, "import descriptor span")?;
            if descriptor.is_null() {
                terminated = true;
                break;
            }
            let name = image.name(Rva(descriptor.name.get(LE)), MAX_NAME, budget)?;
            let module = result.modules.len() as u32;
            budget.push(&mut result.modules, name)?;
            let iat = Rva(descriptor.first_thunk.get(LE));
            if iat.0 == 0 {
                return Err(Error::Malformed("null import address table"));
            }
            let lookup = match descriptor.original_first_thunk.get(LE) {
                0 => iat,
                lookup => Rva(lookup),
            };
            result.read_thunks(image, lookup, iat, module, budget)?;
        }
        if !terminated && declared >= WIDTH {
            return Err(Error::Malformed("missing import descriptor terminator"));
        }
        budget.allocate(&mut result.by_slot, result.imports.len())?;
        result.by_slot.extend(0..result.imports.len() as u32);
        budget.sort(result.by_slot.len())?;
        result
            .by_slot
            .sort_unstable_by_key(|&i| result.imports[i as usize].slot);
        let width = if image.kind() == PeKind::Pe32 { 4 } else { 8 };
        for pair in result.by_slot.windows(2) {
            let first = result.imports[pair[0] as usize].slot;
            let second = result.imports[pair[1] as usize].slot;
            if second.0 - first.0 < width {
                return Err(Error::Malformed("overlapping import slots"));
            }
        }
        Ok(result)
    }

    fn read_thunks(
        &mut self,
        image: &PeView<'a>,
        lookup: Rva,
        slot: Rva,
        module: u32,
        budget: &mut Budget,
    ) -> Result<()> {
        let (width, ordinal_bit) = match image.kind() {
            PeKind::Pe32 => (4, 1u64 << 31),
            PeKind::Pe32Plus => (8, 1u64 << 63),
        };
        let mut slot = slot;
        for raw in image.tail(lookup)?.chunks_exact(width as usize) {
            let value = if width == 4 {
                u64::from(head::<U32<LE>>(raw, budget, "PE32 import thunk")?.get(LE))
            } else {
                head::<U64<LE>>(raw, budget, "PE32+ import thunk")?.get(LE)
            };
            if !image.memory_span(slot, width) {
                return Err(Error::Malformed("import slot outside mapped image"));
            }
            if value == 0 {
                return Ok(());
            }
            let target = if value & ordinal_bit != 0 {
                if value & !(ordinal_bit | u64::from(u16::MAX)) != 0 {
                    return Err(Error::Malformed("reserved bits in ordinal thunk"));
                }
                ImportTarget::Ordinal(value as u16)
            } else {
                // PE32+ also encodes the name RVA in bits 30 through 0.
                if value >= 1 << 31 {
                    return Err(Error::Malformed("reserved bits in name thunk"));
                }
                let hint_rva = Rva(value as u32);
                let raw = image.read(hint_rva, 2, budget)?;
                let hint = head::<U16<LE>>(raw, budget, "import hint")?.get(LE);
                let name = image.name(advance(hint_rva, 2)?, MAX_NAME, budget)?;
                ImportTarget::Name { hint, name }
            };
            budget.push(
                &mut self.imports,
                Import {
                    slot,
                    target,
                    module,
                },
            )?;
            slot = advance(slot, width)?;
        }
        Err(Error::Malformed("missing import thunk terminator"))
    }

    pub fn modules(&self) -> &[&'a [u8]] {
        &self.modules
    }

    pub fn entries(&self) -> impl Iterator<Item = (&'a [u8], &Import<'a>)> {
        self.imports
            .iter()
            .map(|entry| (self.modules[entry.module as usize], entry))
    }

    pub fn by_slot(&self, slot: Rva) -> Option<(&'a [u8], &Import<'a>)> {
        let index = self
            .by_slot
            .binary_search_by_key(&slot, |&i| self.imports[i as usize].slot)
            .ok()?;
        let entry = &self.imports[self.by_slot[index] as usize];
        Some((self.modules[entry.module as usize], entry))
    }
}
