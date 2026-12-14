use std::mem::size_of;

use object::endian::{LittleEndian as LE, U16, U32, U64};
use object::pe;

use super::{TableIssue, TableStatus, advance};
use crate::image::{MAX_NAME, head};
use crate::{Budget, Error, ImageId, PeKind, PeView, Result, Rva};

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
    image_id: ImageId,
    modules: Vec<&'a [u8]>,
    imports: Vec<Import<'a>>,
    by_slot: Vec<u32>,
    status: TableStatus,
}

impl<'a> ImportTable<'a> {
    pub fn parse(image: &PeView<'a>, budget: &mut Budget) -> Result<Self> {
        let mut result = Self {
            image_id: image.id(),
            modules: Vec::new(),
            imports: Vec::new(),
            by_slot: Vec::new(),
            status: TableStatus::new(),
        };
        let Some(dir) = result
            .status
            .directory(image, pe::IMAGE_DIRECTORY_ENTRY_IMPORT)?
        else {
            return Ok(result);
        };
        if advance(dir.rva, dir.size).is_err() {
            result.status.damage(TableIssue::Directory);
            return Ok(result);
        }
        let Some(span) = result
            .status
            .recover(image.tail(dir.rva), TableIssue::Directory)?
        else {
            return Ok(result);
        };
        const WIDTH: usize = size_of::<pe::ImageImportDescriptor>();
        let mut used = 0;
        let mut terminated = false;
        for raw in span.as_chunks::<WIDTH>().0 {
            let descriptor =
                head::<pe::ImageImportDescriptor>(raw, budget, "import descriptor span")?;
            used += WIDTH;
            if descriptor.is_null() {
                terminated = true;
                break;
            }
            let iat = Rva(descriptor.first_thunk.get(LE));
            if iat.0 == 0 {
                result.status.damage(TableIssue::ImportDescriptor);
                continue;
            }
            let name = image.name(Rva(descriptor.name.get(LE)), MAX_NAME, budget);
            let Some(name) = result.status.recover(name, TableIssue::ImportDescriptor)? else {
                continue;
            };
            let module = result.modules.len() as u32;
            budget.push(&mut result.modules, name)?;
            let lookup = match descriptor.original_first_thunk.get(LE) {
                0 => iat,
                lookup => Rva(lookup),
            };
            let thunks = result.read_thunks(image, lookup, iat, module, budget);
            result.status.recover(thunks, TableIssue::ImportThunk)?;
        }
        let declared = dir.size as usize;
        if declared < used || declared > span.len() {
            result.status.warn(TableIssue::DeclaredImportSize);
        }
        if !terminated {
            result.status.damage(TableIssue::ImportTerminator);
        }
        budget.allocate(&mut result.by_slot, result.imports.len())?;
        result.by_slot.extend(0..result.imports.len() as u32);
        budget.sort(result.by_slot.len())?;
        result
            .by_slot
            .sort_unstable_by_key(|&i| result.imports[i as usize].slot);
        let width = if image.kind() == PeKind::Pe32 { 4 } else { 8 };
        let mut unique = Vec::new();
        budget.allocate(&mut unique, result.by_slot.len())?;
        let mut overlap = false;
        for &index in &result.by_slot {
            let slot = result.imports[index as usize].slot;
            if let Some(&previous) = unique.last()
                && slot.0 - result.imports[previous as usize].slot.0 < width
            {
                overlap = true;
                continue;
            }
            unique.push(index);
        }
        if overlap {
            result.status.damage(TableIssue::ImportThunk);
        }
        result.by_slot = unique;
        result.status.finish(!result.imports.is_empty());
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
            let target = import_target(image, value, ordinal_bit, budget);
            if let Some(target) = self.status.recover(target, TableIssue::ImportThunk)? {
                budget.push(
                    &mut self.imports,
                    Import {
                        slot,
                        target,
                        module,
                    },
                )?;
            }
            slot = advance(slot, width)?;
        }
        Err(Error::Malformed("missing import thunk terminator"))
    }

    pub(crate) fn image_id(&self) -> ImageId {
        self.image_id
    }

    pub fn status(&self) -> &TableStatus {
        &self.status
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

fn import_target<'a>(
    image: &PeView<'a>,
    value: u64,
    ordinal_bit: u64,
    budget: &mut Budget,
) -> Result<ImportTarget<'a>> {
    if value & ordinal_bit != 0 {
        if value & !(ordinal_bit | u64::from(u16::MAX)) != 0 {
            return Err(Error::Malformed("reserved bits in ordinal thunk"));
        }
        return Ok(ImportTarget::Ordinal(value as u16));
    }
    if value >= 1 << 31 {
        return Err(Error::Malformed("reserved bits in name thunk"));
    }
    let hint_rva = Rva(value as u32);
    let raw = image.read(hint_rva, 2, budget)?;
    let hint = head::<U16<LE>>(raw, budget, "import hint")?.get(LE);
    let name = image.name(advance(hint_rva, 2)?, MAX_NAME, budget)?;
    Ok(ImportTarget::Name { hint, name })
}
