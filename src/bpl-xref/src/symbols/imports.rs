use std::mem::size_of;

use object::endian::{LittleEndian as LE, U16, U32, U64};
use object::pe;

use super::{TableIssue, TableStatus, advance};
use crate::cfg::search_work;
use crate::image::{MAX_NAME, head};
use crate::sorting::sort_by_key;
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

impl Import<'_> {
    /// Where the module of the import is in [`ImportTable::modules`].
    pub(crate) fn module_index(&self) -> usize {
        self.module as usize
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ImportSlot<'a, 'b> {
    NotImport,
    Unambiguous(&'a [u8], &'b Import<'a>),
    Ambiguous,
}

pub struct ImportTable<'a> {
    image_id: ImageId,
    width: u32,
    modules: Vec<&'a [u8]>,
    imports: Vec<Import<'a>>,
    by_slot: Vec<u32>,
    status: TableStatus,
}

impl<'a> ImportTable<'a> {
    pub fn parse(image: &PeView<'a>, budget: &mut Budget) -> Result<Self> {
        let mut result = Self {
            image_id: image.id(),
            width: if image.kind() == PeKind::Pe32 { 4 } else { 8 },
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
        let imports = &result.imports;
        sort_by_key(&mut result.by_slot, budget, |&i| imports[i as usize].slot)?;
        let mut overlap = false;
        for pair in result.by_slot.windows(2) {
            let first = result.imports[pair[0] as usize].slot;
            let second = result.imports[pair[1] as usize].slot;
            if second.0 - first.0 < result.width {
                overlap = true;
                break;
            }
        }
        if overlap {
            result.status.damage(TableIssue::ImportThunk);
        }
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

    fn slot_range(&self, address: Rva) -> (usize, usize) {
        let start = address.0.saturating_sub(self.width - 1);
        let first = self.by_slot.partition_point(|&index| {
            crate::look();
            self.imports[index as usize].slot.0 < start
        });
        let last = self.by_slot.partition_point(|&index| {
            crate::look();
            self.imports[index as usize].slot.0 <= address.0
        });
        (first, last)
    }

    /// Whether the image imports `name` from `module`, whose case does not matter. Work is the
    /// bytes compared of each module name and one unit more, two searches among the imports for
    /// each module of that name, one unit per import of it and the bytes of each import name as
    /// long as `name`.
    pub(crate) fn imports_name(
        &self,
        module: &[u8],
        name: &[u8],
        budget: &mut Budget,
    ) -> Result<bool> {
        // the imports of one module are together, in the order of the modules
        let mut rest = &self.imports[..];
        let search = search_work(rest.len());
        for (at, other) in self.modules.iter().enumerate() {
            budget.work(other.len().min(module.len()) as u64 + 1)?;
            if !other.eq_ignore_ascii_case(module) {
                continue;
            }
            budget.work(2 * search)?;
            let split = |until: usize, rest: &[Import<'a>]| {
                rest.partition_point(|import| {
                    crate::look();
                    import.module_index() < until
                })
            };
            rest = &rest[split(at, rest)..];
            let own = &rest[..split(at + 1, rest)];
            budget.work(own.len() as u64)?;
            for import in own {
                if let ImportTarget::Name { name: found, .. } = import.target
                    && found.len() == name.len()
                {
                    budget.work(name.len() as u64)?;
                    if found == name {
                        return Ok(true);
                    }
                }
            }
        }
        Ok(false)
    }

    /// Records that the searches of the slots go through.
    pub(crate) fn slot_records(&self) -> usize {
        self.by_slot.len()
    }

    /// Classifies an address as outside every import slot, unambiguously
    /// associated with one import, or covered by more than one slot.
    pub fn slot_at<'b>(&'b self, address: Rva) -> ImportSlot<'a, 'b> {
        let (first, last) = self.slot_range(address);
        match last - first {
            0 => ImportSlot::NotImport,
            1 => {
                let entry = &self.imports[self.by_slot[first] as usize];
                ImportSlot::Unambiguous(self.modules[entry.module as usize], entry)
            }
            _ => ImportSlot::Ambiguous,
        }
    }

    /// All import records whose slot contains the address. This preserves
    /// overlapping and identical entries for callers that must report them.
    pub fn slot_entries<'b>(
        &'b self,
        address: Rva,
    ) -> impl Iterator<Item = (&'a [u8], &'b Import<'a>)> + 'b {
        let (first, last) = self.slot_range(address);
        self.by_slot[first..last].iter().map(|&index| {
            let entry = &self.imports[index as usize];
            (self.modules[entry.module as usize], entry)
        })
    }

    /// Unambiguous import at the exact start of a slot, if any. The whole
    /// four- or eight-byte slot must be free of overlap from the previous and
    /// next records. Use `slot_at` or `slot_entries` for coverage queries.
    pub fn by_slot<'b>(&'b self, slot: Rva) -> Option<(&'a [u8], &'b Import<'a>)> {
        let first = self.by_slot.partition_point(|&index| {
            crate::look();
            self.imports[index as usize].slot.0 < slot.0
        });
        let last = self.by_slot.partition_point(|&index| {
            crate::look();
            self.imports[index as usize].slot.0 <= slot.0
        });
        if last - first != 1 {
            return None;
        }
        // The slots on each side and the one found.
        if first > 0 {
            crate::look();
            let previous = &self.imports[self.by_slot[first - 1] as usize];
            if previous.slot.0.saturating_add(self.width) > slot.0 {
                return None;
            }
        }
        if last < self.by_slot.len() {
            crate::look();
            let next = &self.imports[self.by_slot[last] as usize];
            if next.slot.0 < slot.0.saturating_add(self.width) {
                return None;
            }
        }
        crate::look();
        let entry = &self.imports[self.by_slot[first] as usize];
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
