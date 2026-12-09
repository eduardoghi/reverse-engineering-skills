use object::endian::{LittleEndian as LE, U16};
use object::pe;

use super::advance;
use crate::image::{head, table};
use crate::{Budget, Error, PeView, Result, Rva};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BaseRelocation {
    pub rva: Rva,
    pub kind: u8,
    adjustment: i16,
}

impl BaseRelocation {
    pub fn highadj_addend(self) -> Option<i16> {
        (self.kind == pe::IMAGE_REL_BASED_HIGHADJ.0 as u8).then_some(self.adjustment)
    }
}

pub struct Relocations {
    /// A present directory with only padding is different from a stripped table.
    pub present: bool,
    entries: Vec<BaseRelocation>,
}

impl Relocations {
    pub fn parse(image: &PeView<'_>, budget: &mut Budget) -> Result<Self> {
        let mut result = Self {
            present: false,
            entries: Vec::new(),
        };
        let Some(dir) = image.directory(pe::IMAGE_DIRECTORY_ENTRY_BASERELOC)? else {
            return Ok(result);
        };
        if dir.size == 0 {
            return Err(Error::Malformed("empty base relocation directory"));
        }
        result.present = true;
        let mut remaining = image.read(dir.rva, dir.size, budget)?;
        while !remaining.is_empty() {
            let block =
                head::<pe::ImageBaseRelocation>(remaining, budget, "base relocation block header")?;
            let page = Rva(block.virtual_address.get(LE));
            let size = block.size_of_block.get(LE) as usize;
            if page.0 & 0xfff != 0 || size < 8 || !size.is_multiple_of(4) || size > remaining.len()
            {
                return Err(Error::Malformed("base relocation block span or alignment"));
            }
            let words = table::<U16<LE>>(
                &remaining[8..size],
                (size - 8) / 2,
                budget,
                "base relocation words",
            )?;
            let mut words = words.iter().map(|value| value.get(LE));
            while let Some(word) = words.next() {
                let kind = pe::BaseRelocationType(word >> 12);
                if kind == pe::IMAGE_REL_BASED_ABSOLUTE {
                    continue;
                }
                let rva = advance(page, u32::from(word & 0xfff))?;
                let (width, adjustment) = match kind {
                    pe::IMAGE_REL_BASED_HIGH | pe::IMAGE_REL_BASED_LOW => (2, 0),
                    pe::IMAGE_REL_BASED_HIGHLOW => (4, 0),
                    pe::IMAGE_REL_BASED_HIGHADJ => (
                        2,
                        words
                            .next()
                            .ok_or(Error::Malformed("missing HIGHADJ addend"))?
                            as i16,
                    ),
                    pe::IMAGE_REL_BASED_DIR64 => (8, 0),
                    // Keep other machine-specific relocation types as raw records.
                    _ => (1, 0),
                };
                if !image.memory_span(rva, width) {
                    return Err(Error::Malformed(
                        "base relocation target outside mapped image",
                    ));
                }
                budget.push(
                    &mut result.entries,
                    BaseRelocation {
                        rva,
                        kind: kind.0 as u8,
                        adjustment,
                    },
                )?;
            }
            remaining = &remaining[size..];
        }
        Ok(result)
    }

    pub fn entries(&self) -> &[BaseRelocation] {
        &self.entries
    }

    pub fn highlow(&self) -> impl Iterator<Item = Rva> + '_ {
        self.entries
            .iter()
            .filter(|entry| entry.kind == pe::IMAGE_REL_BASED_HIGHLOW.0 as u8)
            .map(|entry| entry.rva)
    }
}
