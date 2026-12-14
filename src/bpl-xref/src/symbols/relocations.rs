use object::endian::{LittleEndian as LE, U16};
use object::pe;

use super::{TableIssue, TableState, TableStatus, advance};
use crate::image::{head, table};
use crate::{Budget, PeView, Result, Rva};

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
    status: TableStatus,
    entries: Vec<BaseRelocation>,
}

impl Relocations {
    pub fn parse(image: &PeView<'_>, budget: &mut Budget) -> Result<Self> {
        let mut entries = Vec::new();
        let status = walk(image, budget, |budget, entry| {
            budget.push(&mut entries, entry)
        })?;
        Ok(Self { status, entries })
    }

    /// Visits the HIGHLOW targets without materializing the whole table. A
    /// caller that only needs the patched addresses avoids one record per
    /// relocation in large packages.
    pub fn scan_highlow(
        image: &PeView<'_>,
        budget: &mut Budget,
        mut callback: impl FnMut(&mut Budget, Rva) -> Result<()>,
    ) -> Result<TableStatus> {
        walk(image, budget, |budget, entry| {
            if entry.kind == pe::IMAGE_REL_BASED_HIGHLOW.0 as u8 {
                callback(budget, entry.rva)?;
            }
            Ok(())
        })
    }

    pub fn status(&self) -> &TableStatus {
        &self.status
    }

    /// All individually validated records, even if the directory is partial.
    pub fn validated_entries(&self) -> &[BaseRelocation] {
        &self.entries
    }

    pub fn highlow(&self) -> Highlow<'_> {
        match self.status.state() {
            TableState::Complete => Highlow::Complete(HighlowEntries(self.entries.iter())),
            TableState::Partial => Highlow::Partial(HighlowEntries(self.entries.iter())),
            TableState::Absent => Highlow::Absent,
            TableState::Invalid => Highlow::Invalid,
        }
    }
}

/// An absent directory permits a fallback that an invalid directory does not.
pub enum Highlow<'a> {
    Absent,
    Complete(HighlowEntries<'a>),
    Partial(HighlowEntries<'a>),
    Invalid,
}

pub struct HighlowEntries<'a>(std::slice::Iter<'a, BaseRelocation>);

impl Iterator for HighlowEntries<'_> {
    type Item = Rva;

    fn next(&mut self) -> Option<Self::Item> {
        self.0
            .find(|entry| entry.kind == pe::IMAGE_REL_BASED_HIGHLOW.0 as u8)
            .map(|entry| entry.rva)
    }
}

fn walk(
    image: &PeView<'_>,
    budget: &mut Budget,
    mut callback: impl FnMut(&mut Budget, BaseRelocation) -> Result<()>,
) -> Result<TableStatus> {
    let mut status = TableStatus::new();
    let Some(dir) = status.directory(image, pe::IMAGE_DIRECTORY_ENTRY_BASERELOC)? else {
        return Ok(status);
    };
    if advance(dir.rva, dir.size).is_err() {
        status.damage(TableIssue::Directory);
        return Ok(status);
    }
    let Some(tail) = status.recover(image.tail(dir.rva), TableIssue::Directory)? else {
        return Ok(status);
    };
    if dir.size == 0 {
        status.damage(TableIssue::Directory);
        return Ok(status);
    }
    let size = dir.size as usize;
    if size > tail.len() {
        status.damage(TableIssue::Directory);
    }
    let mut remaining = &tail[..size.min(tail.len())];
    let mut accepted = false;
    while !remaining.is_empty() {
        let Some(block) = status.recover(
            head::<pe::ImageBaseRelocation>(remaining, budget, "base relocation block header"),
            TableIssue::RelocationBlock,
        )?
        else {
            break;
        };
        let page = Rva(block.virtual_address.get(LE));
        let size = block.size_of_block.get(LE) as usize;
        if size < 8 || !size.is_multiple_of(4) || size > remaining.len() {
            status.damage(TableIssue::RelocationBlock);
            break;
        }
        let block_entries = &remaining[8..size];
        remaining = &remaining[size..];
        if page.0 & 0xfff != 0 {
            status.damage(TableIssue::RelocationPage);
            continue;
        }
        let words = table::<U16<LE>>(
            block_entries,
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
            let Ok(rva) = advance(page, u32::from(word & 0xfff)) else {
                status.damage(TableIssue::RelocationTarget);
                continue;
            };
            let (width, adjustment) = match kind {
                pe::IMAGE_REL_BASED_HIGH | pe::IMAGE_REL_BASED_LOW => (2, 0),
                pe::IMAGE_REL_BASED_HIGHLOW => (4, 0),
                pe::IMAGE_REL_BASED_HIGHADJ => {
                    let Some(addend) = words.next() else {
                        status.damage(TableIssue::RelocationAddend);
                        break;
                    };
                    (2, addend as i16)
                }
                pe::IMAGE_REL_BASED_DIR64 => (8, 0),
                // Keep other machine-specific relocation types as raw records.
                _ => (1, 0),
            };
            if !image.memory_span(rva, width) {
                status.damage(TableIssue::RelocationTarget);
                continue;
            }
            let entry = BaseRelocation {
                rva,
                kind: kind.0 as u8,
                adjustment,
            };
            budget.work(1)?;
            callback(budget, entry)?;
            accepted = true;
        }
    }
    status.finish(accepted);
    Ok(status)
}
