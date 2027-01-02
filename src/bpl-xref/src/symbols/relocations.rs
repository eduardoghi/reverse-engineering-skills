use std::ops::Range;

use object::endian::{LittleEndian as LE, U16};
use object::pe;

use super::{TableIssue, TableState, TableStatus, advance};
use crate::cfg::search_work;
use crate::image::{head, table};
use crate::{Budget, Error, PeView, Result, Rva, Va};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BaseRelocation {
    pub rva: Rva,
    pub kind: u8,
    adjustment: i16,
}

impl BaseRelocation {
    /// Whether the loader adds the distance to the whole dword.
    pub(crate) fn is_highlow(self) -> bool {
        self.kind == pe::IMAGE_REL_BASED_HIGHLOW.0 as u8
    }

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
        let status = walk(image, budget, |budget, entry, _| {
            budget.push(&mut entries, entry)
        })?;
        Ok(Self { status, entries })
    }

    /// Visits the HIGHLOW targets without materializing the whole table. A
    /// caller that only needs the patched addresses avoids one record per
    /// relocation in large packages.
    pub fn scan_highlow<'a>(
        image: &PeView<'a>,
        budget: &mut Budget,
        mut callback: impl FnMut(&mut Budget, Patched<'_, 'a>) -> Result<()>,
    ) -> Result<TableStatus> {
        walk(image, budget, |budget, entry, region| {
            if !entry.is_highlow() {
                return Ok(());
            }
            let rva = entry.rva;
            callback(budget, Patched { image, rva, region })
        })
    }

    /// Visits every entry, but not the padding, for one unit of work each.
    pub(crate) fn scan(
        image: &PeView<'_>,
        budget: &mut Budget,
        mut callback: impl FnMut(&mut Budget, BaseRelocation) -> Result<()>,
    ) -> Result<TableStatus> {
        walk(image, budget, |budget, entry, _| callback(budget, entry))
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
            .find(|entry| entry.is_highlow())
            .map(|entry| entry.rva)
    }
}

/// The headers or a section, or nothing.
#[derive(Default)]
struct Region<'a> {
    rvas: Range<u32>,
    /// Those that the file has, from the first one.
    bytes: &'a [u8],
}

/// The dword that a HIGHLOW relocation changes, whose region is known.
pub struct Patched<'r, 'a> {
    image: &'r PeView<'a>,
    pub rva: Rva,
    region: &'r Region<'a>,
}

impl<'a> Patched<'_, 'a> {
    pub fn va(&self) -> Va {
        Va(self.image.image_base().0 + u64::from(self.rva.0))
    }

    /// What the file has in the dword, for its four bytes of work.
    pub fn value(&self, budget: &mut Budget) -> Result<Option<u32>> {
        self.dword(self.rva, budget)
    }

    pub(crate) fn dword(&self, start: Rva, budget: &mut Budget) -> Result<Option<u32>> {
        let bytes = self.read(start, 4, budget)?;
        Ok(bytes.map(|raw| u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]])))
    }

    /// The bytes that [`PeView::read`] gives, and none where it finds no file
    /// bytes. Only a span that starts in another region searches for it, and
    /// pays for that search.
    pub(crate) fn read(
        &self,
        start: Rva,
        len: u32,
        budget: &mut Budget,
    ) -> Result<Option<&'a [u8]>> {
        if !self.region.rvas.contains(&start.0) {
            budget.work(region_work(self.image))?;
            return match self.image.read(start, len, budget) {
                Ok(bytes) => Ok(Some(bytes)),
                Err(Error::Malformed(_)) => Ok(None),
                Err(refusal) => Err(refusal),
            };
        }
        let at = (start.0 - self.region.rvas.start) as usize;
        let span = self.region.bytes.get(at..);
        let Some(span) = span.and_then(|rest| rest.get(..len as usize)) else {
            return Ok(None);
        };
        budget.work(u64::from(len))?;
        Ok(Some(span))
    }
}

/// The work of finding a region, the comparisons of the search and the look at
/// the section found.
fn region_work(image: &PeView<'_>) -> u64 {
    search_work(image.sections().len()) + 1
}

fn walk<'a>(
    image: &PeView<'a>,
    budget: &mut Budget,
    mut callback: impl FnMut(&mut Budget, BaseRelocation, &Region<'a>) -> Result<()>,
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
    let size = dir.size as usize;
    if size > tail.len() {
        status.damage(TableIssue::Directory);
    }
    let mut remaining = &tail[..size.min(tail.len())];
    let mut accepted = false;
    // The region that held the last target. The targets of a table are
    // neighbours, so one search of the section table serves many of them. A
    // target outside it pays a search before it runs.
    let mut region = Region::default();
    let search = region_work(image);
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
        if page.0 == 0 && size == 0 {
            // The terminator, which only zeros can follow.
            budget.work(remaining.len() as u64)?;
            if remaining.iter().any(|&byte| byte != 0) {
                status.damage(TableIssue::RelocationBlock);
            }
            break;
        }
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
            if !region.rvas.contains(&rva.0) {
                budget.work(search)?;
                region = region_of(image, rva);
            }
            if !region.rvas.contains(&rva.0) || width > region.rvas.end - rva.0 {
                status.damage(TableIssue::RelocationTarget);
                continue;
            }
            let entry = BaseRelocation {
                rva,
                kind: kind.0 as u8,
                adjustment,
            };
            budget.work(1)?;
            callback(budget, entry, &region)?;
            accepted = true;
        }
    }
    status.finish(accepted);
    Ok(status)
}

/// The headers or the section that holds `rva`, and nothing where no section
/// does. A span that starts inside is mapped, as
/// [`PeView::memory_span`] says, when it also ends inside.
fn region_of<'a>(image: &PeView<'a>, rva: Rva) -> Region<'a> {
    image
        .mapped_region(rva)
        .map_or_else(Region::default, |(rvas, bytes)| Region { rvas, bytes })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Limits;

    const HEADERS: usize = 0x1000;
    const RELOC_RAW: usize = 0x200;
    const PAGE: u32 = 0x1000;

    /// The page of section `index`. A page without a section follows each.
    fn page(index: u16) -> u32 {
        PAGE + 2 * PAGE * u32::from(index)
    }

    /// A PE32 with `sections` sections of one page each, the first holding the
    /// relocation blocks, each given as its page and words. Each section states
    /// a virtual size short of the page, which its mapping rounds up.
    fn image(sections: u16, blocks: &[(u32, Vec<u16>)]) -> Vec<u8> {
        let mut data = vec![0u8; HEADERS + RELOC_RAW];
        let put16 = |data: &mut [u8], at: usize, value: u16| {
            data[at..at + 2].copy_from_slice(&value.to_le_bytes());
        };
        let put32 = |data: &mut [u8], at: usize, value: u32| {
            data[at..at + 4].copy_from_slice(&value.to_le_bytes());
        };
        data[..2].copy_from_slice(b"MZ");
        put32(&mut data, 0x3c, 0x80);
        data[0x80..0x84].copy_from_slice(b"PE\0\0");
        put16(&mut data, 0x84, 0x14c);
        put16(&mut data, 0x86, sections);
        let optional = 0x98;
        let table = optional + 96 + 16 * 8;
        put16(&mut data, 0x94, (table - optional) as u16);
        put16(&mut data, 0x96, 0x2102);
        put16(&mut data, optional, 0x10b);
        put32(&mut data, optional + 28, 0x40_0000);
        put32(&mut data, optional + 32, PAGE);
        put32(&mut data, optional + 36, 0x200);
        put32(&mut data, optional + 56, page(sections));
        put32(&mut data, optional + 60, HEADERS as u32);
        put32(&mut data, optional + 92, 16);
        for index in 0..sections {
            let header = table + 40 * usize::from(index);
            put32(&mut data, header + 8, PAGE - 0x100);
            put32(&mut data, header + 12, page(index));
            if index == 0 {
                put32(&mut data, header + 16, RELOC_RAW as u32);
                put32(&mut data, header + 20, HEADERS as u32);
            }
        }
        let mut at = HEADERS;
        for (target, words) in blocks {
            let size = 8 + 2 * words.len();
            put32(&mut data, at, *target);
            put32(&mut data, at + 4, size as u32);
            for (index, &word) in words.iter().enumerate() {
                put16(&mut data, at + 8 + 2 * index, word);
            }
            at += size;
        }
        put32(&mut data, optional + 96 + 5 * 8, PAGE);
        put32(&mut data, optional + 96 + 5 * 8 + 4, (at - HEADERS) as u32);
        data
    }

    fn highlow(offset: u16) -> u16 {
        pe::IMAGE_REL_BASED_HIGHLOW.0 << 12 | offset
    }

    fn view(data: &[u8]) -> PeView<'_> {
        PeView::parse(data, &mut Budget::default()).unwrap()
    }

    /// Scan under `limits`, with the entries visited, the work charged and
    /// the looks made at the section table.
    fn scan(data: &[u8], limits: Limits) -> (Result<(usize, TableStatus)>, u64, u64) {
        let view = view(data);
        let mut budget = Budget::new(limits);
        let mut entries = 0;
        crate::LOOKED.with(|looked| looked.set(0));
        let status = Relocations::scan_highlow(&view, &mut budget, |_, _| {
            entries += 1;
            Ok(())
        });
        let looked = crate::LOOKED.with(std::cell::Cell::get);
        (
            status.map(|status| (entries, status)),
            budget.used().work,
            looked,
        )
    }

    /// The state and entries of a table whose directory has `rva` and no size.
    fn without_a_size(rva: u32) -> (usize, TableStatus) {
        let mut data = image(3, &[(page(1), vec![highlow(0), 0])]);
        let at = 0x98 + 96 + 5 * 8;
        data[at..at + 4].copy_from_slice(&rva.to_le_bytes());
        data[at + 4..at + 8].fill(0);
        scan(&data, Limits::default()).0.unwrap()
    }

    #[test]
    fn a_directory_without_a_size_is_absent() {
        let (entries, status) = without_a_size(page(0));
        assert_eq!((entries, status.state()), (0, TableState::Absent));
        assert_eq!(status.issues().count(), 0);
    }

    /// Nothing is read at the address, which then may be anything.
    #[test]
    fn a_directory_without_a_size_outside_the_image_is_absent() {
        let (entries, status) = without_a_size(0x7fff_0000);
        assert_eq!((entries, status.state()), (0, TableState::Absent));
        assert_eq!(status.issues().count(), 0);
    }

    /// The targets of one region pay one search of the section table, however
    /// many they are, and a target of another region pays another, before the
    /// search runs.
    #[test]
    fn a_relocation_pays_the_search_of_a_new_region() {
        for sections in [3u16, 5, 64, 90] {
            let search = search_work(usize::from(sections)) + 1;
            // padding only, so that no entry is searched
            let empty = scan(
                &image(sections, &[(page(0), vec![0; 2])]),
                Limits::default(),
            );
            for count in [1u16, 4, 100] {
                let mut words: Vec<u16> = (0..count).map(|at| highlow(4 * at)).collect();
                words.resize(words.len().next_multiple_of(2), 0);
                let data = image(sections, &[(page(1), words.clone())]);
                let (scanned, work, looked) = scan(&data, Limits::default());
                assert_eq!(scanned.unwrap().0, usize::from(count));
                // the block header, its words, the entries and one search
                let block = 8 + 2 * words.len() as u64;
                assert_eq!(work, block + u64::from(count) + search);
                assert!(looked - empty.2 <= search, "{sections}: {looked}");
            }
            // each block goes to another region than the one before
            let blocks: Vec<(u32, Vec<u16>)> = [0, 1, 2, 1, 0, 2]
                .map(|index| (page(index), vec![highlow(0), highlow(4)]))
                .to_vec();
            let (scanned, work, looked) = scan(&image(sections, &blocks), Limits::default());
            assert_eq!(scanned.unwrap().0, 12);
            assert_eq!(work, 6 * (8 + 4 + 2 + search));
            assert!(looked <= 6 * search + empty.2, "{sections}: {looked}");
            // one unit short of the first search, it does not run
            let (refused, _, looked) = scan(
                &image(sections, &[(page(1), vec![highlow(0), 0])]),
                Limits {
                    work: 8 + 4 + search - 1,
                    ..Limits::default()
                },
            );
            assert!(refused.is_err());
            assert_eq!(looked, empty.2);
        }
    }

    /// The look at the zeros after a terminator costs one unit for each.
    #[test]
    fn the_zeros_of_a_terminator_are_paid_for() {
        let paid = |zeros: u32| {
            let mut data = image(3, &[]);
            let size = 0x98 + 96 + 5 * 8 + 4;
            data[size..size + 4].copy_from_slice(&zeros.to_le_bytes());
            let (scanned, work, _) = scan(&data, Limits::default());
            assert_eq!(scanned.unwrap().1.state(), TableState::Complete);
            work
        };
        assert_eq!(paid(512) - paid(256), 256);
    }

    /// A block without a page and a size ends the table, alone or after others,
    /// when only zeros follow it.
    #[test]
    fn a_terminator_ends_the_table() {
        let one = (page(1), vec![highlow(0), 0]);
        for (blocks, kept) in [(vec![], 0), (vec![one], 1)] {
            let whole = image(3, &blocks);
            let size = 0x98 + 96 + 5 * 8 + 4;
            let end = u32::from_le_bytes(whole[size..size + 4].try_into().unwrap());
            for zeros in [8u32, 12, 64] {
                let mut data = whole.clone();
                data[size..size + 4].copy_from_slice(&(end + zeros).to_le_bytes());
                let (scanned, work, _) = scan(&data, Limits::default());
                let (entries, status) = scanned.unwrap();
                assert_eq!((entries, status.state()), (kept, TableState::Complete));
                assert_eq!(status.issues().count(), 0);
                // One unit short of the zeros, none is read.
                let short = Limits {
                    work: work - 1,
                    ..Limits::default()
                };
                assert!(scan(&data, short).0.is_err());
                // The last byte is not of a terminator.
                data[HEADERS + (end + zeros) as usize - 1] = 1;
                let (entries, status) = scan(&data, Limits::default()).0.unwrap();
                let state = match kept {
                    0 => TableState::Invalid,
                    _ => TableState::Partial,
                };
                assert_eq!((entries, status.state()), (kept, state), "{zeros}");
                let issues: Vec<_> = status.issues().collect();
                assert_eq!(issues, [(TableIssue::RelocationBlock, 1)]);
            }
        }
    }

    /// The index of relocations in any order pays for each comparison, and one
    /// of relocations in order costs no more than their scan.
    #[test]
    fn the_index_of_the_relocations_pays_for_its_sort() {
        for count in [40u32, 200] {
            let part = count / 4;
            let orders: [Vec<u32>; 5] = [
                (0..count).collect(),
                (0..count).rev().collect(),
                (0..count).map(|at| at * 7 % count).collect(),
                // The last quarter before the second one, and two runs of
                // which each one has every other place.
                (0..part)
                    .chain(3 * part..count)
                    .chain(part..3 * part)
                    .collect(),
                (0..count).step_by(2).chain((1..count).step_by(2)).collect(),
            ];
            for (at, order) in orders.iter().enumerate() {
                let words = order.iter().map(|at| highlow(4 * *at as u16)).collect();
                let data = image(3, &[(page(1), words)]);
                let view = view(&data);
                let mut scanning = Budget::default();
                Relocations::scan(&view, &mut scanning, |_, _| Ok(())).unwrap();
                let mut budget = Budget::default();
                crate::LOOKED.set(0);
                let index = crate::cfg::RelocationIndex::build(&view, &mut budget).unwrap();
                assert!(crate::LOOKED.get() <= budget.used().work);
                assert!((0..count).all(|at| index.relocated(page(1) + 4 * at)));
                let sorted = budget.used().work - scanning.used().work;
                match at {
                    0 => assert_eq!(sorted, 0),
                    // the search of the place of a run and of its end, three
                    // quarters moved and the look for repeated entries
                    3 => {
                        let searches = 2 * search_work(2 * part as usize);
                        assert_eq!(sorted, searches + u64::from(3 * part + count));
                    }
                    _ => assert!(sorted >= 2 * u64::from(count) - 1, "{sorted}"),
                }
                let mut short = Budget::new(Limits {
                    work: budget.used().work - 1,
                    ..Limits::default()
                });
                assert!(crate::cfg::RelocationIndex::build(&view, &mut short).is_err());
            }
        }
    }

    #[test]
    fn a_repeated_relocation_is_once_in_the_index() {
        for order in [[0, 0, 4, 8], [0, 4, 8, 4], [8, 0, 8, 4]] {
            let data = image(3, &[(page(1), order.map(highlow).to_vec())]);
            let index = crate::cfg::RelocationIndex::build(&view(&data), &mut Budget::default());
            let index = index.unwrap();
            assert_eq!((index.len(), index.is_exact()), (3, false), "{order:?}");
        }
    }

    /// A target without a section, or one that ends past its section, is
    /// damage, after a target of the same region too.
    #[test]
    fn a_target_outside_its_region_is_damage() {
        for (blocks, kept) in [
            (vec![(page(1) + PAGE, vec![highlow(0), 0])], 0),
            (vec![(page(1), vec![highlow(0), highlow(0xffc)])], 2),
            (vec![(page(1), vec![highlow(0), highlow(0xffd)])], 1),
            (vec![(page(3), vec![highlow(0), 0])], 0),
        ] {
            let (scanned, ..) = scan(&image(3, &blocks), Limits::default());
            let (entries, status) = scanned.unwrap();
            assert_eq!(entries, kept, "{blocks:x?}");
            let damaged = status
                .issues()
                .any(|(issue, _)| issue == TableIssue::RelocationTarget);
            assert_eq!(
                damaged,
                blocks[0].1.iter().filter(|&&word| word != 0).count() > kept
            );
        }
    }

    /// The region of an address answers for a span from it as the image does,
    /// and is the region of every address inside it, so the region of the
    /// last target may answer for the next one.
    #[test]
    fn the_region_of_an_address_answers_as_the_image() {
        let data = image(3, &[(page(0), vec![0; 2])]);
        let view = view(&data);
        for rva in 0..page(3) + PAGE {
            let region = region_of(&view, Rva(rva)).rvas;
            for width in [1, 2, 4, 8] {
                let inside = region.contains(&rva) && width <= region.end - rva;
                assert_eq!(inside, view.memory_span(Rva(rva), width), "{rva:x} {width}");
            }
            if !region.is_empty() {
                assert!(region.contains(&rva), "{rva:x}");
                assert_eq!(region_of(&view, Rva(region.start)).rvas, region);
                assert_eq!(region_of(&view, Rva(region.end - 1)).rvas, region);
            }
        }
    }

    /// A target has the bytes that a search of the image finds, before and
    /// after it too, and pays for each search that it makes. Reading the dword
    /// makes none.
    #[test]
    fn the_bytes_of_a_target_come_from_the_region_already_found() {
        let first: Vec<u16> = [0u16, 1, 2, 0x1f8, 0x1fc, 0x1fe, 0x200, 0xffc]
            .map(highlow)
            .to_vec();
        for sections in [3u16, 90] {
            let blocks = [
                (0, first.clone()),
                (page(0), first.clone()),
                (page(1), first.clone()),
            ];
            let mut data = image(sections, &blocks);
            for (at, byte) in data[HEADERS + 0x100..].iter_mut().enumerate() {
                *byte = at as u8;
            }
            let view = view(&data);
            let mut budget = Budget::default();
            let mut read = 0;
            Relocations::scan_highlow(&view, &mut budget, |budget, patched| {
                let before = budget.used().work;
                crate::LOOKED.set(0);
                let value = patched.value(budget)?;
                assert_eq!(crate::LOOKED.get(), 0);
                assert_eq!(budget.used().work - before, 4 * u64::from(value.is_some()));
                let mut check = |start: Option<u32>, len: u32| {
                    let Some(start) = start.map(Rva) else {
                        return;
                    };
                    let before = budget.used().work;
                    crate::LOOKED.set(0);
                    let found = patched.read(start, len, budget).unwrap();
                    assert!(crate::LOOKED.get() <= budget.used().work - before);
                    let searched = view.read(start, len, &mut Budget::default()).ok();
                    assert_eq!(found, searched, "{start:?} {len}");
                    read += usize::from(found.is_some());
                };
                check(Some(patched.rva.0), 4);
                check(patched.rva.0.checked_sub(2), 9);
                check(patched.rva.0.checked_add(4), 4);
                Ok(())
            })
            .unwrap();
            assert!(read > 20, "{read}");
        }
    }
}
