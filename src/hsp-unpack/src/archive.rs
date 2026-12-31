//! The DPMX archive that the runtime opens, and its files.

use std::collections::VecDeque;
use std::fmt::{self, Display, Formatter};

use memchr::memmem;

use crate::bytes::u32_at;
use crate::common::escape;
use crate::error::Result;
use crate::runtime;
use crate::scramble::{self, Key, SCRIPT_ID, runtime_keys};
use crate::source::Source;
use crate::text::{NameEncoding, choose_name_encoding};

const ARCHIVE_ID: &[u8] = b"DPMX";
/// The archive of HSP 3.7.
const PACK2_ID: &[u8] = b"DPM2";
const PACK2_REFUSED: &str =
    "this is a DPM2 archive, the format of HSP 3.7, which this doesn't read";
const START_SCRIPT: &[u8] = b"start.ax\0";
const HEADER_SIZE: u64 = 16;
const PACK2_HEADER_SIZE: u64 = 32;
const ENTRY_SIZE: u64 = 32;
pub const NAME_SIZE: usize = 16;
const CHUNK: u64 = 1 << 20;
/// The longest text or header that can start in one chunk and end in the next.
const OVERLAP: u64 = 16;
/// Archives named in the message when there are too many.
const LISTED: usize = 16;
/// Archives whose script is looked at. Any more of them count as they are.
const CHECKED_SCRIPTS: u32 = 4096;
const MAX_ENTRIES: u64 = 1 << 20;
/// A script is read whole, and a report of it can take eleven times as much memory. The largest one
/// known has 16 MB.
pub const MAX_SCRIPT: u64 = 64 << 20;

pub struct Entry {
    pub name: String,
    pub encrypted: bool,
    pub offset: u64,
    pub size: u64,
    /// What the runtime decodes the file with, when its options tell.
    pub keys: Option<[Key; 2]>,
}

/// The archive that a command reads.
pub struct Archive {
    pub entries: Vec<Entry>,
    /// The names don't settle their encoding.
    pub name_warning: Option<String>,
    /// Why the program may not run what this archive holds.
    pub doubt: Option<String>,
    /// The archives left out.
    pub others: Offsets,
    /// How many bytes after the table no file has, and the offset of the first one.
    pub unused: (u64, u64),
    /// Whether the runtime is one that makes each of the two keys of an entry, which only a marked
    /// start.ax tells.
    pub makers: [bool; 2],
}

/// The first offsets of a list that can be long.
#[derive(Default)]
pub struct Offsets {
    pub count: u64,
    first: Vec<u64>,
}

impl Offsets {
    fn push(&mut self, offset: u64) {
        self.count += 1;
        if self.first.len() < LISTED {
            self.first.push(offset);
        }
    }
}

impl Display for Offsets {
    fn fmt(&self, out: &mut Formatter) -> fmt::Result {
        let listed: Vec<_> = self.first.iter().map(|at| format!("{at:#x}")).collect();
        out.write_str(&listed.join(", "))?;
        match self.count - listed.len() as u64 {
            0 => Ok(()),
            more => write!(out, " and {more} more"),
        }
    }
}

/// The archives of a file.
#[derive(Default)]
struct Found {
    /// The first ones that the runtime could start, by offset, and whether each is a DPM2.
    startable: VecDeque<(u64, bool)>,
    count: u64,
    /// The first DPMX whose first word is the size of its table, which tells it from the same bytes
    /// elsewhere.
    plain: Option<u64>,
    pack2: bool,
}

/// Reads the file from the end, so that the nearest start.ax after each archive is known when the
/// search gets to it.
///
/// The runtime doesn't look for the archive. It opens the offset that its options hold and takes
/// start.ax from the table there (dpmread.cpp up to HSP 3.6, filepack.cpp in 3.7). A file can write
/// those options in a way this wouldn't find, so each place with an ID and that name in its table
/// counts, whatever else its header says. The code of the runtime has the ID too, with bytes after
/// it that can pass for a table as long as the file, so the entry of a DPMX also has to lead to a
/// script, plain or scrambled.
fn find_archives(source: &mut Source) -> Result<Found, String> {
    let len = source.len();
    let mut found = Found::default();
    // The nearest name for each remainder of its offset, and the nearest ones whatever their
    // offset. Names don't overlap, so at most four of the latter are inside the header of an
    // archive.
    let mut columns = [u64::MAX; ENTRY_SIZE as usize];
    let mut nearest = VecDeque::new();
    let mut checked = 0;
    let mut end = len;
    while end > 0 {
        let start = end.saturating_sub(CHUNK);
        let data = source.read(start, end - start + OVERLAP)?;
        let mut hits: Vec<_> = [ARCHIVE_ID, PACK2_ID, START_SCRIPT]
            .into_iter()
            .flat_map(|text| memmem::find_iter(&data, text).map(move |at| (at, text)))
            .filter(|&(at, _)| start + (at as u64) < end)
            .collect();
        hits.sort_unstable();
        for (at, text) in hits.into_iter().rev() {
            let pos = start + at as u64;
            if text == START_SCRIPT {
                nearest.push_front(pos);
                nearest.truncate(5);
                if let Some(name) = columns.get_mut((pos % ENTRY_SIZE) as usize) {
                    *name = pos;
                }
                continue;
            }
            let [first, count, third] = words(&data, at);
            let startable = if text == ARCHIVE_ID {
                let table = pos + HEADER_SIZE;
                if is_plain(first, count, len - pos) {
                    found.plain = Some(pos);
                }
                let entry = columns.get((table % ENTRY_SIZE) as usize).copied();
                match entry.filter(|entry| *entry < table + count * ENTRY_SIZE) {
                    Some(entry) => {
                        checked += 1;
                        checked > CHECKED_SCRIPTS || leads_to_script(source, pos + first, entry)?
                    }
                    None => false,
                }
            } else {
                let fits = |value: u64| 0 < value && value < (len - pos).min(1 << 31);
                found.pack2 |= 0 < first && first < 1 << 31 && fits(count) && fits(third);
                nearest
                    .iter()
                    .find(|name| **name >= pos + PACK2_HEADER_SIZE)
                    .is_some_and(|name| *name < pos + third)
            };
            if startable {
                found.count += 1;
                found.startable.push_front((pos, text == PACK2_ID));
                found.startable.truncate(LISTED);
            }
        }
        end = start;
    }
    Ok(found)
}

/// The three words after the ID of an archive.
fn words(data: &[u8], at: usize) -> [u64; 3] {
    [4, 8, 12].map(|word| u64::from(u32_at(data, at + word)))
}

/// Whether the first word of a DPMX is the size of its table, which tells it from the same bytes
/// elsewhere.
fn is_plain(first: u64, count: u64, left: u64) -> bool {
    count > 0 && first == HEADER_SIZE + count * ENTRY_SIZE && first <= left
}

/// The plain archives after the one at `pos` that aren't inside a file of it, since those come out
/// with that file.
fn other_archives(source: &mut Source, pos: u64, spans: &[Span]) -> Result<Offsets, String> {
    let len = source.len();
    let mut others = Offsets::default();
    for start in (pos + 1..len).step_by(CHUNK as usize) {
        let data = source.read(start, CHUNK + OVERLAP)?;
        for at in memmem::find_iter(&data, ARCHIVE_ID) {
            let pos = start + at as u64;
            let [first, count, _] = words(&data, at);
            let before = spans.partition_point(|span| span.0 <= pos);
            let file = before.checked_sub(1).and_then(|index| spans.get(index));
            let is_inside = file.is_some_and(|span| pos < span.1);
            if at < CHUNK as usize && is_plain(first, count, len - pos) && !is_inside {
                others.push(pos);
            }
        }
    }
    Ok(others)
}

/// Start and end of a run of bytes.
type Span = (u64, u64);

/// Each run of bytes that the files take, in order.
fn merged_spans(entries: &[Entry]) -> Vec<Span> {
    let spans = entries.iter().filter(|entry| entry.size > 0);
    let mut spans: Vec<_> = spans
        .map(|entry| (entry.offset, entry.offset + entry.size))
        .collect();
    spans.sort_unstable();
    spans.dedup_by(|next, last| {
        let touches = next.0 <= last.1;
        if touches {
            last.1 = last.1.max(next.1);
        }
        touches
    });
    spans
}

/// How many bytes from `start` to `end` are in none of the spans, and the offset of the first one.
fn unused_bytes(spans: &[Span], start: u64, end: u64) -> (u64, u64) {
    let (mut count, mut first, mut at) = (0, 0, start);
    for &(begin, stop) in spans.iter().chain(&[(end, end)]) {
        if begin > at {
            first = if count == 0 { at } else { first };
            count += begin - at;
        }
        at = at.max(stop);
    }
    (count, first)
}

/// Whether some key turns the first bytes that the entry of an archive points to into the ID of a
/// script.
fn leads_to_script(source: &mut Source, data: u64, entry: u64) -> Result<bool, String> {
    let entry = source.read(entry, ENTRY_SIZE)?;
    // The runtime adds them in 32 bits.
    let start = (data + u64::from(u32_at(&entry, 24))) & 0xffff_ffff;
    let stored = source.read(start, SCRIPT_ID.len() as u64)?;
    Ok(entry.len() as u64 == ENTRY_SIZE && scramble::starts_script(&stored))
}

/// The archive that the runtime opens, or the one at `chosen`. `asked` is the encoding of the names.
pub fn read(
    source: &mut Source,
    chosen: Option<u64>,
    asked: Option<NameEncoding>,
) -> Result<Archive> {
    let (pos, runs) = match chosen {
        Some(pos) if source.read(pos, 4)? != ARCHIVE_ID => {
            return Err(format!("there is no DPMX archive at {pos:#x}").into());
        }
        Some(pos) => (pos, true),
        None => only_archive(source)?,
    };
    let (key, mut doubt) = if runs {
        runtime::check(source, pos)?
    } else {
        (None, None)
    };
    // The archives given by hand may be ones that no runtime opens.
    let refused = |doubt: &Option<String>| match doubt {
        Some(doubt) if chosen.is_none() => {
            Err(format!("{doubt}. Look at it with --archive=OFFSET"))
        }
        _ => Ok(()),
    };
    refused(&doubt)?;
    let header = source.read(pos, HEADER_SIZE)?;
    let [data, count, names] = [4, 8, 12].map(|at| u64::from(u32_at(&header, at)));
    if pos + HEADER_SIZE + count * ENTRY_SIZE > source.len() {
        return Err("the table of the archive runs past the end of the file".into());
    }
    if count > MAX_ENTRIES {
        return Err(format!("the archive has {count} files, more than {MAX_ENTRIES}").into());
    }
    // What follows the header, the table and the long names counts for the key, wherever the header
    // says that the data is. Only the low byte of the size does.
    let before = pos + HEADER_SIZE + count * ENTRY_SIZE + names;
    let data_size = source.len().wrapping_sub(before) as u8;
    let table = source.read(pos + HEADER_SIZE, count * ENTRY_SIZE)?;
    let table = table.as_chunks::<{ ENTRY_SIZE as usize }>().0;
    let (encoding, name_warning) = match asked {
        Some(encoding) => (encoding, None),
        None => choose_name_encoding(table.iter().map(stored_name)),
    };
    let mut entries = Vec::new();
    for raw in table {
        let name = encoding.decode(stored_name(raw));
        let flag = u32_at(raw, 20);
        let [offset, size] = [24, 28].map(|at| u64::from(u32_at(raw, at)));
        let offset = pos + data + offset;
        if offset + size > source.len() {
            return Err(format!("{} runs past the end of the file", escape(&name)).into());
        }
        entries.push(Entry {
            name,
            encrypted: flag != 0,
            offset,
            size,
            keys: key.map(|key| runtime_keys(key, data_size, flag)),
        });
    }
    let mut makers = [false; 2];
    if doubt.is_none()
        && let Some(script) = entries.iter().find(|entry| entry.name == "start.ax")
    {
        let header = script.size.min(scramble::HEADER_SIZE as u64);
        let header = source.read(script.offset, header)?;
        let runs = match script.keys.filter(|_| script.encrypted) {
            Some(keys) => {
                makers = scramble::readers(&header, script.size, keys);
                makers.contains(&true)
            }
            None => scramble::is_script(&header, script.size),
        };
        if key.is_some() && !runs {
            doubt = Some(format!(
                "start.ax in the archive at {pos:#x} doesn't give the runtime a script of the size \
                 that it declares, so this can't tell what the program runs"
            ));
            refused(&doubt)?;
        } else if !script.encrypted
            && !header.starts_with(&SCRIPT_ID)
            && scramble::starts_script(&header)
        {
            doubt = Some(format!(
                "an official runtime would read start.ax in the archive at {pos:#x} as stored and \
                 wouldn't start it"
            ));
        }
    }
    let spans = merged_spans(&entries);
    let others = if runs {
        Offsets::default()
    } else {
        other_archives(source, pos, &spans)?
    };
    let table_end = pos + HEADER_SIZE + count * ENTRY_SIZE;
    Ok(Archive {
        entries,
        name_warning,
        doubt,
        others,
        unused: unused_bytes(&spans, table_end, source.len()),
        makers,
    })
}

fn stored_name(entry: &[u8; ENTRY_SIZE as usize]) -> &[u8] {
    let name = entry.first_chunk::<NAME_SIZE>().unwrap_or(&[0; NAME_SIZE]);
    name.split(|byte| *byte == 0).next().unwrap_or_default()
}

/// The only archive that the runtime can start, or the first one when nothing in the file runs, and
/// which of the two it is.
fn only_archive(source: &mut Source) -> Result<(u64, bool), String> {
    let found = find_archives(source)?;
    if found.count > 1 {
        let listed = Offsets {
            count: found.count,
            first: found.startable.iter().map(|(pos, _)| *pos).collect(),
        };
        return Err(format!(
            "the runtime opens one archive and this file has more than one with start.ax, so the \
             others may be decoys or belong to another program inside this one. Look at each of \
             them with --archive=OFFSET, at {listed}"
        ));
    }
    match found.startable.front() {
        Some(&(pos, false)) => Ok((pos, true)),
        Some((_, true)) => Err(PACK2_REFUSED.to_owned()),
        // Without start.ax nothing here runs, but the files can still be listed.
        None => found.plain.map(|pos| (pos, false)).ok_or_else(|| {
            let missing = "no DPMX archive found, this isn't an HSP executable";
            if found.pack2 { PACK2_REFUSED } else { missing }.to_owned()
        }),
    }
}

/// The decoded script of a standalone AX or of the archive that the runtime opens, and why the
/// program may not run it.
pub fn read_script(source: &mut Source, chosen: Option<u64>) -> Result<(Vec<u8>, Option<String>)> {
    let mut doubt = None;
    let (offset, size, keys) = if source.read(0, 4)? == SCRIPT_ID {
        (0, source.len(), None)
    } else {
        // dpmchk looks for the exact stored name after lowercasing the requested path.
        let archive = read(source, chosen, None)?;
        doubt = archive.doubt;
        let entry = archive
            .entries
            .into_iter()
            .find(|entry| entry.name == "start.ax")
            .ok_or("the archive holds no compiled script named start.ax")?;
        (entry.offset, entry.size, entry.keys)
    };
    if size > MAX_SCRIPT {
        let message = format!("a script of {size} bytes is over the limit of {MAX_SCRIPT}");
        return Err(message.into());
    }
    let mut data = source.read(offset, size)?;
    scramble::decode(&mut data, keys)?;
    Ok((data, doubt))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::error::Failure;

    /// An archive with these names, all of them for one plain script.
    fn archive(names: &[&[u8]]) -> Vec<u8> {
        let mut data = ARCHIVE_ID.to_vec();
        for word in [16 + names.len() as u32 * 32, names.len() as u32, 0] {
            data.extend(word.to_le_bytes());
        }
        for name in names {
            let mut entry = name.to_vec();
            entry.resize(32, 0);
            data.extend(entry);
        }
        data.extend(SCRIPT_ID);
        data
    }

    /// How many the runtime could start, the first ones, and the first plain one.
    fn find(data: Vec<u8>) -> (u64, Vec<u64>, Option<u64>) {
        let found = find_archives(&mut Source::from_bytes(data)).unwrap();
        let startable = found.startable.iter().map(|(pos, _)| *pos);
        (found.count, startable.collect(), found.plain)
    }

    #[test]
    fn archives_are_found_wherever_the_file_is_split_to_read_it() {
        let archive = archive(&[b"a.txt", b"start.ax"]);
        for shift in 0..archive.len() + 40 {
            // The archive moves across the start of the last part of the file.
            let pos = 100 + shift;
            let mut data = vec![b'.'; pos];
            data.extend(&archive);
            data.resize(CHUNK as usize + 100 + archive.len() + 20, b'.');
            let pos = pos as u64;
            assert_eq!(find(data), (1, vec![pos], Some(pos)), "{shift}");
        }
    }

    #[test]
    fn other_archives_are_found_wherever_the_file_is_split_to_read_it() {
        let other = archive(&[b"b.txt"]);
        let mut data = archive(&[b"a.txt"]);
        data.resize(CHUNK as usize - 60, b'.');
        for pos in CHUNK - 59..CHUNK + 20 {
            data.resize(pos as usize, b'.');
            let whole = [&data[..], &other].concat();
            let archive = read(&mut Source::from_bytes(whole), None, None).unwrap();
            assert_eq!((archive.others.count, archive.others.first), (1, vec![pos]));
            assert_eq!(archive.unused.1, HEADER_SIZE + ENTRY_SIZE);
        }
    }

    #[test]
    fn an_archive_inside_a_file_is_not_another_one() {
        let entry = |offset, size| Entry {
            name: String::new(),
            encrypted: false,
            offset,
            size,
            keys: None,
        };
        // The second and the third overlap, and the fourth touches them.
        let spans = merged_spans(&[
            entry(90, 10),
            entry(10, 20),
            entry(20, 5),
            entry(30, 5),
            entry(50, 0),
        ]);
        assert_eq!(spans, [(10, 35), (90, 100)]);
        assert_eq!(unused_bytes(&spans, 8, 110), (2 + 55 + 10, 8));
        assert_eq!(unused_bytes(&spans, 20, 100), (55, 35));
        assert_eq!(unused_bytes(&spans, 95, 100), (0, 0));
        let mut data = archive(&[b"a.txt"]);
        let start = data.len() as u64;
        data.extend(archive(&[b"b.txt"]));
        let end = data.len() as u64;
        let mut source = Source::from_bytes(data);
        for (span, count) in [
            ((start, end), 0),
            ((start + 1, end), 1),
            ((start - 1, start), 1),
        ] {
            let others = other_archives(&mut source, 0, &[span]).unwrap();
            assert_eq!(others.count, count, "{span:?}");
        }
    }

    #[test]
    fn a_name_counts_only_in_the_column_and_the_range_of_the_table() {
        let mut shifted = archive(&[b"a.txt", b"b.txt"]);
        shifted[17 + 32..17 + 41].copy_from_slice(START_SCRIPT);
        assert_eq!(find(shifted), (0, vec![], Some(0)));
        let mut after = archive(&[b"a.txt"]);
        after.extend(START_SCRIPT);
        assert_eq!(find(after), (0, vec![], Some(0)));
        // The runtime takes the start of the data from the first word, so a table with another one
        // still starts.
        let mut other_start = archive(&[b"start.ax"]);
        other_start[4] = 99;
        other_start.resize(99, 0);
        other_start.extend(SCRIPT_ID);
        assert_eq!(find(other_start.clone()), (1, vec![0], None));
        // Without a script where the entry points, these are bytes of the runtime that look like an
        // archive.
        other_start.pop();
        assert_eq!(find(other_start), (0, vec![], None));
    }

    #[test]
    fn a_dpm2_counts_with_a_name_between_its_header_and_its_data() {
        // Names inside the header don't hide the one after it.
        let names = |count| [PACK2_ID, &START_SCRIPT.repeat(count)].concat();
        assert_eq!(find(names(4)), (0, vec![], None));
        assert_eq!(find(names(5)), (1, vec![0], None));
        let with_data_at = |data: u32| {
            let header = [PACK2_ID, &[0; 8], &data.to_le_bytes(), &[0; 24]];
            find([&header.concat(), START_SCRIPT].concat())
        };
        assert_eq!(with_data_at(40), (0, vec![], None));
        assert_eq!(with_data_at(41), (1, vec![0], None));
    }

    #[test]
    fn an_archive_cut_by_the_end_of_the_file_is_not_one() {
        assert_eq!(find(archive(&[b"a.txt"])[..40].to_vec()), (0, vec![], None));
        // The entry of start.ax is cut before its offset, and the data starts at the first name.
        let mut data = archive(&[b"HSP3", b"start.ax"]);
        data[4] = 16;
        assert_eq!(find(data[..60].to_vec()), (0, vec![], None));
    }

    #[test]
    fn a_file_full_of_archives_names_the_first_ones() {
        let data = archive(&[b"start.ax"]).repeat(1000);
        let first = (0..16).map(|index| index * 52).collect();
        assert_eq!(find(data.clone()), (1000, first, Some(0)));
        let error = only_archive(&mut Source::from_bytes(data)).unwrap_err();
        assert!(error.ends_with("0x2d8, 0x30c and 984 more"), "{error}");
    }

    #[test]
    fn a_script_and_a_table_over_the_limits_are_refused() {
        let mut data = SCRIPT_ID.to_vec();
        data.resize(MAX_SCRIPT as usize + 1, 0);
        let refused = read_script(&mut Source::from_bytes(data), None);
        assert!(matches!(refused, Err(Failure::File(message)) if message.contains("67108865")));
        let mut data = archive(&[]);
        data[8..12].copy_from_slice(&(MAX_ENTRIES as u32 + 1).to_le_bytes());
        data.resize(48 + 32 * MAX_ENTRIES as usize, 0);
        let refused = read(&mut Source::from_bytes(data), Some(0), None);
        assert!(matches!(refused, Err(Failure::File(message)) if message.contains("1048577")));
    }
}
