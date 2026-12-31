//! Names and content of the files that `extract` writes.

use std::collections::HashMap;
use std::fs::{self, File};
use std::io::{self, BufRead, Read, Write};
use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering};

use crate::archive::{Archive, Entry, MAX_SCRIPT};
use crate::common::{escape_os, is_device};
use crate::error::{Failure, Result, not_written};
use crate::interrupt::{self, Hold};
use crate::output::Output;
use crate::proof::{self, Proof, Stream, Tried};
use crate::publish::Folder;
use crate::scramble::{self, Table};
use crate::source::Source;
use crate::text::escape;

/// Nothing proves what the file holds.
const ENCRYPTED: (&str, &str) = (".encrypted", "is encrypted with #epack");
/// The file is an .ax that this can't decode, as stored.
const SCRAMBLED: (&str, &str) = (".scrambled", "doesn't decode to an HSP3 script");
/// The start of a script gives a key, but the program may take the file as something else.
const UNREAD: (&str, &str) = (
    ".scrambled",
    "decodes to a script that the program may not read",
);
/// What decoding such a file gives.
const UNCONFIRMED: &str = ".unconfirmed";
const TOO_LARGE: (&str, &str) = (".scrambled", "is over the limit for a script");
const CHUNK: u64 = 1 << 20;
/// How much of a file is decoded at a time to look at its format.
const PART: u64 = 64 << 10;

static INTERRUPTED: AtomicBool = AtomicBool::new(false);

/// What to write of an entry.
enum Content {
    Stored,
    Script(Vec<u8>),
    /// The bytes that this key gives.
    Decoded(Box<Table>),
}

/// What isn't in `folder` as the archive has it.
pub struct Extracted {
    /// Files that didn't decode, or that may not have.
    pub stored: u64,
    /// Files with another name.
    pub renamed: u64,
}

/// Writes every entry to `folder` and reports the ones that aren't what their name says.
pub fn extract(
    source: &mut Source,
    input: &Path,
    archive: &Archive,
    folder: &Path,
    out: &mut Output<impl Write>,
) -> Result<Extracted> {
    let entries = &archive.entries;
    if entries.iter().map(|entry| entry.size).sum::<u64>() > source.len() {
        return Err(
            "the files of the archive overlap and add up to more than the whole file".into(),
        );
    }
    // Without a handler, an interruption would leave a file cut in the middle.
    interrupt::listen(&INTERRUPTED);
    fs::create_dir_all(folder).map_err(not_written(folder))?;
    let written = Folder::open(folder).map_err(not_written(folder))?;
    let (mut taken, mut tried) = (HashMap::new(), Tried::default());
    let (mut kept, mut moved) = (Vec::new(), Vec::new());
    let (mut renamed, mut decoded) = (0, 0);
    let start = entries.iter().position(|entry| entry.name == "start.ax");
    let held = Hold::new(&INTERRUPTED);
    for (index, entry) in entries.iter().enumerate() {
        stop_when_interrupted()?;
        let (mut content, mut guess, mut mark) = (Content::Stored, None, None);
        let is_script = entry.name.to_ascii_lowercase().ends_with(".ax");
        if is_script && entry.size > MAX_SCRIPT {
            mark = Some(TOO_LARGE);
        } else if is_script {
            // An .ax is decoded even when it isn't marked as encrypted.
            let mut data = source.read(entry.offset, entry.size)?;
            let (is_marked, keys) = (entry.encrypted, entry.keys);
            let is_read = scramble::is_read_as_script(&data, is_marked, keys, archive.makers);
            if scramble::decode(&mut data, entry.keys).is_err() {
                mark = Some(SCRAMBLED);
            } else if Some(index) == start || is_read {
                // The program can start only a script, whatever its key is. Any other file can be
                // something else to it.
                content = Content::Script(data);
            } else {
                (guess, mark) = (Some(Content::Script(data)), Some(UNREAD));
            }
        } else if entry.encrypted && entry.size > 0 {
            match key_of(source, entry, archive.makers, &mut tried)? {
                Decoded::Proven(table) => {
                    content = Content::Decoded(Box::new(table));
                    decoded += 1;
                }
                Decoded::Unproven(table) => {
                    mark = Some(ENCRYPTED);
                    guess = table.map(|table| Content::Decoded(Box::new(table)));
                }
            }
        }
        // The bytes aren't the file, so its name mustn't make them look like it.
        let suffix = mark.map_or("", |(suffix, _)| suffix);
        let name = unique_name(&(safe_name(&entry.name) + suffix), &mut taken);
        let is_renamed = name.strip_suffix(suffix) != Some(&entry.name);
        let target = Target {
            folder: &written,
            path: folder,
            input,
        };
        write(source, &target, &name, entry, &content)?;
        let guess = guess
            .map(|guess| {
                let name = unique_name(&(safe_name(&entry.name) + UNCONFIRMED), &mut taken);
                write(source, &target, &name, entry, &guess).map(|()| name)
            })
            .transpose()?;
        renamed += u64::from(is_renamed);
        match mark {
            Some((_, reason)) => kept.push((&entry.name, reason, name, guess)),
            None if is_renamed => moved.push((&entry.name, name)),
            None => {}
        }
    }
    // Every file is whole. What is left to say can wait for a reader, so a signal ends that too.
    if held.release() {
        return Err(Failure::Interrupted);
    }
    written.check_place(folder).map_err(not_written(folder))?;
    // What follows can wait for a reader, and DIR doesn't have to stay held for that.
    drop(written);
    let folder = escape_os(folder.as_os_str());
    let (count, stored) = (entries.len(), kept.len() as u64);
    out.line(&format!("{count} files written to {folder}"))?;
    if decoded > 0 {
        out.line(&format!(
            "{decoded} of them were encrypted with #epack, and their formats prove that they decoded"
        ))?;
    }
    for (name, reason, written, guess) in kept {
        let (name, written) = (escape(name), escape(&written));
        let guess = guess.map_or_else(String::new, |guess| {
            let guess = escape(&guess);
            format!(". {guess} has what decoding it gives, which isn't confirmed")
        });
        out.line(&format!(
            "{name} {reason} and was written as stored, as {written}{guess}"
        ))?;
    }
    for (name, written) in moved {
        let (name, written) = (escape(name), escape(&written));
        out.line(&format!("{name} was written as {written}"))?;
    }
    Ok(Extracted { stored, renamed })
}

/// Where the entries go.
struct Target<'a> {
    folder: &'a Folder,
    /// DIR as it was asked for, which the messages name.
    path: &'a Path,
    input: &'a Path,
}

fn write(
    source: &mut Source,
    target: &Target,
    name: &str,
    entry: &Entry,
    content: &Content,
) -> Result<()> {
    let path = target.path.join(name);
    let failed = not_written(&path);
    target
        .folder
        .publish(name, target.input, failed, |mut file| match content {
            Content::Script(data) => file.write_all(data).map_err(failed),
            Content::Stored => copy(source, entry, None, file, failed),
            Content::Decoded(table) => copy(source, entry, Some(table), file, failed),
        })
}

enum Decoded {
    Proven(Table),
    /// With the key of the runtime, if it is known.
    Unproven(Option<Table>),
}

/// Looks at whether the format of the file proves the key of the runtime. `tried` is for all the
/// texts of the archive.
fn key_of(
    source: &mut Source,
    entry: &Entry,
    makers: [bool; 2],
    tried: &mut Tried,
) -> Result<Decoded> {
    // The two keys can read one file as two different things, so a format doesn't tell which of them
    // the runtime makes.
    let mut keys = entry.keys.into_iter().flatten().zip(makers);
    let Some((key, _)) = keys.find(|(_, can_make)| *can_make) else {
        return Ok(Decoded::Unproven(None));
    };
    let table = key.table();
    let mut plain = Plain {
        source,
        entry,
        table: &table,
        next: entry.offset,
        last: 0,
        part: Vec::new(),
        taken: 0,
    };
    let found = proof::find(&mut plain, entry.size);
    stop_when_interrupted()?;
    let is_proven = match found.map_err(|error| error.to_string())? {
        Some(Proof::Structure) => true,
        Some(Proof::Text) => tried.takes_text() && is_only_text(source, entry, &table, tried)?,
        None => false,
    };
    Ok(match is_proven {
        true => Decoded::Proven(table),
        false => Decoded::Unproven(Some(table)),
    })
}

/// Whether no other key gives a text from the start of the file.
fn is_only_text(
    source: &mut Source,
    entry: &Entry,
    table: &Table,
    tried: &mut Tried,
) -> Result<bool> {
    let end = entry.offset + entry.size;
    let mut used = [false; 256];
    for at in (entry.offset..end).step_by(CHUNK as usize) {
        stop_when_interrupted()?;
        for value in source.read(at, CHUNK.min(end - at))? {
            if let Some(used) = used.get_mut(usize::from(value)) {
                *used = true;
            }
        }
    }
    let start = source.read(entry.offset, entry.size.min(proof::TRIED_SIZE))?;
    let keys = scramble::every_key().map(|key| move |value| key.undo(value));
    Ok(proof::is_only_text(&start, &used, table, keys, tried))
}

/// What a key gives for a file, decoded as it is read.
struct Plain<'a> {
    source: &'a mut Source,
    entry: &'a Entry,
    table: &'a Table,
    /// The offset after the part.
    next: u64,
    /// The last byte of the part.
    last: u8,
    part: Vec<u8>,
    taken: usize,
}

impl BufRead for Plain<'_> {
    fn fill_buf(&mut self) -> io::Result<&[u8]> {
        if self.taken >= self.part.len() {
            if INTERRUPTED.load(Ordering::Relaxed) {
                return Err(io::ErrorKind::Interrupted.into());
            }
            let left = self.entry.offset + self.entry.size - self.next;
            let read = self.source.read(self.next, left.min(PART));
            self.part = read.map_err(io::Error::other)?;
            self.last = scramble::undo(&mut self.part, self.table, self.last);
            self.next += self.part.len() as u64;
            self.taken = 0;
        }
        Ok(self.part.get(self.taken..).unwrap_or_default())
    }

    fn consume(&mut self, amount: usize) {
        self.taken += amount;
    }
}

impl Read for Plain<'_> {
    fn read(&mut self, to: &mut [u8]) -> io::Result<usize> {
        let size = self.fill_buf()?.read(to)?;
        self.consume(size);
        Ok(size)
    }
}

impl Stream for Plain<'_> {
    fn rewind(&mut self) {
        (self.next, self.last) = (self.entry.offset, 0);
        self.part.clear();
        self.taken = 0;
    }
}

/// Writes an entry as stored, or decoded with a table.
fn copy(
    source: &mut Source,
    entry: &Entry,
    table: Option<&Table>,
    mut file: &File,
    failed: impl Fn(io::Error) -> Failure,
) -> Result<()> {
    let end = entry.offset + entry.size;
    let mut last = 0;
    for at in (entry.offset..end).step_by(CHUNK as usize) {
        stop_when_interrupted()?;
        let mut part = source.read(at, CHUNK.min(end - at))?;
        if let Some(table) = table {
            last = scramble::undo(&mut part, table, last);
        }
        file.write_all(&part).map_err(&failed)?;
    }
    Ok(())
}

fn stop_when_interrupted() -> Result<()> {
    if INTERRUPTED.load(Ordering::Relaxed) {
        return Err(Failure::Interrupted);
    }
    Ok(())
}

/// Maps a name from the archive to one that stays in the output and isn't a Windows device.
fn safe_name(name: &str) -> String {
    // Windows gives a long name a short one, such as PROGRA~1, and would take it for that other file.
    let is_wrong =
        |c: char| c.is_control() || r#"<>:"/\|?*"#.contains(c) || cfg!(windows) && c == '~';
    let base = name.replace(is_wrong, "_");
    match base.trim_matches([' ', '.']) {
        "" => "unnamed".to_owned(),
        base if is_device(base) => format!("_{base}"),
        base => base.to_owned(),
    }
}

/// Keeps entries that map to one name under numbered names, ignoring case as Windows does.
///
/// `taken` maps each name without case to the last number tried for it.
fn unique_name(name: &str, taken: &mut HashMap<String, u32>) -> String {
    // Each letter changes on its own, since the lower case of a whole word ends it with another
    // sigma. Some systems take an ß for two letters.
    let folded = name.chars().flat_map(char::to_lowercase);
    let folded = folded.collect::<String>().replace('ß', "ss");
    let Some(mut number) = taken.get(&folded).copied() else {
        taken.insert(folded, 1);
        return name.to_owned();
    };
    // A short name has its ~ before the dot.
    let mark = if cfg!(windows) && !name.contains('.') {
        '_'
    } else {
        '~'
    };
    loop {
        number += 1;
        let numbered = format!("{folded}{mark}{number}");
        if !taken.contains_key(&numbered) {
            taken.insert(numbered, 1);
            taken.insert(folded, number);
            return format!("{name}{mark}{number}");
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_stay_in_the_folder_and_are_never_devices() {
        for (name, expected) in [
            ("..\\..\\evil.txt", "_.._evil.txt"),
            ("../up.txt", "_up.txt"),
            ("C:\\a", "C__a"),
            (". .", "unnamed"),
            ("", "unnamed"),
            ("a\u{1b}\u{80}b", "a__b"),
            ("con.txt", "_con.txt"),
        ] {
            assert_eq!(safe_name(name), expected, "{name:?}");
        }
    }

    #[test]
    fn repeated_names_are_numbered_without_trying_every_number_again() {
        let mut taken = HashMap::new();
        for (name, expected) in [
            ("a.b", "a.b"),
            ("A.B", "A.B~2"),
            ("a.b~3", "a.b~3"),
            ("a.b", "a.b~4"),
            ("a.b~2", "a.b~2~2"),
            (".\u{391}\u{3a3}", ".\u{391}\u{3a3}"),
            (".\u{3b1}\u{3c3}", ".\u{3b1}\u{3c3}~2"),
            (".STRASSE", ".STRASSE"),
            (".stra\u{df}e", ".stra\u{df}e~2"),
        ] {
            assert_eq!(unique_name(name, &mut taken), expected);
        }
        for _ in 0..100_000 {
            unique_name("same", &mut taken);
        }
        assert_eq!(taken["same"], 100_000);
    }

    #[test]
    fn no_name_is_the_short_one_that_windows_gives_another_file() {
        let mut taken = HashMap::new();
        let names = ["PROGRA~1.EXE", "a", "a"];
        let names = names.map(|name| unique_name(&safe_name(name), &mut taken));
        let expected = if cfg!(windows) {
            ["PROGRA_1.EXE", "a", "a_2"]
        } else {
            ["PROGRA~1.EXE", "a", "a~2"]
        };
        assert_eq!(names, expected);
    }
}
