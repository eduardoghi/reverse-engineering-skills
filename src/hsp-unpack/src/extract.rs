//! Names and content of the files that `extract` writes.

use std::collections::HashMap;
use std::fs::{self, File};
use std::io::{self, Write};
use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering};

use crate::archive::{Entry, MAX_SCRIPT};
use crate::common::{escape_os, is_device, write_file};
use crate::error::{Failure, Result, not_written};
use crate::output::Output;
use crate::scramble;
use crate::source::Source;
use crate::text::escape;

/// This doesn't decrypt these files.
const ENCRYPTED: (&str, &str) = (".encrypted", "is encrypted with #epack");
/// The file is an .ax that this can't decode, as stored.
const SCRAMBLED: (&str, &str) = (".scrambled", "doesn't decode to an HSP3 script");
const TOO_LARGE: (&str, &str) = (".scrambled", "is over the limit for a script");
const CHUNK: u64 = 1 << 20;

static INTERRUPTED: AtomicBool = AtomicBool::new(false);

/// What isn't in `folder` as the archive has it.
pub struct Extracted {
    /// Files that didn't decode.
    pub stored: u64,
    /// Files with another name.
    pub renamed: u64,
}

/// Writes every entry to `folder` and reports the ones that aren't what their name says.
pub fn extract(
    source: &mut Source,
    input: &Path,
    entries: &[Entry],
    folder: &Path,
    out: &mut Output<impl Write>,
) -> Result<Extracted> {
    if entries.iter().map(|entry| entry.size).sum::<u64>() > source.len() {
        return Err(
            "the files of the archive overlap and add up to more than the whole file".into(),
        );
    }
    // Without a handler, an interruption would leave a file cut in the middle. A second one changes
    // nothing, because `timeout` sends two at once.
    let _ = ctrlc::try_set_handler(|| INTERRUPTED.store(true, Ordering::Relaxed));
    fs::create_dir_all(folder).map_err(not_written(folder))?;
    let mut taken = HashMap::new();
    let (mut kept, mut moved, mut renamed) = (Vec::new(), Vec::new(), 0);
    for entry in entries {
        stop_when_interrupted()?;
        let (mut script, mut mark) = (None, entry.encrypted.then_some(ENCRYPTED));
        let is_script = entry.name.to_ascii_lowercase().ends_with(".ax");
        if is_script && entry.size > MAX_SCRIPT {
            mark = Some(TOO_LARGE);
        } else if is_script {
            // An .ax is decoded even when it isn't marked as encrypted.
            let mut data = source.read(entry.offset, entry.size)?;
            mark = scramble::decode(&mut data, entry.keys)
                .err()
                .map(|_| SCRAMBLED);
            script = mark.is_none().then_some(data);
        }
        // The bytes aren't the file, so its name mustn't make them look like it.
        let suffix = mark.map_or("", |(suffix, _)| suffix);
        let name = unique_name(&(safe_name(&entry.name) + suffix), &mut taken);
        let is_renamed = name.strip_suffix(suffix) != Some(&entry.name);
        let path = folder.join(&name);
        let failed = not_written(&path);
        write_file(&path, input, failed, |mut file| match &script {
            Some(data) => file.write_all(data).map_err(failed),
            None => copy(source, entry, file, failed),
        })?;
        renamed += u64::from(is_renamed);
        match mark {
            Some((_, reason)) => kept.push((&entry.name, reason, name)),
            None if is_renamed => moved.push((&entry.name, name)),
            None => {}
        }
    }
    let folder = escape_os(folder.as_os_str());
    let (count, stored) = (entries.len(), kept.len() as u64);
    out.line(&format!("{count} files written to {folder}"))?;
    for (name, reason, written) in kept {
        let (name, written) = (escape(name), escape(&written));
        out.line(&format!(
            "{name} {reason} and was written as stored, as {written}"
        ))?;
    }
    for (name, written) in moved {
        let (name, written) = (escape(name), escape(&written));
        out.line(&format!("{name} was written as {written}"))?;
    }
    Ok(Extracted { stored, renamed })
}

fn copy(
    source: &mut Source,
    entry: &Entry,
    mut file: File,
    failed: impl Fn(io::Error) -> Failure,
) -> Result<()> {
    let end = entry.offset + entry.size;
    for at in (entry.offset..end).step_by(CHUNK as usize) {
        stop_when_interrupted()?;
        let part = source.read(at, CHUNK.min(end - at))?;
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
