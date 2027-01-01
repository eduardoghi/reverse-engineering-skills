//! Print the strings of an Unreal Engine localization file (.locres).

mod cli;
#[path = "../../native/common/mod.rs"]
mod common;
mod locres;

use std::ffi::OsStr;
use std::io::{self, BufWriter, Write};
use std::process::ExitCode;

use cli::Command;
use locres::{FStr, Locres, Text, Unmatched};

const TOOL: &str = env!("CARGO_PKG_NAME");
/// The largest file read. A million entries take about 100 MB.
const MAX_INPUT: u64 = 256 << 20;
/// Entries can share one long text, so the output has no useful relation to the size of the file.
const MAX_OUTPUT: u64 = 1 << 30;
/// Entries past the text table that get a line of their own, and the characters of their key in it.
const NAMED: u64 = 20;
const NAMED_KEY: usize = 256;

/// Why the tool stopped before the end.
enum Failure {
    /// The file can't be read, or passes a limit.
    File(String),
    /// The output can't be written.
    Output(io::Error),
}

impl From<String> for Failure {
    fn from(message: String) -> Self {
        Failure::File(message)
    }
}

impl From<io::Error> for Failure {
    fn from(error: io::Error) -> Self {
        Failure::Output(error)
    }
}

/// Writes the characters with the escapes of this tool, and returns the number of bytes. Half of a surrogate pair
/// is an escape too.
fn escape(out: &mut impl Write, text: impl Iterator<Item = Result<char, u16>>) -> io::Result<u64> {
    let mut size: u64 = 0;
    let mut utf8 = [0; 4];
    let mut code = Vec::new();
    for c in text {
        let shown = match c {
            Ok('\t') => b"\\t",
            Ok('\n') => b"\\n",
            Ok('\r') => b"\\r",
            Ok('\\') => b"\\\\",
            Ok(c) if common::is_printable(c) => c.encode_utf8(&mut utf8).as_bytes(),
            _ => {
                code.clear();
                write!(code, "\\x{:02x}", c.map_or_else(u32::from, u32::from))?;
                &code
            }
        };
        out.write_all(shown)?;
        size = size.saturating_add(shown.len() as u64);
    }
    Ok(size)
}

/// Writes one entry and returns the number of bytes.
fn write_line(out: &mut impl Write, fields: [FStr<'_>; 3]) -> io::Result<u64> {
    let mut size: u64 = 0;
    for (field, end) in fields.into_iter().zip([b"\t", b"\t", b"\n"]) {
        let written = match field {
            // Most strings are plain ASCII that needs no change. Looking at every byte, without stopping at the
            // first that isn't, lets the compiler check many at once.
            FStr::Latin1(bytes)
                if bytes.iter().fold(true, |plain, &b| {
                    plain & matches!(b, b' '..=b'~') & (b != b'\\')
                }) =>
            {
                out.write_all(bytes)?;
                bytes.len() as u64
            }
            _ => escape(out, field.chars())?,
        };
        out.write_all(end)?;
        size = size.saturating_add(written).saturating_add(1);
    }
    Ok(size)
}

/// The text with no difference of case. Each character changes on its own, since the lower case of a whole text
/// ends a word with another sigma, and the end of a text to look for can be in the middle of a word.
fn fold(text: impl Iterator<Item = char>) -> String {
    text.flat_map(char::to_lowercase)
        .map(|c| if c == 'ς' { 'σ' } else { c })
        .collect()
}

/// Whether `value` has one of the texts, which went through `fold`.
fn has_any(value: FStr<'_>, wanted: &[String]) -> bool {
    let value = match value {
        FStr::Latin1(bytes) if bytes.is_ascii() => {
            str::from_utf8(bytes).unwrap_or_default().to_lowercase()
        }
        // Half of a surrogate pair is in no text to look for, and neither is a NUL.
        _ => fold(value.chars().map(|c| c.unwrap_or('\0'))),
    };
    wanted.iter().any(|text| value.contains(text.as_str()))
}

/// Says that the entry with this key points past the text table.
fn report_astray(key: FStr<'_>) -> io::Result<()> {
    let mut shown = Vec::new();
    escape(&mut shown, key.chars().take(NAMED_KEY))?;
    if key.chars().nth(NAMED_KEY).is_some() {
        shown.extend(b"...");
    }
    let shown = String::from_utf8_lossy(&shown);
    common::complain(TOOL, &format!("{shown} points past the text table"));
    Ok(())
}

/// Prints the entries that have one of `texts`, up to `limit` bytes. Returns how many of all the entries point past the
/// text table, and what else the two don't have of each other.
fn print(
    locres: &Locres<'_>,
    texts: &[String],
    out: &mut impl Write,
    limit: u64,
) -> Result<(u64, Unmatched), Failure> {
    let wanted: Vec<String> = texts.iter().map(|text| fold(text.chars())).collect();
    let kept = |text| texts.is_empty() || has_any(text, &wanted);
    // Each string of the table is looked at once, however many entries point at it.
    let looked_at = if texts.is_empty() {
        0
    } else {
        locres.table_len()
    };
    let in_table: Vec<bool> = (0..looked_at)
        .map(|index| locres.table_text(index).is_some_and(kept))
        .collect();
    let mut uses: Vec<u32> = vec![0; locres.table_len()];
    let mut left = limit;
    let mut astray: u64 = 0;
    locres.for_each_entry(|entry| {
        let text = match entry.text {
            Text::Inline(text) => Some(text),
            Text::Index(index) => {
                if let Some(uses) = uses.get_mut(index) {
                    *uses = uses.saturating_add(1);
                }
                locres.table_text(index)
            }
        };
        if text.is_none() {
            astray = astray.saturating_add(1);
            if astray <= NAMED {
                // Keep the lines before the warning ahead of it.
                out.flush()?;
                report_astray(entry.key)?;
            }
        }
        let text_kept = match entry.text {
            Text::Inline(text) => kept(text),
            Text::Index(index) => in_table.get(index) == Some(&true),
        };
        if !text_kept && !kept(entry.key) {
            return Ok(());
        }
        let empty = FStr::Latin1(&[]);
        let line = [entry.namespace, entry.key, text.unwrap_or(empty)];
        // A byte of the file gives four of output at most, so only a line near the limit is measured before.
        let most = line.iter().fold(3, |sum: u64, field| {
            sum.saturating_add((field.len() as u64).saturating_mul(4))
        });
        if most > left && write_line(&mut io::sink(), line)? > left {
            return Err(Failure::File(format!(
                "the output passes {limit} bytes, give a text to keep fewer entries"
            )));
        }
        left = left.saturating_sub(write_line(out, line)?);
        Ok(())
    })?;
    Ok((astray, locres.unmatched(&uses)))
}

/// Prints the entries of the file, reports what doesn't add up in it, and returns whether every entry is there with its text.
fn print_file(file: &OsStr, texts: &[String], report: impl Fn(&str)) -> Result<bool, Failure> {
    let data = common::read_file(file, MAX_INPUT).map_err(|error| error.to_string())?;
    let locres =
        Locres::parse(&data).map_err(|error| format!("not a readable locres ({error})"))?;
    for warning in &locres.warnings {
        report(warning);
    }
    let mut out = BufWriter::with_capacity(1 << 16, common::stdout()?);
    let printed = print(&locres, texts, &mut out, MAX_OUTPUT);
    // Keep the lines before an error ahead of it.
    out.flush()?;
    let (astray, unmatched) = printed?;
    if astray > NAMED {
        report(&format!(
            "{astray} entries point past the text table, and only the first {NAMED} are named"
        ));
    }
    let Unmatched {
        fewer,
        more,
        unused,
        left_out,
    } = unmatched;
    if left_out {
        report("those bytes before the text table look like entries that a damaged count left out");
        return Ok(false);
    }
    if fewer > 0 {
        report(&format!(
            "{fewer} texts have fewer entries than their reference count, so some are missing or have another text"
        ));
    } else if more > 0 {
        report(&format!(
            "{more} texts have more entries than their reference count"
        ));
    }
    if unused > 0 {
        report(&format!(
            "{unused} texts of the table are not shown, since no entry uses them"
        ));
    }
    Ok(astray == 0 && fewer == 0)
}

fn run(file: &OsStr, texts: &[String]) -> ExitCode {
    let name = common::escape_os(file);
    let report = |message: &str| common::complain(TOOL, &format!("{name}: {message}"));
    match print_file(file, texts, report) {
        // A message can be the only sign of a problem in the file.
        Ok(true) if common::message_lost() => ExitCode::FAILURE,
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(Failure::File(message)) => {
            report(&message);
            ExitCode::FAILURE
        }
        Err(Failure::Output(error)) => common::output_failed(TOOL, &error, 1),
    }
}

fn main() -> ExitCode {
    let text = match cli::parse(std::env::args_os().skip(1)) {
        Ok(Command::Print { file, texts }) => return run(&file, &texts),
        Ok(Command::Help) => cli::HELP.to_owned(),
        Ok(Command::Version) => format!("{TOOL} {} (Rust)\n", env!("CARGO_PKG_VERSION")),
        Err(message) => return common::usage_error(TOOL, cli::USAGE, &format!("error: {message}")),
    };
    match common::stdout().and_then(|mut out| out.write_all(text.as_bytes())) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => common::output_failed(TOOL, &error, 1),
    }
}

#[cfg(test)]
#[allow(clippy::arithmetic_side_effects)]
mod tests {
    use super::*;

    fn fstring(text: &[u8]) -> Vec<u8> {
        let size = u32::try_from(text.len() + 1).unwrap();
        [&size.to_le_bytes(), text, b"\0"].concat()
    }

    /// A legacy file with one entry for each text, all in the namespace `n` and with the key `k`.
    fn legacy(texts: &[&[u8]]) -> Vec<u8> {
        let count = u32::try_from(texts.len()).unwrap().to_le_bytes();
        let mut data = [&[1, 0, 0, 0], &fstring(b"n")[..], &count].concat();
        for text in texts {
            data.extend([&fstring(b"k")[..], &[0; 4], &fstring(text)].concat());
        }
        data
    }

    #[test]
    fn the_output_stops_at_the_last_line_that_fits() {
        let data = legacy(&[br"C:\a", b"\x01\x02\x03\x04", b"\\\t\xe9\xad", b"", b"end"]);
        let locres = Locres::parse(&data).unwrap();
        let mut whole = Vec::new();
        assert!(print(&locres, &[], &mut whole, u64::MAX).is_ok());
        let lines = concat!(
            "n\tk\tC:\\\\a\n",
            "n\tk\t\\x01\\x02\\x03\\x04\n",
            "n\tk\t\\\\\\té\\xad\n",
            "n\tk\t\n",
            "n\tk\tend\n",
        );
        assert_eq!(String::from_utf8_lossy(&whole), lines);
        for limit in 0..=whole.len() {
            let mut out = Vec::new();
            let printed = print(&locres, &[], &mut out, limit as u64);
            assert_eq!(printed.is_ok(), limit == whole.len());
            let end = whole[..limit].iter().rposition(|&b| b == b'\n');
            assert_eq!(out, whole[..end.map_or(0, |at| at + 1)], "limit {limit}");
        }
    }

    #[test]
    fn half_of_a_surrogate_pair_is_an_escape_and_matches_nothing() {
        let half = FStr::Utf16(&[0xe9, 0, 0x3d, 0xd8]);
        let mut out = Vec::new();
        escape(&mut out, half.chars()).unwrap();
        assert_eq!(String::from_utf8_lossy(&out), "é\\xd83d");
        assert!(has_any(half, &["é".to_owned()]));
        assert!(!has_any(half, &["\u{fffd}".to_owned()]));
    }

    #[test]
    fn case_does_not_matter_in_the_middle_of_a_word_either() {
        let word = "κοσμος".encode_utf16().flat_map(u16::to_le_bytes);
        let word: Vec<u8> = word.collect();
        for text in ["ΚΟΣ", "κος", "κοσ", "ΣΜΟΣ", "Σ"] {
            let wanted = [fold(text.chars())];
            assert!(has_any(FStr::Utf16(&word), &wanted), "{text}");
        }
        assert!(has_any(FStr::Latin1(b"\xc9T\xc9"), &[fold("été".chars())]));
        assert!(!has_any(FStr::Utf16(&word), &[fold("ΚΟΜ".chars())]));
    }
}
