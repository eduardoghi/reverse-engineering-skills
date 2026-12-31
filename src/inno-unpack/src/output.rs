//! Standard output, with a limit, since a small installer can describe an endless listing.

use std::io::{self, BufWriter, Write};

use crate::common;
use crate::error::{Error, Result, fail};

const MAX_OUTPUT: u64 = 1 << 30;
/// Characters of a text that are in memory at a time. One text can be as long as the metadata.
const PIECE: usize = 1 << 12;

/// Only whole lines leave it, so that a message in stderr doesn't come out in the middle of one.
#[cfg(unix)]
type Stdout = io::LineWriter<std::fs::File>;
#[cfg(not(unix))]
type Stdout = io::Stdout;

pub struct Output<W: Write = BufWriter<Stdout>> {
    writer: W,
    left: u64,
    /// Whether the line has something, so that what comes next is another column.
    started: bool,
}

impl Output {
    pub fn stdout() -> io::Result<Self> {
        let stdout = common::stdout()?;
        #[cfg(unix)]
        let stdout = io::LineWriter::new(stdout);
        Ok(Output::new(BufWriter::with_capacity(1 << 16, stdout)))
    }
}

impl<W: Write> Output<W> {
    fn new(writer: W) -> Self {
        Output {
            writer,
            left: MAX_OUTPUT,
            started: false,
        }
    }

    fn write(&mut self, text: &str) -> Result<()> {
        let Some(left) = self.left.checked_sub(text.len() as u64) else {
            return fail(format!(
                "the output goes past {MAX_OUTPUT} bytes, so it stops here, maybe inside a line"
            ));
        };
        self.left = left;
        self.writer
            .write_all(text.as_bytes())
            .map_err(Error::Output)
    }

    /// Adds text that is already safe to print to the line.
    pub fn text(&mut self, text: &str) -> Result<()> {
        self.started |= !text.is_empty();
        self.write(text)
    }

    /// Adds UTF-16 text of the installer to the line, escaped.
    pub fn utf16(&mut self, raw: &[u8]) -> Result<()> {
        let mut chars = utf16(raw);
        let mut piece = String::new();
        loop {
            piece.clear();
            for char in chars.by_ref().take(PIECE) {
                push(&mut piece, char);
            }
            if piece.is_empty() {
                return Ok(());
            }
            self.text(&common::escape(&piece))?;
        }
    }

    pub fn end_line(&mut self) -> Result<()> {
        self.write("\n")?;
        self.started = false;
        Ok(())
    }

    pub fn line(&mut self, text: &str) -> Result<()> {
        self.text(text)?;
        self.end_line()
    }

    /// Starts another column, unless the line is empty.
    pub fn column(&mut self) -> Result<()> {
        if self.started {
            self.write("\t")?;
        }
        Ok(())
    }

    /// Adds a column with `name=value`, or nothing when the value is empty.
    pub fn field(&mut self, name: &str, value: &str) -> Result<()> {
        if value.is_empty() {
            return Ok(());
        }
        self.column()?;
        self.text(&format!("{name}={value}"))
    }

    /// Like `field`, for UTF-16 text of the installer.
    pub fn field_utf16(&mut self, name: &str, value: &[u8]) -> Result<()> {
        if value.is_empty() {
            return Ok(());
        }
        self.column()?;
        self.text(&format!("{name}="))?;
        self.utf16(value)
    }

    /// Prints a title, a line for each item and an empty line, or nothing when there are no items.
    pub fn section<T>(
        &mut self,
        title: &str,
        items: impl IntoIterator<Item = Result<T>>,
        mut show: impl FnMut(&mut Self, T) -> Result<()>,
    ) -> Result<()> {
        let mut empty = true;
        for item in items {
            let item = item?;
            if empty {
                self.line(&format!("[{title}]"))?;
                empty = false;
            }
            show(self, item)?;
            self.end_line()?;
        }
        if empty { Ok(()) } else { self.end_line() }
    }

    /// Says in the output itself that an error cut it short, for who doesn't see stderr. It takes no part in the limit.
    pub fn cut_short(&mut self, reason: &str) -> io::Result<()> {
        if self.left == MAX_OUTPUT {
            return Ok(());
        }
        let end = if self.started { "\n" } else { "" };
        writeln!(self.writer, "{end}incomplete\t{reason}")
    }

    pub fn flush(&mut self) -> io::Result<()> {
        self.writer.flush()
    }
}

/// The characters of UTF-16LE text, or the number of an unpaired surrogate.
pub fn utf16(raw: &[u8]) -> impl Iterator<Item = std::result::Result<char, u16>> + Clone {
    let units = raw
        .as_chunks()
        .0
        .iter()
        .map(|&unit| u16::from_le_bytes(unit));
    char::decode_utf16(units).map(|char| char.map_err(|error| error.unpaired_surrogate()))
}

/// UTF-16 text to escape, which has the escapes of its unpaired surrogates already.
pub fn visible(raw: &[u8]) -> String {
    let mut text = String::new();
    utf16(raw).for_each(|char| push(&mut text, char));
    text
}

/// Adds a character to text that will be escaped, or an unpaired surrogate as the escape itself, which stays as it is.
fn push(text: &mut String, char: std::result::Result<char, u16>) {
    match char {
        Ok(char) => text.push(char),
        Err(unit) => text.push_str(&format!("\\u{unit:04x}")),
    }
}

/// The text with no difference of case. Each character changes on its own, because the lower case of a whole text ends a
/// word with another sigma, and what is looked for can end in the middle of a word.
pub fn fold(text: &str) -> String {
    text.chars().flat_map(fold_char).collect()
}

pub fn fold_char(char: char) -> impl Iterator<Item = char> + Clone {
    let lower = char.to_lowercase();
    lower.map(|char| if char == 'ς' { 'σ' } else { char })
}

pub fn hex(raw: &[u8]) -> String {
    let digits = raw.iter().flat_map(|byte| [byte >> 4, byte & 0xF]);
    digits
        .filter_map(|digit| char::from_digit(digit.into(), 16))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_output_stops_at_its_limit() {
        let mut out = Output::new(Vec::new());
        out.left = 8;
        out.field("a", "b").unwrap();
        out.field("c", "d").unwrap();
        out.end_line().unwrap();
        assert!(matches!(out.end_line(), Err(Error::Installer(_))));
        assert_eq!(out.writer, b"a=b\tc=d\n");
    }

    #[cfg(unix)]
    #[test]
    fn only_whole_lines_leave_before_the_end() {
        let path = std::env::temp_dir().join(format!("inno-unpack-lines-{}", std::process::id()));
        let file = std::fs::File::create_new(&path).unwrap();
        let mut out = Output::new(BufWriter::with_capacity(41, Stdout::new(file)));
        for _ in 0..2 {
            out.line("a line of the output").unwrap();
        }
        let text = std::fs::read_to_string(&path).unwrap();
        std::fs::remove_file(&path).unwrap();
        assert!(text.ends_with("output\n"), "{text}");
    }

    #[test]
    fn an_output_that_was_cut_short_says_so() {
        let mut out = Output::new(Vec::new());
        out.cut_short("damaged").unwrap();
        assert_eq!(out.writer, b"");
        out.line("a").unwrap();
        out.cut_short("damaged").unwrap();
        out.text("b").unwrap();
        out.cut_short("damaged").unwrap();
        assert_eq!(
            out.writer,
            b"a\nincomplete\tdamaged\nb\nincomplete\tdamaged\n"
        );
    }

    #[test]
    fn an_unpaired_surrogate_is_shown_by_its_number() {
        let raw: Vec<u8> = [0x61, 0xD800, 0x62, 0xDC00, 0xD83D, 0xDE00, 0xDBFF]
            .into_iter()
            .flat_map(u16::to_le_bytes)
            .collect();
        let mut out = Output::new(Vec::new());
        out.utf16(&raw).unwrap();
        let expected = "a\\ud800b\\udc00\u{1f600}\\udbff";
        assert_eq!(str::from_utf8(&out.writer), Ok(expected));
    }

    #[test]
    fn a_text_is_the_same_whole_or_in_pieces() {
        // The pairs of surrogates cross from one piece to the next, in one text or in the other.
        for start in ["", "a"] {
            let text = format!("{start}{}\n", "\u{1f600}\u{202e}".repeat(PIECE));
            let raw: Vec<u8> = text.encode_utf16().flat_map(u16::to_le_bytes).collect();
            let mut out = Output::new(Vec::new());
            out.utf16(&raw).unwrap();
            assert_eq!(out.writer, common::escape(&text).as_bytes());
        }
    }

    #[test]
    fn a_word_is_found_in_the_middle_of_another() {
        for text in ["ΚΟΣ", "κος", "κοσ"] {
            assert_eq!(fold(text), "κοσ");
        }
        assert!(fold("ΚΟΣΜΟΣ").starts_with(&fold("ΚΟΣ")));
    }
}
