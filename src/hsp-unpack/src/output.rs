//! Lines written as they come, with a limit on how many bytes they add up to.

use std::io::Write;

use crate::error::{Failure, Result};

/// A program of 16 MB lists as 233 MB. A file made for it can name one long string in each
/// instruction.
const LIMIT: u64 = 1 << 30;

pub struct Output<W> {
    out: W,
    left: u64,
    is_line_open: bool,
}

impl<W: Write> Output<W> {
    pub fn new(out: W) -> Self {
        Self {
            out,
            left: LIMIT,
            is_line_open: false,
        }
    }

    /// The start of a line that has no limit of its own, so it can't be held in memory. `line` ends
    /// it.
    pub fn part(&mut self, text: &str) -> Result<()> {
        self.write(text, "")?;
        self.is_line_open = true;
        Ok(())
    }

    pub fn line(&mut self, text: &str) -> Result<()> {
        self.write(text, "\n")?;
        self.is_line_open = false;
        Ok(())
    }

    fn write(&mut self, text: &str, end: &str) -> Result<()> {
        let size = text.len() as u64 + end.len() as u64;
        let Some(left) = self.left.checked_sub(size) else {
            let message = format!("the output passes {LIMIT} bytes and stops here");
            // Who reads only the output has to know too.
            let start = if self.is_line_open { "\n" } else { "" };
            writeln!(self.out, "{start}{message}").map_err(Failure::Output)?;
            return Err(Failure::File(message));
        };
        self.left = left;
        self.out
            .write_all(text.as_bytes())
            .and_then(|()| self.out.write_all(end.as_bytes()))
            .map_err(Failure::Output)
    }

    pub fn flush(&mut self) -> Result<()> {
        self.out.flush().map_err(Failure::Output)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_output_stops_at_the_limit_and_says_so_in_a_line() {
        for (parts, expected) in [(&[][..], "abc\n"), (&["d", "e"], "abc\nde\n")] {
            let mut out = Output::new(Vec::new());
            out.left = 8;
            out.line("abc").unwrap();
            for part in parts {
                out.part(part).unwrap();
            }
            assert!(matches!(out.line("defg"), Err(Failure::File(_))));
            let text = String::from_utf8(out.out).unwrap();
            let message = "the output passes 1073741824 bytes and stops here\n";
            assert_eq!(text, expected.to_owned() + message);
        }
    }
}
