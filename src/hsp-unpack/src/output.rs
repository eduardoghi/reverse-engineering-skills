//! Lines written as they come, with a limit on how many bytes they add up to.

use std::io::Write;

use crate::error::{Failure, Result};

/// A program of 16 MB lists as 233 MB. A file made for it can name one long string in each
/// instruction.
const LIMIT: u64 = 1 << 30;

pub struct Output<W> {
    out: W,
    left: u64,
}

impl<W: Write> Output<W> {
    pub fn new(out: W) -> Self {
        Self { out, left: LIMIT }
    }

    pub fn line(&mut self, text: &str) -> Result<()> {
        let Some(left) = self.left.checked_sub(text.len() as u64 + 1) else {
            let message = format!("the output passes {LIMIT} bytes and stops here");
            // Who reads only the output has to know too.
            self.write(&message)?;
            return Err(Failure::File(message));
        };
        self.left = left;
        self.write(text)
    }

    fn write(&mut self, text: &str) -> Result<()> {
        self.out
            .write_all(text.as_bytes())
            .and_then(|()| self.out.write_all(b"\n"))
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
    fn the_output_stops_at_a_whole_line_and_says_so() {
        let mut out = Output::new(Vec::new());
        out.left = 8;
        out.line("abc").unwrap();
        assert!(matches!(out.line("defg"), Err(Failure::File(_))));
        let text = String::from_utf8(out.out).unwrap();
        assert_eq!(
            text,
            "abc\nthe output passes 1073741824 bytes and stops here\n"
        );
    }
}
