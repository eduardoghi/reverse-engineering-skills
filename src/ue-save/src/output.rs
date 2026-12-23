//! Lines written as they come, with a limit on how many bytes they add up to.

use std::io::Write;

use crate::error::{Error, Result};

const MAX_OUTPUT: u64 = 1 << 30;
/// Enough for the deepest nesting that props accepts.
static SPACES: [u8; 4096] = [b' '; 4096];

pub struct Output<W> {
    out: W,
    left: u64,
}

impl<W: Write> Output<W> {
    pub fn new(out: W) -> Self {
        Self {
            out,
            left: MAX_OUTPUT,
        }
    }

    /// How many bytes can still be written.
    pub fn left(&self) -> u64 {
        self.left
    }

    /// Writes `text` with two spaces for each level of `indent`.
    pub fn line(&mut self, indent: usize, text: &str) -> Result<()> {
        let spaces = SPACES.get(..2 * indent).unwrap_or(&SPACES);
        let size = (spaces.len() + text.len() + 1) as u64;
        self.left = self.left.checked_sub(size).ok_or_else(|| {
            Error::Fatal(format!(
                "the listing goes past {MAX_OUTPUT} bytes, pass a smaller --depth"
            ))
        })?;
        [spaces, text.as_bytes(), b"\n"]
            .iter()
            .try_for_each(|part| self.out.write_all(part))
            .map_err(Error::Write)
    }

    pub fn flush(&mut self) -> Result<()> {
        self.out.flush().map_err(Error::Write)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stops_at_the_limit_with_whole_lines() {
        let mut out = Output::new(Vec::new());
        out.left = 12;
        out.line(2, "abc").unwrap();
        assert!(matches!(out.line(0, "abcd"), Err(Error::Fatal(_))));
        assert_eq!(out.out, b"    abc\n");
    }
}
