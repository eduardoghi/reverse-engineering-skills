//! The input file, read in parts so that a game of any size takes little memory.

use std::fs::File;
use std::io::{self, Cursor, Read, Seek, SeekFrom};
use std::path::Path;

use crate::common::read_open;

/// What isn't a regular file can't be read twice, so it stays in memory.
const PIPE_LIMIT: u64 = 1 << 30;

trait Input: Read + Seek {}
impl<T: Read + Seek> Input for T {}

pub struct Source {
    input: Box<dyn Input>,
    len: u64,
}

impl Source {
    pub fn open(path: &Path) -> io::Result<Self> {
        let file = File::open(path)?;
        let info = file.metadata()?;
        if info.is_file() {
            return Ok(Self {
                input: Box::new(file),
                len: info.len(),
            });
        }
        Ok(Self::from_bytes(read_open(&file, PIPE_LIMIT)?))
    }

    pub fn from_bytes(data: Vec<u8>) -> Self {
        Self {
            len: data.len() as u64,
            input: Box::new(Cursor::new(data)),
        }
    }

    pub fn len(&self) -> u64 {
        self.len
    }

    /// Up to `size` bytes from `offset`, fewer when the file ends first.
    pub fn read(&mut self, offset: u64, size: u64) -> Result<Vec<u8>, String> {
        let size = size.min(self.len.saturating_sub(offset));
        let mut data = Vec::new();
        self.fill(offset, size, &mut data)
            .map_err(|error| error.to_string())?;
        if data.len() as u64 != size {
            return Err("the file shrank while it was read".to_owned());
        }
        Ok(data)
    }

    fn fill(&mut self, offset: u64, size: u64, data: &mut Vec<u8>) -> io::Result<()> {
        if size > 0 {
            data.try_reserve_exact(usize::try_from(size).unwrap_or(usize::MAX))?;
            self.input.seek(SeekFrom::Start(offset))?;
            (&mut self.input).take(size).read_to_end(data)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_part_ends_with_the_file() {
        let mut source = Source::from_bytes(b"1234".to_vec());
        assert_eq!(source.read(1, 2).unwrap(), b"23");
        assert_eq!(source.read(3, u64::MAX).unwrap(), b"4");
        assert_eq!(source.read(u64::MAX, 1).unwrap(), b"");
        source.len = 5;
        assert!(source.read(3, 2).is_err());
    }
}
