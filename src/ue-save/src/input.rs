//! A file read through a window, so that its size doesn't decide how much memory it takes.

use std::fs::File;
use std::io::{self, Read, Seek, SeekFrom};
use std::path::Path;

use crate::cursor::Data;
use crate::error::{Error, Result};

const READ_AHEAD: usize = 64 << 10;
/// What doesn't come from a regular file can't be read twice, so it stays in memory.
const MAX_PIPE: u64 = 256 << 20;

/// The part of some data that is in memory, from `start` on.
#[derive(Default)]
pub struct Window {
    pub start: u64,
    pub data: Vec<u8>,
}

impl Window {
    pub fn end(&self) -> u64 {
        self.start + self.data.len() as u64
    }

    pub fn get(&self, pos: u64, n: usize) -> Option<&[u8]> {
        let from = usize::try_from(pos.checked_sub(self.start)?).ok()?;
        self.data.get(from..from.checked_add(n)?)
    }
}

pub struct Input {
    file: File,
    len: u64,
    window: Window,
}

impl Input {
    pub fn open(path: &Path) -> io::Result<Self> {
        let file = File::open(path)?;
        let info = file.metadata()?;
        let mut len = info.len();
        let mut window = Window::default();
        if !info.is_file() {
            (&file).take(MAX_PIPE + 1).read_to_end(&mut window.data)?;
            len = window.end();
            if len > MAX_PIPE {
                let message =
                    format!("not a regular file, and it gives more than {MAX_PIPE} bytes");
                return Err(io::Error::other(message));
            }
        }
        Ok(Self { file, len, window })
    }

    pub fn len(&self) -> u64 {
        self.len
    }

    fn load(&mut self, pos: u64, n: usize) -> io::Result<()> {
        self.window.data.clear();
        self.window.start = pos;
        self.file.seek(SeekFrom::Start(pos))?;
        let size = n.max(READ_AHEAD) as u64;
        (&self.file).take(size).read_to_end(&mut self.window.data)?;
        Ok(())
    }
}

impl Data for Input {
    fn bytes(&mut self, pos: u64, n: usize) -> Result<&[u8]> {
        if self.window.get(pos, n).is_none() {
            self.load(pos, n)
                .map_err(|error| Error::Fatal(error.to_string()))?;
        }
        // The length was checked before, so the file is shorter than when it was opened.
        self.window
            .get(pos, n)
            .ok_or_else(|| Error::Fatal("the file shrank while it was read".to_owned()))
    }
}
