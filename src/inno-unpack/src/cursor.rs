//! Bounded reads of little-endian fields.

use crate::error::{Result, fail};

fn too_short<T>(size: usize, pos: usize) -> Result<T> {
    fail(format!(
        "read of {size} bytes at {pos} runs past the end, the layout doesn't fit this file"
    ))
}

/// Reads `N` bytes at a fixed position of a record.
pub fn array<const N: usize>(data: &[u8], pos: usize) -> Result<[u8; N]> {
    match data.get(pos..).and_then(|rest| rest.first_chunk()) {
        Some(raw) => Ok(*raw),
        None => too_short(N, pos),
    }
}

pub fn u8_at(data: &[u8], pos: usize) -> Result<u8> {
    array(data, pos).map(u8::from_le_bytes)
}

pub fn u16_at(data: &[u8], pos: usize) -> Result<u16> {
    array(data, pos).map(u16::from_le_bytes)
}

pub fn u32_at(data: &[u8], pos: usize) -> Result<u32> {
    array(data, pos).map(u32::from_le_bytes)
}

pub fn i32_at(data: &[u8], pos: usize) -> Result<i32> {
    array(data, pos).map(i32::from_le_bytes)
}

pub fn u64_at(data: &[u8], pos: usize) -> Result<u64> {
    array(data, pos).map(u64::from_le_bytes)
}

pub struct Cursor<'a> {
    data: &'a [u8],
    pub pos: usize,
}

impl<'a> Cursor<'a> {
    pub fn new(data: &'a [u8], pos: usize) -> Self {
        Cursor { data, pos }
    }

    pub fn left(&self) -> usize {
        self.data.len().saturating_sub(self.pos)
    }

    pub fn take(&mut self, size: usize) -> Result<&'a [u8]> {
        let end = self.pos.saturating_add(size);
        let Some(raw) = self.data.get(self.pos..end) else {
            return too_short(size, self.pos);
        };
        self.pos = end;
        Ok(raw)
    }

    pub fn array<const N: usize>(&mut self) -> Result<[u8; N]> {
        array(self.take(N)?, 0)
    }

    pub fn u8(&mut self) -> Result<u8> {
        self.array().map(u8::from_le_bytes)
    }

    pub fn u32(&mut self) -> Result<u32> {
        self.array().map(u32::from_le_bytes)
    }

    pub fn i32(&mut self) -> Result<i32> {
        self.array().map(i32::from_le_bytes)
    }

    /// Bytes behind a 32-bit length.
    pub fn blob(&mut self) -> Result<&'a [u8]> {
        let size = self.u32()?;
        self.take(size as usize)
    }

    /// UTF-16 behind a 32-bit length in bytes.
    pub fn utf16(&mut self) -> Result<&'a [u8]> {
        let raw = self.blob()?;
        if raw.len() % 2 != 0 {
            return fail(format!(
                "odd UTF-16 length before {}, the layout doesn't fit this file",
                self.pos
            ));
        }
        Ok(raw)
    }
}
