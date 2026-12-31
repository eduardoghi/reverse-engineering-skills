//! Positions in data that is read a piece at a time, and the values Unreal writes.

use crate::error::{Result, malformed};

/// A longer text isn't read, so that a length in the file can't fill the memory.
const MAX_TEXT: usize = 16 << 20;
/// A name in Unreal has at most 1023 characters.
const MAX_NAME: usize = 64 << 10;

pub trait Data {
    /// The `n` bytes at `pos`, which the caller has checked against the end of the data.
    fn bytes(&mut self, pos: u64, n: usize) -> Result<&[u8]>;

    /// Told of each text with UTF-16 that isn't valid, by where it starts.
    fn replaced(&mut self, _at: u64) {}
}

/// Where the next value starts and where the data that holds it ends. A copy looks ahead.
#[derive(Clone, Copy)]
pub struct Cursor {
    pub pos: u64,
    pub end: u64,
}

impl Cursor {
    pub fn left(&self) -> u64 {
        self.end.saturating_sub(self.pos)
    }

    pub fn skip(&mut self, n: u64) -> Result<()> {
        if n > self.left() {
            let (pos, end) = (self.pos, self.end);
            return Err(malformed!(
                "read of {n} bytes at {pos} runs past byte {end}"
            ));
        }
        self.pos += n;
        Ok(())
    }

    pub fn take<'d>(&mut self, data: &'d mut impl Data, n: usize) -> Result<&'d [u8]> {
        let pos = self.pos;
        self.skip(n as u64)?;
        data.bytes(pos, n)
    }

    pub fn array<const N: usize>(&mut self, data: &mut impl Data) -> Result<[u8; N]> {
        let mut out = [0; N];
        out.copy_from_slice(self.take(data, N)?);
        Ok(out)
    }

    pub fn u8(&mut self, data: &mut impl Data) -> Result<u8> {
        self.array(data).map(u8::from_le_bytes)
    }

    pub fn u16(&mut self, data: &mut impl Data) -> Result<u16> {
        self.array(data).map(u16::from_le_bytes)
    }

    pub fn u32(&mut self, data: &mut impl Data) -> Result<u32> {
        self.array(data).map(u32::from_le_bytes)
    }

    pub fn i32(&mut self, data: &mut impl Data) -> Result<i32> {
        self.array(data).map(i32::from_le_bytes)
    }

    pub fn u64(&mut self, data: &mut impl Data) -> Result<u64> {
        self.array(data).map(u64::from_le_bytes)
    }

    /// The FString of a value.
    pub fn text(&mut self, data: &mut impl Data) -> Result<String> {
        self.fstring(data, MAX_TEXT)
    }

    /// The FString of a property, a type or a class. A tag keeps several of them at once.
    pub fn name(&mut self, data: &mut impl Data) -> Result<String> {
        self.fstring(data, MAX_NAME)
    }

    /// An FString, a length that counts the terminator and then Latin-1, or UTF-16 when the length
    /// is negative.
    fn fstring(&mut self, data: &mut impl Data, limit: usize) -> Result<String> {
        let at = self.pos;
        let len = self.i32(data)?;
        if len == 0 {
            return Ok(String::new());
        }
        let wide = len < 0;
        let size = u64::from(len.unsigned_abs()) * if wide { 2 } else { 1 };
        let start = self.pos;
        self.skip(size)?;
        if size > limit as u64 {
            return Err(malformed!(
                "the text at {at} has {size} bytes, past the limit of {limit}"
            ));
        }
        let raw = data.bytes(start, size as usize)?;
        let terminator: &[u8] = if wide { &[0, 0] } else { &[0] };
        let Some(text) = raw.strip_suffix(terminator) else {
            return Err(malformed!("string at {at} has no terminator"));
        };
        if !wide {
            return Ok(match str::from_utf8(text) {
                Ok(ascii) if text.is_ascii() => ascii.to_owned(),
                _ => text.iter().map(|&byte| char::from(byte)).collect(),
            });
        }
        let mut valid = true;
        let (units, _) = text.as_chunks();
        let text = char::decode_utf16(units.iter().map(|&unit| u16::from_le_bytes(unit)))
            .map(|c| {
                valid &= c.is_ok();
                c.unwrap_or(char::REPLACEMENT_CHARACTER)
            })
            .collect();
        if !valid {
            data.replaced(at);
        }
        Ok(text)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::error::Error;

    impl Data for &[u8] {
        fn bytes(&mut self, pos: u64, n: usize) -> Result<&[u8]> {
            Ok(&self[pos as usize..][..n])
        }
    }

    fn read(mut bytes: &[u8]) -> Result<String> {
        let end = bytes.len() as u64;
        Cursor { pos: 0, end }.name(&mut bytes)
    }

    #[test]
    fn strings_in_both_encodings() {
        assert_eq!(read(&[0, 0, 0, 0]).unwrap(), "");
        assert_eq!(read(b"\x03\0\0\0a\xe9\0").unwrap(), "a\u{e9}");
        assert_eq!(read(b"\xfe\xff\xff\xff\xe5\x65\0\0").unwrap(), "\u{65e5}");
        // A lone surrogate.
        assert_eq!(read(b"\xfe\xff\xff\xff\x00\xd8\0\0").unwrap(), "\u{fffd}");
    }

    #[test]
    fn bad_strings() {
        let size = MAX_NAME + 1;
        let mut long = (size as i32).to_le_bytes().to_vec();
        long.resize(4 + size, 0);
        let past_limit = format!("the text at 0 has {size} bytes, past the limit of {MAX_NAME}");
        for (bytes, message) in [
            (&b"\x02\0\0\0ab"[..], "string at 0 has no terminator"),
            (b"\x03\0\0\0a\0", "read of 3 bytes at 4 runs past byte 6"),
            (
                b"\0\0\0\x80a\0",
                "read of 4294967296 bytes at 4 runs past byte 6",
            ),
            (&long, &past_limit),
        ] {
            assert!(matches!(read(bytes), Err(Error::Malformed(found)) if found == message));
        }
    }
}
