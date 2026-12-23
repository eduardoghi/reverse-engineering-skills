//! Guest memory and the `mem` functions.
//!
//! Scans read aligned pieces, so they never touch a page that the data doesn't reach. Copies go block by block, so a
//! size that the guest asks for is only as large on the host as one block.

use super::{Crt, Guest, Stop, Value, exact, int};

/// The longest string a function walks, in bytes.
pub(super) const MAX_STRING: u64 = 16 << 20;
/// Size of an aligned read. It divides the page size.
const PIECE: u64 = 256;
pub(super) const BLOCK: usize = 4096;

pub(crate) fn offset(at: u64, by: u64) -> Result<u64, Stop> {
    at.checked_add(by).ok_or(Stop::BadPointer(at))
}

/// The size of `count` characters of `W` bytes.
pub(super) fn bytes<const W: usize>(count: u64) -> Result<u64, Stop> {
    count
        .checked_mul(W as u64)
        .ok_or(Stop::BadPointer(u64::MAX))
}

/// An argument that is a `size_t` or a pointer.
pub(super) fn word(guest: &mut dyn Guest, index: usize) -> Result<u64, Stop> {
    let value = guest.int(index)?;
    Ok(if guest.pointer_size() == 4 {
        value & 0xFFFF_FFFF
    } else {
        value
    })
}

/// An argument that is an `int`.
pub(super) fn narrow(guest: &mut dyn Guest, index: usize) -> Result<i32, Stop> {
    Ok(guest.int(index)? as u32 as i32)
}

/// How many bytes to read at `at` to stay inside its aligned piece and within `left`.
fn piece(at: u64, left: u64) -> usize {
    (PIECE - at % PIECE).min(left) as usize
}

/// Reads a string byte by byte, one aligned piece at a time.
pub(super) struct Cursor {
    at: u64,
    taken: u64,
    buffer: [u8; PIECE as usize],
    next: usize,
    end: usize,
}

impl Cursor {
    pub(super) fn new(at: u64) -> Cursor {
        Cursor {
            at,
            taken: 0,
            buffer: [0; PIECE as usize],
            next: 0,
            end: 0,
        }
    }

    pub(super) fn peek(&mut self, guest: &mut dyn Guest) -> Result<u8, Stop> {
        if self.next == self.end {
            if self.taken >= MAX_STRING {
                return Err(endless(self.at));
            }
            let from = offset(self.at, self.taken)?;
            let length = piece(from, u64::MAX);
            guest.read(from, self.buffer.get_mut(..length).unwrap_or_default())?;
            self.taken += length as u64;
            (self.next, self.end) = (0, length);
        }
        Ok(self.buffer.get(self.next).copied().unwrap_or(0))
    }

    /// The byte at the cursor, which then moves past it.
    pub(super) fn take(&mut self, guest: &mut dyn Guest) -> Result<u8, Stop> {
        let byte = self.peek(guest)?;
        self.next += 1;
        Ok(byte)
    }

    /// The next character of `W` bytes, 1 or 2.
    pub(super) fn unit<const W: usize>(&mut self, guest: &mut dyn Guest) -> Result<u16, Stop> {
        let low = u16::from(self.take(guest)?);
        Ok(if W == 1 {
            low
        } else {
            low | u16::from(self.take(guest)?) << 8
        })
    }
}

fn endless(at: u64) -> Stop {
    Stop::Refused(format!(
        "the string at {at:#x} has no end within {} MiB",
        MAX_STRING >> 20
    ))
}

/// Reads up to `limit` characters from `at` until `done` accepts one, and returns its position. A string without an
/// end stops the walk at [`MAX_STRING`].
pub(super) fn scan<const W: usize>(
    guest: &mut dyn Guest,
    at: u64,
    limit: u64,
    mut done: impl FnMut(u64, u16) -> bool,
) -> Result<Option<u64>, Stop> {
    let mut text = Cursor::new(at);
    for index in 0..limit {
        if done(index, text.unit::<W>(guest)?) {
            return Ok(Some(index));
        }
    }
    Ok(None)
}

/// Characters of the string at `at`, looking at no more than `limit` of them.
pub(crate) fn length<const W: usize>(
    guest: &mut dyn Guest,
    at: u64,
    limit: u64,
) -> Result<u64, Stop> {
    Ok(scan::<W>(guest, at, limit, |_, unit| unit == 0)?.unwrap_or(limit))
}

/// Writes one character of `W` bytes at position `index`.
pub(super) fn put<const W: usize>(
    guest: &mut dyn Guest,
    at: u64,
    index: u64,
    unit: u16,
) -> Result<(), Stop> {
    let raw = unit.to_le_bytes();
    guest.write(
        offset(at, bytes::<W>(index)?)?,
        raw.get(..W).unwrap_or_default(),
    )
}

/// Fails at once when the far end of a large block is not there, before any work on the rest of it.
pub(super) fn reach(guest: &mut dyn Guest, at: u64, size: u64) -> Result<(), Stop> {
    if size > BLOCK as u64 {
        let last = offset(at, size - 1)?;
        let there = guest.read(last, &mut [0]);
        there.map_err(|stop| exact::failure(guest, at, size, false).unwrap_or(stop))?;
    }
    Ok(())
}

/// Copies as `memmove` does.
pub(crate) fn copy(guest: &mut dyn Guest, to: u64, from: u64, size: u64) -> Result<(), Stop> {
    reach(guest, from, size)?;
    reach(guest, to, size)?;
    let mut block = [0; BLOCK];
    let backwards = to > from && to - from < size;
    let mut done = 0;
    while done < size {
        let length = (size - done).min(BLOCK as u64);
        let start = if backwards {
            size - done - length
        } else {
            done
        };
        let part = block.get_mut(..length as usize).unwrap_or_default();
        guest.read(offset(from, start)?, part)?;
        guest.write(offset(to, start)?, part)?;
        done += length;
    }
    Ok(())
}

pub(crate) fn fill(guest: &mut dyn Guest, at: u64, byte: u8, size: u64) -> Result<(), Stop> {
    reach(guest, at, size)?;
    let block = [byte; BLOCK];
    let mut done = 0;
    while done < size {
        let length = (size - done).min(BLOCK as u64);
        guest.write(
            offset(at, done)?,
            block.get(..length as usize).unwrap_or_default(),
        )?;
        done += length;
    }
    Ok(())
}

pub(super) fn memcpy(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (to, from, size) = (word(guest, 0)?, word(guest, 1)?, word(guest, 2)?);
    copy(guest, to, from, size)?;
    Ok(Value::Int(to))
}

pub(super) fn memset(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (at, byte, size) = (word(guest, 0)?, narrow(guest, 1)? as u8, word(guest, 2)?);
    fill(guest, at, byte, size)?;
    Ok(Value::Int(at))
}

pub(super) fn memcmp(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (a, b, size) = (word(guest, 0)?, word(guest, 1)?, word(guest, 2)?);
    let (mut left, mut right) = ([0; PIECE as usize], [0; PIECE as usize]);
    let mut done = 0;
    while done < size {
        let (x, y) = (offset(a, done)?, offset(b, done)?);
        let length = piece(x, size - done).min(piece(y, size - done));
        let first = left.get_mut(..length).unwrap_or_default();
        let second = right.get_mut(..length).unwrap_or_default();
        guest.read(x, first)?;
        guest.read(y, second)?;
        for (p, q) in first.iter().zip(second.iter()) {
            if p != q {
                return Ok(int(if p < q { -1 } else { 1 }));
            }
        }
        done += length as u64;
    }
    Ok(int(0))
}

pub(super) fn memchr(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (at, wanted, size) = (word(guest, 0)?, narrow(guest, 1)? as u8, word(guest, 2)?);
    let mut buffer = [0; PIECE as usize];
    let mut seen = 0;
    while seen < size {
        let from = offset(at, seen)?;
        let part = buffer
            .get_mut(..piece(from, size - seen))
            .unwrap_or_default();
        guest.read(from, part)?;
        if let Some(index) = part.iter().position(|&byte| byte == wanted) {
            return Ok(Value::Int(at.wrapping_add(seen + index as u64)));
        }
        seen += part.len() as u64;
    }
    Ok(Value::Int(0))
}
