//! Blocks of the harness heap that know their size, so that `realloc` can move one.
//!
//! In front of each block are its size and a mark made from its address. Freeing does nothing, and a block that grows
//! is always a new one. The mark of a moveable block of `GlobalAlloc` also has how many times it is locked.
//!
//! What the program doesn't ask to be zeroed starts filled with 0xCD, because Windows doesn't promise zeros there. A
//! field that is read before it is set then stands out, and doesn't pass for a zero that happens to be right.

use super::memory::{self, offset, word};
use super::{Crt, Guest, Stop, Value, set_errno};

/// What `Guest::alloc` leaves in front of a block.
const HEADER: u64 = 16;
const MARK: u64 = 0x6865_6170_626C_6F63;
const ENOMEM: u32 = 12;
/// The byte of memory that nothing was written to.
const UNSET: u8 = 0xCD;
/// The mark of a moveable block differs from that of a fixed one by its lock count plus one.
const MOST_LOCKS: u64 = 0xFFFF;

/// A zeroed block of `size` bytes, or NULL.
pub(crate) fn allocate(guest: &mut dyn Guest, size: u64) -> Result<u64, Stop> {
    let at = guest.alloc(size)?;
    let Some(block) = at.checked_sub(HEADER) else {
        return Ok(0);
    };
    let mut header = [0; HEADER as usize];
    let (first, second) = header.split_at_mut(8);
    first.copy_from_slice(&size.to_le_bytes());
    second.copy_from_slice(&(MARK ^ block).to_le_bytes());
    guest.write(block, &header)?;
    Ok(at)
}

/// The size of the block that starts at `at`, and what its mark has besides the address.
fn header(guest: &mut dyn Guest, at: u64, function: &str) -> Result<(u64, u64), Stop> {
    let foreign = || {
        Stop::Refused(format!(
            "{function}, the block at {at:#x} did not come from this heap"
        ))
    };
    let block = at.checked_sub(HEADER).ok_or_else(foreign)?;
    let (mut size, mut mark) = ([0; 8], [0; 8]);
    guest.read(block, &mut size)?;
    guest.read(offset(block, 8)?, &mut mark)?;
    let state = u64::from_le_bytes(mark) ^ MARK ^ block;
    if state > MOST_LOCKS + 1 {
        return Err(foreign());
    }
    Ok((u64::from_le_bytes(size), state))
}

/// The size of the block that starts at `at`.
pub(crate) fn size_of(guest: &mut dyn Guest, at: u64, function: &str) -> Result<u64, Stop> {
    Ok(header(guest, at, function)?.0)
}

/// How many times the block at `at` is locked, or `None` for a block that isn't moveable.
pub(crate) fn locks(guest: &mut dyn Guest, at: u64, function: &str) -> Result<Option<u64>, Stop> {
    Ok(header(guest, at, function)?.1.checked_sub(1))
}

/// Makes the block at `at`, which came from this heap, a moveable one with that many locks.
pub(crate) fn set_locks(guest: &mut dyn Guest, at: u64, locks: u64) -> Result<(), Stop> {
    let block = at.checked_sub(HEADER).ok_or(Stop::BadPointer(at))?;
    let mark = MARK ^ block ^ (locks.min(MOST_LOCKS) + 1);
    guest.write(offset(block, 8)?, &mark.to_le_bytes())
}

/// Makes the block at `at`, which came from this heap, a smaller one where it is.
pub(crate) fn shrink(guest: &mut dyn Guest, at: u64, size: u64) -> Result<(), Stop> {
    let block = at.checked_sub(HEADER).ok_or(Stop::BadPointer(at))?;
    guest.write(block, &size.to_le_bytes())
}

/// A new block of `size` bytes, or NULL, with the contents of the one at `at` as far as both go. A NULL `at` only
/// allocates. What is past the old contents is zero when `zeroed` asks for it.
pub(crate) fn resize(
    guest: &mut dyn Guest,
    at: u64,
    size: u64,
    zeroed: bool,
    function: &str,
) -> Result<u64, Stop> {
    let old = if at == 0 {
        0
    } else {
        size_of(guest, at, function)?
    };
    let block = allocate(guest, size)?;
    if block != 0 {
        let kept = old.min(size);
        if kept != 0 {
            memory::copy(guest, block, at, kept)?;
        }
        if !zeroed && size > kept {
            memory::fill(guest, offset(block, kept)?, UNSET, size - kept)?;
        }
    }
    Ok(block)
}

/// What a function of the CRT returns for a block, with the `errno` of one that didn't fit.
fn given(guest: &mut dyn Guest, block: u64) -> Result<Value, Stop> {
    if block == 0 {
        set_errno(guest, ENOMEM)?;
    }
    Ok(Value::Int(block))
}

/// `count * size`, when it fits in a `size_t` of the program.
fn product(guest: &dyn Guest, count: u64, size: u64) -> Option<u64> {
    let largest = if guest.pointer_size() == 4 {
        u64::from(u32::MAX)
    } else {
        u64::MAX
    };
    count.checked_mul(size).filter(|&total| total <= largest)
}

/// An empty block has one byte, as the ones of the functions below.
pub(super) fn malloc(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let size = word(guest, 0)?;
    let block = resize(guest, 0, size.max(1), false, "malloc")?;
    given(guest, block)
}

/// NULL, as the CRT returns, when the product doesn't fit.
pub(super) fn calloc(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (count, size) = (word(guest, 0)?, word(guest, 1)?);
    let block = match product(guest, count, size) {
        Some(total) => allocate(guest, total.max(1))?,
        None => 0,
    };
    given(guest, block)
}

/// A size of 0 frees the block and gives NULL.
pub(super) fn realloc(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (at, size) = (word(guest, 0)?, word(guest, 1)?);
    if at != 0 && size == 0 {
        return Ok(Value::Int(0));
    }
    let block = resize(guest, at, size.max(1), false, "realloc")?;
    given(guest, block)
}

/// `realloc` for `count` elements, in which what is past the old block is zero.
pub(super) fn recalloc(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (at, count, size) = (word(guest, 0)?, word(guest, 1)?, word(guest, 2)?);
    let Some(total) = product(guest, count, size) else {
        return given(guest, 0);
    };
    if at != 0 && total == 0 {
        return Ok(Value::Int(0));
    }
    let block = resize(guest, at, total.max(1), true, "_recalloc")?;
    given(guest, block)
}

pub(super) fn msize(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let at = word(guest, 0)?;
    Ok(Value::Int(size_of(guest, at, "_msize")?))
}

/// `_strdup` and `_wcsdup`, for characters of `W` bytes. A NULL string gives NULL.
pub(super) fn strdup<const W: usize>(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let from = word(guest, 0)?;
    if from == 0 {
        return Ok(Value::Int(0));
    }
    let size = memory::bytes::<W>(memory::length::<W>(guest, from, u64::MAX)? + 1)?;
    let block = allocate(guest, size)?;
    memory::copy(guest, block, from, size)?;
    Ok(Value::Int(block))
}
