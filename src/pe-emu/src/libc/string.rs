//! The string functions, for `char` and for the 16 bit `wchar_t`. `W` is the bytes of a character.

use super::memory::{
    self, BLOCK, Cursor, MAX_STRING, bytes, copy, fill, length, narrow, offset, reach, scan, word,
};
use super::{Crt, Guest, Stop, Value, int};

/// The longest string that `strstr` can look for.
const MAX_NEEDLE: u64 = 1 << 20;

/// A character argument, as the function for `W` takes it.
fn wanted<const W: usize>(guest: &mut dyn Guest, index: usize) -> Result<u16, Stop> {
    let value = narrow(guest, index)? as u16;
    Ok(if W == 1 { value & 0xFF } else { value })
}

/// The address of the character at `index`.
fn character<const W: usize>(at: u64, index: u64) -> u64 {
    at.wrapping_add(index.wrapping_mul(W as u64))
}

pub(super) fn strlen<const W: usize>(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let at = word(guest, 0)?;
    Ok(Value::Int(length::<W>(guest, at, u64::MAX)?))
}

pub(super) fn strnlen<const W: usize>(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (at, most) = (word(guest, 0)?, word(guest, 1)?);
    Ok(Value::Int(length::<W>(guest, at, most)?))
}

pub(super) fn strcpy<const W: usize>(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (to, from) = (word(guest, 0)?, word(guest, 1)?);
    let size = length::<W>(guest, from, u64::MAX)?;
    copy(guest, to, from, bytes::<W>(size + 1)?)?;
    Ok(Value::Int(to))
}

pub(super) fn strncpy<const W: usize>(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (to, from, size) = (word(guest, 0)?, word(guest, 1)?, word(guest, 2)?);
    let room = bytes::<W>(size)?;
    reach(guest, to, room)?;
    let kept = bytes::<W>(length::<W>(guest, from, size)?)?;
    copy(guest, to, from, kept)?;
    fill(guest, offset(to, kept)?, 0, room - kept)?;
    Ok(Value::Int(to))
}

pub(super) fn strcat<const W: usize>(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (to, from) = (word(guest, 0)?, word(guest, 1)?);
    let end = offset(to, bytes::<W>(length::<W>(guest, to, u64::MAX)?)?)?;
    let size = length::<W>(guest, from, u64::MAX)?;
    copy(guest, end, from, bytes::<W>(size + 1)?)?;
    Ok(Value::Int(to))
}

pub(super) fn strncat<const W: usize>(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (to, from, most) = (word(guest, 0)?, word(guest, 1)?, word(guest, 2)?);
    let end = offset(to, bytes::<W>(length::<W>(guest, to, u64::MAX)?)?)?;
    let size = bytes::<W>(length::<W>(guest, from, most)?)?;
    copy(guest, end, from, size)?;
    memory::put::<W>(guest, offset(end, size)?, 0, 0)?;
    Ok(Value::Int(to))
}

/// The NUL counts as part of the string, so looking for it finds the end.
pub(super) fn strchr<const W: usize>(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (at, wanted) = (word(guest, 0)?, wanted::<W>(guest, 1)?);
    let mut found = false;
    let index = scan::<W>(guest, at, u64::MAX, |_, unit| {
        found = unit == wanted;
        found || unit == 0
    })?;
    Ok(Value::Int(match index {
        Some(index) if found => character::<W>(at, index),
        _ => 0,
    }))
}

pub(super) fn strrchr<const W: usize>(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (at, wanted) = (word(guest, 0)?, wanted::<W>(guest, 1)?);
    let mut last = None;
    scan::<W>(guest, at, u64::MAX, |index, unit| {
        if unit == wanted {
            last = Some(index);
        }
        unit == 0
    })?;
    Ok(Value::Int(
        last.map_or(0, |index| character::<W>(at, index)),
    ))
}

/// Knuth, Morris and Pratt, so that no pair of strings makes the search quadratic.
pub(super) fn strstr<const W: usize>(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (haystack, sought) = (word(guest, 0)?, word(guest, 1)?);
    let size = length::<W>(guest, sought, MAX_NEEDLE + 1)?;
    if size > MAX_NEEDLE {
        return Err(Stop::Refused(format!(
            "strstr looks for more than {MAX_NEEDLE} characters"
        )));
    }
    if size == 0 {
        return Ok(Value::Int(haystack));
    }
    let mut needle = Vec::with_capacity(size as usize);
    let mut text = Cursor::new(sought);
    for _ in 0..size {
        needle.push(text.unit::<W>(guest)?);
    }
    let at = |index: usize| needle.get(index).copied().unwrap_or(0);
    // For each prefix of the needle, the length of the longest prefix that also ends it
    let mut back = vec![0usize; needle.len()];
    let mut matched = 0;
    for index in 1..needle.len() {
        while matched > 0 && at(index) != at(matched) {
            matched = back.get(matched - 1).copied().unwrap_or(0);
        }
        if at(index) == at(matched) {
            matched += 1;
        }
        if let Some(slot) = back.get_mut(index) {
            *slot = matched;
        }
    }
    let mut matched = 0;
    let mut found = false;
    let end = scan::<W>(guest, haystack, u64::MAX, |_, unit| {
        if unit == 0 {
            return true;
        }
        while matched > 0 && unit != at(matched) {
            matched = back.get(matched - 1).copied().unwrap_or(0);
        }
        if unit == at(matched) {
            matched += 1;
        }
        found = matched == needle.len();
        found
    })?;
    Ok(Value::Int(match end {
        Some(end) if found => character::<W>(haystack, end + 1 - size),
        _ => 0,
    }))
}

/// Compares up to `limit` characters and returns the difference of the first pair that differs. Folding lowercases
/// the ASCII letters only, which is all the "C" locale does.
fn compare<const W: usize>(
    guest: &mut dyn Guest,
    a: u64,
    b: u64,
    limit: u64,
    fold: bool,
) -> Result<i32, Stop> {
    let (mut left, mut right) = (Cursor::new(a), Cursor::new(b));
    let lower = |unit: u16| {
        if fold && (0x41..=0x5A).contains(&unit) {
            unit + 32
        } else {
            unit
        }
    };
    for _ in 0..limit {
        let p = lower(left.unit::<W>(guest)?);
        let q = lower(right.unit::<W>(guest)?);
        if p != q {
            return Ok(i32::from(p) - i32::from(q));
        }
        if p == 0 {
            break;
        }
    }
    Ok(0)
}

pub(super) fn strcmp<const W: usize>(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (a, b) = (word(guest, 0)?, word(guest, 1)?);
    Ok(int(compare::<W>(guest, a, b, u64::MAX, false)?.signum()))
}

/// The difference of two characters, or only its sign.
fn ordered(difference: i32, sign: bool) -> Value {
    int(if sign {
        difference.signum()
    } else {
        difference
    })
}

/// `wcsncmp` returns the difference. `strncmp` returns the sign, except in the x86 runtimes before Visual Studio
/// 2013.
pub(super) fn strncmp<const W: usize>(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    let (a, b, most) = (word(guest, 0)?, word(guest, 1)?, word(guest, 2)?);
    let newer = matches!(crt, Crt::Msvcr120 | Crt::Universal);
    let older = guest.pointer_size() == 4 && !newer;
    let difference = compare::<W>(guest, a, b, most, false)?;
    Ok(ordered(difference, W == 1 && !older))
}

/// The difference, except in `_stricmp` of the x86 `msvcrt.dll`, which gives the sign.
pub(super) fn stricmp<const W: usize>(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    let (a, b) = (word(guest, 0)?, word(guest, 1)?);
    let sign = W == 1 && guest.pointer_size() == 4 && crt == Crt::Msvcrt;
    let difference = compare::<W>(guest, a, b, u64::MAX, true)?;
    Ok(ordered(difference, sign))
}

/// The difference, except in `_strnicmp` of x86, which gives the sign.
pub(super) fn strnicmp<const W: usize>(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (a, b, most) = (word(guest, 0)?, word(guest, 1)?, word(guest, 2)?);
    let sign = W == 1 && guest.pointer_size() == 4;
    let difference = compare::<W>(guest, a, b, most, true)?;
    Ok(ordered(difference, sign))
}

/// The position of the first character that is in the set, or not in it, or of the NUL.
fn first<const W: usize>(guest: &mut dyn Guest, inside: bool) -> Result<(u64, u64, bool), Stop> {
    let (at, set) = (word(guest, 0)?, word(guest, 1)?);
    let mut members = vec![false; 0x1_0000];
    scan::<W>(guest, set, u64::MAX, |_, unit| {
        if let Some(member) = members.get_mut(usize::from(unit)) {
            *member = unit != 0;
        }
        unit == 0
    })?;
    let mut member = false;
    let index = scan::<W>(guest, at, u64::MAX, |_, unit| {
        member = members.get(usize::from(unit)) == Some(&true);
        unit == 0 || member == inside
    })?;
    Ok((at, index.unwrap_or(0), member))
}

pub(super) fn strspn<const W: usize>(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    Ok(Value::Int(first::<W>(guest, false)?.1))
}

pub(super) fn strcspn<const W: usize>(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    Ok(Value::Int(first::<W>(guest, true)?.1))
}

pub(super) fn strpbrk<const W: usize>(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (at, index, member) = first::<W>(guest, true)?;
    Ok(Value::Int(if member {
        character::<W>(at, index)
    } else {
        0
    }))
}

/// Changes the case of the ASCII letters among `count` characters. Only those letters are written, so a text that needs
/// no change can be in memory that the program can't write.
pub(super) fn change_case<const W: usize>(
    guest: &mut dyn Guest,
    at: u64,
    count: u64,
    upper: bool,
) -> Result<(), Stop> {
    let total = bytes::<W>(count)?.min(MAX_STRING);
    let mut block = [0; BLOCK];
    let mut done = 0;
    while done < total {
        let part = block
            .get_mut(..(total - done).min(BLOCK as u64) as usize)
            .unwrap_or_default();
        let from = offset(at, done)?;
        guest.read(from, part)?;
        // The characters that changed and follow each other are written together
        let mut changed = None;
        for index in 0..=part.len() / W {
            let changes = part
                .get_mut(index * W..(index + 1) * W)
                .is_some_and(|unit| change_unit(unit, upper));
            match (changed, changes) {
                (None, true) => changed = Some(index * W),
                (Some(start), false) => {
                    let run = part.get(start..index * W).unwrap_or_default();
                    guest.write(offset(from, start as u64)?, run)?;
                    changed = None;
                }
                _ => {}
            }
        }
        done += part.len() as u64;
    }
    Ok(())
}

/// Changes the case of one character and says whether it was another one.
fn change_unit(unit: &mut [u8], upper: bool) -> bool {
    let [low, high @ ..] = unit else {
        return false;
    };
    let before = *low;
    if high.iter().all(|&byte| byte == 0) {
        if upper {
            low.make_ascii_uppercase();
        } else {
            low.make_ascii_lowercase();
        }
    }
    *low != before
}

fn whole<const W: usize>(guest: &mut dyn Guest, upper: bool) -> Result<Value, Stop> {
    let at = word(guest, 0)?;
    let count = length::<W>(guest, at, u64::MAX)?;
    change_case::<W>(guest, at, count, upper)?;
    Ok(Value::Int(at))
}

pub(super) fn strlwr<const W: usize>(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    whole::<W>(guest, false)
}

pub(super) fn strupr<const W: usize>(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    whole::<W>(guest, true)
}
