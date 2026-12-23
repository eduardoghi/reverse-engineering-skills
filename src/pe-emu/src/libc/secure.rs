//! The bounds checked functions, the ones ending in `_s`, and the conversions of an integer to text.
//!
//! An invalid argument calls a handler that ends the program, so here the function stops and says why. `msvcrt.dll`
//! only returns the error.

use super::memory::{bytes, copy, fill, length, narrow, offset, put, word};
use super::string::change_case;
use super::{Crt, Guest, Stop, Value, int, set_errno};

pub(super) const EINVAL: u32 = 22;
pub(super) const ERANGE: u32 = 34;
/// What a copy that was asked to truncate returns when it did.
const STRUNCATE: i32 = 80;

/// What a function does when an argument is wrong. It sets `errno` and then returns `result` or ends the program.
pub(super) fn reject(
    guest: &mut dyn Guest,
    crt: Crt,
    code: u32,
    result: i32,
    why: impl FnOnce() -> String,
) -> Result<Value, Stop> {
    set_errno(guest, code)?;
    if crt == Crt::Msvcrt {
        Ok(int(result))
    } else {
        Err(Stop::Refused(why()))
    }
}

/// The name of a function, for characters of `W` bytes.
const fn named<const W: usize>(narrow: &'static str, wide: &'static str) -> &'static str {
    if W == 1 { narrow } else { wide }
}

/// A destination of `size` characters of `W` bytes, in a function called `name`.
struct Destination<const W: usize> {
    at: u64,
    size: u64,
    name: &'static str,
    crt: Crt,
}

impl<const W: usize> Destination<W> {
    fn fail(&self, guest: &mut dyn Guest, code: u32, why: &str) -> Result<Value, Stop> {
        let name = self.name;
        reject(guest, self.crt, code, code as i32, || {
            format!("{name}, {why}")
        })
    }

    /// NULL or no room at all, which leaves nothing to write to.
    fn missing(&self) -> bool {
        self.at == 0 || self.size == 0
    }

    fn clear(&self, guest: &mut dyn Guest) -> Result<(), Stop> {
        put::<W>(guest, self.at, 0, 0)
    }

    /// An error that leaves an empty string.
    fn refuse(&self, guest: &mut dyn Guest, code: u32, why: &str) -> Result<Value, Stop> {
        self.clear(guest)?;
        self.fail(guest, code, why)
    }

    fn too_few(&self, guest: &mut dyn Guest) -> Result<Value, Stop> {
        let size = self.size.saturating_mul(W as u64);
        let why = format!(
            "the {size} bytes at {:#x} are too few for the text",
            self.at
        );
        self.refuse(guest, ERANGE, &why)
    }

    /// Writes `count` characters of `from` at position `position`, and the NUL after them.
    fn append(
        &self,
        guest: &mut dyn Guest,
        position: u64,
        from: u64,
        count: u64,
    ) -> Result<(), Stop> {
        let end = offset(self.at, bytes::<W>(position)?)?;
        copy(guest, end, from, bytes::<W>(count)?)?;
        put::<W>(guest, end, count, 0)
    }

    /// Characters up to the NUL already there, when there is one within the size.
    fn used(&self, guest: &mut dyn Guest) -> Result<Option<u64>, Stop> {
        Ok(Some(length::<W>(guest, self.at, self.size)?).filter(|&used| used < self.size))
    }

    /// Copies at most `most` characters of `from` after the first `position` ones. `truncate` cuts what doesn't fit
    /// instead of failing.
    fn extend(
        &self,
        guest: &mut dyn Guest,
        position: u64,
        from: u64,
        most: u64,
        truncate: bool,
    ) -> Result<Value, Stop> {
        let room = self.size - position;
        let count = length::<W>(guest, from, most.min(room))?;
        if count < room {
            self.append(guest, position, from, count)?;
            return Ok(int(0));
        }
        if truncate {
            self.append(guest, position, from, room - 1)?;
            return Ok(int(STRUNCATE));
        }
        // What was copied before the function noticed stays after the first character
        let end = offset(self.at, bytes::<W>(position)?)?;
        copy(guest, end, from, bytes::<W>(room)?)?;
        self.too_few(guest)
    }
}

/// `_TRUNCATE`, the largest `size_t`.
fn truncating(guest: &dyn Guest, count: u64) -> bool {
    count
        == if guest.pointer_size() == 4 {
            u64::from(u32::MAX)
        } else {
            u64::MAX
        }
}

fn destination<const W: usize>(
    guest: &mut dyn Guest,
    crt: Crt,
    name: &'static str,
) -> Result<Destination<W>, Stop> {
    Ok(Destination {
        at: word(guest, 0)?,
        size: word(guest, 1)?,
        name,
        crt,
    })
}

const MISSING: &str = "the destination is NULL or its size is 0";
const NO_SOURCE: &str = "the source is NULL";
const NO_END: &str = "the destination has no NUL within its size";

pub(super) fn strcpy_s<const W: usize>(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    let to = destination::<W>(guest, crt, named::<W>("strcpy_s", "wcscpy_s"))?;
    let from = word(guest, 2)?;
    if to.missing() {
        return to.fail(guest, EINVAL, MISSING);
    }
    if from == 0 {
        return to.refuse(guest, EINVAL, NO_SOURCE);
    }
    to.extend(guest, 0, from, to.size, false)
}

pub(super) fn strcat_s<const W: usize>(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    let to = destination::<W>(guest, crt, named::<W>("strcat_s", "wcscat_s"))?;
    let from = word(guest, 2)?;
    if to.missing() {
        return to.fail(guest, EINVAL, MISSING);
    }
    if from == 0 {
        return to.refuse(guest, EINVAL, NO_SOURCE);
    }
    match to.used(guest)? {
        Some(used) => to.extend(guest, used, from, to.size, false),
        None => to.refuse(guest, EINVAL, NO_END),
    }
}

pub(super) fn strncpy_s<const W: usize>(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    let to = destination::<W>(guest, crt, named::<W>("strncpy_s", "wcsncpy_s"))?;
    let (from, count) = (word(guest, 2)?, word(guest, 3)?);
    if count == 0 && to.at == 0 && to.size == 0 {
        return Ok(int(0));
    }
    if to.missing() {
        return to.fail(guest, EINVAL, MISSING);
    }
    if count == 0 {
        to.clear(guest)?;
        return Ok(int(0));
    }
    if from == 0 {
        return to.refuse(guest, EINVAL, NO_SOURCE);
    }
    let truncate = truncating(guest, count);
    to.extend(guest, 0, from, count, truncate)
}

pub(super) fn strncat_s<const W: usize>(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    let to = destination::<W>(guest, crt, named::<W>("strncat_s", "wcsncat_s"))?;
    let (from, count) = (word(guest, 2)?, word(guest, 3)?);
    if count == 0 && to.at == 0 && to.size == 0 {
        return Ok(int(0));
    }
    if to.missing() {
        return to.fail(guest, EINVAL, MISSING);
    }
    if from == 0 && count != 0 {
        return to.refuse(guest, EINVAL, NO_SOURCE);
    }
    let Some(used) = to.used(guest)? else {
        return to.refuse(guest, EINVAL, NO_END);
    };
    if count == 0 {
        return Ok(int(0));
    }
    let truncate = truncating(guest, count);
    to.extend(guest, used, from, count, truncate)
}

/// `memcpy_s` and `memmove_s`. Only the first one clears the destination when it fails.
fn move_s(guest: &mut dyn Guest, crt: Crt, name: &'static str, clear: bool) -> Result<Value, Stop> {
    let to = destination::<1>(guest, crt, name)?;
    let (from, count) = (word(guest, 2)?, word(guest, 3)?);
    if count == 0 {
        return Ok(int(0));
    }
    if to.at == 0 {
        return to.fail(guest, EINVAL, "the destination is NULL");
    }
    if from == 0 || to.size < count {
        if clear {
            fill(guest, to.at, 0, to.size)?;
        }
        return if from == 0 {
            to.fail(guest, EINVAL, NO_SOURCE)
        } else {
            let why = format!(
                "the {} bytes at {:#x} are too few for {count}",
                to.size, to.at
            );
            to.fail(guest, ERANGE, &why)
        };
    }
    copy(guest, to.at, from, count)?;
    Ok(int(0))
}

pub(super) fn memcpy_s(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    move_s(guest, crt, "memcpy_s", true)
}

pub(super) fn memmove_s(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    move_s(guest, crt, "memmove_s", false)
}

fn case_s<const W: usize>(
    guest: &mut dyn Guest,
    crt: Crt,
    name: &'static str,
    upper: bool,
) -> Result<Value, Stop> {
    let text = destination::<W>(guest, crt, name)?;
    // A size of 0 still has its first character cleared by `msvcrt.dll`
    if text.at == 0 {
        return text.fail(guest, EINVAL, MISSING);
    }
    let Some(used) = text.used(guest)? else {
        return text.refuse(guest, EINVAL, NO_END);
    };
    change_case::<W>(guest, text.at, used, upper)?;
    Ok(int(0))
}

pub(super) fn strlwr_s<const W: usize>(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    case_s::<W>(guest, crt, named::<W>("_strlwr_s", "_wcslwr_s"), false)
}

pub(super) fn strupr_s<const W: usize>(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    case_s::<W>(guest, crt, named::<W>("_strupr_s", "_wcsupr_s"), true)
}

/// The sign and the digits of a 32 bit number. Only a signed one in base 10 has a sign.
fn digits(value: i32, radix: u32, signed: bool) -> (bool, Vec<u8>) {
    let negative = signed && radix == 10 && value < 0;
    let mut rest = if negative {
        value.unsigned_abs()
    } else {
        value as u32
    };
    let mut digits = Vec::new();
    loop {
        digits.push(char::from_digit(rest % radix, radix).map_or(b'0', |digit| digit as u8));
        rest /= radix;
        if rest == 0 {
            break;
        }
    }
    digits.reverse();
    (negative, digits)
}

fn write_text<const W: usize>(guest: &mut dyn Guest, at: u64, text: &[u8]) -> Result<(), Stop> {
    for (index, &byte) in text.iter().enumerate() {
        put::<W>(guest, at, index as u64, byte.into())?;
    }
    Ok(())
}

fn radix_of(guest: &mut dyn Guest, index: usize) -> Result<Option<u32>, Stop> {
    Ok(u32::try_from(narrow(guest, index)?)
        .ok()
        .filter(|radix| (2..=36).contains(radix)))
}

/// `_itoa(value, buffer, radix)` and its like.
pub(super) fn itoa<const W: usize, const SIGNED: bool>(
    guest: &mut dyn Guest,
    crt: Crt,
) -> Result<Value, Stop> {
    let (value, buffer) = (narrow(guest, 0)?, word(guest, 1)?);
    let Some(radix) = radix_of(guest, 2)? else {
        set_errno(guest, EINVAL)?;
        if crt != Crt::Msvcrt {
            return Err(Stop::Refused("_itoa, the radix is not 2 to 36".into()));
        }
        put::<W>(guest, buffer, 0, 0)?;
        return Ok(Value::Int(buffer));
    };
    let (negative, digits) = digits(value, radix, SIGNED);
    let mut text = if negative { vec![b'-'] } else { Vec::new() };
    text.extend(digits);
    text.push(0);
    write_text::<W>(guest, buffer, &text)?;
    Ok(Value::Int(buffer))
}

/// `_itoa_s(value, buffer, size, radix)` and its like.
pub(super) fn itoa_s<const W: usize, const SIGNED: bool>(
    guest: &mut dyn Guest,
    crt: Crt,
) -> Result<Value, Stop> {
    let value = narrow(guest, 0)?;
    let to = Destination::<W> {
        at: word(guest, 1)?,
        size: word(guest, 2)?,
        name: named::<W>("_itoa_s", "_itow_s"),
        crt,
    };
    if to.missing() {
        return to.fail(guest, EINVAL, MISSING);
    }
    // `msvcrt.dll` finds a buffer of one character too small before it looks at the radix
    if crt == Crt::Msvcrt && to.size == 1 {
        return to.too_few(guest);
    }
    let Some(radix) = radix_of(guest, 3)? else {
        return to.refuse(guest, EINVAL, "the radix is not 2 to 36");
    };
    let (negative, digits) = digits(value, radix, SIGNED);
    let sign = u64::from(negative);
    let needed = sign + digits.len() as u64;
    if needed < to.size {
        let mut text = if negative { vec![b'-'] } else { Vec::new() };
        text.extend(&digits);
        text.push(0);
        write_text::<W>(guest, to.at, &text)?;
        return Ok(int(0));
    }
    // The CRT writes the digits from the last one and notices that they don't fit only at the end of the buffer
    if to.size > sign + 1 {
        let mut text = if negative { vec![b'-'] } else { Vec::new() };
        text.extend(digits.iter().rev());
        text.truncate(to.size as usize);
        write_text::<W>(guest, to.at, &text)?;
    }
    to.too_few(guest)
}
