//! `strtok`, `wcstok` and their bounds checked forms. A call cuts the next token out of a string by writing a NUL over
//! the separator that ends it, and keeps the place of the rest for the call that passes no string.
//!
//! The older forms keep that place for the thread, here in the bytes of the harness, which a snapshot covers. The
//! others keep it where the program says.

use super::memory::{offset, put, scan, word};
use super::secure::{EINVAL, reject};
use super::{Crt, Guest, Stop, Value};

/// Where the place of `strtok` is in the bytes of the harness, and that of `wcstok` after it. The first 40 are for
/// `rand`, `errno` and the slots of `win32`.
const PLACES: u64 = 40;

/// The address of the pointer that `strtok` or `wcstok` keeps for the thread.
fn kept<const W: usize>(guest: &dyn Guest) -> Result<u64, Stop> {
    offset(guest.seed(), PLACES + 8 * (W as u64 - 1))
}

fn read_pointer(guest: &mut dyn Guest, at: u64) -> Result<u64, Stop> {
    let mut raw = [0; 8];
    let size = guest.pointer_size().clamp(4, 8);
    guest.read(at, raw.get_mut(..size).unwrap_or_default())?;
    Ok(u64::from_le_bytes(raw))
}

fn write_pointer(guest: &mut dyn Guest, at: u64, value: u64) -> Result<(), Stop> {
    let size = guest.pointer_size().clamp(4, 8);
    guest.write(at, value.to_le_bytes().get(..size).unwrap_or_default())
}

/// The token that starts at `from` or after it, ended with a NUL, and 0 when there is none. `context` gets the place
/// where the next call goes on.
fn cut<const W: usize>(
    guest: &mut dyn Guest,
    from: u64,
    separators: u64,
    context: u64,
) -> Result<u64, Stop> {
    let mut separates = vec![false; 0x1_0000];
    scan::<W>(guest, separators, u64::MAX, |_, unit| {
        if let Some(separator) = separates.get_mut(usize::from(unit)) {
            *separator = unit != 0;
        }
        unit == 0
    })?;
    let separates = |unit: u16| separates.get(usize::from(unit)) == Some(&true);
    let skipped = scan::<W>(guest, from, u64::MAX, |_, unit| !separates(unit))?;
    let start = offset(from, skipped.unwrap_or(0).saturating_mul(W as u64))?;
    let mut found = false;
    let length = scan::<W>(guest, start, u64::MAX, |_, unit| {
        found = separates(unit);
        found || unit == 0
    })?;
    let length = length.unwrap_or(0);
    let mut rest = offset(start, length.saturating_mul(W as u64))?;
    if found {
        put::<W>(guest, rest, 0, 0)?;
        rest = offset(rest, W as u64)?;
    }
    write_pointer(guest, context, rest)?;
    Ok(if length == 0 { 0 } else { start })
}

/// The string to cut, which is the rest of the one before when the call passes none. Without any the CRT reads at
/// address 0, and the call fails here as it would there.
fn resume(guest: &mut dyn Guest, text: u64, context: u64) -> Result<u64, Stop> {
    if text != 0 {
        return Ok(text);
    }
    match read_pointer(guest, context)? {
        0 => Err(Stop::Refused(
            "a NULL string continues a string, and there is none yet".into(),
        )),
        rest => Ok(rest),
    }
}

/// `strtok`, and the `wcstok` of the runtimes before the universal CRT, which take no context.
fn for_thread<const W: usize>(guest: &mut dyn Guest) -> Result<Value, Stop> {
    let (text, separators) = (word(guest, 0)?, word(guest, 1)?);
    let context = kept::<W>(guest)?;
    let text = resume(guest, text, context)?;
    Ok(Value::Int(cut::<W>(guest, text, separators, context)?))
}

/// The forms with a context, with the pointers that they need.
fn with_context<const W: usize>(guest: &mut dyn Guest) -> Result<Value, Stop> {
    let (text, separators) = (word(guest, 0)?, word(guest, 1)?);
    let context = word(guest, 2)?;
    let text = resume(guest, text, context)?;
    Ok(Value::Int(cut::<W>(guest, text, separators, context)?))
}

pub(super) fn strtok(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    for_thread::<1>(guest)
}

/// The `wcstok` of the universal CRT is the one of C99, with a context. When that is NULL, as in the form of C++ with
/// two arguments, it keeps the place for the thread.
pub(super) fn wcstok(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    if crt == Crt::Universal && word(guest, 2)? != 0 {
        with_context::<2>(guest)
    } else {
        for_thread::<2>(guest)
    }
}

/// `strtok_s` and `wcstok_s`, which report a NULL pointer that they need.
pub(super) fn strtok_s<const W: usize>(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    let (text, separators) = (word(guest, 0)?, word(guest, 1)?);
    let context = word(guest, 2)?;
    if context == 0 || separators == 0 || text == 0 && read_pointer(guest, context)? == 0 {
        let name = if W == 1 { "strtok_s" } else { "wcstok_s" };
        return reject(guest, crt, EINVAL, 0, || {
            format!("{name}, a pointer that it needs is NULL")
        });
    }
    with_context::<W>(guest)
}
