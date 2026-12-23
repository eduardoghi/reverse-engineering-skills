//! The classes of wide characters in the "C" locale, which the CRT takes from the Unicode tables.
//!
//! Spaces and digits are known for every character, and letters up to U+00FF. The case functions change ASCII only.

use super::memory::narrow;
use super::{Crt, Guest, Stop, Value, int};

/// The zero of each run of digits that `atoi` and the `strtol` family take from wide text.
const NUMBER_ZEROS: [u16; 17] = [
    0x0660, 0x06F0, 0x0966, 0x09E6, 0x0A66, 0x0AE6, 0x0B66, 0x0C66, 0x0CE6, 0x0D66, 0x0E50, 0x0ED0,
    0x0F20, 0x1040, 0x17E0, 0x1810, 0xFF10,
];

/// The zero of each run of digits of `iswdigit`, which has more of them.
const CLASS_ZEROS: [u16; 31] = [
    0x0030, 0x0660, 0x06F0, 0x07C0, 0x0966, 0x09E6, 0x0A66, 0x0AE6, 0x0B66, 0x0BE6, 0x0C66, 0x0CE6,
    0x0D66, 0x0E50, 0x0ED0, 0x0F20, 0x1040, 0x1090, 0x17E0, 0x1810, 0x1946, 0x19D0, 0x1B50, 0x1BB0,
    0x1C40, 0x1C50, 0xA620, 0xA8D0, 0xA900, 0xAA50, 0xFF10,
];

/// What `iswspace` accepts, which is also what the conversions skip in wide text.
pub(super) fn is_space(unit: u16, crt: Crt) -> bool {
    matches!(
        unit,
        0x09..=0x0D
            | 0x20
            | 0xA0
            | 0x1680
            | 0x180E
            | 0x2000..=0x200A
            | 0x2028
            | 0x2029
            | 0x202F
            | 0x205F
            | 0x3000
    ) || unit == 0x85 && crt == Crt::Universal
}

fn in_runs(unit: u16, zeros: &[u16]) -> Option<u8> {
    zeros
        .iter()
        .find_map(|&zero| unit.checked_sub(zero).filter(|&value| value < 10))
        .map(|value| value as u8)
}

/// The value of a digit of wide text, as the conversions read it.
pub(super) fn digit_value(unit: u16) -> Option<u8> {
    match unit {
        0x30..=0x39 => Some((unit - 0x30) as u8),
        _ => in_runs(unit, &NUMBER_ZEROS),
    }
}

/// The superscript digits count as digits everywhere but in `msvcr120.dll`.
fn is_digit(unit: u16, crt: Crt) -> bool {
    matches!(unit, 0xB2 | 0xB3 | 0xB9) && crt != Crt::Msvcr120
        || in_runs(unit, &CLASS_ZEROS).is_some()
}

/// 1 for an upper case letter, 2 for a lower case one and 0 for anything else.
fn letter(unit: u16, crt: Crt) -> Result<i32, Stop> {
    Ok(match unit {
        0x41..=0x5A | 0xC0..=0xD6 | 0xD8..=0xDE => 1,
        0x61..=0x7A | 0xDF..=0xF6 | 0xF8..=0xFF => 2,
        0xAA | 0xB5 | 0xBA if crt == Crt::Universal => 2,
        0x100..=0xFFFE => {
            return Err(Stop::Refused(format!(
                "the class of U+{unit:04X} is only known up to U+00FF"
            )));
        }
        _ => 0,
    })
}

/// The `wint_t` argument of the functions of `wctype.h`.
fn character(guest: &mut dyn Guest) -> Result<u16, Stop> {
    Ok(narrow(guest, 0)? as u16)
}

pub(super) fn iswspace(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    let unit = character(guest)?;
    Ok(int(if is_space(unit, crt) { 0x08 } else { 0 }))
}

pub(super) fn iswdigit(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    let unit = character(guest)?;
    Ok(int(if is_digit(unit, crt) { 0x04 } else { 0 }))
}

/// A letter gives the bit of its case and the bit that says it is a letter.
fn alphabetic(unit: u16, crt: Crt) -> Result<i32, Stop> {
    Ok(match letter(unit, crt)? {
        0 => 0,
        case => 0x100 | case,
    })
}

pub(super) fn iswalpha(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    let unit = character(guest)?;
    Ok(int(alphabetic(unit, crt)?))
}

pub(super) fn iswalnum(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    let unit = character(guest)?;
    Ok(int(if is_digit(unit, crt) {
        0x04
    } else {
        alphabetic(unit, crt)?
    }))
}

pub(super) fn iswupper(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    let unit = character(guest)?;
    Ok(int(letter(unit, crt)? & 1))
}

pub(super) fn iswlower(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    let unit = character(guest)?;
    Ok(int(letter(unit, crt)? & 2))
}

pub(super) fn towlower(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let unit = character(guest)?;
    Ok(int(i32::from(match unit {
        0x41..=0x5A => unit + 32,
        _ => unit,
    })))
}

pub(super) fn towupper(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let unit = character(guest)?;
    Ok(int(i32::from(match unit {
        0x61..=0x7A => unit - 32,
        _ => unit,
    })))
}
