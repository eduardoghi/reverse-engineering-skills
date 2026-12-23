//! Characters, numbers read from text, `abs` and `rand`.

use super::memory::{Cursor, narrow, offset, word};
use super::secure::{EINVAL, ERANGE, reject};
use super::{Crt, Guest, Stop, Value, classes, float, int, set_errno};

/// Significant digits that decide a correctly rounded double, with room to spare. Later digits only tell that
/// something is left.
const MAX_DIGITS: usize = 800;
/// Significant digits that the old CRT reads. It drops the rest without rounding.
const OLD_DIGITS: usize = 24;
const MAX_EXPONENT: i64 = 100_000;

fn is_space(byte: u8) -> bool {
    matches!(byte, b'\t'..=b'\r' | b' ')
}

/// The `int` argument of the functions of `ctype.h`.
fn character(guest: &mut dyn Guest) -> Result<i32, Stop> {
    narrow(guest, 0)
}

fn ascii(value: i32) -> u8 {
    u8::try_from(value).unwrap_or(0)
}

pub(super) fn tolower(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let c = character(guest)?;
    Ok(int(if ascii(c).is_ascii_uppercase() {
        c + 32
    } else {
        c
    }))
}

pub(super) fn toupper(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let c = character(guest)?;
    Ok(int(if ascii(c).is_ascii_lowercase() {
        c - 32
    } else {
        c
    }))
}

pub(super) fn shift_up(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    Ok(int(character(guest)?.wrapping_sub(32)))
}

pub(super) fn shift_down(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    Ok(int(character(guest)?.wrapping_add(32)))
}

/// The tests of `ctype.h` return the bit of the class that the CRT keeps in its table.
fn class(guest: &mut dyn Guest, mask: i32) -> Result<Value, Stop> {
    let byte = ascii(character(guest)?);
    let bits = match byte {
        b'A'..=b'Z' => 0x01,
        b'a'..=b'z' => 0x02,
        b'0'..=b'9' => 0x04,
        b'\t'..=b'\r' | b' ' => 0x08,
        _ => 0,
    };
    Ok(int(bits & mask))
}

pub(super) fn isupper(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    class(guest, 0x01)
}

pub(super) fn islower(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    class(guest, 0x02)
}

pub(super) fn isalpha(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    class(guest, 0x03)
}

pub(super) fn isdigit(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    class(guest, 0x04)
}

pub(super) fn isalnum(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    class(guest, 0x07)
}

pub(super) fn isspace(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    class(guest, 0x08)
}

pub(super) fn abs(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    Ok(int(narrow(guest, 0)?.wrapping_abs()))
}

pub(super) fn rand(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let at = guest.seed();
    let mut raw = [0; 4];
    guest.read(at, &mut raw)?;
    let seed = u32::from_le_bytes(raw)
        .wrapping_mul(214_013)
        .wrapping_add(2_531_011);
    guest.write(at, &seed.to_le_bytes())?;
    Ok(Value::Int(u64::from(seed >> 16 & 0x7FFF)))
}

pub(super) fn srand(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let seed = guest.int(0)? as u32;
    let at = guest.seed();
    guest.write(at, &seed.to_le_bytes())?;
    Ok(Value::Int(0))
}

/// Text of characters of `W` bytes to read a number from. A wide one gives the ASCII that the conversions know, and
/// a byte that matches nothing for the rest.
struct Reader<const W: usize> {
    text: Cursor,
    ahead: Option<u16>,
    /// Characters taken so far, which is where a number can end.
    taken: u64,
    /// Whether the digits of other scripts count, in wide text.
    all_digits: bool,
}

impl<const W: usize> Reader<W> {
    fn new(at: u64, all_digits: bool) -> Reader<W> {
        Reader {
            text: Cursor::new(at),
            ahead: None,
            taken: 0,
            all_digits,
        }
    }

    fn unit(&mut self, guest: &mut dyn Guest) -> Result<u16, Stop> {
        let unit = match self.ahead {
            Some(unit) => unit,
            None => self.text.unit::<W>(guest)?,
        };
        self.ahead = Some(unit);
        Ok(unit)
    }

    fn peek(&mut self, guest: &mut dyn Guest) -> Result<u8, Stop> {
        let unit = self.unit(guest)?;
        Ok(match u8::try_from(unit) {
            Ok(byte) if W == 1 || byte.is_ascii() => byte,
            _ => classes::digit_value(unit)
                .filter(|_| self.all_digits)
                .map_or(0xFF, |digit| b'0' + digit),
        })
    }

    fn take(&mut self, guest: &mut dyn Guest) -> Result<u8, Stop> {
        let byte = self.peek(guest)?;
        self.ahead = None;
        self.taken += 1;
        Ok(byte)
    }

    /// Takes the lowercase word when the text goes on with it in any case.
    fn follows(&mut self, guest: &mut dyn Guest, word: &[u8]) -> Result<bool, Stop> {
        for &letter in word {
            if self.peek(guest)?.to_ascii_lowercase() != letter {
                return Ok(false);
            }
            self.take(guest)?;
        }
        Ok(true)
    }

    /// Spaces and a sign, which every conversion skips first. Returns whether the sign was a minus.
    fn start(&mut self, guest: &mut dyn Guest, crt: Crt) -> Result<bool, Stop> {
        loop {
            let unit = self.unit(guest)?;
            let space = if W == 1 {
                u8::try_from(unit).is_ok_and(is_space)
            } else {
                classes::is_space(unit, crt)
            };
            if !space {
                break;
            }
            self.take(guest)?;
        }
        let sign = self.peek(guest)?;
        if sign == b'+' || sign == b'-' {
            self.take(guest)?;
        }
        Ok(sign == b'-')
    }
}

/// `atoi`, `atol` and their wide forms. `msvcrt.dll` lets a number that is too large wrap around. The other runtimes
/// stop at the limits of `int`.
pub(super) fn atoi<const W: usize>(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    let mut text = Reader::<W>::new(word(guest, 0)?, true);
    let negative = text.start(guest, crt)?;
    let mut wrapped = 0i32;
    let mut clamped = 0i64;
    loop {
        let byte = text.take(guest)?;
        if !byte.is_ascii_digit() {
            break;
        }
        let digit = byte - b'0';
        wrapped = wrapped.wrapping_mul(10).wrapping_add(i32::from(digit));
        clamped = (clamped * 10 + i64::from(digit)).min(1 << 32);
    }
    let signed = if negative { -clamped } else { clamped };
    Ok(int(match crt {
        Crt::Msvcrt if negative => wrapped.wrapping_neg(),
        Crt::Msvcrt => wrapped,
        _ => {
            let value = signed.clamp(i32::MIN.into(), i32::MAX.into());
            if value != signed {
                set_errno(guest, ERANGE)?;
            }
            value as i32
        }
    }))
}

/// Where `strtol` and the like write how far they read.
fn set_end(guest: &mut dyn Guest, slot: u64, end: u64) -> Result<(), Stop> {
    if slot == 0 {
        return Ok(());
    }
    let size = guest.pointer_size().clamp(4, 8);
    guest.write(slot, end.to_le_bytes().get(..size).unwrap_or_default())
}

/// `strtol`, `strtoul` and their wide forms, whose `long` is 32 bits.
pub(super) fn strtol<const W: usize, const SIGNED: bool>(
    guest: &mut dyn Guest,
    crt: Crt,
) -> Result<Value, Stop> {
    let (at, slot, base) = (word(guest, 0)?, word(guest, 1)?, narrow(guest, 2)?);
    if at == 0 || base != 0 && !(2..=36).contains(&base) {
        set_end(guest, slot, at)?;
        return reject(guest, crt, EINVAL, 0, || {
            format!("strtol, the text is NULL or the base {base} is not 0 or 2 to 36")
        });
    }
    let mut text = Reader::<W>::new(at, true);
    let negative = text.start(guest, crt)?;
    let mut base = base as u32;
    let mut any = false;
    if (base == 0 || base == 16) && text.peek(guest)? == b'0' {
        text.take(guest)?;
        if text.peek(guest)?.eq_ignore_ascii_case(&b'x') {
            text.take(guest)?;
            base = 16;
        } else {
            any = true;
            if base == 0 {
                base = 8;
            }
        }
    }
    if base == 0 {
        base = 10;
    }
    let mut magnitude = 0u64;
    while let Some(digit) = char::from(text.peek(guest)?).to_digit(base) {
        text.take(guest)?;
        any = true;
        magnitude = (magnitude * u64::from(base) + u64::from(digit)).min(1 << 32);
    }
    let end = if any {
        offset(at, text.taken * W as u64)?
    } else {
        at
    };
    set_end(guest, slot, end)?;

    let limit = match (SIGNED, negative) {
        (false, _) => u64::from(u32::MAX),
        (true, false) => i32::MAX as u64,
        (true, true) => 1 << 31,
    };
    let overflow = magnitude > limit;
    if overflow {
        set_errno(guest, ERANGE)?;
        magnitude = limit;
    }
    // The universal CRT keeps the largest unsigned value of an overflow, whatever the sign
    let negate = negative && !(overflow && !SIGNED && crt == Crt::Universal);
    let value = magnitude as u32;
    Ok(int(if negate { value.wrapping_neg() } else { value } as i32))
}

/// A `double` read from text.
struct Parsed {
    value: f64,
    /// Characters up to the end of the number, 0 when there is none.
    end: u64,
    /// Too large or too small for a `double`.
    range: bool,
}

/// The grammar of `atof` and `strtod`. The universal CRT also takes `inf`, `nan` and hexadecimal.
fn parse<const W: usize>(guest: &mut dyn Guest, crt: Crt, at: u64) -> Result<Parsed, Stop> {
    let universal = crt == Crt::Universal;
    let mut text = Reader::<W>::new(at, universal);
    let negative = text.start(guest, crt)?;
    let mut parsed = match text.peek(guest)?.to_ascii_lowercase() {
        b'i' if universal => infinity(guest, &mut text)?,
        b'n' if universal => return nan(guest, &mut text, negative),
        // Only the ASCII zero starts a hexadecimal number here
        b'0' if universal && text.unit(guest)? == u16::from(b'0') => {
            text.take(guest)?;
            if text.peek(guest)?.eq_ignore_ascii_case(&b'x') {
                let zero = text.taken;
                text.take(guest)?;
                hexadecimal(guest, &mut text, zero)?
            } else {
                decimal(guest, &mut text, crt, true)?
            }
        }
        _ => decimal(guest, &mut text, crt, false)?,
    };
    // Without a digit there is no number, and the sign doesn't count
    if negative && parsed.end != 0 {
        parsed.value = -parsed.value;
    }
    Ok(parsed)
}

fn infinity<const W: usize>(guest: &mut dyn Guest, text: &mut Reader<W>) -> Result<Parsed, Stop> {
    let mut parsed = Parsed {
        value: 0.0,
        end: 0,
        range: false,
    };
    if text.follows(guest, b"inf")? {
        (parsed.value, parsed.end) = (f64::INFINITY, text.taken);
        if text.follows(guest, b"inity")? {
            parsed.end = text.taken;
        }
    }
    Ok(parsed)
}

/// The NaN that the universal CRT builds for `nan`, `nan(snan)` and `nan(ind)`.
fn nan<const W: usize>(
    guest: &mut dyn Guest,
    text: &mut Reader<W>,
    negative: bool,
) -> Result<Parsed, Stop> {
    let mut parsed = Parsed {
        value: 0.0,
        end: 0,
        range: false,
    };
    if !text.follows(guest, b"nan")? {
        return Ok(parsed);
    }
    parsed.end = text.taken;
    let sign = u64::from(negative) << 63;
    let quiet = 0x7FFF_FFFF_FFFF_FFFF | sign;
    parsed.value = f64::from_bits(quiet);
    if text.peek(guest)? != b'(' {
        return Ok(parsed);
    }
    text.take(guest)?;
    let mut word = [0; 5];
    let mut length = 0usize;
    loop {
        let byte = text.peek(guest)?;
        if !byte.is_ascii_alphanumeric() && byte != b'_' {
            break;
        }
        if let Some(slot) = word.get_mut(length) {
            *slot = byte.to_ascii_lowercase();
        }
        length = length.saturating_add(1);
        text.take(guest)?;
    }
    if text.peek(guest)? == b')' {
        text.take(guest)?;
        parsed.end = text.taken;
        parsed.value = f64::from_bits(match word.get(..length) {
            Some(b"snan") => 0x7FF0_0000_0000_0001 | sign,
            Some(b"ind") => 0xFFF8_0000_0000_0000,
            _ => quiet,
        });
    }
    Ok(parsed)
}

/// Digits, a point and an exponent. `any` says that a digit was taken before. The old CRT also takes `d` for the
/// exponent.
fn decimal<const W: usize>(
    guest: &mut dyn Guest,
    text: &mut Reader<W>,
    crt: Crt,
    mut any: bool,
) -> Result<Parsed, Stop> {
    let mut digits = Vec::new();
    let mut left_over = false;
    let mut exponent = 0i64;
    let mut point = false;
    loop {
        let byte = text.peek(guest)?;
        if byte == b'.' && !point {
            point = true;
        } else if byte.is_ascii_digit() {
            any = true;
            if digits.len() < MAX_DIGITS {
                if byte != b'0' || !digits.is_empty() {
                    digits.push(byte);
                }
                exponent -= i64::from(point);
            } else {
                left_over |= byte != b'0';
                exponent += i64::from(!point);
            }
        } else {
            break;
        }
        text.take(guest)?;
    }
    let mut parsed = Parsed {
        value: 0.0,
        end: 0,
        range: false,
    };
    if !any {
        return Ok(parsed);
    }
    parsed.end = text.taken;
    let letter = text.peek(guest)?.to_ascii_lowercase();
    if letter == b'e' || letter == b'd' && crt != Crt::Universal {
        text.take(guest)?;
        if let Some(written) = written_exponent(guest, text)? {
            exponent += written;
            parsed.end = text.taken;
        }
    }
    if digits.is_empty() {
        return Ok(parsed);
    }
    parsed.value = if crt == Crt::Universal {
        if left_over {
            digits.push(b'1');
            exponent -= 1;
        }
        let number = format!("{}e{exponent}", String::from_utf8_lossy(&digits));
        number.parse().unwrap_or(0.0)
    } else {
        let kept = digits.len().min(OLD_DIGITS);
        let number = digits.iter().take(kept).fold(0u128, |number, &digit| {
            number * 10 + u128::from(digit.saturating_sub(b'0'))
        });
        float::old_value(number, exponent + (digits.len() - kept) as i64)
    };
    parsed.range = parsed.value == 0.0 || parsed.value.is_infinite();
    Ok(parsed)
}

/// A sign and digits after the letter of an exponent, when there is a digit.
fn written_exponent<const W: usize>(
    guest: &mut dyn Guest,
    text: &mut Reader<W>,
) -> Result<Option<i64>, Stop> {
    let sign = text.peek(guest)?;
    if sign == b'+' || sign == b'-' {
        text.take(guest)?;
    }
    let mut value = None;
    while text.peek(guest)?.is_ascii_digit() {
        let digit = i64::from(text.take(guest)? - b'0');
        value = Some((value.unwrap_or(0) * 10 + digit).min(MAX_EXPONENT));
    }
    Ok(value.map(|value| if sign == b'-' { -value } else { value }))
}

/// The digits of `0x1.8p3` after the `0x`. Without one, the number is the zero that ends at `zero`.
fn hexadecimal<const W: usize>(
    guest: &mut dyn Guest,
    text: &mut Reader<W>,
    zero: u64,
) -> Result<Parsed, Stop> {
    let mut mantissa = 0u64;
    let mut any = false;
    let mut left_over = false;
    let mut exponent = 0i64;
    let mut point = false;
    loop {
        let byte = text.peek(guest)?;
        if byte == b'.' && !point {
            point = true;
        } else if let Some(digit) = char::from(byte).to_digit(16) {
            any = true;
            if mantissa >> 60 == 0 {
                mantissa = mantissa << 4 | u64::from(digit);
                exponent -= 4 * i64::from(point);
            } else {
                left_over |= digit != 0;
                exponent += 4 * i64::from(!point);
            }
        } else {
            break;
        }
        text.take(guest)?;
    }
    let mut end = if any { text.taken } else { zero };
    if any && text.peek(guest)?.eq_ignore_ascii_case(&b'p') {
        text.take(guest)?;
        if let Some(written) = written_exponent(guest, text)? {
            exponent += written;
            end = text.taken;
        }
    }
    let value = float::binary_value(mantissa, left_over, exponent);
    Ok(Parsed {
        value,
        end,
        range: mantissa != 0 && (value == 0.0 || value.is_infinite()),
    })
}

pub(super) fn atof<const W: usize>(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    let at = word(guest, 0)?;
    Ok(Value::F64(parse::<W>(guest, crt, at)?.value))
}

pub(super) fn strtod<const W: usize>(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    let (at, slot) = (word(guest, 0)?, word(guest, 1)?);
    let mut parsed = parse::<W>(guest, crt, at)?;
    set_end(guest, slot, offset(at, parsed.end * W as u64)?)?;
    if parsed.range {
        set_errno(guest, ERANGE)?;
        // The older runtimes lose the sign of a number too small for a double, which their `atof` keeps
        if parsed.value == 0.0 && crt != Crt::Universal {
            parsed.value = 0.0;
        }
    }
    Ok(Value::F64(parsed.value))
}
