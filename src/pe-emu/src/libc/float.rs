//! Doubles as the CRT writes them and reads them.
//!
//! The universal CRT prints the exact decimal expansion. The older runtimes first turn a double into 17 significant
//! digits with 80 bit arithmetic that isn't exact, and the digits printed come from those. The same arithmetic is here,
//! because a value close to half of the last digit goes the other way when the digits are exact.

use super::powers::{NEGATIVE, POSITIVE};

const FRACTION: u64 = (1 << 52) - 1;

/// Significant digits and the power of ten of the point, so that the value is `0.d1d2d3... * 10^point`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Digits {
    pub(super) digits: Vec<u8>,
    pub(super) point: i32,
}

/// Every decimal digit of a finite value that isn't zero, without its sign.
pub(super) fn exact_digits(value: f64) -> Digits {
    // No double has more than 767 significant digits
    let text = format!("{:.766e}", value.abs());
    let (mantissa, exponent) = text.split_once('e').unwrap_or((&text, "0"));
    let mut digits: Vec<u8> = mantissa.bytes().filter(u8::is_ascii_digit).collect();
    trim(&mut digits);
    Digits {
        digits,
        point: exponent.parse::<i32>().unwrap_or(0) + 1,
    }
}

fn trim(digits: &mut Vec<u8>) {
    while digits.last() == Some(&b'0') {
        digits.pop();
    }
}

/// A number as `mantissa / 2^80 * 2^(exponent - 0x3FFE)`, with the top bit of the 80 bit mantissa set.
#[derive(Clone, Copy)]
struct Extended {
    mantissa: u128,
    exponent: i32,
}

/// The product as the old CRT computes it, which drops the partial products of the lowest 16 bit limbs.
fn multiply(x: Extended, (mantissa, exponent): (u128, i32)) -> Extended {
    let limb = |value: u128, index: u32| value >> (16 * index) & 0xFFFF;
    let mut product = 0u128;
    for k in 0..5 {
        for l in 4 - k..5 {
            product += (limb(x.mantissa, k) * limb(mantissa, l)) << (16 * (k + l - 4));
        }
    }
    // Bring the top bit to bit 95
    let shift = product.leading_zeros().saturating_sub(32);
    product <<= shift;
    let mut exponent = x.exponent + exponent - 0x3FFE - shift as i32;
    if product & 0xFFFF > 0x8000 || product & 0x1_FFFF == 0x1_8000 {
        product += 0x1_0000;
        if product >> 96 != 0 {
            product >>= 1;
            exponent += 1;
        }
    }
    Extended {
        mantissa: product >> 16,
        exponent,
    }
}

/// Multiplies by `10^power`, for a power from -511 to 511.
fn scale(mut x: Extended, power: i64) -> Extended {
    let table = if power < 0 { &NEGATIVE } else { &POSITIVE };
    let mut left = power.unsigned_abs();
    for level in table {
        let digit = (left & 7) as usize;
        left >>= 3;
        if let Some(&factor) = digit.checked_sub(1).and_then(|index| level.get(index)) {
            x = multiply(x, factor);
        }
    }
    x
}

/// The 17 significant digits that the old CRT makes of a finite value that isn't zero.
pub(super) fn old_digits(value: f64) -> Digits {
    let bits = value.abs().to_bits();
    let (biased, fraction) = (bits >> 52, bits & FRACTION);
    let (mantissa, exponent) = if biased == 0 {
        let shift = fraction.leading_zeros();
        (fraction << shift, 0x3FFF - 1022 + 11 - shift as i32)
    } else {
        ((fraction | 1 << 52) << 11, biased as i32 - 1023 + 0x3FFF)
    };
    // The estimate of the decimal exponent, from the exponent and the top byte of the mantissa
    let top = i64::from(mantissa.to_be_bytes()[0]);
    let exponent_value = i64::from(exponent);
    let mut point =
        (exponent_value * 0x4D10 + top * 0x9A + (exponent_value >> 8) * 0x4D - 0x1343_12F4) >> 16;
    let mut x = scale(
        Extended {
            mantissa: u128::from(mantissa) << 16,
            exponent,
        },
        -point,
    );
    if x.exponent >= 0x3FFF {
        point += 1;
        x = multiply(x, NEGATIVE[0][0]);
    }
    // A fixed point number with 88 bits of fraction, which gives one digit per multiplication by ten
    let mut number = (x.mantissa << 8) >> (0x3FFE - x.exponent).clamp(0, 127);
    let mut digits = Vec::with_capacity(18);
    for _ in 0..18 {
        number *= 10;
        digits.push(b'0' + (number >> 88) as u8);
        number &= (1 << 88) - 1;
    }
    let mut result = round(
        &Digits {
            digits,
            point: point as i32,
        },
        17,
        Rounding::HalfAway,
    );
    let zeros = result
        .digits
        .iter()
        .take_while(|&&digit| digit == b'0')
        .count();
    result.digits.drain(..zeros);
    result.point -= zeros as i32;
    trim(&mut result.digits);
    result
}

/// Where a value between two that can be written goes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Rounding {
    /// To the nearest, and away from zero from the middle.
    HalfAway,
    /// To the nearest, and to the even one from the middle.
    HalfEven,
    Away,
    Zero,
}

/// The first `keep` digits, rounded on the ones that follow them, which don't end in zeros. The digits of infinity and
/// NaN hold letters, which round as their bytes, and so does the old CRT.
fn round(from: &Digits, keep: i64, rounding: Rounding) -> Digits {
    let Ok(keep) = usize::try_from(keep) else {
        return Digits {
            digits: Vec::new(),
            point: from.point,
        };
    };
    let mut result = from.clone();
    let Some(&next) = from.digits.get(keep) else {
        return result;
    };
    result.digits.truncate(keep);
    let odd = result.digits.last().is_some_and(|&digit| digit % 2 == 1);
    let up = match rounding {
        Rounding::HalfAway => next >= b'5',
        Rounding::HalfEven => next > b'5' || next == b'5' && (keep + 1 < from.digits.len() || odd),
        Rounding::Away => true,
        Rounding::Zero => false,
    };
    if up {
        increment(&mut result, b'9');
    }
    result
}

/// Adds one to the last digit, where `last` is the digit that carries.
fn increment(number: &mut Digits, last: u8) {
    for digit in number.digits.iter_mut().rev() {
        if *digit != last {
            *digit += 1;
            return;
        }
        *digit = b'0';
    }
    number.digits.insert(0, b'1');
    number.point += 1;
}

/// What `atof` of the old CRT makes of `digits * 10^exponent`, where `digits` is below `10^24`.
pub(super) fn old_value(mut digits: u128, mut exponent: i64) -> f64 {
    if digits == 0 {
        return 0.0;
    }
    while digits.is_multiple_of(10) {
        digits /= 10;
        exponent += 1;
    }
    let magnitude = i64::from(digits.ilog10()) + 1 + exponent;
    if magnitude > 400 {
        return f64::INFINITY;
    }
    if magnitude < -400 {
        return 0.0;
    }
    let bits = 128 - digits.leading_zeros();
    // The integer goes in with a 64 bit mantissa, so the lowest 16 of the 80 bits are cut
    let mantissa = (digits << 80u32.saturating_sub(bits)) >> 16 << 16;
    let start = Extended {
        mantissa,
        exponent: 0x3FFE + bits as i32,
    };
    let x = scale(start, exponent);
    let biased = x.exponent - 0x3FFF + 1023;
    let mantissa = x.mantissa;
    if biased > 0 {
        // 27 bits go away, and a half goes down
        let mut kept = (mantissa >> 27) as u64 + u64::from(mantissa & ((1 << 27) - 1) > 1 << 26);
        let mut biased = biased as u64;
        if kept >> 53 != 0 {
            kept >>= 1;
            biased += 1;
        }
        return if biased >= 0x7FF {
            f64::INFINITY
        } else {
            f64::from_bits(biased << 52 | kept & FRACTION)
        };
    }
    // A denormal loses more bits, and goes up only when the first two that go away are both set
    let extra = 1 - biased;
    if extra > 53 {
        return 0.0;
    }
    let drop = 27 + extra as u32;
    let kept = (mantissa >> drop) as u64 + u64::from(mantissa >> (drop - 2) & 3 == 3);
    f64::from_bits(kept)
}

/// The double nearest to `mantissa * 2^exponent`, ties to even. `left_over` says that nonzero bits follow the mantissa.
pub(super) fn binary_value(mantissa: u64, left_over: bool, exponent: i64) -> f64 {
    if mantissa == 0 {
        return 0.0;
    }
    let shift = mantissa.leading_zeros();
    let wide = u128::from(mantissa << shift);
    let top = exponent - i64::from(shift) + 63;
    if top > 1023 {
        return f64::INFINITY;
    }
    let precision = if top >= -1022 { 53 } else { 53 - (-1022 - top) };
    if precision < 0 {
        return 0.0;
    }
    let drop = 64 - precision as u32;
    let kept = (wide >> drop) as u64;
    let rest = wide & ((1 << drop) - 1);
    let half = 1 << (drop - 1);
    let up = rest > half || rest == half && (left_over || kept % 2 == 1);
    let kept = kept + u64::from(up);
    // A carry into the exponent gives the next power of two, so the fields are added and not joined
    let bits = if top >= -1022 {
        (((top + 1023) as u64) << 52) + kept - (1 << 52)
    } else {
        kept
    };
    f64::from_bits(bits)
}

/// How one runtime, with its options, writes floating point values.
#[derive(Debug, Clone, Copy)]
pub(super) struct Style {
    /// A runtime before the universal CRT, with 17 digits, `%a` of its own and a limit on the precision.
    pub(super) old: bool,
    /// `1.#INF` and the like in place of `inf` and `nan`.
    pub(super) old_specials: bool,
    pub(super) three_digit_exponent: bool,
    /// How the program rounds, as [`super::Guest::rounding`] gives it, for a `printf` that follows that. The others
    /// round to the nearest, and away from zero from the middle.
    pub(super) rounding: Option<u8>,
}

/// The text of a value without its sign, which is `body`, then `zeros` zeros and `tail`.
#[derive(Debug)]
pub(super) struct Number {
    pub(super) negative: bool,
    /// `0x` or `0X` when padding with zeros goes after it.
    pub(super) radix: &'static str,
    pub(super) body: Vec<u8>,
    pub(super) zeros: u64,
    pub(super) tail: Vec<u8>,
    pub(super) zero_padding: bool,
}

fn number(body: Vec<u8>, zeros: u64, tail: Vec<u8>) -> Number {
    Number {
        negative: false,
        radix: "",
        body,
        zeros,
        tail,
        zero_padding: true,
    }
}

#[derive(Clone, Copy)]
enum Special {
    Infinity,
    Indefinite,
    Quiet,
    Signaling,
}

fn special(value: f64) -> Option<Special> {
    let bits = value.to_bits();
    let fraction = bits & FRACTION;
    if value.is_finite() {
        None
    } else if fraction == 0 {
        Some(Special::Infinity)
    } else if fraction == 1 << 51 && bits >> 63 == 1 {
        Some(Special::Indefinite)
    } else if fraction >> 51 == 1 {
        Some(Special::Quiet)
    } else {
        Some(Special::Signaling)
    }
}

/// `%e %f %g %a` and their uppercase forms. `precision` is `None` when the format gives none.
pub(super) fn render(
    value: f64,
    conversion: u8,
    precision: Option<u64>,
    alternate: bool,
    style: Style,
) -> Number {
    let kind = conversion.to_ascii_lowercase();
    let upper = conversion.is_ascii_uppercase();
    // The old runtimes never write more than 512 digits after the point
    let precision = if style.old {
        precision.map(|digits| digits.min(512))
    } else {
        precision
    };
    let rounding = match (style.rounding, value.is_sign_negative()) {
        (None, _) => Rounding::HalfAway,
        (Some(0), _) => Rounding::HalfEven,
        (Some(1), true) | (Some(2), false) => Rounding::Away,
        _ => Rounding::Zero,
    };
    let special = special(value);
    let mut result = match special {
        Some(special) if !style.old_specials => {
            words(special, kind, upper, precision, alternate, value)
        }
        _ if kind == b'a' => hexadecimal(value, upper, precision, alternate, style, rounding),
        _ => {
            let zero = value == 0.0;
            let digits = match special {
                Some(special) => Digits {
                    digits: tag(special).to_vec(),
                    point: 1,
                },
                None if zero => Digits {
                    digits: b"0".to_vec(),
                    point: i32::from(!style.old),
                },
                None if style.old => old_digits(value),
                None => exact_digits(value),
            };
            let marker = if upper { b'E' } else { b'e' };
            let width = if style.three_digit_exponent { 3 } else { 2 };
            let scientific = |digits: &Digits, precision: u64| {
                let exponent = if zero { 0 } else { digits.point - 1 };
                scientific(digits, precision, alternate, marker, exponent, width)
            };
            let asked = precision.unwrap_or(6);
            match kind {
                b'e' => scientific(&round(&digits, keep(asked, 1), rounding), asked),
                b'f' => fixed(
                    &round(&digits, keep(asked, i64::from(digits.point)), rounding),
                    asked,
                    alternate,
                ),
                _ => {
                    let significant = asked.max(1);
                    let rounded = round(&digits, keep(significant, 0), rounding);
                    let exponent = i64::from(rounded.point) - 1;
                    let mut result = if exponent < -4 || exponent >= keep(significant, 0) {
                        scientific(&rounded, significant - 1)
                    } else {
                        fixed(&rounded, keep(significant, -1 - exponent) as u64, alternate)
                    };
                    if !alternate {
                        crop(&mut result);
                    }
                    result
                }
            }
        }
    };
    result.negative = value.is_sign_negative();
    result
}

/// A precision as a count of digits, moved by `shift`, without overflow.
fn keep(precision: u64, shift: i64) -> i64 {
    i64::try_from(precision)
        .unwrap_or(i64::MAX)
        .saturating_add(shift)
}

/// Removes the trailing zeros of the fraction, and the point when nothing is left after it.
fn crop(number: &mut Number) {
    if number.body.contains(&b'.') {
        number.zeros = 0;
        trim(&mut number.body);
        if number.body.last() == Some(&b'.') {
            number.body.pop();
        }
    }
}

fn fixed(digits: &Digits, precision: u64, alternate: bool) -> Number {
    let point = i64::from(digits.point);
    let at = |index: i64| {
        let digit = usize::try_from(index)
            .ok()
            .and_then(|index| digits.digits.get(index));
        digit.copied().unwrap_or(b'0')
    };
    let mut body: Vec<u8> = if point <= 0 {
        b"0".to_vec()
    } else {
        (0..point).map(at).collect()
    };
    if precision > 0 || alternate {
        body.push(b'.');
    }
    // The positions that still have digits, and only zeros after them
    let written = keep(precision, 0).min((digits.digits.len() as i64 - point).max(0));
    body.extend((point..point + written).map(at));
    number(body, precision - written as u64, Vec::new())
}

fn scientific(
    digits: &Digits,
    precision: u64,
    alternate: bool,
    marker: u8,
    exponent: i32,
    width: usize,
) -> Number {
    let mut body = vec![digits.digits.first().copied().unwrap_or(b'0')];
    if precision > 0 || alternate {
        body.push(b'.');
    }
    let before = body.len();
    body.extend(
        digits
            .digits
            .iter()
            .skip(1)
            .take(usize::try_from(precision).unwrap_or(usize::MAX)),
    );
    let written = (body.len() - before) as u64;
    let sign = if exponent < 0 { '-' } else { '+' };
    let mut tail = vec![marker];
    tail.extend(format!("{sign}{:0width$}", exponent.unsigned_abs()).bytes());
    number(body, precision.saturating_sub(written), tail)
}

/// The text that the old runtimes use as the digits of a value that isn't finite.
fn tag(special: Special) -> &'static [u8] {
    match special {
        Special::Infinity => b"1#INF",
        Special::Indefinite => b"1#IND",
        Special::Quiet => b"1#QNAN",
        Special::Signaling => b"1#SNAN",
    }
}

/// `inf` and `nan` of the universal CRT.
fn words(
    special: Special,
    kind: u8,
    upper: bool,
    precision: Option<u64>,
    alternate: bool,
    value: f64,
) -> Number {
    let mut body = match special {
        Special::Infinity => b"inf".to_vec(),
        Special::Indefinite => b"nan(ind)".to_vec(),
        Special::Quiet => b"nan".to_vec(),
        Special::Signaling => b"nan(snan)".to_vec(),
    };
    if upper {
        body.make_ascii_uppercase();
    }
    // With `#` and no precision the universal CRT forces a point into the word as it would into a number
    if alternate && precision == Some(0) && kind != b'g' {
        body.insert(usize::from(value.is_sign_positive()), b'.');
    }
    let word = body.first() != Some(&b'.');
    let mut result = number(body, 0, Vec::new());
    result.zero_padding = !word;
    if !word && kind == b'a' {
        result.radix = if upper { "0X" } else { "0x" };
    }
    result
}

/// `%a`, the mantissa in hexadecimal with a binary exponent.
fn hexadecimal(
    value: f64,
    upper: bool,
    precision: Option<u64>,
    alternate: bool,
    style: Style,
    rounding: Rounding,
) -> Number {
    let radix = if upper { "0X" } else { "0x" };
    let precision = precision.unwrap_or(if style.old { 6 } else { 13 });
    let marker = if upper { 'P' } else { 'p' };
    let (mut body, zeros, exponent) = if let Some(special) = special(value) {
        // The old text of a value that isn't finite, with the point after its first character
        let tag = Digits {
            digits: tag(special).to_vec(),
            point: 1,
        };
        let mut kept = keep(precision, 1);
        let mut rounded = round(&tag, kept, Rounding::HalfAway);
        // It rounds up only above 8, as the hexadecimal digits of these runtimes do
        kept = kept.min(tag.digits.len() as i64);
        rounded.digits = tag.digits.iter().take(kept as usize).copied().collect();
        if tag
            .digits
            .get(kept as usize)
            .is_some_and(|&next| next > b'8')
        {
            increment(&mut rounded, b'9');
        }
        let mut body = vec![rounded.digits.first().copied().unwrap_or(b'1')];
        if precision > 0 || alternate {
            body.push(b'.');
        }
        body.extend(rounded.digits.iter().skip(1));
        let written = rounded.digits.len().saturating_sub(1) as u64;
        (body, precision.saturating_sub(written), 0)
    } else {
        let bits = value.to_bits();
        let (biased, fraction) = ((bits >> 52 & 0x7FF) as i32, bits & FRACTION);
        let exponent = match (biased, fraction) {
            (0, 0) => 0,
            (0, _) => -1022,
            _ => biased - 1023,
        };
        let mut full = u64::from(biased != 0) << 52 | fraction;
        let shown = precision.min(13) as u32;
        if shown < 13 {
            let drop = 4 * (13 - shown);
            let rest = full & ((1 << drop) - 1);
            full >>= drop;
            let half = 1 << (drop - 1);
            let up = match rounding {
                _ if style.old => rest >> (drop - 4) > 8,
                Rounding::HalfAway => rest >= half,
                Rounding::HalfEven => rest > half || rest == half && full % 2 == 1,
                // The CRT only looks at the next digit here
                Rounding::Away => rest >> (drop - 4) != 0,
                Rounding::Zero => false,
            };
            full += u64::from(up);
        }
        let mut body = (full >> (4 * shown)).to_string().into_bytes();
        if precision > 0 || alternate {
            body.push(b'.');
        }
        for index in (0..shown).rev() {
            let digit = (full >> (4 * index) & 0xF) as u32;
            body.push(char::from_digit(digit, 16).map_or(b'0', |digit| digit as u8));
        }
        (body, precision - u64::from(shown), exponent)
    };
    if upper {
        body.make_ascii_uppercase();
    }
    let tail = format!("{marker}{exponent:+}").into_bytes();
    // The old runtimes put the zeros of the `0` flag before the `0x`, and the universal CRT after it
    if style.old {
        body.splice(0..0, radix.bytes());
        number(body, zeros, tail)
    } else {
        let mut result = number(body, zeros, tail);
        result.radix = radix;
        result
    }
}
