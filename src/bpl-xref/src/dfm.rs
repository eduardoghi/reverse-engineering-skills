use std::collections::HashMap;
use std::fmt::Write as _;

use crate::hash_bytes::table_bytes;
use crate::resources::Resources;
use crate::strings::{decode_cp1252, decode_utf16_raw};
use crate::symbols::{TableIssue, TableState};
use crate::unicode_printable::is_printable;
use crate::{Budget, Error, PeView, Result};

const DFM_SIGNATURE: &[u8; 4] = b"TPF0";
const RT_RCDATA: u32 = 10;
const MAX_DEPTH: usize = 64;
const FLAG_INHERITED: u8 = 1;
const FLAG_CHILD_POS: u8 = 2;
pub(crate) const FLAG_INLINE: u8 = 4;

pub const DFM_GEOMETRY: [&str; 11] = [
    "Left",
    "Top",
    "Width",
    "Height",
    "ClientWidth",
    "ClientHeight",
    "ExplicitLeft",
    "ExplicitTop",
    "ExplicitWidth",
    "ExplicitHeight",
    "DesignSize",
];

#[derive(Clone, Debug)]
pub struct DfmObject<'a> {
    pub flags: u8,
    pub child_pos: Option<i64>,
    pub class: String,
    pub name: String,
    pub props: Vec<DfmProp<'a>>,
    pub children: Vec<DfmObject<'a>>,
}

#[derive(Clone, Debug)]
pub struct DfmProp<'a> {
    pub name: String,
    pub value: DfmValue<'a>,
}

#[derive(Clone, Debug)]
pub enum DfmValue<'a> {
    Int(i64),
    Float(f64),
    Extended { raw: [u8; 10], value: f64 },
    Currency(i64),
    Str(String),
    Ident(String),
    Set(Vec<String>),
    List(Vec<DfmValue<'a>>),
    Collection(Vec<DfmItem<'a>>),
    Binary(&'a [u8]),
}

impl DfmValue<'_> {
    /// The original 80-bit encoding of an Extended value, kept so callers can
    /// inspect noncanonical inputs without re-reading the form.
    #[allow(dead_code)]
    pub fn extended_raw(&self) -> Option<[u8; 10]> {
        match self {
            DfmValue::Extended { raw, .. } => Some(*raw),
            _ => None,
        }
    }
}

#[derive(Clone, Debug)]
pub struct DfmItem<'a> {
    pub index: Option<i64>,
    pub props: Vec<DfmProp<'a>>,
}

#[derive(Debug)]
pub struct DfmForm<'a> {
    pub resource: String,
    pub size: usize,
    pub object: Option<DfmObject<'a>>,
    pub error: Option<String>,
}

#[derive(Debug)]
pub struct DfmReport<'a> {
    pub forms: Vec<DfmForm<'a>>,
    pub resources: TableState,
    pub resource_issues: Vec<(TableIssue, u64)>,
}

enum ReadError {
    Dfm(String),
    Budget(Error),
}

impl From<Error> for ReadError {
    fn from(error: Error) -> Self {
        Self::Budget(error)
    }
}

type ReadResult<T> = std::result::Result<T, ReadError>;

pub fn read_forms<'a>(image: &PeView<'a>, budget: &mut Budget) -> Result<DfmReport<'a>> {
    let mut resources = Resources::parse(image, budget)?;
    let mut forms = Vec::new();
    for index in 0..resources.entries().len() {
        let entry = resources.entries()[index];
        if entry.type_id != RT_RCDATA {
            continue;
        }
        let name = match resources.name_units(image, &entry, budget)? {
            Some(units) => {
                budget.work(units.len() as u64)?;
                budget.reserve((units.len() as u64).saturating_mul(3))?;
                decode_utf16_raw(units)
            }
            None if entry.name_rva.is_some() => continue,
            None => match entry.name_id {
                Some(id) => id.to_string(),
                None => "None".to_owned(),
            },
        };
        let Some(body) = resources.data(image, &entry, budget)? else {
            continue;
        };
        if !body.starts_with(DFM_SIGNATURE) {
            continue;
        }
        let mut reader = DfmReader::new(body, budget);
        match reader.read_object(0) {
            Ok(object) => budget.push(
                &mut forms,
                DfmForm {
                    resource: name,
                    size: body.len(),
                    object: Some(object),
                    error: None,
                },
            )?,
            Err(ReadError::Dfm(error)) => budget.push(
                &mut forms,
                DfmForm {
                    resource: name,
                    size: body.len(),
                    object: None,
                    error: Some(error),
                },
            )?,
            Err(ReadError::Budget(error)) => return Err(error),
        }
    }
    let resources_state = resources.status().state();
    let resource_issues = resources.status().issues().collect::<Vec<_>>();
    Ok(DfmReport {
        forms,
        resources: resources_state,
        resource_issues,
    })
}

struct DfmReader<'a, 'b> {
    data: &'a [u8],
    pos: usize,
    budget: &'b mut Budget,
}

impl<'a, 'b> DfmReader<'a, 'b> {
    fn new(data: &'a [u8], budget: &'b mut Budget) -> Self {
        Self {
            data,
            pos: DFM_SIGNATURE.len(),
            budget,
        }
    }

    fn take(&mut self, bytes: usize) -> ReadResult<&'a [u8]> {
        let end = self
            .pos
            .checked_add(bytes)
            .ok_or_else(|| ReadError::Dfm(format!("truncated at byte {}", self.pos)))?;
        if end > self.data.len() {
            return Err(ReadError::Dfm(format!("truncated at byte {}", self.pos)));
        }
        self.budget.work(bytes as u64)?;
        let slice = &self.data[self.pos..end];
        self.pos = end;
        Ok(slice)
    }

    fn peek(&self) -> ReadResult<u8> {
        self.data
            .get(self.pos)
            .copied()
            .ok_or_else(|| ReadError::Dfm(format!("truncated at byte {}", self.pos)))
    }

    fn u8(&mut self) -> ReadResult<u8> {
        Ok(self.take(1)?[0])
    }

    fn i16(&mut self) -> ReadResult<i16> {
        let raw = self.take(2)?;
        Ok(i16::from_le_bytes([raw[0], raw[1]]))
    }

    fn i32(&mut self) -> ReadResult<i32> {
        let raw = self.take(4)?;
        Ok(i32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]))
    }

    fn i64(&mut self) -> ReadResult<i64> {
        let raw = self.take(8)?;
        Ok(i64::from_le_bytes([
            raw[0], raw[1], raw[2], raw[3], raw[4], raw[5], raw[6], raw[7],
        ]))
    }

    fn f32(&mut self) -> ReadResult<f32> {
        let raw = self.take(4)?;
        Ok(f32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]))
    }

    fn f64(&mut self) -> ReadResult<f64> {
        let raw = self.take(8)?;
        Ok(f64::from_le_bytes([
            raw[0], raw[1], raw[2], raw[3], raw[4], raw[5], raw[6], raw[7],
        ]))
    }

    fn short_string(&mut self) -> ReadResult<String> {
        let len = usize::from(self.u8()?);
        let raw = self.take(len)?;
        self.decode_cp1252(raw)
    }

    fn decode_cp1252(&mut self, raw: &[u8]) -> ReadResult<String> {
        // CP1252 bytes in 0x80..=0x9f decode to three-byte UTF-8 sequences.
        let capacity = (raw.len() as u64).saturating_mul(3);
        self.budget.work(raw.len() as u64)?;
        self.budget.reserve(capacity)?;
        Ok(decode_cp1252(raw))
    }

    fn decode_utf16(&mut self, raw: &[u8]) -> ReadResult<String> {
        self.budget.work(raw.len() as u64)?;
        self.budget.reserve((raw.len() as u64).saturating_mul(3))?;
        Ok(decode_utf16_raw(raw))
    }

    fn read_object(&mut self, depth: usize) -> ReadResult<DfmObject<'a>> {
        if depth > MAX_DEPTH {
            return Err(ReadError::Dfm(format!(
                "objects nested deeper than {MAX_DEPTH} at byte {}",
                self.pos
            )));
        }
        let mut flags = 0u8;
        let mut child_pos = None;
        if self.peek()? & 0xF0 == 0xF0 {
            flags = self.u8()? & 0x0F;
            if flags & FLAG_CHILD_POS != 0 {
                let at = self.pos;
                match self.read_value(depth)? {
                    DfmValue::Int(value) => child_pos = Some(value),
                    _ => {
                        return Err(ReadError::Dfm(format!(
                            "invalid child position at byte {at}"
                        )));
                    }
                }
            }
        }
        let class = self.short_string()?;
        let name = self.short_string()?;
        let mut props = Vec::new();
        while self.peek()? != 0 {
            let prop_name = self.short_string()?;
            let value = self.read_value(depth)?;
            self.budget.push(
                &mut props,
                DfmProp {
                    name: prop_name,
                    value,
                },
            )?;
        }
        self.pos += 1;
        let mut children = Vec::new();
        while self.peek()? != 0 {
            let child = self.read_object(depth + 1)?;
            self.budget.push(&mut children, child)?;
        }
        self.pos += 1;
        Ok(DfmObject {
            flags,
            child_pos,
            class,
            name,
            props,
            children,
        })
    }

    fn read_value(&mut self, depth: usize) -> ReadResult<DfmValue<'a>> {
        if depth > MAX_DEPTH {
            return Err(ReadError::Dfm(format!(
                "values nested deeper than {MAX_DEPTH} at byte {}",
                self.pos
            )));
        }
        let at = self.pos;
        let kind = self.u8()?;
        match kind {
            1 => {
                let mut items = Vec::new();
                while self.peek()? != 0 {
                    let value = self.read_value(depth + 1)?;
                    self.budget.push(&mut items, value)?;
                }
                self.pos += 1;
                Ok(DfmValue::List(items))
            }
            2 => Ok(DfmValue::Int(i64::from(self.u8()? as i8))),
            3 => Ok(DfmValue::Int(i64::from(self.i16()?))),
            4 => Ok(DfmValue::Int(i64::from(self.i32()?))),
            19 => Ok(DfmValue::Int(self.i64()?)),
            5 => {
                let raw = self.take(10)?;
                let bytes = [
                    raw[0], raw[1], raw[2], raw[3], raw[4], raw[5], raw[6], raw[7], raw[8], raw[9],
                ];
                Ok(DfmValue::Extended {
                    raw: bytes,
                    value: extended_to_float(bytes),
                })
            }
            6 => Ok(DfmValue::Str(self.short_string()?)),
            7 => Ok(DfmValue::Ident(self.short_string()?)),
            8 => Ok(DfmValue::Ident("False".to_owned())),
            9 => Ok(DfmValue::Ident("True".to_owned())),
            10 => {
                let len = self.i32()?;
                if len < 0 {
                    return Err(ReadError::Dfm(format!("truncated at byte {}", self.pos)));
                }
                Ok(DfmValue::Binary(self.take(len as usize)?))
            }
            11 => {
                let mut names = Vec::new();
                while self.peek()? != 0 {
                    let name = self.short_string()?;
                    self.budget.push(&mut names, name)?;
                }
                self.pos += 1;
                Ok(DfmValue::Set(names))
            }
            12 => {
                let len = self.i32()?;
                if len < 0 {
                    return Err(ReadError::Dfm(format!("truncated at byte {}", self.pos)));
                }
                let raw = self.take(len as usize)?;
                Ok(DfmValue::Str(self.decode_cp1252(raw)?))
            }
            13 => Ok(DfmValue::Ident("nil".to_owned())),
            14 => {
                let mut items = Vec::new();
                while self.peek()? != 0 {
                    let index = if matches!(self.peek()?, 2..=4) {
                        match self.read_value(depth + 1)? {
                            DfmValue::Int(value) => Some(value),
                            _ => None,
                        }
                    } else {
                        None
                    };
                    if self.u8()? != 1 {
                        return Err(ReadError::Dfm(format!(
                            "collection item without a property list at byte {}",
                            self.pos - 1
                        )));
                    }
                    let mut props = Vec::new();
                    while self.peek()? != 0 {
                        let prop_name = self.short_string()?;
                        let value = self.read_value(depth + 1)?;
                        self.budget.push(
                            &mut props,
                            DfmProp {
                                name: prop_name,
                                value,
                            },
                        )?;
                    }
                    self.pos += 1;
                    self.budget.push(&mut items, DfmItem { index, props })?;
                }
                self.pos += 1;
                Ok(DfmValue::Collection(items))
            }
            15 => Ok(DfmValue::Float(f64::from(self.f32()?))),
            16 => Ok(DfmValue::Currency(self.i64()?)),
            17 | 21 => Ok(DfmValue::Float(self.f64()?)),
            18 => {
                let len = self.i32()?;
                if len < 0 {
                    return Err(ReadError::Dfm(format!("truncated at byte {}", self.pos)));
                }
                let bytes = (len as usize)
                    .checked_mul(2)
                    .ok_or_else(|| ReadError::Dfm(format!("truncated at byte {}", self.pos)))?;
                let raw = self.take(bytes)?;
                Ok(DfmValue::Str(self.decode_utf16(raw)?))
            }
            20 => {
                let len = self.i32()?;
                if len < 0 {
                    return Err(ReadError::Dfm(format!("truncated at byte {}", self.pos)));
                }
                let raw = self.take(len as usize)?;
                self.budget.work(raw.len() as u64)?;
                self.budget.reserve((raw.len() as u64).saturating_mul(3))?;
                Ok(DfmValue::Str(String::from_utf8_lossy(raw).into_owned()))
            }
            _ => Err(ReadError::Dfm(format!(
                "unknown value type {kind} at byte {at}"
            ))),
        }
    }
}

pub fn extended_to_float(raw: [u8; 10]) -> f64 {
    let mut mantissa_bytes = [0u8; 8];
    mantissa_bytes.copy_from_slice(&raw[..8]);
    let significand = u64::from_le_bytes(mantissa_bytes);
    let exponent = u16::from_le_bytes([raw[8], raw[9]]);
    let negative = exponent & 0x8000 != 0;
    let exponent = exponent & 0x7fff;
    let integer = significand & (1u64 << 63) != 0;
    let fraction = significand & !(1u64 << 63);
    if exponent == 0x7fff {
        // A canonical infinity has the explicit integer bit set and a zero
        // fraction. A clear integer bit is a pseudo-infinity or pseudo-NaN,
        // which the 80-bit format does not define, so it becomes NaN.
        return if integer && fraction == 0 {
            if negative {
                f64::NEG_INFINITY
            } else {
                f64::INFINITY
            }
        } else {
            f64::NAN
        };
    }
    // A nonzero exponent with a clear integer bit is an unnormal, which the
    // x87 format does not support. Keep the raw bytes but expose NaN.
    if exponent != 0 && !integer {
        return f64::NAN;
    }
    // The 64-bit significand includes the explicit integer bit. A canonical
    // normal uses significand * 2^(exponent - 16383 - 63). Exponent zero is the
    // subnormal/pseudo-denormal encoding and shares the scale of exponent one.
    let power = if exponent == 0 {
        -16445
    } else {
        i32::from(exponent) - 16446
    };
    scaled_significand(significand, power, negative)
}

/// Rounds `significand * 2^power` to the nearest f64, ties to even, without an
/// intermediate overflow or underflow. The 64-bit significand is handled as an
/// integer so subnormal results are rounded only once.
fn scaled_significand(significand: u64, power: i32, negative: bool) -> f64 {
    let sign_bit = if negative { 1u64 << 63 } else { 0 };
    if significand == 0 {
        return f64::from_bits(sign_bit);
    }
    let msb = 63 - significand.leading_zeros() as i32;
    let leading_exponent = msb + power;
    if leading_exponent >= -1022 {
        if leading_exponent > 1023 {
            return f64::from_bits(sign_bit | (0x7ffu64 << 52));
        }
        let mantissa = if msb >= 52 {
            let shift = (msb - 52) as u32;
            let mut mantissa = significand >> shift;
            if shift > 0 {
                let remainder = significand & ((1u64 << shift) - 1);
                let half = 1u64 << (shift - 1);
                if remainder > half || (remainder == half && mantissa & 1 != 0) {
                    mantissa += 1;
                }
            }
            mantissa
        } else {
            significand << (52 - msb)
        };
        if mantissa == 1u64 << 53 {
            let biased = leading_exponent + 1024;
            if biased >= 0x7ff {
                return f64::from_bits(sign_bit | (0x7ffu64 << 52));
            }
            return f64::from_bits(sign_bit | ((biased as u64) << 52));
        }
        let biased = (leading_exponent + 1023) as u64;
        return f64::from_bits(sign_bit | (biased << 52) | (mantissa & ((1u64 << 52) - 1)));
    }
    // Subnormal results are rounded to the fixed quantum 2^-1074.
    let shift = -(power + 1074);
    let subnormal = if shift <= 0 {
        significand << ((-shift) as u32)
    } else if shift >= 64 {
        // The quotient is zero; only a value strictly above half a quantum
        // rounds up. A tie at exactly one half rounds to the even zero.
        u64::from(shift == 64 && significand > (1u64 << 63))
    } else {
        let shift = shift as u32;
        let quotient = significand >> shift;
        let remainder = significand & ((1u64 << shift) - 1);
        let half = 1u64 << (shift - 1);
        if remainder > half || (remainder == half && quotient & 1 != 0) {
            quotient + 1
        } else {
            quotient
        }
    };
    f64::from_bits(sign_bit | subnormal)
}

/// Converts a Currency value (scaled by 10000) with a single, correctly rounded
/// division. Converting the integer to f64 first would round twice.
pub fn currency_to_float(value: i64) -> f64 {
    if value == 0 {
        return 0.0;
    }
    let negative = value < 0;
    let magnitude = i128::from(value).unsigned_abs();
    let denominator = 10_000u128;
    let msb = 127 - magnitude.leading_zeros() as i32;
    let mut shift = (52 - (msb - 13)).max(0) as u32;
    let mut quotient = (magnitude << shift) / denominator;
    while quotient >= (1u128 << 53) {
        shift -= 1;
        quotient = (magnitude << shift) / denominator;
    }
    while quotient < (1u128 << 52) {
        shift += 1;
        quotient = (magnitude << shift) / denominator;
    }
    let remainder = (magnitude << shift) % denominator;
    let twice = remainder * 2;
    let mut rounded = quotient;
    if twice > denominator || (twice == denominator && quotient & 1 != 0) {
        rounded += 1;
    }
    scaled_significand(rounded as u64, -(shift as i32), negative)
}

#[cfg(test)]
fn python_float_repr(value: f64) -> String {
    let mut out = String::new();
    write_float_repr(&mut out, value).expect("writing to String cannot fail");
    out
}

/// The longest text of a float, such as `-2.2250738585072014e-308`, and room
/// to spare.
const FLOAT_BYTES: usize = 32;
/// The shortest digits, the exact ones and their reading back.
const FLOAT_WORK: u64 = 3 * FLOAT_BYTES as u64;

/// The last digit that Python gives to `value`. Of two shortest texts equally
/// near, it takes the even one and `{:?}` may take the other. The exact digits
/// take the even one too. Next to a power of two they may be another number,
/// and then `None` keeps the shortest ones. Leaves `out` as it was.
fn last_digit(out: &mut String, value: f64) -> std::result::Result<Option<char>, std::fmt::Error> {
    use std::fmt::Write as _;
    let start = out.len();
    write!(out, "{value:e}")?;
    let mantissa = out[start..].split('e').next().unwrap_or_default();
    let digits = mantissa.bytes().filter(u8::is_ascii_digit).count();
    out.truncate(start);
    write!(out, "{value:.*e}", digits.saturating_sub(1))?;
    let exact = &out[start..];
    let last = match exact.parse::<f64>() == Ok(value) {
        true => exact.split('e').next().and_then(|text| text.chars().last()),
        false => None,
    };
    out.truncate(start);
    Ok(last)
}

fn write_float_repr(out: &mut String, value: f64) -> std::fmt::Result {
    use std::fmt::Write as _;
    if value.is_nan() {
        return out.write_str("nan");
    }
    if value.is_infinite() {
        return out.write_str(if value.is_sign_negative() {
            "-inf"
        } else {
            "inf"
        });
    }
    let start = out.len();
    let last = last_digit(out, value)?;
    write!(out, "{value:?}")?;
    let end = start + out[start..].find('e').unwrap_or(out.len() - start);
    // A number that ends in `.0` is exact.
    if let Some(last) = last
        && !out[start..end].ends_with(".0")
    {
        out.replace_range(end - 1..end, last.encode_utf8(&mut [0; 4]));
    }
    let text = &out[start..];
    let Some(index) = text.find('e') else {
        return Ok(());
    };
    let exponent = &text[index + 1..];
    let (sign, digits) = match exponent.as_bytes().first() {
        Some(b'+') | Some(b'-') => (&exponent[..1], &exponent[1..]),
        _ => ("+", exponent),
    };
    let mut digits_buf = [b'0'; 8];
    let count = digits.len().min(digits_buf.len());
    digits_buf[..count].copy_from_slice(&digits.as_bytes()[..count]);
    let sign = sign.as_bytes()[0] as char;
    let pad = count < 2;
    out.truncate(start + index);
    out.push('e');
    out.push(sign);
    if pad {
        out.push('0');
    }
    out.push_str(std::str::from_utf8(&digits_buf[..count]).expect("exponent is ASCII"));
    Ok(())
}

fn valid_ident(name: &str, budget: &mut Budget) -> Result<String> {
    budget.work(name.len() as u64)?;
    let mut out = String::new();
    for c in name.chars() {
        if (' '..='~').contains(&c) {
            push_char_budgeted(&mut out, budget, c)?;
        } else {
            write_budgeted(&mut out, budget, 8, format_args!("\\x{:02x}", u32::from(c)))?;
        }
    }
    Ok(out)
}

pub(crate) fn safe_text(text: &str, budget: &mut Budget) -> Result<String> {
    valid_ident(text, budget)
}

fn dfm_quote(text: &str, budget: &mut Budget) -> Result<String> {
    budget.work(text.len() as u64)?;
    let mut out = String::new();
    let mut quoted = false;
    for c in text.chars() {
        if is_printable(c) {
            if !quoted {
                push_char_budgeted(&mut out, budget, '\'')?;
                quoted = true;
            }
            if c == '\'' {
                push_str_budgeted(&mut out, budget, "''")?;
            } else {
                push_char_budgeted(&mut out, budget, c)?;
            }
        } else {
            if quoted {
                push_char_budgeted(&mut out, budget, '\'')?;
                quoted = false;
            }
            write_budgeted(&mut out, budget, 16, format_args!("#{}", u32::from(c)))?;
        }
    }
    if quoted {
        push_char_budgeted(&mut out, budget, '\'')?;
    }
    if out.is_empty() {
        push_str_budgeted(&mut out, budget, "''")?;
    }
    Ok(out)
}

pub(crate) fn reserve_string(out: &mut String, budget: &mut Budget, needed: usize) -> Result<()> {
    if needed <= out.capacity() {
        return Ok(());
    }
    let capacity = needed.max(out.capacity().saturating_mul(2)).max(16);
    budget.reserve(capacity as u64)?;
    out.try_reserve_exact(capacity - out.len())
        .map_err(|_| Error::Allocation)?;
    if out.capacity() > capacity {
        budget.reserve((out.capacity() - capacity) as u64)?;
    }
    Ok(())
}

fn write_budgeted(
    out: &mut String,
    budget: &mut Budget,
    capacity: usize,
    args: std::fmt::Arguments<'_>,
) -> Result<()> {
    budget.work(capacity as u64)?;
    reserve_string(out, budget, out.len().saturating_add(capacity))?;
    use std::fmt::Write as _;
    out.write_fmt(args).map_err(|_| Error::Allocation)?;
    Ok(())
}

pub(crate) fn push_str_budgeted(out: &mut String, budget: &mut Budget, text: &str) -> Result<()> {
    budget.work(text.len() as u64)?;
    reserve_string(out, budget, out.len().saturating_add(text.len()))?;
    out.push_str(text);
    Ok(())
}

fn push_char_budgeted(out: &mut String, budget: &mut Budget, c: char) -> Result<()> {
    budget.work(1)?;
    reserve_string(out, budget, out.len().saturating_add(c.len_utf8()))?;
    out.push(c);
    Ok(())
}

fn push_i64_budgeted(out: &mut String, budget: &mut Budget, value: i64) -> Result<()> {
    write_budgeted(out, budget, 24, format_args!("{value}"))
}

fn push_usize_budgeted(out: &mut String, budget: &mut Budget, value: usize) -> Result<()> {
    write_budgeted(out, budget, 24, format_args!("{value}"))
}

fn indent_string(budget: &mut Budget, indent: usize) -> Result<String> {
    let capacity = indent.saturating_mul(2);
    budget.work(capacity as u64)?;
    let mut pad = String::new();
    reserve_string(&mut pad, budget, capacity)?;
    for _ in 0..indent {
        pad.push_str("  ");
    }
    Ok(pad)
}

fn append_closing(line: &mut String, c: char, budget: &mut Budget) -> Result<()> {
    push_char_budgeted(line, budget, c)
}

fn format_line(
    budget: &mut Budget,
    capacity: usize,
    build: impl FnOnce(&mut String) -> std::fmt::Result,
) -> Result<String> {
    budget.work(capacity as u64)?;
    let mut line = String::new();
    reserve_string(&mut line, budget, capacity)?;
    let charged = line.capacity();
    build(&mut line).map_err(|_| Error::Allocation)?;
    if line.capacity() > charged {
        budget.reserve((line.capacity() - charged) as u64)?;
    }
    Ok(line)
}

fn float_line(budget: &mut Budget, value: f64) -> Result<String> {
    budget.work(FLOAT_WORK - FLOAT_BYTES as u64)?;
    format_line(budget, FLOAT_BYTES, |out| write_float_repr(out, value))
}

fn push_line(lines: &mut Vec<String>, line: String, budget: &mut Budget) -> Result<()> {
    budget.work(line.len() as u64)?;
    budget.push(lines, line)
}

pub fn list_line(form: &DfmForm<'_>, events: usize, budget: &mut Budget) -> Result<String> {
    match &form.object {
        Some(object) => {
            let resource = valid_ident(&form.resource, budget)?;
            let name = valid_ident(&object.name, budget)?;
            let class = valid_ident(&object.class, budget)?;
            let capacity = resource
                .len()
                .saturating_add(name.len())
                .saturating_add(class.len())
                .saturating_add(80);
            format_line(budget, capacity, |out| {
                write!(
                    out,
                    "{resource}  {name}: {class}  {} bytes  {events} events",
                    form.size
                )
            })
        }
        None => {
            let error = form.error.as_deref().unwrap_or("");
            let resource = valid_ident(&form.resource, budget)?;
            let capacity = resource
                .len()
                .saturating_add(error.len())
                .saturating_add(48);
            format_line(budget, capacity, |out| {
                write!(out, "{resource}  {} bytes  unreadable: {error}", form.size)
            })
        }
    }
}

pub fn text_lines<'a>(
    form: &DfmForm<'a>,
    skip_geometry: bool,
    budget: &mut Budget,
) -> Result<Vec<String>> {
    let mut lines = Vec::new();
    match &form.object {
        Some(object) => emit_object(object, 0, skip_geometry, &mut lines, budget)?,
        None => {
            let error = form.error.as_deref().unwrap_or("");
            let resource = valid_ident(&form.resource, budget)?;
            let line = format_line(budget, resource.len() + error.len() + 32, |out| {
                write!(out, "{resource}: unreadable: {error}")
            })?;
            push_line(&mut lines, line, budget)?;
        }
    }
    Ok(lines)
}

fn emit_object<'a>(
    object: &DfmObject<'a>,
    indent: usize,
    skip_geometry: bool,
    lines: &mut Vec<String>,
    budget: &mut Budget,
) -> Result<()> {
    let pad = indent_string(budget, indent)?;
    let keyword = if object.flags & FLAG_INLINE != 0 {
        "inline"
    } else if object.flags & FLAG_INHERITED != 0 {
        "inherited"
    } else {
        "object"
    };
    let name = valid_ident(&object.name, budget)?;
    let class = valid_ident(&object.class, budget)?;
    let position_capacity = if object.child_pos.is_some() { 24 } else { 0 };
    let capacity = pad
        .len()
        .saturating_add(keyword.len())
        .saturating_add(name.len())
        .saturating_add(class.len())
        .saturating_add(position_capacity)
        .saturating_add(8);
    let line = format_line(budget, capacity, |out| {
        write!(out, "{pad}{keyword} {name}: {class}")?;
        if let Some(value) = object.child_pos {
            write!(out, " [{value}]")?;
        }
        Ok(())
    })?;
    push_line(lines, line, budget)?;
    emit_props(&object.props, indent + 1, skip_geometry, lines, budget)?;
    for child in &object.children {
        emit_object(child, indent + 1, skip_geometry, lines, budget)?;
    }
    let line = format_line(budget, pad.len() + 4, |out| write!(out, "{pad}end"))?;
    push_line(lines, line, budget)?;
    Ok(())
}

fn emit_props<'a>(
    props: &[DfmProp<'a>],
    indent: usize,
    skip_geometry: bool,
    lines: &mut Vec<String>,
    budget: &mut Budget,
) -> Result<()> {
    let pad = indent_string(budget, indent)?;
    for prop in props {
        if skip_geometry && DFM_GEOMETRY.contains(&prop.name.as_str()) {
            continue;
        }
        let mut value = value_lines(&prop.value, indent, skip_geometry, budget)?;
        let first = value.remove(0);
        let name = valid_ident(&prop.name, budget)?;
        let line = format_line(budget, pad.len() + name.len() + first.len() + 8, |out| {
            write!(out, "{pad}{name} = {first}")
        })?;
        push_line(lines, line, budget)?;
        for line in value {
            push_line(lines, line, budget)?;
        }
    }
    Ok(())
}

fn value_lines<'a>(
    value: &DfmValue<'a>,
    indent: usize,
    skip_geometry: bool,
    budget: &mut Budget,
) -> Result<Vec<String>> {
    let mut lines = Vec::new();
    match value {
        DfmValue::Int(value) => {
            push_line(
                &mut lines,
                format_line(budget, 24, |out| write!(out, "{value}"))?,
                budget,
            )?;
        }
        DfmValue::Float(value) => {
            let value = *value;
            push_line(&mut lines, float_line(budget, value)?, budget)?;
        }
        DfmValue::Extended { value, .. } => {
            let value = *value;
            push_line(&mut lines, float_line(budget, value)?, budget)?;
        }
        DfmValue::Currency(value) => {
            let value = *value;
            push_line(
                &mut lines,
                float_line(budget, currency_to_float(value))?,
                budget,
            )?;
        }
        DfmValue::Str(text) => {
            let quoted = dfm_quote(text, budget)?;
            push_line(&mut lines, quoted, budget)?;
        }
        DfmValue::Ident(text) => {
            let rendered = valid_ident(text, budget)?;
            push_line(&mut lines, rendered, budget)?;
        }
        DfmValue::Set(names) => {
            budget.work(names.len() as u64)?;
            let mut rendered = String::new();
            push_char_budgeted(&mut rendered, budget, '[')?;
            for (index, name) in names.iter().enumerate() {
                if index != 0 {
                    push_str_budgeted(&mut rendered, budget, ", ")?;
                }
                let safe = valid_ident(name, budget)?;
                push_str_budgeted(&mut rendered, budget, &safe)?;
            }
            push_char_budgeted(&mut rendered, budget, ']')?;
            push_line(&mut lines, rendered, budget)?;
        }
        DfmValue::Binary(bytes) => {
            push_line(
                &mut lines,
                format_line(budget, 64, |out| {
                    write!(out, "{{{} bytes of binary data}}", bytes.len())
                })?,
                budget,
            )?;
        }
        DfmValue::List(items) => {
            let pad = indent_string(budget, indent)?;
            push_line(
                &mut lines,
                format_line(budget, 1, |out| write!(out, "("))?,
                budget,
            )?;
            for item in items {
                let mut sub = value_lines(item, indent + 1, false, budget)?;
                let first = sub.remove(0);
                let line = format_line(budget, pad.len() + first.len() + 4, |out| {
                    write!(out, "{pad}  {first}")
                })?;
                push_line(&mut lines, line, budget)?;
                for line in sub {
                    push_line(&mut lines, line, budget)?;
                }
            }
            if let Some(last) = lines.last_mut() {
                append_closing(last, ')', budget)?;
            }
        }
        DfmValue::Collection(items) => {
            let pad = indent_string(budget, indent)?;
            push_line(
                &mut lines,
                format_line(budget, 1, |out| write!(out, "<"))?,
                budget,
            )?;
            for item in items {
                let suffix_capacity = if item.index.is_some() { 24 } else { 0 };
                let line = format_line(
                    budget,
                    pad.len().saturating_add(suffix_capacity).saturating_add(16),
                    |out| {
                        write!(out, "{pad}  item")?;
                        if let Some(index) = item.index {
                            write!(out, " [{index}]")?;
                        }
                        Ok(())
                    },
                )?;
                push_line(&mut lines, line, budget)?;
                emit_props(&item.props, indent + 2, skip_geometry, &mut lines, budget)?;
                let line = format_line(budget, pad.len() + 6, |out| write!(out, "{pad}  end"))?;
                push_line(&mut lines, line, budget)?;
            }
            if let Some(last) = lines.last_mut() {
                append_closing(last, '>', budget)?;
            }
        }
    }
    Ok(lines)
}

pub fn json_form<'a>(
    form: &DfmForm<'a>,
    skip_geometry: bool,
    budget: &mut Budget,
) -> Result<String> {
    let mut out = String::new();
    budget.reserve(form.resource.len().saturating_add(160) as u64)?;
    push_str_budgeted(&mut out, budget, "{\"resource\":")?;
    push_json_string(&mut out, &form.resource, budget)?;
    match &form.object {
        Some(object) => {
            push_char_budgeted(&mut out, budget, ',')?;
            json_object_fields(&mut out, object, skip_geometry, budget)?;
        }
        None => {
            push_str_budgeted(&mut out, budget, ",\"error\":")?;
            push_json_string(&mut out, form.error.as_deref().unwrap_or(""), budget)?;
        }
    }
    push_char_budgeted(&mut out, budget, '}')?;
    Ok(out)
}

fn json_object_fields<'a>(
    out: &mut String,
    object: &DfmObject<'a>,
    skip_geometry: bool,
    budget: &mut Budget,
) -> Result<()> {
    push_str_budgeted(out, budget, "\"name\":")?;
    push_json_string(out, &object.name, budget)?;
    push_str_budgeted(out, budget, ",\"class\":")?;
    push_json_string(out, &object.class, budget)?;
    let kind = if object.flags & FLAG_INLINE != 0 {
        "inline"
    } else if object.flags & FLAG_INHERITED != 0 {
        "inherited"
    } else {
        "object"
    };
    push_str_budgeted(out, budget, ",\"kind\":")?;
    push_json_string(out, kind, budget)?;
    push_str_budgeted(out, budget, ",\"props\":")?;
    json_props(out, &object.props, skip_geometry, budget)?;
    push_str_budgeted(out, budget, ",\"children\":[")?;
    for (index, child) in object.children.iter().enumerate() {
        if index != 0 {
            push_char_budgeted(out, budget, ',')?;
        }
        push_char_budgeted(out, budget, '{')?;
        json_object_fields(out, child, skip_geometry, budget)?;
        push_char_budgeted(out, budget, '}')?;
    }
    push_char_budgeted(out, budget, ']')?;
    Ok(())
}

fn json_props<'a>(
    out: &mut String,
    props: &[DfmProp<'a>],
    skip_geometry: bool,
    budget: &mut Budget,
) -> Result<()> {
    let mut kept: Vec<(&str, &DfmValue<'a>)> = Vec::new();
    let mut positions: HashMap<&str, usize> = HashMap::new();
    budget.reserve(table_bytes::<(&str, usize)>(props.len()))?;
    positions
        .try_reserve(props.len())
        .map_err(|_| Error::Allocation)?;
    for prop in props {
        if skip_geometry && DFM_GEOMETRY.contains(&prop.name.as_str()) {
            continue;
        }
        budget.work((prop.name.len().saturating_add(1)) as u64)?;
        if let Some(&index) = positions.get(prop.name.as_str()) {
            kept[index].1 = &prop.value;
        } else {
            positions.insert(prop.name.as_str(), kept.len());
            budget.push(&mut kept, (prop.name.as_str(), &prop.value))?;
        }
    }
    push_char_budgeted(out, budget, '{')?;
    for (index, (name, value)) in kept.iter().enumerate() {
        if index != 0 {
            push_char_budgeted(out, budget, ',')?;
        }
        push_json_string(out, name, budget)?;
        push_char_budgeted(out, budget, ':')?;
        json_value(out, value, skip_geometry, budget)?;
    }
    push_char_budgeted(out, budget, '}')?;
    Ok(())
}

fn json_value<'a>(
    out: &mut String,
    value: &DfmValue<'a>,
    skip_geometry: bool,
    budget: &mut Budget,
) -> Result<()> {
    match value {
        DfmValue::Int(value) => push_i64_budgeted(out, budget, *value)?,
        DfmValue::Float(value) => {
            push_json_float(out, *value, budget)?;
        }
        DfmValue::Extended { value, .. } => {
            push_json_float(out, *value, budget)?;
        }
        DfmValue::Currency(value) => {
            push_json_float(out, currency_to_float(*value), budget)?;
        }
        DfmValue::Str(text) | DfmValue::Ident(text) => push_json_string(out, text, budget)?,
        DfmValue::Set(names) => {
            push_char_budgeted(out, budget, '[')?;
            for (index, name) in names.iter().enumerate() {
                if index != 0 {
                    push_char_budgeted(out, budget, ',')?;
                }
                push_json_string(out, name, budget)?;
            }
            push_char_budgeted(out, budget, ']')?;
        }
        DfmValue::List(items) => {
            push_char_budgeted(out, budget, '[')?;
            for (index, item) in items.iter().enumerate() {
                if index != 0 {
                    push_char_budgeted(out, budget, ',')?;
                }
                json_value(out, item, false, budget)?;
            }
            push_char_budgeted(out, budget, ']')?;
        }
        DfmValue::Collection(items) => {
            push_char_budgeted(out, budget, '[')?;
            for (index, item) in items.iter().enumerate() {
                if index != 0 {
                    push_char_budgeted(out, budget, ',')?;
                }
                push_str_budgeted(out, budget, "{\"index\":")?;
                match item.index {
                    Some(index) => push_i64_budgeted(out, budget, index)?,
                    None => push_str_budgeted(out, budget, "null")?,
                }
                push_str_budgeted(out, budget, ",\"props\":")?;
                json_props(out, &item.props, skip_geometry, budget)?;
                push_char_budgeted(out, budget, '}')?;
            }
            push_char_budgeted(out, budget, ']')?;
        }
        DfmValue::Binary(bytes) => {
            push_str_budgeted(out, budget, "{\"binary\":")?;
            push_usize_budgeted(out, budget, bytes.len())?;
            push_char_budgeted(out, budget, '}')?;
        }
    }
    Ok(())
}

fn push_json_float(out: &mut String, value: f64, budget: &mut Budget) -> Result<()> {
    let rendered = float_line(budget, value)?;
    if value.is_finite() {
        budget.work(rendered.len() as u64)?;
        push_str_budgeted(out, budget, &rendered)?;
    } else {
        push_json_string(out, &rendered, budget)?;
    }
    Ok(())
}

fn push_json_string(out: &mut String, text: &str, budget: &mut Budget) -> Result<()> {
    budget.work(text.len() as u64)?;
    budget.reserve((text.len() as u64).saturating_mul(6))?;
    push_char_budgeted(out, budget, '"')?;
    for c in text.chars() {
        match c {
            '"' => push_str_budgeted(out, budget, "\\\"")?,
            '\\' => push_str_budgeted(out, budget, "\\\\")?,
            '\u{8}' => push_str_budgeted(out, budget, "\\b")?,
            '\u{c}' => push_str_budgeted(out, budget, "\\f")?,
            '\n' => push_str_budgeted(out, budget, "\\n")?,
            '\r' => push_str_budgeted(out, budget, "\\r")?,
            '\t' => push_str_budgeted(out, budget, "\\t")?,
            c if (' '..='~').contains(&c) => push_char_budgeted(out, budget, c)?,
            c if u32::from(c) <= 0xffff => {
                write_budgeted(out, budget, 8, format_args!("\\u{:04x}", u32::from(c)))?;
            }
            c => {
                let code = u32::from(c) - 0x10000;
                let high = 0xd800 + (code >> 10);
                let low = 0xdc00 + (code & 0x3ff);
                write_budgeted(out, budget, 16, format_args!("\\u{high:04x}\\u{low:04x}"))?;
            }
        }
    }
    push_char_budgeted(out, budget, '"')?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn value(bytes: &[u8]) -> std::result::Result<DfmValue<'static>, String> {
        let mut data = DFM_SIGNATURE.to_vec();
        data.extend_from_slice(bytes);
        let leaked: &'static [u8] = Box::leak(data.into_boxed_slice());
        let mut budget = Budget::default();
        let mut reader = DfmReader::new(leaked, &mut budget);
        reader.read_value(0).map_err(|error| match error {
            ReadError::Dfm(message) => message,
            ReadError::Budget(error) => error.to_string(),
        })
    }

    fn extended(mantissa: u64, exponent: u16) -> [u8; 10] {
        let mut raw = [0u8; 10];
        raw[..8].copy_from_slice(&mantissa.to_le_bytes());
        raw[8..].copy_from_slice(&exponent.to_le_bytes());
        raw
    }

    #[test]
    fn extended_handles_zero_infinity_nan_and_invalid_values() {
        let one = extended(1u64 << 63, 16383);
        assert_eq!(extended_to_float(one), 1.0);
        let preserved = DfmValue::Extended {
            raw: one,
            value: extended_to_float(one),
        };
        assert_eq!(preserved.extended_raw(), Some(one));
        assert_eq!(DfmValue::Int(1).extended_raw(), None);
        let half = extended(1u64 << 63, 16382);
        assert_eq!(extended_to_float(half), 0.5);
        let negative_zero = extended(0, 0x8000);
        assert!(extended_to_float(negative_zero).is_sign_negative());
        let positive_infinity = extended(1u64 << 63, 0x7fff);
        assert_eq!(extended_to_float(positive_infinity), f64::INFINITY);
        let negative_infinity = extended(1u64 << 63, 0xffff);
        assert_eq!(extended_to_float(negative_infinity), f64::NEG_INFINITY);
        let nan = extended((1u64 << 63) | 1, 0x7fff);
        assert!(extended_to_float(nan).is_nan());
        let pseudo_nan = extended(1, 0x7fff);
        assert!(extended_to_float(pseudo_nan).is_nan());
    }

    #[test]
    fn extended_scaling_handles_the_minimum_normal_boundary() {
        let raw = extended(1u64 << 63, 15361);
        let value = extended_to_float(raw);
        assert_eq!(value.to_bits(), 0x0010_0000_0000_0000);
        assert_eq!(value, 2.2250738585072014e-308);
    }

    #[test]
    fn extended_distinguishes_canonical_and_noncanonical_encodings() {
        assert_eq!(extended_to_float(extended(0, 0)), 0.0);
        assert!(extended_to_float(extended(0, 0x8000)).is_sign_negative());
        assert_eq!(
            extended_to_float(extended(1u64 << 63, 0x7fff)),
            f64::INFINITY
        );
        assert!(extended_to_float(extended((1u64 << 63) | 1, 0x7fff)).is_nan());
        assert!(extended_to_float(extended(0, 0x7fff)).is_nan());
        // A nonzero exponent with a clear integer bit is an unnormal.
        assert!(extended_to_float(extended(1, 16383)).is_nan());
        assert!(extended_to_float(extended(1, 15372)).is_nan());
        // Exponent zero is the canonical subnormal encoding, and it underflows
        // to zero in f64.
        assert_eq!(extended_to_float(extended(1, 0)), 0.0);
        assert_eq!(extended_to_float(extended(u64::MAX, 0)), 0.0);
    }

    #[test]
    fn extended_rounds_subnormals_once_and_handles_overflow() {
        // Canonical normals with a small exponent produce f64 subnormals.
        // Significand 2^63 at exponent 15309 is exactly 2^-1074.
        assert_eq!(extended_to_float(extended(1u64 << 63, 15309)).to_bits(), 1);
        // 1.5, 2.5 and 3.5 quanta sit on ties that round to even.
        assert_eq!(extended_to_float(extended(3u64 << 62, 15309)).to_bits(), 2);
        assert_eq!(extended_to_float(extended(5u64 << 61, 15310)).to_bits(), 2);
        assert_eq!(extended_to_float(extended(7u64 << 61, 15310)).to_bits(), 4);
        assert_eq!(extended_to_float(extended(1 << 63, 1000)).to_bits(), 0);
        let negative_zero = extended(0, 0x8000);
        assert_eq!(extended_to_float(negative_zero).to_bits(), 1 << 63);
        // 2^1024 overflows to infinity.
        let overflow = extended(u64::MAX, 17407);
        assert_eq!(extended_to_float(overflow), f64::INFINITY);
        assert_eq!(
            extended_to_float(extended(u64::MAX, 0x8000 | 17407)),
            f64::NEG_INFINITY
        );
    }

    #[test]
    fn currency_uses_the_exact_integer_ratio() {
        let value = currency_to_float(9_223_372_036_854_775_296);
        assert_eq!(value, 922_337_203_685_477.5);
        assert_eq!(currency_to_float(12500), 1.25);
        assert_eq!(currency_to_float(-12500), -1.25);
        assert_eq!(currency_to_float(1), 0.0001);
        assert_eq!(currency_to_float(0), 0.0);
        assert_eq!(currency_to_float(i64::MIN).to_bits(), 0xc30a_36e2_eb1c_432d);
        assert!(currency_to_float(-1).is_sign_negative());
    }

    #[test]
    fn child_position_rejects_non_integer_values() {
        let mut data = DFM_SIGNATURE.to_vec();
        data.extend_from_slice(&[0xf2, 6, 1, b'7']);
        let mut budget = Budget::default();
        let mut reader = DfmReader::new(&data, &mut budget);
        assert!(reader.read_object(0).is_err());

        // A control character in a string child position must not reach the
        // text serializer.
        let mut data = DFM_SIGNATURE.to_vec();
        data.extend_from_slice(&[0xf2, 6, 1, 0x01]);
        let mut budget = Budget::default();
        let mut reader = DfmReader::new(&data, &mut budget);
        assert!(reader.read_object(0).is_err());
    }

    #[test]
    fn python_float_repr_normalizes_exponents() {
        assert_eq!(python_float_repr(1.0), "1.0");
        assert_eq!(python_float_repr(1.5), "1.5");
        assert_eq!(python_float_repr(1e20), "1e+20");
        assert_eq!(python_float_repr(1e-5), "1e-05");
        assert_eq!(python_float_repr(-0.0), "-0.0");
        assert_eq!(python_float_repr(f64::INFINITY), "inf");
        assert_eq!(python_float_repr(f64::NEG_INFINITY), "-inf");
        assert_eq!(python_float_repr(f64::NAN), "nan");
    }

    /// Values between two shortest texts equally near, and powers of two whose
    /// exact digits are another number, with the `repr` of Python 3.
    #[test]
    fn the_last_digit_of_a_float_is_that_of_python() {
        for (value, text) in [
            (2f64.powi(-25), "2.9802322387695312e-08"),
            (-(2f64.powi(-25)), "-2.9802322387695312e-08"),
            (2f64.powi(-44), "5.684341886080802e-14"),
            (2f64.powi(-24), "5.960464477539063e-08"),
            (2f64.powi(89), "6.189700196426902e+26"),
            (0.1, "0.1"),
            (1.0 / 3.0, "0.3333333333333333"),
            (0.0001, "0.0001"),
            (123_456_789.125, "123456789.125"),
            (9_007_199_254_740_993.0, "9007199254740992.0"),
            (1e22, "1e+22"),
            (5e-324, "5e-324"),
            (f64::MAX, "1.7976931348623157e+308"),
            (-f64::MIN_POSITIVE, "-2.2250738585072014e-308"),
        ] {
            assert_eq!(python_float_repr(value), text);
        }
        for exponent in -1074..=1023 {
            for value in [2f64.powi(exponent), 3.0 * 2f64.powi(exponent)] {
                let text = python_float_repr(value);
                assert!(text.len() <= FLOAT_BYTES);
                assert_eq!(text.parse(), Ok(value), "{text}");
            }
        }
    }

    #[test]
    fn reads_integer_float_string_and_binary_values() {
        assert!(matches!(value(&[2, 0xff]), Ok(DfmValue::Int(-1))));
        assert!(matches!(value(&[3, 0xff, 0xff]), Ok(DfmValue::Int(-1))));
        assert!(matches!(
            value(&[4, 0xff, 0xff, 0xff, 0xff]),
            Ok(DfmValue::Int(-1))
        ));
        assert!(
            matches!(value(&[15, 0, 0, 0x80, 0x3f]), Ok(DfmValue::Float(v)) if (v - 1.0).abs() < 1e-12)
        );
        assert!(matches!(
            value(&[16, 0xd4, 0x30, 0, 0, 0, 0, 0, 0]),
            Ok(DfmValue::Currency(12500))
        ));
        assert!(matches!(value(&[8]), Ok(DfmValue::Ident(v)) if v == "False"));
        assert!(matches!(value(&[7, 3, b'n', b'i', b'l']), Ok(DfmValue::Ident(v)) if v == "nil"));
        assert!(
            matches!(value(&[12, 2, 0, 0, 0, b'A', 0x96]), Ok(DfmValue::Str(v)) if v == "A\u{2013}")
        );
        assert!(
            matches!(value(&[10, 2, 0, 0, 0, 0xaa, 0xbb]), Ok(DfmValue::Binary(v)) if v == [0xaa, 0xbb])
        );
    }

    #[test]
    fn reads_sets_lists_and_collections() {
        let set = value(&[11, 1, b'a', 0]).unwrap();
        assert!(matches!(set, DfmValue::Set(names) if names == ["a"]));
        let list = value(&[1, 2, 3, 0]).unwrap();
        assert!(matches!(list, DfmValue::List(items) if items.len() == 1));
        let collection = value(&[14, 2, 1, 1, 1, b'T', 12, 1, 0, 0, 0, b'X', 0, 0]).unwrap();
        let DfmValue::Collection(items) = collection else {
            panic!("expected collection")
        };
        assert_eq!(items.len(), 1);
        assert_eq!(items[0].index, Some(1));
        assert_eq!(items[0].props.len(), 1);
        assert_eq!(items[0].props[0].name, "T");
    }

    #[test]
    fn rejects_deeply_nested_real_objects_and_lists() {
        let mut objects = DFM_SIGNATURE.to_vec();
        for _ in 0..66 {
            objects.extend_from_slice(&[1, b'A', 0, 0]);
        }
        objects.extend(std::iter::repeat_n(0u8, 66));
        let mut budget = Budget::default();
        let mut reader = DfmReader::new(&objects, &mut budget);
        assert!(reader.read_object(0).is_err());

        let mut lists = DFM_SIGNATURE.to_vec();
        lists.extend(std::iter::repeat_n(1u8, 66));
        lists.extend(std::iter::repeat_n(0u8, 66));
        let mut budget = Budget::default();
        let mut reader = DfmReader::new(&lists, &mut budget);
        assert!(reader.read_value(0).is_err());
    }

    /// Objects, and lists, are read down to 64 levels under the first one.
    #[test]
    fn nesting_is_read_up_to_64_levels() {
        for (deepest, read) in [(63, true), (64, true), (65, false)] {
            // An object of class `A` with `deepest` more inside one another.
            let mut objects = DFM_SIGNATURE.to_vec();
            for _ in 0..=deepest {
                objects.extend_from_slice(&[1, b'A', 0, 0]);
            }
            objects.extend(std::iter::repeat_n(0u8, deepest + 1));
            let mut budget = Budget::default();
            let mut reader = DfmReader::new(&objects, &mut budget);
            assert_eq!(reader.read_object(0).is_ok(), read, "object {deepest}");

            // A list with `deepest` more inside one another.
            let mut lists = DFM_SIGNATURE.to_vec();
            lists.extend(std::iter::repeat_n(1u8, deepest + 1));
            lists.extend(std::iter::repeat_n(0u8, deepest + 1));
            let mut budget = Budget::default();
            let mut reader = DfmReader::new(&lists, &mut budget);
            assert_eq!(reader.read_value(0).is_ok(), read, "list {deepest}");
        }
    }

    #[test]
    fn rejects_unknown_types_truncation_and_excess_depth() {
        let unknown = value(&[99]);
        assert!(unknown.unwrap_err().contains("unknown value type 99"));
        let truncated = value(&[7, 5, b'a']);
        assert!(truncated.unwrap_err().contains("truncated"));
        let mut data = DFM_SIGNATURE.to_vec();
        data.extend_from_slice(&[7, 1, b'x']);
        let mut budget = Budget::default();
        let mut reader = DfmReader::new(&data, &mut budget);
        assert!(reader.read_value(MAX_DEPTH + 1).is_err());
        assert!(reader.read_object(MAX_DEPTH + 1).is_err());
    }
}

#[cfg(test)]
mod serializer_tests {
    use super::*;
    use crate::Limits;

    fn sample_object() -> DfmObject<'static> {
        let binary: &'static [u8] = &[1, 2, 3];
        DfmObject {
            flags: 0,
            child_pos: Some(2),
            class: "TForm".to_owned(),
            name: "Form1".to_owned(),
            props: vec![
                DfmProp {
                    name: "Left".to_owned(),
                    value: DfmValue::Int(8),
                },
                DfmProp {
                    name: "Caption".to_owned(),
                    value: DfmValue::Str("a'b".to_owned()),
                },
                DfmProp {
                    name: "Flag".to_owned(),
                    value: DfmValue::Ident("True".to_owned()),
                },
                DfmProp {
                    name: "Big".to_owned(),
                    value: DfmValue::Float(1e20),
                },
                DfmProp {
                    name: "NegativeZero".to_owned(),
                    value: DfmValue::Float(-0.0),
                },
                DfmProp {
                    name: "Infinity".to_owned(),
                    value: DfmValue::Float(f64::INFINITY),
                },
                DfmProp {
                    name: "Extended".to_owned(),
                    value: DfmValue::Extended {
                        raw: [0; 10],
                        value: 1.0,
                    },
                },
                DfmProp {
                    name: "Currency".to_owned(),
                    value: DfmValue::Currency(12500),
                },
                DfmProp {
                    name: "Names".to_owned(),
                    value: DfmValue::Set(vec!["a".to_owned(), "b".to_owned()]),
                },
                DfmProp {
                    name: "Blob".to_owned(),
                    value: DfmValue::Binary(binary),
                },
                DfmProp {
                    name: "Items".to_owned(),
                    value: DfmValue::Collection(vec![DfmItem {
                        index: None,
                        props: vec![DfmProp {
                            name: "Title".to_owned(),
                            value: DfmValue::Str("Customer".to_owned()),
                        }],
                    }]),
                },
            ],
            children: vec![],
        }
    }

    #[test]
    fn text_serializer_matches_dfm_layout() {
        let form = DfmForm {
            resource: "FORM1".to_owned(),
            size: 10,
            object: Some(sample_object()),
            error: None,
        };
        let mut budget = Budget::default();
        let lines = text_lines(&form, true, &mut budget).unwrap();
        let text = lines.join("\n");
        assert!(text.starts_with("object Form1: TForm [2]\n"));
        assert!(text.contains("  Caption = 'a''b'"));
        assert!(text.contains("  Flag = True"));
        assert!(text.contains("  Big = 1e+20"));
        assert!(text.contains("  NegativeZero = -0.0"));
        assert!(text.contains("  Infinity = inf"));
        assert!(text.contains("  Extended = 1.0"));
        assert!(text.contains("  Currency = 1.25"));
        assert!(text.contains("  Names = [a, b]"));
        assert!(text.contains("  Blob = {3 bytes of binary data}"));
        assert!(text.contains("  Items = <\n    item\n      Title = 'Customer'\n    end>"));
        assert!(!text.contains("Left ="));
    }

    #[test]
    fn no_geometry_does_not_recurse_into_lists() {
        let object = DfmObject {
            flags: 0,
            child_pos: None,
            class: "T".to_owned(),
            name: "N".to_owned(),
            props: vec![
                DfmProp {
                    name: "Left".to_owned(),
                    value: DfmValue::Int(1),
                },
                DfmProp {
                    name: "Values".to_owned(),
                    value: DfmValue::List(vec![DfmValue::Collection(vec![DfmItem {
                        index: None,
                        props: vec![DfmProp {
                            name: "Left".to_owned(),
                            value: DfmValue::Int(2),
                        }],
                    }])]),
                },
            ],
            children: vec![],
        };
        let form = DfmForm {
            resource: "R".to_owned(),
            size: 1,
            object: Some(object),
            error: None,
        };
        let mut budget = Budget::default();
        let text = text_lines(&form, true, &mut budget).unwrap().join("\n");
        assert!(!text.contains("  Left = 1"));
        assert!(text.contains("Left = 2"));
        let mut budget = Budget::default();
        let json = json_form(&form, true, &mut budget).unwrap();
        assert!(!json.contains("\"Left\":1"));
        assert!(json.contains("\"Left\":2"));
    }

    #[test]
    fn json_duplicate_props_keep_first_position_and_last_value() {
        let object = DfmObject {
            flags: 0,
            child_pos: None,
            class: "T".to_owned(),
            name: "N".to_owned(),
            props: vec![
                DfmProp {
                    name: "Name".to_owned(),
                    value: DfmValue::Str("first".to_owned()),
                },
                DfmProp {
                    name: "Other".to_owned(),
                    value: DfmValue::Int(2),
                },
                DfmProp {
                    name: "Name".to_owned(),
                    value: DfmValue::Str("last".to_owned()),
                },
            ],
            children: vec![],
        };
        let form = DfmForm {
            resource: "R".to_owned(),
            size: 1,
            object: Some(object),
            error: None,
        };
        let mut budget = Budget::default();
        let json = json_form(&form, false, &mut budget).unwrap();
        assert!(json.contains("\"props\":{\"Name\":\"last\",\"Other\":2}"));
    }

    fn small_budget(memory_bytes: u64) -> Budget {
        Budget::new(Limits {
            memory_bytes,
            work: u64::MAX,
            ..Limits::default()
        })
    }

    #[test]
    fn text_helpers_fail_inside_their_buffers() {
        let long = "\u{1f600}".repeat(400);
        let mut budget = small_budget(64);
        assert!(valid_ident(&long, &mut budget).is_err());
        let mut budget = small_budget(64);
        assert!(dfm_quote(&long, &mut budget).is_err());
        let mut budget = small_budget(64);
        assert!(indent_string(&mut budget, 10_000).is_err());
        let mut budget = small_budget(64);
        assert!(
            format_line(&mut budget, 10_000, |out| {
                out.push('x');
                Ok(())
            })
            .is_err()
        );
    }

    #[test]
    fn text_serializer_fails_during_a_large_value() {
        let object = DfmObject {
            flags: 0,
            child_pos: Some(7),
            class: "T".to_owned(),
            name: "N".to_owned(),
            props: vec![DfmProp {
                name: "Caption".to_owned(),
                value: DfmValue::Str("x".repeat(100_000)),
            }],
            children: vec![],
        };
        let form = DfmForm {
            resource: "R".to_owned(),
            size: 1,
            object: Some(object),
            error: None,
        };
        let mut budget = small_budget(512);
        assert!(text_lines(&form, false, &mut budget).is_err());

        let names = (0..2_000)
            .map(|index| format!("name{index}"))
            .collect::<Vec<_>>();
        let mut budget = small_budget(256);
        assert!(value_lines(&DfmValue::Set(names), 0, false, &mut budget).is_err());
    }

    #[test]
    fn serializer_stops_when_the_memory_budget_is_exhausted() {
        let form = DfmForm {
            resource: "R".to_owned(),
            size: 1,
            object: Some(sample_object()),
            error: None,
        };
        let mut budget = Budget::new(Limits {
            memory_bytes: 1,
            work: u64::MAX,
            ..Limits::default()
        });
        assert!(text_lines(&form, false, &mut budget).is_err());
        let mut budget = Budget::new(Limits {
            memory_bytes: 1,
            work: u64::MAX,
            ..Limits::default()
        });
        assert!(json_form(&form, false, &mut budget).is_err());
    }

    #[test]
    fn json_many_props_are_serialized_once() {
        let prefix = "A".repeat(64);
        let props = (0..2000)
            .map(|index| DfmProp {
                name: format!("{prefix}{index}"),
                value: DfmValue::Int(index),
            })
            .collect::<Vec<_>>();
        let object = DfmObject {
            flags: 0,
            child_pos: None,
            class: "T".to_owned(),
            name: "N".to_owned(),
            props,
            children: vec![],
        };
        let form = DfmForm {
            resource: "R".to_owned(),
            size: 1,
            object: Some(object),
            error: None,
        };
        let mut budget = Budget::default();
        let json = json_form(&form, false, &mut budget).unwrap();
        assert!(json.contains("\"A"));
        assert!(json.contains("1999\":1999"));
        assert!(json.len() > 2000 * 64);
    }

    #[test]
    fn json_serializer_keeps_types_and_nonfinite_strings() {
        let form = DfmForm {
            resource: "FORM1".to_owned(),
            size: 10,
            object: Some(sample_object()),
            error: None,
        };
        let mut budget = Budget::default();
        let json = json_form(&form, true, &mut budget).unwrap();
        assert!(!json.contains("\"Left\""));
        assert!(json.contains("\"Big\":1e+20"));
        assert!(json.contains("\"NegativeZero\":-0.0"));
        assert!(json.contains("\"Infinity\":\"inf\""));
        assert!(json.contains("\"Extended\":1.0"));
        assert!(json.contains("\"Currency\":1.25"));
        assert!(json.contains("\"Names\":[\"a\",\"b\"]"));
        assert!(json.contains("\"Blob\":{\"binary\":3}"));
        assert!(json.contains("\"Items\":[{\"index\":null,\"props\":{\"Title\":\"Customer\"}}]"));
    }
}

#[cfg(test)]
mod memory_tests {
    use super::{DfmProp, DfmValue, json_props};
    use crate::{Budget, Limits, test_alloc};

    #[test]
    fn the_positions_of_the_properties_are_charged_before_they_are_kept() {
        // Sizes around each growth of a table, up to 14,337.
        for size in [
            1, 2, 3, 4, 7, 8, 14, 15, 28, 29, 56, 57, 112, 113, 224, 225, 448, 449, 896, 897,
            1_792, 1_793, 3_584, 3_585, 7_168, 7_169, 14_336, 14_337,
        ] {
            let props: Vec<_> = (0..size)
                .map(|at| DfmProp {
                    name: format!("p{at}"),
                    value: DfmValue::Int(1),
                })
                .collect();
            let mut budget = Budget::new(Limits {
                memory_bytes: u64::MAX,
                work: u64::MAX,
                ..Limits::default()
            });
            let mut out = String::new();
            test_alloc::start_following_budget();
            json_props(&mut out, &props, false, &mut budget).unwrap();
            let report = test_alloc::stop();
            assert!(report.worst_excess <= 0, "{size} {report:?}");
        }
    }
}
