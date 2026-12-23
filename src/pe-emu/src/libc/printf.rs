//! `printf` into the memory of the guest.
//!
//! The format is read as the state machine of the CRT reads it, so that a malformed one gives the same text. The output
//! goes to the guest block by block, and nothing larger than a block is built on the host.

use super::float::{self, Style};
use super::memory::{self, BLOCK, Cursor, bytes, offset, word};
use super::secure::{EINVAL, ERANGE, reject};
use super::{Crt, Guest, Stop, Value, errno_at, int, set_errno};

/// The longest text one call may write or count.
const MAX_OUTPUT: u64 = 16 << 20;
const MAX_FORMAT: u64 = 1 << 20;

const LEGACY_TERMINATION: u64 = 1;
const STANDARD_SNPRINTF: u64 = 2;
const LEGACY_WIDE_SPECIFIERS: u64 = 4;
const MSVCRT_COMPATIBILITY: u64 = 8;
const THREE_DIGIT_EXPONENTS: u64 = 16;
const STANDARD_ROUNDING: u64 = 32;
/// The `errno` of a wide character without a byte.
const EILSEQ: u32 = 42;

/// What a function does when the text doesn't fit, and where it puts the NUL.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Mode {
    /// `sprintf`.
    Unlimited,
    /// `_snprintf`, no NUL when the text fills the buffer exactly, and -1 when it is longer.
    Truncate,
    /// C99 `snprintf`, always terminated, returning the length of the whole text.
    Standard,
    /// The universal CRT without either option, always terminated, returning -2 when the text didn't fit.
    Checked,
}

enum Halt {
    /// The buffer is full and the function stops there.
    Full,
    /// A wide character has no byte in the "C" locale, or is the one that an older runtime takes for an error. Or a
    /// NUL is to become a wide character.
    Unmappable,
    /// A format that the bounds checked functions reject.
    Invalid,
    Stop(Stop),
}

/// What `size` made of a character that is not a conversion.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Prefix {
    Size,
    /// A letter that the CRT writes on purpose when no conversion follows it.
    Literal,
    /// Anything else is written too, but the bounds checked functions reject it.
    Unknown,
}

impl From<Stop> for Halt {
    fn from(stop: Stop) -> Halt {
        Halt::Stop(stop)
    }
}

fn too_long() -> Stop {
    Stop::Refused(format!(
        "printf would write more than {} MiB",
        MAX_OUTPUT >> 20
    ))
}

/// The output, of which the first `room` characters go to the guest.
struct Sink {
    at: u64,
    /// Bytes of a character, 1 or 2.
    width: usize,
    room: u64,
    /// Whether to go on counting after the room is used up.
    counting: bool,
    /// Whether writing U+FFFF ends the call, as `msvcr` takes the `WEOF` it gets back for a failure.
    stops_at_weof: bool,
    /// Whether a string is copied to the buffer as one block, as the universal CRT does, or a character at a time.
    block_copy: bool,
    total: u64,
    pending: Vec<u8>,
    flushed: u64,
}

impl Sink {
    /// Takes `length` more characters of output and returns how many of them are to be stored.
    fn accept(&mut self, length: u64) -> Result<u64, Stop> {
        let fit = self.room.saturating_sub(self.total).min(length);
        let total = self.total.saturating_add(length);
        if total.min(self.room) > MAX_OUTPUT || self.counting && total > MAX_OUTPUT {
            return Err(too_long());
        }
        self.total = total;
        Ok(fit)
    }

    fn flush(&mut self, guest: &mut dyn Guest) -> Result<(), Stop> {
        if !self.pending.is_empty() {
            guest.write(offset(self.at, self.flushed)?, &self.pending)?;
            self.flushed += self.pending.len() as u64;
            self.pending.clear();
        }
        Ok(())
    }

    /// Stops the function when some of the last characters didn't fit and it doesn't go on counting.
    fn check(&self) -> Result<(), Halt> {
        if self.total > self.room && !self.counting {
            Err(Halt::Full)
        } else {
            Ok(())
        }
    }

    /// Keeps one character for the guest, and writes a block of them when there is one.
    fn push(&mut self, guest: &mut dyn Guest, unit: u16) -> Result<(), Stop> {
        let raw = unit.to_le_bytes();
        self.pending
            .extend_from_slice(raw.get(..self.width).unwrap_or_default());
        if self.pending.len() >= BLOCK {
            self.flush(guest)
        } else {
            Ok(())
        }
    }

    fn write(&mut self, guest: &mut dyn Guest, bytes: &[u8]) -> Result<(), Halt> {
        let fit = self.accept(bytes.len() as u64)?;
        for &byte in bytes.iter().take(fit as usize) {
            self.push(guest, byte.into())?;
        }
        self.check()
    }

    fn write_units(&mut self, guest: &mut dyn Guest, units: &[u16]) -> Result<(), Halt> {
        let weof = units
            .iter()
            .position(|&unit| unit == 0xFFFF && self.stops_at_weof);
        let units = weof.and_then(|at| units.get(..=at)).unwrap_or(units);
        let fit = self.accept(units.len() as u64)?;
        for &unit in units.iter().take(fit as usize) {
            self.push(guest, unit)?;
        }
        self.check()?;
        match weof {
            Some(_) => Err(Halt::Unmappable),
            None => Ok(()),
        }
    }

    fn repeat(&mut self, guest: &mut dyn Guest, byte: u8, count: u64) -> Result<(), Halt> {
        for _ in 0..self.accept(count)? {
            self.push(guest, byte.into())?;
        }
        self.check()
    }

    /// Writes `length` characters of `W` bytes of the guest, which the caller has already found there. A wide one
    /// above 255 has no narrow form and fails the whole call.
    ///
    /// The string can be the buffer itself, or a part of it. When the text written over it changes what is still to be
    /// read, the result is that of the CRT, which depends on how it copies.
    fn copy<const W: usize>(
        &mut self,
        guest: &mut dyn Guest,
        from: u64,
        length: u64,
    ) -> Result<(), Halt> {
        // What isn't in the guest yet can be what this reads
        self.flush(guest)?;
        let to = offset(self.at, self.flushed)?;
        let size = bytes::<W>(length)?;
        // A wider character also catches up with the ones after it, when they start this close
        let overwrites = from < to.saturating_add(size)
            && to < from.saturating_add(size)
            && (from < to || W < self.width);
        if overwrites && self.block_copy && W == self.width {
            let fit = bytes::<W>(self.accept(length)?)?;
            memory::copy(guest, to, from, fit)?;
            self.flushed += fit;
            return self.check();
        }
        let mut text = Cursor::new(from);
        for index in 0..length {
            let unit = if overwrites {
                self.flush(guest)?;
                Cursor::new(offset(from, bytes::<W>(index)?)?).unit::<W>(guest)?
            } else {
                text.unit::<W>(guest)?
            };
            if self.width == 1 && unit > 0xFF {
                set_errno(guest, EILSEQ)?;
                return Err(Halt::Unmappable);
            }
            // The high half of a character written over the next ones, which `mbtowc` doesn't convert
            if unit == 0 {
                return Err(Halt::Unmappable);
            }
            let fit = self.accept(1)?;
            if fit > 0 {
                self.push(guest, unit)?;
            }
            self.check()?;
            if unit == 0xFFFF && self.stops_at_weof {
                return Err(Halt::Unmappable);
            }
        }
        Ok(())
    }
}

/// The arguments in memory, as a `va_list` has them.
struct Arguments {
    at: u64,
}

impl Arguments {
    /// The next argument. A 64 bit one takes two slots on x86.
    fn next(&mut self, guest: &mut dyn Guest, wide: bool) -> Result<u64, Stop> {
        let mut raw = [0; 8];
        let pointer = guest.pointer_size().clamp(4, 8);
        let size = if wide { 8 } else { 4 };
        guest.read(self.at, raw.get_mut(..size).unwrap_or_default())?;
        self.at = offset(self.at, size.max(pointer) as u64)?;
        Ok(u64::from_le_bytes(raw))
    }

    fn pointer(&mut self, guest: &mut dyn Guest) -> Result<u64, Stop> {
        let wide = guest.pointer_size() == 8;
        self.next(guest, wide)
    }

    fn int(&mut self, guest: &mut dyn Guest) -> Result<i32, Stop> {
        Ok(self.next(guest, false)? as u32 as i32)
    }
}

/// A size prefix.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Size {
    Char,
    Short,
    Long,
    LongLong,
    Int32,
    Int64,
    Pointer,
    LongDouble,
    Wide,
    Text,
}

/// Everything between `%` and the conversion.
#[derive(Debug, Default)]
struct Spec {
    left: bool,
    plus: bool,
    space: bool,
    alternate: bool,
    zero: bool,
    width: i32,
    precision: Option<i32>,
    /// The universal CRT takes one size. The older runtimes add up the flags of every size.
    size: Option<Size>,
    short: bool,
    long: bool,
    quad: bool,
    int64: bool,
    wide: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum State {
    Normal,
    Percent,
    Flag,
    Width,
    Dot,
    Precision,
    Size,
}

struct Printer<'a> {
    guest: &'a mut dyn Guest,
    sink: Sink,
    /// Where the format is, to see that the text doesn't reach a part of it that is still to be read.
    format: u64,
    arguments: Arguments,
    crt: Crt,
    style: Style,
    /// Whether `%c` and `%s` take wide characters and `%C` and `%S` narrow ones.
    wide_first: bool,
    /// Whether a malformed format fails, as it does in the bounds checked functions.
    strict: bool,
    /// Whether a wide string that no longer fitted had a character without a byte further on.
    late_error: bool,
}

fn invalid() -> Halt {
    Halt::Stop(Stop::Refused(
        "the universal CRT rejects this printf format".into(),
    ))
}

/// Whether the byte names a conversion. `F` is one only for the universal CRT without the compatibility with
/// `msvcrt.dll`, and otherwise a size that changes nothing.
fn is_conversion(byte: u8, style: Style) -> bool {
    b"diouxXcCsSpneEfgGaAZ".contains(&byte) || byte == b'F' && !style.old_specials
}

impl Printer<'_> {
    fn print(&mut self, format: &[u16]) -> Result<(), Halt> {
        let mut spec = Spec::default();
        let mut state = State::Normal;
        let mut star = false;
        let mut rest = format;
        loop {
            self.check_format(format.len() - rest.len())?;
            let Some((&unit, tail)) = rest.split_first() else {
                break;
            };
            rest = tail;
            // Zero stands for every character that means nothing to the format
            let byte = u8::try_from(unit).unwrap_or(0);
            let flags = matches!(state, State::Percent | State::Flag);
            match byte {
                _ if state == State::Normal => {
                    if byte == b'%' {
                        (spec, state) = (Spec::default(), State::Percent);
                    } else {
                        self.sink.write_units(self.guest, &[unit])?;
                    }
                }
                b'-' | b'+' | b' ' | b'#' | b'0' if flags => {
                    match byte {
                        b'-' => spec.left = true,
                        b'+' => spec.plus = true,
                        b' ' => spec.space = true,
                        b'#' => spec.alternate = true,
                        _ => spec.zero = true,
                    }
                    state = State::Flag;
                }
                b'*' if flags => {
                    spec.width = self.arguments.int(self.guest)?;
                    if spec.width < 0 {
                        spec.left = true;
                        spec.width = spec.width.wrapping_neg();
                    }
                    (star, state) = (true, State::Width);
                }
                b'*' if state == State::Dot => {
                    spec.precision =
                        Some(self.arguments.int(self.guest)?).filter(|&precision| precision >= 0);
                    (star, state) = (true, State::Precision);
                }
                b'.' if flags || state == State::Width => {
                    (spec.precision, star, state) = (Some(0), false, State::Dot);
                }
                b'0'..=b'9' if flags || state == State::Width => {
                    spec.width = self.digit(spec.width, byte, &mut star)?;
                    state = State::Width;
                }
                b'0'..=b'9' if matches!(state, State::Dot | State::Precision) => {
                    let precision = self.digit(spec.precision.unwrap_or(-1), byte, &mut star)?;
                    spec.precision = Some(precision).filter(|&precision| precision >= 0);
                    state = State::Precision;
                }
                _ if is_conversion(byte, self.style) => {
                    // The bounds checked functions of `msvcrt.dll` have no hexadecimal floating point
                    if self.strict && self.crt == Crt::Msvcrt && matches!(byte, b'a' | b'A') {
                        return Err(Halt::Invalid);
                    }
                    self.convert(byte, &spec)?;
                    state = State::Normal;
                }
                _ => {
                    let prefix = self.size(byte, &mut rest, &mut spec)?;
                    state = if prefix == Prefix::Size {
                        State::Size
                    } else {
                        let percent = byte == b'%' && state == State::Percent;
                        if self.strict && prefix == Prefix::Unknown && !percent {
                            return Err(Halt::Invalid);
                        }
                        // Written as it is, which ends the conversion
                        self.sink.write_units(self.guest, &[unit])?;
                        State::Normal
                    };
                }
            }
        }
        if self.strict && state != State::Normal {
            return Err(Halt::Invalid);
        }
        Ok(())
    }

    /// The format is read all at once, and the CRT reads it as it writes. That differs when the format is where the
    /// text goes and the text reaches a character that the CRT has not read yet, the NUL included.
    fn check_format(&mut self, read: usize) -> Result<(), Halt> {
        let width = self.sink.width as u64;
        let unread = self
            .format
            .saturating_add((read as u64).saturating_mul(width));
        let written = self.sink.total.min(self.sink.room).saturating_mul(width);
        if unread >= self.sink.at && unread - self.sink.at < written {
            return Err(Halt::Stop(Stop::Refused(
                "printf would write over the part of its format that it has not read yet".into(),
            )));
        }
        Ok(())
    }

    /// One more digit of a width or a precision. The older runtimes let it wrap around, and it adds to a number
    /// that came from `*`. The universal CRT replaces that number and refuses one that doesn't fit.
    fn digit(&self, value: i32, byte: u8, star: &mut bool) -> Result<i32, Halt> {
        let digit = i32::from(byte - b'0');
        if self.style.old {
            return Ok(value.wrapping_mul(10).wrapping_add(digit));
        }
        let value = if std::mem::take(star) {
            0
        } else {
            value.max(0)
        };
        value
            .checked_mul(10)
            .and_then(|value| value.checked_add(digit))
            .ok_or_else(invalid)
    }

    /// Reads a size prefix that starts with `byte`, if it is one.
    fn size(&mut self, byte: u8, rest: &mut &[u16], spec: &mut Spec) -> Result<Prefix, Halt> {
        let old = self.style.old;
        let mut take = |text: &[u8]| {
            let found = rest.len() >= text.len()
                && rest
                    .iter()
                    .zip(text)
                    .all(|(&unit, &b)| unit == u16::from(b));
            if found {
                *rest = rest.get(text.len()..).unwrap_or_default();
            }
            found
        };
        let size = match byte {
            b'h' if old => {
                spec.short = true;
                return Ok(Prefix::Size);
            }
            b'h' => {
                if take(b"h") {
                    Size::Char
                } else {
                    Size::Short
                }
            }
            b'l' if take(b"l") => {
                spec.quad |= old;
                Size::LongLong
            }
            b'l' => {
                spec.long |= old;
                Size::Long
            }
            b'I' if take(b"64") => {
                spec.int64 |= old;
                Size::Int64
            }
            b'I' if take(b"32") => {
                spec.int64 &= !old;
                Size::Int32
            }
            // The older runtimes write an `I`, and `msvcrt.dll` a `z` or a `t`, that no integer conversion follows
            b'I' | b'z' | b't' if old => {
                let integer = rest
                    .first()
                    .is_some_and(|&next| u8::try_from(next).is_ok_and(|n| b"diouxX".contains(&n)));
                if byte != b'I' && self.crt != Crt::Msvcrt {
                    return Ok(Prefix::Unknown);
                }
                if !integer {
                    return Ok(Prefix::Literal);
                }
                spec.int64 = self.guest.pointer_size() == 8;
                return Ok(Prefix::Size);
            }
            b'j' if self.crt == Crt::Msvcrt => {
                spec.int64 = true;
                return Ok(Prefix::Size);
            }
            b'j' if old => return Ok(Prefix::Unknown),
            b'w' => {
                spec.wide |= old;
                Size::Wide
            }
            b'L' => Size::LongDouble,
            b'F' if self.style.old_specials => return Ok(Prefix::Size),
            b'N' if old => return Ok(Prefix::Size),
            // Written by the older runtimes when unknown to them, and by no runtime a size
            b'I' | b'z' | b't' => Size::Pointer,
            b'j' => Size::Int64,
            b'T' if !old => Size::Text,
            // A size of the old compilers that the universal CRT no longer takes
            b'N' => return Err(invalid()),
            _ => return Ok(Prefix::Unknown),
        };
        if !old && spec.size.replace(size).is_some() {
            return Err(invalid());
        }
        Ok(Prefix::Size)
    }

    /// Spaces before the text, zeros after its prefix and spaces after it, for a field of `length` bytes.
    fn padding(spec: &Spec, length: u64, zero: bool) -> (u64, u64, u64) {
        let pad = u64::try_from(spec.width)
            .unwrap_or(0)
            .saturating_sub(length);
        if spec.left {
            (0, 0, pad)
        } else if zero && spec.zero {
            (0, pad, 0)
        } else {
            (pad, 0, 0)
        }
    }

    /// Writes `prefix`, `leading` zeros, `body`, `trailing` zeros and `tail`, padded to the width.
    #[allow(clippy::too_many_arguments)]
    fn field(
        &mut self,
        spec: &Spec,
        prefix: &[u8],
        leading: u64,
        body: &[u8],
        trailing: u64,
        tail: &[u8],
        zero: bool,
    ) -> Result<(), Halt> {
        let fixed = (prefix.len() + body.len() + tail.len()) as u64;
        let length = fixed.saturating_add(leading).saturating_add(trailing);
        let (before, zeros, after) = Self::padding(spec, length, zero);
        self.sink.repeat(self.guest, b' ', before)?;
        self.sink.write(self.guest, prefix)?;
        self.sink
            .repeat(self.guest, b'0', zeros.saturating_add(leading))?;
        self.sink.write(self.guest, body)?;
        self.sink.repeat(self.guest, b'0', trailing)?;
        self.sink.write(self.guest, tail)?;
        self.sink.repeat(self.guest, b' ', after)
    }

    fn text(&mut self, spec: &Spec, bytes: &[u8]) -> Result<(), Halt> {
        self.field(spec, b"", 0, bytes, 0, b"", true)
    }

    fn convert(&mut self, conversion: u8, spec: &Spec) -> Result<(), Halt> {
        match conversion {
            b'd' | b'i' | b'u' | b'o' | b'x' | b'X' => self.integer(conversion, spec),
            b'p' => self.address(spec),
            b'c' | b'C' => self.character(conversion, spec),
            b's' | b'S' => self.string(conversion, spec),
            b'n' => Err(Halt::Stop(Stop::Refused(
                "printf %n is not supported, and it writes nothing".into(),
            ))),
            b'Z' => {
                if self.arguments.pointer(self.guest)? == 0 {
                    self.text(spec, b"(null)")
                } else {
                    Err(Halt::Stop(Stop::Refused(
                        "printf %Z is not supported".into(),
                    )))
                }
            }
            _ => self.float(conversion, spec),
        }
    }

    /// Bytes of an integer argument.
    fn integer_size(&mut self, spec: &Spec) -> Result<u32, Halt> {
        let pointer = self.guest.pointer_size().clamp(4, 8) as u32;
        if self.style.old {
            return Ok(if spec.quad || spec.int64 {
                8
            } else if spec.short {
                2
            } else {
                4
            });
        }
        Ok(match spec.size {
            Some(Size::Char) => 1,
            Some(Size::Short) => 2,
            None | Some(Size::Long | Size::Int32) => 4,
            Some(Size::LongLong | Size::Int64) => 8,
            Some(Size::Pointer) => pointer,
            Some(Size::LongDouble | Size::Wide | Size::Text) => return Err(invalid()),
        })
    }

    fn integer(&mut self, conversion: u8, spec: &Spec) -> Result<(), Halt> {
        let size = self.integer_size(spec)?;
        let raw = self.arguments.next(self.guest, size == 8)?;
        let unused = 64 - 8 * size;
        let signed = matches!(conversion, b'd' | b'i');
        let (negative, magnitude) = if signed {
            let value = ((raw << unused) as i64) >> unused;
            (value < 0, value.unsigned_abs())
        } else {
            (false, raw << unused >> unused)
        };
        let mut digits = match conversion {
            b'o' => format!("{magnitude:o}"),
            b'x' => format!("{magnitude:x}"),
            b'X' => format!("{magnitude:X}"),
            _ => magnitude.to_string(),
        };
        let precision = spec.precision.map(|precision| {
            let precision = u64::try_from(precision).unwrap_or(0);
            if self.style.old {
                precision.min(512)
            } else {
                precision
            }
        });
        if precision == Some(0) && magnitude == 0 {
            digits.clear();
        }
        let mut leading = precision.unwrap_or(1).saturating_sub(digits.len() as u64);
        if spec.alternate && conversion == b'o' && leading == 0 && !digits.starts_with('0') {
            leading = 1;
        }
        let prefix: &[u8] = match conversion {
            _ if negative => b"-",
            _ if signed && spec.plus => b"+",
            _ if signed && spec.space => b" ",
            b'x' if spec.alternate && magnitude != 0 => b"0x",
            b'X' if spec.alternate && magnitude != 0 => b"0X",
            _ => b"",
        };
        self.field(
            spec,
            prefix,
            leading,
            digits.as_bytes(),
            0,
            b"",
            precision.is_none(),
        )
    }

    /// `%p`, every hexadecimal digit of a pointer. Only the older runtimes put `0X` in front with `#`.
    fn address(&mut self, spec: &Spec) -> Result<(), Halt> {
        let value = self.arguments.pointer(self.guest)?;
        let width = 2 * self.guest.pointer_size().clamp(4, 8);
        let digits = format!("{value:0width$X}");
        let prefix: &[u8] = if self.style.old && spec.alternate && value != 0 {
            b"0X"
        } else {
            b""
        };
        self.field(spec, prefix, 0, digits.as_bytes(), 0, b"", false)
    }

    /// Whether `%c` or `%s` takes wide characters.
    fn is_wide(&self, conversion: u8, spec: &Spec) -> bool {
        let other = conversion.is_ascii_uppercase() != self.wide_first;
        if self.style.old {
            spec.long || spec.wide || other && !spec.short
        } else {
            match spec.size {
                Some(Size::Long | Size::Wide) => true,
                Some(Size::Short) => false,
                // `T` is the character of the function itself
                Some(Size::Text) => self.sink.width == 2,
                _ => other,
            }
        }
    }

    fn character(&mut self, conversion: u8, spec: &Spec) -> Result<(), Halt> {
        let value = self.arguments.int(self.guest)? as u32;
        let unit = if self.is_wide(conversion, spec) {
            value as u16
        } else {
            u16::from(value as u8)
        };
        // A wide character without a byte is left out, with its padding, and the call goes on
        if self.sink.width == 1 && unit > 0xFF {
            set_errno(self.guest, EILSEQ)?;
            return Ok(());
        }
        let (before, zeros, after) = Self::padding(spec, 1, true);
        self.sink.repeat(self.guest, b' ', before)?;
        self.sink.repeat(self.guest, b'0', zeros)?;
        self.sink.write_units(self.guest, &[unit])?;
        self.sink.repeat(self.guest, b' ', after)
    }

    fn string(&mut self, conversion: u8, spec: &Spec) -> Result<(), Halt> {
        let at = self.arguments.pointer(self.guest)?;
        let limit = spec
            .precision
            .and_then(|precision| u64::try_from(precision).ok());
        if at == 0 {
            let null: &[u8] = b"(null)";
            let shown = limit.map_or(null.len(), |limit| limit.min(null.len() as u64) as usize);
            return self.text(spec, null.get(..shown).unwrap_or(null));
        }
        let limit = limit.unwrap_or(u64::MAX);
        let wide = self.is_wide(conversion, spec);
        // The length is that of the string as the text before this left it
        self.sink.flush(self.guest)?;
        let length = if wide {
            memory::length::<2>(self.guest, at, limit)?
        } else {
            memory::length::<1>(self.guest, at, limit)?
        };
        let printed = self.fill_field(spec, at, length, wide);
        // The CRT goes on converting a wide string once the buffer is full, and still reports what has no byte
        if matches!(printed, Err(Halt::Full)) && wide && self.sink.width == 1 {
            let mut text = Cursor::new(at);
            for _ in 0..length {
                if text.unit::<2>(self.guest)? > 0xFF {
                    set_errno(self.guest, EILSEQ)?;
                    self.late_error = true;
                    break;
                }
            }
        }
        printed
    }

    /// The string of `length` characters at `at` with its padding.
    fn fill_field(&mut self, spec: &Spec, at: u64, length: u64, wide: bool) -> Result<(), Halt> {
        let (before, zeros, after) = Self::padding(spec, length, true);
        self.sink.repeat(self.guest, b' ', before)?;
        self.sink.repeat(self.guest, b'0', zeros)?;
        if wide {
            self.sink.copy::<2>(self.guest, at, length)?;
        } else {
            self.sink.copy::<1>(self.guest, at, length)?;
        }
        self.sink.repeat(self.guest, b' ', after)
    }

    fn float(&mut self, conversion: u8, spec: &Spec) -> Result<(), Halt> {
        let value = f64::from_bits(self.arguments.next(self.guest, true)?);
        let precision = spec
            .precision
            .and_then(|precision| u64::try_from(precision).ok());
        let number = float::render(value, conversion, precision, spec.alternate, self.style);
        let sign = if number.negative {
            "-"
        } else if spec.plus {
            "+"
        } else if spec.space {
            " "
        } else {
            ""
        };
        let prefix = format!("{sign}{}", number.radix);
        let zero = number.zero_padding;
        self.field(
            spec,
            prefix.as_bytes(),
            0,
            &number.body,
            number.zeros,
            &number.tail,
            zero,
        )
    }
}

/// What a call prints, and the kind of CRT that prints it.
#[derive(Debug, Clone, Copy)]
struct Request {
    crt: Crt,
    style: Style,
    /// Bytes of a character of the format and of the output, 1 or 2.
    width: usize,
    wide_first: bool,
    format: u64,
    arguments: u64,
}

/// How a print went.
struct Printed {
    total: u64,
    /// The buffer was too small and the function stopped there.
    full: bool,
    unmappable: bool,
    invalid: bool,
    late_error: bool,
}

/// Prints into the first `room` characters at `buffer`, going on to count the rest when `counting`. A `strict` print
/// rejects a malformed format.
fn print_into(
    guest: &mut dyn Guest,
    request: Request,
    buffer: u64,
    room: u64,
    counting: bool,
    strict: bool,
) -> Result<Printed, Stop> {
    let format = request.format;
    let length = if request.width == 2 {
        memory::length::<2>(guest, format, MAX_FORMAT + 1)?
    } else {
        memory::length::<1>(guest, format, MAX_FORMAT + 1)?
    };
    if length > MAX_FORMAT {
        return Err(Stop::Refused(format!(
            "the printf format is longer than {MAX_FORMAT} characters"
        )));
    }
    let mut raw = vec![0; length as usize * request.width];
    guest.read(format, &mut raw)?;
    let text: Vec<u16> = raw
        .chunks(request.width)
        .map(|unit| {
            unit.iter()
                .rev()
                .fold(0, |value, &byte| value << 8 | u16::from(byte))
        })
        .collect();

    let old_wide = !matches!(request.crt, Crt::Msvcrt | Crt::Universal) && request.width == 2;
    let sink = Sink {
        at: buffer,
        width: request.width,
        room,
        counting,
        stops_at_weof: old_wide && buffer != 0,
        block_copy: request.crt == Crt::Universal,
        total: 0,
        pending: Vec::new(),
        flushed: 0,
    };
    let mut printer = Printer {
        guest,
        sink,
        format,
        arguments: Arguments {
            at: request.arguments,
        },
        crt: request.crt,
        style: request.style,
        wide_first: request.wide_first,
        strict,
        late_error: false,
    };
    let halt = match printer.print(&text) {
        Ok(()) => None,
        Err(Halt::Stop(stop)) => return Err(stop),
        Err(halt) => Some(halt),
    };
    let Printer {
        guest,
        mut sink,
        late_error,
        ..
    } = printer;
    sink.flush(guest)?;
    Ok(Printed {
        total: sink.total,
        full: matches!(halt, Some(Halt::Full)),
        unmappable: matches!(halt, Some(Halt::Unmappable)),
        invalid: matches!(halt, Some(Halt::Invalid)),
        late_error,
    })
}

/// Writes the NUL at the character `at` of the buffer.
fn terminate(guest: &mut dyn Guest, request: Request, buffer: u64, at: u64) -> Result<(), Stop> {
    let from = at
        .checked_mul(request.width as u64)
        .ok_or(Stop::BadPointer(buffer))?;
    guest.write(
        offset(buffer, from)?,
        [0; 2].get(..request.width).unwrap_or_default(),
    )
}

/// The functions that are not bounds checked, and the printing of the bounds checked ones of the universal CRT, which
/// are the only ones with a `strict` format.
fn run(
    guest: &mut dyn Guest,
    request: Request,
    buffer: u64,
    count: u64,
    mode: Mode,
    strict: bool,
) -> Result<(i32, Printed), Stop> {
    // A NULL buffer with no room asks for the length of the text
    if request.format == 0 || buffer == 0 && (mode == Mode::Unlimited || count != 0) {
        return Err(Stop::BadPointer(0));
    }
    let room = match mode {
        _ if buffer == 0 => 0,
        Mode::Unlimited => u64::MAX,
        Mode::Truncate | Mode::Standard | Mode::Checked => count,
    };
    let counting = buffer == 0 || mode == Mode::Standard;
    let printed = print_into(guest, request, buffer, room, counting, strict)?;
    let Printed {
        total,
        full,
        unmappable,
        ..
    } = printed;

    let used = total.min(room);
    let result = if unmappable {
        -1
    } else {
        i32::try_from(total).unwrap_or(-1)
    };
    if buffer == 0 {
        return Ok((result, printed));
    }
    let mut end = |at: u64| terminate(guest, request, buffer, at);
    let result = match mode {
        Mode::Unlimited => {
            end(total)?;
            result
        }
        Mode::Truncate => {
            if used < count {
                end(used)?;
            }
            if full { -1 } else { result }
        }
        Mode::Standard => {
            if count > 0 {
                // What was written before a failure stays, after a NUL in the first character
                end(if unmappable { 0 } else { used.min(count - 1) })?;
            }
            result
        }
        Mode::Checked if count == 0 => -1,
        Mode::Checked if full || total == count => {
            end(count - 1)?;
            -2
        }
        Mode::Checked => {
            end(total)?;
            result
        }
    };
    // The older runtimes report a text that leaves no room for the NUL
    if request.crt != Crt::Universal && mode == Mode::Truncate && total >= count {
        set_errno(guest, ERANGE)?;
    }
    Ok((result, printed))
}

/// The buffer of a bounds checked print, of `size` characters.
#[derive(Debug, Clone, Copy)]
struct Room {
    buffer: u64,
    size: u64,
    /// The count of the `snprintf_s` family, which allows the text to be cut.
    most: Option<u64>,
    /// The termination option of the universal CRT.
    mode: Mode,
    name: &'static str,
}

/// `_TRUNCATE`, the largest `size_t`, which cuts to the size of the buffer.
fn truncate_all(guest: &dyn Guest) -> u64 {
    u64::MAX >> (64 - 8 * guest.pointer_size().clamp(4, 8))
}

fn too_small(request: Request, room: Room) -> String {
    let bytes = room.size.saturating_mul(request.width as u64);
    let Room { buffer, name, .. } = room;
    format!("{name}, the {bytes} bytes at {buffer:#x} are too few for the text")
}

/// A bounds checked print.
fn secure(guest: &mut dyn Guest, request: Request, room: Room) -> Result<Value, Stop> {
    let Room {
        buffer,
        size,
        most,
        name,
        ..
    } = room;
    if buffer == 0 && size == 0 && most == Some(0) {
        return Ok(int(0));
    }
    if request.format == 0 || buffer == 0 || size == 0 {
        return reject(guest, request.crt, EINVAL, -1, || {
            format!("{name}, the buffer or the format is NULL, or the size is 0")
        });
    }
    if request.crt == Crt::Universal {
        secure_universal(guest, request, room)
    } else {
        secure_old(guest, request, room)
    }
}

/// The universal CRT prints as its other functions do, with the termination option, and then looks at the result.
fn secure_universal(guest: &mut dyn Guest, request: Request, room: Room) -> Result<Value, Stop> {
    let Room {
        buffer,
        size,
        most,
        mode,
        name,
    } = room;
    let cut = most.filter(|&most| most < size);
    let count = cut.map_or(size, |most| most + 1);
    let (result, printed) = run(guest, request, buffer, count, mode, true)?;
    let end = |guest: &mut dyn Guest, at| terminate(guest, request, buffer, at);
    if printed.invalid {
        end(guest, 0)?;
        return reject(guest, request.crt, EINVAL, -1, || {
            format!("{name}, the format is not valid")
        });
    }
    if cut.is_some() {
        // A text that is longer than the count is cut there
        if result < 0 && result != -2 {
            end(guest, 0)?;
        }
        return Ok(int(result.max(-1)));
    }
    if most.is_some() {
        end(guest, size - 1)?;
    }
    if result >= 0 {
        return Ok(int(result));
    }
    if result == -2 && most == Some(truncate_all(guest)) {
        return Ok(int(-1));
    }
    end(guest, 0)?;
    if result == -2 {
        return reject(guest, request.crt, ERANGE, -1, || too_small(request, room));
    }
    Ok(int(-1))
}

/// `msvcrt.dll` and `msvcr`.
fn secure_old(guest: &mut dyn Guest, request: Request, room: Room) -> Result<Value, Stop> {
    let Room {
        buffer,
        size,
        most,
        name,
        ..
    } = room;
    let crt = request.crt;
    let largest = truncate_all(guest);
    let cut = most.filter(|&most| most < size);
    let limit = cut.unwrap_or(size - 1);
    let mut before = [0; 4];
    guest.read(errno_at(guest)?, &mut before)?;
    // One character more than fits, so a bad format right after the text is still seen
    let printed = print_into(guest, request, buffer, limit + 1, false, true)?;
    let end = |guest: &mut dyn Guest, at| terminate(guest, request, buffer, at);
    if printed.unmappable || printed.invalid {
        end(guest, 0)?;
        end(guest, most.map_or(size - 1, |most| most.min(size - 1)))?;
        if printed.invalid {
            return reject(guest, crt, EINVAL, -1, || {
                format!("{name}, the format is not valid")
            });
        }
        return Ok(int(-1));
    }
    if printed.full || printed.total > limit {
        end(guest, limit)?;
        if cut.is_some() || most == Some(largest) {
            // Cutting on purpose is no error, so `msvcr` puts back the errno from before the call. `msvcrt.dll`
            // reports it instead, and its wide function only a text that is a single character too long
            let one_over = !printed.full && printed.total == limit + 1;
            if !printed.late_error {
                if crt != Crt::Msvcrt {
                    set_errno(guest, u32::from_le_bytes(before))?;
                } else if request.width == 1 || one_over {
                    set_errno(guest, ERANGE)?;
                }
            }
            return Ok(int(-1));
        }
        end(guest, 0)?;
        return reject(guest, crt, ERANGE, -1, || too_small(request, room));
    }
    end(guest, printed.total)?;
    // Where a second NUL goes, which `msvcrt.dll` writes in every case
    let second = if crt == Crt::Msvcrt {
        Some(most.map_or(size - 1, |most| most.min(size - 1)))
    } else {
        most.filter(|&most| most >= size).map(|_| size - 1)
    };
    if let Some(at) = second.filter(|&at| at != largest - 1) {
        end(guest, at)?;
    }
    Ok(int(i32::try_from(printed.total).unwrap_or(-1)))
}

/// The style of the runtimes before the universal CRT, which take no options.
const OLD: Style = Style {
    old: true,
    old_specials: true,
    three_digit_exponent: true,
    rounding: None,
};

/// The style of the universal CRT.
fn universal(guest: &dyn Guest, options: u64) -> Style {
    Style {
        old: false,
        old_specials: options & MSVCRT_COMPATIBILITY != 0,
        three_digit_exponent: options & THREE_DIGIT_EXPONENTS != 0,
        rounding: (options & STANDARD_ROUNDING != 0).then(|| guest.rounding()),
    }
}

/// The request of a function by name, whose format is the argument `index`. Those of the universal CRT are in the
/// program, which gives its options to the DLL.
fn exported<const W: usize>(
    guest: &mut dyn Guest,
    crt: Crt,
    index: usize,
    list: bool,
) -> Result<Request, Stop> {
    let format = word(guest, index)?;
    let arguments = if list {
        word(guest, index + 1)?
    } else {
        guest.rest(index + 1)?
    };
    let (style, wide_first) = if crt == Crt::Universal {
        let options = guest.print_options()?;
        let wide_first = options & LEGACY_WIDE_SPECIFIERS != 0;
        (universal(guest, options), wide_first)
    } else {
        (OLD, true)
    };
    Ok(Request {
        crt,
        style,
        width: W,
        wide_first: W == 2 && wide_first,
        format,
        arguments,
    })
}

/// `sprintf` and `swprintf`, and with `LIST` the forms that take a `va_list`.
pub(super) fn sprintf<const W: usize, const LIST: bool>(
    guest: &mut dyn Guest,
    crt: Crt,
) -> Result<Value, Stop> {
    let buffer = word(guest, 0)?;
    let request = exported::<W>(guest, crt, 1, LIST)?;
    Ok(int(
        run(guest, request, buffer, 0, Mode::Unlimited, false)?.0
    ))
}

/// `_snprintf`, `_snwprintf` and their `va_list` forms.
pub(super) fn snprintf<const W: usize, const LIST: bool>(
    guest: &mut dyn Guest,
    crt: Crt,
) -> Result<Value, Stop> {
    let (buffer, count) = (word(guest, 0)?, word(guest, 1)?);
    let request = exported::<W>(guest, crt, 2, LIST)?;
    Ok(int(run(
        guest,
        request,
        buffer,
        count,
        Mode::Truncate,
        false,
    )?
    .0))
}

/// `snprintf` and `vsnprintf` of C99, which always end the text and return the length that all of it would have.
pub(super) fn standard<const LIST: bool>(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    let (buffer, count) = (word(guest, 0)?, word(guest, 1)?);
    let request = exported::<1>(guest, crt, 2, LIST)?;
    Ok(int(run(
        guest,
        request,
        buffer,
        count,
        Mode::Standard,
        false,
    )?
    .0))
}

/// The name of a bounds checked function, by the width of its characters.
const fn named<const W: usize>(narrow: &'static str, wide: &'static str) -> &'static str {
    if W == 1 { narrow } else { wide }
}

pub(super) fn sprintf_s<const W: usize, const LIST: bool>(
    guest: &mut dyn Guest,
    crt: Crt,
) -> Result<Value, Stop> {
    let (buffer, size) = (word(guest, 0)?, word(guest, 1)?);
    let request = exported::<W>(guest, crt, 2, LIST)?;
    let room = Room {
        buffer,
        size,
        most: None,
        mode: Mode::Checked,
        name: named::<W>("sprintf_s", "swprintf_s"),
    };
    secure(guest, request, room)
}

pub(super) fn snprintf_s<const W: usize, const LIST: bool>(
    guest: &mut dyn Guest,
    crt: Crt,
) -> Result<Value, Stop> {
    let (buffer, size, most) = (word(guest, 0)?, word(guest, 1)?, word(guest, 2)?);
    let request = exported::<W>(guest, crt, 3, LIST)?;
    let room = Room {
        buffer,
        size,
        most: Some(most),
        mode: Mode::Checked,
        name: named::<W>("_snprintf_s", "_snwprintf_s"),
    };
    secure(guest, request, room)
}

/// The arguments of the `__stdio_common` functions of the universal CRT, which take `options` in 64 bits, so two
/// slots on x86, then `sizes` more words before the format, the locale and the `va_list`. The locale is left alone,
/// since everything here is in the "C" locale.
fn common<const W: usize>(
    guest: &mut dyn Guest,
    sizes: usize,
) -> Result<(Request, u64, u64, u64), Stop> {
    let options = word(guest, 0)?;
    let buffer_at = if guest.pointer_size() == 4 { 2 } else { 1 };
    let buffer = word(guest, buffer_at)?;
    let size = word(guest, buffer_at + 1)?;
    let most = if sizes == 2 {
        word(guest, buffer_at + 2)?
    } else {
        0
    };
    let format_at = buffer_at + 1 + sizes;
    let request = Request {
        crt: Crt::Universal,
        style: universal(guest, options),
        width: W,
        wide_first: W == 2 && options & LEGACY_WIDE_SPECIFIERS != 0,
        format: word(guest, format_at)?,
        arguments: word(guest, format_at + 2)?,
    };
    Ok((request, buffer, size, most))
}

/// The termination that the options of the universal CRT ask for.
fn termination(options: u64) -> Mode {
    if options & LEGACY_TERMINATION != 0 {
        Mode::Truncate
    } else if options & STANDARD_SNPRINTF != 0 {
        Mode::Standard
    } else {
        Mode::Checked
    }
}

/// `__stdio_common_vsprintf` and `__stdio_common_vswprintf`.
pub(super) fn common_vsprintf<const W: usize>(
    guest: &mut dyn Guest,
    _: Crt,
) -> Result<Value, Stop> {
    let mode = termination(word(guest, 0)?);
    let (request, buffer, count, _) = common::<W>(guest, 1)?;
    Ok(int(run(guest, request, buffer, count, mode, false)?.0))
}

pub(super) fn common_vsprintf_s<const W: usize>(
    guest: &mut dyn Guest,
    _: Crt,
) -> Result<Value, Stop> {
    let mode = termination(word(guest, 0)?);
    let (request, buffer, size, _) = common::<W>(guest, 1)?;
    let room = Room {
        buffer,
        size,
        most: None,
        mode,
        name: named::<W>("vsprintf_s", "vswprintf_s"),
    };
    secure(guest, request, room)
}

pub(super) fn common_vsnprintf_s<const W: usize>(
    guest: &mut dyn Guest,
    _: Crt,
) -> Result<Value, Stop> {
    let mode = termination(word(guest, 0)?);
    let (request, buffer, size, most) = common::<W>(guest, 2)?;
    let room = Room {
        buffer,
        size,
        most: Some(most),
        mode,
        name: named::<W>("_vsnprintf_s", "_vsnwprintf_s"),
    };
    secure(guest, request, room)
}
