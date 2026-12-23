//! The math functions. The results are computed by the host, and `errno` and the special values are those of each
//! runtime. The older runtimes differ on x86, where they compute with the x87.

use super::{Crt, Function, Guest, Returns, Stop, Value, double, set_errno, single};

const EDOM: u32 = 33;
const ERANGE: u32 = 34;

/// The NaN that an invalid operation of the processor makes.
const INDEFINITE: f64 = f64::from_bits(0xFFF8_0000_0000_0000);
/// The bit of a NaN that isn't a signaling one.
const QUIET: u64 = 1 << 51;

/// Sets `errno` for a result. A NaN is outside the domain, and an infinity from finite arguments is out of range.
/// The universal CRT passes a NaN argument on without a word.
fn report<T: Copy + Into<f64>>(
    guest: &mut dyn Guest,
    crt: Crt,
    arguments: &[T],
    result: T,
) -> Result<(), Stop> {
    let mut arguments = arguments.iter().map(|&argument| argument.into());
    let result: f64 = result.into();
    if result.is_nan() {
        if crt != Crt::Universal || !arguments.any(f64::is_nan) {
            set_errno(guest, EDOM)?;
        }
    } else if result.is_infinite() && arguments.all(f64::is_finite) {
        set_errno(guest, ERANGE)?;
    }
    Ok(())
}

/// A result of the x87 that is outside the domain where the processor alone would have an answer.
fn outside(guest: &mut dyn Guest, result: f64) -> Result<Value, Stop> {
    set_errno(guest, EDOM)?;
    Ok(Value::F64(result))
}

/// Whether the function runs on the x87 of an older runtime.
fn x87(guest: &dyn Guest, crt: Crt) -> bool {
    crt != Crt::Universal && guest.pointer_size() == 4
}

fn pow(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    let (base, exponent) = (guest.f64(0)?, guest.f64(1)?);
    if x87(guest, crt) {
        // No NaN is ignored, not even where the power doesn't depend on it
        if base.is_nan() || exponent.is_nan() {
            let nan = if base.is_nan() { base } else { exponent };
            return outside(guest, f64::from_bits(nan.to_bits() | QUIET));
        }
        if base.abs() == 1.0 && exponent.is_infinite() {
            // `msvcrt.dll` only objects to the negative infinity
            if crt != Crt::Msvcrt {
                return outside(guest, 1.0);
            }
            if exponent < 0.0 {
                return outside(guest, INDEFINITE);
            }
        }
    }
    let result = base.powf(exponent);
    // What else is out of range in x64
    let out = guest.pointer_size() == 8
        && match crt {
            // The pole at zero, for an infinite exponent too
            Crt::Msvcrt | Crt::Msvcr | Crt::Msvcr110 => base == 0.0 && result.is_infinite(),
            Crt::Msvcr120 => false,
            // A result too small for a double, down to the exponential of -1024
            Crt::Universal => result == 0.0 && exponent * base.abs().ln() > -1024.0,
        };
    if out {
        set_errno(guest, ERANGE)?;
    } else {
        report(guest, crt, &[base, exponent], result)?;
    }
    Ok(Value::F64(result))
}

fn powf(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    let (base, exponent) = (guest.f32(0)?, guest.f32(1)?);
    // Before the universal CRT, a NaN to the power of zero stays a NaN, unlike with `pow`, and minus one to the
    // negative infinity stays as it is
    let kept = crt != Crt::Universal
        && (base.is_nan() && exponent == 0.0 || base == -1.0 && exponent == f32::NEG_INFINITY);
    let result = if kept { base } else { base.powf(exponent) };
    match crt {
        // These leave `errno` alone
        Crt::Msvcr120 if base.is_nan() || exponent.is_nan() => {}
        // The x86 one computes in double, so only a power too large for a double is out of range
        Crt::Universal if guest.pointer_size() == 4 => {
            let (base, exponent) = (f64::from(base), f64::from(exponent));
            report(guest, crt, &[base, exponent], base.powf(exponent))?;
        }
        Crt::Universal => report(guest, crt, &[base, exponent], result)?,
        _ if base == 0.0 && result.is_infinite() => set_errno(guest, ERANGE)?,
        _ => report(guest, crt, &[base, exponent], result)?,
    }
    Ok(Value::F32(result))
}

fn expf(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    let x = guest.f32(0)?;
    // Visual Studio 2013 gives the negative infinity back
    let kept = crt == Crt::Msvcr120 && x == f32::NEG_INFINITY;
    let result = if kept { x } else { x.exp() };
    report(guest, crt, &[x], result)?;
    Ok(Value::F32(result))
}

fn atan2(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    let (y, x) = (guest.f64(0)?, guest.f64(1)?);
    if x87(guest, crt) && y.is_infinite() && x.is_infinite() {
        return outside(guest, INDEFINITE);
    }
    let result = y.atan2(x);
    report(guest, crt, &[y, x], result)?;
    Ok(Value::F64(result))
}

/// Whether the runtime has no remainder of a finite number by an infinity, which is the number itself elsewhere.
fn no_remainder(guest: &dyn Guest, crt: Crt, x: f64, y: f64) -> bool {
    (x87(guest, crt) || crt == Crt::Msvcr) && x.is_finite() && y.is_infinite()
}

fn fmod(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    let (x, y) = (guest.f64(0)?, guest.f64(1)?);
    if no_remainder(guest, crt, x, y) {
        return outside(guest, INDEFINITE);
    }
    let mut result = x % y;
    if result.is_nan() && !x.is_nan() && !y.is_nan() {
        // Every runtime gives the NaN of the processor, except the x64 universal CRT, whose NaN is only negative for a
        // negative infinity
        result = if crt != Crt::Universal || guest.pointer_size() == 4 {
            INDEFINITE
        } else {
            f64::NAN.copysign(if x.is_infinite() { x } else { 1.0 })
        };
    }
    // The x87 of the older runtimes loses the sign of a zero dividend
    if x87(guest, crt) && x == 0.0 && result == 0.0 {
        result = 0.0;
    }
    report(guest, crt, &[x, y], result)?;
    Ok(Value::F64(result))
}

fn fmodf(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    let (x, y) = (guest.f32(0)?, guest.f32(1)?);
    if no_remainder(guest, crt, x.into(), y.into()) {
        set_errno(guest, EDOM)?;
        return Ok(Value::F32(INDEFINITE as f32));
    }
    let result = x % y;
    // An infinite dividend counts even beside a NaN
    if crt == Crt::Universal && x.is_infinite() {
        set_errno(guest, EDOM)?;
    }
    report(guest, crt, &[x, y], result)?;
    Ok(Value::F32(result))
}

macro_rules! unary {
    ($value:ident, $argument:ident, $method:ident) => {
        |guest, crt| {
            let argument = guest.$argument(0)?;
            let result = argument.$method();
            report(guest, crt, &[argument], result)?;
            Ok(Value::$value(result))
        }
    };
}

pub(super) fn math(name: &str) -> Option<(Returns, Function)> {
    Some(match name {
        "sqrt" => double(unary!(F64, f64, sqrt)),
        "sqrtf" => single(unary!(F32, f32, sqrt)),
        "sin" => double(unary!(F64, f64, sin)),
        "sinf" => single(unary!(F32, f32, sin)),
        "cos" => double(unary!(F64, f64, cos)),
        "cosf" => single(unary!(F32, f32, cos)),
        "tan" => double(unary!(F64, f64, tan)),
        "tanf" => single(unary!(F32, f32, tan)),
        "asin" => double(unary!(F64, f64, asin)),
        "asinf" => single(unary!(F32, f32, asin)),
        "acos" => double(unary!(F64, f64, acos)),
        "acosf" => single(unary!(F32, f32, acos)),
        "atan" => double(unary!(F64, f64, atan)),
        "atanf" => single(unary!(F32, f32, atan)),
        "exp" => double(unary!(F64, f64, exp)),
        "expf" => single(expf),
        "log" => double(unary!(F64, f64, ln)),
        "logf" => single(unary!(F32, f32, ln)),
        "log10" => double(unary!(F64, f64, log10)),
        "log10f" => single(unary!(F32, f32, log10)),
        // No NaN sets `errno` here
        "round" => double(|guest, _| Ok(Value::F64(guest.f64(0)?.round()))),
        "roundf" => single(|guest, _| Ok(Value::F32(guest.f32(0)?.round()))),
        "floor" => double(unary!(F64, f64, floor)),
        "floorf" => single(unary!(F32, f32, floor)),
        "ceil" => double(unary!(F64, f64, ceil)),
        "ceilf" => single(unary!(F32, f32, ceil)),
        "fabs" => double(unary!(F64, f64, abs)),
        "fabsf" => single(unary!(F32, f32, abs)),
        "atan2" => double(atan2),
        "pow" => double(pow),
        "fmod" => double(fmod),
        "atan2f" => single(|guest, crt| {
            let (y, x) = (guest.f32(0)?, guest.f32(1)?);
            let result = y.atan2(x);
            report(guest, crt, &[y, x], result)?;
            Ok(Value::F32(result))
        }),
        "powf" => single(powf),
        "fmodf" => single(fmodf),
        _ => return None,
    })
}
