//! Numbers and quoted text of a listing, in the form that `repr` gives them in Python.

use std::fmt::Write;

use super::text::is_printable;

/// Appends the shortest digits that read back as `value`, with an exponent below 1e-4 and from 1e16 on.
pub fn float(out: &mut String, value: f64) {
    if value.is_nan() {
        // The standard library writes it as NaN.
        return out.push_str("nan");
    }
    let start = out.len();
    // Writing to a String can't fail.
    let _ = write!(out, "{value:?}");
    let text = out.split_at(start).1;
    let (digits, exponent) = text.split_once('e').unwrap_or((text, "0"));
    let places = digits.split_once('.').map_or(0, |(_, places)| places.len());
    let exponent: i32 = exponent.parse().unwrap_or(0);
    // When what is left after the digits is half of the last one, two texts are as near to `value`. Python takes the even one,
    // as formatting with a precision does.
    if (value * 2f64.powi((places as i32).saturating_sub(exponent)))
        .fract()
        .abs()
        == 0.5
    {
        let even = if exponent == 0 {
            format!("{value:.places$}")
        } else {
            format!("{value:.places$e}")
        };
        if even.parse() == Ok(value) {
            out.truncate(start);
            out.push_str(&even);
        }
    }
    if exponent != 0
        && let Some(end) = out.rfind('e')
    {
        out.truncate(end);
        let _ = write!(out, "e{exponent:+03}");
    }
}

/// Appends `text` between quotes, as a string literal.
pub fn quote(out: &mut String, text: &str) {
    let mark = if text.contains('\'') && !text.contains('"') {
        '"'
    } else {
        '\''
    };
    out.push(mark);
    for c in text.chars() {
        // Writing to a String can't fail.
        let _ = match (c, u32::from(c)) {
            ('\t', _) => out.write_str("\\t"),
            ('\n', _) => out.write_str("\\n"),
            ('\r', _) => out.write_str("\\r"),
            _ if c == '\\' || c == mark => write!(out, "\\{c}"),
            _ if is_printable(c) => {
                out.push(c);
                Ok(())
            }
            (_, code @ ..=0xff) => write!(out, "\\x{code:02x}"),
            (_, code @ ..=0xffff) => write!(out, "\\u{code:04x}"),
            (_, code) => write!(out, "\\U{code:08x}"),
        };
    }
    out.push(mark);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_number_has_the_digits_that_python_gives_it() {
        for (value, text) in [
            (0.0, "0.0"),
            (-0.0, "-0.0"),
            (-12.5, "-12.5"),
            (0.0001, "0.0001"),
            (10.00001, "10.00001"),
            (0.00001, "1e-05"),
            (-0.0000125, "-1.25e-05"),
            (9_999_999_999_999_998.0, "9999999999999998.0"),
            (1e16, "1e+16"),
            (1.25e100, "1.25e+100"),
            (5e-324, "5e-324"),
            (f64::NAN, "nan"),
            (f64::NEG_INFINITY, "-inf"),
            (f64::from(0.1f32), "0.10000000149011612"),
            // As near to 5.960464477539062e-08.
            (2f64.powi(-24), "5.960464477539063e-08"),
            (2f64.powi(-25), "2.9802322387695312e-08"),
            (2_000_669_953_721_680.0 + 0.25, "2000669953721680.2"),
        ] {
            let mut out = "x".to_owned();
            float(&mut out, value);
            assert_eq!(out.strip_prefix('x'), Some(text));
        }
    }

    #[test]
    fn text_is_a_literal() {
        for (text, literal) in [
            ("it's", "\"it's\""),
            ("it's \"x\"", "'it\\'s \"x\"'"),
            ("a\\b\n\r\t\0", "'a\\\\b\\n\\r\\t\\x00'"),
            ("é\u{ad}\u{200b}\u{e0001}", "'é\\xad\\u200b\\U000e0001'"),
        ] {
            let mut out = String::new();
            quote(&mut out, text);
            assert_eq!(out, literal);
        }
    }
}
