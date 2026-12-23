//! Names, messages and dates as text.

use crate::common::{is_printable, quote};

// Writing to a String can't fail.
macro_rules! push {
    ($out:expr, $($arg:tt)*) => {{
        use std::fmt::Write as _;
        let _ = write!($out, $($arg)*);
    }};
}
pub(crate) use push;

/// Characters of a name that an error message shows.
const MAX_QUOTED: usize = 200;

/// Whether a terminal shows all of `text` as it is.
pub fn all_printable(text: &str) -> bool {
    // Most texts are ASCII, which is faster to check by bytes.
    text.bytes().all(|byte| matches!(byte, b' '..=b'~')) || text.chars().all(is_printable)
}

/// Appends `text` with every character that a terminal wouldn't show as `\x` and its code.
pub fn escape(out: &mut String, text: &str) {
    if all_printable(text) {
        return out.push_str(text);
    }
    for c in text.chars() {
        if is_printable(c) {
            out.push(c);
        } else {
            push!(out, "\\x{:02x}", u32::from(c));
        }
    }
}

/// `text` between quotes for an error message, which has only the start of a long one.
pub fn quoted(text: &str) -> String {
    let mut out = String::new();
    if let Some((end, _)) = text.char_indices().nth(MAX_QUOTED) {
        quote(&mut out, text.split_at(end).0);
        out.push_str("...");
    } else {
        quote(&mut out, text);
    }
    out
}

/// Appends the date `ticks` of 100 ns after the start of year 1 in ISO format, with microseconds
/// when it has them. Returns false, appending nothing, outside the years 1 to 9999.
pub fn date(out: &mut String, ticks: i64) -> bool {
    const DAY: i64 = 86_400_000_000;
    let micros = ticks.div_euclid(10);
    let (days, time) = (micros.div_euclid(DAY), micros.rem_euclid(DAY));
    if !(0..=3_652_058).contains(&days) {
        return false;
    }
    // Years that start in March put the leap day at the end, and 400 of them always have as many
    // days. Day 0 here is 0000-03-01.
    let days = days + 306;
    let (era, day) = (days / 146_097, days % 146_097);
    let year = (day - day / 1460 + day / 36_524 - day / 146_096) / 365;
    let day = day - (365 * year + year / 4 - year / 100);
    let month = (5 * day + 2) / 153;
    let day = day - (153 * month + 2) / 5 + 1;
    let month = if month < 10 { month + 3 } else { month - 9 };
    let year = year + era * 400 + i64::from(month <= 2);
    let (seconds, micros) = (time / 1_000_000, time % 1_000_000);
    let (hour, minute, second) = (seconds / 3600, seconds / 60 % 60, seconds % 60);
    push!(
        out,
        "{year:04}-{month:02}-{day:02}T{hour:02}:{minute:02}:{second:02}"
    );
    if micros != 0 {
        push!(out, ".{micros:06}");
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    fn date_text(ticks: i64) -> Option<String> {
        let mut out = String::new();
        date(&mut out, ticks).then_some(out)
    }

    #[test]
    fn names_are_cut_and_escaped() {
        let whole = "\u{e9}".repeat(MAX_QUOTED);
        assert_eq!(quoted(&whole), format!("'{whole}'"));
        assert_eq!(quoted(&format!("{whole}a")), format!("'{whole}'..."));
        let mut out = String::new();
        escape(&mut out, "a\x1b[31m\u{2028}\u{65e5}");
        assert_eq!(out, "a\\x1b[31m\\x2028\u{65e5}");
    }

    #[test]
    fn dates() {
        const DAY: i64 = 864_000_000_000;
        for (ticks, text) in [
            (0, "0001-01-01T00:00:00"),
            (10, "0001-01-01T00:00:00.000001"),
            (DAY * 3_652_059 - 1, "9999-12-31T23:59:59.999999"),
            (DAY * 730_178, "2000-02-29T00:00:00"),
        ] {
            assert_eq!(date_text(ticks).unwrap(), text);
        }
        for ticks in [-1, DAY * 3_652_059, i64::MIN, i64::MAX] {
            assert_eq!(date_text(ticks), None);
        }
    }
}
