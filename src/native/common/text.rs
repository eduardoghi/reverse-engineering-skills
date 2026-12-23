//! Untrusted text made safe for one line of a terminal.

use std::ffi::OsStr;
use std::fmt::Write;

use super::printable::NOT_PRINTABLE;

/// Whether a terminal shows the character as it is, by the rule of `str.isprintable` in Python. Control and format characters
/// aren't printable, the ones that change the direction of the text among them, nor is any space but U+0020.
pub fn is_printable(c: char) -> bool {
    if c.is_ascii() {
        return !c.is_ascii_control();
    }
    let code = u32::from(c);
    let after = NOT_PRINTABLE.partition_point(|&(_, last)| last < code);
    NOT_PRINTABLE
        .get(after)
        .is_none_or(|&(first, _)| code < first)
}

/// Text for a message, with `\t`, `\n`, `\r`, `\uXXXX` and `\UXXXXXXXX` in place of what isn't printable. A backslash stays as
/// it is, because most of the names in these messages are paths and some are of Windows.
pub fn escape(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    push(&mut out, text);
    out
}

/// A path or an argument. Each byte that isn't UTF-8 becomes `\udcXX`, the surrogate that Python gives it on Linux. On Windows
/// a surrogate without its pair is three such bytes.
pub fn escape_os(text: &OsStr) -> String {
    let mut out = String::with_capacity(text.len());
    for chunk in text.as_encoded_bytes().utf8_chunks() {
        push(&mut out, chunk.valid());
        for byte in chunk.invalid() {
            let _ = write!(out, "\\udc{byte:02x}");
        }
    }
    out
}

fn push(out: &mut String, text: &str) {
    for c in text.chars() {
        // Writing to a String can't fail.
        let _ = match (c, u32::from(c)) {
            (c, _) if is_printable(c) => {
                out.push(c);
                Ok(())
            }
            ('\t', _) => out.write_str("\\t"),
            ('\n', _) => out.write_str("\\n"),
            ('\r', _) => out.write_str("\\r"),
            (_, code @ ..=0xffff) => write!(out, "\\u{code:04x}"),
            (_, code) => write!(out, "\\U{code:08x}"),
        };
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_table_is_sorted_and_its_runs_are_apart() {
        assert!(NOT_PRINTABLE.iter().all(|&(first, last)| first <= last));
        assert!(
            NOT_PRINTABLE
                .windows(2)
                .all(|pair| pair[0].1 + 1 < pair[1].0)
        );
    }

    #[test]
    fn what_a_terminal_would_act_on_is_escaped() {
        assert_eq!(
            escape("a\t\r\n\x1b[2J\u{9b}\u{a0}\u{202e}é日\\"),
            "a\\t\\r\\n\\u001b[2J\\u009b\\u00a0\\u202eé日\\"
        );
        // Four digits for every character would make these two the same.
        assert_eq!(escape("\u{e0001}"), "\\U000e0001");
        assert_eq!(escape("\u{e000}1"), "\\ue0001");
    }

    #[cfg(unix)]
    #[test]
    fn a_byte_that_is_not_utf8_keeps_its_value() {
        use std::os::unix::ffi::OsStrExt;
        assert_eq!(
            escape_os(OsStr::from_bytes(b"caf\xe9\n\xc3\xa9")),
            "caf\\udce9\\né"
        );
    }
}
