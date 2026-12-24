//! Untrusted text made safe for one line of a terminal.

use std::ffi::OsStr;
use std::fmt::{self, Write};

use super::printable::NOT_PRINTABLE;

/// `NOT_PRINTABLE` as one bit for each code point of the first plane, so that most of the text that isn't ASCII needs no search.
#[allow(
    clippy::indexing_slicing,
    reason = "an index out of range doesn't compile here"
)]
static FIRST_PLANE: [u64; 1024] = {
    let mut bits = [0; 1024];
    let mut run = 0;
    while run < NOT_PRINTABLE.len() {
        let (mut code, last) = NOT_PRINTABLE[run];
        while code <= last && code < 0x10000 {
            bits[code as usize / 64] |= 1 << (code % 64);
            code += 1;
        }
        run += 1;
    }
    bits
};

/// Whether a terminal shows the character as it is, by the rule of `str.isprintable` in Python. Control and format characters
/// aren't printable, the ones that change the direction of the text among them, nor is any space but U+0020.
pub fn is_printable(c: char) -> bool {
    if c.is_ascii() {
        return !c.is_ascii_control();
    }
    let code = u32::from(c);
    if let Some(bits) = FIRST_PLANE.get(code as usize / 64) {
        return bits >> (code % 64) & 1 == 0;
    }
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
/// a surrogate without its pair becomes `\udXXX`, with its own value.
#[cfg(not(windows))]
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

#[cfg(windows)]
pub fn escape_os(text: &OsStr) -> String {
    let mut out = String::with_capacity(text.len());
    for c in char::decode_utf16(std::os::windows::ffi::OsStrExt::encode_wide(text)) {
        match c {
            Ok(c) => push(&mut out, c.encode_utf8(&mut [0; 4])),
            Err(half) => {
                let _ = write!(out, "\\u{:04x}", half.unpaired_surrogate());
            }
        }
    }
    out
}

fn push(out: &mut String, text: &str) {
    push_escaped(out, text, is_printable, |out, c| match (c, u32::from(c)) {
        ('\t', _) => out.write_str("\\t"),
        ('\n', _) => out.write_str("\\n"),
        ('\r', _) => out.write_str("\\r"),
        (_, code @ ..=0xffff) => write!(out, "\\u{code:04x}"),
        (_, code) => write!(out, "\\U{code:08x}"),
    });
}

/// Appends `text`, where `escape` writes each character that isn't `plain`. All that is between two of them is copied at once,
/// because most texts have none.
pub fn push_escaped(
    out: &mut String,
    text: &str,
    plain: impl Fn(char) -> bool,
    escape: impl Fn(&mut String, char) -> fmt::Result,
) {
    let mut rest = text;
    while let Some((at, c)) = rest.char_indices().find(|&(_, c)| !plain(c)) {
        let (before, after) = rest.split_at(at);
        out.push_str(before);
        // Writing to a String can't fail.
        let _ = escape(out, c);
        rest = after.strip_prefix(c).unwrap_or_default();
    }
    out.push_str(rest);
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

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
    fn each_character_is_as_its_run_says() {
        let in_a_run: HashSet<u32> = NOT_PRINTABLE
            .iter()
            .flat_map(|&(first, last)| first..=last)
            .collect();
        for c in '\u{80}'..=char::MAX {
            let code = u32::from(c);
            assert_eq!(is_printable(c), !in_a_run.contains(&code), "{code:#x}");
        }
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

    #[cfg(windows)]
    #[test]
    fn half_of_a_surrogate_pair_keeps_its_value() {
        use std::os::windows::ffi::OsStringExt;
        let text = [0x63, 0xdce9, 0x0a, 0xd83d, 0xde00, 0xd83d];
        assert_eq!(
            escape_os(&std::ffi::OsString::from_wide(&text)),
            "c\\udce9\\n\u{1f600}\\ud83d"
        );
    }
}
