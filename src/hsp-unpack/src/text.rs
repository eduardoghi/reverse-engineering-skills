//! Text of the file.

use std::fmt::Write;

use encoding_rs::{DecoderResult, SHIFT_JIS, WINDOWS_1252};

use crate::archive::NAME_SIZE;
use crate::common::{is_printable, push_escaped};

#[derive(Clone, Copy, PartialEq)]
pub enum Encoding {
    Cp932,
    Utf8,
}

impl Encoding {
    /// The text, with a replacement for what doesn't fit.
    pub fn decode(self, bytes: &[u8]) -> String {
        match self {
            Self::Cp932 => cp932(bytes),
            Self::Utf8 => String::from_utf8_lossy(bytes).into_owned(),
        }
    }
}

/// The encoding that the user asked for, or the one that the texts fit, with a warning when they
/// don't settle it.
pub fn choose_encoding<'a>(
    asked: Option<Encoding>,
    texts: impl Iterator<Item = &'a [u8]>,
    utf8_hint: bool,
    what: &str,
) -> (Encoding, Option<String>) {
    if let Some(encoding) = asked {
        return (encoding, None);
    }
    let (mut fits_cp932, mut fits_utf8, mut is_ascii) = (true, true, true);
    for text in texts.filter(|text| !text.is_ascii()) {
        is_ascii = false;
        fits_cp932 = fits_cp932 && !cp932(text).contains(char::REPLACEMENT_CHARACTER);
        fits_utf8 = fits_utf8 && str::from_utf8(text).is_ok();
    }
    let (preferred, name) = if utf8_hint {
        (Encoding::Utf8, "utf-8")
    } else {
        (Encoding::Cp932, "cp932")
    };
    match (fits_cp932, fits_utf8) {
        _ if is_ascii => (preferred, None),
        (false, true) => (Encoding::Utf8, None),
        (true, false) if utf8_hint => {
            let warning = format!("the AX suggests UTF-8 but {what} fit only CP932");
            (Encoding::Cp932, Some(warning))
        }
        (true, false) => (Encoding::Cp932, None),
        (true, true) => {
            let warning =
                format!("ambiguous AX encoding. {what} fit CP932 and UTF-8. Using {name}");
            (preferred, Some(warning))
        }
        (false, false) => {
            let warning = format!(
                "{what} fit neither CP932 nor UTF-8 throughout. Using {name} with replacement"
            );
            (preferred, Some(warning))
        }
    }
}

/// The encoding of the names of an archive.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum NameEncoding {
    Cp932,
    Cp1252,
}

impl NameEncoding {
    /// The text, with `\x` and the number of each byte that doesn't fit, so different names stay
    /// different.
    pub fn decode(self, bytes: &[u8]) -> String {
        match self {
            Self::Cp932 => cp932_with(bytes, push_number),
            Self::Cp1252 => cp1252(bytes, push_number),
        }
    }
}

/// One encoding for all the names of an archive, since one machine packed them, with a warning when
/// they don't settle it.
pub fn choose_name_encoding<'a>(
    names: impl Iterator<Item = &'a [u8]>,
) -> (NameEncoding, Option<String>) {
    // What bytes without a character in CP932 give.
    let is_not_cp932 = |c| {
        matches!(
            c,
            '\u{80}' | '\u{e000}'..='\u{f8ff}' | char::REPLACEMENT_CHARACTER
        )
    };
    let (mut fits_cp932, mut fits_cp1252, mut is_ascii) = (true, true, true);
    let mut is_western = true;
    for name in names.filter(|name| !name.is_ascii()) {
        is_ascii = false;
        fits_cp932 = fits_cp932 && !cp932(without_cut_character(name)).contains(is_not_cp932);
        fits_cp1252 =
            fits_cp1252 && !cp1252(name, push_replacement).contains(char::REPLACEMENT_CHARACTER);
        is_western = is_western && has_only_accents(name);
    }
    match (fits_cp932, fits_cp1252) {
        _ if is_ascii => (NameEncoding::Cp932, None),
        (true, false) => (NameEncoding::Cp932, None),
        (false, true) => (NameEncoding::Cp1252, None),
        (true, true) => {
            let (encoding, name) = if is_western {
                (NameEncoding::Cp1252, "cp1252")
            } else {
                (NameEncoding::Cp932, "cp932")
            };
            let warning = format!(
                "ambiguous name encoding. The names of the archive fit CP932 and CP1252. Using \
                 {name}"
            );
            (encoding, Some(warning))
        }
        (false, false) => {
            let warning = "the names of the archive fit neither CP932 nor CP1252 throughout. \
                           Using cp932, with \\x and the number of each byte that doesn't fit";
            (NameEncoding::Cp932, Some(warning.to_owned()))
        }
    }
}

/// The name without the first byte of a CP932 character whose second one the table had no room for.
fn without_cut_character(name: &[u8]) -> &[u8] {
    match name.split_last() {
        Some((0x81..=0x9f | 0xe0..=0xfc, rest))
            if name.len() == NAME_SIZE && cp932(name).ends_with(char::REPLACEMENT_CHARACTER) =>
        {
            rest
        }
        _ => name,
    }
}

/// Whether each byte outside ASCII is an accented letter or œ in CP1252, with no more than two in a
/// row. Almost no Japanese name in CP932 is like that.
fn has_only_accents(name: &[u8]) -> bool {
    let is_letter = |byte| matches!(byte, 0x9c | 0xc0..=0xd6 | 0xd8..=0xf6 | 0xf8..=0xff);
    name.split(u8::is_ascii)
        .all(|run| run.len() <= 2 && run.iter().copied().all(is_letter))
}

fn push_replacement(text: &mut String, _: u8) {
    text.push(char::REPLACEMENT_CHARACTER);
}

fn push_number(text: &mut String, byte: u8) {
    text.push_str(&format!("\\x{byte:02x}"));
}

/// The CP1252 text, where `push` writes the five bytes that have no character, for which
/// `encoding_rs` gives control characters.
fn cp1252(bytes: &[u8], push: fn(&mut String, u8)) -> String {
    let (decoded, _) = WINDOWS_1252.decode_without_bom_handling(bytes);
    let mut text = String::with_capacity(decoded.len());
    for (c, byte) in decoded.chars().zip(bytes) {
        match byte {
            0x81 | 0x8d | 0x8f | 0x90 | 0x9d => push(&mut text, *byte),
            _ => text.push(c),
        }
    }
    text
}

/// The CP932 text, with a replacement for each byte that starts no character.
fn cp932(bytes: &[u8]) -> String {
    cp932_with(bytes, push_replacement)
}

/// The CP932 text as Windows and Python read it, where `push` writes each byte that starts no
/// character.
///
/// `encoding_rs` follows WHATWG, which has no character for four of the single bytes and can drop
/// both bytes of an invalid pair.
fn cp932_with(bytes: &[u8], push: fn(&mut String, u8)) -> String {
    let mut decoder = SHIFT_JIS.new_decoder_without_bom_handling();
    let mut text = String::new();
    let mut rest = bytes;
    loop {
        // The decoder stops when the text has no room left.
        let size = decoder.max_utf8_buffer_length_without_replacement(rest.len());
        text.reserve(size.unwrap_or(0));
        let (result, read) = decoder.decode_to_string_without_replacement(rest, &mut text, true);
        let DecoderResult::Malformed(bad, after) = result else {
            return text;
        };
        let start = read.saturating_sub(usize::from(bad) + usize::from(after));
        let Some([byte, after @ ..]) = rest.get(start..) else {
            return text;
        };
        match byte {
            0xa0 => text.push('\u{f8f0}'),
            0xfd => text.push('\u{f8f1}'),
            0xfe => text.push('\u{f8f2}'),
            0xff => text.push('\u{f8f3}'),
            _ => push(&mut text, *byte),
        }
        rest = after;
        decoder = SHIFT_JIS.new_decoder_without_bom_handling();
    }
}

/// Keeps text of the file from reaching the terminal as control sequences.
pub fn escape(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    push_escaped(&mut out, text, is_printable, |out, c| match u32::from(c) {
        code @ ..=0xffff => write!(out, "\\u{code:04x}"),
        code => write!(out, "\\U{code:08x}"),
    });
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_name_that_fits_one_encoding_settles_the_others() {
        let choose = |names: &[&[u8]]| {
            let (encoding, warning) = choose_name_encoding(names.iter().copied());
            (encoding, warning.is_some())
        };
        let (western, japanese) = (b"f\xe4hig".as_slice(), b"\x93\xfa\x96\x7b".as_slice());
        for (names, expected) in [
            (&[b"a".as_slice()][..], (NameEncoding::Cp932, false)),
            (&[western], (NameEncoding::Cp1252, true)),
            (&[japanese], (NameEncoding::Cp932, true)),
            (&[western, japanese], (NameEncoding::Cp932, true)),
            (&[western, b"caf\xe9"], (NameEncoding::Cp1252, false)),
            (&[western, b"\x90\xdd"], (NameEncoding::Cp932, false)),
            (&[b"caf\xe9", b"\x90\xdd"], (NameEncoding::Cp932, true)),
            // Only the last of 16 bytes can be half of a character.
            (&[b"0123456789abc\x93\xfa\x83"], (NameEncoding::Cp932, true)),
            (
                &[b"123456789abc\x93\xfa\x83"],
                (NameEncoding::Cp1252, false),
            ),
        ] {
            assert_eq!(choose(names), expected, "{names:x?}");
        }
        // Each of these has a character in CP1252, and only one for private use in CP932.
        for byte in [0x80, 0xa0, 0xfd, 0xfe, 0xff] {
            assert_eq!(choose(&[&[byte]]), (NameEncoding::Cp1252, false));
        }
    }

    #[test]
    fn only_accents_in_ones_and_twos_are_western() {
        for name in [&b"f\xe4hig"[..], b"A\xc7\xc3O", b"c\x9cur", b"\xc0b\xff"] {
            assert!(has_only_accents(name), "{name:x?}");
        }
        for name in [
            &b"\xc0\xc1\xc2"[..],
            b"a\xd7",
            b"a\xf7",
            b"\xbf",
            b"\x9b",
            b"\x9d",
            b"\x8a",
        ] {
            assert!(!has_only_accents(name), "{name:x?}");
        }
    }

    #[test]
    fn cp1252_has_no_character_for_five_bytes() {
        let undefined: Vec<u8> = (0..=255)
            .filter(|byte| cp1252(&[*byte], push_replacement) == "\u{fffd}")
            .collect();
        assert_eq!(undefined, [0x81, 0x8d, 0x8f, 0x90, 0x9d]);
        let text = cp1252(b"\x80\xe9\x9c", push_replacement);
        assert_eq!(text, "\u{20ac}\u{e9}\u{153}");
    }

    #[test]
    fn a_byte_that_does_not_fit_a_name_keeps_its_number() {
        let short = NameEncoding::Cp932.decode(b"\x81\xad");
        assert_eq!(short, "\\x81\u{ff6d}");
        let name = b"\x93\xfa\x81 \x90";
        assert_eq!(NameEncoding::Cp932.decode(name), "\u{65e5}\\x81 \\x90");
        assert_eq!(
            NameEncoding::Cp1252.decode(name),
            "\u{201c}\u{fa}\\x81 \\x90"
        );
    }

    #[test]
    fn cp932_drops_one_byte_of_an_invalid_pair() {
        for (bytes, text) in [
            (&b"\x93\xfa\x96\x7b\x8c\xea"[..], "日本語"),
            (b"\xb1\xdf", "\u{ff71}\u{ff9f}"),
            (
                b"\x80\xa0\xfd\xfe\xff",
                "\u{80}\u{f8f0}\u{f8f1}\u{f8f2}\u{f8f3}",
            ),
            (b"a\x81 b", "a\u{fffd} b"),
            (b"\x81\xfd\x93\xfa", "\u{fffd}\u{f8f1}日"),
            (b"\x93\xfa\x81", "日\u{fffd}"),
            (b"\xf0\x40", "\u{e000}"),
        ] {
            assert_eq!(cp932(bytes), text, "{bytes:x?}");
        }
    }
}
