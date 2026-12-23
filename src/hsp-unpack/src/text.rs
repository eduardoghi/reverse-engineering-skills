//! Text of the file.

use std::fmt::Write;

use encoding_rs::{DecoderResult, SHIFT_JIS};

use crate::common::{is_printable, push_escaped};

/// The CP932 text as Windows and Python read it, with a replacement for each byte that starts no
/// character.
///
/// `encoding_rs` follows WHATWG, which has no character for four of the single bytes and can drop
/// both bytes of an invalid pair.
pub fn cp932(bytes: &[u8]) -> String {
    let mut decoder = SHIFT_JIS.new_decoder_without_bom_handling();
    let size = decoder.max_utf8_buffer_length_without_replacement(bytes.len());
    let mut text = String::with_capacity(size.unwrap_or(0));
    let mut rest = bytes;
    loop {
        let (result, read) = decoder.decode_to_string_without_replacement(rest, &mut text, true);
        let DecoderResult::Malformed(bad, after) = result else {
            return text;
        };
        let start = read.saturating_sub(usize::from(bad) + usize::from(after));
        let Some([byte, after @ ..]) = rest.get(start..) else {
            return text;
        };
        text.push(match byte {
            0xa0 => '\u{f8f0}',
            0xfd => '\u{f8f1}',
            0xfe => '\u{f8f2}',
            0xff => '\u{f8f3}',
            _ => char::REPLACEMENT_CHARACTER,
        });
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
