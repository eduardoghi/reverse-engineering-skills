//! The command `code`, which scans the compiled script for names and text instead of decompiling it.

use std::borrow::Cow;
use std::ffi::OsStr;

use crate::common::escape;
use crate::error::{Result, fail};
use crate::output::Output;
use crate::script::{SCRIPT_ID, Script, check_size, declared_name, latin1};
use crate::setup::Setup;

fn is_upper_name(byte: u8) -> bool {
    byte.is_ascii_uppercase() || byte.is_ascii_digit() || byte == b'_'
}

fn is_name(byte: u8) -> bool {
    is_upper_name(byte) || byte.is_ascii_lowercase()
}

fn is_text(byte: u8) -> bool {
    matches!(byte, b' '..=b'~')
}

/// The first bytes that pass the test.
fn run(code: &[u8], test: impl Fn(u8) -> bool) -> &[u8] {
    let size = code.iter().take_while(|byte| test(**byte)).count();
    code.get(..size).unwrap_or_default()
}

fn after(code: &[u8], start: usize) -> &[u8] {
    code.get(start..).unwrap_or_default()
}

/// Names of four or more upper-case characters. A lower-case letter after the name takes its last capital, since that
/// starts another word.
fn names(code: &[u8]) -> Vec<&[u8]> {
    let mut found = Vec::new();
    let mut pos = 0;
    let mut previous = 0;
    while let Some(&byte) = code.get(pos) {
        let mut size = 1;
        if is_upper_name(byte) && !byte.is_ascii_digit() && !is_name(previous) {
            let mut name = run(after(code, pos), is_upper_name);
            // No other name starts inside this one, because everything in it follows a character of a name.
            size = name.len();
            if after(code, pos + size)
                .first()
                .is_some_and(u8::is_ascii_lowercase)
            {
                let last = name.iter().rposition(u8::is_ascii_uppercase);
                name = name.get(..last.unwrap_or(0)).unwrap_or_default();
            }
            if name.len() >= 4 {
                found.push(name);
            }
        }
        pos += size;
        previous = code.get(pos - 1).copied().unwrap_or_default();
    }
    found.sort_unstable();
    found.dedup();
    found
}

/// The import declaration at the start of the bytes. It holds the library and the function, each up to a zero byte, in
/// UTF-8 (Setup.ScriptRunner.pas), or the class and its member. Interface imports need the procedure table.
fn import(code: &[u8]) -> Option<&[u8]> {
    let is_part = |byte| byte >= b' ' && byte != 0x7F;
    let kinds = [&b"dll:"[..], b"class:"];
    let start = kinds.into_iter().find(|kind| code.starts_with(kind))?.len();
    let first = run(after(code, start), is_part);
    if first.is_empty() {
        return None;
    }
    let end = start + first.len();
    let second = after(code, end)
        .strip_prefix(b"\0")
        .map(|rest| run(rest, is_part))
        .filter(|part| !part.is_empty());
    code.get(..second.map_or(end, |second| end + 1 + second.len()))
}

fn imports(code: &[u8]) -> Vec<String> {
    let mut found = Vec::new();
    let mut pos = 0;
    while pos < code.len() {
        let declaration = import(after(code, pos));
        found.extend(declaration.and_then(declared_name));
        pos += declaration.map_or(1, <[u8]>::len);
    }
    found
}

/// Collects the text in the script, both ASCII and UTF-16 with the same characters.
fn texts<'a>(code: &'a [u8], found: &mut Vec<Cow<'a, [u8]>>) {
    let mut pos = 0;
    while pos < code.len() {
        let text = run(after(code, pos), is_text);
        if text.len() >= 6 {
            found.push(text.into());
        }
        pos += text.len() + 1;
    }
    pos = 0;
    while pos < code.len() {
        let units = after(code, pos).as_chunks().0.iter();
        let is_wide = |[low, high]: &&[u8; 2]| is_text(*low) && *high == 0;
        let size = units.clone().take_while(is_wide).count();
        if size >= 4 {
            found.push(units.take(size).map(|[low, _]| *low).collect());
        }
        pos += (2 * size).max(1);
    }
}

/// Whether text can be more than a name or an import, which have a list of their own.
fn is_telling(text: &[u8]) -> bool {
    let is_sign = |byte: &u8| byte.is_ascii_lowercase() || b".\\/:".contains(byte);
    text.iter().any(is_sign) && import(text).is_none()
}

pub fn code(setup: &Setup, dump: Option<&OsStr>, out: &mut Output) -> Result<()> {
    let code = setup.code()?;
    if code.is_empty() {
        return out.line("no [Code] section");
    }
    if let Some(path) = dump {
        setup.source.write(path, code)?;
    }
    out.line(&format!("bytes\t{}", code.len()))?;
    if !code.starts_with(SCRIPT_ID) {
        return fail("not a compiled script, nothing to scan");
    }
    check_size(code)?;
    // Without a procedure table that can be trusted, all the text stays visible.
    let script = Script::parse(code, setup.contents.code_is_64bit).ok();
    let interfaces = script.as_ref().map_or(&[][..], Script::trusted_interfaces);
    let mut declared = imports(code);
    let mut found = Vec::new();
    let mut pos = 0;
    for range in interfaces {
        declared.extend(code.get(range.clone()).and_then(declared_name));
        texts(code.get(pos..range.start).unwrap_or_default(), &mut found);
        pos = range.end;
    }
    texts(after(code, pos), &mut found);
    for name in &mut declared {
        *name = escape(name);
    }
    declared.sort_unstable();
    declared.dedup();
    out.section("Imports", declared.iter().map(Ok), |out, name| {
        out.text(name)
    })?;
    let show = |out: &mut Output, text: &[u8]| out.text(&latin1(text));
    out.section("Names", names(code).into_iter().map(Ok), show)?;
    found.sort_unstable();
    found.dedup();
    found.retain(|text| is_telling(text));
    out.section("Strings", found.iter().map(|text| Ok(&**text)), show)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_and_imports_are_not_shown_again_as_strings() {
        for (text, expected) in [
            (&b"INITIALIZESETUP"[..], false),
            (b"InitializeSetup", true),
            (b"C:", true),
            (b"dll:kernel32.dll", false),
        ] {
            assert_eq!(is_telling(text), expected, "{}", latin1(text));
        }
    }

    #[test]
    fn a_name_ends_before_the_word_that_follows_it() {
        let found =
            names(b"WINDOWSize ABCd ABCDe ABCDEf xCREATE CREATEDIR_2 A1_2b 9ABCD ABCD\xFF\x00_ABC");
        let expected: [&[u8]; 4] = [b"ABCD", b"CREATEDIR_2", b"WINDOW", b"_ABC"];
        assert_eq!(found, expected);
    }

    #[test]
    fn imports_stop_at_the_second_zero() {
        assert_eq!(
            imports(b"\x01dll:a.dll\0Run\0\x01class:TForm|SHOW|\x01\x02dll:\x01"),
            ["dll:a.dll Run", "class:TForm|SHOW|"]
        );
    }

    #[test]
    fn wide_and_plain_text_are_one_list() {
        let mut found = Vec::new();
        texts(b"\x01h\0t\0t\0p\0:\0\x02\x03http://x\x00", &mut found);
        assert_eq!(found, [&b"http://x"[..], b"http:"]);
    }
}
