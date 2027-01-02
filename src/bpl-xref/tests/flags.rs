#![forbid(unsafe_code)]

//! The names that `flags` gives, over generated images.

#[path = "support/class_images.rs"]
mod class_images;

use bpl_xref::{Budget, PeView, flags_command};
use class_images::Package;

/// The name of a thunk keeps 96 characters, counted after the `@` that a
/// decorated name starts with.
#[test]
fn a_thunk_name_is_cut_after_its_leading_at() {
    let mut package = Package::new("Flags.bpl");
    let mut expected = Vec::new();
    // One character under the limit, at it and one over.
    for (unit, len) in [('A', 95), ('B', 96), ('C', 97)] {
        let name: String = [unit, '@']
            .into_iter()
            .chain(('a'..='z').cycle())
            .take(len)
            .collect();
        let slot = package.import("Other.bpl", &format!("@{name}"));
        let thunk = package.put(&[0xff, 0x25]);
        package.pointer(slot);
        let kept: String = name.replace('@', "_").chars().take(96).collect();
        expected.push(format!("f+ thunk.{kept} 6 @ 0x{thunk:08x}"));
    }
    let data = package.build();
    let mut budget = Budget::default();
    let image = PeView::parse(&data, &mut budget).unwrap();
    let mut out = Vec::new();
    flags_command(&mut out, &image, None, &mut budget).unwrap();
    let thunks: Vec<&str> = str::from_utf8(&out)
        .unwrap()
        .lines()
        .filter(|line| line.starts_with("f+ thunk."))
        .collect();
    assert_eq!(thunks, expected);
}

/// The name of a literal keeps its first 48 characters, as an AnsiString and
/// as a PChar.
#[test]
fn a_literal_name_is_cut_at_48_characters() {
    let mut package = Package::new("Flags.bpl");
    let mut literals = Vec::new();
    // One character under the limit, at it and one over, in each kind.
    for (unit, len, counted) in [
        ('A', 47, true),
        ('B', 48, true),
        ('C', 49, true),
        ('D', 47, false),
        ('E', 48, false),
        ('F', 49, false),
    ] {
        let text: String = [unit]
            .into_iter()
            .chain(('a'..='z').cycle())
            .take(len)
            .collect();
        package.align();
        if counted {
            package.dword(u32::MAX);
            package.dword(len as u32);
        }
        let at = package.put(text.as_bytes());
        package.put(&[0]);
        literals.push((at, text));
    }
    package.align();
    for &(at, _) in &literals {
        package.pointer(at);
    }
    let data = package.build();
    let mut budget = Budget::default();
    let image = PeView::parse(&data, &mut budget).unwrap();
    let mut out = Vec::new();
    flags_command(&mut out, &image, None, &mut budget).unwrap();
    // The name and the address of each flag, without its size.
    let flags: Vec<(String, String)> = str::from_utf8(&out)
        .unwrap()
        .lines()
        .filter_map(|line| {
            let words: Vec<&str> = line.split(' ').collect();
            words[1]
                .starts_with("str.")
                .then(|| (words[1].to_owned(), words[4].to_owned()))
        })
        .collect();
    let expected: Vec<(String, String)> = literals
        .iter()
        .map(|(at, text)| {
            let kept: String = text.chars().take(48).collect();
            (format!("str.{kept}"), format!("0x{at:08x}"))
        })
        .collect();
    assert_eq!(flags, expected);
}
