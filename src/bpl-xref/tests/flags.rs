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
