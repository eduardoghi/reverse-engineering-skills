//! The property tags of UE 5.4 and newer, which have the whole type of the value.
#![allow(clippy::unwrap_used)]

mod common;

use common::*;

/// A type name and its parameters.
fn node(name: &str, parameters: &[Vec<u8>]) -> Vec<u8> {
    let count = (parameters.len() as i32).to_le_bytes();
    [&fstring(name)[..], &count, &parameters.concat()].concat()
}

fn tag(name: &str, kind: &[u8], flags: u8, extra: &[u8], value: &[u8]) -> Vec<u8> {
    let size = (value.len() as i32).to_le_bytes();
    [&fstring(name)[..], kind, &size, &[flags], extra, value].concat()
}

fn number(name: &str, value: i32) -> Vec<u8> {
    let kind = node("IntProperty", &[]);
    tag(name, &kind, 0, &[], &value.to_le_bytes())
}

/// The byte that comes before the properties goes with the first one.
fn listing(properties: &[Vec<u8>]) -> (i32, String, String) {
    let folder = Folder::new();
    let properties = [&[vec![0]], properties].concat();
    let path = folder.write("a.sav", &save(Some(1012), &properties));
    let (code, out, err) = props(&path, "2");
    (code, out.split_once('\n').unwrap().1.to_owned(), err)
}

#[test]
fn complete_type_names() {
    let class = |name: &str| node(name, &[node("/Script/Game", &[])]);
    let of = |name: &str, inner: Vec<u8>| node(name, &[inner]);
    let none = fstring("None");
    let vector: Vec<u8> = [1f64, 2.0, 3.5].map(f64::to_le_bytes).concat();
    // An index, a GUID and an extension with its five bytes.
    let extra = [vec![3, 0, 0, 0], vec![9; 16], vec![2; 6]].concat();
    // The first field of an item has the name of the array, as an old tag would.
    let item = of("StructProperty", class("Item"));
    let field = tag(
        "Items",
        &item,
        0,
        &[],
        &[number("Id", 1), none.clone()].concat(),
    );
    let items = [vec![1, 0, 0, 0], field, number("Last", 2), none].concat();
    let vectors = [&[2, 0, 0, 0], &vector[..], &vector].concat();
    let vector_type = of("StructProperty", class("Vector"));
    let fields = [fstring("None"), vec![0; 15]].concat();
    let all = [&[1, 0, 0, 0], &fields[..]].concat();
    let map = node("MapProperty", &[node("NameProperty", &[]), class("X")]);
    let (code, out, err) = listing(&[
        number("Score", 42),
        tag("On", &node("BoolProperty", &[]), 0x10, &[], &[]),
        tag("Raw", &node("ByteProperty", &[]), 0x07, &extra, &[7]),
        tag("At", &vector_type, 0x08, &[], &vector),
        tag("Items", &of("ArrayProperty", item), 0, &[], &items),
        tag(
            "Path",
            &of("ArrayProperty", vector_type.clone()),
            0x08,
            &[],
            &vectors,
        ),
        tag(
            "Tags",
            &of("StructProperty", class("Tags")),
            0x08,
            &[],
            &[1, 0],
        ),
        tag("Map", &map, 0, &[], &[0; 8]),
        // Fields, in as many bytes as the raw value has.
        tag("New", &vector_type, 0, &[], &fields),
        tag(
            "All",
            &of("ArrayProperty", vector_type.clone()),
            0,
            &[],
            &all,
        ),
        tag("Left", &node("IntProperty", &[]), 0x20, &[], &[]),
        tag("Off", &node("BoolProperty", &[]), 0x20, &[], &[]),
    ]);
    assert_eq!((code, err.as_str()), (0, ""), "{out}");
    assert_eq!(
        out,
        "Score\tIntProperty\t4 bytes\t42\n\
         On\tBoolProperty\t0 bytes\ttrue\n\
         Raw[3]\tByteProperty None\t1 bytes\t7\n\
         At\tStructProperty Vector\t24 bytes\t(1.0, 2.0, 3.5)\n\
         Items\tArrayProperty StructProperty\t168 bytes\t1 items\n  \
         [0]\n    \
         Items\tStructProperty Item\t45 bytes\n      \
         Id\tIntProperty\t4 bytes\t1\n    \
         Last\tIntProperty\t4 bytes\t2\n\
         Path\tArrayProperty StructProperty\t52 bytes\t2 items\n  \
         [0]\t(1.0, 2.0, 3.5)\n  \
         [1]\t(1.0, 2.0, 3.5)\n\
         Tags\tStructProperty Tags\t2 bytes\n\
         Map\tMapProperty NameProperty X\t8 bytes\n\
         New\tStructProperty Vector\t24 bytes\n  \
         (15 bytes after the fields aren't read)\n\
         All\tArrayProperty StructProperty\t28 bytes\t1 items\n  \
         [0]\n  \
         (15 bytes after the fields aren't read)\n\
         Left\tIntProperty\t0 bytes\t(skipped, it has no value)\n\
         Off\tBoolProperty\t0 bytes\t(skipped, it has no value)\n"
    );
}

#[test]
fn a_damaged_list_is_unreadable() {
    let item = node("StructProperty", &[node("Item", &[])]);
    // Without None at the end.
    let one = number("Id", 1);
    let array = node("ArrayProperty", std::slice::from_ref(&item));
    let items = [&[2, 0, 0, 0], &one[..], &fstring("None"), &one].concat();
    let (code, out, err) = listing(&[
        tag("One", &item, 0, &[], &one),
        tag("Two", &array, 0, &[], &items),
        tag(
            "Few",
            &array,
            0,
            &[],
            &[&[5, 0, 0, 0], &one[..], &fstring("None")].concat(),
        ),
        number("Last", 2),
    ]);
    assert_eq!(code, 1, "{out}");
    assert_eq!(
        out.matches("  (unreadable: the property list ends").count(),
        2
    );
    assert!(out.ends_with("Last\tIntProperty\t4 bytes\t2\n"), "{out}");
    assert!(
        out.contains("  (unreadable: the array declares 5 items"),
        "{out}"
    );
    assert!(err.contains("incomplete, with 3 of its values"), "{err}");
}

#[test]
fn an_empty_soft_path_has_no_bytes_to_report() {
    let none = fstring("None");
    let path = [&none[..], &none, &[0; 4]].concat();
    // Unreal says that the struct is raw bytes, and what doesn't say so is read as in older saves.
    for flags in [0x08, 0] {
        for (name, noted) in [("SoftObjectPath", false), ("X", flags == 0)] {
            let kind = node("StructProperty", &[node(name, &[])]);
            let (code, out, _) = listing(&[tag("Path", &kind, flags, &[], &path)]);
            assert_eq!((code, out.contains("aren't read")), (0, noted), "{out}");
        }
    }
}

/// Version 1011 adds extensions to the older tag, and the first byte can announce another one.
#[test]
fn old_tags_with_extensions() {
    let folder = Folder::new();
    for extension in [&[0][..], &[2, 0, 0, 0, 0, 0]] {
        let mut score = int("Score", 42);
        let at = score.len() - 4;
        score.splice(at..at, extension.iter().copied());
        let path = folder.write("a.sav", &save(Some(1011), &[vec![2, 0], score]));
        let (code, out, err) = props(&path, "0");
        assert!(
            out.ends_with("\nScore\tIntProperty\t4 bytes\t42\n"),
            "{err}"
        );
        assert_eq!(code, 0);
    }
}

#[test]
fn types_have_limits() {
    let mut deep = node("a", &[]);
    for _ in 0..9 {
        deep = node("a", &[deep]);
    }
    for (kind, message) in [
        (deep, "type 'a' with 0 parameters"),
        (
            node("b", &vec![node("c", &[]); 3]),
            "type 'b' with 3 parameters",
        ),
        (node(&"n".repeat(64 << 10), &[]), "past the limit of 65536"),
        (node("StructProperty", &[]), "is a struct without a type"),
    ] {
        let (code, _, err) = listing(&[tag("X", &kind, 0, &[], &[])]);
        assert!(code == 1 && err.contains(message), "{err}");
    }
}
