//! Loads a library that stands in for Oodle, which this project can't distribute.
#![allow(clippy::unwrap_used)]

mod common;

use std::fs;
use std::path::Path;
use std::process::Command;

use common::*;

const NAME: &str = if cfg!(windows) {
    "fake.dll"
} else {
    "libfake.so"
};
const SCORE: &str = "Score\tIntProperty\t4 bytes\t42\n";

fn compile(out: &Path, options: &[&str]) {
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/stub/oodle.rs");
    let mut rustc = Command::new("rustc");
    rustc.args(["--edition", "2024"]).args(options);
    let output = rustc.arg("-o").arg(out).arg(source).output().unwrap();
    assert!(output.status.success(), "{output:?}");
}

/// A save whose blocks ask the library for `mode`.
fn save_in(folder: &Folder, mode: u8) {
    let whole = save(None, &[int("Score", 42)]);
    let block = |part: &[u8]| ([&[0xAA, mode], part].concat(), part.len() as u64);
    let blocks: Vec<_> = whole.chunks(50).map(block).collect();
    folder.write("a.sav", &chunk(&blocks, 50));
}

/// Reads the save from its folder.
fn read(folder: &Folder, library: &Path) -> (i32, String, String) {
    let mut command = command();
    command.args(["props", "a.sav", "--oodle"]).arg(library);
    run(command.current_dir(folder.path("")))
}

#[test]
fn finds_the_library_and_reads_the_save() {
    let folder = Folder::new();
    let library = folder.path(NAME);
    compile(&library, &[]);
    save_in(&folder, b'=');
    let relative = Path::new(".").join(NAME);
    for name in [&library, &relative] {
        let (code, out, err) = read(&folder, name);
        assert_eq!((code, err.as_str()), (0, ""), "{name:?}");
        assert!(out.ends_with(SCORE), "{name:?}");
    }

    // A name alone is only for the loader, because the library beside a save can have come with it.
    let (code, out, err) = read(&folder, Path::new(NAME));
    assert_eq!((code, out.as_str()), (1, ""));
    let hint = format!("If you trust it, write {}", relative.display());
    assert!(err.contains("can't load") && err.contains(&hint), "{err}");
    let elsewhere = Folder::new();
    save_in(&elsewhere, b'=');
    let (code, _, err) = read(&elsewhere, Path::new(NAME));
    assert!(code == 1 && err.contains("can't load") && !err.contains("If you trust it"));
    if cfg!(windows) {
        // Windows adds the extension, which would name the file of the current folder.
        let (code, _, err) = read(&folder, Path::new("fake"));
        assert!(code == 1 && err.contains("can't load"), "{err}");
    } else {
        let mut system = command();
        system.args(["props", "a.sav", "--oodle", NAME]);
        system.env("LD_LIBRARY_PATH", folder.path(""));
        let (_, out, err) = run(system.current_dir(elsewhere.path("")));
        assert!(out.ends_with(SCORE), "{err}");
    }
}

#[test]
fn refuses_what_the_library_gets_wrong() {
    let folder = Folder::new();
    let library = folder.path(NAME);
    compile(&library, &[]);
    for (mode, message) in [
        (b'-', "Oodle returned 49 bytes for a block of 50"),
        (b'+', "Oodle returned 51 bytes for a block of 50"),
        (b'?', "Oodle returned 0 bytes for a block of 50"),
        (b'>', "the Oodle library wrote past the 50 bytes of a block"),
    ] {
        save_in(&folder, mode);
        let (code, out, err) = read(&folder, &library);
        assert_eq!((code, out.as_str()), (1, ""));
        assert!(err.contains(message), "{err}");
    }
}

#[test]
fn refuses_what_is_not_the_library() {
    let folder = Folder::new();
    save_in(&folder, b'=');
    // Windows adds the extension to a name without one.
    let without = folder.path("without.dll");
    compile(&without, &["--cfg", "no_function"]);
    // The same library for another processor, by the field of the header that names it.
    let mut other = fs::read(&without).unwrap();
    let machine = if cfg!(windows) {
        u32::from_le_bytes(other[0x3C..0x40].try_into().unwrap()) as usize + 4
    } else {
        18
    };
    other[machine] ^= 0x55;
    #[cfg(target_os = "linux")]
    let needs = folder.path("needs.dll");
    #[cfg(target_os = "linux")]
    compile(&needs, &["--cfg", "needs_another", "-Crelro-level=partial"]);
    for (library, message) in [
        (without, "it has no OodleLZ_Decompress"),
        #[cfg(target_os = "linux")]
        (needs, "undefined symbol: not_in_any_library"),
        (
            folder.write("other.dll", &other),
            "can't load the Oodle library",
        ),
        (
            folder.write("text.dll", b"none"),
            "can't load the Oodle library",
        ),
        (folder.path("missing.dll"), "can't load the Oodle library"),
    ] {
        let (code, out, err) = read(&folder, &library);
        assert_eq!((code, out.as_str(), err.lines().count()), (1, "", 1));
        assert!(err.contains(message), "{err}");
    }

    let (code, _, err) = run(command().arg("props").arg(folder.path("a.sav")));
    assert!(
        code == 1 && err.contains("pass --oodle with the library"),
        "{err}"
    );
}
