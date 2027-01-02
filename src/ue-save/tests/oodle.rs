//! A call with --oodle runs the Python version. Each command line gives the same status, output and
//! messages as that version called directly, with a library that stands in for Oodle, which this
//! project can't distribute.
#![allow(clippy::unwrap_used)]

mod common;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU32, Ordering};

use common::*;

const NAME: &str = if cfg!(windows) {
    "fake.dll"
} else {
    "libfake.so"
};
const PYTHON: &str = if cfg!(windows) { "python" } else { "python3" };
const EXECUTABLE: &str = if cfg!(windows) {
    "ue-save.exe"
} else {
    "ue-save"
};
const SCORE: &str = "Score\tIntProperty\t4 bytes\t42";

/// A copy with the executable and the Python version where a release has them.
struct Copy(PathBuf);

impl Copy {
    fn new() -> Self {
        static NEXT: AtomicU32 = AtomicU32::new(0);
        let (process, next) = (std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed));
        // Beside the built executable, which a hard link needs.
        let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("copy-{process}-{next}"));
        let copy = Self(root);
        let native = copy.0.join("bin/native/here");
        let reference = copy.reference();
        fs::create_dir_all(&native).unwrap();
        fs::create_dir_all(reference.parent().unwrap()).unwrap();
        fs::hard_link(env!("CARGO_BIN_EXE_ue-save"), copy.executable()).unwrap();
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("reference/ue-save");
        fs::copy(source, reference).unwrap();
        copy
    }

    fn executable(&self) -> PathBuf {
        self.0.join("bin/native/here").join(EXECUTABLE)
    }

    fn reference(&self) -> PathBuf {
        self.0.join("src/ue-save/reference/ue-save")
    }
}

impl Drop for Copy {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn compile(out: &Path, options: &[&str]) {
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/stub/oodle.rs");
    let mut rustc = Command::new("rustc");
    rustc.args(["--edition", "2024"]).args(options);
    let output = rustc.arg("-o").arg(out).arg(source).output().unwrap();
    assert!(output.status.success(), "{output:?}");
}

/// A save whose blocks ask the library for `mode`.
fn save_as(folder: &Folder, name: &str, mode: u8) {
    let whole = save(None, &[int("Score", 42)]);
    let block = |part: &[u8]| ([&[0xAA, mode], part].concat(), part.len() as u64);
    let blocks: Vec<_> = whole.chunks(50).map(block).collect();
    folder.write(name, &chunk(&blocks, 50));
}

/// Runs the executable and the Python version in the folder, checks that nothing tells them apart
/// and returns what they gave.
fn same(copy: &Copy, folder: &Folder, args: &[&str]) -> (i32, String, String) {
    let written = folder.path("out.gvas");
    let call = |mut command: Command| {
        let _ = fs::remove_file(&written);
        command.args(args).current_dir(folder.path(""));
        let Output {
            status,
            stdout,
            stderr,
        } = command.output().unwrap();
        (status.code(), stdout, stderr, fs::read(&written).ok())
    };
    let mut python = Command::new(PYTHON);
    python.arg(copy.reference());
    let direct = call(python);
    let through = call(Command::new(copy.executable()));
    assert_eq!(through, direct, "{args:?}");
    let text = |bytes| String::from_utf8(bytes).unwrap();
    (through.0.unwrap(), text(through.1), text(through.2))
}

#[test]
fn every_form_of_the_option_goes_to_python() {
    let (copy, folder) = (Copy::new(), Folder::new());
    compile(&folder.path(NAME), &[]);
    let library = format!(".{}{NAME}", std::path::MAIN_SEPARATOR);
    let library = library.as_str();
    for name in ["a.sav", "--oodle", "a b & %PATH% ^ ! é.sav"] {
        save_as(&folder, name, b'=');
    }
    let reads = |args: &[&str]| {
        let (code, out, err) = same(&copy, &folder, args);
        assert_eq!((code, err.as_str()), (0, ""), "{args:?}");
        assert!(out.contains(SCORE), "{args:?}");
    };
    for option in ["--oodle", "--oodl", "--ood", "--oo", "--o"] {
        reads(&["props", "a.sav", option, library]);
        reads(&["props", &format!("{option}={library}"), "a.sav"]);
    }
    reads(&["props", "--oodle", library, "--depth", "2", "a.sav"]);
    reads(&["props", "a.sav", "--oodle", "missing", "--oodle", library]);
    reads(&["props", "--oodle", library, "--", "a.sav"]);
    reads(&["props", "a b & %PATH% ^ ! é.sav", "--oodle", library]);
    // The file has the name of the option, so the save that it reads needs no library.
    let (code, _, err) = same(&copy, &folder, &["props", "--", "--oodle"]);
    assert!(code == 1 && err.contains("pass --oodle"), "{err}");
    let (code, out, _) = same(
        &copy,
        &folder,
        &["unpack", "a.sav", "out.gvas", "--o", library],
    );
    assert_eq!((code, out.as_str()), (0, ""));

    for args in [
        &["props", "a.sav", "--oodle"][..],
        &["props", "a.sav", "--o"],
        &["--oodle", library, "props", "a.sav"],
        &["props", "--", "a.sav", "--oodle"],
        &["props", "--oodle", "--oodle"],
        &["--oodle"],
    ] {
        assert_eq!(same(&copy, &folder, args).0, 2, "{args:?}");
    }
    // The status of an empty name isn't the same on every system, and what matters is that it fails.
    let (code, _, _) = same(&copy, &folder, &["props", "a.sav", "--oodle="]);
    assert_ne!(code, 0);
    // The error names what it doesn't know, which shows that each argument arrives as it was.
    let odd = [
        "x \"y\" z",
        "",
        "a\\",
        "b\\\"c",
        "%TEMP%",
        "^^&|<>",
        "!d!",
        "é ñ 😀",
        "e\nf",
    ];
    let args = [&["props", "a.sav", "--oodle", library][..], &odd].concat();
    assert_eq!(same(&copy, &folder, &args).0, 2);
    let (_, out, _) = same(&copy, &folder, &["--version", "--oodle", library]);
    assert!(out.starts_with("ue-save (Python)"), "{out}");
    assert_eq!(
        same(&copy, &folder, &["props", "--oodle", library, "-h"]).0,
        0
    );
}

#[test]
fn a_library_that_fails_gives_the_messages_of_python() {
    let (copy, folder) = (Copy::new(), Folder::new());
    compile(&folder.path(NAME), &[]);
    // Windows adds the extension to a name without one.
    compile(&folder.path("without.dll"), &["--cfg", "no_function"]);
    folder.write("text.dll", b"none");
    let relative = |name: &str| format!(".{}{name}", std::path::MAIN_SEPARATOR);
    for (mode, message) in [
        (b'-', "Oodle returned 49 bytes for a block of 50"),
        (b'+', "Oodle returned 51 bytes for a block of 50"),
        (b'?', "Oodle returned 0 bytes for a block of 50"),
    ] {
        save_as(&folder, "a.sav", mode);
        let (code, _, err) = same(
            &copy,
            &folder,
            &["props", "a.sav", "--oodle", &relative(NAME)],
        );
        assert!(code == 1 && err.contains(message), "{err}");
    }
    save_as(&folder, "a.sav", b'=');
    // A name alone isn't taken from the current folder.
    for library in [NAME, "text.dll", "missing.dll"] {
        assert_eq!(
            same(&copy, &folder, &["props", "a.sav", "--oodle", library]).0,
            1
        );
    }
    for library in ["without.dll", "text.dll", "missing.dll"] {
        let args = ["props", "a.sav", "--oodle", &relative(library)];
        assert_eq!(same(&copy, &folder, &args).0, 1, "{library}");
    }

    let mut command = Command::new(copy.executable());
    let (code, _, err) = run(command
        .args(["props", "a.sav"])
        .current_dir(folder.path("")));
    assert!(code == 1 && err.contains("pass --oodle"), "{err}");
}

/// Runs `--oodle` with only `path` as PATH, and expects a refusal with `why`.
fn refused(executable: &Path, folder: &Folder, path: &str, why: &str) {
    let mut command = Command::new(executable);
    command.args(["props", "a.sav", "--oodle", "x"]);
    command.env("PATH", path).current_dir(folder.path(""));
    let (code, out, err) = run(&mut command);
    assert_eq!(
        (code, out.as_str(), err.lines().count()),
        (127, "", 1),
        "{err}"
    );
    assert!(err.starts_with("ue-save: ") && err.contains(why), "{err}");
}

#[test]
fn says_why_when_python_cannot_run() {
    let (copy, folder) = (Copy::new(), Folder::new());
    fs::create_dir(folder.path("empty")).unwrap();
    let empty = folder.path("empty").to_str().unwrap().to_owned();
    refused(&copy.executable(), &folder, &empty, "is not on PATH");
    if cfg!(windows) {
        // Neither the current folder nor what is relative to it is searched.
        folder.write("python.exe", b"MZ");
        fs::create_dir(folder.path("sub")).unwrap();
        folder.write("sub/python.exe", b"MZ");
        refused(
            &copy.executable(),
            &folder,
            ";.;sub;",
            "python.exe is not on PATH",
        );
    }
    // Outside of bin/native, the Python version that is as far above isn't the one of this copy.
    // Each of the two folders counts.
    for place in ["bin/other/here", "lib/native/here"] {
        let moved = copy.0.join(place);
        fs::create_dir_all(&moved).unwrap();
        fs::hard_link(copy.executable(), moved.join(EXECUTABLE)).unwrap();
        refused(
            &moved.join(EXECUTABLE),
            &folder,
            &empty,
            "the Python version is not in this copy",
        );
    }
    fs::remove_file(copy.reference()).unwrap();
    refused(
        &copy.executable(),
        &folder,
        &empty,
        "the Python version is not in this copy",
    );
    // Where cargo puts it, it is in no copy.
    let built = Path::new(env!("CARGO_BIN_EXE_ue-save"));
    refused(
        built,
        &folder,
        &empty,
        "the Python version is not in this copy",
    );
}

/// The interpreter is the python3 of PATH, and no variable of the environment names another.
#[cfg(unix)]
#[test]
fn runs_the_python3_of_path() {
    let (copy, folder) = (Copy::new(), Folder::new());
    // A shell writes it, because a system refuses to run a file while a program that another test
    // starts still holds it open to be written.
    let script = "printf '#!/bin/sh\\necho of PATH\\n' > python3 && chmod +x python3";
    let mut shell = Command::new("/bin/sh");
    shell.args(["-c", script]).current_dir(folder.path(""));
    assert_eq!(run(&mut shell).0, 0);
    let mut command = Command::new(copy.executable());
    command.args(["--version", "--oodle", "x"]);
    command
        .env("PATH", folder.path(""))
        .env("PYTHON", folder.path("missing"));
    let (code, out, err) = run(&mut command);
    assert_eq!((code, out.as_str()), (0, "of PATH\n"), "{err}");
}

/// pyenv-win has a python.bat in PATH, which must not run.
#[cfg(windows)]
#[test]
fn asks_pyenv_win_for_the_python_to_run() {
    let (copy, folder) = (Copy::new(), Folder::new());
    for name in ["shims", "libexec", "versions"] {
        fs::create_dir(folder.path(name)).unwrap();
    }
    folder.write("shims/python.bat", b"@echo wrong\r\n");
    // The first version that it says isn't there.
    folder.write(
        "libexec/pyenv.vbs",
        b"WScript.Echo \"9.9\"\r\nWScript.Echo \"1.0\"\r\n",
    );
    let mut python = Command::new(PYTHON);
    python.args(["-c", "import sys; print(sys.base_prefix)"]);
    let installed = run(&mut python).1.trim().to_owned();
    let version = folder.path("versions\\1.0");
    let mut link = Command::new("cmd");
    link.args(["/c", "mklink", "/J"])
        .arg(&version)
        .arg(installed);
    assert_eq!(run(&mut link).0, 0);

    let mut command = Command::new(copy.executable());
    command.args(["--version", "--oodle", "x"]);
    command
        .env("PATH", folder.path("shims"))
        .env_remove("PYTHONHOME");
    let (code, out, err) = run(&mut command);
    fs::remove_dir(version).unwrap();
    assert_eq!(code, 0, "{err}");
    assert!(out.starts_with("ue-save (Python)"), "{out}");
}
