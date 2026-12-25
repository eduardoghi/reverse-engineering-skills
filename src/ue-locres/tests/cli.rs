//! What the Python tests don't reach. The limits, the messages, hostile names, and an output that can't be written.

// The helpers aren't tests, so clippy.toml doesn't cover them.
#![allow(clippy::arithmetic_side_effects, clippy::unwrap_used)]

use std::ffi::OsStr;
use std::path::PathBuf;
use std::process::{Command, Stdio};

/// A file of version 3, with 3 entries in 2 namespaces.
const FILE: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../tests/fixtures/ue/locres/ue4.27/SomeDLC/en/SomeDLC.locres"
);

fn command<S: AsRef<OsStr>>(args: &[S]) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_ue-locres"));
    command.args(args);
    command
}

/// The exit code, stdout and stderr.
fn run<S: AsRef<OsStr>>(args: &[S]) -> (Option<i32>, String, String) {
    let output = command(args).output().unwrap();
    let text = |bytes| String::from_utf8(bytes).unwrap();
    let (stdout, stderr) = (text(output.stdout), text(output.stderr));
    (output.status.code(), stdout, stderr)
}

fn write(name: &str, data: &[u8]) -> PathBuf {
    let path = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::write(&path, data).unwrap();
    path
}

/// A file of version 1 with one entry, its key made of `size` control characters, that points at no text.
fn long_key(size: u32) -> Vec<u8> {
    let magic = b"\x0e\x14tug\x4a\x03\xfc\x4a\x15\x90\x9d\xc3\x37\x7f\x1b\x01";
    let entry = [
        &[1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
        &(size + 1).to_le_bytes()[..],
    ]
    .concat();
    let key = [vec![1; size as usize], vec![0]].concat();
    [magic, &[0xff; 8][..], &entry, &key, &[0; 8]].concat()
}

#[test]
fn help_and_version_go_to_stdout() {
    let (code, stdout, stderr) = run(&["--help"]);
    assert_eq!((code, stderr.as_str()), (Some(0), ""));
    assert!(stdout.starts_with("usage: ue-locres [-h] [--version] file [text ...]\n"));
    let version = concat!("ue-locres ", env!("CARGO_PKG_VERSION"), " (Rust)\n");
    let expected = (Some(0), version.to_owned(), String::new());
    assert_eq!(run(&["--version"]), expected);
}

#[test]
fn a_wrong_command_line_shows_the_usage() {
    let (code, stdout, stderr) = run(&["file", "-\x1b[2J"]);
    assert_eq!((code, stdout.as_str()), (Some(2), ""));
    let expected = "usage: ue-locres [-h] [--version] file [text ...]\n\
                    ue-locres: error: unrecognized argument: -\\u001b[2J\n";
    assert_eq!(stderr, expected);
}

/// Checks that a file with text outside of ASCII prints as UTF-8, with success, when Python is asked for something else.
fn prints_utf8_with(encoding: &str) {
    let line = "caf\u{e9}\t\u{65e5}\t\u{1f600}\n";
    let strings = line.trim_end().split('\t').map(|text| {
        let units: Vec<u16> = text.encode_utf16().chain([0]).collect();
        let size = -i32::try_from(units.len()).unwrap();
        let units = units.into_iter().flat_map(u16::to_le_bytes);
        size.to_le_bytes().into_iter().chain(units).collect()
    });
    let [namespace, key, text]: [Vec<u8>; 3] = strings.collect::<Vec<_>>().try_into().unwrap();
    let one = [1, 0, 0, 0];
    // A file of version 0, with one entry.
    let data = [&one[..], &namespace, &one, &key, &[0; 4], &text].concat();
    let path = write(&format!("utf8-{}", encoding.replace(':', "-")), &data);
    let mut command = command(&[&path]);
    let output = command.env("PYTHONIOENCODING", encoding).output().unwrap();
    assert_eq!(output.status.code(), Some(0), "{encoding}");
    assert_eq!(String::from_utf8_lossy(&output.stdout), line, "{encoding}");
    assert_eq!(output.stderr, b"", "{encoding}");
}

// The next two are what the executable does where Cargo.toml lists a test of the Python tool as different.

#[test]
fn an_encoding_asked_for_is_ignored() {
    prints_utf8_with("cp1252");
}

#[test]
fn an_error_handler_asked_for_is_ignored() {
    for encoding in [":replace", "ascii:"] {
        prints_utf8_with(encoding);
    }
}

#[test]
fn a_warning_comes_after_the_lines_before_it() {
    let mut data = std::fs::read(FILE).unwrap();
    // The entries end with the index of the last one, and the text table follows.
    let table = u64::from_le_bytes(data[17..25].try_into().unwrap()) as usize;
    data[table - 4..table].copy_from_slice(&[0xff; 4]);
    let path = write("order", &data);
    let both = write("order.txt", b"");
    let out = std::fs::File::create(&both).unwrap();
    let err = out.try_clone().unwrap();
    let mut command = command(&[&path]);
    let status = command.stdout(out).stderr(err).status().unwrap();
    assert_eq!(status.code(), Some(1));
    let shown = std::fs::read_to_string(&both).unwrap();
    let warnings: Vec<bool> = shown
        .lines()
        .map(|l| l.starts_with("ue-locres: "))
        .collect();
    // The last one is about the text that no entry uses now.
    assert_eq!(warnings, [false, false, true, false, true], "{shown}");
}

#[test]
fn a_long_key_is_cut_in_its_warning() {
    let (code, stdout, stderr) = run(&[write("key", &long_key(257))]);
    assert_eq!(code, Some(1));
    assert_eq!(stdout, format!("\t{}\t\n", "\\x01".repeat(257)));
    let key = "\\x01".repeat(256);
    assert_eq!(
        stderr,
        format!("ue-locres: {key}... points past the text table\n")
    );
    let (_, _, stderr) = run(&[write("key", &long_key(256))]);
    assert_eq!(
        stderr,
        format!("ue-locres: {key} points past the text table\n")
    );
}

#[test]
fn a_file_over_the_limit_is_refused() {
    let path = write("large", b"");
    let file = std::fs::File::options().write(true).open(&path).unwrap();
    file.set_len((256 << 20) + 1).unwrap();
    let (code, _, stderr) = run(&[&path]);
    std::fs::remove_file(&path).unwrap();
    assert_eq!(code, Some(1));
    assert!(stderr.ends_with("large: larger than 268435456 bytes\n"));
}

#[test]
fn a_reader_that_stops_early_is_not_an_error() {
    // Far more than a pipe holds, so the program is still writing when the reader goes away.
    let mut child = command(&[write("pipe", &long_key(1 << 20))])
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    drop(child.stdout.take());
    assert_eq!(child.wait().unwrap().code(), Some(141));
}

#[cfg(target_os = "linux")]
#[test]
fn an_endless_file_stops_at_the_limit() {
    let expected = "ue-locres: /dev/zero: larger than 268435456 bytes\n";
    let found = run(&["/dev/zero"]);
    assert_eq!(found, (Some(1), String::new(), expected.to_owned()));
}

#[cfg(target_os = "linux")]
#[test]
fn a_stream_that_takes_nothing_gives_an_exit_code() {
    let full = || {
        std::fs::File::options()
            .write(true)
            .open("/dev/full")
            .unwrap()
    };
    for argument in [FILE, "--help", "--version"] {
        let output = command(&[argument]).stdout(full()).output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{argument}");
        let expected =
            b"ue-locres: can't write the output: No space left on device (os error 28)\n";
        assert_eq!(output.stderr, expected, "{argument}");
    }
    let status = command(&["absent"]).stderr(full()).status().unwrap();
    assert_eq!(status.code(), Some(1));
}

#[test]
fn a_stdout_that_is_only_open_for_reading_is_an_error() {
    // The words are the ones of the system.
    let (device, number) = if cfg!(windows) {
        ("NUL", "(os error 5)\n")
    } else {
        ("/dev/null", "(os error 9)\n")
    };
    for argument in [FILE, "--help", "--version"] {
        let input = std::fs::File::open(device).unwrap();
        let output = command(&[argument]).stdout(input).output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{argument}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.starts_with("ue-locres: can't write the output: "));
        assert!(stderr.ends_with(number), "{stderr}");
    }
}

#[cfg(target_os = "linux")]
#[test]
fn names_are_escaped_in_messages() {
    use std::os::unix::ffi::OsStrExt;

    let name = OsStr::from_bytes(b"caf\xe9\x1b.locres");
    let path = write("x", b"").with_file_name(name);
    std::fs::write(&path, [0; 8]).unwrap();
    let (code, _, stderr) = run(&[&path]);
    assert_eq!(code, Some(1));
    assert!(stderr.contains("caf\\udce9\\u001b.locres: not a readable locres ("));
    std::fs::remove_file(&path).unwrap();
    let (code, _, stderr) = run(&[&path]);
    assert_eq!(code, Some(1));
    assert!(stderr.ends_with("caf\\udce9\\u001b.locres: No such file or directory (os error 2)\n"));
}
