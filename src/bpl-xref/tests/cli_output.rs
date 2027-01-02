#![forbid(unsafe_code)]

//! The command line. What it does with an output that cannot be written, with
//! text from outside in its errors and with `--`.

use std::ffi::{OsStr, OsString};
use std::io::Read;
#[cfg(target_os = "linux")]
use std::io::{ErrorKind, Write};
#[cfg(target_os = "linux")]
use std::os::fd::OwnedFd;
#[cfg(unix)]
use std::os::unix::net::UnixDatagram;
#[cfg(target_os = "linux")]
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
#[cfg(target_os = "linux")]
use std::process::Child;
use std::process::{Command, Stdio};
use std::sync::Mutex;

#[path = "support/locate_images.rs"]
mod locate_images;
use locate_images::*;

#[path = "support/assembly.rs"]
mod assembly;
#[path = "support/class_images.rs"]
mod class_images;

#[path = "support/probe_image.rs"]
mod probe_image;

#[path = "cli_output/limits.rs"]
mod limits;

#[path = "cli_output/status.rs"]
mod status;

const CLOSED_PIPE: i32 = 141;

/// One command of every name, each with an answer on stdout for [`image`].
/// `{file}` stands for the image.
const ANSWERS: &[&[&str]] = &[
    &["strings", "{file}"],
    &["str", "{file}", "Hello"],
    &["calls", "{file}", "Dispatch"],
    &["flags", "{file}"],
    &["dfm", "{file}", "--all"],
    &["vmt", "{file}"],
    &["enum", "{file}", "TColor"],
    &["case", "{file}", "401100"],
    &["fingerprint", "{file}", "Dispatch"],
];

const COMMANDS: &[&str] = &[
    "strings",
    "str",
    "calls",
    "flags",
    "dfm",
    "vmt",
    "enum",
    "case",
    "fingerprint",
];

/// An image that every command answers something about.
fn image(test: &str) -> PathBuf {
    let mut pe = Pe::new();
    pe.export("Dispatch", 0x1100);
    // push ebp; mov ebp, esp; pop ebp; ret
    pe.code(0x1100, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    // call Dispatch; ret
    pe.code(0x1110, &[0xe8, 0xeb, 0xff, 0xff, 0xff, 0xc3]);
    // An AnsiString literal and `mov eax, literal; ret`, which refers to it.
    pe.code(0x1200, &[0xff, 0xff, 0xff, 0xff, 5, 0, 0, 0]);
    pe.code(0x1208, b"Hello\0");
    pe.code(0x1140, &[0xb8]);
    pe.pointer(0x1141, 0x1208);
    pe.code(0x1145, &[0xc3]);
    // jmp [IAT], an import thunk.
    pe.import = Some(("Beep".to_owned(), DATA_RVA + 0x900));
    pe.code(0x1150, &[0xff, 0x25]);
    pe.pointer(0x1152, DATA_RVA + 0x900);
    // The type info of `TColor = (clRed, clBlue)`.
    pe.code(0x1300, b"\x03\x06TColor\x01");
    pe.code(0x1309, &[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]);
    pe.code(0x1315, b"\x05clRed\x06clBlue");
    // A VMT of `TThing`, with the 19 slots before it.
    pe.code(0x1400, b"\x06TThing");
    let slots = 0x1420;
    pe.code(slots, &[0; 80]);
    pe.pointer(slots, slots + 76);
    pe.pointer(slots + 8 * 4, 0x1400);
    pe.code(slots + 9 * 4, &8u32.to_le_bytes());
    let mut data = pe.build();
    add_form(&mut data);
    let path =
        std::env::temp_dir().join(format!("bpl-cli-output-{}-{test}.exe", std::process::id()));
    std::fs::write(&path, data).unwrap();
    path
}

/// A resource directory in `.data` with one form, `TForm1`.
fn add_form(data: &mut [u8]) {
    const RESOURCES: u32 = DATA_RVA + 0xa00;
    let base = HEADERS + TEXT_RAW + (RESOURCES - DATA_RVA) as usize;
    // Type 10 (RCDATA), name 1, language 0x409, each in its directory.
    for (directory, id, next) in [
        (0x00, 10u32, 0x8000_0018u32),
        (0x18, 1, 0x8000_0030),
        (0x30, 0x409, 0x48),
    ] {
        put16(data, base + directory + 14, 1);
        put32(data, base + directory + 16, id);
        put32(data, base + directory + 20, next);
    }
    let form = b"TPF0\x06TForm1\x05Form1\0\0";
    put32(data, base + 0x48, RESOURCES + 0x60);
    put32(data, base + 0x4c, form.len() as u32);
    data[base + 0x60..base + 0x60 + form.len()].copy_from_slice(form);
    put32(data, OPTIONAL + 96 + 2 * 8, RESOURCES);
    put32(data, OPTIONAL + 96 + 2 * 8 + 4, 0x100);
}

/// Where a stream of the binary goes.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Sink {
    Read,
    /// A pipe whose reader has already closed it.
    Closed,
    /// `/dev/null`, or `NUL`, open only for reading, which refuses a write.
    ReadOnly,
    #[cfg(target_os = "linux")]
    Full,
}

/// Held from the creation of a pipe to the spawn, so no child that another
/// test spawns inherits the reader of a pipe that is meant to be closed.
static SPAWN: Mutex<()> = Mutex::new(());

struct Ran {
    status: Option<i32>,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}

fn stdio(sink: Sink) -> Stdio {
    match sink {
        Sink::Read => Stdio::piped(),
        Sink::Closed => {
            let (reader, writer) = std::io::pipe().unwrap();
            drop(reader);
            writer.into()
        }
        Sink::ReadOnly => std::fs::File::open(if cfg!(windows) { "NUL" } else { "/dev/null" })
            .unwrap()
            .into(),
        #[cfg(target_os = "linux")]
        Sink::Full => std::fs::OpenOptions::new()
            .write(true)
            .open("/dev/full")
            .unwrap()
            .into(),
    }
}

fn command(file: &Path, args: &[&str]) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_bpl-xref"));
    command.args(args.iter().map(|&arg| {
        if arg == "{file}" {
            file.as_os_str()
        } else {
            OsStr::new(arg)
        }
    }));
    command.stdin(Stdio::null());
    command
}

fn run(file: &Path, args: &[&str], stdout: Sink, stderr: Sink) -> Ran {
    let child = {
        let _spawn = SPAWN
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        command(file, args)
            .stdout(stdio(stdout))
            .stderr(stdio(stderr))
            .spawn()
            .unwrap()
    };
    let output = child.wait_with_output().unwrap();
    Ran {
        status: output.status.code(),
        stdout: output.stdout,
        stderr: output.stderr,
    }
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

fn helps() -> Vec<Vec<&'static str>> {
    let mut helps = vec![vec!["--help"], vec!["-h"]];
    helps.extend(COMMANDS.iter().map(|&command| vec![command, "--help"]));
    helps
}

/// Every answer and every help, checked to reach a pipe that is read.
fn outputs(file: &Path) -> Vec<Vec<&'static str>> {
    let mut outputs = helps();
    outputs.extend(ANSWERS.iter().map(|args| args.to_vec()));
    for args in &outputs {
        let ran = run(file, args, Sink::Read, Sink::Read);
        assert_eq!(ran.status, Some(0), "{args:?} {}", text(&ran.stderr));
        assert!(!ran.stdout.is_empty(), "{args:?}");
    }
    outputs
}

/// The answers are short enough to stay in the buffer of the writer, so the
/// closed pipe shows only when the buffer is flushed.
#[test]
fn a_closed_pipe_ends_every_output_silently() {
    let path = image("closed");
    for args in outputs(&path) {
        let ran = run(&path, &args, Sink::Closed, Sink::Read);
        assert_eq!(
            (ran.status, text(&ran.stderr)),
            (Some(CLOSED_PIPE), String::new()),
            "{args:?}"
        );
    }
    std::fs::remove_file(path).unwrap();
}

/// As `bpl-xref ... | head`. The answer is larger than a pipe holds, so the
/// binary is still writing when the reader leaves.
#[test]
fn a_reader_that_leaves_halfway_ends_the_answer_silently() {
    let path = image("halfway");
    let mut args = vec!["case", "{file}"];
    args.resize(6002, "0");
    let whole = run(&path, &args, Sink::Read, Sink::Read);
    assert_eq!(whole.status, Some(0));
    assert!(whole.stdout.len() > 128 << 10, "{}", whole.stdout.len());
    let mut child = {
        let _spawn = SPAWN
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        command(&path, &args)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap()
    };
    let mut reader = child.stdout.take().unwrap();
    let mut first = [0; 64];
    reader.read_exact(&mut first).unwrap();
    drop(reader);
    let output = child.wait_with_output().unwrap();
    assert_eq!(first[..], whole.stdout[..64]);
    assert_eq!(
        (output.status.code(), text(&output.stderr)),
        (Some(CLOSED_PIPE), String::new())
    );
    std::fs::remove_file(path).unwrap();
}

/// A socket whose send buffer is full, so that the first write of a child
/// waits, and the end that would read it.
#[cfg(target_os = "linux")]
fn full_socket() -> (UnixStream, UnixStream) {
    let (mut writer, reader) = UnixStream::pair().unwrap();
    writer.set_nonblocking(true).unwrap();
    for size in [65536, 4096, 1] {
        loop {
            match writer.write(&vec![0; size]) {
                Ok(_) => {}
                Err(error) if error.kind() == ErrorKind::WouldBlock => break,
                Err(error) => panic!("{error}"),
            }
        }
    }
    writer.set_nonblocking(false).unwrap();
    (writer, reader)
}

/// Waits until `child`, which has one thread, sleeps or has ended. With a
/// full socket, it sleeps in its write.
#[cfg(target_os = "linux")]
fn wait_until_asleep(child: &Child) {
    let path = format!("/proc/{}/stat", child.id());
    loop {
        let stat = std::fs::read_to_string(&path).unwrap();
        // The state follows the name, which is in parentheses.
        let (_, rest) = stat.rsplit_once(") ").unwrap();
        if rest.starts_with(['S', 'Z']) {
            return;
        }
        std::thread::yield_now();
    }
}

/// The status of `args` and what it wrote to the other stream, when the
/// reader of stdout or of stderr closes its socket with data still unread
/// while the binary waits to write. The write then fails with `ECONNRESET`
/// and not with `EPIPE`.
#[cfg(target_os = "linux")]
fn left_socket(file: &Path, args: &[&str], stderr: bool) -> (Option<i32>, Vec<u8>) {
    let (child, reader) = {
        let _spawn = SPAWN
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        let (writer, reader) = full_socket();
        let writer = Stdio::from(OwnedFd::from(writer));
        let mut command = command(file, args);
        if stderr {
            command.stdout(Stdio::piped()).stderr(writer);
        } else {
            command.stdout(writer).stderr(Stdio::piped());
        }
        (command.spawn().unwrap(), reader)
    };
    wait_until_asleep(&child);
    drop(reader);
    let output = child.wait_with_output().unwrap();
    let other = if stderr { output.stdout } else { output.stderr };
    (output.status.code(), other)
}

/// Many programs that run others, Node among them, give them sockets and not
/// pipes.
#[cfg(target_os = "linux")]
#[test]
fn a_socket_reader_that_leaves_ends_the_answer_silently() {
    let path = image("socket");
    let mut long = vec!["case", "{file}"];
    long.resize(2002, "0");
    let mut all = outputs(&path);
    all.push(long);
    for args in all {
        let (status, stderr) = left_socket(&path, &args, false);
        assert_eq!(
            (status, text(&stderr)),
            (Some(CLOSED_PIPE), String::new()),
            "{args:?}"
        );
    }
    std::fs::remove_file(path).unwrap();
}

#[cfg(target_os = "linux")]
#[test]
fn a_socket_reader_of_stderr_that_leaves_ends_a_run_as_a_closed_pipe() {
    let path = image("stderr-socket");
    for &(args, status) in DIAGNOSED {
        let stdout = diagnosed(&path, args, status);
        assert_eq!(
            left_socket(&path, args, true),
            (Some(CLOSED_PIPE), stdout),
            "{args:?}"
        );
    }
    std::fs::remove_file(path).unwrap();
}

#[test]
fn a_run_with_nothing_to_write_keeps_its_status_on_a_closed_pipe() {
    let path = image("nothing");
    let ran = run(
        &path,
        &["str", "{file}", "absent"],
        Sink::Closed,
        Sink::Read,
    );
    assert_eq!(
        (ran.status, text(&ran.stderr)),
        (Some(1), "bpl-xref: no match\n".to_owned())
    );
    let ran = run(&path, &["strings", "-40"], Sink::Closed, Sink::Read);
    assert_eq!(ran.status, Some(1));
    assert!(text(&ran.stderr).starts_with("bpl-xref: -40: "));
    std::fs::remove_file(path).unwrap();
}

/// A full disk is an error that speaks of the output, not of the file.
#[cfg(target_os = "linux")]
#[test]
fn a_full_output_is_an_error_about_the_output() {
    let path = image("full");
    let full = std::io::Error::from_raw_os_error(28);
    let expected = format!("bpl-xref: cannot write output: {full}\n");
    let mut long = vec!["case", "{file}"];
    long.resize(2002, "0");
    let mut all = outputs(&path);
    all.push(long);
    for args in all {
        let ran = run(&path, &args, Sink::Full, Sink::Read);
        assert_eq!(
            (ran.status, text(&ran.stderr)),
            (Some(1), expected.clone()),
            "{args:?}"
        );
    }
    std::fs::remove_file(path).unwrap();
}

/// A stream open only for reading refuses the write with an error that is not
/// about a pipe, and `io::Stdout` hides it on Unix.
#[test]
fn a_refused_output_is_an_error_about_the_output() {
    let path = image("refused");
    let mut long = vec!["case", "{file}"];
    long.resize(2002, "0");
    let mut all = outputs(&path);
    all.push(long);
    for args in all {
        let ran = run(&path, &args, Sink::ReadOnly, Sink::Read);
        let stderr = text(&ran.stderr);
        assert_eq!(ran.status, Some(1), "{args:?} {stderr}");
        assert!(
            stderr.starts_with("bpl-xref: cannot write output: "),
            "{args:?} {stderr}"
        );
        assert_eq!(stderr.lines().count(), 1, "{args:?} {stderr}");
    }
    std::fs::remove_file(path).unwrap();
}

/// A run of each kind of diagnostic, with the status it has when the
/// diagnostic is written. There is a usage error of every command, a file
/// that can't be read, a query with no answer and an answer with a summary.
const DIAGNOSED: &[(&[&str], i32)] = &[
    (&[], 2),
    (&["nothing"], 2),
    (&["strings"], 2),
    (&["strings", "{file}", "extra"], 2),
    (&["str"], 2),
    (&["str", "{file}", "-x"], 2),
    (&["calls"], 2),
    (&["calls", "{file}", "Dispatch", "-x"], 2),
    (&["flags"], 2),
    (&["flags", "{file}", "401000"], 2),
    (&["flags", "{file}", "401000", "x"], 2),
    (&["flags", "{file}", "401000", "401000"], 2),
    (&["dfm"], 2),
    (&["dfm", "{file}", "-x"], 2),
    (&["vmt"], 2),
    (&["vmt", "{file}", "-x"], 2),
    (&["enum"], 2),
    (&["enum", "{file}", "-x"], 2),
    (&["case"], 2),
    (&["case", "{file}", "-x"], 2),
    (&["case", "{file}", "x"], 2),
    (&["fingerprint"], 2),
    (&["fingerprint", "{file}", "0", "--depth", "x"], 2),
    (&["fingerprint", "{file}", "0", "-x"], 2),
    (&["strings", "-40"], 1),
    (&["str", "{file}", "absent"], 1),
    (&["calls", "{file}", "absent"], 1),
    (&["flags", "{file}", "1", "2"], 0),
    (&["dfm", "{file}", "absent"], 1),
    (&["vmt", "{file}", "absent"], 1),
    (&["enum", "{file}", "absent"], 1),
    (&["fingerprint", "{file}", "absent"], 1),
    (&["str", "{file}", "Hello"], 0),
    (&["calls", "{file}", "Dispatch"], 0),
    (&["flags", "{file}"], 0),
];

/// The status of `args` and what it wrote to stdout, with both streams read.
fn diagnosed(file: &Path, args: &[&str], status: i32) -> Vec<u8> {
    let ran = run(file, args, Sink::Read, Sink::Read);
    assert_eq!(ran.status, Some(status), "{args:?} {}", text(&ran.stderr));
    assert!(!ran.stderr.is_empty(), "{args:?}");
    ran.stdout
}

#[test]
fn a_closed_stderr_ends_a_run_with_a_diagnostic_as_a_closed_pipe() {
    let path = image("stderr-closed");
    for &(args, status) in DIAGNOSED {
        let stdout = diagnosed(&path, args, status);
        let ran = run(&path, args, Sink::Read, Sink::Closed);
        assert_eq!(
            (ran.status, ran.stdout),
            (Some(CLOSED_PIPE), stdout),
            "{args:?}"
        );
        // As `2>&1 | head`, with nobody left to read either.
        let ran = run(&path, args, Sink::Closed, Sink::Closed);
        assert_eq!(ran.status, Some(CLOSED_PIPE), "{args:?}");
    }
    // Nothing to say, nothing lost.
    let ran = run(&path, &["strings", "{file}"], Sink::Read, Sink::Closed);
    assert_eq!(ran.status, Some(0));
    std::fs::remove_file(path).unwrap();
}

/// A diagnostic lost to a full disk leaves a failed run with its status and
/// makes a successful one fail, since its summary or warnings are gone.
#[cfg(target_os = "linux")]
#[test]
fn a_full_stderr_fails_a_run_that_loses_a_diagnostic() {
    let path = image("stderr-full");
    for &(args, status) in DIAGNOSED {
        let stdout = diagnosed(&path, args, status);
        let ran = run(&path, args, Sink::Read, Sink::Full);
        assert_eq!(
            (ran.status, ran.stdout),
            (Some(status.max(1)), stdout),
            "{args:?}"
        );
        // The status of a full output does not depend on stderr.
        let ran = run(&path, args, Sink::Full, Sink::Full);
        assert_eq!(ran.status, Some(status.max(1)), "{args:?}");
    }
    let ran = run(&path, &["strings", "{file}"], Sink::Full, Sink::Closed);
    assert_eq!(ran.status, Some(1));
    std::fs::remove_file(path).unwrap();
}

/// As a full disk, for a stream that refuses the write.
#[test]
fn a_refused_stderr_fails_a_run_that_loses_a_diagnostic() {
    let path = image("stderr-refused");
    for &(args, status) in DIAGNOSED {
        let stdout = diagnosed(&path, args, status);
        let ran = run(&path, args, Sink::Read, Sink::ReadOnly);
        assert_eq!(
            (ran.status, ran.stdout),
            (Some(status.max(1)), stdout),
            "{args:?}"
        );
        let ran = run(&path, args, Sink::ReadOnly, Sink::ReadOnly);
        assert_eq!(ran.status, Some(status.max(1)), "{args:?}");
    }
    let ran = run(&path, &["strings", "{file}"], Sink::Read, Sink::ReadOnly);
    assert_eq!(ran.status, Some(0));
    std::fs::remove_file(path).unwrap();
}

/// Each write to a datagram socket arrives on its own, so a message written
/// in pieces shows, as it would between the lines of another writer of a log.
#[cfg(unix)]
#[test]
fn every_diagnostic_is_written_in_whole_lines() {
    let path = image("whole-lines");
    for &(args, status) in DIAGNOSED {
        let (writer, reader) = UnixDatagram::pair().unwrap();
        reader.set_nonblocking(true).unwrap();
        let mut child = {
            let _spawn = SPAWN
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            command(&path, args)
                .stdout(Stdio::null())
                .stderr(std::os::fd::OwnedFd::from(writer))
                .spawn()
                .unwrap()
        };
        let mut writes = Vec::new();
        let mut buffer = [0; 2048];
        loop {
            // Looked at before the read, so nothing sent before the end stays.
            let ended = child.try_wait().unwrap();
            match reader.recv(&mut buffer) {
                Ok(length) => writes.push(text(&buffer[..length])),
                Err(error) => {
                    assert_eq!(error.kind(), std::io::ErrorKind::WouldBlock);
                    if let Some(ended) = ended {
                        assert_eq!(ended.code(), Some(status), "{args:?}");
                        break;
                    }
                    std::thread::yield_now();
                }
            }
        }
        assert!(!writes.is_empty(), "{args:?}");
        assert!(
            writes.iter().all(|write| write.ends_with('\n')),
            "{args:?} {writes:?}"
        );
    }
    std::fs::remove_file(path).unwrap();
}

/// A terminal escape, a line break, DEL, a C1 control, a right-to-left
/// override and a line separator, between ordinary characters.
const HOSTILE: &str = "a\u{1b}[2J\n\u{7f}\u{9b}\u{202e}\u{2028}z";
const HOSTILE_SHOWN: &str = r"a\u{1b}[2J\n\u{7f}\u{9b}\u{202e}\u{2028}z";

/// An argument that is not Unicode, a byte that is not UTF-8 on Unix and a
/// lone surrogate on Windows, and how a message shows it.
fn not_unicode() -> (OsString, &'static str) {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStringExt;
        (OsString::from_vec(b"a\xffz".to_vec()), r"a\xffz")
    }
    #[cfg(windows)]
    {
        use std::os::windows::ffi::OsStringExt;
        (
            OsString::from_wide(&[0x61, 0xd800, 0x7a]),
            r"a\xed\xa0\x80z",
        )
    }
}

/// Status and stderr of `args`, which write nothing to stdout.
fn refused(args: &[&OsStr]) -> (Option<i32>, String) {
    let child = {
        let _spawn = SPAWN
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        Command::new(env!("CARGO_BIN_EXE_bpl-xref"))
            .args(args)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap()
    };
    let output = child.wait_with_output().unwrap();
    assert!(output.stdout.is_empty(), "{args:?}");
    let stderr = String::from_utf8(output.stderr).unwrap();
    (output.status.code(), stderr)
}

#[test]
fn a_path_in_an_error_is_escaped() {
    let (raw, raw_shown) = not_unicode();
    // Printable characters stay, backslashes and quotes of a path included.
    let plain = "ação 'x' \"y\" \\z 日本";
    for (path, shown) in [
        (OsString::from(HOSTILE), HOSTILE_SHOWN),
        (raw, raw_shown),
        (OsString::from(plain), plain),
    ] {
        let error = std::fs::metadata(&path).unwrap_err();
        for command in COMMANDS {
            let mut args = vec![OsStr::new(command), &path];
            match *command {
                "str" | "enum" => args.push(OsStr::new("x")),
                "calls" | "case" | "fingerprint" => args.push(OsStr::new("401000")),
                _ => {}
            }
            assert_eq!(
                refused(&args),
                (Some(1), format!("bpl-xref: {shown}: {error}\n")),
                "{command}"
            );
        }
    }
}

#[test]
fn an_argument_in_a_usage_error_is_escaped() {
    let option = OsString::from(format!("-{HOSTILE}"));
    let shown = format!("-{HOSTILE_SHOWN}");
    let (raw, raw_shown) = not_unicode();
    let dash_raw = {
        let mut dash = OsString::from("-");
        dash.push(&raw);
        dash
    };
    let os = OsStr::new;
    let ends_with = |args: &[&OsStr], tail: String| {
        let (status, stderr) = refused(args);
        assert_eq!(status, Some(2), "{args:?}");
        assert!(stderr.ends_with(&tail), "{args:?} {stderr:?}");
        // The escapes leave no line break or control of the argument behind.
        assert_eq!(stderr.lines().count(), 2, "{args:?} {stderr:?}");
    };
    let unrecognized = |rest: &str| format!("error: unrecognized arguments: {rest}\n");
    let f = os("f");
    // Every command that names what it does not take.
    ends_with(&[os("strings"), f, &option], unrecognized(&shown));
    ends_with(
        &[os("flags"), f, f, f, &option, &raw],
        unrecognized(&format!("{shown} {raw_shown}")),
    );
    for command in ["str", "dfm", "vmt", "enum", "case", "fingerprint"] {
        ends_with(&[os(command), &option], unrecognized(&shown));
    }
    ends_with(&[os("calls"), f, f, &option], unrecognized(&shown));
    // The other commands take an option that is not Unicode as a name.
    for command in ["str", "fingerprint"] {
        ends_with(
            &[os(command), &dash_raw],
            unrecognized(&format!("-{raw_shown}")),
        );
    }
    let hostile = os(HOSTILE);
    ends_with(
        &[os("case"), f, hostile],
        format!("invalid hex address: '{HOSTILE_SHOWN}'\n"),
    );
    ends_with(
        &[os("case"), f, &raw],
        format!("invalid hex address: '{raw_shown}'\n"),
    );
    for value in [(hostile, HOSTILE_SHOWN), (&raw, raw_shown)] {
        ends_with(
            &[os("fingerprint"), f, os("0"), os("--depth"), value.0],
            format!("argument --depth: invalid int value: '{}'\n", value.1),
        );
    }
    let joined = os("--depth=a\u{1b}");
    ends_with(
        &[os("fingerprint"), f, os("0"), joined],
        "argument --depth: invalid int value: 'a\\u{1b}'\n".to_owned(),
    );
    // The unknown command is quoted, and escaped as Rust quotes a string.
    let (status, stderr) = refused(&[hostile]);
    assert_eq!(status, Some(2));
    assert_eq!(stderr.lines().count(), 2, "{stderr:?}");
    assert!(
        stderr.ends_with(
            "error: unknown command \"a\\u{1b}[2J\\n\\u{7f}\\u{9b}\\u{202e}\\u{2028}z\"\n"
        ),
        "{stderr:?}"
    );
}

/// The two commands that name an address they don't know already quote it
/// as Python does, with its escapes.
#[test]
fn an_unknown_name_is_quoted_with_escapes() {
    let path = image("unknown");
    for command in ["calls", "fingerprint"] {
        let (status, stderr) = refused(&[command.as_ref(), path.as_os_str(), HOSTILE.as_ref()]);
        assert_eq!(status, Some(1), "{command} {stderr:?}");
        assert_eq!(
            stderr,
            "bpl-xref: 'a\\x1b[2J\\n\\x7f\\x9b\\u202e\\u2028z' is neither a hex address \
             nor an export name\n",
            "{command}"
        );
    }
    std::fs::remove_file(path).unwrap();
}

/// The stdout of `args`, which succeed.
fn answer(file: &Path, args: &[&str]) -> Vec<u8> {
    let ran = run(file, args, Sink::Read, Sink::Read);
    assert_eq!(ran.status, Some(0), "{args:?} {}", text(&ran.stderr));
    ran.stdout
}

#[test]
fn two_dashes_end_the_options_of_every_command() {
    let path = image("dashes");
    for &args in ANSWERS {
        let plain = answer(&path, args);
        // The options stay before the dashes, where they are still options.
        let (options, names): (Vec<&str>, Vec<&str>) =
            args[1..].iter().partition(|arg| arg.starts_with("--"));
        let mut dashed = vec![args[0]];
        dashed.extend(options);
        dashed.push("--");
        dashed.extend(names);
        assert_eq!(answer(&path, &dashed), plain, "{dashed:?}");
    }
    // Between the positionals too.
    assert_eq!(
        answer(&path, &["strings", "{file}", "--"]),
        answer(&path, &["strings", "{file}"])
    );
    assert_eq!(
        answer(&path, &["flags", "{file}", "--", "401000", "402000"]),
        answer(&path, &["flags", "{file}", "401000", "402000"])
    );
    // What follows is a name, even one that asks for help.
    let not_found = std::fs::metadata("--help").unwrap_err();
    for args in [
        &["strings", "--", "--help"][..],
        &["flags", "--", "--help"],
        &["str", "--", "--help", "1"],
        &["calls", "--", "--help", "1"],
        &["dfm", "--", "--help", "1"],
        &["vmt", "--", "--help", "1"],
        &["enum", "--", "--help", "1"],
        &["case", "--", "--help", "1"],
        &["fingerprint", "--", "--help", "1"],
    ] {
        let ran = run(&path, args, Sink::Read, Sink::Read);
        assert_eq!(
            (ran.status, text(&ran.stderr)),
            (Some(1), format!("bpl-xref: --help: {not_found}\n")),
            "{args:?}"
        );
    }
    // A needle that starts with a dash.
    for needle in ["-x", "-h", "--"] {
        let ran = run(
            &path,
            &["str", "{file}", "--", needle],
            Sink::Read,
            Sink::Read,
        );
        assert_eq!(
            (ran.status, text(&ran.stderr)),
            (Some(1), "bpl-xref: no match\n".to_owned()),
            "{needle}"
        );
    }
    std::fs::remove_file(path).unwrap();
}

#[test]
fn two_dashes_leave_the_usage_errors_of_argparse() {
    let path = image("usage");
    let os = OsStr::new;
    for (args, tail) in [
        (
            &["strings", "--"][..],
            "error: the following arguments are required: file\n",
        ),
        (
            &["flags", "--"],
            "error: the following arguments are required: file\n",
        ),
        (
            &["strings", "--", "a", "-h"],
            "error: unrecognized arguments: -h\n",
        ),
        (
            &["flags", "--", "a", "1", "2", "--"],
            "error: unrecognized arguments: --\n",
        ),
        (
            &["fingerprint", "f", "0", "--depth", "--"],
            "error: argument --depth: expected one argument\n",
        ),
    ] {
        let args: Vec<&OsStr> = args.iter().map(|&arg| os(arg)).collect();
        let (status, stderr) = refused(&args);
        assert_eq!(status, Some(2), "{args:?}");
        assert!(stderr.ends_with(tail), "{args:?} {stderr:?}");
    }
    // Help before the dashes is still help.
    for command in COMMANDS {
        assert!(!answer(&path, &[command, "-h", "--"]).is_empty());
    }
    std::fs::remove_file(path).unwrap();
}

/// A line longer than the buffer of the writer goes straight to stdout, so
/// the error of that write is the only one and the flush after it succeeds.
#[test]
fn a_line_longer_than_the_buffer_of_the_writer_is_checked_too() {
    let path = image("long");
    let zeros = "0".repeat(20_000);
    let args = ["case", "{file}", &zeros];
    assert!(answer(&path, &args).len() > zeros.len());
    let ran = run(&path, &args, Sink::Closed, Sink::Read);
    assert_eq!(
        (ran.status, text(&ran.stderr)),
        (Some(CLOSED_PIPE), String::new())
    );
    #[cfg(target_os = "linux")]
    {
        let ran = run(&path, &args, Sink::Full, Sink::Read);
        let full = std::io::Error::from_raw_os_error(28);
        assert_eq!(
            (ran.status, text(&ran.stderr)),
            (Some(1), format!("bpl-xref: cannot write output: {full}\n"))
        );
    }
    std::fs::remove_file(path).unwrap();
}
