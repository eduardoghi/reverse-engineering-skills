#![forbid(unsafe_code)]

//! What the command line does when its output cannot be written.

use std::ffi::OsStr;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;

#[path = "support/locate_images.rs"]
mod locate_images;
use locate_images::*;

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

/// Windows has no full device. A handle opened only for reading refuses the
/// write with an error that is not about a pipe.
#[cfg(windows)]
#[test]
fn a_refused_output_is_an_error_about_the_output() {
    let path = image("refused");
    for args in outputs(&path) {
        let child = {
            let _spawn = SPAWN
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            command(&path, &args)
                .stdout(std::fs::File::open(&path).unwrap())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap()
        };
        let output = child.wait_with_output().unwrap();
        let stderr = text(&output.stderr);
        assert_eq!(output.status.code(), Some(1), "{args:?} {stderr}");
        assert!(
            stderr.starts_with("bpl-xref: cannot write output: "),
            "{args:?} {stderr}"
        );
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
