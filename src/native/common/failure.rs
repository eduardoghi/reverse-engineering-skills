//! Messages on stderr and the exit codes that go with them.

#[cfg(unix)]
use std::fs::File;
use std::io::{self, ErrorKind, Write};
#[cfg(unix)]
use std::os::fd::AsFd;
use std::process::ExitCode;
use std::sync::atomic::{AtomicBool, Ordering};

/// What a shell reports for a program that SIGPIPE ends.
const PIPE_CLOSED: u8 = 141;
const WRONG_USAGE: u8 = 2;

static MESSAGE_LOST: AtomicBool = AtomicBool::new(false);

/// Writes `tool: message` to stderr in one write. The caller escapes what isn't its own text.
///
/// Unlike `eprintln`, it doesn't panic when stderr can't be written, so the exit code still says what happened.
pub fn complain(tool: &str, message: &str) {
    let written = to_stderr(format!("{tool}: {message}\n").as_bytes());
    if written.is_err() {
        MESSAGE_LOST.store(true, Ordering::Relaxed);
    }
}

#[cfg(unix)]
fn to_stderr(message: &[u8]) -> io::Result<()> {
    // The lock keeps the messages of two threads apart.
    let mut stderr = io::stderr().lock();
    // `io::Stderr` says that a write worked when stderr is only open for reading, and a file of its own says that it failed.
    match stderr.as_fd().try_clone_to_owned() {
        Ok(own) => File::from(own).write_all(message),
        // With no descriptor to spare, the message still has to go out.
        Err(_) => stderr.write_all(message),
    }
}

#[cfg(not(unix))]
fn to_stderr(message: &[u8]) -> io::Result<()> {
    io::stderr().write_all(message)
}

/// Whether stderr refused a message. A tool that says there what its output leaves out can't end with 0 then.
pub fn message_lost() -> bool {
    MESSAGE_LOST.load(Ordering::Relaxed)
}

/// Reports a wrong command line, with the usage before the message.
pub fn usage_error(tool: &str, usage: &str, message: &str) -> ExitCode {
    let usage = usage.trim_end();
    let _ = io::stderr().write_all(format!("{usage}\n{tool}: {message}\n").as_bytes());
    ExitCode::from(WRONG_USAGE)
}

/// The exit code after stdout refused a write. A reader that stops early, such as head, isn't a problem to report. Anything
/// else, such as a full disk, is reported and gives `code`.
pub fn output_failed(tool: &str, error: &io::Error, code: u8) -> ExitCode {
    if reader_stopped(error) {
        return ExitCode::from(PIPE_CLOSED);
    }
    complain(tool, &format!("can't write the output: {error}"));
    ExitCode::from(code)
}

fn reader_stopped(error: &io::Error) -> bool {
    // Windows has more than one error for this, and Rust doesn't count this one as a broken pipe.
    const ERROR_PIPE_NOT_CONNECTED: i32 = 233;
    error.kind() == ErrorKind::BrokenPipe
        || cfg!(windows) && error.raw_os_error() == Some(ERROR_PIPE_NOT_CONNECTED)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_reader_that_stopped_is_quiet() {
        assert!(reader_stopped(&ErrorKind::BrokenPipe.into()));
        assert!(!reader_stopped(&ErrorKind::StorageFull.into()));
        let not_connected = io::Error::from_raw_os_error(233);
        assert_eq!(reader_stopped(&not_connected), cfg!(windows));
    }

    /// Runs itself again with a stderr that is only for reading, since a test can't change its own.
    #[cfg(unix)]
    #[test]
    fn a_stderr_that_is_only_for_reading_refuses_the_message() {
        const CHILD: &str = "COMPLAIN_TO_A_READ_ONLY_STDERR";
        const LOST: i32 = 3;
        if std::env::var_os(CHILD).is_some() {
            complain("test", "a message");
            std::process::exit(if message_lost() { LOST } else { 0 });
        }
        let name = "a_stderr_that_is_only_for_reading_refuses_the_message";
        // The name of this test without the one of the crate, as the harness takes it.
        let path = module_path!().split_once("::").map_or("", |(_, path)| path);
        let status = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", &format!("{path}::{name}")])
            .env(CHILD, "")
            .stdout(std::process::Stdio::null())
            .stderr(File::open("/dev/null").unwrap())
            .status()
            .unwrap();
        assert_eq!(status.code(), Some(LOST));
    }
}
