//! Messages on stderr and the exit codes that go with them.

use std::io::{self, ErrorKind, Write};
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
    let written = io::stderr().write_all(format!("{tool}: {message}\n").as_bytes());
    if written.is_err() {
        MESSAGE_LOST.store(true, Ordering::Relaxed);
    }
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
}
