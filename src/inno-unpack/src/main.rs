//! Reads Inno Setup installers without running them.

mod block;
mod chunk;
mod code;
#[path = "../../native/common/mod.rs"]
mod common;
mod crypto;
mod cursor;
mod destination;
mod engine;
mod error;
mod extract;
mod filter;
mod glob;
#[path = "../../native/common/interrupt.rs"]
mod interrupt;
mod layout;
mod limits;
mod output;
mod pe;
mod report;
mod script;
mod setup;
mod source;
mod table;

use std::ffi::OsString;
use std::process::ExitCode;

use lexopt::prelude::*;

use crate::common::{complain, escape, escape_os, message_lost, output_failed, usage_error};
use crate::error::{Error, Result};
use crate::extract::Extracted;
use crate::output::Output;
use crate::setup::Setup;

const TOOL: &str = env!("CARGO_PKG_NAME");
const VERSION: &str = concat!(
    env!("CARGO_PKG_NAME"),
    " ",
    env!("CARGO_PKG_VERSION"),
    " (Rust)"
);
const INCOMPLETE: u8 = 1;
const FAILURE: u8 = 2;
/// What a shell reports for a program that SIGINT ends.
const INTERRUPTED: u8 = 130;

const USAGE: &str = "\
Usage:
  inno-unpack info FILE                         format, application and storage
  inno-unpack list FILE                         files with size, hash and destination
  inno-unpack actions FILE                      what the installer does besides copying files
  inno-unpack code FILE [--dump OUT]            names and strings in the compiled [Code] script
  inno-unpack disasm FILE [--proc NAME]         disassemble that script
  inno-unpack engine FILE OUT                   write the setup engine stored in the installer
  inno-unpack extract FILE DIR [--only GLOB]... [--threads N]
                                                write the embedded files and verify their hashes
";

const DETAILS: &str = "\
Options:
  --password TEXT   decrypt with this password, in every command
  --dump OUT        also write the compiled script to this file
  --proc NAME       only this procedure or event, in any case
  --only GLOB       only the destinations that match, in any case. It can repeat, and * also crosses \\
  --threads N       from 1 to 64 (default 4, or fewer on a machine with fewer processors, and only one of them takes
                    the chunks with dictionaries over 8 MiB). On Linux, a limit on memory leaves fewer
  -h, --help        show this help
  --version         show the version

Formats from 6.0 to 7.1.1 are read, and 5.5.7 (u). Older ones need innoextract, and so does encrypted data from before
6.4, which uses ARC4.

A program is read as Windows would read it, through its resource 11111. One that Windows could read in another way is
refused, and a file without PE headers is searched for its offset table.

extract keeps only the files that match the hash stored in the installer. A file with another hash is kept when Setup
itself doesn't check it, and the summary counts it. A destination outside DIR is an error. Names that aren't safe are
changed, and on Windows this includes any ~, which could make a name the short one of another file. Two files with the
same destination get names that end in ~2, ~3 and so on, or in _2 on Windows when they have no extension. Every name is
printed with control characters as escapes, in UTF-8.

Limits:
  256 MiB for a block of metadata or the engine, compressed or not, and 16 MiB for the compiled script
  1048576 entries to show or extract, and 16777216 of any kind
  1 GiB of output
  2 GiB for the dictionary of a chunk, and 256 MiB for the ones of all the threads together unless one alone is larger
  4 GiB read or decompressed again because files or chunks overlap
  32767 characters and 256 folders, one inside the other, for a destination
  16777216 iterations to turn a password into a key

A listing that an error cuts short ends in a line that starts with incomplete.

Exit codes are 0 when everything came out, 1 when extract skipped a file, found one with a wrong hash or none that
--only matches, 2 for a wrong command line, an installer, a file or a script that can't be read, a file, an output or a
message that can't be written or a disassembly that isn't complete or wasn't understood in full, 130 when interrupted
and 141 when the reader of the output stops. With 0, a line in stderr says what isn't in the output, such as data that
no entry uses, files that Setup takes from outside or bytes added after the end of the installer, that extract changed a
name, or that the installer was cut short.
";

#[derive(Clone, Copy)]
enum Action {
    Info,
    List,
    Actions,
    Code,
    Disasm,
    Engine,
    Extract,
}

#[derive(Default)]
struct Options {
    file: OsString,
    /// The second file, for the actions that write one.
    target: OsString,
    password: Option<OsString>,
    dump: Option<OsString>,
    proc: Option<String>,
    only: Vec<String>,
    threads: Option<usize>,
}

enum Request {
    Print(String),
    Run(Action, Options),
}

/// Reads the command line from left to right, so the first error or request for a text decides.
fn parse(mut args: lexopt::Parser) -> std::result::Result<Request, String> {
    const COMMANDS: [(&str, Action, &[&str]); 7] = [
        ("info", Action::Info, &["FILE"]),
        ("list", Action::List, &["FILE"]),
        ("actions", Action::Actions, &["FILE"]),
        ("code", Action::Code, &["FILE"]),
        ("disasm", Action::Disasm, &["FILE"]),
        ("engine", Action::Engine, &["FILE", "OUT"]),
        ("extract", Action::Extract, &["FILE", "DIR"]),
    ];
    let shown = |error: lexopt::Error| escape(&error.to_string());
    let unicode = |value: OsString| {
        let invalid = |value: OsString| format!("{} isn't valid Unicode", escape_os(&value));
        value.into_string().map_err(invalid)
    };
    let mut command = None;
    let mut options = Options::default();
    let mut files = Vec::new();
    while let Some(arg) = args.next().map_err(shown)? {
        let action = command.map(|&(_, action, _)| action);
        match (arg, action) {
            (Short('h') | Long("help"), _) => {
                return Ok(Request::Print(format!("{USAGE}\n{DETAILS}")));
            }
            (Long("version"), _) => return Ok(Request::Print(format!("{VERSION}\n"))),
            (Value(name), None) => {
                command = COMMANDS.iter().find(|(known, ..)| name == **known);
                if command.is_none() {
                    return Err(format!("unknown command {}", escape_os(&name)));
                }
            }
            (Value(name), Some(_)) => files.push(name),
            (Long("password"), Some(_)) => options.password = Some(args.value().map_err(shown)?),
            (Long("dump"), Some(Action::Code)) => {
                options.dump = Some(args.value().map_err(shown)?);
            }
            (Long("proc"), Some(Action::Disasm)) => {
                options.proc = Some(unicode(args.value().map_err(shown)?)?);
            }
            (Long("only"), Some(Action::Extract)) => {
                options.only.push(unicode(args.value().map_err(shown)?)?);
            }
            (Long("threads"), Some(Action::Extract)) => {
                let value = args.value().map_err(shown)?;
                let count = value.to_str().and_then(|value| value.parse().ok());
                let Some(count) = count.filter(|count| (1..=extract::MAX_THREADS).contains(count))
                else {
                    return Err(format!(
                        "--threads takes a number from 1 to {}, not {}",
                        extract::MAX_THREADS,
                        escape_os(&value)
                    ));
                };
                options.threads = Some(count);
            }
            (arg, _) => return Err(shown(arg.unexpected())),
        }
    }
    let Some((name, action, needed)) = command else {
        return Err("no command given".to_owned());
    };
    if files.len() != needed.len() {
        return Err(format!("{name} takes {}", needed.join(" and ")));
    }
    let mut files = files.into_iter();
    options.file = files.next().unwrap_or_default();
    options.target = files.next().unwrap_or_default();
    Ok(Request::Run(*action, options))
}

/// Runs the command and returns the exit code.
fn run(request: &Request, out: &mut Output) -> Result<u8> {
    let (action, options) = match request {
        Request::Print(text) => return out.text(text).map(|()| 0),
        Request::Run(action, options) => (action, options),
    };
    let (file, target) = (&options.file, &options.target);
    let setup = Setup::open(file, options.password.as_deref())?;
    match action {
        Action::Info => report::info(&setup, out)?,
        Action::List => report::list(&setup, out)?,
        Action::Actions => report::actions(&setup, out)?,
        Action::Code => code::code(&setup, options.dump.as_deref(), out)?,
        Action::Disasm => {
            if !script::disasm(&setup, options.proc.as_deref(), out)? {
                return Ok(FAILURE);
            }
        }
        Action::Engine => engine::engine(&setup, target, out)?,
        Action::Extract => {
            return Ok(
                match extract::extract(&setup, file, target, &options.only, options.threads, out)? {
                    Extracted::Everything => 0,
                    Extracted::NotAll => INCOMPLETE,
                    Extracted::Damaged => FAILURE,
                },
            );
        }
    }
    Ok(0)
}

/// A write past the limit on the size of a file raises SIGXFSZ, which ends the program and leaves its temporary directory
/// there. With a handler the write fails instead, as in Python, which ignores that signal.
#[cfg(target_os = "linux")]
fn keep_running_at_the_file_size_limit() {
    // Without a handler the signal ends the program, and there is nothing else to do.
    let _ = signal_hook::flag::register(signal_hook::consts::SIGXFSZ, std::sync::Arc::default());
}

fn main() -> ExitCode {
    #[cfg(target_os = "linux")]
    keep_running_at_the_file_size_limit();
    let request = match parse(lexopt::Parser::from_env()) {
        Ok(request) => request,
        Err(message) => return usage_error(TOOL, USAGE, &message),
    };
    let mut out = match Output::stdout() {
        Ok(out) => out,
        Err(error) => return output_failed(TOOL, &error, FAILURE),
    };
    let (code, message) = match run(&request, &mut out) {
        Ok(code) => {
            return match out.flush() {
                // The message can be the only sign that something is missing.
                Ok(()) if message_lost() => ExitCode::from(FAILURE),
                Ok(()) => ExitCode::from(code),
                Err(error) => output_failed(TOOL, &error, FAILURE),
            };
        }
        Err(Error::Output(error)) => return output_failed(TOOL, &error, FAILURE),
        Err(Error::Interrupted) => (INTERRUPTED, "interrupted".to_owned()),
        Err(Error::Installer(reason)) => match &request {
            Request::Run(_, options) => {
                (FAILURE, format!("{}: {reason}", escape_os(&options.file)))
            }
            Request::Print(_) => (FAILURE, reason),
        },
        Err(Error::Other(message)) => (FAILURE, message),
    };
    // What was printed comes out before the message, which says more than a failure to write it.
    let _ = out.cut_short(&message).and_then(|()| out.flush());
    complain(TOOL, &message);
    ExitCode::from(code)
}
