//! Reads Inno Setup installers without running them.

mod block;
#[path = "../../native/common/mod.rs"]
mod common;
mod crypto;
mod cursor;
mod error;
mod layout;
mod output;
mod pe;
mod report;
mod setup;
mod source;
mod table;

use std::ffi::OsString;
use std::process::ExitCode;

use lexopt::prelude::*;

use crate::common::{complain, escape, escape_os, message_lost, output_failed, usage_error};
use crate::error::{Error, Result};
use crate::output::Output;
use crate::setup::Setup;

const TOOL: &str = env!("CARGO_PKG_NAME");
const VERSION: &str = concat!(env!("CARGO_PKG_NAME"), " ", env!("CARGO_PKG_VERSION"));
const FAILURE: u8 = 2;

const USAGE: &str = "\
Usage:
  inno-unpack info FILE                         format, application and storage
  inno-unpack list FILE                         files with size, hash and destination
  inno-unpack actions FILE                      what the installer does besides copying files
";

const DETAILS: &str = "\
Options:
  --password TEXT   decrypt with this password, in every command
  -h, --help        show this help
  --version         show the version

Formats from 6.0 to 7.1.1 are read, and 5.5.7 (u). Older ones need innoextract, and so does encrypted data from before
6.4, which uses ARC4.

A program is read as Windows would read it, through its resource 11111. One that Windows could read in another way is
refused, and a file without PE headers is searched for its offset table.

Every name is printed with control characters as escapes, in UTF-8.

Limits:
  256 MiB for a block of metadata, compressed or not
  1048576 entries to show, and 16777216 of any kind
  1 GiB of output
  16777216 iterations to turn a password into a key

A listing that an error cuts short ends in a line that starts with incomplete.

Exit codes are 0 when everything came out, 2 for a wrong command line or an installer that can't be read, and
141 when the reader of the output stops. With 0, a line in stderr says what isn't in the output, such as data that no
entry uses or bytes added after the end of the installer, or that the installer was cut short.
";

#[derive(Clone, Copy)]
enum Action {
    Info,
    List,
    Actions,
}

#[derive(Default)]
struct Options {
    file: OsString,
    password: Option<OsString>,
}

enum Request {
    Print(String),
    Run(Action, Options),
}

/// Reads the command line from left to right, so the first error or request for a text decides.
fn parse(mut args: lexopt::Parser) -> std::result::Result<Request, String> {
    const COMMANDS: [(&str, Action, &[&str]); 3] = [
        ("info", Action::Info, &["FILE"]),
        ("list", Action::List, &["FILE"]),
        ("actions", Action::Actions, &["FILE"]),
    ];
    let shown = |error: lexopt::Error| escape(&error.to_string());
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
    Ok(Request::Run(*action, options))
}

/// Runs the command and returns the exit code.
fn run(request: &Request, out: &mut Output) -> Result<u8> {
    let (action, options) = match request {
        Request::Print(text) => return out.text(text).map(|()| 0),
        Request::Run(action, options) => (action, options),
    };
    let setup = Setup::open(&options.file, options.password.as_deref())?;
    match action {
        Action::Info => report::info(&setup, out)?,
        Action::List => report::list(&setup, out)?,
        Action::Actions => report::actions(&setup, out)?,
    }
    Ok(0)
}

fn main() -> ExitCode {
    let request = match parse(lexopt::Parser::from_env()) {
        Ok(request) => request,
        Err(message) => return usage_error(TOOL, USAGE, &message),
    };
    let mut out = Output::stdout();
    let message = match run(&request, &mut out) {
        Ok(code) => {
            return match out.flush() {
                // The message can be the only sign that something is missing.
                Ok(()) if message_lost() => ExitCode::from(FAILURE),
                Ok(()) => ExitCode::from(code),
                Err(error) => output_failed(TOOL, &error, FAILURE),
            };
        }
        Err(Error::Output(error)) => return output_failed(TOOL, &error, FAILURE),
        Err(Error::Installer(reason)) => match &request {
            Request::Run(_, options) => format!("{}: {reason}", escape_os(&options.file)),
            Request::Print(_) => reason,
        },
    };
    // What was printed comes out before the message, which says more than a failure to write it.
    let _ = out.cut_short(&message).and_then(|()| out.flush());
    complain(TOOL, &message);
    ExitCode::from(FAILURE)
}
