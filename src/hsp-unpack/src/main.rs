//! Reads programs written in HSP (Hot Soup Processor) without running them.
//!
//! Everything in the file is untrusted. Text of it is escaped before it is printed, and names can't
//! leave the output folder.

mod archive;
mod bytes;
mod cli;
#[path = "../../native/common/mod.rs"]
mod common;
mod error;
mod extract;
mod output;
mod runtime;
mod scramble;
mod source;
mod text;

use std::io::{self, BufWriter, Write};
use std::process::ExitCode;

use crate::archive::Entry;
use crate::cli::{Action, Command, Request};
use crate::common::{complain, escape_os, output_failed, usage_error};
use crate::error::{Failure, INTERRUPTED_CODE, Result};
use crate::output::Output;
use crate::source::Source;
use crate::text::NameEncoding;

const TOOL: &str = env!("CARGO_PKG_NAME");
const FAILURE: u8 = 2;

fn main() -> ExitCode {
    let text = match cli::parse(lexopt::Parser::from_env()) {
        Ok(Request::Read(command)) => return run(&command),
        Ok(Request::Help) => format!("{}\n{}\n{}", cli::ABOUT, cli::USAGE, cli::DETAILS),
        Ok(Request::Version) => format!("{TOOL} {}\n", env!("CARGO_PKG_VERSION")),
        Err(message) => return usage_error(TOOL, cli::USAGE, &message),
    };
    match io::stdout().write_all(text.as_bytes()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => output_failed(TOOL, &error, FAILURE),
    }
}

fn run(command: &Command) -> ExitCode {
    let mut out = Output::new(BufWriter::with_capacity(64 << 10, io::stdout().lock()));
    let done = read(command, &mut out);
    // What was read before an error comes out before its message.
    match out.flush().and(done) {
        Ok(()) => ExitCode::SUCCESS,
        Err(Failure::Output(error)) => output_failed(TOOL, &error, FAILURE),
        Err(Failure::Interrupted) => {
            complain(TOOL, "interrupted");
            ExitCode::from(INTERRUPTED_CODE)
        }
        Err(Failure::File(message)) => {
            let file = escape_os(command.file.as_os_str());
            complain(TOOL, &format!("{file}: {message}"));
            ExitCode::from(FAILURE)
        }
    }
}

fn read(command: &Command, out: &mut Output<impl Write>) -> Result<()> {
    let input = &command.file;
    let mut source = Source::open(input).map_err(|error| error.to_string())?;
    match &command.action {
        Action::List { names } => {
            for entry in read_entries(&mut source, command.archive, *names)? {
                let mark = if entry.encrypted { "\tencrypted" } else { "" };
                out.line(&format!(
                    "{}\t{}{mark}",
                    entry.size,
                    text::escape(&entry.name)
                ))?;
            }
            Ok(())
        }
        Action::Extract { folder, names } => {
            let entries = read_entries(&mut source, command.archive, *names)?;
            extract::extract(&mut source, input, &entries, folder, out)
        }
    }
}

fn read_entries(
    source: &mut Source,
    chosen: Option<u64>,
    names: Option<NameEncoding>,
) -> Result<Vec<Entry>> {
    let (entries, warning) = archive::read_entries(source, chosen, names)?;
    if let Some(warning) = warning {
        warn(&format!("{warning}. Use --name-encoding to override"));
    }
    Ok(entries)
}

fn warn(message: &str) {
    complain(TOOL, &format!("warning, {message}"));
}
