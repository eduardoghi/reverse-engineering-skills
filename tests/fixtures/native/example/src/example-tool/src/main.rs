//! Prints its arguments. It exists to test how the tools in Rust are built, compared with Python and launched.

use std::ffi::OsString;
use std::io::{self, Write};
use std::process::ExitCode;

#[path = "../../native/common/mod.rs"]
mod common;

const TOOL: &str = "example-tool";
const USAGE: &str = "usage: example-tool [--status N] [--] [ARGUMENT ...]\n";

fn parse() -> Result<(u8, Vec<OsString>), lexopt::Error> {
    use lexopt::prelude::*;
    let (mut status, mut arguments) = (0, Vec::new());
    let mut parser = lexopt::Parser::from_env();
    while let Some(argument) = parser.next()? {
        match argument {
            Long("status") => status = parser.value()?.parse()?,
            Value(value) => arguments.push(value),
            other => return Err(other.unexpected()),
        }
    }
    Ok((status, arguments))
}

fn main() -> ExitCode {
    let (status, arguments) = match parse() {
        Ok(parsed) => parsed,
        Err(error) => {
            return common::usage_error(TOOL, USAGE, &common::escape(&error.to_string()));
        }
    };
    let mut lines = String::new();
    for argument in &arguments {
        lines.push_str(&common::escape_os(argument));
        lines.push('\n');
    }
    match io::stdout().lock().write_all(lines.as_bytes()) {
        Ok(()) => ExitCode::from(status),
        Err(error) => common::output_failed(TOOL, &error, 1),
    }
}
