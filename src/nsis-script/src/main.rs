//! Print what an NSIS installer does without running it.

mod actions;
mod cli;
#[path = "../../native/common/mod.rs"]
mod common;
mod header;
mod report;
mod script;
mod text;
mod unpack;

use std::ffi::OsStr;
use std::fs::{self, File};
use std::io::{self, BufWriter, Write};
use std::process::ExitCode;

use cli::Command;
use script::Script;

const TOOL: &str = env!("CARGO_PKG_NAME");
const FAILED: u8 = 2;

/// Why the script may not be all that the installer does.
const HIDDEN: &str = "the installer reaches instructions or texts outside the blocks its header declares, which no \
                      compiler writes, so the output may hide what it does";
const UNCHECKED: &str = "the code of this installer is packed or isn't the usual one, so how it reads its header and where \
                         its sections start couldn't be checked against it, and it may run something else";
const CUT: &str = "a text has language strings nested deeper or longer than this resolves, so it isn't shown whole";

/// Reads the script, and tells whether the code of the installer shows how it reads it.
fn open(file: &OsStr) -> io::Result<(Script, bool)> {
    // Opening a pipe would wait for its writer.
    if !fs::metadata(file)?.is_file() {
        return header::refuse("not a regular file");
    }
    let (header, build) = header::read(&mut File::open(file)?)?;
    let mut script = Script::new(header, build)?;
    let mut checked = script.build.method.is_some();
    // Packed code doesn't tell the fork, but the texts do.
    if !checked && script.has_codes_of_the_fork() {
        return header::refuse(header::FORK);
    }
    if script.section_size != 0 {
        checked &= script.build.section_size != 0;
        script.hidden |= ![0, script.section_size].contains(&script.build.section_size);
    }
    Ok((script, checked))
}

fn run(file: &OsStr, strings: bool) -> ExitCode {
    let name = common::escape_os(file);
    let report = |message: &str| common::complain(TOOL, &format!("{name}: {message}"));
    let (mut script, checked) = match open(file) {
        Ok(opened) => opened,
        Err(error) => {
            report(&error.to_string());
            return ExitCode::from(FAILED);
        }
    };
    let stdout = match common::stdout() {
        Ok(stdout) => stdout,
        Err(error) => return common::output_failed(TOOL, &error, FAILED),
    };
    let mut out = BufWriter::with_capacity(1 << 16, stdout);
    let mut print = || {
        let complete = report::print(&mut script, strings, &mut out)?;
        let doubts = if script.hidden {
            [Some(HIDDEN), None]
        } else {
            [(!checked).then_some(UNCHECKED), script.cut.then_some(CUT)]
        };
        // Who only keeps the output has to know it too.
        for doubt in doubts.iter().flatten() {
            writeln!(out, "[{doubt}]")?;
        }
        out.flush()?;
        Ok((complete, doubts))
    };
    let (complete, doubts) = match print() {
        Ok(printed) => printed,
        Err(error) => return common::output_failed(TOOL, &error, FAILED),
    };
    for doubt in doubts.iter().flatten() {
        report(doubt);
    }
    if !complete {
        report("the output is incomplete, see the line that says where it stops");
    }
    ExitCode::from(if complete && doubts == [None; 2] {
        0
    } else {
        FAILED
    })
}

fn main() -> ExitCode {
    let text = match cli::parse(std::env::args_os().skip(1)) {
        Ok(Command::Print { file, strings }) => return run(&file, strings),
        Ok(Command::Help) => cli::HELP.to_owned(),
        Ok(Command::Version) => format!("{TOOL} {} (Rust)\n", env!("CARGO_PKG_VERSION")),
        Err(message) => return common::usage_error(TOOL, cli::USAGE, &format!("error: {message}")),
    };
    match common::stdout().and_then(|mut out| out.write_all(text.as_bytes())) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => common::output_failed(TOOL, &error, FAILED),
    }
}
