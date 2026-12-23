//! Reads programs written in HSP (Hot Soup Processor) without running them.
//!
//! Everything in the file is untrusted. Text of it is escaped before it is printed, and names can't
//! leave the output folder.

mod archive;
mod ax;
mod bytes;
mod cli;
#[path = "../../native/common/mod.rs"]
mod common;
mod disasm;
mod error;
mod extract;
mod mnemonics;
mod output;
mod report;
mod runtime;
mod scramble;
mod source;
mod text;
mod tokens;
mod validate;

use std::io::{self, BufWriter, Write};
use std::path::Path;
use std::process::ExitCode;

use crate::archive::Entry;
use crate::ax::Script;
use crate::cli::{Action, Command, Encodings, Request};
use crate::common::{complain, escape_os, output_failed, usage_error, write_file};
use crate::disasm::Disassembly;
use crate::error::{Failure, INTERRUPTED_CODE, Result, not_written};
use crate::output::Output;
use crate::source::Source;
use crate::text::{Encoding, NameEncoding, choose_encoding};
use crate::tokens::References;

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
    let script = |source: &mut Source| archive::read_script(source, command.archive);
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
        Action::Script { dump, encodings } => report(
            &script(&mut source)?,
            input,
            dump.as_deref(),
            *encodings,
            out,
        ),
        Action::Disasm { version, encodings } => {
            disassemble(&script(&mut source)?, *version, *encodings, out)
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

fn report(
    data: &[u8],
    input: &Path,
    dump: Option<&Path>,
    encodings: Encodings,
    out: &mut Output<impl Write>,
) -> Result<()> {
    let script = Script::read(data, encodings.metadata)?;
    let references = References::read(&script)?;
    let unexplained = references.unexplained(&script);
    let strings = choose_strings_encoding(&script, &references, encodings);
    let candidates = choose_encoding(
        encodings.strings,
        report::candidates(&unexplained),
        script.utf8_hint,
        "DS text candidates",
    );
    if let Some(path) = dump {
        let failed = not_written(path);
        write_file(path, input, failed, |mut file| {
            file.write_all(data).map_err(failed)
        })?;
    }
    warn_encodings(&script, [strings.1, candidates.1]);
    let encodings = [strings.0, candidates.0];
    report::write(&script, &references, &unexplained, encodings, out)
}

fn disassemble(
    data: &[u8],
    version: Option<usize>,
    encodings: Encodings,
    out: &mut Output<impl Write>,
) -> Result<()> {
    let script = Script::read(data, encodings.metadata)?;
    let references = References::read(&script)?;
    let listing = Disassembly::new(&script, &references, version)?;
    let (encoding, warning) = choose_strings_encoding(&script, &references, encodings);
    warn_encodings(&script, [warning, None]);
    match listing.problems.len() {
        0 => {}
        1 => warn("1 instruction has operand problems, marked with [problem: ...] in the listing"),
        count => warn(&format!(
            "{count} instructions have operand problems, marked with [problem: ...] in the listing"
        )),
    }
    listing.write(encoding, out)
}

fn choose_strings_encoding(
    script: &Script,
    references: &References,
    encodings: Encodings,
) -> (Encoding, Option<String>) {
    choose_encoding(
        encodings.strings,
        references.literals(script),
        script.utf8_hint,
        "typed DS strings",
    )
}

fn warn_encodings(script: &Script, strings: [Option<String>; 2]) {
    for warning in strings.iter().flatten() {
        warn(&format!("{warning}. Use --encoding to override"));
    }
    if let Some(warning) = &script.metadata_warning {
        warn(&format!("{warning}. Use --metadata-encoding to override"));
    }
}

fn warn(message: &str) {
    complain(TOOL, &format!("warning, {message}"));
}
