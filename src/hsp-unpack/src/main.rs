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
#[path = "../../native/common/interrupt.rs"]
mod interrupt;
mod mnemonics;
mod output;
mod proof;
mod publish;
mod report;
mod runtime;
mod scramble;
mod source;
mod text;
mod tokens;
mod validate;

use std::io::{BufWriter, Write};
use std::path::Path;
use std::process::ExitCode;

use crate::archive::Archive;
use crate::ax::Script;
use crate::cli::{Action, Command, Encodings, Request};
use crate::common::{complain, escape_os, message_lost, output_failed, usage_error, write_file};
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
        Ok(Request::Version) => format!("{TOOL} {} (Rust)\n", env!("CARGO_PKG_VERSION")),
        Err(message) => return usage_error(TOOL, cli::USAGE, &message),
    };
    match common::stdout().and_then(|mut out| out.write_all(text.as_bytes())) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => output_failed(TOOL, &error, FAILURE),
    }
}

fn run(command: &Command) -> ExitCode {
    let stdout = match common::stdout() {
        Ok(stdout) => stdout,
        Err(error) => return output_failed(TOOL, &error, FAILURE),
    };
    let mut out = Output::new(BufWriter::with_capacity(64 << 10, stdout));
    let done = read(command, &mut out);
    // What was read before an error comes out before its message.
    match out.flush().and(done) {
        // A warning can be the only sign that something is off.
        Ok(()) if message_lost() => ExitCode::from(FAILURE),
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
    let script = |source: &mut Source| {
        let (script, doubt) = archive::read_script(source, command.archive)?;
        doubt.iter().for_each(|doubt| warn(doubt));
        Ok::<_, Failure>(script)
    };
    match &command.action {
        Action::List { names } => {
            let archive = read_archive(&mut source, command.archive, *names)?;
            for entry in &archive.entries {
                let mark = if entry.encrypted { "\tencrypted" } else { "" };
                out.line(&format!(
                    "{}\t{}{mark}",
                    entry.size,
                    text::escape(&entry.name)
                ))?;
            }
            match left_out(&archive) {
                Some(others) => Err(format!("the list is incomplete, since {others}").into()),
                None => Ok(()),
            }
        }
        Action::Extract { folder, names } => {
            let archive = read_archive(&mut source, command.archive, *names)?;
            let extracted = extract::extract(&mut source, input, &archive, folder, out)?;
            if extracted.renamed > 0 {
                out.flush()?;
                warn(&format!(
                    "{} got another name, since the one in the archive is repeated or isn't safe to \
                     write",
                    counted(extracted.renamed, "file")
                ));
            }
            let stored = (extracted.stored > 0).then(|| {
                let (stored, count) = (extracted.stored, archive.entries.len());
                format!("with {stored} of {count} files written as stored")
            });
            let others = left_out(&archive).map(|others| format!("since {others}"));
            let missing: Vec<_> = stored.into_iter().chain(others).collect();
            if missing.is_empty() {
                return Ok(());
            }
            let missing = missing.join(", and ");
            Err(format!("the extraction is incomplete, {missing}").into())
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

fn read_archive(
    source: &mut Source,
    chosen: Option<u64>,
    names: Option<NameEncoding>,
) -> Result<Archive> {
    let archive = archive::read(source, chosen, names)?;
    archive.doubt.iter().for_each(|doubt| warn(doubt));
    if let Some(warning) = &archive.name_warning {
        warn(&format!("{warning}. Use --name-encoding to override"));
    }
    let (count, first) = archive.unused;
    if count > 0 && archive.others.count == 0 {
        let bytes = counted(count, "byte");
        let verb = if count == 1 { "is" } else { "are" };
        warn(&format!(
            "{bytes} after the table of the archive, from {first:#x} on, {verb} in none of its files"
        ));
    }
    Ok(archive)
}

/// What to say about the archives that a command didn't read.
fn left_out(archive: &Archive) -> Option<String> {
    let others = &archive.others;
    let count = match others.count {
        0 => return None,
        1 => "is 1 more archive".to_owned(),
        count => format!("are {count} more archives"),
    };
    Some(format!(
        "there {count} in the file. Look at each of them with --archive=OFFSET, at {others}"
    ))
}

/// A count with its noun, in the plural when it takes it.
fn counted(count: u64, noun: &str) -> String {
    let plural = if count == 1 { "" } else { "s" };
    format!("{count} {noun}{plural}")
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
    listing.write(encoding, out)?;
    if let Some(note) = listing.note() {
        out.flush()?;
        warn(&note);
    }
    listing.finish()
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
