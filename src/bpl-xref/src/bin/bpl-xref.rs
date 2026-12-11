//! Experimental Rust command line. The public wrapper still runs the Python
//! implementation; this binary currently exposes the `strings` command.

#![forbid(unsafe_code)]

use std::env;
use std::ffi::{OsStr, OsString};
use std::io::{self, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use bpl_xref::{
    Budget, ExportTable, ImageBytes, Limits, PeKind, PeView, TableIssue, TableState,
    string_analysis,
};

fn main() -> ExitCode {
    let mut args = env::args_os().skip(1);
    match args.next().as_deref() {
        Some(command) if command == OsStr::new("strings") => strings(args.collect()),
        Some(command) if command == OsStr::new("-h") || command == OsStr::new("--help") => {
            print!("{HELP}");
            ExitCode::SUCCESS
        }
        Some(command) => {
            eprintln!("usage: bpl-xref COMMAND ...\nbpl-xref: error: unknown command {command:?}");
            ExitCode::from(2)
        }
        None => {
            eprintln!("usage: bpl-xref COMMAND ...\nbpl-xref: error: a command is required");
            ExitCode::from(2)
        }
    }
}

const HELP: &str = "\
usage: bpl-xref COMMAND ...

Cross-references for 32-bit PE files (BPL, DLL or EXE), tuned for Delphi.

commands:
  strings    print every literal and resourcestring, sorted for diff
";

const STRINGS_HELP: &str = "\
usage: bpl-xref strings [-h] file

Print each string literal the code points at and each string table entry,
one per line and sorted, without addresses or string IDs.

positional arguments:
  file        PE image to read

options:
  -h, --help  show this help message and exit
";

fn strings(mut args: Vec<OsString>) -> ExitCode {
    if args
        .iter()
        .any(|arg| arg == OsStr::new("-h") || arg == OsStr::new("--help"))
    {
        print!("{STRINGS_HELP}");
        return ExitCode::SUCCESS;
    }
    let path = match args.len() {
        0 => {
            eprintln!(
                "usage: bpl-xref strings [-h] file\nbpl-xref: error: the following arguments are required: file"
            );
            return ExitCode::from(2);
        }
        1 => PathBuf::from(args.remove(0)),
        _ => {
            eprintln!(
                "usage: bpl-xref strings [-h] file\nbpl-xref: error: unrecognized arguments: {}",
                args[1..]
                    .iter()
                    .map(|arg| arg.to_string_lossy())
                    .collect::<Vec<_>>()
                    .join(" ")
            );
            return ExitCode::from(2);
        }
    };
    match run_strings(&path) {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("bpl-xref: {}: {message}", path.display());
            ExitCode::FAILURE
        }
    }
}

fn run_strings(path: &Path) -> Result<(), String> {
    let size = std::fs::metadata(path)
        .map_err(|err| err.to_string())?
        .len();
    let limits = Limits::for_inputs([size]).map_err(|err| err.to_string())?;
    let mut budget = Budget::new(limits);
    let file = ImageBytes::open(path, &mut budget).map_err(|err| err.to_string())?;
    let image = PeView::parse(file.as_slice(), &mut budget).map_err(|err| err.to_string())?;
    if image.kind() != PeKind::Pe32 {
        return Err("64-bit PE, only 32-bit code uses absolute pointers".to_owned());
    }
    let exports = ExportTable::parse(&image, &mut budget).map_err(|err| err.to_string())?;
    let report = string_analysis(&image, &exports, &mut budget).map_err(|err| err.to_string())?;
    let mut out = BufWriter::new(io::stdout().lock());
    for line in &report.lines {
        out.write_all(line.as_bytes())
            .map_err(|err| err.to_string())?;
        out.write_all(b"\n").map_err(|err| err.to_string())?;
    }
    out.flush().map_err(|err| err.to_string())?;
    warn("resources", report.resources, &report.resource_issues);
    warn("relocations", report.relocations, &report.relocation_issues);
    Ok(())
}

fn warn(name: &str, state: TableState, issues: &[(TableIssue, u64)]) {
    if !matches!(state, TableState::Partial | TableState::Invalid) {
        return;
    }
    eprintln!("bpl-xref: {name}: {}", state.as_str());
    for (issue, count) in issues {
        eprintln!("bpl-xref: {name} {} ({count})", issue.as_str());
    }
}
