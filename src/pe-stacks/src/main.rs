//! Call stacks of 32-bit Windows code from a perf recording of a Wine process.
#![forbid(unsafe_code)]

mod bytes;
mod cli;
#[path = "../../native/common/mod.rs"]
mod common;
mod maps;
mod pe;
mod perfdata;
mod report;
mod zst;

use std::fs::{self, File};
use std::io::{self, BufReader, BufWriter, ErrorKind, Write};
use std::path::Path;
use std::process::ExitCode;

use cli::{Args, Parsed};
use common::{complain, escape_os, message_lost, output_failed, read_file, usage_error};
use perfdata::{Recording, Summary};
use report::Report;

const TOOL: &str = env!("CARGO_PKG_NAME");
const FAILED: u8 = 1;
const MAX_MAPS: u64 = 1 << 26;
const MAX_REPORT: usize = 1 << 30;

/// Reads the header and the events of the recording at `path`, or of standard input for `-`.
fn open_recording(path: &Path) -> Result<Recording, String> {
    if path.as_os_str() == "-" {
        return Recording::stream(BufReader::with_capacity(1 << 18, io::stdin().lock()));
    }
    // Opening a FIFO would wait for a writer, so the type is asked first.
    let kind = fs::metadata(path).map_err(|e| e.to_string())?;
    if kind.is_dir() && path.join("data").is_file() {
        return Err(perfdata::MANY_FILES.to_string());
    }
    if !kind.is_file() {
        return Err("not a regular file".to_string());
    }
    Recording::open(File::open(path).map_err(|e| e.to_string())?)
}

/// Gives every sample of the recording to the report.
fn read_recording(path: &Path, report: &mut Report) -> Result<(), String> {
    let recording = open_recording(path)?;
    let Summary {
        samples,
        lost,
        incomplete,
        piped,
    } = recording.samples(|sample| report.add(sample))?;
    (report.lost, report.incomplete) = (lost, incomplete);
    report.piped = piped.then_some(samples);
    if report.read == 0 && incomplete.is_some() {
        return Err(perfdata::DAMAGED.to_string());
    }
    if samples == 0 {
        return Err("the recording has no sample".to_string());
    }
    if report.read == 0 {
        return Err("no sample has a copy of the user stack. Record with --call-graph=dwarf while the program is running".to_string());
    }
    if report.total == 0 {
        let read = report.read;
        return Err(format!(
            "none of the {read} samples is of 32-bit code in the time asked for"
        ));
    }
    Ok(())
}

fn run(args: &Args) -> Result<ExitCode, String> {
    let maps_name = escape_os(args.maps.as_os_str());
    let about_maps = |reason: String| format!("{maps_name}: {reason}");
    let data = read_file(args.maps.as_os_str(), MAX_MAPS).map_err(|e| about_maps(e.to_string()))?;
    let (images, unread) = maps::load(&data).map_err(about_maps)?;
    if images.iter().all(|image| image.code().next().is_none()) {
        return Err(about_maps(
            "no 32-bit PE image with code. Read the maps while the program is running. The stacks of a 64-bit program can't be read".to_string(),
        ));
    }
    let mut report = Report::new(&images, args);
    report.unread = unread.len();
    let name = escape_os(args.perf_data.as_os_str());
    read_recording(&args.perf_data, &mut report).map_err(|reason| format!("{name}: {reason}"))?;
    if let Some(why) = report.incomplete {
        complain(TOOL, &format!("{name}: {}", why.line()));
    }
    if report.write(&mut Room(MAX_REPORT)).is_err() {
        return Err("the report passes 1 GiB. Ask for less with --top or --depth".to_string());
    }
    let shown = common::stdout().and_then(|stdout| {
        let mut out = BufWriter::new(stdout);
        report.write(&mut out).and_then(|()| out.flush())
    });
    let module = args.module.as_deref();
    // No path can start at an image whose code wasn't read, whatever keeps it out.
    let module_without_code = module.filter(|module| {
        let name = escape_os(module);
        !images
            .iter()
            .any(|image| image.name == name && image.code().next().is_some())
    });
    if shown.is_ok()
        && let Some(module) = module_without_code
    {
        let why = if unread.iter().any(|path| maps::name_of(path) == module) {
            "it couldn't be read"
        } else {
            "none of the images whose code was read has that name"
        };
        let module = escape_os(module);
        complain(
            TOOL,
            &format!("no path starts at {module}, the image of --module, since {why}"),
        );
        return Ok(ExitCode::from(FAILED));
    }
    // Who only looks at the code would take it for a report of the whole recording.
    if shown.is_ok() && report.incomplete.is_some() {
        return Ok(ExitCode::from(FAILED));
    }
    Ok(written(shown))
}

/// Room for a number of bytes, which tells whether a report fits before any of it is shown.
struct Room(usize);

impl Write for Room {
    fn write(&mut self, data: &[u8]) -> io::Result<usize> {
        let left = self.0.checked_sub(data.len());
        self.0 = left.ok_or(ErrorKind::FileTooLarge)?;
        Ok(data.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

fn written(result: io::Result<()>) -> ExitCode {
    match result {
        // A message can be the only sign that something is missing.
        Ok(()) if message_lost() => ExitCode::from(FAILED),
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => output_failed(TOOL, &error, FAILED),
    }
}

fn main() -> ExitCode {
    let text = match cli::parse(std::env::args_os().skip(1)) {
        Ok(Parsed::Run(args)) => {
            return run(&args).unwrap_or_else(|message| {
                complain(TOOL, &message);
                ExitCode::from(FAILED)
            });
        }
        Ok(Parsed::Help) => format!("{}{}", cli::USAGE, cli::HELP),
        Ok(Parsed::Version) => format!("{TOOL} {} (Rust)\n", env!("CARGO_PKG_VERSION")),
        Err(message) => return usage_error(TOOL, cli::USAGE, &message),
    };
    written(common::stdout().and_then(|mut out| out.write_all(text.as_bytes())))
}
