//! Reads Unreal Engine save files (GVAS), compressed or not.

#[path = "../../native/common/mod.rs"]
mod common;
mod cursor;
mod error;
mod inflate;
mod input;
#[path = "../../native/common/interrupt.rs"]
#[allow(dead_code)] // Only `defer` is used here.
mod interrupt;
mod native;
mod output;
mod props;
mod reference;
mod save;
mod tag;
mod text;
mod unpack;

use std::io::{BufWriter, Write};
use std::path::PathBuf;
use std::process::ExitCode;
use std::thread;

use lexopt::prelude::*;

use crate::common::{complain, escape, escape_os, message_lost, output_failed, usage_error};
use crate::error::{Error, Result};
use crate::input::Input;
use crate::output::Output;
use crate::save::Save;

const TOOL: &str = env!("CARGO_PKG_NAME");
const VERSION: &str = concat!(
    env!("CARGO_PKG_NAME"),
    " ",
    env!("CARGO_PKG_VERSION"),
    " (Rust)\n"
);
const FAILURE: u8 = 1;
const INTERRUPTED: u8 = 130;
/// Enough for the deepest nesting that props accepts, on systems whose main thread has less.
const STACK: usize = 16 << 20;

const ABOUT: &str = "Read Unreal Engine save files (GVAS), compressed or not.\n";

const USAGE: &str = "\
Usage:
  ue-save props FILE [--depth N] [--oodle LIB]   header and properties with their values
  ue-save unpack FILE OUT [--oodle LIB]          write the GVAS data of a compressed save
";

const DETAILS: &str = "\
Options:
  --depth N     levels of struct fields to list (default 0)
  --oodle LIB   Oodle library for Oodle-compressed blocks, read by the Python
                version
  -h, --help    show this help
  --version     show the version

props prints the GVAS header and the top-level properties, one per line with
name, type, size and value. Simple values are decoded, structs and arrays show
their type and size. With --depth N, the fields of structs and of arrays of
structs are listed N levels deep. The GUID of the save object follows when it
has one, and any bytes after the object are counted. Properties of other types,
such as ObjectProperty, SoftObjectProperty, TextProperty, MapProperty,
SetProperty and the delegates, show only their type and size. Their values are
in the save and aren't read, and no mark or message says it.

A save written by Unreal's SaveGame system starts with GVAS. Games may put it
inside their own header and compress it in Unreal's chunk format, a 64-bit tag
0x9E2A83C1 followed by the block size, the compressed and uncompressed totals,
the size of each block and the blocks. Blocks are zlib or Oodle. Oodle needs
the library given with --oodle, which CUE4Parse downloads as
oodle-data-shared.dll on Windows and liboodle-data-shared.so on Linux. Give it
with its folder, ./NAME for the current one, since a name alone is looked for
only where the system keeps its libraries. The library runs inside ue-save, so
use one you trust.

A command line with --oodle, whole or shortened, runs the Python version of
ue-save, since this executable loads no library. It needs Python 3, and what it
prints, its limits and its exit codes are the ones of that version. The limits
and the codes below are the ones of a call without --oodle.

Each zlib block has to be a complete stream of the size its table gives, and the
table has to add up to the totals. A file that ends in the middle of a chunk is
an error, but one cut right between two chunks looks complete to unpack, since
the format doesn't store the total. An Oodle block has no checksum, so a corrupt
one can be read as wrong values without an error.

Limits:
  1 GiB of decompressed data, in up to 1048576 blocks of up to 64 MiB
  1 GiB of listing, with structs up to 512 levels deep
  16 MiB for a text, which is marked as unreadable past it, and 64 KiB for a name
  256 MiB for a save that comes from a pipe

Exit codes are 0 when the save was listed or unpacked, 1 when the file or one of its
values couldn't be read or the output couldn't be written, 2 for a wrong command
line, 130 when interrupted and 141 when the reader of the output stops. It is 127
when --oodle is asked for and the Python version can't run. An
interruption that comes while unpack writes over a file takes effect once the
file is whole. An array with fewer items than
it declares and a list of fields that breaks after one of them are values that
can't be read. What can't be read is marked (unreadable: ...) and the listing
goes on. A struct that doesn't even start as a list of fields is marked (not a
tagged property list: ...) and doesn't change the code, since Unreal writes some
structs in its own way. Neither does a text with UTF-16 that isn't valid, such as
one cut in the middle of a character. It shows U+FFFD there, and a line on stderr
counts those texts. When stderr refuses a message, 0 becomes 1, since the message can
be the only sign of something missing.
";

/// What the command line asks for.
enum Request {
    Print(String),
    Read(Command),
}

struct Command {
    file: PathBuf,
    action: Action,
}

enum Action {
    Props { depth: i64 },
    Unpack { out: PathBuf },
}

fn main() -> ExitCode {
    let args = || std::env::args_os().skip(1);
    if args().any(|arg| reference::asks_for_oodle(&arg)) {
        return reference::run(args());
    }
    match thread::Builder::new().stack_size(STACK).spawn(tool) {
        // A panic has already printed its message.
        Ok(tool) => tool.join().unwrap_or(ExitCode::from(101)),
        Err(error) => {
            complain(TOOL, &format!("can't start: {error}"));
            ExitCode::from(FAILURE)
        }
    }
}

fn tool() -> ExitCode {
    let (done, file) = match parse(lexopt::Parser::from_env()) {
        Ok(Request::Print(text)) => (print(&text), PathBuf::new()),
        Ok(Request::Read(command)) => (run(&command), command.file),
        Err(message) => return usage_error(TOOL, USAGE, &message),
    };
    match done {
        // A message can be the only sign that something is missing.
        Ok(()) if message_lost() => ExitCode::from(FAILURE),
        Ok(()) => ExitCode::SUCCESS,
        Err(Error::Write(error)) => output_failed(TOOL, &error, FAILURE),
        Err(Error::Interrupted) => {
            complain(TOOL, "interrupted");
            ExitCode::from(INTERRUPTED)
        }
        Err(Error::Malformed(message) | Error::Fatal(message)) => {
            let file = escape_os(file.as_os_str());
            complain(TOOL, &format!("{file}: {message}"));
            ExitCode::from(FAILURE)
        }
    }
}

/// Reads the command line from left to right, so the first error or request for a text decides.
fn parse(mut args: lexopt::Parser) -> std::result::Result<Request, String> {
    let (mut command, mut depth) = (None, 0);
    let mut names = Vec::new();
    while let Some(arg) = args.next().map_err(|error| escape(&error.to_string()))? {
        match (arg, command) {
            (Short('h') | Long("help"), _) => {
                return Ok(Request::Print(format!("{ABOUT}\n{USAGE}\n{DETAILS}")));
            }
            (Long("version"), _) => return Ok(Request::Print(VERSION.to_owned())),
            (Value(name), None) => match name.to_str() {
                Some("props") => command = Some(("props", 1)),
                Some("unpack") => command = Some(("unpack", 2)),
                _ => return Err(format!("unknown command {}", escape_os(&name))),
            },
            (Long("depth"), Some(("props", _))) => {
                let value = args.value().map_err(|error| error.to_string())?;
                depth = value
                    .to_str()
                    .and_then(|value| value.parse().ok())
                    .ok_or_else(|| format!("--depth {} isn't a number", escape_os(&value)))?;
            }
            (Value(name), Some((_, count))) if names.len() < count => names.push(name),
            (Value(name), _) => return Err(format!("unexpected argument {}", escape_os(&name))),
            (Long(name), _) => return Err(format!("unknown option --{}", escape(name))),
            (Short(name), _) => {
                return Err(format!("unknown option -{}", escape(&name.to_string())));
            }
        }
    }
    let mut names = names.into_iter().map(PathBuf::from);
    let (file, action) = match (command, names.next(), names.next()) {
        (Some(("props", _)), Some(file), _) => (file, Action::Props { depth }),
        (Some(_), Some(file), Some(out)) => (file, Action::Unpack { out }),
        (Some(("props", _)), ..) => return Err("props needs a file".to_owned()),
        (Some(_), ..) => return Err("unpack needs a file and an output file".to_owned()),
        (None, ..) => return Err("no command given".to_owned()),
    };
    Ok(Request::Read(Command { file, action }))
}

fn run(command: &Command) -> Result<()> {
    let input = Input::open(&command.file).map_err(|error| Error::Fatal(error.to_string()))?;
    let warn = |message: &str| complain(TOOL, message);
    let mut save = Save::open(input, warn)?;
    let len = save.len();
    match &command.action {
        Action::Props { depth } => {
            let stdout = common::stdout().map_err(Error::Write)?;
            let mut out = Output::new(BufWriter::with_capacity(64 << 10, stdout));
            let listed = props::print(&mut save, len, *depth, &mut out);
            // What was read before an error comes out before its message.
            let listed = out.flush().and(listed);
            if save.replaced > 0 {
                let (name, count) = (escape_os(command.file.as_os_str()), save.replaced);
                warn(&format!(
                    "{name}: {count} texts have UTF-16 that isn't valid, shown as U+FFFD"
                ));
            }
            listed
        }
        Action::Unpack { out } => {
            unpack::unpack(&mut save, &command.file, out)?;
            let out = escape_os(out.as_os_str());
            complain(TOOL, &format!("{len} bytes of GVAS written to {out}"));
            Ok(())
        }
    }
}

fn print(text: &str) -> Result<()> {
    let written = common::stdout().and_then(|mut out| {
        out.write_all(text.as_bytes())?;
        out.flush()
    });
    written.map_err(Error::Write)
}
