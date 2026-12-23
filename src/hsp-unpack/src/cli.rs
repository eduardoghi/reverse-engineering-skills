//! The command line.

use std::path::PathBuf;

use lexopt::prelude::*;

use crate::common::{escape, escape_os};

pub const USAGE: &str = "\
Usage:
  hsp-unpack list FILE          size and name of each file of the archive
  hsp-unpack extract FILE DIR   write the files under DIR, with the scripts decoded
";

pub const ABOUT: &str = "Read programs written in HSP (Hot Soup Processor) without running them.\n";

pub const DETAILS: &str = "\
Options:
  --archive OFFSET           read the DPMX archive at this offset, in decimal or 0x hexadecimal,
                             for a file that has more than one or whose runtime isn't known
  -h, --help                 show this help
  --version                  show the version

An HSP program is a stock runtime with a DPMX archive appended to it, and what it does is in
start.ax inside that archive. FILE is such a program or the archive alone. The DPM2 archives of
HSP 3.7 aren't read.

The runtime opens the archive that its options point to. That is checked for the official
runtimes. One with changed code or data can still open something else, and only a comparison
with the official one tells. --archive skips the check, so what it shows may not be what runs.

extract writes a file that it can't decode as stored, with .encrypted or .scrambled added to
its name, and says so. Names can't leave DIR, and a repeated one gets a number.

Limits:
  1 GiB of output, and of an input that isn't a regular file
  64 MiB for a script, and extract writes a larger one as stored
  1048576 files in an archive

Exit codes are 0 when everything was read, 2 when the command line or the file is refused or the
output can't be written, 130 when extract is interrupted and 141 when the reader of the output
stops.
";

pub enum Request {
    Help,
    Version,
    Read(Command),
}

pub struct Command {
    pub file: PathBuf,
    pub archive: Option<u64>,
    pub action: Action,
}

pub enum Action {
    List,
    Extract { folder: PathBuf },
}

/// Reads the arguments from left to right. The first one that is wrong or asks for the help
/// decides.
pub fn parse(mut args: lexopt::Parser) -> Result<Request, String> {
    let mut command = None;
    let mut archive = None;
    let mut paths = Vec::new();
    while let Some(arg) = args.next().map_err(|error| escape(&error.to_string()))? {
        match (arg, command) {
            (Short('h') | Long("help"), _) => return Ok(Request::Help),
            (Long("version"), _) => return Ok(Request::Version),
            (Value(name), None) => {
                let mut known = ["list", "extract"].into_iter();
                command = known.find(|known| name == *known);
                if command.is_none() {
                    return Err(format!("unknown command {}", escape_os(&name)));
                }
                continue;
            }
            (Value(path), Some(name)) => {
                if paths.len() == if name == "extract" { 2 } else { 1 } {
                    return Err(format!("unexpected argument {}", escape_os(&path)));
                }
                // An unset variable of a shell script would make DIR the current folder.
                if path.is_empty() {
                    return Err("an argument is empty".to_owned());
                }
                paths.push(PathBuf::from(path));
                continue;
            }
            (Long("archive"), Some(_)) => {}
            (Long(name), _) => return Err(format!("unknown option --{}", escape(name))),
            (Short(name), _) => {
                return Err(format!("unknown option -{}", escape(&name.to_string())));
            }
        }
        let value = args.value().map_err(|error| escape(&error.to_string()))?;
        archive = Some(offset(&value.to_string_lossy()).ok_or_else(|| {
            let value = escape_os(&value);
            format!("--archive takes an offset in decimal or 0x hexadecimal, not {value}")
        })?);
    }
    let command = command.ok_or("no command given")?;
    let mut paths = paths.into_iter();
    let file = paths.next().ok_or(format!("{command} needs a file"))?;
    let action = match command {
        "list" => Action::List,
        _ => Action::Extract {
            folder: paths.next().ok_or("extract needs a file and a folder")?,
        },
    };
    Ok(Request::Read(Command {
        file,
        archive,
        action,
    }))
}

fn offset(text: &str) -> Option<u64> {
    let digits = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X"));
    let (digits, radix) = digits.map_or((text, 10), |digits| (digits, 16));
    // from_str_radix would take a sign.
    if digits.starts_with('+') {
        return None;
    }
    u64::from_str_radix(digits, radix).ok()
}

#[cfg(test)]
mod tests {
    use std::ffi::OsString;

    use super::*;

    fn run(args: &[&str]) -> Result<Request, String> {
        parse(lexopt::Parser::from_args(args.iter().map(OsString::from)))
    }

    #[test]
    fn the_first_problem_or_request_decides() {
        assert!(matches!(run(&["list", "-h", "--nope"]), Ok(Request::Help)));
        assert!(matches!(run(&["--version", "-h"]), Ok(Request::Version)));
        for (args, message) in [
            (&["--nope", "--help"][..], "unknown option --nope"),
            (&["run"], "unknown command run"),
            (&[], "no command given"),
            (&["list"], "list needs a file"),
            (&["extract", "a"], "extract needs a file and a folder"),
            (&["extract", "a", ""], "an argument is empty"),
            (&["list", "a", "b\n"], "unexpected argument b\\n"),
            (&["list", "a", "--dump", "b"], "unknown option --dump"),
            (&["list", "a", "--arch=1"], "unknown option --arch"),
            (&["list", "a", "-x"], "unknown option -x"),
        ] {
            assert_eq!(run(args).err().as_deref(), Some(message));
        }
    }

    #[test]
    fn an_offset_is_decimal_or_hexadecimal() {
        assert_eq!(offset("155648"), Some(0x26000));
        assert_eq!(offset("0x2A"), Some(42));
        for wrong in ["", "0x", "-1", "+1", "0x+1", "1_0", "0o7", "a"] {
            assert_eq!(offset(wrong), None, "{wrong}");
        }
    }
}
