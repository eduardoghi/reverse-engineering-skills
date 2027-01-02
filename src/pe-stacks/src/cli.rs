//! The command line.

use std::ffi::{OsStr, OsString};
use std::os::unix::ffi::OsStrExt;
use std::path::PathBuf;
use std::str::FromStr;

use crate::common::escape_os;

pub const USAGE: &str = "\
usage: pe-stacks [--from T0] [--to T1] [--depth DEPTH] [--module MODULE] [--top TOP] [--all]
                 perf_data (PID | --maps MAPS)
";

pub const HELP: &str = "
Call stacks of 32-bit Windows code from a perf recording of a Wine process.

  perf record --call-graph=dwarf,8192 --user-callchains -F 299 -p PID -o perf.data -- sleep 60
  pe-stacks perf.data PID                     functions and the innermost frames of each sample
  pe-stacks --maps maps.txt perf.data         same, with /proc/PID/maps saved while it ran

Under the new wow64 mode of Wine a 32-bit program runs inside a 64-bit
process. perf unwinds its frames as 64-bit ones, so --call-graph=fp gives
garbage and the PE images show up as [JIT] or as DLLs without symbols. The
dwarf mode still copies the raw user stack of every sample. This tool reads
that copy, takes every 32-bit word that points into an executable section of
a PE image right after the bytes of a call instruction, and lists it as a
candidate for a return address. The words closer to the stack pointer are the
deeper frames. The sampled instruction pointer, when it is in a PE image, is the
innermost frame, the function that was running, and the only one that is known.

A stack scan finds stale return addresses too, left by calls that already
returned, and words after call bytes that are part of another instruction, since
nothing tells where the instructions before them start. They repeat less than the
real chain, so read the counts, not a single sample. Names come from the export
table, so a nested or private function shows as the export before it plus an
offset.

options:
  --maps MAPS      a saved copy of /proc/PID/maps, instead of the PID of a process that still runs
  --from T0        first sample time (perf seconds)
  --to T1          last sample time
  --depth DEPTH    innermost frames per path (default 4)
  --module MODULE  start each path at the innermost frame of this image
  --top TOP        lines of each list (default 25)
  --all            also list the functions found in every sample (the message loop and the event)
  -h, --help       show this help and exit
  --version        show the version and exit

The recording is a file that perf record wrote, compressed with -z or not. One written with --threads isn't read. perf_data - reads
standard input, which takes only what perf record writes to a pipe, with -o -.

A file that is cut gets status 1. One that lost only the sections that follow the data, which its header declares, still
gets the report, with a line that says that it is cut.

A recording in the format of a pipe, from standard input or from a file that it was redirected to, doesn't say where it ends,
and its report has a line that says so. One that ends in a sample gets status 1, since an ordinary perf record doesn't end
there and it may be cut, though perf inject -b -o - of a program that was still running can end there too, and so, going by
its source, can perf record --off-cpu. A cut after any other record, such as the mark that perf leaves after each pass, can't
be told from the end of a recording, so status 0 says that what came was read, not that the recording is complete. Record to
a file with -o to have that checked.

The exit code is 0 with a report, 1 without one, when the recording is cut, may be cut or wasn't finished by perf, or when no
path can start at the image of --module, because no image of that name has code that was read, and 2 for a wrong command
line. It is also 1 when stderr refuses a message, since the message can be the only sign of something missing.

A recording that perf didn't finish is read up to where it stops, and the report says so. It also says how many samples were
lost or left out, whether they are of more than one process, such as the children that perf also records, and how many images
couldn't be read, with the number of samples that ran outside the ones read.

The images of the maps that can't be read, because the file is gone or isn't a PE image, are left out with a line on stderr that
counts them and names one, an .exe before any other. There is no report when none of the images can be read, or when no sample
of 32-bit code is in the time asked for.

Limits, past which the exit code is 1: 64 MiB of maps, 4096 mapped images, 4 Mi exports, 1 Mi different frames with
128 MiB of text, 1 Mi different paths with 16 Mi frames, 1 Mi seconds with samples, samples of 1 Mi processes and a report of
1 GiB. Compressed data can expand to 256 MiB plus 8192 times its size, up to 64 GiB. An image with more than 512 sections isn't
read.
";

pub struct Args {
    pub perf_data: PathBuf,
    /// The file that the images are read from, given by `--maps` or by the PID.
    pub maps: PathBuf,
    /// Seconds of the clock of perf.
    pub from: f64,
    pub to: f64,
    pub depth: usize,
    pub module: Option<OsString>,
    pub top: usize,
    pub all: bool,
}

pub enum Parsed {
    Run(Args),
    Help,
    Version,
}

fn number<T: FromStr>(name: &OsStr, value: &OsStr) -> Result<T, String> {
    let parsed = value.to_str().and_then(|v| v.parse().ok());
    parsed.ok_or_else(|| format!("wrong value for {}: {}", escape_os(name), escape_os(value)))
}

/// Reads the arguments from left to right, and the first one that is wrong or asks for the help decides.
pub fn parse(mut arguments: impl Iterator<Item = OsString>) -> Result<Parsed, String> {
    let (mut perf_data, mut pid, mut maps) = (None, None, None);
    let (mut from, mut to) = (0.0, f64::INFINITY);
    let (mut depth, mut top) = (4, 25);
    let (mut module, mut all) = (None, false);
    let mut options = true;
    while let Some(arg) = arguments.next() {
        let bytes = arg.as_bytes();
        if !options || !bytes.starts_with(b"-") || bytes == b"-" {
            if perf_data.is_none() {
                perf_data = Some(arg.into());
            } else if pid.is_none() {
                pid = Some(arg);
            } else {
                return Err(format!("unexpected argument {}", escape_os(&arg)));
            }
            continue;
        }
        match bytes {
            b"--" => options = false,
            b"-h" | b"--help" => return Ok(Parsed::Help),
            b"--version" => return Ok(Parsed::Version),
            b"--all" => all = true,
            _ => {
                let equals = bytes.iter().position(|&b| b == b'=');
                let (name, attached) = bytes.split_at(equals.unwrap_or(bytes.len()));
                let name = OsStr::from_bytes(name);
                let mut value = || match attached.strip_prefix(b"=") {
                    Some(value) => Ok(OsStr::from_bytes(value).to_os_string()),
                    None => arguments
                        .next()
                        .ok_or_else(|| format!("{} needs a value", escape_os(name))),
                };
                match name.as_bytes() {
                    b"--maps" => maps = Some(value()?.into()),
                    b"--from" => from = number(name, &value()?)?,
                    b"--to" => to = number(name, &value()?)?,
                    b"--depth" => depth = number(name, &value()?)?,
                    b"--module" => module = Some(value()?).filter(|m| !m.is_empty()),
                    b"--top" => top = number(name, &value()?)?,
                    _ => return Err(format!("unknown option {}", escape_os(&arg))),
                }
            }
        }
    }
    let perf_data = perf_data.ok_or("give the recording")?;
    let of_pid = |pid: OsString| {
        let mut path = OsString::from("/proc/");
        path.push(pid);
        path.push("/maps");
        path.into()
    };
    let maps = maps.or(pid.map(of_pid));
    Ok(Parsed::Run(Args {
        perf_data,
        maps: maps.ok_or("give the PID or --maps")?,
        from,
        to,
        depth,
        module,
        top,
        all,
    }))
}
