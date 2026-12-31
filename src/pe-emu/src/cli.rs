//! The command line.

use std::collections::BTreeMap;
use std::ffi::OsString;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use lexopt::{Arg as Opt, Parser, ValueExt};

use crate::emu::{Emu, Limits, Options, integer, moved};
use crate::live::{CodeFrom, Live, Source};
use crate::run::{Arg, Call, Conv, Ret, Returned, duration};
use crate::{Error, Image, Result, diff, image, serve};

const USAGE: &str = "\
Run functions of a Windows PE file (x86 or x64) in an emulator, outside the program.

The whole file is loaded, so globals, tables and callees are the real ones, and the file is only read. A function
that needs something missing stops with a report of what it read and where the pointer came from.

    pe-emu call FILE ADDR [options]     run one function and print what it returned and changed
    pe-emu serve FILE [options]         answer requests on standard input, one JSON object per line
    pe-emu diff FILE --pid PID          list the functions whose code differs in a process, such as hooks and patches

ADDR is a number or a name, of an export, of --names or of a block of --alloc. An offset can come after it, as in
obj+0x78. A value of the type ptr is written in the same way.

Options of call
    --this ADDR, --arg TYPE=X   arguments in order. TYPE is i32, u32, i64, u64, f32, f64 or ptr
    --alloc NAME=SIZE           a zeroed block with a name
    --set ADDR=TYPE=V,V...      initial values. TYPE can also be i8, u8, i16 or u16
    --stub ADDR[=VALUE]         make a function return at once. It can be an import, as in user32.dll!MessageBeep@4.
                                In 32 bits, @4 is the bytes of arguments that the function removes, and @0 means that
                                its caller does it
    --ret TYPE                  f32, f64, bool, i8 to i64, u8 to u64, or int for the whole register (default)
    --conv NAME                 cdecl, stdcall, thiscall, fastcall or borland, for x86
    --reads                     also list the fields of the blocks that the function read

Options of call and serve
    --names FILE                lines \"0xADDR Name\", with names to use as ADDR and to read in the output. The addresses
                                are those of the program at its own base, and move with --base and with the process of
                                --pid
    --base ADDR                 load the image at another address, with its relocations
    --fpcw WORD                 x87 control word at the start of a call, 0x27F by default
    --max-instructions N        of each call, 200000000 by default
    --max-seconds N             of each call, and to list the modules of a process, 10 by default
    --max-memory MIB            of emulated memory, snapshots and pages of a process, 1024 by default
    --heap BYTES                of the blocks that alloc and malloc give, 16 MiB by default

Options to use a process that has FILE loaded, which is only read and keeps running
    --pid PID                   take the data from this process, and all the memory that the code reaches. It has to
                                belong to the same user and to have this same build of FILE loaded. ADDR and the
                                output have the addresses of the process
    --process NAME              the program that the process runs, when it isn't FILE
    --code file|live            run the code of FILE (default), or the one of the process with its hooks and patches.
                                A section that is code and that the program can write is always the one of the process,
                                and a built-in function answers its import whatever address the process has for it

Options of diff, besides --pid, --process, --names, --max-memory and --max-seconds
    --only TEXT                 only the functions whose name or address has the text
    --limit N                   how many functions to list, 100 by default

The exit status is 0 when the function returned or diff compared all the code, 1 when the function stopped with a fault
or diff couldn't compare all of it, 2 for a wrong command line, a file or process that can't be used, an output that
can't be written, or an input of serve that ended inside a handler, and 141 when the reader of the output stopped early.
";

const MAX_NAMES_FILE: u64 = 256 << 20;
/// What a shell reports for a program that SIGPIPE ends, which the other tools also give.
const READER_STOPPED: u8 = 141;

/// Runs the program and returns its exit status.
pub fn main(args: impl Iterator<Item = OsString>) -> ExitCode {
    match run(Parser::from_iter(args)) {
        Ok(status) => ExitCode::from(status),
        Err(Error::Io(e)) if reader_stopped(&e) => ExitCode::from(READER_STOPPED),
        Err(e) => {
            // Standard error can be closed as well
            let _ = writeln!(io::stderr(), "pe-emu: {e}");
            ExitCode::from(2)
        }
    }
}

/// Where the program prints. `io::Stdout` says that a write worked when standard output is only open for reading, and a
/// file of its own says that it failed. It has no buffer.
#[cfg(unix)]
fn stdout() -> io::Result<std::fs::File> {
    use std::os::fd::AsFd;
    io::stdout().as_fd().try_clone_to_owned().map(Into::into)
}

/// On Windows `io::Stdout` tells of that error, and only it writes UTF-8 to a console.
#[cfg(not(unix))]
fn stdout() -> io::Result<io::Stdout> {
    Ok(io::stdout())
}

fn reader_stopped(error: &io::Error) -> bool {
    // Windows has more than one error for this, and Rust doesn't count this one as a broken pipe
    const ERROR_PIPE_NOT_CONNECTED: i32 = 233;
    let not_connected = error.raw_os_error() == Some(ERROR_PIPE_NOT_CONNECTED);
    error.kind() == io::ErrorKind::BrokenPipe || cfg!(windows) && not_connected
}

fn wrong<T>(text: String) -> Result<T> {
    Err(Error::Refused(text))
}

impl From<lexopt::Error> for Error {
    fn from(e: lexopt::Error) -> Self {
        Self::Refused(e.to_string())
    }
}

/// What the command line of `call` asks for, before the file is open.
struct Wanted {
    this: Option<String>,
    args: Vec<String>,
    allocs: Vec<String>,
    sets: Vec<String>,
    stubs: Vec<String>,
    ret: Ret,
    conv: Option<Conv>,
    reads: bool,
}

#[derive(Clone, Copy, PartialEq)]
enum Command {
    Call,
    Serve,
    Diff,
}

fn run(mut parser: Parser) -> Result<u8> {
    let command = match parser.next()? {
        Some(Opt::Value(command)) => command.string()?,
        Some(Opt::Long("help") | Opt::Short('h')) => {
            stdout()?.write_all(USAGE.as_bytes())?;
            return Ok(0);
        }
        Some(other) => return Err(other.unexpected().into()),
        None => return wrong("a command is missing, use call, serve or diff, or --help".into()),
    };
    let command = match command.as_str() {
        "call" => Command::Call,
        "serve" => Command::Serve,
        "diff" => Command::Diff,
        "run" => return wrong("run is a command of the launcher in bin/pe-emu".into()),
        _ => return wrong(format!("there is no command called {command}")),
    };
    let (call, diff) = (command == Command::Call, command == Command::Diff);
    let (mut options, mut names) = (Options::default(), None);
    let mut wanted = Wanted {
        this: None,
        args: Vec::new(),
        allocs: Vec::new(),
        sets: Vec::new(),
        stubs: Vec::new(),
        ret: Ret::Int,
        conv: None,
        reads: false,
    };
    let (mut pid, mut program, mut code) = (None, None, None);
    let (mut only, mut limit) = (None, 100);
    let (mut file, mut addr) = (None::<PathBuf>, None);
    while let Some(option) = parser.next()? {
        match option {
            Opt::Value(value) if file.is_none() => file = Some(value.into()),
            Opt::Value(value) if call && addr.is_none() => addr = Some(value.string()?),
            Opt::Long("names") => names = Some(PathBuf::from(parser.value()?)),
            Opt::Long("pid") => {
                pid = Some(narrow(
                    "the number of a process",
                    integer(&parser.value()?.string()?)?,
                )?)
            }
            Opt::Long("process") => program = Some(parser.value()?.string()?),
            Opt::Long("code") if !diff => {
                code = Some(choice(&mut parser, "code", CodeFrom::parse)?)
            }
            Opt::Long("only") if diff => only = Some(parser.value()?.string()?),
            Opt::Long("limit") if diff => {
                limit = narrow("--limit", integer(&parser.value()?.string()?)?)?
            }
            Opt::Long("base") if !diff => options.base = Some(integer(&parser.value()?.string()?)?),
            Opt::Long("fpcw") if !diff => {
                options.fpcw = narrow("--fpcw", integer(&parser.value()?.string()?)?)?
            }
            Opt::Long("heap") if !diff => options.heap = integer(&parser.value()?.string()?)?,
            Opt::Long("max-instructions") if !diff => {
                options.limits.instructions = integer(&parser.value()?.string()?)?;
            }
            Opt::Long("max-seconds") => {
                let seconds = parser.value()?.string()?;
                let number = seconds
                    .parse()
                    .ok()
                    .filter(|s: &f64| *s >= 0.0 && s.is_finite());
                let Some(number) = number else {
                    return wrong(format!("{seconds} is not a number of seconds"));
                };
                options.limits.seconds = number;
            }
            Opt::Long("max-memory") => {
                options.limits.memory =
                    integer(&parser.value()?.string()?)?.saturating_mul(1 << 20);
            }
            Opt::Long("this") if call => wanted.this = Some(parser.value()?.string()?),
            Opt::Long("arg") if call => wanted.args.push(parser.value()?.string()?),
            Opt::Long("alloc") if call => wanted.allocs.push(parser.value()?.string()?),
            Opt::Long("set") if call => wanted.sets.push(parser.value()?.string()?),
            Opt::Long("stub") if call => wanted.stubs.push(parser.value()?.string()?),
            Opt::Long("ret") if call => wanted.ret = choice(&mut parser, "result", Ret::parse)?,
            Opt::Long("conv") if call => {
                wanted.conv = Some(choice(&mut parser, "convention", Conv::parse)?)
            }
            Opt::Long("reads") if call => wanted.reads = true,
            Opt::Long("help") | Opt::Short('h') => {
                stdout()?.write_all(USAGE.as_bytes())?;
                return Ok(0);
            }
            other => return Err(other.unexpected().into()),
        }
    }
    let Some(file) = file else {
        return wrong("the file is missing".into());
    };
    if call && addr.is_none() {
        return wrong("the address of the function is missing".into());
    }
    let source = match (pid, program, code) {
        (Some(pid), program, code) => Some(Source {
            pid,
            program,
            code: code.unwrap_or(CodeFrom::File),
        }),
        (None, None, None) if diff => {
            return wrong("diff needs the number of the process, in --pid".into());
        }
        (None, None, None) => None,
        _ => return wrong("--process and --code need the number of the process, in --pid".into()),
    };
    let read_names = || names.as_deref().map_or(Ok(BTreeMap::new()), read_names);
    if let (true, Some(source)) = (diff, &source) {
        let limits = &options.limits;
        let (text, whole) = compared(&file, source, limits, read_names()?, only.as_deref(), limit)?;
        stdout()?.write_all(text.as_bytes())?;
        if !whole {
            let _ = writeln!(
                io::stderr(),
                "pe-emu: some of the code wasn't compared, the end of the list says what"
            );
        }
        return Ok(u8::from(!whole));
    }
    let open = |mut options: Options| {
        options.names = read_names()?;
        options.process = source;
        Emu::open(&file, options)
    };
    let Some(addr) = addr else {
        return match open(options) {
            Ok(mut emu) => {
                let output = &mut io::BufWriter::new(stdout()?);
                serve::serve(&mut emu, &mut io::stdin().lock(), output)?;
                Ok(0)
            }
            Err(e) => {
                let line = serde_json::json!({ "error": e.to_string() });
                stdout()?.write_all(format!("{line}\n").as_bytes())?;
                Ok(2)
            }
        };
    };
    let (text, status) = call_once(&mut open(options)?, &addr, &wanted)?;
    stdout()?.write_all(text.as_bytes())?;
    Ok(status)
}

/// Text of `diff`, and whether all the code was compared.
fn compared(
    file: &Path,
    source: &Source,
    limits: &Limits,
    names: BTreeMap<u64, String>,
    only: Option<&str>,
    limit: usize,
) -> Result<(String, bool)> {
    let data = image::read_file(file)?;
    let time = duration(limits.seconds);
    let live = Live::open(file, &data, source, time)?;
    let image = Image::load(&data, Some(live.base), limits.memory)?;
    let mut names = moved(names, image.moved);
    for (at, name) in &image.exports {
        names.entry(*at).or_insert_with(|| name.clone());
    }
    diff::report(&live, &image, &names, only, limit, time)
}

fn choice<T>(parser: &mut Parser, what: &str, parse: fn(&str) -> Option<T>) -> Result<T> {
    let name = parser.value()?.string()?;
    parse(&name).ok_or_else(|| Error::Refused(format!("there is no {what} called {name}")))
}

fn float(text: &str) -> Result<f64> {
    match text.parse() {
        Ok(value) => Ok(value),
        Err(_) => integer(text).map(|value| {
            if text.starts_with('-') {
                value as i64 as f64
            } else {
                value as f64
            }
        }),
    }
}

/// An integer in a type that has room for it, signed or not.
fn narrow<T: TryFrom<u64>>(what: &str, value: u64) -> Result<T> {
    value
        .try_into()
        .map_err(|_| Error::Refused(format!("{value:#x} is too large for {what}")))
}

/// Bytes of a number of one of the types of `--set`.
fn encode(kind: &str, text: &str) -> Result<Vec<u8>> {
    let size = match kind {
        "f32" => return Ok((float(text)? as f32).to_le_bytes().into()),
        "f64" => return Ok(float(text)?.to_le_bytes().into()),
        "u8" | "i8" => 1,
        "u16" | "i16" => 2,
        "u32" | "i32" => 4,
        "u64" | "i64" => 8,
        _ => return wrong(format!("there is no type called {kind}")),
    };
    let value = integer(text)?;
    let negative = text.starts_with('-') && value != 0;
    let bits = size * 8 - u32::from(kind.starts_with('i'));
    // The part above the type is all zeros, or all ones in a negative number
    let above = if bits == 64 { 0 } else { value as i64 >> bits };
    let fits = if kind.starts_with('i') {
        above == -i64::from(negative)
    } else {
        above == 0 && !negative
    };
    if !fits {
        return wrong(format!("{text} doesn't fit in {kind}"));
    }
    Ok(value.to_le_bytes()[..size as usize].into())
}

fn read_names(path: &Path) -> Result<BTreeMap<u64, String>> {
    if std::fs::metadata(path).is_ok_and(|m| m.len() > MAX_NAMES_FILE) {
        return wrong(format!("{} is larger than 256 MiB", path.display()));
    }
    let text = decoded(&image::read_file(path)?);
    let names = parse_names(&text);
    if names.is_empty() && !text.trim().is_empty() {
        return wrong(format!(
            "no line of {} has an address and a name, as in 0x401230 total",
            path.display()
        ));
    }
    Ok(names)
}

/// The text of a file, by the mark that it starts with. PowerShell 5 writes UTF-16 when its output goes to a file.
fn decoded(raw: &[u8]) -> String {
    let wide = |pairs: &[u8], order: fn([u8; 2]) -> u16| {
        let units: Vec<u16> = pairs
            .as_chunks()
            .0
            .iter()
            .map(|pair| order(*pair))
            .collect();
        String::from_utf16_lossy(&units)
    };
    match raw {
        [0xFF, 0xFE, rest @ ..] => wide(rest, u16::from_le_bytes),
        [0xFE, 0xFF, rest @ ..] => wide(rest, u16::from_be_bytes),
        [0xEF, 0xBB, 0xBF, rest @ ..] => String::from_utf8_lossy(rest).into(),
        _ => String::from_utf8_lossy(raw).into(),
    }
}

/// Lines with an address of 5 to 16 hexadecimal digits and a name. Other lines are left out.
fn parse_names(text: &str) -> BTreeMap<u64, String> {
    let line = |line: &str| {
        let (at, name) = line.trim().split_once(char::is_whitespace)?;
        let at = at.strip_prefix("0x").unwrap_or(at);
        let digits = (5..=16).contains(&at.len()) && at.bytes().all(|b| b.is_ascii_hexdigit());
        let at = u64::from_str_radix(at, 16).ok().filter(|_| digits)?;
        Some((at, name.trim().replace(image::is_hidden, "?")))
    };
    text.lines().filter_map(line).collect()
}

/// The blocks of `--alloc`, by name.
struct Blocks(BTreeMap<String, u64>);

impl Blocks {
    /// The address that a text stands for, when it starts with the name of a block.
    fn find(&self, text: &str) -> Option<Result<u64>> {
        let (name, offset) = text.rsplit_once('+').unwrap_or((text, "0"));
        let start = self.0.get(name)?;
        Some(integer(offset).map(|offset| start.wrapping_add(offset)))
    }

    /// The address that a text stands for, in a block or in the file.
    fn address(&self, emu: &Emu, text: &str) -> Result<u64> {
        self.find(text).unwrap_or_else(|| emu.address(text))
    }
}

fn split<'a>(option: &str, text: &'a str, shape: &str) -> Result<(&'a str, &'a str)> {
    let parts = text.split_once('=');
    parts.ok_or_else(|| Error::Refused(format!("{option} {text} is not {shape}")))
}

/// Prepares the state, calls the function and describes what it did. The number is the exit status.
fn call_once(emu: &mut Emu, addr: &str, wanted: &Wanted) -> Result<(String, u8)> {
    let mut blocks = Blocks(BTreeMap::new());
    for text in &wanted.allocs {
        let (name, size) = split("--alloc", text, "NAME=SIZE")?;
        if emu.names().iter().any(|(_, other)| *other == name) {
            return wrong(format!(
                "{name} is already a name of the file, give another one to the block"
            ));
        }
        blocks
            .0
            .insert(name.into(), emu.alloc(integer(size)?, Some(name), 16)?);
    }
    for text in &wanted.sets {
        let shape = "PLACE=TYPE=VALUE,VALUE...";
        let (place, rest) = split("--set", text, shape)?;
        let (kind, values) = split("--set", rest, shape)?;
        let mut data = Vec::new();
        for value in values.split(',') {
            match kind {
                "ptr" => match blocks.address(emu, value)? {
                    at if emu.x64() => data.extend(at.to_le_bytes()),
                    at => data.extend(narrow::<u32>("ptr", at)?.to_le_bytes()),
                },
                kind => data.extend(encode(kind, value)?),
            }
        }
        emu.write(blocks.address(emu, place)?, &data)?;
    }
    for text in &wanted.stubs {
        let (target, value) = text.rsplit_once('=').unwrap_or((text, "0"));
        let target = match blocks.find(target) {
            Some(at) => at?.into(),
            None => emu.target(target)?,
        };
        emu.stub(target, integer(value)?, Ret::Int, None)?;
    }
    let mut args = Vec::new();
    for text in &wanted.args {
        let (kind, value) = split("--arg", text, "TYPE=VALUE")?;
        args.push(match kind {
            "ptr" => Arg::Int(blocks.address(emu, value)?),
            // Checked as a value in memory, and a negative one keeps its sign in a wider register
            "i32" | "u32" => encode(kind, value).and_then(|_| Ok(Arg::Int(integer(value)?)))?,
            "i64" | "u64" => encode(kind, value).and_then(|_| Ok(Arg::I64(integer(value)?)))?,
            "f32" => Arg::F32((float(value)? as f32).to_bits()),
            "f64" => Arg::F64(float(value)?.to_bits()),
            _ => return wrong(format!("there is no type of argument called {kind}")),
        });
    }
    let this = wanted
        .this
        .as_deref()
        .map(|text| blocks.address(emu, text))
        .transpose()?;
    if let (Some(at), Some(text)) = (this, &wanted.this)
        && !blocks.0.contains_key(text)
    {
        emu.label(at, 0x1000, "this")?;
    }
    let before = emu.snapshot()?;

    let Limits {
        instructions,
        seconds,
        ..
    } = *emu.limits();
    let (conv, ret, reads) = (wanted.conv, wanted.ret, wanted.reads);
    let call = Call {
        addr: blocks.address(emu, addr)?,
        this,
        args: &args,
        conv,
        ret,
        instructions,
        seconds,
        trace: false,
        reads,
    };
    // No option replaces a function by a handler
    let returned = match emu.call(&call, &mut |_, _, _| Ok(0)) {
        Ok(returned) => returned,
        Err(Error::Fault(text)) => return Ok((format!("fault {text}\n"), 1)),
        Err(e) => return Err(e),
    };
    Ok((described(emu, ret, &returned, before)?, 0))
}

/// A result as text. An integer goes in hexadecimal, and a negative one in decimal as well.
fn result_text(ret: Ret, value: u64) -> String {
    match ret {
        Ret::F32 | Ret::F64 => shortest(f64::from_bits(value)),
        Ret::Sized { bits, signed: true } if value >> 63 == 1 => {
            format!(
                "{:#x} ({})",
                value << (64 - bits) >> (64 - bits),
                value as i64
            )
        }
        _ => format!("{value:#x}"),
    }
}

fn described(emu: &Emu, ret: Ret, returned: &Returned, before: u64) -> Result<String> {
    let mut lines = vec![format!("returned {}", result_text(ret, returned.value))];
    let (changes, more) = emu.changes(before, 40)?;
    let change =
        |c: &crate::emu::Change| format!("  {}  {}", emu.place_name(c.at), shown(c.old, c.new));
    lines.extend(changes.iter().map(change));
    if more {
        lines.push("  and more, only the first 40 changes are listed".into());
    }
    for (name, count) in emu.stubbed()? {
        lines.push(format!("  stub {name} ran {count} times"));
    }
    if let Some(reads) = returned.reads.as_ref().filter(|r| !r.entries.is_empty()) {
        let mut entries = reads.entries.clone();
        entries.sort_unstable();
        let entries: Vec<_> = entries
            .iter()
            .map(|(at, n)| format!("{}:{n}", emu.place_name(*at)))
            .collect();
        lines.push(format!(
            "  read {}{}",
            entries.join(" "),
            if reads.cut { " and more" } else { "" }
        ));
    }
    Ok(lines.join("\n") + "\n")
}

/// Four bytes before and after, and the floats that they are when both look like one.
fn shown(old: [u8; 4], new: [u8; 4]) -> String {
    let [old, new] = [old, new].map(u32::from_le_bytes);
    let text = format!("{old:#x} -> {new:#x}");
    let floats = [old, new].map(f32::from_bits);
    if !floats
        .iter()
        .all(|v| *v == 0.0 || v.abs() > 1e-6 && v.abs() < 1e9)
    {
        return text;
    }
    let [old, new] = floats.map(shortest);
    format!("{text} ({old} -> {new})")
}

/// The shortest text that reads back as the same number, of 32 or 64 bits, as Python writes it.
fn shortest(value: impl std::fmt::Debug) -> String {
    let text = format!("{value:?}").to_lowercase();
    match text.split_once('e') {
        Some((digits, power)) => {
            let power: i32 = power.parse().unwrap_or(0);
            let sign = if power < 0 { '-' } else { '+' };
            format!("{digits}e{sign}{:02}", power.abs())
        }
        None => text,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn integers_take_a_sign_and_a_base() {
        for (text, value) in [
            ("10", 10),
            ("0x1F", 31),
            ("-1", u64::MAX),
            ("+7", 7),
            ("-0x10", 16u64.wrapping_neg()),
            ("-0x8000000000000000", 1 << 63),
        ] {
            assert_eq!(integer(text).unwrap(), value, "{text}");
        }
        for text in [
            "",
            "0x",
            "x",
            "1.5",
            "--1",
            "0x-1",
            "+-1",
            "18446744073709551616",
            "-9223372036854775809",
        ] {
            assert!(integer(text).is_err(), "{text}");
        }
    }

    #[test]
    fn a_value_has_to_fit_its_type() {
        for (kind, text, bytes) in [
            ("u8", "255", &[255][..]),
            ("i8", "-128", &[128]),
            ("i8", "127", &[127]),
            ("i16", "-2", &[0xFE, 0xFF]),
            ("u32", "0xFFFFFFFF", &[255; 4]),
            ("i64", "-1", &[255; 8]),
            ("u64", "18446744073709551615", &[255; 8]),
            ("f32", "1.5", &[0, 0, 0xC0, 0x3F]),
            ("f64", "-2", &[0, 0, 0, 0, 0, 0, 0, 0xC0]),
            ("f32", "0x10", &[0, 0, 0x80, 0x41]),
        ] {
            assert_eq!(encode(kind, text).unwrap(), bytes, "{kind} {text}");
        }
        for (kind, text) in [
            ("u8", "256"),
            ("u8", "-1"),
            ("i8", "128"),
            ("i8", "-129"),
            ("i32", "0x80000000"),
            ("i64", "0x8000000000000000"),
            ("u64", "-1"),
            ("i32", "1.5"),
            ("u128", "1"),
        ] {
            assert!(encode(kind, text).is_err(), "{kind} {text}");
        }
    }

    #[test]
    fn floats_look_like_those_of_python() {
        for (value, text) in [
            (3.75, "3.75"),
            (6.0, "6.0"),
            (0.1, "0.1"),
            (1e-5, "1e-05"),
            (0.0001, "0.0001"),
            (1e16, "1e+16"),
            (1.5e300, "1.5e+300"),
            (-0.0, "-0.0"),
            (f64::INFINITY, "inf"),
            (-f64::INFINITY, "-inf"),
            (f64::NAN, "nan"),
        ] {
            assert_eq!(shortest(value), text);
        }
        for (value, text) in [(0.1f32, "0.1"), (1e16, "1e+16"), (1.0 / 3.0, "0.33333334")] {
            assert_eq!(shortest(value), text);
        }
    }

    #[test]
    fn a_change_has_its_bits_and_the_floats_that_they_may_be() {
        for (old, new, text) in [
            (1.5f32, 2.0f32, "0x3fc00000 -> 0x40000000 (1.5 -> 2.0)"),
            // The same with seven digits
            (
                100_000.0,
                100_000.01,
                "0x47c35000 -> 0x47c35001 (100000.0 -> 100000.01)",
            ),
            (0.0, -0.0, "0x0 -> 0x80000000 (0.0 -> -0.0)"),
            (0.0, 1e9, "0x0 -> 0x4e6e6b28"),
            (0.0, 1e-6, "0x0 -> 0x358637bd"),
            (f32::NAN, 1.0, "0x7fc00000 -> 0x3f800000"),
            (f32::from_bits(1), f32::from_bits(100_000), "0x1 -> 0x186a0"),
        ] {
            assert_eq!(shown(old.to_le_bytes(), new.to_le_bytes()), text);
        }
    }

    #[test]
    fn a_result_is_in_hexadecimal_with_its_sign_apart() {
        for (name, value, text) in [
            ("int", -2, "0xfffffffffffffffe"),
            ("u64", -2, "0xfffffffffffffffe"),
            ("i64", -2, "0xfffffffffffffffe (-2)"),
            ("i64", i64::MIN, "0x8000000000000000 (-9223372036854775808)"),
            ("i32", -2, "0xfffffffe (-2)"),
            ("i8", -128, "0x80 (-128)"),
            ("i8", 127, "0x7f"),
            ("bool", 1, "0x1"),
            ("f32", 1.5f64.to_bits() as i64, "1.5"),
        ] {
            let ret = Ret::parse(name).unwrap();
            assert_eq!(result_text(ret, value as u64), text, "{name}");
        }
    }

    #[test]
    fn a_reader_that_stopped_is_told_from_other_errors() {
        assert!(reader_stopped(&io::ErrorKind::BrokenPipe.into()));
        assert!(!reader_stopped(&io::ErrorKind::StorageFull.into()));
        let not_connected = io::Error::from_raw_os_error(233);
        assert_eq!(reader_stopped(&not_connected), cfg!(windows));
    }

    #[test]
    fn names_come_from_lines_with_an_address() {
        let names = parse_names(
            "0x401000 main\n  00402000\tg world \n# 0x1 no\n40 short\n0x403000\nzz401000 bad\n0x404000 a\u{202E}b\x1b\n",
        );
        let names: Vec<_> = names
            .iter()
            .map(|(at, name)| (*at, name.as_str()))
            .collect();
        assert_eq!(
            names,
            [
                (0x401000, "main"),
                (0x402000, "g world"),
                (0x404000, "a?b?")
            ]
        );
    }
}
