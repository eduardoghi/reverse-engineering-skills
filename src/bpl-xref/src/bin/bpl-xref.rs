//! Experimental Rust command line. The public wrapper still runs the Python
//! implementation; this binary exposes `strings`, `str`, `calls`, `flags`,
//! `dfm`, `vmt`, `vcall`, `enum`, `case` and `fingerprint`.

#![forbid(unsafe_code)]
// Every write handles its error, through `write_output`, `note` and `finish`.
#![deny(clippy::print_stdout, clippy::print_stderr)]

use std::env;
use std::ffi::{OsStr, OsString};
use std::fmt;
use std::io::{self, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use bpl_xref::analysis::{Analysis, AnalysisError};
use bpl_xref::case::{
    CaseError, CaseOptions, SUPPOSED, exhaustion_kind_text, exhaustion_text, parse_site,
    run_case_with,
};
use bpl_xref::program::ProgramSet;
use bpl_xref::vcall::{Assumptions, Cut, VcallError, VcallOptions, VcallReport, run_vcall};
use bpl_xref::{
    Budget, CallsError, CallsOptions, CommandError, DfmCommandError, DfmOptions, DfmReport,
    EnumCommandError, Error, EventReport, ExportTable, FileTables, ImageBytes, ImportTable, Limits,
    PeKind, PeView, TableIssue, TableState, VmtCommandError, VmtOptions, calls_command,
    dfm_command, enum_command, fingerprint, flags_command, str_command, string_analysis,
    vmt_command,
};

/// The streams and the limits of a run, which the tests replace.
#[cfg(not(test))]
mod outside {
    use std::io;

    // On Unix, `io::Stdout` and `io::Stderr` report a write refused with
    // `EBADF`, as by a descriptor open only for reading, as done. A `File` over
    // a duplicate of the descriptor reports the error. It has no buffer. A
    // closed descriptor is out of reach, as the standard library opens
    // `/dev/null` in its place before `main`.
    #[cfg(unix)]
    pub type Stdout = std::fs::File;
    #[cfg(unix)]
    pub type Stderr = std::fs::File;

    #[cfg(unix)]
    pub fn stdout() -> io::Result<Stdout> {
        duplicate(io::stdout())
    }

    #[cfg(unix)]
    pub fn stderr() -> io::Result<Stderr> {
        duplicate(io::stderr())
    }

    #[cfg(unix)]
    fn duplicate(stream: impl std::os::fd::AsFd) -> io::Result<std::fs::File> {
        stream.as_fd().try_clone_to_owned().map(Into::into)
    }

    // On Windows the standard streams report that error, and only they write
    // UTF-8 to a console.
    #[cfg(not(unix))]
    pub type Stdout = io::StdoutLock<'static>;
    #[cfg(not(unix))]
    pub type Stderr = io::StderrLock<'static>;

    #[cfg(not(unix))]
    pub fn stdout() -> io::Result<Stdout> {
        Ok(io::stdout().lock())
    }

    #[cfg(not(unix))]
    pub fn stderr() -> io::Result<Stderr> {
        Ok(io::stderr().lock())
    }

    pub fn limits(limits: bpl_xref::Limits) -> bpl_xref::Limits {
        limits
    }
}

#[cfg(test)]
#[path = "../../tests/support/class_images.rs"]
mod class_images;
#[cfg(test)]
#[allow(dead_code)]
#[path = "../../tests/support/probe_image.rs"]
mod probe_image;
#[cfg(test)]
#[path = "bpl-xref/quotas.rs"]
mod quotas;
#[cfg(test)]
use quotas::outside;

fn main() -> ExitCode {
    run(env::args_os().skip(1))
}

fn run(mut args: impl Iterator<Item = OsString>) -> ExitCode {
    match args.next().as_deref() {
        Some(command) if command == OsStr::new("strings") => strings(args.collect()),
        Some(command) if command == OsStr::new("str") => str(args.collect()),
        Some(command) if command == OsStr::new("calls") => calls(args.collect()),
        Some(command) if command == OsStr::new("flags") => flags(args.collect()),
        Some(command) if command == OsStr::new("dfm") => dfm(args.collect()),
        Some(command) if command == OsStr::new("vmt") => vmt(args.collect()),
        Some(command) if command == OsStr::new("vcall") => vcall(args.collect()),
        Some(command) if command == OsStr::new("enum") => enumerated(args.collect()),
        Some(command) if command == OsStr::new("case") => case(args.collect()),
        Some(command) if command == OsStr::new("fingerprint") => fingerprint(args.collect()),
        Some(command) if command == OsStr::new("-h") || command == OsStr::new("--help") => {
            help(HELP)
        }
        Some(command) => finish(
            2,
            format_args!(
                "usage: bpl-xref COMMAND ...\nbpl-xref: error: unknown command {command:?}"
            ),
        ),
        None => finish(
            2,
            format_args!("usage: bpl-xref COMMAND ...\nbpl-xref: error: a command is required"),
        ),
    }
}

/// The exit status when the reader of a pipe is gone, the one a shell shows
/// for a program that `SIGPIPE` ended.
const CLOSED_PIPE: u8 = 141;

/// Whether `error` says that the reader of a stream left. The standard
/// library gives `BrokenPipe` to `EPIPE` and, on Windows, to
/// `ERROR_BROKEN_PIPE` and `ERROR_NO_DATA`. A socket closed with data still
/// unread gives `ConnectionReset` to a write that was waiting for its reader.
fn reader_left(error: &io::Error) -> bool {
    matches!(
        error.kind(),
        io::ErrorKind::BrokenPipe | io::ErrorKind::ConnectionReset
    )
}

/// Standard output, which keeps the error that stopped it, the first one. A
/// later one comes from a new try, as the flush after a failed write. The
/// commands of the library return the error as their own, without its kind or
/// its source.
struct Tracked<W> {
    inner: W,
    failure: Option<io::Error>,
}

impl<W: Write> Tracked<W> {
    fn keep<T>(&mut self, result: io::Result<T>) -> io::Result<T> {
        match result {
            // The writer above tries an interrupted call again.
            Err(error) if error.kind() != io::ErrorKind::Interrupted => {
                let kind = error.kind();
                self.failure.get_or_insert(error);
                Err(kind.into())
            }
            other => other,
        }
    }
}

impl<W: Write> Write for Tracked<W> {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        let result = self.inner.write(buf);
        self.keep(result)
    }

    fn flush(&mut self) -> io::Result<()> {
        let result = self.inner.flush();
        self.keep(result)
    }
}

type Output<W = outside::Stdout> = BufWriter<Tracked<W>>;

/// Runs `write` over standard output. Every answer goes through here.
fn write_output<T>(write: impl FnOnce(&mut Output) -> T) -> io::Result<T> {
    write_through(outside::stdout()?, write)
}

/// Runs `write` over a buffer of `inner`, flushes it and returns what `write`
/// returned. A write or flush that failed comes first, whatever `write`
/// made of it.
fn write_through<W: Write, T>(inner: W, write: impl FnOnce(&mut Output<W>) -> T) -> io::Result<T> {
    let mut out = BufWriter::new(Tracked {
        inner,
        failure: None,
    });
    let result = write(&mut out);
    let flushed = out.flush();
    // Taking the buffer apart keeps the drop from writing again.
    let (tracked, _unwritten) = out.into_parts();
    match tracked.failure {
        Some(error) => Err(error),
        None => flushed.map(|()| result),
    }
}

fn diagnose(message: fmt::Arguments<'_>) -> io::Result<()> {
    // Stderr has no buffer, so the line goes whole and not piece by piece.
    let line = format!("{message}\n");
    outside::stderr()?.write_all(line.as_bytes())
}

/// Writes a warning or a summary of a run that goes on.
fn note(message: fmt::Arguments<'_>) -> Result<(), Failure> {
    diagnose(message).map_err(Failure::Diagnostic)
}

/// The exit status after `error` stopped a write of a run that would end
/// with `status`.
fn status_after(error: &io::Error, status: u8) -> ExitCode {
    ExitCode::from(if reader_left(error) {
        CLOSED_PIPE
    } else {
        status
    })
}

/// Writes the last message of a run and returns its exit status.
fn finish(status: u8, message: fmt::Arguments<'_>) -> ExitCode {
    match diagnose(message) {
        Ok(()) => ExitCode::from(status),
        Err(error) => status_after(&error, status),
    }
}

/// Ends a run whose answer standard output did not take. A reader that left
/// ends it in silence, as `SIGPIPE` would.
fn output_failed(error: &io::Error) -> ExitCode {
    if !reader_left(error) {
        // The status stays that of the output, whatever stderr does.
        let _ = diagnose(format_args!("bpl-xref: cannot write output: {error}"));
    }
    status_after(error, 1)
}

fn help(text: &str) -> ExitCode {
    match write_output(|out| out.write_all(text.as_bytes())).and_then(|written| written) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => output_failed(&error),
    }
}

/// Why a command ended before it gave its whole answer.
enum Failure {
    /// The file could not be read or analysed.
    File(String),
    /// A quota or a limit ended the command, whatever it had written.
    Limit(String),
    /// Standard output did not take the answer.
    Output(io::Error),
    /// Standard error did not take a warning or a summary.
    Diagnostic(io::Error),
}

impl From<AnalysisError> for Failure {
    fn from(error: AnalysisError) -> Self {
        let message = error.to_string();
        if error.is_limit() {
            Self::Limit(message)
        } else {
            Self::File(message)
        }
    }
}

impl From<Error> for Failure {
    fn from(error: Error) -> Self {
        AnalysisError::Index(error).into()
    }
}

impl From<CaseError> for Failure {
    fn from(error: CaseError) -> Self {
        match error {
            CaseError::Analysis(error) => error.into(),
            CaseError::Io(error) => Self::Output(error),
        }
    }
}

impl From<VcallError> for Failure {
    fn from(error: VcallError) -> Self {
        match error {
            VcallError::Analysis(error) => error.into(),
            VcallError::Io(error) => Self::Output(error),
        }
    }
}

/// What a command says of a file that has no 32-bit code.
fn wide_image() -> Failure {
    Failure::File("64-bit PE, only 32-bit code uses absolute pointers".to_owned())
}

impl Failure {
    fn exit(self, path: &Path) -> ExitCode {
        let status = if matches!(self, Self::Limit(_)) { 2 } else { 1 };
        match self {
            Self::File(message) | Self::Limit(message) => {
                let path_text = shown(path.as_os_str());
                match note(format_args!("bpl-xref: {path_text}: {message}")) {
                    Ok(()) => ExitCode::from(status),
                    Err(lost) => lost.exit(path),
                }
            }
            Self::Output(error) => output_failed(&error),
            // What the run had to say is lost, so it did not succeed.
            Self::Diagnostic(error) => status_after(&error, 1),
        }
    }
}

/// What a command that ran to its end leaves for [`end`]. Its answer is
/// written already.
///
/// A command that has something new to leave out counts it in its report, with
/// the quota, the limit or the table behind it, and its `run_*` function here
/// says it once with [`Answer::missing`], after the answer is written. That
/// line is all that gives the status 2. A doubt that the answer states on its
/// own line is not a missing part. An error of a quota that ends the command
/// goes up as [`Failure`], which tells it from an error of the file.
#[derive(Default)]
struct Answer {
    /// Something that the command gives is not in the answer, and stderr says
    /// what.
    incomplete: bool,
    /// Why there is no answer, the last line of stderr.
    refusal: Option<String>,
}

impl Answer {
    /// The answer about the images of `files`, once it is written. What any
    /// command looks for can be in the bytes that a cut file lost.
    fn about<'a>(
        files: impl IntoIterator<Item = (&'a Path, &'a PeView<'a>)>,
    ) -> Result<Self, Failure> {
        let mut answer = Self::default();
        for (path, image) in files {
            if image.is_cut() {
                answer.missing(format_args!(
                    "bpl-xref: {}: the file ends before the bytes that its sections declare",
                    shown(path.as_os_str())
                ))?;
            }
        }
        Ok(answer)
    }

    /// Writes what the answer does not have. Only this marks an answer as
    /// incomplete, so its status never comes without the reason.
    fn missing(&mut self, message: fmt::Arguments<'_>) -> Result<(), Failure> {
        note(message)?;
        self.incomplete = true;
        Ok(())
    }

    /// Writes a summary, which says what is missing when `incomplete`.
    fn summary(&mut self, incomplete: bool, message: fmt::Arguments<'_>) -> Result<(), Failure> {
        if incomplete {
            self.missing(message)
        } else {
            note(message)
        }
    }

    /// Says that a table of the file was read in part, or not at all.
    fn table(
        &mut self,
        name: &str,
        state: TableState,
        issues: &[(TableIssue, u64)],
    ) -> Result<(), Failure> {
        if !matches!(state, TableState::Partial | TableState::Invalid) {
            return Ok(());
        }
        self.missing(format_args!("bpl-xref: {name}: {}", state.as_str()))?;
        for (issue, count) in issues {
            note(format_args!(
                "bpl-xref: {name} {} ({count})",
                issue.as_str()
            ))?;
        }
        Ok(())
    }

    fn tables(&mut self, tables: &FileTables) -> Result<(), Failure> {
        for (name, table) in [
            ("exports", &tables.exports),
            ("imports", &tables.imports),
            ("relocations", &tables.relocations),
        ] {
            self.table(name, table.state, &table.issues)?;
        }
        Ok(())
    }

    fn refused(mut self, message: fmt::Arguments<'_>) -> Self {
        self.refusal = Some(message.to_string());
        self
    }
}

/// Ends a command that opened `path`. The status is decided here and nowhere
/// else, by the first case that holds. The reader of a stream left, the file
/// was not analysed or a stream did not take what the run had to say, a quota
/// ended the command or the answer is incomplete, there is no answer.
fn end(result: Result<Answer, Failure>, path: &Path) -> ExitCode {
    let told = result.and_then(|answer| {
        if let Some(refusal) = &answer.refusal {
            note(format_args!("{refusal}"))?;
        }
        Ok(answer)
    });
    match told {
        Err(failure) => failure.exit(path),
        Ok(answer) if answer.incomplete => ExitCode::from(2),
        Ok(answer) if answer.refusal.is_some() => ExitCode::from(1),
        Ok(_) => ExitCode::SUCCESS,
    }
}

/// `text` from outside the program, a path or an argument, made safe for a
/// terminal. Controls and format characters become escapes such as `\u{1b}`
/// and bytes that are not UTF-8 become `\xff`, a lone surrogate of Windows
/// included. The rest stays as it is.
fn shown(text: &OsStr) -> String {
    let mut out = String::new();
    for chunk in text.as_encoded_bytes().utf8_chunks() {
        for c in chunk.valid().chars() {
            if hidden(c) {
                out.extend(c.escape_default());
            } else {
                out.push(c);
            }
        }
        for byte in chunk.invalid() {
            out.push_str(&format!("\\x{byte:02x}"));
        }
    }
    out
}

/// The controls, format characters and line separators of Unicode, which
/// move the cursor, break or reorder a line, or show nothing.
fn hidden(c: char) -> bool {
    c.is_control()
        || matches!(
            c,
            '\u{ad}'
                | '\u{600}'..='\u{605}'
                | '\u{61c}'
                | '\u{6dd}'
                | '\u{70f}'
                | '\u{890}'..='\u{891}'
                | '\u{8e2}'
                | '\u{180e}'
                | '\u{200b}'..='\u{200f}'
                | '\u{2028}'..='\u{202e}'
                | '\u{2060}'..='\u{2064}'
                | '\u{2066}'..='\u{206f}'
                | '\u{feff}'
                | '\u{fff9}'..='\u{fffb}'
                | '\u{110bd}'
                | '\u{110cd}'
                | '\u{13430}'..='\u{1343f}'
                | '\u{1bca0}'..='\u{1bca3}'
                | '\u{1d173}'..='\u{1d17a}'
                | '\u{e0001}'
                | '\u{e0020}'..='\u{e007f}'
        )
}

/// The arguments of an error message, one space apart.
fn listed(args: &[OsString]) -> String {
    args.iter()
        .map(|arg| shown(arg))
        .collect::<Vec<_>>()
        .join(" ")
}

const HELP: &str = "\
usage: bpl-xref COMMAND ...

Cross-references for 32-bit PE files (BPL, DLL or EXE), tuned for Delphi.

commands:
  str        find the code that references a string literal
  calls      find the calls, jumps and pointers that lead to an address
  flags      print rizin flags for import thunks and string literals
  strings    print every literal and resourcestring, sorted for diff
  dfm        list form resources or print them as text or JSON
  vmt        list classes or print their published methods and fields
  vcall      list the methods a virtual or interface call can reach
  enum       print the names of an enumerated type from its RTTI
  case       print the value -> target map of a case jump
  fingerprint
             hash a function so that two builds can be compared
";

const FINGERPRINT_USAGE: &str = "usage: bpl-xref fingerprint [-h] [--depth N] file addr [addr ...]";

const FINGERPRINT_HELP: &str = "\
usage: bpl-xref fingerprint [-h] [--depth N] file addr [addr ...]

Print a SHA-256 of each function that doesn't depend on where the file was
built: addresses inside the function become distances from its start, and
addresses outside become the export, import or string literal they point at.
The same function in two builds gives the same hash unless its code changed.
With --depth N, functions it calls that have no name, such as nested
procedures, and the byte tables it reads count too, down to N levels.

The hash is version 2 (v2:), over the instructions of the function's flow.
A function whose flow is not exact, or whose work the budget refused, gets
`partial:` and the reason instead of a hash.

positional arguments:
  file
  addr        hex address or exact export name

options:
  -h, --help  show this help message and exit
  --depth N   also hash unnamed callees and byte tables, down to N levels
              (default 0)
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

const DFM_HELP: &str = "\
usage: bpl-xref dfm [-h] [--all] [--events] [--json] [--no-geometry] file [form ...]

Read binary form resources (RCDATA that starts with TPF0).

positional arguments:
  file           PE image to read
  form           resource, class or object name (any case)

options:
  -h, --help     show this help message and exit
  --all          print every form as text
  --events       print event handlers and their exported or published methods
  --json         print forms as JSON
  --no-geometry  leave out position and size properties
";

const STR_HELP: &str = "\
usage: bpl-xref str [-h] file string [string ...]

Print each match, where the text is, and the references to it.

positional arguments:
  file        PE image to read
  string      text or fragment to find

options:
  -h, --help  show this help message and exit
";

const CALLS_HELP: &str = "\
usage: bpl-xref calls [-h] file addr [addr ...]

List direct calls and jumps, conditional and short ones included, and
relocated pointers (method tables, event handlers) that lead to each address.
Use it for nested procedures and other functions without exports. The jumps
come from a scan of the bytes. A call or jump is kept where a complete flow of
its function starts an instruction, marked ? when nothing confirms that, and
left out only when it is proven to lie inside another instruction. A pointer
in code is marked ? when no complete flow confirms an instruction that reads
it. A summary of the sites and their owners goes to stderr.

positional arguments:
  file
  addr        hex address or exact export name

options:
  -h, --help  show this help message and exit
";

const FLAGS_HELP: &str = "\
usage: bpl-xref flags [-h] file [start end]

Print rizin flags for import thunks and string literals.

positional arguments:
  file        PE image to read
  start       start of the code range (hex)
  end         end of the code range (hex, exclusive)

options:
  -h, --help  show this help message and exit
";

const VMT_HELP: &str = "\
usage: bpl-xref vmt [-h] [--names] file [class ...]

List classes or print their published methods and fields.

positional arguments:
  file        PE image to read
  class       class name (any case)

options:
  -h, --help  show this help message and exit
  --names     print 'address Class.Method' for every published method
";

const ENUM_HELP: &str = "\
usage: bpl-xref enum [-h] file type [type ...]

Print the names of an enumerated type from its RTTI.

positional arguments:
  file        PE image to read
  type        type name, such as TFieldType (any case)

options:
  -h, --help  show this help message and exit
";

const CASE_HELP: &str = "\
usage: bpl-xref case [-h] [--without NAME] file addr [addr ...]

For each `jmp dword [reg*4 + table]`, read the `cmp reg, n` and `ja` before it
and print which values reach each target, grouped. A two-level case, which
loads the table index from a byte table first (`mov al, byte [eax + bytes]`),
is read through both tables. Arithmetic on the selector right before the cmp
is shown, since the values are those after it.

A map that the flow of a function gives has every value that its paths bring to
the jump. That the program brings no other one is assumed under the names of the
line `for the program this assumes`, which `vcall` has too. `known-addresses` is
that code gets between the tests and the jump only by a near direct branch or a
relocated address. `indexed-owners` is that no code outside of the examined
functions runs into it. What the image shows is searched for first.

positional arguments:
  file            PE image to read
  addr            hex address of the jmp instruction

options:
  -h, --help      show this help message and exit
  --without NAME  do not assume NAME, one of known-addresses, indexed-owners or
                  all. A map bounded by every path is then refused, and another
                  one has a line of evidence
";

const VCALL_USAGE: &str =
    "usage: bpl-xref vcall [-h] [--with FILE] [--without NAME] [--json] file addr [addr ...]";

const VCALL_HELP: &str = "\
usage: bpl-xref vcall [-h] [--with FILE] [--without NAME] [--json] file addr [addr ...]

For each `call dword [reg + offset]`, say what the register holds and list the
methods that the tables of the files have at that offset. The class of the
object comes from what the function declares, from its callers, from a
constructor or from a published field, and the answer says from which. Without
one, the table may be of any class or interface.

Each answer has one level of evidence. `conditional` proves the class of the
object and names the targets, under what it assumes. No answer is `proven`,
since every one of those assumes `known-addresses` at least, that nothing which
the files do not show enters the function or changes what it does. The call goes
to one of them for sure only when `open` is empty, that is, when the line of the
targets does not say that more may exist. `candidate` lists what the call may
reach, without a proof that it reaches any of it. `unknown` has no table to look
at, or one of a known class without the slot, and `incomplete` ran out of a
quota. Every answer is about each execution that goes through the call, read
from the start of the function that it names. When another function may have the
call too, the answer says why.

When the code denies what an answer would assume, the answer says which names
cannot all hold (`contradicted` for one, `cannot both hold` for two) and the
address that shows it, and states nothing. `--without` does not change that.

Inside a class constructor every answer that says something of the register
assumes `constructor-frame`, that the exception frame unlinked at the end is the
one that a routine of the RTL linked at the start, so every handler of the
constructor is one that its code shows. A call in one that does not have both,
in the form that the compilers give them, is `unknown`.

The tables and the code are read as the files have them, so a program that
writes over its own is not followed.

The text has one line for each address, with its method, and names the first
three classes that have it, each at the address of its VMT. The JSON has every
class.

positional arguments:
  file            PE image with the calls
  addr            hex address of the call instruction

options:
  -h, --help      show this help message and exit
  --with FILE     another package or EXE whose classes count (repeat for each)
  --without NAME  refuse an assumption (repeat for each, or `all`)
  --json          print the answers as JSON

One quota serves all the sites and what is written of them, and those that look
cheaper are answered first. What only narrows an answer is read after the last
one, and then the ways into the function past its start, which can take the
targets of an answer away or make it assume `indexed-owners`. When the quota
runs out, the sites left are `incomplete`, or say that not all of that was read,
and the status is 2. Ask for those again in
more runs, with fewer sites in each. A large file may need it with 100 sites or
less.
";

const CASE_USAGE: &str = "usage: bpl-xref case [-h] [--without NAME] file addr [addr ...]";

/// The arguments of a command whose only option is help, `None` when help is
/// asked. The first `--` ends the options.
fn positionals(args: Vec<OsString>) -> Option<Vec<OsString>> {
    let mut positional = Vec::new();
    let mut literal = false;
    for arg in args {
        if !literal && arg == OsStr::new("--") {
            literal = true;
        } else if !literal && (arg == OsStr::new("-h") || arg == OsStr::new("--help")) {
            return None;
        } else {
            positional.push(arg);
        }
    }
    Some(positional)
}

fn strings(args: Vec<OsString>) -> ExitCode {
    let Some(mut args) = positionals(args) else {
        return help(STRINGS_HELP);
    };
    let path = match args.len() {
        0 => {
            return finish(
                2,
                format_args!(
                    "usage: bpl-xref strings [-h] file\nbpl-xref: error: the following arguments are required: file"
                ),
            );
        }
        1 => PathBuf::from(args.remove(0)),
        _ => {
            return finish(
                2,
                format_args!(
                    "usage: bpl-xref strings [-h] file\nbpl-xref: error: unrecognized arguments: {}",
                    listed(&args[1..])
                ),
            );
        }
    };
    end(run_strings(&path), &path)
}

fn str(mut args: Vec<OsString>) -> ExitCode {
    let mut positional = Vec::new();
    let mut literal = false;
    for arg in args.drain(..) {
        if !literal && arg == OsStr::new("--") {
            literal = true;
        } else if !literal && (arg == OsStr::new("-h") || arg == OsStr::new("--help")) {
            return help(STR_HELP);
        } else if !literal && arg.to_string_lossy().starts_with('-') {
            return finish(
                2,
                format_args!(
                    "usage: bpl-xref str [-h] file string [string ...]\nbpl-xref: error: unrecognized arguments: {}",
                    shown(&arg)
                ),
            );
        } else {
            positional.push(arg);
        }
    }
    if positional.len() < 2 {
        return finish(
            2,
            format_args!(
                "usage: bpl-xref str [-h] file string [string ...]\nbpl-xref: error: the following arguments are required: file, string"
            ),
        );
    }
    let path = PathBuf::from(positional.remove(0));
    let mut needles = Vec::new();
    for needle in positional {
        let Some(needle) = needle.to_str() else {
            return finish(
                2,
                format_args!("bpl-xref: error: string is not valid UTF-8"),
            );
        };
        needles.push(needle.to_owned());
    }
    end(run_str(&path, &needles), &path)
}

const CALLS_USAGE: &str = "usage: bpl-xref calls [-h] file addr [addr ...]";

/// Whether argparse reads `arg` as an option of `calls`, which has none
/// besides `-h`. A dash followed by a digit or by `.` and a digit reads as a
/// negative number, and an argument with a space as a positional one.
fn calls_option(arg: &str) -> bool {
    let rest = arg.strip_prefix('-').unwrap_or("");
    let number = rest.starts_with(|c: char| c.is_ascii_digit())
        || rest
            .strip_prefix('.')
            .is_some_and(|rest| rest.starts_with(|c: char| c.is_ascii_digit()));
    arg.len() > 1 && arg.starts_with('-') && !number && !arg.contains(' ')
}

fn calls(args: Vec<OsString>) -> ExitCode {
    let mut positional = Vec::new();
    let mut unrecognized = Vec::new();
    let mut literal = false;
    for arg in args {
        if literal {
            positional.push(arg);
            continue;
        }
        match arg.to_str() {
            Some("--") => literal = true,
            // argparse takes an unambiguous prefix of a long option.
            Some("-h" | "--help" | "--hel" | "--he" | "--h") => {
                return help(CALLS_HELP);
            }
            Some(text) if calls_option(text) => unrecognized.push(shown(&arg)),
            _ => positional.push(arg),
        }
    }
    let missing = match positional.len() {
        0 => Some("file, addr"),
        1 => Some("addr"),
        _ => None,
    };
    if let Some(missing) = missing {
        return finish(
            2,
            format_args!(
                "{CALLS_USAGE}\nbpl-xref calls: error: the following arguments are required: {missing}"
            ),
        );
    }
    // argparse reports them from the main parser, after the required ones.
    if !unrecognized.is_empty() {
        return finish(
            2,
            format_args!(
                "usage: bpl-xref [-h] command ...\nbpl-xref: error: unrecognized arguments: {}",
                unrecognized.join(" ")
            ),
        );
    }
    let path = PathBuf::from(positional.remove(0));
    let mut targets = Vec::new();
    for target in positional {
        let Some(target) = target.to_str() else {
            return finish(2, format_args!("bpl-xref: error: addr is not valid UTF-8"));
        };
        targets.push(target.to_owned());
    }
    end(run_calls(&path, &targets), &path)
}

fn flags(args: Vec<OsString>) -> ExitCode {
    let Some(mut args) = positionals(args) else {
        return help(FLAGS_HELP);
    };
    if args.len() > 3 {
        return finish(
            2,
            format_args!(
                "usage: bpl-xref flags [-h] file [start end]\nbpl-xref: error: unrecognized arguments: {}",
                listed(&args[3..])
            ),
        );
    }
    if args.is_empty() {
        return finish(
            2,
            format_args!(
                "usage: bpl-xref flags [-h] file [start end]\nbpl-xref: error: the following arguments are required: file"
            ),
        );
    }
    let path = PathBuf::from(args.remove(0));
    let range = match args.len() {
        0 => None,
        1 => {
            return finish(
                2,
                format_args!(
                    "usage: bpl-xref flags [-h] file [start end]\nbpl-xref: error: flags needs both START and END, or neither"
                ),
            );
        }
        _ => {
            let Some(start) = args[0].to_str() else {
                return finish(
                    2,
                    format_args!("bpl-xref: error: flags: START and END must be hex addresses"),
                );
            };
            let Some(end) = args[1].to_str() else {
                return finish(
                    2,
                    format_args!("bpl-xref: error: flags: START and END must be hex addresses"),
                );
            };
            let Some(start) = parse_hex(start) else {
                return finish(
                    2,
                    format_args!("bpl-xref: error: flags: START and END must be hex addresses"),
                );
            };
            let Some(end) = parse_hex(end) else {
                return finish(
                    2,
                    format_args!("bpl-xref: error: flags: START and END must be hex addresses"),
                );
            };
            if end <= start {
                return finish(
                    2,
                    format_args!("bpl-xref: error: flags: END must be greater than START"),
                );
            }
            Some((start, end))
        }
    };
    end(run_flags(&path, range), &path)
}

fn dfm(mut args: Vec<OsString>) -> ExitCode {
    let mut options = DfmOptions {
        forms: Vec::new(),
        all: false,
        events: false,
        json: false,
        no_geometry: false,
    };
    let mut positional = Vec::new();
    let mut literal = false;
    for arg in args.drain(..) {
        if !literal && arg == OsStr::new("--") {
            literal = true;
            continue;
        }
        if !literal {
            match arg.to_str() {
                Some("-h") | Some("--help") => {
                    return help(DFM_HELP);
                }
                Some("--all") => {
                    options.all = true;
                    continue;
                }
                Some("--events") => {
                    options.events = true;
                    continue;
                }
                Some("--json") => {
                    options.json = true;
                    continue;
                }
                Some("--no-geometry") => {
                    options.no_geometry = true;
                    continue;
                }
                Some(value) if value.starts_with('-') => {
                    return finish(
                        2,
                        format_args!(
                            "usage: bpl-xref dfm [-h] [--all] [--events] [--json] [--no-geometry] file [form ...]\nbpl-xref: error: unrecognized arguments: {}",
                            shown(&arg)
                        ),
                    );
                }
                _ => {}
            }
        }
        positional.push(arg);
    }
    if positional.is_empty() {
        return finish(
            2,
            format_args!(
                "usage: bpl-xref dfm [-h] [--all] [--events] [--json] [--no-geometry] file [form ...]\nbpl-xref: error: the following arguments are required: file"
            ),
        );
    }
    let path = PathBuf::from(positional.remove(0));
    for form in positional {
        let Some(form) = form.to_str() else {
            return finish(
                2,
                format_args!("bpl-xref: error: form name is not valid UTF-8"),
            );
        };
        options.forms.push(form.to_owned());
    }
    end(run_dfm(&path, &options), &path)
}

fn vmt(mut args: Vec<OsString>) -> ExitCode {
    let mut names = false;
    let mut positional = Vec::new();
    let mut literal = false;
    for arg in args.drain(..) {
        if !literal && arg == OsStr::new("--") {
            literal = true;
            continue;
        }
        if !literal && (arg == OsStr::new("-h") || arg == OsStr::new("--help")) {
            return help(VMT_HELP);
        }
        if !literal && arg == OsStr::new("--names") {
            names = true;
            continue;
        }
        if !literal
            && arg
                .to_str()
                .is_some_and(|value| value.starts_with('-') && value != "-")
        {
            return finish(
                2,
                format_args!(
                    "usage: bpl-xref vmt [-h] [--names] file [class ...]\nbpl-xref: error: unrecognized arguments: {}",
                    shown(&arg)
                ),
            );
        }
        positional.push(arg);
    }
    if positional.is_empty() {
        return finish(
            2,
            format_args!(
                "usage: bpl-xref vmt [-h] [--names] file [class ...]\nbpl-xref: error: the following arguments are required: file"
            ),
        );
    }
    let path = PathBuf::from(positional.remove(0));
    let mut classes = Vec::new();
    for class in positional {
        let Some(class) = class.to_str() else {
            return finish(
                2,
                format_args!("bpl-xref: error: class name is not valid UTF-8"),
            );
        };
        classes.push(class.to_owned());
    }
    let options = VmtOptions { classes, names };
    end(run_vmt(&path, &options), &path)
}

fn enumerated(mut args: Vec<OsString>) -> ExitCode {
    let mut positional = Vec::new();
    let mut literal = false;
    for arg in args.drain(..) {
        if !literal && arg == OsStr::new("--") {
            literal = true;
            continue;
        }
        if !literal && (arg == OsStr::new("-h") || arg == OsStr::new("--help")) {
            return help(ENUM_HELP);
        }
        if !literal
            && arg
                .to_str()
                .is_some_and(|value| value.starts_with('-') && value != "-")
        {
            return finish(
                2,
                format_args!(
                    "usage: bpl-xref enum [-h] file type [type ...]\nbpl-xref: error: unrecognized arguments: {}",
                    shown(&arg)
                ),
            );
        }
        positional.push(arg);
    }
    if positional.len() < 2 {
        return finish(
            2,
            format_args!(
                "usage: bpl-xref enum [-h] file type [type ...]\nbpl-xref: error: the following arguments are required: file, type"
            ),
        );
    }
    let path = PathBuf::from(positional.remove(0));
    let mut types = Vec::new();
    for name in positional {
        let Some(name) = name.to_str() else {
            return finish(
                2,
                format_args!("bpl-xref: error: type name is not valid UTF-8"),
            );
        };
        types.push(name.to_owned());
    }
    end(run_enum(&path, &types), &path)
}

fn fingerprint(args: Vec<OsString>) -> ExitCode {
    let usage = |message: &str| {
        finish(
            2,
            format_args!("{FINGERPRINT_USAGE}\nbpl-xref fingerprint: error: {message}"),
        )
    };
    let mut positional = Vec::new();
    let mut depth: Option<OsString> = None;
    let mut literal = false;
    let mut args = args.into_iter();
    while let Some(arg) = args.next() {
        let text = arg.to_string_lossy();
        if literal || !text.starts_with('-') || text == "-" {
            positional.push(arg);
        } else if text == "--" {
            literal = true;
        } else if text == "-h" || text == "--help" {
            return help(FINGERPRINT_HELP);
        } else if text == "--depth" {
            // `--` ends the options, so it is not the value of one.
            match args.next().filter(|value| value.as_os_str() != "--") {
                Some(value) => depth = Some(value),
                None => return usage("argument --depth: expected one argument"),
            }
        } else if let Some(value) = text.strip_prefix("--depth=") {
            depth = Some(value.into());
        } else {
            return finish(
                2,
                format_args!(
                    "usage: bpl-xref [-h] command ...\nbpl-xref: error: unrecognized arguments: {}",
                    shown(&arg)
                ),
            );
        }
    }
    let depth = match depth {
        None => 0,
        Some(value) => match parse_depth(&value.to_string_lossy()) {
            Some(depth) => depth,
            None if value
                .to_string_lossy()
                .trim()
                .strip_prefix('-')
                .and_then(parse_depth)
                .is_some() =>
            {
                return usage("argument --depth: N must be 0 or more");
            }
            None => {
                let value = shown(&value);
                return usage(&format!("argument --depth: invalid int value: '{value}'"));
            }
        },
    };
    match positional.len() {
        0 => return usage("the following arguments are required: file, addr"),
        1 => return usage("the following arguments are required: addr"),
        _ => {}
    }
    let path = PathBuf::from(positional.remove(0));
    let mut functions = Vec::new();
    for function in positional {
        let Some(function) = function.to_str() else {
            return usage("addr is not valid UTF-8");
        };
        functions.push(function.to_owned());
    }
    end(run_fingerprint(&path, &functions, depth), &path)
}

/// The names that `--without` takes.
fn assumption_names() -> String {
    let names: Vec<_> = Assumptions::ALL.names().chain(["all"]).collect();
    names.join(", ")
}

fn vcall(args: Vec<OsString>) -> ExitCode {
    let usage = |message: fmt::Arguments<'_>| {
        finish(2, format_args!("{VCALL_USAGE}\nbpl-xref: error: {message}"))
    };
    let mut options = VcallOptions::default();
    let mut with_files = Vec::new();
    let mut positional = Vec::new();
    let mut literal = false;
    let mut args = args.into_iter();
    while let Some(arg) = args.next() {
        let text = arg.to_str().unwrap_or_default();
        if literal || !text.starts_with('-') || text == "-" || parse_site(text).is_some() {
            positional.push(arg);
            continue;
        }
        let (option, attached) = match text.split_once('=') {
            Some((option, value)) => (option, Some(OsString::from(value))),
            None => (text, None),
        };
        match (option, attached.is_some()) {
            ("--", false) => literal = true,
            ("-h" | "--help", false) => return help(VCALL_HELP),
            ("--json", false) => options.json = true,
            ("--with" | "--without", _) => {
                let Some(value) = attached.or_else(|| args.next()) else {
                    return usage(format_args!("argument {option}: expected one argument"));
                };
                if option == "--with" {
                    with_files.push(PathBuf::from(value));
                    continue;
                }
                let refused = match value.to_str() {
                    Some("all") => Some(Assumptions::ALL),
                    Some(name) => Assumptions::named(name),
                    None => None,
                };
                let Some(refused) = refused else {
                    return usage(format_args!(
                        "argument --without: no assumption '{}' (choose from {})",
                        shown(&value),
                        assumption_names()
                    ));
                };
                options.accepted = options.accepted.without(refused);
            }
            _ => return usage(format_args!("unrecognized arguments: {}", shown(&arg))),
        }
    }
    if positional.len() < 2 {
        return usage(format_args!(
            "the following arguments are required: file, addr"
        ));
    }
    let path = PathBuf::from(positional.remove(0));
    match run_vcall_command(&path, &with_files, &positional, &options) {
        Ok(answer) => end(Ok(answer), &path),
        Err((path, failure)) => end(Err(failure), path),
    }
}

fn case(args: Vec<OsString>) -> ExitCode {
    let mut positional = Vec::new();
    let mut literal = false;
    let mut options = CaseOptions::default();
    let mut args = args.into_iter();
    while let Some(arg) = args.next() {
        let text = arg.to_str().unwrap_or_default();
        if !literal && (text == "--without" || text.starts_with("--without=")) {
            let attached = text.strip_prefix("--without=").map(OsString::from);
            let Some(value) = attached.or_else(|| args.next()) else {
                return finish(
                    2,
                    format_args!(
                        "{CASE_USAGE}\nbpl-xref: error: argument --without: expected one argument"
                    ),
                );
            };
            let named = SUPPOSED
                .iter()
                .find(|one| value.to_str() == Some(one.as_str()));
            let refused = match named {
                Some(one) => ProgramSet::of(one),
                None if value.to_str() == Some("all") => SUPPOSED,
                None => {
                    let names: Vec<_> = SUPPOSED.iter().map(|one| one.as_str()).collect();
                    return finish(
                        2,
                        format_args!(
                            "{CASE_USAGE}\nbpl-xref: error: argument --without: no assumption '{}' (choose from {}, all)",
                            shown(&value),
                            names.join(", ")
                        ),
                    );
                }
            };
            options.accepted = options.accepted.without(refused);
            continue;
        }
        if !literal && arg == OsStr::new("--") {
            literal = true;
            continue;
        }
        if !literal && (arg == OsStr::new("-h") || arg == OsStr::new("--help")) {
            return help(CASE_HELP);
        }
        // As argparse, which takes an argument that looks like a negative
        // number (`-` and a digit, or `-.` and a digit) as a positional.
        if !literal
            && arg.to_str().is_some_and(|value| {
                let rest = value.strip_prefix('-');
                rest.is_some_and(|rest| {
                    let number = rest.strip_prefix('.').unwrap_or(rest);
                    !rest.is_empty() && !number.starts_with(|c: char| c.is_ascii_digit())
                })
            })
        {
            return finish(
                2,
                format_args!(
                    "{CASE_USAGE}\nbpl-xref: error: unrecognized arguments: {}",
                    shown(&arg)
                ),
            );
        }
        positional.push(arg);
    }
    if positional.len() < 2 {
        return finish(
            2,
            format_args!(
                "{CASE_USAGE}\nbpl-xref: error: the following arguments are required: file, addr"
            ),
        );
    }
    let path = PathBuf::from(positional.remove(0));
    let mut sites = Vec::new();
    for site in positional {
        // A hexadecimal address is always an address, as in the reference,
        // even where an export has the same name.
        let parsed = site
            .to_str()
            .and_then(|text| Some((text, parse_site(text)?)));
        let Some((text, va)) = parsed else {
            return finish(
                2,
                format_args!(
                    "{CASE_USAGE}\nbpl-xref: error: argument addr: invalid hex address: '{}'",
                    shown(&site)
                ),
            );
        };
        sites.push((text.to_owned(), bpl_xref::Va(va)));
    }
    end(run_case_command(&path, &sites, options), &path)
}

/// A depth as Python's `int` reads it, without a sign or with `+`. A
/// negative depth has no meaning and is a usage error. A depth above
/// `u32::MAX` reads as `u32::MAX`, with the same fingerprints, since a chain
/// of distinct functions never gets that long in one image.
fn parse_depth(text: &str) -> Option<u32> {
    let text = text.trim();
    let digits = text.strip_prefix('+').unwrap_or(text);
    let valid = !digits.is_empty()
        && !digits.starts_with('_')
        && !digits.ends_with('_')
        && !digits.contains("__")
        && digits.chars().all(|c| c.is_ascii_digit() || c == '_');
    // Only an overflow fails once the digits are checked.
    valid.then(|| digits.replace('_', "").parse().unwrap_or(u32::MAX))
}

fn run_fingerprint(path: &Path, functions: &[String], depth: u32) -> Result<Answer, Failure> {
    let mut file = None;
    let mut budget = Budget::default();
    let image = open_image(path, &mut budget, &mut file, 256 << 20, 512 << 20, false)?;
    let result = write_output(|out| fingerprint::run(out, &image, functions, depth, &mut budget))
        .map_err(Failure::Output)?;
    let mut answer = Answer::about([(path, &image)])?;
    match result {
        Ok(report) => {
            fingerprint_warnings(&mut answer, &report)?;
            Ok(answer)
        }
        Err(err) => {
            let message = err.to_string();
            let report = match err {
                fingerprint::CommandError::Unknown { report, .. } => report,
                fingerprint::CommandError::Analysis(err) => return Err(err.into()),
                fingerprint::CommandError::Io(err) => return Err(Failure::Output(err)),
            };
            fingerprint_warnings(&mut answer, &report)?;
            Ok(answer.refused(format_args!("bpl-xref: {message}")))
        }
    }
}

fn fingerprint_warnings(answer: &mut Answer, report: &fingerprint::Report) -> Result<(), Failure> {
    answer.tables(&report.tables)?;
    if let Some((va, partial)) = report.first {
        answer.missing(format_args!(
            "bpl-xref: fingerprint: {} of {} functions without a digest because of a quota or a limit (first 0x{:08x}, {partial})",
            report.not_analyzed, report.functions, va.0
        ))?;
    }
    Ok(())
}

fn run_case_command(
    path: &Path,
    sites: &[(String, bpl_xref::Va)],
    options: CaseOptions,
) -> Result<Answer, Failure> {
    let mut file = None;
    let mut budget = Budget::default();
    let image = open_image(path, &mut budget, &mut file, 256 << 20, 512 << 20, false)?;
    let mut analysis = Analysis::new(&image, &mut budget);
    let report = write_output(|out| run_case_with(out, &mut analysis, sites, options))
        .map_err(Failure::Output)??;
    let mut answer = Answer::about([(path, &image)])?;
    answer.tables(&analysis.tables_read())?;
    if let Some((site, cause)) = report.cut_short_at {
        answer.missing(format_args!(
            "bpl-xref: case: {} of {} sites whose flow or table a limit cut short (limit {}, first at site 0x{:08x})",
            report.cut_short,
            report.distinct,
            exhaustion_text(cause),
            site.0
        ))?;
    }
    if let Some((site, cause)) = report.stopped_at.filter(|_| report.not_analyzed > 0) {
        answer.missing(format_args!(
            "bpl-xref: case: {} of {} sites not analyzed ({}, stopped at site 0x{:08x})",
            report.not_analyzed,
            report.distinct,
            exhaustion_kind_text(cause),
            site.0
        ))?;
    }
    if let Some(cause) = report.unchecked_cause {
        answer.missing(format_args!(
            "bpl-xref: case: {} of {} sites not checked ({})",
            report.unchecked,
            report.distinct,
            exhaustion_kind_text(cause)
        ))?;
    }
    if let Some(cause) = report.unsearched_cause {
        answer.missing(format_args!(
            "bpl-xref: case: {} of {} sites whose other ways in were not searched for ({})",
            report.unsearched,
            report.distinct,
            exhaustion_kind_text(cause)
        ))?;
    }
    Ok(answer)
}

/// Runs `vcall` with the images of `path` and of `with_files` under one budget.
/// A failure comes with the file that it is about.
fn run_vcall_command<'p>(
    path: &'p Path,
    with_files: &'p [PathBuf],
    sites: &[OsString],
    options: &VcallOptions,
) -> Result<Answer, (&'p Path, Failure)> {
    let paths = || std::iter::once(path).chain(with_files.iter().map(PathBuf::as_path));
    fn about<'p, E: Into<Failure>>(path: &'p Path) -> impl Fn(E) -> (&'p Path, Failure) {
        move |error| (path, error.into())
    }
    let mut sizes = Vec::new();
    for path in paths() {
        let found = std::fs::metadata(path)
            .map_err(Error::from)
            .map_err(about(path))?;
        sizes.push(found.len());
    }
    let mut limits = Limits::for_inputs(sizes).map_err(about(path))?;
    limits.memory_bytes = limits.memory_bytes.max(256 << 20);
    limits.work = limits.work.max(512 << 20);
    let mut budget = Budget::new(outside::limits(limits));
    let mut files = Vec::new();
    for path in paths() {
        let bytes = ImageBytes::open(path, &mut budget).map_err(about(path))?;
        files.push((path, bytes));
    }
    let mut images = Vec::new();
    for (path, bytes) in &files {
        let image = PeView::parse(bytes.as_slice(), &mut budget).map_err(about(path))?;
        if image.kind() != PeKind::Pe32 {
            return Err((path, wide_image()));
        }
        budget
            .work(image.sections().len() as u64)
            .map_err(about(path))?;
        images.push(image);
    }
    let views: Vec<_> = images.iter().collect();
    let mut addresses = Vec::new();
    for site in sites {
        let Some(va) = site.to_str().and_then(parse_site) else {
            return Ok(Answer::default().refused(format_args!(
                "bpl-xref: '{}' is not a hex address",
                shown(site)
            )));
        };
        addresses.push(bpl_xref::Va(va));
    }
    let report = write_output(|out| run_vcall(out, &views, &addresses, options, &mut budget))
        .map_err(|err| (path, Failure::Output(err)))?
        .map_err(about(path))?;
    let files: Vec<_> = paths().zip(&images).collect();
    vcall_answer(&files, &report).map_err(|failure| (path, failure))
}

fn vcall_answer(files: &[(&Path, &PeView<'_>)], report: &VcallReport) -> Result<Answer, Failure> {
    let mut answer = Answer::about(files.iter().copied())?;
    for one in &report.mismatches {
        let name = |at: usize| shown(files[at].0.as_os_str());
        let (module, importer) = (name(one.module), name(one.importer));
        let unused = match one.kept {
            Some(kept) if kept == one.module => format!("{importer} was not used"),
            Some(_) => format!("{module} was not used"),
            None => "neither was used".to_owned(),
        };
        answer.missing(format_args!(
            "bpl-xref: vcall: {module} does not export {} of the symbols that {importer} imports \
             from it, the first one {}, so they cannot be loaded together and {unused}",
            one.lacking, one.first
        ))?;
    }
    answer.tables(&report.tables)?;
    if let Some(text) = unanswered(report) {
        answer.missing(format_args!("bpl-xref: vcall: {text}"))?;
    }
    let what = "not settled by a flow that a limit cut short";
    if let Some(text) = told(report, &report.limited, what, "limit") {
        answer.missing(format_args!("bpl-xref: vcall: {text}"))?;
    }
    Ok(answer)
}

/// What the quotas of a run left without an answer, or with one that more work
/// could have narrowed or taken away.
fn unanswered(report: &VcallReport) -> Option<String> {
    let cuts = [
        told(report, &report.incomplete, "without an answer", "quota"),
        told(
            report,
            &report.unread,
            "answered without all that could narrow them",
            "quota",
        ),
        told(
            report,
            &report.unentered,
            "answered without all that may enter their functions past the start",
            "quota",
        ),
    ];
    let cuts: Vec<_> = cuts.into_iter().flatten().collect();
    let all = cuts.join(" and ");
    // A limit of one flow is the same however many sites are asked.
    let shared = [&report.incomplete, &report.unread, &report.unentered]
        .into_iter()
        .flat_map(|cut| &cut.quotas)
        .any(|(cause, _)| cause.is_shared());
    let advice = if shared {
        ". Ask for fewer sites in each run"
    } else {
        ""
    };
    (!cuts.is_empty()).then(|| format!("{all}{advice}"))
}

/// How many sites are in `cut`, which are `what`, by the `kind` of each cause.
fn told(report: &VcallReport, cut: &Cut, what: &str, kind: &str) -> Option<String> {
    let (site, _) = cut.lowest?;
    let causes = cut.quotas.iter();
    let causes: Vec<_> = causes
        .map(|&(cause, sites)| format!("{} for {sites}", exhaustion_text(cause)))
        .collect();
    Some(format!(
        "{} of {} sites {what} ({kind} {}, lowest address 0x{:08x})",
        cut.sites,
        report.distinct,
        causes.join(", "),
        site.0
    ))
}

fn run_vmt(path: &Path, options: &VmtOptions) -> Result<Answer, Failure> {
    let mut file = None;
    let mut budget = Budget::default();
    let image = open_image(path, &mut budget, &mut file, 256 << 20, 512 << 20, false)?;
    let imports = ImportTable::parse(&image, &mut budget)?;
    let result = write_output(|out| vmt_command(out, &image, &imports, options, &mut budget))
        .map_err(Failure::Output)?;
    let mut answer = Answer::about([(path, &image)])?;
    match result {
        Ok(report) => {
            import_warnings(&mut answer, &imports)?;
            vmt_warnings(&mut answer, &report)?;
            if report.skipped_methods > 0 {
                answer.missing(format_args!(
                    "bpl-xref: vmt names: {} published methods with no direct code target were skipped",
                    report.skipped_methods
                ))?;
            }
            Ok(answer)
        }
        Err(VmtCommandError::NoClasses(report)) => {
            import_warnings(&mut answer, &imports)?;
            vmt_warnings(&mut answer, &report)?;
            Ok(answer.refused(format_args!(
                "bpl-xref: no VMTs found with the Delphi 2 to 2007 or the Delphi 2009 layout"
            )))
        }
        Err(VmtCommandError::NoClass(report)) => {
            import_warnings(&mut answer, &imports)?;
            vmt_warnings(&mut answer, &report)?;
            Ok(answer.refused(format_args!(
                "bpl-xref: no class with that name (run without CLASS to list them)"
            )))
        }
        Err(VmtCommandError::Error(err)) => Err(err.into()),
    }
}

fn run_enum(path: &Path, types: &[String]) -> Result<Answer, Failure> {
    let mut file = None;
    let mut budget = Budget::default();
    let image = open_image(path, &mut budget, &mut file, 256 << 20, 512 << 20, false)?;
    let imports = ImportTable::parse(&image, &mut budget)?;
    let result = write_output(|out| enum_command(out, &image, &imports, types, &mut budget))
        .map_err(Failure::Output)?;
    let mut answer = Answer::about([(path, &image)])?;
    match result {
        Ok(report) => {
            import_warnings(&mut answer, &imports)?;
            enum_warnings(&mut answer, &report)?;
            Ok(answer)
        }
        Err(EnumCommandError::NoTypes(report)) => {
            import_warnings(&mut answer, &imports)?;
            enum_warnings(&mut answer, &report)?;
            Ok(answer.refused(format_args!(
                "bpl-xref: no enumerated type with that name (the name is matched whole or as the part after the class, any case)"
            )))
        }
        Err(EnumCommandError::Error(err)) => Err(err.into()),
    }
}

fn event_warnings(answer: &mut Answer, report: Option<&EventReport>) -> Result<(), Failure> {
    let Some(report) = report else {
        return Ok(());
    };
    answer.table("relocations", report.relocations, &report.relocation_issues)?;
    answer.table("exports", report.exports.state, &report.exports.issues)?;
    answer.table("imports", report.imports.state, &report.imports.issues)?;
    answer.table(
        "method tables",
        report.methods.state,
        &report.methods.issues,
    )?;
    answer.table("ancestry", report.ancestry.state, &report.ancestry.issues)?;
    class_warnings(answer, report.unread_classes)
}

fn class_warnings(answer: &mut Answer, unread: u64) -> Result<(), Failure> {
    if unread > 0 {
        answer.missing(format_args!(
            "bpl-xref: {unread} classes have names outside ASCII and were skipped"
        ))?;
    }
    Ok(())
}

fn vmt_warnings(answer: &mut Answer, report: &bpl_xref::VmtReport) -> Result<(), Failure> {
    answer.table("relocations", report.relocations, &report.relocation_issues)?;
    answer.table(
        "method tables",
        report.methods.state,
        &report.methods.issues,
    )?;
    answer.table("field tables", report.fields.state, &report.fields.issues)?;
    answer.table(
        "field class tables",
        report.field_types.state,
        &report.field_types.issues,
    )?;
    answer.table(
        "interface tables",
        report.interfaces.state,
        &report.interfaces.issues,
    )?;
    answer.table("ancestry", report.ancestry.state, &report.ancestry.issues)?;
    if report.unread_methods > 0 {
        answer.missing(format_args!(
            "bpl-xref: vmt names: {} published methods have names that are not ASCII identifiers and were skipped",
            report.unread_methods
        ))?;
    }
    class_warnings(answer, report.unread_classes)
}

fn import_warnings(answer: &mut Answer, imports: &ImportTable) -> Result<(), Failure> {
    let issues = imports.status().issues().collect::<Vec<_>>();
    answer.table("imports", imports.status().state(), &issues)
}

fn enum_warnings(answer: &mut Answer, report: &bpl_xref::EnumReport) -> Result<(), Failure> {
    if report.ambiguous > 0 {
        answer.missing(format_args!(
            "bpl-xref: enum: {} structures map to more than one RVA and were skipped",
            report.ambiguous
        ))?;
    }
    if report.unmapped > 0 {
        answer.missing(format_args!(
            "bpl-xref: enum: {} structures have no single mapped region and were skipped",
            report.unmapped
        ))?;
    }
    if report.unrecovered > 0 {
        answer.missing(format_args!(
            "bpl-xref: enum: {} structures have no recoverable names or base type",
            report.unrecovered
        ))?;
    }
    if report.unread > 0 {
        answer.missing(format_args!(
            "bpl-xref: enum: {} structures have names outside ASCII and were skipped",
            report.unread
        ))?;
    }
    Ok(())
}

fn parse_hex(text: &str) -> Option<u64> {
    let text = text.trim();
    let text = text
        .strip_prefix("0x")
        .or_else(|| text.strip_prefix("0X"))
        .unwrap_or(text);
    let digits = text.replace('_', "");
    if digits.is_empty() {
        return None;
    }
    u64::from_str_radix(&digits, 16).ok()
}

fn open_image<'a>(
    path: &Path,
    budget: &mut Budget,
    file: &'a mut Option<ImageBytes>,
    min_memory: u64,
    min_work: u64,
    allow_64: bool,
) -> Result<PeView<'a>, Failure> {
    let size = std::fs::metadata(path).map_err(Error::from)?.len();
    let mut limits = Limits::for_inputs([size])?;
    limits.memory_bytes = limits.memory_bytes.max(min_memory);
    limits.work = limits.work.max(min_work);
    *budget = Budget::new(outside::limits(limits));
    let bytes = ImageBytes::open(path, budget)?;
    *file = Some(bytes);
    let image = PeView::parse(file.as_ref().unwrap().as_slice(), budget)?;
    // For the look of `Answer::about` at each section.
    budget.work(image.sections().len() as u64)?;
    if image.kind() != PeKind::Pe32 && !allow_64 {
        return Err(wide_image());
    }
    Ok(image)
}

fn run_strings(path: &Path) -> Result<Answer, Failure> {
    let mut file = None;
    let mut budget = Budget::default();
    let image = open_image(path, &mut budget, &mut file, 0, 0, false)?;
    let exports = ExportTable::parse(&image, &mut budget)?;
    let report = string_analysis(&image, &exports, &mut budget)?;
    write_output(|out| {
        for line in &report.lines {
            out.write_all(line.as_bytes())?;
            out.write_all(b"\n")?;
        }
        Ok(())
    })
    .and_then(|written| written)
    .map_err(Failure::Output)?;
    let mut answer = Answer::about([(path, &image)])?;
    answer.table("resources", report.resources, &report.resource_issues)?;
    answer.table("relocations", report.relocations, &report.relocation_issues)?;
    let export_issues = exports.status().issues().collect::<Vec<_>>();
    answer.table("exports", exports.status().state(), &export_issues)?;
    literal_warnings(&mut answer, report.long_literals, report.long_pchars)?;
    Ok(answer)
}

fn literal_warnings(answer: &mut Answer, long: u64, pchars: u64) -> Result<(), Failure> {
    if long > 0 {
        answer.missing(format_args!(
            "bpl-xref: {long} literals of more than 65536 characters were skipped"
        ))?;
    }
    if pchars > 0 {
        answer.missing(format_args!(
            "bpl-xref: {pchars} strings were skipped, each a PChar of more than 4095 characters or a PWideChar of more than 4096"
        ))?;
    }
    Ok(())
}

fn run_str(path: &Path, needles: &[String]) -> Result<Answer, Failure> {
    let mut file = None;
    let mut budget = Budget::default();
    let image = open_image(path, &mut budget, &mut file, 256 << 20, 512 << 20, false)?;
    let mut analysis = Analysis::new(&image, &mut budget);
    analysis.exports()?;
    let report =
        write_output(|out| str_command(out, &mut analysis, needles)).map_err(Failure::Output)??;
    let mut answer = Answer::about([(path, &image)])?;
    answer.table("resources", report.resources, &report.resource_issues)?;
    answer.table("relocations", report.relocations, &report.relocation_issues)?;
    answer.table("exports", report.exports, &report.export_issues)?;
    literal_warnings(&mut answer, report.long_literals, report.long_pchars)?;
    if let Some(summary) = &report.references {
        answer.summary(summary.incomplete(), format_args!("{summary}"))?;
    }
    if !report.matched {
        return Ok(answer.refused(format_args!("bpl-xref: no match")));
    }
    Ok(answer)
}

fn run_calls(path: &Path, targets: &[String]) -> Result<Answer, Failure> {
    let mut file = None;
    let mut budget = Budget::default();
    let image = open_image(path, &mut budget, &mut file, 256 << 20, 512 << 20, false)?;
    let result = write_output(|out| {
        calls_command(out, &image, targets, CallsOptions::default(), &mut budget)
    })
    .map_err(Failure::Output)?;
    let mut answer = Answer::about([(path, &image)])?;
    let report = match result {
        Ok(report) => report,
        Err(CallsError::Unknown { argument, tables }) => {
            answer.tables(&tables)?;
            return Ok(answer.refused(format_args!(
                "bpl-xref: {argument} is neither a hex address nor an export name"
            )));
        }
        Err(CallsError::Error(err)) => return Err(err.into()),
        Err(CallsError::Flow(err)) => return Err(AnalysisError::Flow(err).into()),
    };
    if let Some((state, issues)) = &report.relocations {
        answer.table("relocations", *state, issues)?;
    }
    answer.table("exports", report.exports, &report.export_issues)?;
    if report.stopped_scan == Some(bpl_xref::StoppedScan::Pointers) {
        answer.missing(format_args!(
            "bpl-xref: calls: the pointer lookup stopped, the branch scan did not"
        ))?;
    }
    let summary = &report.summary;
    answer.summary(summary.incomplete(), format_args!("{summary}"))?;
    Ok(answer)
}

fn run_dfm(path: &Path, options: &DfmOptions) -> Result<Answer, Failure> {
    let mut file = None;
    let mut budget = Budget::default();
    let image = open_image(path, &mut budget, &mut file, 512 << 20, 512 << 20, true)?;
    let result = write_output(|out| dfm_command(out, &image, options, &mut budget))
        .map_err(Failure::Output)?;
    let mut answer = Answer::about([(path, &image)])?;
    match result {
        Ok(report) => {
            dfm_warnings(&mut answer, &report)?;
            Ok(answer)
        }
        Err(DfmCommandError::NoForms(report)) => {
            dfm_warnings(&mut answer, &report)?;
            Ok(answer.refused(format_args!(
                "bpl-xref: no form resources (RCDATA starting with TPF0)"
            )))
        }
        Err(DfmCommandError::NoSelection(report)) => {
            dfm_warnings(&mut answer, &report)?;
            Ok(answer.refused(format_args!(
                "bpl-xref: no form with that resource, class or object name (run without FORM to list them)"
            )))
        }
        Err(DfmCommandError::Error(err)) => Err(err.into()),
    }
}

fn dfm_warnings(answer: &mut Answer, report: &DfmReport) -> Result<(), Failure> {
    answer.table("resources", report.resources, &report.resource_issues)?;
    event_warnings(answer, report.events.as_ref())?;
    if report.unreadable > 0 {
        answer.missing(format_args!(
            "bpl-xref: dfm: {} forms could not be read",
            report.unreadable
        ))?;
    }
    Ok(())
}

fn run_flags(path: &Path, range: Option<(u64, u64)>) -> Result<Answer, Failure> {
    let mut file = None;
    let mut budget = Budget::default();
    let image = open_image(path, &mut budget, &mut file, 256 << 20, 512 << 20, false)?;
    let result = write_output(|out| flags_command(out, &image, range, &mut budget))
        .map_err(Failure::Output)?;
    let report = match result {
        Ok(report) => report,
        Err(CommandError::Outside(address)) => {
            return Ok(Answer::about([(path, &image)])?.refused(format_args!(
                "bpl-xref: 0x{address:08x} is not inside the file"
            )));
        }
        Err(CommandError::Error(err)) => return Err(err.into()),
    };
    note(format_args!(
        "bpl-xref: {} import thunks, {} string literals",
        report.thunks, report.strings
    ))?;
    let mut answer = Answer::about([(path, &image)])?;
    answer.table("relocations", report.relocations, &report.relocation_issues)?;
    answer.table("imports", report.imports, &report.import_issues)?;
    literal_warnings(&mut answer, report.long_literals, report.long_pchars)?;
    Ok(answer)
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;
    use std::io::{self, Write};

    use bpl_xref::Va;
    use bpl_xref::cfg::CfgResource;
    use bpl_xref::locate::Exhaustion;
    use bpl_xref::vcall::{Cut, VcallReport};

    use super::{Tracked, hidden, parse_depth, reader_left, shown, unanswered, write_through};

    #[test]
    fn the_sites_without_an_answer_are_told_by_quota_and_by_their_lowest_address() {
        let work = Exhaustion::Cfg(CfgResource::ParentWork);
        let mut report = VcallReport {
            distinct: 9,
            functions: 1,
            incomplete: Cut {
                sites: 5,
                lowest: Some((Va(0x40_1000), work)),
                quotas: vec![(work, 3), (Exhaustion::Cfg(CfgResource::Redecode), 2)],
            },
            unread: Cut::default(),
            ..VcallReport::default()
        };
        let text = unanswered(&report).unwrap();
        let told = "5 of 9 sites without an answer (quota ParentWork for 3, Redecode for 2, lowest address 0x00401000).";
        assert!(text.starts_with(told), "{text}");
        report.unread = Cut {
            sites: 1,
            lowest: Some((Va(0x40_2000), work)),
            quotas: vec![(work, 1)],
        };
        let both = unanswered(&report).unwrap();
        let more = " and 1 of 9 sites answered without all that could narrow them (quota ParentWork for 1, lowest address 0x00402000). Ask for fewer";
        assert!(both.contains(more), "{both}");
        report.incomplete = Cut::default();
        let one = unanswered(&report).unwrap();
        assert!(one.starts_with("1 of 9 sites answered without"), "{one}");
        let span = Exhaustion::Cfg(CfgResource::Span);
        report.unread.quotas = vec![(span, 1)];
        let fixed = unanswered(&report).unwrap();
        assert!(fixed.contains("quota Span"), "{fixed}");
        assert!(!fixed.contains("Ask for"), "{fixed}");
        // Fewer sites do not give more instructions to a list.
        report.unread.quotas = vec![(Exhaustion::Cfg(CfgResource::Instructions), 1)];
        let one = unanswered(&report).unwrap();
        assert!(one.ends_with("0x00402000)"), "{one}");
        report.unread = Cut::default();
        assert_eq!(unanswered(&report), None);
    }

    /// Fails each call with the next error of `errors`, then takes the rest.
    struct Failing(Vec<io::ErrorKind>);

    impl Write for Failing {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            self.flush().map(|()| buf.len())
        }

        fn flush(&mut self) -> io::Result<()> {
            match self.0.pop() {
                Some(kind) => Err(kind.into()),
                None => Ok(()),
            }
        }
    }

    #[test]
    fn a_failed_write_or_flush_is_kept_and_an_interrupted_one_is_not() {
        let tracked = |kind| Tracked {
            inner: Failing(vec![kind]),
            failure: None,
        };
        let mut out = tracked(io::ErrorKind::Interrupted);
        out.write_all(b"a").unwrap();
        assert!(out.failure.is_none());
        let mut out = tracked(io::ErrorKind::StorageFull);
        assert!(out.write_all(b"a").is_err());
        assert_eq!(out.failure.unwrap().kind(), io::ErrorKind::StorageFull);
        let mut out = tracked(io::ErrorKind::BrokenPipe);
        assert!(out.flush().is_err());
        assert_eq!(out.failure.unwrap().kind(), io::ErrorKind::BrokenPipe);
    }

    /// Takes `accepts` bytes of each write and counts the writes. The first
    /// one fails when `fails` is set.
    struct Counted<'a> {
        writes: &'a Cell<usize>,
        accepts: usize,
        fails: bool,
    }

    impl Write for Counted<'_> {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            self.writes.set(self.writes.get() + 1);
            if std::mem::take(&mut self.fails) {
                return Err(io::ErrorKind::StorageFull.into());
            }
            Ok(buf.len().min(self.accepts))
        }

        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    #[test]
    fn a_failed_output_is_reported_once_and_is_not_written_again() {
        let writes = Cell::new(0);
        let counted = |accepts, fails| Counted {
            writes: &writes,
            accepts,
            fails,
        };
        // A writer that takes nothing fails no call of its own.
        let taken = write_through(counted(0, false), |out| out.write_all(b"a"));
        assert_eq!(taken.unwrap_err().kind(), io::ErrorKind::WriteZero);
        // The failure of the flush, with the answer still in the buffer.
        writes.set(0);
        let flushed = write_through(counted(9, true), |out| out.write_all(b"a"));
        assert_eq!(flushed.unwrap_err().kind(), io::ErrorKind::StorageFull);
        assert_eq!(writes.get(), 1);
        // A command that goes on after a failed write doesn't hide it.
        writes.set(0);
        let long = [0; 10_000];
        let ignored = write_through(counted(long.len(), true), |out| {
            let _ = out.write_all(&long);
        });
        assert_eq!(ignored.unwrap_err().kind(), io::ErrorKind::StorageFull);
        writes.set(0);
        let whole = write_through(counted(long.len(), false), |out| {
            out.write_all(&long).map(|()| 7)
        });
        assert_eq!(whole.unwrap().unwrap(), 7);
        assert_eq!(writes.get(), 1);
    }

    /// The first failure is the cause. A socket whose reader left gives
    /// `ConnectionReset` once and then `BrokenPipe`, and a disk that filled
    /// may give another error to the flush.
    #[test]
    fn of_two_failures_of_the_output_the_first_is_kept() {
        let kinds = [io::ErrorKind::ConnectionReset, io::ErrorKind::StorageFull];
        for [first, second] in [kinds, [kinds[1], kinds[0]]] {
            // Longer than the buffer, so the write fails and then the flush.
            // `Failing` takes its errors from the end.
            let failed = write_through(Failing(vec![second, first]), |out| {
                let _ = out.write_all(&[0; 10_000]);
            });
            assert_eq!(failed.unwrap_err().kind(), first);
        }
    }

    #[test]
    fn only_a_reader_that_left_is_a_closed_pipe() {
        assert!(reader_left(&io::ErrorKind::BrokenPipe.into()));
        assert!(reader_left(&io::ErrorKind::ConnectionReset.into()));
        assert!(!reader_left(&io::ErrorKind::StorageFull.into()));
        assert!(!reader_left(&io::ErrorKind::WriteZero.into()));
        // `ERROR_BROKEN_PIPE` and `ERROR_NO_DATA` of Windows, and `EPIPE`
        // elsewhere.
        let codes: &[i32] = if cfg!(windows) { &[109, 232] } else { &[32] };
        for &code in codes {
            assert!(reader_left(&io::Error::from_raw_os_error(code)), "{code}");
        }
        // `ERROR_DISK_FULL` of Windows, `ENOSPC` elsewhere.
        let full = if cfg!(windows) { 112 } else { 28 };
        assert!(!reader_left(&io::Error::from_raw_os_error(full)));
    }

    /// Every control, format character and line separator of Unicode 16, and
    /// no other character, is shown as an escape. The unknown command, which
    /// Rust quotes, escapes them too.
    #[test]
    fn only_the_characters_a_terminal_would_act_on_are_escaped() {
        let mut escaped = 0;
        for c in '\0'..=char::MAX {
            let text = c.to_string();
            let out = shown(text.as_ref());
            if hidden(c) {
                escaped += 1;
                assert!(out.starts_with('\\') && out.is_ascii(), "{out}");
                let quoted = format!("{:?}", std::ffi::OsStr::new(&text));
                assert!(!quoted.contains(c), "{quoted:?}");
            } else {
                assert_eq!(out, text);
            }
        }
        // 65 controls and 172 format characters and separators.
        assert_eq!(escaped, 65 + 172);
    }

    #[test]
    fn a_depth_reads_as_python_int_and_saturates() {
        for (text, depth) in [
            ("0", 0),
            ("+3", 3),
            (" 1_0 ", 10),
            ("4294967295", u32::MAX),
            ("5000000000", u32::MAX),
            ("99999999999999999999999999", u32::MAX),
        ] {
            assert_eq!(parse_depth(text), Some(depth), "{text:?}");
        }
        for text in ["", "-1", "one", "1__0", "_1", "1_", "+", "0x10"] {
            assert_eq!(parse_depth(text), None, "{text:?}");
        }
    }
}
