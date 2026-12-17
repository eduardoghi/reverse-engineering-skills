//! Experimental Rust command line. The public wrapper still runs the Python
//! implementation; this binary exposes `strings`, `str`, `flags`, `dfm`, `vmt`,
//! `enum` and `fingerprint`.

#![forbid(unsafe_code)]

use std::env;
use std::ffi::{OsStr, OsString};
use std::io::{self, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use bpl_xref::{
    Budget, CommandError, DfmCommandError, DfmOptions, EnumCommandError, EventReport, ExportTable,
    ImageBytes, ImportTable, Limits, PeKind, PeView, TableIssue, TableState, VmtCommandError,
    VmtOptions, dfm_command, enum_command, fingerprint, flags_command, str_command,
    string_analysis, vmt_command,
};

fn main() -> ExitCode {
    let mut args = env::args_os().skip(1);
    match args.next().as_deref() {
        Some(command) if command == OsStr::new("strings") => strings(args.collect()),
        Some(command) if command == OsStr::new("str") => str(args.collect()),
        Some(command) if command == OsStr::new("flags") => flags(args.collect()),
        Some(command) if command == OsStr::new("dfm") => dfm(args.collect()),
        Some(command) if command == OsStr::new("vmt") => vmt(args.collect()),
        Some(command) if command == OsStr::new("enum") => enumerated(args.collect()),
        Some(command) if command == OsStr::new("fingerprint") => fingerprint(args.collect()),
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
  str        find the code that references a string literal
  flags      print rizin flags for import thunks and string literals
  strings    print every literal and resourcestring, sorted for diff
  dfm        list form resources or print them as text or JSON
  vmt        list classes or print their published methods and fields
  enum       print the names of an enumerated type from its RTTI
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

fn str(mut args: Vec<OsString>) -> ExitCode {
    let mut positional = Vec::new();
    let mut literal = false;
    for arg in args.drain(..) {
        if !literal && arg == OsStr::new("--") {
            literal = true;
        } else if !literal && (arg == OsStr::new("-h") || arg == OsStr::new("--help")) {
            print!("{STR_HELP}");
            return ExitCode::SUCCESS;
        } else if !literal && arg.to_string_lossy().starts_with('-') {
            eprintln!(
                "usage: bpl-xref str [-h] file string [string ...]\nbpl-xref: error: unrecognized arguments: {}",
                arg.to_string_lossy()
            );
            return ExitCode::from(2);
        } else {
            positional.push(arg);
        }
    }
    if positional.len() < 2 {
        eprintln!(
            "usage: bpl-xref str [-h] file string [string ...]\nbpl-xref: error: the following arguments are required: file, string"
        );
        return ExitCode::from(2);
    }
    let path = PathBuf::from(positional.remove(0));
    let mut needles = Vec::new();
    for needle in positional {
        let Some(needle) = needle.to_str() else {
            eprintln!("bpl-xref: error: string is not valid UTF-8");
            return ExitCode::from(2);
        };
        needles.push(needle.to_owned());
    }
    match run_str(&path, &needles) {
        Ok(code) => code,
        Err(message) => {
            eprintln!("bpl-xref: {}: {message}", path.display());
            ExitCode::FAILURE
        }
    }
}

fn flags(mut args: Vec<OsString>) -> ExitCode {
    if args
        .iter()
        .any(|arg| arg == OsStr::new("-h") || arg == OsStr::new("--help"))
    {
        print!("{FLAGS_HELP}");
        return ExitCode::SUCCESS;
    }
    if args.len() > 3 {
        eprintln!(
            "usage: bpl-xref flags [-h] file [start end]\nbpl-xref: error: unrecognized arguments: {}",
            args[3..]
                .iter()
                .map(|arg| arg.to_string_lossy())
                .collect::<Vec<_>>()
                .join(" ")
        );
        return ExitCode::from(2);
    }
    if args.is_empty() {
        eprintln!(
            "usage: bpl-xref flags [-h] file [start end]\nbpl-xref: error: the following arguments are required: file"
        );
        return ExitCode::from(2);
    }
    let path = PathBuf::from(args.remove(0));
    let range = match args.len() {
        0 => None,
        1 => {
            eprintln!(
                "usage: bpl-xref flags [-h] file [start end]\nbpl-xref: error: flags needs both START and END, or neither"
            );
            return ExitCode::from(2);
        }
        _ => {
            let Some(start) = args[0].to_str() else {
                eprintln!("bpl-xref: error: flags: START and END must be hex addresses");
                return ExitCode::from(2);
            };
            let Some(end) = args[1].to_str() else {
                eprintln!("bpl-xref: error: flags: START and END must be hex addresses");
                return ExitCode::from(2);
            };
            let Some(start) = parse_hex(start) else {
                eprintln!("bpl-xref: error: flags: START and END must be hex addresses");
                return ExitCode::from(2);
            };
            let Some(end) = parse_hex(end) else {
                eprintln!("bpl-xref: error: flags: START and END must be hex addresses");
                return ExitCode::from(2);
            };
            if end <= start {
                eprintln!("bpl-xref: error: flags: END must be greater than START");
                return ExitCode::from(2);
            }
            Some((start, end))
        }
    };
    match run_flags(&path, range) {
        Ok(code) => code,
        Err(message) => {
            eprintln!("bpl-xref: {}: {message}", path.display());
            ExitCode::FAILURE
        }
    }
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
                    print!("{DFM_HELP}");
                    return ExitCode::SUCCESS;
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
                    eprintln!(
                        "usage: bpl-xref dfm [-h] [--all] [--events] [--json] [--no-geometry] file [form ...]\nbpl-xref: error: unrecognized arguments: {value}"
                    );
                    return ExitCode::from(2);
                }
                _ => {}
            }
        }
        positional.push(arg);
    }
    if positional.is_empty() {
        eprintln!(
            "usage: bpl-xref dfm [-h] [--all] [--events] [--json] [--no-geometry] file [form ...]\nbpl-xref: error: the following arguments are required: file"
        );
        return ExitCode::from(2);
    }
    let path = PathBuf::from(positional.remove(0));
    for form in positional {
        let Some(form) = form.to_str() else {
            eprintln!("bpl-xref: error: form name is not valid UTF-8");
            return ExitCode::from(2);
        };
        options.forms.push(form.to_owned());
    }
    match run_dfm(&path, &options) {
        Ok(code) => code,
        Err(message) => {
            eprintln!("bpl-xref: {}: {message}", path.display());
            ExitCode::FAILURE
        }
    }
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
            print!("{VMT_HELP}");
            return ExitCode::SUCCESS;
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
            eprintln!(
                "usage: bpl-xref vmt [-h] [--names] file [class ...]\nbpl-xref: error: unrecognized arguments: {}",
                arg.to_string_lossy()
            );
            return ExitCode::from(2);
        }
        positional.push(arg);
    }
    if positional.is_empty() {
        eprintln!(
            "usage: bpl-xref vmt [-h] [--names] file [class ...]\nbpl-xref: error: the following arguments are required: file"
        );
        return ExitCode::from(2);
    }
    let path = PathBuf::from(positional.remove(0));
    let mut classes = Vec::new();
    for class in positional {
        let Some(class) = class.to_str() else {
            eprintln!("bpl-xref: error: class name is not valid UTF-8");
            return ExitCode::from(2);
        };
        classes.push(class.to_owned());
    }
    let options = VmtOptions { classes, names };
    match run_vmt(&path, &options) {
        Ok(code) => code,
        Err(message) => {
            eprintln!("bpl-xref: {}: {message}", path.display());
            ExitCode::FAILURE
        }
    }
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
            print!("{ENUM_HELP}");
            return ExitCode::SUCCESS;
        }
        if !literal
            && arg
                .to_str()
                .is_some_and(|value| value.starts_with('-') && value != "-")
        {
            eprintln!(
                "usage: bpl-xref enum [-h] file type [type ...]\nbpl-xref: error: unrecognized arguments: {}",
                arg.to_string_lossy()
            );
            return ExitCode::from(2);
        }
        positional.push(arg);
    }
    if positional.len() < 2 {
        eprintln!(
            "usage: bpl-xref enum [-h] file type [type ...]\nbpl-xref: error: the following arguments are required: file, type"
        );
        return ExitCode::from(2);
    }
    let path = PathBuf::from(positional.remove(0));
    let mut types = Vec::new();
    for name in positional {
        let Some(name) = name.to_str() else {
            eprintln!("bpl-xref: error: type name is not valid UTF-8");
            return ExitCode::from(2);
        };
        types.push(name.to_owned());
    }
    match run_enum(&path, &types) {
        Ok(code) => code,
        Err(message) => {
            eprintln!("bpl-xref: {}: {message}", path.display());
            ExitCode::FAILURE
        }
    }
}

fn fingerprint(args: Vec<OsString>) -> ExitCode {
    let usage = |message: &str| {
        eprintln!("{FINGERPRINT_USAGE}\nbpl-xref fingerprint: error: {message}");
        ExitCode::from(2)
    };
    let mut positional = Vec::new();
    let mut depth: Option<String> = None;
    let mut literal = false;
    let mut args = args.into_iter();
    while let Some(arg) = args.next() {
        let text = arg.to_string_lossy();
        if literal || !text.starts_with('-') || text == "-" {
            positional.push(arg);
        } else if text == "--" {
            literal = true;
        } else if text == "-h" || text == "--help" {
            print!("{FINGERPRINT_HELP}");
            return ExitCode::SUCCESS;
        } else if text == "--depth" {
            match args.next() {
                Some(value) => depth = Some(value.to_string_lossy().into_owned()),
                None => return usage("argument --depth: expected one argument"),
            }
        } else if let Some(value) = text.strip_prefix("--depth=") {
            depth = Some(value.to_owned());
        } else {
            eprintln!(
                "usage: bpl-xref [-h] command ...\nbpl-xref: error: unrecognized arguments: {text}"
            );
            return ExitCode::from(2);
        }
    }
    let depth = match depth {
        None => 0,
        Some(value) => match parse_depth(&value) {
            Some(depth) => depth,
            None if value
                .trim()
                .strip_prefix('-')
                .and_then(parse_depth)
                .is_some() =>
            {
                return usage("argument --depth: N must be 0 or more");
            }
            None => return usage(&format!("argument --depth: invalid int value: '{value}'")),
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
    match run_fingerprint(&path, &functions, depth) {
        Ok(code) => code,
        Err(message) => {
            eprintln!("bpl-xref: {}: {message}", path.display());
            ExitCode::FAILURE
        }
    }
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

fn run_fingerprint(path: &Path, functions: &[String], depth: u32) -> Result<ExitCode, String> {
    let mut file = None;
    let mut budget = Budget::default();
    let image = open_image(path, &mut budget, &mut file, 256 << 20, 512 << 20, false)?;
    let mut out = BufWriter::new(io::stdout().lock());
    let result = fingerprint::run(&mut out, &image, functions, depth, &mut budget);
    out.flush().map_err(|err| err.to_string())?;
    match result {
        Ok(()) => Ok(ExitCode::SUCCESS),
        Err(err @ fingerprint::CommandError::Unknown(_)) => {
            eprintln!("bpl-xref: {err}");
            Ok(ExitCode::FAILURE)
        }
        Err(err) => Err(err.to_string()),
    }
}

fn run_vmt(path: &Path, options: &VmtOptions) -> Result<ExitCode, String> {
    let mut file = None;
    let mut budget = Budget::default();
    let image = open_image(path, &mut budget, &mut file, 256 << 20, 512 << 20, false)?;
    let imports = ImportTable::parse(&image, &mut budget).map_err(|err| err.to_string())?;
    let mut out = BufWriter::new(io::stdout().lock());
    let result = vmt_command(&mut out, &image, &imports, options, &mut budget);
    out.flush().map_err(|err| err.to_string())?;
    match result {
        Ok(report) => {
            import_warnings(&imports);
            vmt_warnings(&report);
            if report.skipped_methods > 0 {
                eprintln!(
                    "bpl-xref: vmt names: {} published methods with no direct code target were skipped",
                    report.skipped_methods
                );
            }
            Ok(ExitCode::SUCCESS)
        }
        Err(VmtCommandError::NoClasses(report)) => {
            import_warnings(&imports);
            vmt_warnings(&report);
            eprintln!(
                "bpl-xref: no VMTs found with the Delphi 2 to 2007 or the Delphi 2009 layout"
            );
            Ok(ExitCode::FAILURE)
        }
        Err(VmtCommandError::NoClass(report)) => {
            import_warnings(&imports);
            vmt_warnings(&report);
            eprintln!("bpl-xref: no class with that name (run without CLASS to list them)");
            Ok(ExitCode::FAILURE)
        }
        Err(VmtCommandError::Error(err)) => Err(err.to_string()),
    }
}

fn run_enum(path: &Path, types: &[String]) -> Result<ExitCode, String> {
    let mut file = None;
    let mut budget = Budget::default();
    let image = open_image(path, &mut budget, &mut file, 256 << 20, 512 << 20, false)?;
    let imports = ImportTable::parse(&image, &mut budget).map_err(|err| err.to_string())?;
    let mut out = BufWriter::new(io::stdout().lock());
    let result = enum_command(&mut out, &image, &imports, types, &mut budget);
    out.flush().map_err(|err| err.to_string())?;
    match result {
        Ok(report) => {
            import_warnings(&imports);
            enum_warnings(&report);
            Ok(ExitCode::SUCCESS)
        }
        Err(EnumCommandError::NoTypes(report)) => {
            import_warnings(&imports);
            enum_warnings(&report);
            eprintln!(
                "bpl-xref: no enumerated type with that name (the name is matched whole or as the part after the class, any case)"
            );
            Ok(ExitCode::FAILURE)
        }
        Err(EnumCommandError::Error(err)) => Err(err.to_string()),
    }
}

fn event_warnings(report: Option<&EventReport>) {
    let Some(report) = report else {
        return;
    };
    warn("relocations", report.relocations, &report.relocation_issues);
    warn("exports", report.exports.state, &report.exports.issues);
    warn("imports", report.imports.state, &report.imports.issues);
    warn(
        "method tables",
        report.methods.state,
        &report.methods.issues,
    );
    warn("ancestry", report.ancestry.state, &report.ancestry.issues);
}

fn vmt_warnings(report: &bpl_xref::VmtReport) {
    warn("relocations", report.relocations, &report.relocation_issues);
    warn(
        "method tables",
        report.methods.state,
        &report.methods.issues,
    );
    warn("field tables", report.fields.state, &report.fields.issues);
    warn(
        "field class tables",
        report.field_types.state,
        &report.field_types.issues,
    );
    warn(
        "interface tables",
        report.interfaces.state,
        &report.interfaces.issues,
    );
    warn("ancestry", report.ancestry.state, &report.ancestry.issues);
}

fn import_warnings(imports: &ImportTable) {
    let issues = imports.status().issues().collect::<Vec<_>>();
    warn("imports", imports.status().state(), &issues);
}

fn enum_warnings(report: &bpl_xref::EnumReport) {
    if report.ambiguous > 0 {
        eprintln!(
            "bpl-xref: enum: {} structures map to more than one RVA and were skipped",
            report.ambiguous
        );
    }
    if report.unmapped > 0 {
        eprintln!(
            "bpl-xref: enum: {} structures have no single mapped region and were skipped",
            report.unmapped
        );
    }
    if report.unrecovered > 0 {
        eprintln!(
            "bpl-xref: enum: {} structures have no recoverable names or base type",
            report.unrecovered
        );
    }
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
) -> Result<PeView<'a>, String> {
    let size = std::fs::metadata(path)
        .map_err(|err| err.to_string())?
        .len();
    let mut limits = Limits::for_inputs([size]).map_err(|err| err.to_string())?;
    limits.memory_bytes = limits.memory_bytes.max(min_memory);
    limits.work = limits.work.max(min_work);
    *budget = Budget::new(limits);
    let bytes = ImageBytes::open(path, budget).map_err(|err| err.to_string())?;
    *file = Some(bytes);
    let image =
        PeView::parse(file.as_ref().unwrap().as_slice(), budget).map_err(|err| err.to_string())?;
    if image.kind() != PeKind::Pe32 && !allow_64 {
        return Err("64-bit PE, only 32-bit code uses absolute pointers".to_owned());
    }
    Ok(image)
}

fn run_strings(path: &Path) -> Result<(), String> {
    let mut file = None;
    let mut budget = Budget::default();
    let image = open_image(path, &mut budget, &mut file, 0, 0, false)?;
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

fn run_str(path: &Path, needles: &[String]) -> Result<ExitCode, String> {
    let mut file = None;
    let mut budget = Budget::default();
    let image = open_image(path, &mut budget, &mut file, 256 << 20, 512 << 20, false)?;
    let exports = ExportTable::parse(&image, &mut budget).map_err(|err| err.to_string())?;
    let mut out = BufWriter::new(io::stdout().lock());
    let report = str_command(&mut out, &image, &exports, needles, &mut budget)
        .map_err(|err| err.to_string())?;
    out.flush().map_err(|err| err.to_string())?;
    warn("resources", report.resources, &report.resource_issues);
    warn("relocations", report.relocations, &report.relocation_issues);
    warn("exports", report.exports, &report.export_issues);
    if !report.matched {
        eprintln!("bpl-xref: no match");
        return Ok(ExitCode::FAILURE);
    }
    Ok(ExitCode::SUCCESS)
}

fn run_dfm(path: &Path, options: &DfmOptions) -> Result<ExitCode, String> {
    let mut file = None;
    let mut budget = Budget::default();
    let image = open_image(path, &mut budget, &mut file, 512 << 20, 512 << 20, true)?;
    let mut out = BufWriter::new(io::stdout().lock());
    match dfm_command(&mut out, &image, options, &mut budget) {
        Ok(report) => {
            out.flush().map_err(|err| err.to_string())?;
            warn("resources", report.resources, &report.resource_issues);
            event_warnings(report.events.as_ref());
            Ok(ExitCode::SUCCESS)
        }
        Err(DfmCommandError::NoForms(report)) => {
            out.flush().map_err(|err| err.to_string())?;
            warn("resources", report.resources, &report.resource_issues);
            event_warnings(report.events.as_ref());
            eprintln!("bpl-xref: no form resources (RCDATA starting with TPF0)");
            Ok(ExitCode::FAILURE)
        }
        Err(DfmCommandError::NoSelection(report)) => {
            out.flush().map_err(|err| err.to_string())?;
            warn("resources", report.resources, &report.resource_issues);
            event_warnings(report.events.as_ref());
            eprintln!(
                "bpl-xref: no form with that resource, class or object name (run without FORM to list them)"
            );
            Ok(ExitCode::FAILURE)
        }
        Err(DfmCommandError::Error(err)) => Err(err.to_string()),
    }
}

fn run_flags(path: &Path, range: Option<(u64, u64)>) -> Result<ExitCode, String> {
    let mut file = None;
    let mut budget = Budget::default();
    let image = open_image(path, &mut budget, &mut file, 256 << 20, 512 << 20, false)?;
    let mut out = BufWriter::new(io::stdout().lock());
    let report = match flags_command(&mut out, &image, range, &mut budget) {
        Ok(report) => report,
        Err(CommandError::Outside(address)) => {
            out.flush().map_err(|err| err.to_string())?;
            eprintln!("bpl-xref: 0x{address:08x} is not inside the file");
            return Ok(ExitCode::FAILURE);
        }
        Err(CommandError::Error(err)) => return Err(err.to_string()),
    };
    out.flush().map_err(|err| err.to_string())?;
    eprintln!(
        "bpl-xref: {} import thunks, {} string literals",
        report.thunks, report.strings
    );
    warn("relocations", report.relocations, &report.relocation_issues);
    Ok(ExitCode::SUCCESS)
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

#[cfg(test)]
mod tests {
    use super::parse_depth;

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
