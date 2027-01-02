//! A fixed number of mutants of images built in code, with a fixed seed. A
//! failure names the seed image, the mutant and the command, and reproduces on
//! any machine.

#![deny(unsafe_code)]

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::io::Write as _;
use std::panic::{self, AssertUnwindSafe};
use std::process::Command as Process;

use bpl_xref::analysis::{Analysis, Enumeration};
use bpl_xref::case::{CaseOutcome, case_maps, run_case};
use bpl_xref::cfg::CfgLimits;
use bpl_xref::values::{Location, Point, ValueQuery};
use bpl_xref::vcall::{VcallOptions, run_vcall};
use bpl_xref::{
    Budget, CallsError, CallsOptions, DfmCommandError, DfmOptions, EnumCommandError, ExportTable,
    ExportTarget, ImportTable, Limits, PeKind, PeView, TableIssue, TableState, Va, VmtCommandError,
    VmtOptions, calls_command, dfm_command, enum_command, fingerprint, flags_command, str_command,
    string_analysis, vmt_command,
};

#[path = "support/class_images.rs"]
mod class_images;
#[path = "support/exception_images.rs"]
mod exception_images;
#[path = "support/locate_images.rs"]
mod locate_images;
#[path = "support/mutation.rs"]
mod mutation;
#[path = "support/robustness_seeds.rs"]
mod seeds;
#[path = "support/table_images.rs"]
mod table_images;
#[path = "support/robustness_vcall_seeds.rs"]
mod vcall_seeds;

use mutation::{Fields, Rng};

const BASE_SEED: u64 = 0x6270_6c2d_7872_6566;
const MUTANTS: u64 = 40;
const VCALL_MUTANTS: u64 = 150;
/// Heap that a command may hold beyond its charged memory, which covers the
/// tables that the decoder builds on first use.
const HEAP_SLACK: usize = 512 << 10;

/// The heap of the current thread, so that other tests do not count.
mod heap {
    #![allow(unsafe_code)]

    use std::alloc::{GlobalAlloc, Layout, System};
    use std::cell::Cell;

    struct Counting;

    thread_local! {
        static LIVE: Cell<isize> = const { Cell::new(0) };
        static PEAK: Cell<isize> = const { Cell::new(0) };
    }

    fn count(change: isize) {
        let _ = LIVE.try_with(|live| {
            live.set(live.get() + change);
            let _ = PEAK.try_with(|peak| peak.set(peak.get().max(live.get())));
        });
    }

    // SAFETY: every method forwards to `System` with the same arguments.
    unsafe impl GlobalAlloc for Counting {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            count(layout.size() as isize);
            unsafe { System.alloc(layout) }
        }

        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            count(-(layout.size() as isize));
            unsafe { System.dealloc(ptr, layout) }
        }
    }

    #[global_allocator]
    static ALLOCATOR: Counting = Counting;

    /// Runs `work` and returns the most heap that it held at once.
    pub fn peak_of<T>(work: impl FnOnce() -> T) -> (T, usize) {
        let base = LIVE.get();
        PEAK.set(base);
        let result = work();
        (result, (PEAK.get() - base).max(0) as usize)
    }
}

/// Control characters other than the line feed and the characters that change
/// how the text around them is shown.
fn forbidden(c: char) -> bool {
    matches!(c,
        '\0'..='\u{9}' | '\u{b}'..='\u{1f}' | '\u{7f}'..='\u{9f}'
        | '\u{ad}' | '\u{61c}' | '\u{180e}' | '\u{200b}'..='\u{200f}'
        | '\u{2028}'..='\u{202e}' | '\u{2060}'..='\u{206f}' | '\u{feff}'
        | '\u{fff9}'..='\u{fffb}' | '\u{e0000}'..='\u{e007f}')
}

/// Why `output` is not text that a terminal may show.
fn unsafe_text(output: &[u8]) -> Option<String> {
    match std::str::from_utf8(output) {
        Ok(text) => text
            .chars()
            .find(|&c| forbidden(c))
            .map(|c| format!("the character U+{:04X}", u32::from(c))),
        Err(error) => Some(error.to_string()),
    }
}

/// How many times a run says that part of its answer is missing or unconfirmed.
/// The summaries have a count before each of the last words, also when it is 0.
fn warnings(run: &Run) -> usize {
    let output = String::from_utf8_lossy(&run.output);
    let mut count = 0;
    for text in [run.notices.as_str(), &output] {
        for mark in [
            "partial",
            "invalid",
            "incomplete",
            "budget",
            "not determined",
            "unconfirmed",
        ] {
            count += text.matches(mark).count();
        }
        for mark in ["not analyzed", "not recovered", "probable", "unverified"] {
            let found = text.match_indices(mark);
            count += found
                .filter(|&(at, _)| !text[..at].ends_with(" 0 "))
                .count();
        }
    }
    count
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Command {
    Strings,
    Str,
    Calls,
    Flags,
    DfmText,
    DfmJson,
    Vmt,
    Enum,
    Case,
    Fingerprint,
    Values,
}

const COMMANDS: [Command; 11] = [
    Command::Strings,
    Command::Str,
    Command::Calls,
    Command::Flags,
    Command::DfmText,
    Command::DfmJson,
    Command::Vmt,
    Command::Enum,
    Command::Case,
    Command::Fingerprint,
    Command::Values,
];

/// The arguments of the commands, taken from a seed before any mutation.
struct Arguments {
    exports: Vec<String>,
    code: Vec<Va>,
    jumps: Vec<(String, Va)>,
}

impl Arguments {
    fn of(data: &[u8]) -> Self {
        let mut budget = Budget::default();
        let view = PeView::parse(data, &mut budget).unwrap();
        let table = ExportTable::parse(&view, &mut budget).unwrap();
        let base = view.image_base().0;
        let exports = table.names().iter().take(3);
        let exports = exports
            .filter_map(|e| String::from_utf8(e.name.to_vec()).ok())
            .collect();
        let code = table
            .slots()
            .take(8)
            .filter_map(|(_, target)| match target {
                ExportTarget::Address(rva) => Some(Va(base + u64::from(rva.0))),
                _ => None,
            })
            .collect();
        // `jmp [reg*4+table]`, in the first section, at RVA 0x1000.
        let start = view.rva_to_offset(bpl_xref::Rva(0x1000)).unwrap().0 as usize;
        let jumps = data[start..]
            .windows(3)
            .enumerate()
            .filter(|(_, w)| matches!(w, [0xff, 0x24, 0x85 | 0x8d | 0x95]))
            .take(3)
            .map(|(at, _)| {
                let va = Va(base + 0x1000 + at as u64);
                (format!("{:x}", va.0), va)
            })
            .collect();
        Self {
            exports,
            code,
            jumps,
        }
    }
}

/// Limits below what the command line grants.
#[derive(Clone, Copy, Debug, Default)]
struct Caps {
    work: Option<u64>,
    memory: Option<u64>,
    session: Option<u64>,
}

#[derive(Default)]
struct Run {
    /// Whether the command gave an answer.
    answered: bool,
    output: Vec<u8>,
    /// What the command line would write to stderr.
    notices: String,
    used: (u64, u64, u64),
    heap: usize,
    panicked: bool,
}

fn table(notices: &mut String, name: &str, state: TableState, issues: &[(TableIssue, u64)]) {
    if matches!(state, TableState::Partial | TableState::Invalid) {
        let _ = writeln!(notices, "{name}: {}", state.as_str());
        for (issue, count) in issues {
            let _ = writeln!(notices, "{name} {} ({count})", issue.as_str());
        }
        missing(notices, true);
    }
}

/// The line of a run that the command line ends with status 2.
const MISSING: &str = "a part of the answer is missing\n";

fn missing(notices: &mut String, part: bool) {
    if part {
        notices.push_str(MISSING);
    }
}

fn run(data: &[u8], args: &Arguments, command: Command, caps: Caps) -> Run {
    let mut found = Run {
        // Room for the whole output, so that it does not count as heap.
        output: Vec::with_capacity(1 << 20),
        notices: String::with_capacity(1 << 16),
        ..Run::default()
    };
    let mut limits = Limits::for_inputs([data.len() as u64]).unwrap();
    limits.memory_bytes = limits.memory_bytes.max(256 << 20);
    limits.work = caps.work.unwrap_or(limits.work.max(512 << 20));
    limits.memory_bytes = caps.memory.unwrap_or(limits.memory_bytes);
    let mut budget = Budget::new(limits);
    let (result, heap) = heap::peak_of(|| {
        panic::catch_unwind(AssertUnwindSafe(|| {
            answer(data, args, command, caps.session, &mut found, &mut budget)
        }))
    });
    found.heap = heap;
    let used = budget.used();
    found.used = (used.work, used.memory_bytes, used.read_bytes);
    match result {
        Ok(Ok(())) => found.answered = true,
        Ok(Err(error)) => found.notices.push_str(&error),
        Err(_) => found.panicked = true,
    }
    found
}

fn answer(
    data: &[u8],
    args: &Arguments,
    command: Command,
    session: Option<u64>,
    found: &mut Run,
    budget: &mut Budget,
) -> Result<(), String> {
    let text = |error: bpl_xref::Error| error.to_string();
    let image = PeView::parse(data, budget).map_err(text)?;
    if image.kind() != PeKind::Pe32 && !matches!(command, Command::DfmText | Command::DfmJson) {
        return Err("64-bit PE".to_owned());
    }
    let out = &mut found.output;
    let notices = &mut found.notices;
    let limits = session.map(|session| {
        let mut limits = CfgLimits::for_budget(budget, 1 << 20);
        limits.session_work = limits.session_work.min(session);
        limits.flow_work = limits.flow_work.min(session / 2 + 1);
        limits.redecode_work = limits.redecode_work.min(session / 4);
        limits
    });
    let analysis = |budget| match limits {
        Some(limits) => Analysis::with_session_limits(&image, budget, limits),
        None => Analysis::new(&image, budget),
    };
    match command {
        Command::Strings => {
            let exports = ExportTable::parse(&image, budget).map_err(text)?;
            let report = string_analysis(&image, &exports, budget).map_err(text)?;
            // At most two tabs separate the fields of a line.
            for line in &report.lines {
                for field in line.splitn(3, '\t') {
                    out.extend_from_slice(field.as_bytes());
                    out.push(b' ');
                }
                out.push(b'\n');
            }
            table(
                notices,
                "resources",
                report.resources,
                &report.resource_issues,
            );
            table(
                notices,
                "relocations",
                report.relocations,
                &report.relocation_issues,
            );
        }
        Command::Str => {
            let needles = ["Nenhum", "SELECT", "Proc", "e"].map(str::to_owned);
            let mut analysis = analysis(budget);
            analysis.exports().map_err(text)?;
            let report = str_command(out, &mut analysis, &needles).map_err(|e| e.to_string())?;
            table(
                notices,
                "resources",
                report.resources,
                &report.resource_issues,
            );
            table(
                notices,
                "relocations",
                report.relocations,
                &report.relocation_issues,
            );
            table(notices, "exports", report.exports, &report.export_issues);
            if let Some(summary) = &report.references {
                let _ = writeln!(notices, "{summary}");
                missing(notices, summary.incomplete());
            }
        }
        Command::Calls => {
            let mut targets = args.exports.clone();
            targets.extend(args.code.iter().take(4).map(|va| format!("{:x}", va.0)));
            match calls_command(out, &image, &targets, CallsOptions::default(), budget) {
                Ok(report) => {
                    if let Some((state, issues)) = &report.relocations {
                        table(notices, "relocations", *state, issues);
                    }
                    table(notices, "exports", report.exports, &report.export_issues);
                    let _ = writeln!(notices, "{}", report.summary);
                    let enumeration = report.summary.enumeration;
                    if matches!(enumeration, Enumeration::Interrupted { .. }) {
                        notices.push_str("incomplete\n");
                    }
                    missing(notices, report.summary.incomplete());
                }
                Err(CallsError::Unknown { .. }) => notices.push_str("unknown target\n"),
                Err(CallsError::Error(error)) => return Err(error.to_string()),
                Err(CallsError::Flow(error)) => return Err(format!("flow {error:?}")),
            }
        }
        Command::Flags => {
            let report = flags_command(out, &image, None, budget).map_err(|e| format!("{e:?}"))?;
            table(
                notices,
                "relocations",
                report.relocations,
                &report.relocation_issues,
            );
            table(notices, "imports", report.imports, &report.import_issues);
        }
        Command::DfmText | Command::DfmJson => {
            let options = DfmOptions {
                forms: Vec::new(),
                all: true,
                events: true,
                json: command == Command::DfmJson,
                no_geometry: false,
            };
            let report = match dfm_command(out, &image, &options, budget) {
                Ok(report) => report,
                Err(DfmCommandError::NoForms(report) | DfmCommandError::NoSelection(report)) => {
                    *report
                }
                Err(DfmCommandError::Error(error)) => return Err(error.to_string()),
            };
            table(
                notices,
                "resources",
                report.resources,
                &report.resource_issues,
            );
            if let Some(events) = &report.events {
                table(
                    notices,
                    "relocations",
                    events.relocations,
                    &events.relocation_issues,
                );
                table(
                    notices,
                    "exports",
                    events.exports.state,
                    &events.exports.issues,
                );
                table(
                    notices,
                    "methods",
                    events.methods.state,
                    &events.methods.issues,
                );
                table(
                    notices,
                    "ancestry",
                    events.ancestry.state,
                    &events.ancestry.issues,
                );
            }
        }
        Command::Vmt => {
            let imports = ImportTable::parse(&image, budget).map_err(text)?;
            let options = VmtOptions {
                classes: Vec::new(),
                names: false,
            };
            let report = match vmt_command(out, &image, &imports, &options, budget) {
                Ok(report) => report,
                Err(VmtCommandError::NoClasses(report) | VmtCommandError::NoClass(report)) => {
                    *report
                }
                Err(VmtCommandError::Error(error)) => return Err(error.to_string()),
            };
            table(
                notices,
                "relocations",
                report.relocations,
                &report.relocation_issues,
            );
            table(
                notices,
                "methods",
                report.methods.state,
                &report.methods.issues,
            );
            table(
                notices,
                "fields",
                report.fields.state,
                &report.fields.issues,
            );
            table(
                notices,
                "ancestry",
                report.ancestry.state,
                &report.ancestry.issues,
            );
        }
        Command::Enum => {
            let imports = ImportTable::parse(&image, budget).map_err(text)?;
            let types = ["TFieldKind".to_owned()];
            match enum_command(out, &image, &imports, &types, budget) {
                Ok(_) | Err(EnumCommandError::NoTypes(_)) => {}
                Err(EnumCommandError::Error(error)) => return Err(error.to_string()),
            }
        }
        Command::Case => {
            let mut analysis = analysis(budget);
            let report = run_case(out, &mut analysis, &args.jumps).map_err(|e| e.to_string())?;
            if report.not_analyzed > 0 {
                let _ = writeln!(notices, "{} not analyzed", report.not_analyzed);
            }
            let parts =
                report.not_analyzed + report.unchecked + report.cut_short + report.unsearched;
            missing(notices, parts > 0);
        }
        Command::Fingerprint => {
            let functions = args.exports.clone();
            match fingerprint::run(out, &image, &functions, 3, budget) {
                Ok(report) => missing(notices, report.first.is_some()),
                Err(error) => return Err(error.to_string()),
            }
        }
        Command::Values => {
            let mut analysis = analysis(budget);
            let mut queries = Vec::new();
            for &function in &args.code {
                for after in 0..12 {
                    for register in 0..3 {
                        queries.push(ValueQuery {
                            function,
                            point: Point::Before(Va(function.0 + after)),
                            location: Location::Reg(register),
                        });
                    }
                }
            }
            let values = analysis.values(&queries).map_err(|e| e.to_string())?;
            let _ = writeln!(out, "{:?}", values.answers);
        }
    }
    Ok(())
}

/// What one run breaks by itself.
fn broken(run: &Run) -> Vec<String> {
    let mut faults = Vec::new();
    if run.panicked {
        faults.push("panic".to_owned());
    }
    if let Some(bad) = unsafe_text(&run.output) {
        faults.push(format!("output has {bad}"));
    }
    if let Some(bad) = unsafe_text(run.notices.as_bytes()) {
        faults.push(format!("stderr has {bad}"));
    }
    let charged = usize::try_from(run.used.1).unwrap_or(usize::MAX);
    if run.heap > charged.saturating_add(HEAP_SLACK) {
        let heap = run.heap;
        faults.push(format!("heap of {heap} bytes over {charged} charged"));
    }
    faults
}

/// Whether a smaller budget gave another answer with no more warnings, or one
/// that the command line would not end with status 2. Each
/// answer of `values` says by itself whether a quota left it incomplete, so it
/// is not compared.
fn silent(command: Command, full: &Run, less: &Run) -> bool {
    command != Command::Values
        && full.answered
        && less.answered
        && full.output != less.output
        && (warnings(less) <= warnings(full) || !less.notices.contains(MISSING))
}

/// What the runs of one command over one image break.
fn check(data: &[u8], args: &Arguments, command: Command, rng: &mut Rng) -> Vec<String> {
    let mut faults = Vec::new();
    let first = run(data, args, command, Caps::default());
    let again = run(data, args, command, Caps::default());
    let (work, memory, _) = first.used;
    let caps = match rng.below(3) {
        0 => Caps {
            work: Some(rng.below(work + 1)),
            ..Caps::default()
        },
        1 => Caps {
            memory: Some(rng.below(memory + 1)),
            ..Caps::default()
        },
        _ => {
            let bits = 4 + rng.below(16);
            Caps {
                session: Some(rng.below(1 << bits)),
                ..Caps::default()
            }
        }
    };
    let less = run(data, args, command, caps);
    faults.extend(broken(&first));
    faults.extend(broken(&less).iter().map(|f| format!("{f} under {caps:?}")));
    if (first.answered, &first.output, &first.notices, first.used)
        != (again.answered, &again.output, &again.notices, again.used)
    {
        faults.push(format!(
            "two runs differ, work and memory {:?} and {:?}",
            first.used, again.used
        ));
    }
    if silent(command, &first, &less) {
        faults.push(format!("another answer without a warning under {caps:?}"));
    }
    faults
}

#[test]
fn mutants_of_synthetic_images_break_no_invariant() {
    let mut faults = Vec::new();
    for (position, (name, seed)) in seeds::all().into_iter().enumerate() {
        let args = Arguments::of(&seed);
        let fields = Fields::of(&seed);
        // Sums and products of a field that are not checked overflow here.
        // The first seed has every table that the others have.
        let swept = if position == 0 { usize::MAX } else { 0 };
        for (at, data) in fields.extremes(&seed).take(swept) {
            for command in COMMANDS {
                for fault in broken(&run(&data, &args, command, Caps::default())) {
                    faults.push(format!("{name} all ones at {at:#x} {command:?}: {fault}"));
                }
            }
        }
        // Smaller caps over the seed, at even steps below what it uses.
        for command in COMMANDS {
            let full = run(&seed, &args, command, Caps::default());
            for step in 0..64u64 {
                for caps in [
                    Caps {
                        work: Some(full.used.0 * step / 64),
                        ..Caps::default()
                    },
                    Caps {
                        memory: Some(full.used.1 * step / 64),
                        ..Caps::default()
                    },
                    Caps {
                        session: Some(step * step * 16),
                        ..Caps::default()
                    },
                ] {
                    let less = run(&seed, &args, command, caps);
                    for fault in broken(&less) {
                        faults.push(format!("{name} {command:?}: {fault} under {caps:?}"));
                    }
                    if silent(command, &full, &less) {
                        faults.push(format!("{name} {command:?}: another answer under {caps:?}"));
                    }
                }
            }
        }
        for index in 0..MUTANTS {
            // Mutant 0 is the seed itself.
            let data = match index {
                0 => seed.clone(),
                _ => fields.mutant(&seed, BASE_SEED ^ position as u64, index),
            };
            for command in COMMANDS {
                let mut rng = Rng::new(BASE_SEED, &[position as u64, index, command as u64]);
                for fault in check(&data, &args, command, &mut rng) {
                    faults.push(format!("{name} mutant {index} {command:?}: {fault}"));
                }
            }
        }
    }
    assert!(
        faults.is_empty(),
        "{} faults {:#?}",
        faults.len(),
        &faults[..faults.len().min(20)]
    );
}

/// `case` places an address outside code by the name of its section, which is
/// eight bytes of the file.
#[test]
fn the_name_of_a_section_is_escaped() {
    let mut package = class_images::Package::new("unit1.bpl");
    package.pointer(class_images::BASE);
    let mut data = package.build();
    // An escape character in the name of the section of the relocations, and a
    // `jmp` as its first byte.
    let header = data.windows(6).position(|name| name == b".reloc").unwrap();
    data[header + 4] = 0x1b;
    let raw = u32::from_le_bytes(data[header + 20..header + 24].try_into().unwrap());
    data[raw as usize] = 0xeb;
    let mut budget = Budget::default();
    let image = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&image, &mut budget);
    let mut out = Vec::new();
    let site = [("402000".to_owned(), Va(0x40_2000))];
    run_case(&mut out, &mut analysis, &site).unwrap();
    assert_eq!(
        String::from_utf8(out).unwrap(),
        "402000: in section .rel\\x1bc\n"
    );
}

/// The binary over names, texts and arguments with control characters, and
/// over some mutants. Whatever it reads, it exits with a status of its own and
/// writes no control character to either stream.
#[test]
fn the_command_line_writes_no_control_character_and_keeps_its_status() {
    let directory = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("robustness");
    std::fs::create_dir_all(&directory).unwrap();
    let path = directory.join("image.bpl");
    let path = path.to_str().unwrap();
    let hostile = "\u{1b}]0;title\u{7}\u{202e}";
    let commands: [&[&str]; 9] = [
        &["strings", path],
        &["str", path, "Nenhum", hostile],
        &["calls", path, "@Unit1@Cased$qqri"],
        &["flags", path],
        &["dfm", path, "--all", "--events"],
        &["vmt", path],
        &["enum", path, "TFieldKind"],
        &["case", path, "401000"],
        &["fingerprint", path, "@Unit1@Cased$qqri"],
    ];
    let mut faults = Vec::new();
    let mut spawn = |label: &str, arguments: &[&str]| {
        let done = Process::new(env!("CARGO_BIN_EXE_bpl-xref"))
            .args(arguments)
            .output()
            .unwrap();
        let status = done.status.code();
        if !matches!(status, Some(0..=2)) {
            faults.push(format!("{label}: status {status:?}"));
        }
        let told = String::from_utf8_lossy(&done.stderr);
        if status == Some(2) && told.is_empty() {
            faults.push(format!("{label}: status 2 without a reason"));
        }
        if status != Some(2)
            && ["limit exceeded", "(budget ", "(quota "]
                .iter()
                .any(|cut| told.contains(cut))
        {
            faults.push(format!("{label}: status {status:?} after a quota"));
        }
        for (stream, text) in [("stdout", &done.stdout), ("stderr", &done.stderr)] {
            // The fields of `strings` have tabs between them.
            let text: Vec<u8> = match arguments.first() {
                Some(&"strings") if stream == "stdout" => text
                    .iter()
                    .map(|&b| if b == b'\t' { b' ' } else { b })
                    .collect(),
                _ => text.clone(),
            };
            if let Some(bad) = unsafe_text(&text) {
                faults.push(format!("{label}: {stream} has {bad}"));
            }
        }
    };
    let seed = seeds::hostile_names();
    std::fs::write(path, &seed).unwrap();
    for arguments in commands {
        spawn(arguments[0], arguments);
    }
    for arguments in [
        &[hostile][..],
        &["strings", hostile],
        &["strings", path, hostile],
        &["calls", path, hostile],
        &["enum", path, hostile],
        &["case", path, hostile],
        &["dfm", path, "--form", hostile],
        &["vmt", path, "--class", hostile],
        &["fingerprint", path, hostile],
    ] {
        spawn("hostile argument", arguments);
    }
    let fields = Fields::of(&seed);
    for index in 1..=6 {
        std::fs::write(path, fields.mutant(&seed, BASE_SEED, index)).unwrap();
        for arguments in commands {
            spawn(&format!("mutant {index} {}", arguments[0]), arguments);
        }
    }
    assert!(faults.is_empty(), "{faults:#?}");
}

/// What `vcall` prints for one site.
#[derive(Debug, Eq, PartialEq)]
struct Answer {
    text: String,
    rank: u8,
    rows: BTreeSet<String>,
    /// Whether it has a level and still names a quota, which left unread the
    /// callers of the function or what enters it past its start.
    unread: bool,
}

impl Answer {
    /// The blocks of the text output, one for each site, in the order asked.
    fn all(output: &str) -> Vec<Self> {
        let mut answers: Vec<Self> = Vec::new();
        for line in output.lines() {
            if line.starts_with("0x") {
                answers.push(Self {
                    text: String::new(),
                    rank: 1,
                    rows: BTreeSet::new(),
                    unread: false,
                });
            }
            let answer = answers.last_mut().expect("a site before its lines");
            answer.text.push_str(line);
            answer.text.push('\n');
            if let Some(level) = line.strip_prefix("    evidence: ") {
                let levels = [
                    "incomplete",
                    "",
                    "unknown",
                    "candidate",
                    "conditional",
                    "proven",
                ];
                let word = level.split(|c: char| !c.is_ascii_lowercase()).next();
                let found = levels.iter().position(|&l| Some(l) == word);
                answer.rank = found.expect("a level") as u8;
                answer.unread = answer.rank != 0 && level.contains("; quota ");
            } else if let Some(row) = line.strip_prefix("      0x") {
                answer.rows.insert(row.to_owned());
            }
        }
        answers
    }
}

/// The sites of the seed, which are its indirect calls, and some addresses
/// that are none.
fn sites(data: &[u8]) -> Vec<Va> {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let base = view.image_base().0;
    let start = view.rva_to_offset(bpl_xref::Rva(0x1000)).unwrap().0 as usize;
    let mut sites = Vec::new();
    for (at, pair) in data[start..].windows(2).enumerate() {
        // FF /2, with any operand.
        if pair[0] == 0xff && (pair[1] >> 3) & 7 == 2 {
            sites.push(Va(base + 0x1000 + at as u64));
        }
    }
    sites.truncate(32);
    let first = sites[0].0;
    sites.extend([base, first + 1, first - 1, sites[0].0].map(Va));
    sites
}

#[test]
fn mutants_of_class_images_keep_vcall_honest() {
    let seeds = [vcall_seeds::library(), vcall_seeds::application()];
    let mut faults = Vec::new();
    for (position, seed) in seeds.iter().enumerate() {
        let sites = sites(&vcall_seeds::application());
        let library_sites = [Va(0x40_1000), Va(0x40_1001)];
        let asked: &[Va] = if position == 0 {
            &library_sites
        } else {
            &sites
        };
        let fields = Fields::of(seed);
        for index in 0..VCALL_MUTANTS {
            let data = match index {
                0 => seed.clone(),
                _ => fields.mutant(seed, BASE_SEED ^ (0x10 + position as u64), index),
            };
            let mut rng = Rng::new(BASE_SEED, &[0x10 + position as u64, index]);
            // The library alone, or the application with and without it.
            let companion = position == 1 && index % 2 == 0;
            let lot = [1, 8, 64][rng.below(3) as usize];
            let run = |caps: Caps| {
                let mut out = Vec::with_capacity(1 << 20);
                let mut limits = Limits::for_inputs([data.len() as u64]).unwrap();
                limits.memory_bytes = caps.memory.unwrap_or(256 << 20);
                limits.work = caps.work.unwrap_or(512 << 20);
                let mut budget = Budget::new(limits);
                let (result, heap) = heap::peak_of(|| {
                    panic::catch_unwind(AssertUnwindSafe(|| {
                        let image = PeView::parse(&data, &mut budget).ok()?;
                        let other = match companion {
                            true => Some(PeView::parse(&seeds[0], &mut budget).ok()?),
                            false => None,
                        };
                        let views: Vec<&PeView<'_>> = [Some(&image), other.as_ref()]
                            .into_iter()
                            .flatten()
                            .collect();
                        let mut options = VcallOptions {
                            lot,
                            ..VcallOptions::default()
                        };
                        if let Some(session) = caps.session {
                            let mut limits = CfgLimits::for_budget(&budget, 1 << 20);
                            limits.session_work = limits.session_work.min(session);
                            limits.flow_work = limits.flow_work.min(session / 2 + 1);
                            limits.redecode_work = limits.redecode_work.min(session / 4);
                            options.session_limits = Some(limits);
                        }
                        run_vcall(&mut out, &views, asked, &options, &mut budget).ok()
                    }))
                });
                let used = budget.used();
                let charged = usize::try_from(used.memory_bytes).unwrap_or(usize::MAX);
                let mut broken = Vec::new();
                if result.is_err() {
                    broken.push("panic".to_owned());
                }
                if let Some(bad) = unsafe_text(&out) {
                    broken.push(format!("output has {bad}"));
                }
                if heap > charged.saturating_add(HEAP_SLACK) {
                    broken.push(format!("heap of {heap} bytes over {charged} charged"));
                }
                let report = result.ok().flatten();
                if let Some(report) = &report {
                    let answers = Answer::all(&String::from_utf8_lossy(&out));
                    let cuts = [
                        (
                            &[&report.incomplete][..],
                            answers.iter().any(|a| a.rank == 0),
                        ),
                        (
                            &[&report.unread, &report.unentered],
                            answers.iter().any(|a| a.unread),
                        ),
                    ];
                    if cuts.iter().any(|(cuts, told)| {
                        let sites = cuts.iter().any(|cut| cut.sites > 0);
                        let lowest = cuts.iter().any(|cut| cut.lowest.is_some());
                        [sites, lowest] != [*told; 2]
                    }) {
                        broken.push("a status that the sites do not give".to_owned());
                    }
                }
                (
                    report.is_some(),
                    out,
                    (used.work, used.memory_bytes),
                    broken,
                )
            };
            let first = run(Caps::default());
            let again = run(Caps::default());
            let (work, memory) = first.2;
            let caps = match rng.below(3) {
                0 => Caps {
                    work: Some(rng.below(work + 1)),
                    ..Caps::default()
                },
                1 => Caps {
                    memory: Some(rng.below(memory + 1)),
                    ..Caps::default()
                },
                _ => {
                    let bits = 4 + rng.below(16);
                    Caps {
                        session: Some(rng.below(1 << bits)),
                        ..Caps::default()
                    }
                }
            };
            let less = run(caps);
            let mut found: Vec<String> = first.3.iter().chain(&less.3).cloned().collect();
            if (first.0, &first.1, first.2) != (again.0, &again.1, again.2) {
                found.push("two runs differ".to_owned());
            }
            if first.0 && less.0 {
                let full = Answer::all(&String::from_utf8_lossy(&first.1));
                let limited = Answer::all(&String::from_utf8_lossy(&less.1));
                if full.len() != limited.len() {
                    found.push(format!("another count of answers under {caps:?}"));
                }
                for (full, limited) in full.iter().zip(&limited) {
                    // Callers left unread only leave an answer as wide as it was, and
                    // a way into the function that was not looked for denies nothing.
                    let undenied = limited.text.contains("indexed-owners")
                        && full.text.contains("base-definition");
                    let wider = limited.unread
                        && (limited.rank <= full.rank || undenied)
                        && limited.rows.is_superset(&full.rows);
                    if full.text != limited.text && limited.rank != 0 && !wider {
                        found.push(format!(
                            "another answer that names no quota under {caps:?}: \
                             {full:?} and {limited:?}"
                        ));
                    }
                }
            }
            let name = ["library", "application"][position];
            faults.extend(found.iter().map(|f| format!("{name} mutant {index}: {f}")));
        }
    }
    assert!(
        faults.is_empty(),
        "{} faults {:#?}",
        faults.len(),
        &faults[..faults.len().min(20)]
    );
}

/// A site asked again and again has one map, which nothing copies.
#[test]
fn a_repeated_site_takes_the_memory_that_it_charges() {
    const ENTRIES: u32 = 512;
    const TIMES: usize = 10_000;
    let (code, table) = (table_images::TEXT_RVA, 0x1400);
    let mut text = table_images::Text::new();
    // push ebp; mov ebp, esp; mov eax, [ebp+8]; cmp eax, 511; ja the end
    text.at(code, &[0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08, 0x3d]);
    text.dword(code + 7, ENTRIES - 1);
    text.short(code + 11, 0x77, code + 0x40);
    let jump = code + 13;
    text.table_jump(jump, 0x85, table);
    text.at(code + 0x40, &[0x5d, 0xc3, 0x5d, 0xc3]);
    let targets: Vec<u32> = (0..ENTRIES).map(|at| code + 0x40 + 2 * (at % 2)).collect();
    text.table(table, &targets);
    let data = table_images::image(&text, None);
    let site = Va(u64::from(table_images::BASE + jump));
    let run = |times: usize| {
        let sites = vec![site; times];
        let mut budget = Budget::default();
        let ((), heap) = heap::peak_of(|| {
            let image = PeView::parse(&data, &mut budget).unwrap();
            let report = case_maps(&mut Analysis::new(&image, &mut budget), &sites).unwrap();
            assert_eq!((report.outcomes().len(), report.distinct), (times, 1));
            for outcome in report.outcomes() {
                let whole = |slots: usize| slots == ENTRIES as usize;
                assert!(matches!(outcome, CaseOutcome::Map(map) if whole(map.slots.len())));
            }
        });
        (heap as u64, budget.used().memory_bytes)
    };
    let ((_, once), (heap, charged)) = (run(1), run(TIMES));
    assert!(heap <= charged + HEAP_SLACK as u64, "{heap} for {charged}");
    // A copy of the map has 4 bytes or more for each entry.
    let more = (charged - once) / TIMES as u64;
    assert!(more < 4 * u64::from(ENTRIES), "{more}");
}
