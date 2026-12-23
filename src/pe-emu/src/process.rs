//! Another running process, opened only to be read.
//!
//! `Process::open` takes a process by its number and refuses it unless it belongs to the user that runs this program
//! and runs the program that the caller named. After that the process can only be read. Nothing here writes to it,
//! pauses it, attaches to it, or creates or changes anything in it.
//!
//! Every list, header, size and name that comes from the process is hostile. Each one is bounded and checked before it
//! is used, and no message shows what the memory of the process holds.
//!
//! This file has what doesn't depend on the system. `windows` and `linux` ask the system, `proc` understands the
//! answers of Linux, and `tables` what Windows keeps in the memory of each process.

// A system without support only refuses, so most of this file has no use there
#![cfg_attr(
    not(any(all(windows, target_pointer_width = "64"), target_os = "linux")),
    allow(dead_code)
)]

#[cfg(all(windows, target_pointer_width = "64"))]
mod windows;
#[cfg(all(windows, target_pointer_width = "64"))]
use windows as system;

#[cfg(target_os = "linux")]
mod linux;
#[cfg(target_os = "linux")]
use linux as system;

#[cfg(any(target_os = "linux", test))]
mod proc;
#[cfg(any(windows, test))]
mod tables;

#[cfg(not(any(all(windows, target_pointer_width = "64"), target_os = "linux")))]
mod other;
#[cfg(not(any(all(windows, target_pointer_width = "64"), target_os = "linux")))]
use other as system;

use std::ops::Range;
use std::time::{Duration, Instant};

use crate::image::exported;
use crate::{Error, Result};

const PAGE: u64 = 0x1000;
/// Start of the addresses that a program can have memory at. Null pointers with an offset fall below it.
const FIRST: u64 = 0x1_0000;
/// Ranges with their own protection in one process. Linux allows 65530 by default and 1048576 in some distributions.
const MAX_REGIONS: usize = 1 << 20;
const MAX_MODULES: usize = 4096;
/// Equal bytes that end a change of the code. Closer differences are one change, such as the operand of a jump.
const APART: usize = 4;

/// For a read that fails after the protection of the memory allowed it.
const NOT_READ: &str = "the system didn't deliver it, so it may have changed meanwhile";

/// The DLL of Windows that the others call.
const SYSTEM: &str = "ntdll.dll";

/// For an address that is free.
const NO_MEMORY: &str = "there is no memory there";

/// A process of the same user, open for reading.
pub struct Process {
    pid: u32,
    system: system::System,
}

/// A PE file that the process has loaded.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Module {
    pub base: u64,
    /// Zero when the process lists the module and no image of a file is there.
    pub size: u64,
    /// File name without the folder. Under Wine the system may not know it, and then this is the name that the export
    /// table gives, if there is one.
    pub name: Option<String>,
    /// `None` when the header in memory isn't the one of a PE file.
    pub build: Option<Build>,
}

/// The fields of a PE header that tell one build of a program from another.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Build {
    machine: u16,
    stamp: u32,
    size: u32,
    entry: u32,
}

/// A run of code bytes that differ between the file and the process.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Change<'a> {
    pub at: u64,
    pub file: &'a [u8],
    pub memory: &'a [u8],
}

/// Memory of a process that came together.
pub struct Group {
    pub at: u64,
    pub data: Vec<u8>,
    /// The parts that the program can also write to, some of them only in a copy of its own.
    pub writable: Vec<Range<u64>>,
}

/// Consecutive addresses with the same protection.
#[derive(Clone)]
struct Region {
    range: Range<u64>,
    access: Access,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Access {
    Free,
    /// Readable and not writable.
    Read,
    /// Readable and writable.
    Write,
    /// In use, and not readable for this reason.
    Closed(&'static str),
    /// Without memory, and for this reason not free either.
    Empty(&'static str),
}

/// What a range has, for a program that is going to change its protection.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Holds {
    /// Memory that can be read, and whether the program can write to all of it.
    Memory { writable: bool },
    /// Memory, with a part that can't be read from this address on.
    Closed { at: u64, why: &'static str },
    /// A part without memory, from this address on.
    Nothing { at: u64, why: &'static str },
}

/// An address that can't be read and why.
struct Hole {
    at: u64,
    why: String,
}

impl Process {
    /// Opens a process for reading. `program` is the name of the program that it has to be running, and only the part
    /// after the last slash counts.
    pub fn open(pid: u32, program: &str) -> Result<Self> {
        let program = base_name(program);
        if program.is_empty() {
            return Err(Error::Refused("the name of the program is empty".into()));
        }
        let system = system::System::open(pid, program)?;
        Ok(Self { pid, system })
    }

    pub fn pid(&self) -> u32 {
        self.pid
    }

    /// Fills `into` with the memory at an address. When any byte can't be read, the result is a fault and `into` is
    /// all zeros.
    pub fn read(&self, at: u64, into: &mut [u8]) -> Result<()> {
        self.fill(at, into).map(|_| ())
    }

    /// Reads and gives the parts that the program can write to.
    fn fill(&self, at: u64, into: &mut [u8]) -> Result<Vec<Range<u64>>> {
        self.system.read(at, into).map_err(|hole| {
            into.fill(0);
            let pid = self.pid;
            Error::Fault(if self.system.ended() {
                format!("{at:#x} can't be read, process {pid} has ended")
            } else {
                format!(
                    "{:#x} of process {pid} can't be read, {}",
                    hole.at, hole.why
                )
            })
        })
    }

    /// The parts of a range that can be read now, in order. The process can change them right after the answer.
    pub fn readable(&self, within: Range<u64>) -> Result<Vec<Range<u64>>> {
        self.parts(&within, |access| {
            matches!(access, Access::Read | Access::Write)
        })
    }

    /// The parts that the program can also write to, some of them only in a copy of its own.
    pub fn writable(&self, within: Range<u64>) -> Result<Vec<Range<u64>>> {
        self.parts(&within, |access| access == Access::Write)
    }

    /// Address of a function of `ntdll.dll`, which every process of Windows has.
    pub fn system_function(&self, name: &str, x64: bool, time: Duration) -> Result<u64> {
        let modules = self.modules(time)?;
        let machine = if x64 { 0x8664 } else { 0x14C };
        let mut found = modules.iter().filter(|module| {
            let named = module.name.as_deref().is_some_and(|n| same_name(n, SYSTEM));
            named && module.build.is_some_and(|b| b.machine == machine)
        });
        let refused = |why: String| Err(Error::Refused(why));
        let (Some(module), None) = (found.next(), found.next()) else {
            return refused(format!(
                "process {} doesn't have exactly one {SYSTEM} of its bits",
                self.pid
            ));
        };
        let mut read = |offset: u64, into: &mut [u8]| {
            let at = module.base.checked_add(offset);
            at.is_some_and(|at| self.read(at, into).is_ok())
        };
        match exported(&mut read, name).filter(|offset| *offset < module.size) {
            Some(offset) => Ok(module.base + offset),
            None => refused(format!(
                "{name} isn't among the exports of the {SYSTEM} of process {}",
                self.pid
            )),
        }
    }

    /// The thread slots in use, one bit for each of the first 64, or why nobody knows them.
    pub fn thread_slots(&self, x64: bool) -> std::result::Result<u64, &'static str> {
        self.system.thread_slots(x64)
    }

    /// What a range has now. Nothing of it is copied, whatever its size, and the answer ends when `late` says so.
    pub fn holds(&self, within: Range<u64>, late: &dyn Fn() -> bool) -> Result<Holds> {
        let found = holds(self.system.regions(within.start), &within, late);
        self.unless_ended(found.map_err(|why| self.refused(&why)))
    }

    fn parts(&self, within: &Range<u64>, wanted: fn(Access) -> bool) -> Result<Vec<Range<u64>>> {
        let found = parts(self.system.regions(within.start), within, wanted);
        self.unless_ended(found.map_err(|why| self.refused(&why)))
    }

    /// The memory of `page` and of the ones next to it inside `group` that can be read too. The neighbors only save
    /// later reads, so one that can't be read is no failure.
    pub fn read_group(&self, page: u64, group: Range<u64>) -> Result<Group> {
        let read = |part: Range<u64>| {
            let (at, mut data) = (part.start, vec![0; (part.end - part.start) as usize]);
            let writable = self.fill(at, &mut data)?;
            Ok(Group { at, data, writable })
        };
        // Asking about a large region takes long on Windows, so the parts are only looked for when the whole fails
        read(group.clone()).or_else(|_| {
            let parts = self.readable(group).unwrap_or_default();
            let wide = parts.into_iter().find(|part| part.contains(&page));
            match wide.map(read) {
                Some(Ok(found)) => Ok(found),
                // This one says why
                _ => read(page..page + PAGE),
            }
        })
    }

    /// Runs work that asks many times about the memory, and lets the system answer from what it said at first. What the
    /// process changes meanwhile can be missed, and a read of memory that went away still fails.
    pub fn keep_regions<T>(&self, work: impl FnOnce() -> T) -> T {
        self.system.keep_regions(work)
    }

    /// The PE files loaded now, by address. A process can have a list that takes long, so there is a time for it.
    pub fn modules(&self, time: Duration) -> Result<Vec<Module>> {
        let start = Instant::now();
        let late = || start.elapsed() >= time;
        self.unless_ended(self.system.modules(&late))
    }

    /// The highest address inside `within` where `size` bytes are free, a multiple of `align`, or `None` when no range is
    /// that large. The process keeps running and can take the range later. Systems fill the address space from the
    /// preferred bases and from the low addresses, so a high range is the one that stays free for longer.
    pub fn free_range(&self, size: u64, align: u64, within: Range<u64>) -> Result<Option<u64>> {
        let within = within.start.max(FIRST)..within.end;
        let found = highest_gap(self.system.regions(within.start), size, align, &within);
        self.unless_ended(found.map_err(|why| self.refused(&why)))
    }

    /// An answer about a process that ended says nothing, because it can look like one without any memory.
    fn unless_ended<T>(&self, result: Result<T>) -> Result<T> {
        if self.system.ended() {
            return Err(has_ended(self.pid));
        }
        result
    }

    fn refused(&self, why: &str) -> Error {
        Error::Refused(format!("process {}, {why}", self.pid))
    }
}

impl Module {
    /// The name for people to read, or the address when there is no name.
    pub fn label(&self) -> String {
        let address = || format!("module at {:#x}", self.base);
        self.name.clone().unwrap_or_else(address)
    }
}

/// The module that holds an address.
pub fn module_at(modules: &[Module], at: u64) -> Option<&Module> {
    modules
        .iter()
        .find(|m| at.checked_sub(m.base).is_some_and(|offset| offset < m.size))
}

/// The module that is the same build as a file. The name of the file only decides between several of them, because the
/// file can be a copy with another name.
pub fn find_build<'a>(modules: &'a [Module], name: &str, build: &Build) -> Result<&'a Module> {
    let name = base_name(name);
    let named = |m: &&Module| m.name.as_ref().is_some_and(|n| same_name(n, name));
    let mut same = modules.iter().filter(|m| m.build.as_ref() == Some(build));
    let mut same_named = same.clone().filter(named);
    let refused = |why: String| Err(Error::Refused(why));
    let shown = printable(name);
    match (same.next(), same.next()) {
        (Some(module), None) => return Ok(module),
        (Some(_), Some(_)) => {
            return match (same_named.next(), same_named.next()) {
                (Some(module), None) => Ok(module),
                _ => refused(format!(
                    "the process loaded {} modules of the same build as {shown}, and the name doesn't tell which one to use",
                    same.count() + 2
                )),
            };
        }
        _ => {}
    }
    match modules.iter().find(named).map(|m| (m, m.build)) {
        Some((_, Some(other))) => refused(format!(
            "the process has another build of {shown} loaded, with {}. Pass the file that the program loaded",
            other.differences(build)
        )),
        Some((Module { base, size: 0, .. }, None)) => refused(format!(
            "the process has {shown} in its list of modules, but there is no image of a file at its address, {base:#x}, so something else took its place"
        )),
        Some((_, None)) => refused(format!(
            "the process has {shown} loaded, but its header in memory isn't valid, so its build can't be compared with the file"
        )),
        None => {
            let nameless = |m: &&Module| m.name.is_none() && m.size != 0;
            let nameless = modules.iter().filter(nameless).count();
            refused(match nameless {
                0 => format!("{shown} isn't loaded in the process"),
                _ => format!(
                    "{shown} isn't loaded in the process, or it is another build and one of the modules without a name ({nameless})"
                ),
            })
        }
    }
}

/// Runs of bytes that differ between the code of the file, already laid out for the address `at`, and the code of the
/// process at the same address. Bytes inside `skip` don't count, such as import slots that sit in a code section.
pub fn code_changes<'a>(
    at: u64,
    file: &'a [u8],
    memory: &'a [u8],
    skip: &[Range<u64>],
) -> impl Iterator<Item = Change<'a>> + use<'a> {
    let len = file.len().min(memory.len());
    let offset = |address: u64| usize::try_from(address.saturating_sub(at)).unwrap_or(usize::MAX);
    let mut skip: Vec<Range<usize>> = skip
        .iter()
        .map(|r| offset(r.start).min(len)..offset(r.end).min(len))
        .filter(|r| !r.is_empty())
        .collect();
    skip.sort_unstable_by_key(|r| r.start);
    // A last empty range makes the end of the code the end of a run too
    skip.push(len..len);
    let mut skip = skip.into_iter().peekable();
    let mut from = 0;
    std::iter::from_fn(move || {
        while let Some(gap) = skip.peek() {
            let part = from..gap.start.max(from);
            if let Some(found) = first_change(&file[part.clone()], &memory[part]) {
                let found = from + found.start..from + found.end;
                from = found.end;
                return Some(Change {
                    at: at.wrapping_add(found.start as u64),
                    file: &file[found.clone()],
                    memory: &memory[found],
                });
            }
            from = from.max(gap.end);
            skip.next();
        }
        None
    })
}

/// The first run of differences between two slices of the same length.
fn first_change(old: &[u8], new: &[u8]) -> Option<Range<usize>> {
    // Whole pages compare much faster than bytes, and almost all of them are equal
    let pages = old.chunks(PAGE as usize).zip(new.chunks(PAGE as usize));
    let equal = pages.take_while(|(a, b)| a == b).count() * PAGE as usize;
    let (old, new) = (old.get(equal..)?, new.get(equal..)?);
    let start = old.iter().zip(new).position(|(a, b)| a != b)?;
    let mut end = start + 1;
    for (i, (a, b)) in old.iter().zip(new).enumerate().skip(end) {
        if a != b {
            end = i + 1;
        } else if i + 1 - end == APART {
            break;
        }
    }
    Some(equal + start..equal + end)
}

/// The highest multiple of `align` inside `within` that starts `size` free bytes. The regions come in order.
fn highest_gap(
    regions: impl Iterator<Item = std::result::Result<Region, String>>,
    size: u64,
    align: u64,
    within: &Range<u64>,
) -> std::result::Result<Option<u64>, String> {
    let fit = |start: u64, end: u64| {
        let at = end.checked_sub(size)?;
        let at = at - at.checked_rem(align)?;
        (size > 0 && at >= start).then_some(at)
    };
    let mut best = None;
    let mut start = within.start;
    for (count, region) in regions.enumerate() {
        if count == MAX_REGIONS {
            return Err(too_many_regions());
        }
        let Region { range, access } = region?;
        if range.start >= within.end {
            break;
        }
        if access != Access::Free {
            best = fit(start, range.start).or(best);
            start = start.max(range.end);
        }
    }
    Ok(fit(start, within.end).or(best))
}

fn too_many_regions() -> String {
    format!("its memory has more than {MAX_REGIONS} ranges")
}

/// The parts of a range with the access that is wanted, joined where they touch. The regions come in order.
fn parts(
    regions: impl Iterator<Item = std::result::Result<Region, String>>,
    within: &Range<u64>,
    wanted: fn(Access) -> bool,
) -> std::result::Result<Vec<Range<u64>>, String> {
    let mut parts: Vec<Range<u64>> = Vec::new();
    for (count, region) in regions.enumerate() {
        if count == MAX_REGIONS {
            return Err(too_many_regions());
        }
        let Region { range, access } = region?;
        if range.start >= within.end {
            break;
        }
        let part = range.start.max(within.start)..range.end.min(within.end);
        if !wanted(access) || part.is_empty() {
            continue;
        }
        match parts.last_mut() {
            Some(last) if last.end == part.start => last.end = part.end,
            _ => parts.push(part),
        }
    }
    Ok(parts)
}

/// What a range has. A part without memory decides, wherever it is, as in `VirtualProtect`. The regions come in order,
/// and what no region covers is free.
fn holds(
    regions: impl Iterator<Item = std::result::Result<Region, String>>,
    within: &Range<u64>,
    late: &dyn Fn() -> bool,
) -> std::result::Result<Holds, String> {
    let (mut next, mut found) = (within.start, Holds::Memory { writable: true });
    for (count, region) in regions.enumerate() {
        if next >= within.end {
            return Ok(found);
        }
        if count == MAX_REGIONS {
            return Err(too_many_regions());
        }
        if late() {
            return Err("there was no time for all of it, raise --max-seconds".into());
        }
        let Region { range, access } = region?;
        if range.end <= next {
            continue;
        }
        if range.start > next {
            break;
        }
        match (access, found) {
            (Access::Free, _) => break,
            (Access::Empty(why), _) => return Ok(Holds::Nothing { at: next, why }),
            (Access::Closed(why), Holds::Memory { .. }) => found = Holds::Closed { at: next, why },
            (Access::Read, Holds::Memory { .. }) => found = Holds::Memory { writable: false },
            _ => {}
        }
        next = range.end;
    }
    if next < within.end {
        let (at, why) = (next, NO_MEMORY);
        found = Holds::Nothing { at, why };
    }
    Ok(found)
}

/// Checks that every byte of a range can be read, and gives the parts that the program can also write to. The regions
/// come in order, and what no region covers is free.
fn readable(
    regions: impl Iterator<Item = std::result::Result<Region, String>>,
    at: u64,
    size: usize,
) -> std::result::Result<Vec<Range<u64>>, Hole> {
    let hole = |at: u64, why: &str| {
        Err(Hole {
            at,
            why: why.into(),
        })
    };
    let Some(end) = at.checked_add(size as u64) else {
        return hole(at, "the range goes past the last address");
    };
    let (mut next, mut writable) = (at, Vec::new());
    for region in regions {
        if next >= end {
            break;
        }
        let Region { range, access } = region.map_err(|why| Hole { at: next, why })?;
        if range.end <= next {
            continue;
        }
        if range.start > next {
            break;
        }
        match access {
            Access::Free => break,
            Access::Closed(why) | Access::Empty(why) => return hole(next, why),
            Access::Read => {}
            Access::Write => writable.push(next..range.end.min(end)),
        }
        next = range.end;
    }
    if next < end {
        return hole(next, NO_MEMORY);
    }
    Ok(writable)
}

impl Build {
    /// Reads the header of a file.
    pub fn of_file(data: &[u8]) -> Result<Self> {
        let mut read = |at: u64, into: &mut [u8]| {
            let from = usize::try_from(at).ok().and_then(|at| data.get(at..));
            let from = from.and_then(|rest| rest.get(..into.len()));
            from.map(|bytes| into.copy_from_slice(bytes)).is_some()
        };
        Self::read(&mut read).ok_or_else(|| {
            Error::Refused("this is not a valid PE file, its headers can't be read".into())
        })
    }

    /// Reads the header through `read`, which fills a buffer from an offset or answers false.
    fn read(read: &mut dyn FnMut(u64, &mut [u8]) -> bool) -> Option<Self> {
        let mut dos = [0; 64];
        if !read(0, &mut dos) || !dos.starts_with(b"MZ") {
            return None;
        }
        // The signature, the file header and the optional header up to the size of the image
        let mut pe = [0; 84];
        let at = u32::from_le_bytes(*dos.last_chunk()?);
        if !read(at.into(), &mut pe) || !pe.starts_with(b"PE\0\0") {
            return None;
        }
        let half = |at: usize| Some(u16::from_le_bytes(*pe.get(at..)?.first_chunk()?));
        let word = |at: usize| Some(u32::from_le_bytes(*pe.get(at..)?.first_chunk()?));
        if !matches!(half(24)?, 0x10B | 0x20B) {
            return None;
        }
        Some(Self {
            machine: half(4)?,
            stamp: word(8)?,
            size: word(80)?,
            entry: word(40)?,
        })
    }

    /// Names of the fields that differ, for a message.
    fn differences(&self, other: &Self) -> String {
        let fields = [
            (self.machine != other.machine, "another machine"),
            (self.stamp != other.stamp, "another time stamp"),
            (self.size != other.size, "another image size"),
            (self.entry != other.entry, "another entry point"),
        ];
        let names: Vec<&str> = fields.iter().filter(|f| f.0).map(|f| f.1).collect();
        match names.split_last() {
            Some((last, [])) => last.to_string(),
            Some((last, rest)) => format!("{} and {last}", rest.join(", ")),
            None => "the same header".into(),
        }
    }
}

/// The part of a path after the last slash of either kind.
fn base_name(path: &str) -> &str {
    path.rsplit(['\\', '/']).next().unwrap_or(path)
}

/// File names are compared as Windows does, without regard to case.
fn same_name(a: &str, b: &str) -> bool {
    a.to_lowercase() == b.to_lowercase()
}

/// A name for people to read, without what a terminal would obey.
fn printable(name: &str) -> String {
    let shown = |c: char| if c.is_control() { '?' } else { c };
    name.chars().map(shown).collect()
}

fn modules_failed(why: &str) -> Error {
    Error::Refused(format!("the modules can't be listed, {why}"))
}

fn modules_late() -> Error {
    modules_failed("there was no time for all of them, raise --max-seconds")
}

fn no_process(pid: u32) -> Error {
    Error::Refused(format!("there is no process {pid}"))
}

fn has_ended(pid: u32) -> Error {
    Error::Refused(format!("process {pid} has ended"))
}

fn other_user(pid: u32) -> Error {
    Error::Refused(format!(
        "process {pid} belongs to another user, and only the processes of the user that runs pe-emu can be read"
    ))
}

fn other_program(pid: u32, runs: &str, program: &str) -> Error {
    let (runs, program) = (printable(runs), printable(program));
    Error::Refused(format!(
        "process {pid} runs {runs} and not {program}. Check the number, or name the program with --process if it is the one to read"
    ))
}

#[cfg(test)]
mod tests;
