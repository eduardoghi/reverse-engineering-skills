//! What Linux says about a process in `/proc`, for a Windows program under Wine. Plain functions over text and bytes,
//! so their tests run on every system.

use std::cell::{Cell, RefCell};
use std::io::{self, ErrorKind};
use std::ops::Range;
use std::rc::Rc;

use super::{
    Access, Build, FIRST, MAX_MODULES, MAX_REGIONS, Module, PAGE, Region, base_name, printable,
    same_name, too_many_regions,
};
use crate::{Error, Result};

/// What a file of a process that is already gone answers.
const ESRCH: i32 = 3;
/// End of the addresses of a program on x86-64.
const LAST: u64 = 0x7FFF_FFFF_F000;
/// Sections of one PE file. Wine stopped at 96 for a long time, and real files have far fewer.
const MAX_SECTIONS: u16 = 1024;
const EXECUTE: u32 = 0x2000_0000;
/// Windows and Wine only place an image at a multiple of this.
const ALIGNMENT: u64 = 0x1_0000;
/// Places where a header is looked for, more than any real program has.
const MAX_CANDIDATES: usize = 1 << 20;
/// Longest name that an export table can give to a module.
const MAX_NAME: u64 = 256;
/// Bytes of a process name that the kernel keeps in `comm`.
const COMM: usize = 15;

/// One line of `maps`.
#[derive(Debug, PartialEq, Eq)]
pub struct Mapping {
    pub range: Range<u64>,
    pub readable: bool,
    pub writable: bool,
    pub executable: bool,
    /// Place in the file where the mapping starts.
    pub offset: u64,
    /// Number of the file in its disk, or zero for memory without a file.
    pub inode: u64,
    /// Name of the file without the folder. Devices are left out.
    pub file: Option<String>,
    /// Memory of a device, where a read can have an effect.
    pub device: bool,
}

/// The lines of `status` that identify a process.
#[derive(Debug, PartialEq, Eq)]
pub struct Status {
    /// Number of the process, which is another one when the status is of a thread.
    pub process: u32,
    /// Real, effective, saved and file system user.
    pub users: [u32; 4],
}

impl Mapping {
    /// Reads a line such as `7f00-8f00 r-xp 00001000 08:01 42    /home/name/program.exe`.
    pub fn parse(line: &[u8]) -> Option<Self> {
        let line = line.strip_suffix(b"\n").unwrap_or(line);
        let mut fields = line.splitn(6, |b| *b == b' ');
        let mut field = || std::str::from_utf8(fields.next()?).ok();
        let (start, end) = field()?.split_once('-')?;
        let range = hex(start)?..hex(end)?;
        let access = field()?.as_bytes();
        let offset = hex(field()?)?;
        let (_device, inode) = (field()?, field()?.parse().ok()?);
        let path = String::from_utf8_lossy(fields.next().unwrap_or_default());
        let path = path.trim_start_matches(' ');
        // Shared memory without a file is also listed as a device, and some disks in memory are under /dev
        let shared = path.starts_with("/dev/zero");
        let disk = path.starts_with("/dev/shm/") || path.starts_with("/dev/hugepages/");
        let device = path.starts_with("/dev/") && !shared && !disk;
        // Names such as [heap] don't start with a slash
        let is_file = path.starts_with('/') && !shared && !device;
        let file = is_file.then(|| {
            let path = path.strip_suffix(" (deleted)").unwrap_or(path);
            // A line break is the only character that the kernel writes in another way
            let name = path.rsplit('/').next().unwrap_or(path);
            printable(&name.replace("\\012", "\n"))
        });
        (access.len() == 4 && !range.is_empty()).then_some(Self {
            range,
            readable: access.first() == Some(&b'r'),
            writable: access.get(1) == Some(&b'w'),
            executable: access.get(2) == Some(&b'x'),
            offset,
            inode,
            file,
            device,
        })
    }

    /// Wine takes every right from a guard page, so it is one more range that can't be read.
    pub fn region(&self) -> Region {
        Region {
            range: self.range.clone(),
            access: match (self.readable, self.writable) {
                _ if self.device => Access::Closed("it is the memory of a device"),
                (true, true) => Access::Write,
                (true, false) => Access::Read,
                (false, _) => Access::Closed("its protection doesn't allow it"),
            },
        }
    }

    /// Addresses where the header of a module can be.
    ///
    /// Wine maps the header from the file, or reads it into memory without a name when the disk doesn't allow the
    /// mapping. Linux joins such memory with what comes before it when both have the same rights, so read-only memory
    /// without a file can have a header in the middle.
    fn header_places(&self) -> impl Iterator<Item = u64> + use<> {
        let anonymous = self.inode == 0;
        let usable = self.readable && self.offset == 0 && (anonymous || self.file.is_some());
        let whole = anonymous && !self.writable && !self.executable;
        let Range { start, end } = self.range;
        let first = start.checked_next_multiple_of(ALIGNMENT);
        let places = std::iter::successors(first, |at| at.checked_add(ALIGNMENT));
        places
            .take_while(move |at| usable && *at < end && (whole || *at == start))
            .skip_while(|at| *at < FIRST)
    }
}

/// The ranges in use, from the one that holds an address on, and the end of the addresses. What is between them is free.
/// The page `[vsyscall]`, which every process lists, is past that end.
pub fn regions<E>(
    mappings: impl Iterator<Item = std::result::Result<Mapping, E>>,
    from: u64,
) -> impl Iterator<Item = std::result::Result<Region, E>> {
    let end = Region {
        range: LAST..u64::MAX,
        access: Access::Empty("the address is outside the ones of a program"),
    };
    mappings
        .filter(move |m| m.as_ref().map_or(true, |m| m.range.end > from))
        .take_while(|m| m.as_ref().map_or(true, |m| m.range.start < LAST))
        .map(|m| m.map(|m| m.region()))
        .chain([Ok(end)])
}

/// The regions of a process for many questions in a row. Linux writes the whole `maps` each time that it is read.
#[derive(Default)]
pub struct Kept {
    keeping: Cell<bool>,
    known: RefCell<Option<Rc<[Region]>>>,
}

impl Kept {
    /// Runs work during which the regions are read only once.
    pub fn during<T>(&self, work: impl FnOnce() -> T) -> T {
        self.keeping.set(true);
        let result = work();
        self.keeping.set(false);
        self.known.take();
        result
    }

    /// The regions from the one that holds an address on. `read` gives them, also from an address on.
    pub fn regions<'a, I>(
        &self,
        from: u64,
        read: impl FnOnce(u64) -> I,
    ) -> Box<dyn Iterator<Item = I::Item> + 'a>
    where
        I: Iterator<Item = std::result::Result<Region, String>> + 'a,
    {
        if !self.keeping.get() {
            return Box::new(read(from));
        }
        let known = self.known.borrow().clone();
        let known = known.map_or_else(
            || {
                let all = read(0).take(MAX_REGIONS + 1);
                let all: Rc<[Region]> = all.collect::<std::result::Result<_, _>>()?;
                if all.len() > MAX_REGIONS {
                    return Err(too_many_regions());
                }
                self.known.replace(Some(Rc::clone(&all)));
                Ok(all)
            },
            Ok,
        );
        match known {
            Ok(known) => {
                let first = known.partition_point(|region| region.range.end <= from);
                Box::new((first..known.len()).map(move |index| Ok(known[index].clone())))
            }
            Err(e) => Box::new(std::iter::once(Err(e))),
        }
    }
}

/// Whether the first read of the `maps` of a process says that it ended. One that ended has no memory, even while its
/// parent hasn't collected it. Without the right to read there is an error, and the process goes on.
pub fn is_over(first: &io::Result<usize>) -> bool {
    match first {
        Ok(size) => *size == 0,
        Err(e) => is_gone(e),
    }
}

/// Whether an error of a file in the folder of a process says that there is no process.
pub fn is_gone(e: &io::Error) -> bool {
    e.kind() == ErrorKind::NotFound || e.raw_os_error() == Some(ESRCH)
}

fn hex(text: &str) -> Option<u64> {
    // from_str_radix also takes a sign
    let digits = text.bytes().all(|b| b.is_ascii_hexdigit());
    digits.then(|| u64::from_str_radix(text, 16).ok())?
}

/// The PE files that Wine loaded, from the mappings in order and a function that fills a buffer from an address. The
/// header in memory decides, because a mapping may not have the name of the file.
///
/// A program can also map a PE file only to read it. That copy has the same header and name, but where the header puts
/// a code section there is no executable memory, or it is the one of another file.
pub fn modules(mappings: &[Mapping], read: Reader) -> Result<Vec<Module>> {
    // End of the mappings without a gap from each one on, so that a size from a header is checked in one step
    let mut ends: Vec<u64> = mappings.iter().map(|m| m.range.end).collect();
    for i in (1..mappings.len()).rev() {
        if mappings[i - 1].range.end == mappings[i].range.start {
            ends[i - 1] = ends[i];
        }
    }
    let executable = |at: u64, inode: u64| {
        let index = mappings.partition_point(|m| m.range.end <= at);
        let mapping = mappings.get(index).filter(|m| m.range.contains(&at));
        mapping.is_some_and(|m| m.executable && (m.inode == 0 || m.inode == inode))
    };
    let refused = |what: &str, most: usize| {
        Err(Error::Refused(format!(
            "the modules can't be listed, there are more than {most} {what}"
        )))
    };
    let places = mappings
        .iter()
        .zip(ends)
        .flat_map(|(mapping, end)| mapping.header_places().map(move |at| (mapping, at, end)));
    let mut found = Vec::new();
    for (count, (mapping, base, end)) in places.enumerate() {
        if count == MAX_CANDIDATES {
            return refused("places to look at", MAX_CANDIDATES);
        }
        let mut read = |offset: u64, into: &mut [u8]| {
            let at = base.checked_add(offset);
            at.is_some_and(|at| read(at, into))
        };
        let Some(build) = Build::read(&mut read) else {
            continue;
        };
        let size = u64::from(build.size).next_multiple_of(PAGE);
        if size == 0 || size > end - base {
            continue;
        }
        let code = code_sections(&mut read).unwrap_or_default();
        let loaded = |rva: &u64| *rva < size && executable(base + rva, mapping.inode);
        if !code.iter().any(loaded) {
            continue;
        }
        if found.len() == MAX_MODULES {
            return refused("of them", MAX_MODULES);
        }
        let name = mapping.file.clone();
        found.push(Module {
            base,
            size,
            name: name.or_else(|| export_name(&mut read, size)),
            build: Some(build),
        });
    }
    Ok(found)
}

type Reader<'a> = &'a mut dyn FnMut(u64, &mut [u8]) -> bool;

fn half(read: Reader, at: u64) -> Option<u16> {
    let mut bytes = [0; 2];
    read(at, &mut bytes).then(|| u16::from_le_bytes(bytes))
}

fn word(read: Reader, at: u64) -> Option<u64> {
    let mut bytes = [0; 4];
    read(at, &mut bytes).then(|| u32::from_le_bytes(bytes).into())
}

/// Offsets in memory of the sections that a header, already checked, marks as executable.
fn code_sections(read: Reader) -> Option<Vec<u64>> {
    let pe = word(read, 0x3C)?;
    let count = half(read, pe + 6)?.min(MAX_SECTIONS);
    let at = pe + 24 + u64::from(half(read, pe + 20)?);
    let mut table = vec![0; usize::from(count) * 40];
    if !read(at, &mut table) {
        return None;
    }
    let field = |section: &[u8; 40], at: usize| {
        let bytes = section.get(at..).and_then(|rest| rest.first_chunk());
        bytes.map_or(0, |b| u32::from_le_bytes(*b))
    };
    let (sections, _) = table.as_chunks::<40>();
    let code = sections.iter().filter(|s| field(s, 36) & EXECUTE != 0);
    Some(code.map(|s| field(s, 12).into()).collect())
}

/// The name that the export table of an image gives to it.
fn export_name(read: Reader, size: u64) -> Option<String> {
    let optional = word(read, 0x3C)? + 24;
    let directories = if half(read, optional)? == 0x20B {
        optional + 108
    } else {
        optional + 92
    };
    if word(read, directories)? == 0 {
        return None;
    }
    let table = word(read, directories + 4)?;
    if table == 0 || table >= size {
        return None;
    }
    let at = word(read, table + 12)?;
    let mut name = vec![0; size.checked_sub(at)?.min(MAX_NAME) as usize];
    if at == 0 || !read(at, &mut name) {
        return None;
    }
    let end = name.iter().position(|b| *b == 0)?;
    let name = String::from_utf8_lossy(&name[..end]);
    let name = printable(base_name(&name));
    (!name.is_empty()).then_some(name)
}

impl Status {
    /// The kernel escapes a line break in the name of the process, so each line here is its own.
    pub fn parse(text: &[u8]) -> Option<Self> {
        let field = |name: &str| {
            let mut lines = text.split(|b| *b == b'\n');
            let value = lines.find_map(|line| line.strip_prefix(name.as_bytes()))?;
            std::str::from_utf8(value).ok()
        };
        let numbers = field("Uid:")?.split_ascii_whitespace().map(str::parse);
        let users: Vec<u32> = numbers.collect::<std::result::Result<_, _>>().ok()?;
        Some(Self {
            process: field("Tgid:")?.trim().parse().ok()?,
            users: users.try_into().ok()?,
        })
    }
}

/// Whether a process runs a program, by its command line and its name in the kernel.
///
/// Wine puts the path of the Windows program first in the command line and its name in `comm`, which only has room for
/// 15 bytes and changes when the program names its main thread. So `comm` only counts when the command line doesn't
/// name a Windows program, which happens when Wine can't rewrite it.
pub fn runs(program: &str, command: &[u8], comm: &[u8]) -> bool {
    let first = command.split(|b| *b == 0).next().unwrap_or_default();
    let first = String::from_utf8_lossy(first);
    let first = base_name(&first);
    if same_name(first, program) {
        return true;
    }
    let program = program.as_bytes();
    let comm = comm.strip_suffix(b"\n").unwrap_or(comm);
    !first.to_lowercase().ends_with(".exe")
        && comm.eq_ignore_ascii_case(program.get(..COMM).unwrap_or(program))
}

/// Why the kernel refused to open the memory of a process of the same user. `scope` is the text of
/// `/proc/sys/kernel/yama/ptrace_scope`, when the kernel has it.
pub fn denied(pid: u32, scope: Option<&str>) -> Error {
    let setting = |means: &str| {
        let scope = scope.unwrap_or_default().trim();
        format!("the setting kernel.yama.ptrace_scope is {scope}, {means}")
    };
    let why = match scope.map(str::trim) {
        Some("1") => setting(
            "so a program can only read the ones that it started. With 0, any program of a user can read the other programs of the same user. Whoever manages this computer decides whether to change it",
        ),
        Some("2") => setting(
            "so only programs with special rights can read others. Whoever manages this computer decides whether to change it",
        ),
        Some("3") => setting("so no program can read another until the computer restarts"),
        _ => "the process doesn't allow it, or a container or a security module of the system forbids it".into(),
    };
    Error::Refused(format!("Linux refused to read process {pid}, {why}"))
}
