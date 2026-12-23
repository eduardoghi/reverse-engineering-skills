//! Reads a process through `/proc`, without `ptrace` and without unsafe code.
//!
//! The folder of the process is opened once, and everything else is opened through that folder. When the process ends,
//! the folder leads nowhere, even if another process gets the same number.

use std::fs::File;
use std::io::{self, BufRead, BufReader, ErrorKind, Read};
use std::ops::Range;
use std::os::fd::AsRawFd;
use std::os::unix::fs::FileExt;

use super::proc::{Kept, Mapping, Status, denied, is_gone, is_over, modules, regions, runs};
use super::{
    Hole, MAX_REGIONS, Module, NOT_READ, Region, has_ended, modules_failed, modules_late,
    no_process, other_program, other_user, readable, too_many_regions,
};
use crate::{Error, Result};

/// A line of `maps` has a path of up to 4096 bytes, and a line break in it takes four.
const MAX_LINE: u64 = 32 << 10;
/// Enough of `status`, and of a command line to hold the path of the program.
const MAX_TEXT: u64 = 64 << 10;

pub struct System {
    folder: File,
    /// The memory that the process had when it was opened. After it runs another program, this reads nothing.
    memory: File,
    kept: Kept,
}

impl System {
    pub fn open(pid: u32, program: &str) -> Result<Self> {
        let own = std::fs::read("/proc/self/status").ok();
        let own = own.and_then(|text| Status::parse(&text)).ok_or_else(|| {
            Error::Refused("the user that runs pe-emu can't be known from /proc".into())
        })?;
        let [_, effective, ..] = own.users;
        Self::open_as(pid, program, effective)
    }

    /// Opens a process that has to belong to `user`.
    fn open_as(pid: u32, program: &str, user: u32) -> Result<Self> {
        let gone = |e: io::Error| {
            if is_gone(&e) {
                has_ended(pid)
            } else {
                Error::Refused(format!("process {pid} can't be identified, {e}"))
            }
        };
        let folder = File::open(format!("/proc/{pid}")).map_err(|e| match e.kind() {
            ErrorKind::NotFound => no_process(pid),
            _ => gone(e),
        })?;
        // Opened before the checks, so that they can't be about a program that ran before this memory. An error waits,
        // because the checks explain it better
        let memory = entry(&folder, "mem");
        let status = Status::parse(&text(&folder, "status").map_err(gone)?)
            .ok_or_else(|| Error::Refused(format!("the status of process {pid} isn't valid")))?;
        if status.process != pid {
            // The number of a thread also has a folder
            return Err(no_process(pid));
        }
        if status.users != [user; 4] {
            return Err(other_user(pid));
        }
        let comm = text(&folder, "comm").map_err(gone)?;
        let command = text(&folder, "cmdline").map_err(gone)?;
        if !runs(program, &command, &comm) {
            // The command line can hold anything, so the message has the name that the kernel keeps
            let name = String::from_utf8_lossy(comm.trim_ascii_end());
            return Err(other_program(pid, &name, program));
        }
        let memory = memory.map_err(|e| match e.kind() {
            // Until its parent collects it, a process that ended has a `mem` that belongs to root
            ErrorKind::PermissionDenied if !ended(&folder) => {
                let scope = std::fs::read_to_string("/proc/sys/kernel/yama/ptrace_scope");
                denied(pid, scope.ok().as_deref())
            }
            _ => has_ended(pid),
        })?;
        let system = Self {
            folder,
            memory,
            kept: Kept::default(),
        };
        if system.ended() {
            return Err(has_ended(pid));
        }
        Ok(system)
    }

    fn mappings(&self) -> impl Iterator<Item = std::result::Result<Mapping, String>> + '_ {
        let failed = |e: io::Error| format!("Linux doesn't describe its memory, {e}");
        let mut maps = Some(entry(&self.folder, "maps").map(BufReader::new));
        let mut line = Vec::new();
        std::iter::from_fn(move || {
            let mut reader = match maps.take()? {
                Ok(reader) => reader,
                Err(e) => return Some(Err(failed(e))),
            };
            line.clear();
            match (&mut reader).take(MAX_LINE).read_until(b'\n', &mut line) {
                Ok(0) => return None,
                Ok(_) => {}
                Err(e) => return Some(Err(failed(e))),
            }
            let mapping = Mapping::parse(&line);
            if mapping.is_some() {
                maps = Some(Ok(reader));
            }
            Some(mapping.ok_or_else(|| "a line of its maps can't be understood".into()))
        })
    }

    pub fn regions(
        &self,
        from: u64,
    ) -> impl Iterator<Item = std::result::Result<Region, String>> + '_ {
        self.kept
            .regions(from, |from| regions(self.mappings(), from))
    }

    pub fn keep_regions<T>(&self, work: impl FnOnce() -> T) -> T {
        self.kept.during(work)
    }

    /// `mem` also gives pages that the program itself can't read, such as the guard pages of Wine, so the protection
    /// is checked first. Reading it changes nothing in the process.
    pub fn read(&self, at: u64, into: &mut [u8]) -> std::result::Result<Vec<Range<u64>>, Hole> {
        let writable = readable(self.regions(at), at, into.len())?;
        let read = self.memory.read_exact_at(into, at);
        read.map(|()| writable).map_err(|_| Hole {
            at,
            why: NOT_READ.into(),
        })
    }

    /// Wine keeps them as Windows does, in a block whose address the system doesn't know.
    pub fn thread_slots(&self, _: bool) -> std::result::Result<u64, &'static str> {
        Err("only Windows gives the address of the block of a process")
    }

    pub fn modules(&self, late: &dyn Fn() -> bool) -> Result<Vec<Module>> {
        let failed = |why: String| modules_failed(&why);
        let mut mappings = Vec::new();
        for mapping in self.mappings() {
            let mut mapping = mapping.map_err(failed)?;
            if mappings.len() == MAX_REGIONS {
                return Err(failed(too_many_regions()));
            }
            if mapping.offset != 0 {
                mapping.file = None;
            }
            mappings.push(mapping);
        }
        // Without a read there is nothing more to find, so the rest of the search takes no time
        let mut over = false;
        let found = modules(&mappings, &mut |at, into| {
            over = over || late();
            !over && self.memory.read_exact_at(into, at).is_ok()
        });
        if over { Err(modules_late()) } else { found }
    }

    pub fn ended(&self) -> bool {
        ended(&self.folder)
    }
}

fn ended(folder: &File) -> bool {
    is_over(&entry(folder, "maps").and_then(|mut maps| maps.read(&mut [0])))
}

/// Opens a file of the process through its open folder.
fn entry(folder: &File, name: &str) -> io::Result<File> {
    File::open(format!("/proc/self/fd/{}/{name}", folder.as_raw_fd()))
}

fn text(folder: &File, name: &str) -> io::Result<Vec<u8>> {
    let mut text = Vec::new();
    entry(folder, name)?.take(MAX_TEXT).read_to_end(&mut text)?;
    Ok(text)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_process_of_another_user_is_refused() {
        let pid = std::process::id();
        let path = std::env::current_exe().expect("a path");
        let name = path.file_name().expect("a name").to_string_lossy();
        let own = Status::parse(&std::fs::read("/proc/self/status").expect("it reads"));
        let user = own.expect("a status").users[1];
        assert!(System::open_as(pid, &name, user).is_ok());
        let Err(Error::Refused(text)) = System::open_as(pid, &name, user.wrapping_add(1)) else {
            panic!("another user was accepted");
        };
        assert!(text.contains("belongs to another user"), "{text}");
    }
}
