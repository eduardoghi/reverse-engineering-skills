//! Reads a process through the Windows API, declared here by hand.
//!
//! The handle carries only the rights to query and to read, so the system itself refuses anything else through it. No
//! privilege is enabled. The addresses of the other process travel as numbers, because they mean nothing here.

// The calls into Windows need it. Nothing outside this file does
#![allow(unsafe_code)]

use std::collections::BTreeMap;
use std::ffi::c_void;
use std::io;
use std::ops::Range;
use std::os::windows::io::{AsRawHandle, FromRawHandle, OwnedHandle, RawHandle};
use std::ptr;

use super::{
    Access, Build, Hole, MAX_MODULES, Module, NOT_READ, Region, base_name, has_ended,
    modules_failed, modules_late, no_process, other_program, other_user, printable, readable,
    same_name, tables,
};
use crate::{Error, Result};

const PROCESS_VM_READ: u32 = 0x0010;
const PROCESS_QUERY_INFORMATION: u32 = 0x0400;
const TOKEN_QUERY: u32 = 0x0008;
const TOKEN_USER: i32 = 1;
const LIST_MODULES_ALL: u32 = 3;
/// The exit code of a process that is running. A program can end with this number, and then it looks alive, with messages
/// about its memory and not about its end. Only waiting on the handle tells, which needs the `SYNCHRONIZE` right.
const STILL_ACTIVE: u32 = 259;

const MEM_COMMIT: u32 = 0x1000;
const MEM_FREE: u32 = 0x1_0000;
const MEM_IMAGE: u32 = 0x100_0000;
const PAGE_NOACCESS: u32 = 0x01;
/// PAGE_READWRITE, PAGE_WRITECOPY and the same two with execution.
const CAN_WRITE: u32 = 0x04 | 0x08 | 0x40 | 0x80;
const PAGE_GUARD: u32 = 0x100;

const ERROR_ACCESS_DENIED: i32 = 5;
const ERROR_INVALID_PARAMETER: i32 = 87;

/// Longest path that Windows has, in UTF-16 units.
const MAX_PATH: usize = 0x8000;

/// `MEMORY_BASIC_INFORMATION` of a 64-bit process, which also describes the memory of a 32-bit one.
#[repr(C)]
#[derive(Default)]
struct MemoryInfo {
    base: u64,
    allocation: u64,
    first_protection: u32,
    partition: u16,
    size: u64,
    state: u32,
    protection: u32,
    kind: u32,
}

#[link(name = "kernel32")]
unsafe extern "system" {
    safe fn GetCurrentProcess() -> RawHandle;
    safe fn OpenProcess(access: u32, inherit: i32, pid: u32) -> RawHandle;
    fn GetProcessId(process: RawHandle) -> u32;
    fn GetExitCodeProcess(process: RawHandle, code: *mut u32) -> i32;
    fn QueryFullProcessImageNameW(
        process: RawHandle,
        flags: u32,
        name: *mut u16,
        size: *mut u32,
    ) -> i32;
    fn VirtualQueryEx(process: RawHandle, at: usize, info: *mut MemoryInfo, size: usize) -> usize;
    fn ReadProcessMemory(
        process: RawHandle,
        at: usize,
        into: *mut c_void,
        size: usize,
        done: *mut usize,
    ) -> i32;
    fn K32EnumProcessModulesEx(
        process: RawHandle,
        modules: *mut usize,
        size: u32,
        needed: *mut u32,
        filter: u32,
    ) -> i32;
    fn K32GetMappedFileNameW(process: RawHandle, at: usize, name: *mut u16, size: u32) -> u32;
}

#[link(name = "ntdll")]
unsafe extern "system" {
    fn NtQueryInformationProcess(
        process: RawHandle,
        class: i32,
        into: *mut usize,
        size: u32,
        needed: *mut u32,
    ) -> i32;
}

#[link(name = "advapi32")]
unsafe extern "system" {
    fn OpenProcessToken(process: RawHandle, access: u32, token: *mut RawHandle) -> i32;
    fn GetTokenInformation(
        token: RawHandle,
        class: i32,
        into: *mut c_void,
        size: u32,
        needed: *mut u32,
    ) -> i32;
}

pub struct System {
    handle: OwnedHandle,
}

impl System {
    pub fn open(pid: u32, program: &str) -> Result<Self> {
        let user = user_of(GetCurrentProcess()).map_err(|e| {
            Error::Refused(format!("the user that runs pe-emu can't be known, {e}"))
        })?;
        Self::open_as(pid, program, &user)
    }

    /// Opens a process that has to belong to `user`, a SID.
    fn open_as(pid: u32, program: &str, user: &[u8]) -> Result<Self> {
        let failed = |what: &str, e: io::Error| {
            Error::Refused(format!("{what} of process {pid} can't be read, {e}"))
        };
        let handle = OpenProcess(PROCESS_QUERY_INFORMATION | PROCESS_VM_READ, 0, pid);
        if handle.is_null() {
            return Err(not_opened(pid, &io::Error::last_os_error()));
        }
        // SAFETY: OpenProcess returned this handle, nothing else has it, and it is closed with CloseHandle
        let system = Self {
            handle: unsafe { OwnedHandle::from_raw_handle(handle) },
        };
        // Windows ignores the two lowest bits of the number, so 1001 opens process 1000
        // SAFETY: the handle is open while `system` lives
        if unsafe { GetProcessId(system.raw()) } != pid {
            return Err(no_process(pid));
        }
        let owner = user_of(system.raw()).map_err(|e| failed("the user", e))?;
        if owner != user {
            return Err(other_user(pid));
        }
        if system.ended() {
            return Err(has_ended(pid));
        }
        let path = system.program().map_err(|e| failed("the program", e))?;
        if !same_name(base_name(&path), program) {
            return Err(other_program(pid, base_name(&path), program));
        }
        Ok(system)
    }

    fn raw(&self) -> RawHandle {
        self.handle.as_raw_handle()
    }

    /// Path of the program, as the kernel keeps it.
    fn program(&self) -> io::Result<String> {
        let mut name = vec![0u16; MAX_PATH];
        let mut size = MAX_PATH as u32;
        // SAFETY: `name` has room for `size` units, and Windows writes at most that and the new size
        let done =
            unsafe { QueryFullProcessImageNameW(self.raw(), 0, name.as_mut_ptr(), &mut size) };
        if done == 0 {
            return Err(io::Error::last_os_error());
        }
        name.truncate(size as usize);
        Ok(String::from_utf16_lossy(&name))
    }

    pub fn ended(&self) -> bool {
        let mut code = STILL_ACTIVE;
        // SAFETY: the handle is open, and `code` is a variable of this function
        let done = unsafe { GetExitCodeProcess(self.raw(), &mut code) };
        done != 0 && code != STILL_ACTIVE
    }

    /// What Windows says about the pages from an address on, `None` past the addresses of the process.
    fn query(&self, at: u64) -> io::Result<Option<MemoryInfo>> {
        let mut info = MemoryInfo::default();
        let size = size_of::<MemoryInfo>();
        // SAFETY: `info` has the layout and the size that the call is told
        let got = unsafe { VirtualQueryEx(self.raw(), at as usize, &mut info, size) };
        if got == size {
            return Ok(Some(info));
        }
        let error = io::Error::last_os_error();
        match error.raw_os_error() {
            Some(ERROR_INVALID_PARAMETER) => Ok(None),
            _ => Err(error),
        }
    }

    /// Every range from the one that holds an address to the end of the address space.
    pub fn regions(
        &self,
        from: u64,
    ) -> impl Iterator<Item = std::result::Result<Region, String>> + '_ {
        let mut next = Some(from);
        std::iter::from_fn(move || {
            let at = next.take()?;
            let info = match self.query(at) {
                Ok(Some(info)) => info,
                // The end of the address space, which is not free memory
                Ok(None) => {
                    return Some(Ok(Region {
                        range: at..u64::MAX,
                        access: Access::Empty("the address is outside the ones of a program"),
                    }));
                }
                Err(e) => return Some(Err(format!("Windows doesn't describe its memory, {e}"))),
            };
            let end = info.base.saturating_add(info.size);
            next = (end > at).then_some(end);
            Some(Ok(Region {
                range: info.base..end,
                access: info.access(),
            }))
        })
    }

    /// Windows only looks at the pages that it is asked about, so there is nothing to save.
    pub fn keep_regions<T>(&self, work: impl FnOnce() -> T) -> T {
        work()
    }

    /// The protection of every page is asked first, and nothing is read when one of them can't be. Windows documents
    /// that a system call that touches a guard page takes the guard away, which would change the process and could break
    /// the growth of a stack. `ReadProcessMemory` fails there without that effect in current versions, and this
    /// doesn't depend on it.
    ///
    /// The process could still set a guard between the question and the read. Only pausing it would close that gap.
    pub fn read(&self, at: u64, into: &mut [u8]) -> std::result::Result<Vec<Range<u64>>, Hole> {
        let writable = readable(self.regions(at), at, into.len())?;
        let mut done = 0;
        // SAFETY: `into` is writable memory of this size, and `done` is a variable of this function. The address
        // belongs to the other process, and Windows checks it there
        let read = unsafe {
            ReadProcessMemory(
                self.raw(),
                at as usize,
                into.as_mut_ptr().cast(),
                into.len(),
                &mut done,
            )
        };
        if read == 0 || done != into.len() {
            return Err(Hole {
                at,
                why: NOT_READ.into(),
            });
        }
        Ok(writable)
    }

    /// The loader of the process says which modules there are, 32-bit and 64-bit ones. That list is in memory that the
    /// process can change, so the size and the name come from the kernel, which knows the image that is mapped there. An
    /// entry without an image has no size and no build, and only its name comes from the list.
    pub fn modules(&self, late: &dyn Fn() -> bool) -> Result<Vec<Module>> {
        let failed = |why: String| modules_failed(&why);
        let mut bases = vec![0usize; MAX_MODULES];
        let size = size_of_val(&bases[..]) as u32;
        let mut needed = 0;
        // SAFETY: `bases` has `size` bytes of room, and `needed` is a variable of this function
        let done = unsafe {
            K32EnumProcessModulesEx(
                self.raw(),
                bases.as_mut_ptr(),
                size,
                &mut needed,
                LIST_MODULES_ALL,
            )
        };
        if done == 0 {
            let error = io::Error::last_os_error();
            return Err(failed(format!(
                "the process may still be starting, {error}"
            )));
        }
        if needed > size {
            return Err(failed(format!("there are more than {MAX_MODULES}")));
        }
        bases.truncate(needed as usize / size_of::<usize>());
        bases.sort_unstable();
        bases.dedup();
        let mut modules = Vec::with_capacity(bases.len());
        for base in bases {
            if late() {
                return Err(modules_late());
            }
            modules.push(self.module(base as u64));
        }
        let empty = |m: &&mut Module| m.size == 0;
        let wanted: Vec<u64> = modules.iter_mut().filter(empty).map(|m| m.base).collect();
        let mut names = self.listed_names(&wanted, late);
        if late() {
            return Err(modules_late());
        }
        for module in modules.iter_mut().filter(empty) {
            module.name = names.remove(&module.base);
        }
        Ok(modules)
    }

    /// Address of the process block, the one of 64 bits that every process has or the one of its 32-bit program.
    fn block(&self, x64: bool) -> Option<u64> {
        // PROCESS_BASIC_INFORMATION has the address in the second of six words. ProcessWow64Information is only the
        // address, or zero
        let (class, size, index) = if x64 { (0, 6, 1) } else { (26, 1, 0) };
        let mut info = [0usize; 6];
        // SAFETY: `info` has room for the bytes that the call is told, and the size that it needed isn't asked for
        let status = unsafe {
            NtQueryInformationProcess(
                self.raw(),
                class,
                info.as_mut_ptr(),
                (size * size_of::<usize>()) as u32,
                ptr::null_mut(),
            )
        };
        let address = info.get(index).copied().filter(|at| *at != 0);
        address.filter(|_| status == 0).map(|at| at as u64)
    }

    pub fn thread_slots(&self, x64: bool) -> std::result::Result<u64, &'static str> {
        let mut read = |at: u64, into: &mut [u8]| self.read(at, into).is_ok();
        let block = self.block(x64);
        block
            .and_then(|block| tables::thread_slots(&mut read, block, x64))
            .ok_or("Windows doesn't give the block of the process")
    }

    /// Names that the loader gives to the modules at some addresses. A 32-bit process has a list for each of its loaders.
    fn listed_names(&self, wanted: &[u64], late: &dyn Fn() -> bool) -> BTreeMap<u64, String> {
        let mut read = |at: u64, into: &mut [u8]| !late() && self.read(at, into).is_ok();
        let mut found = BTreeMap::new();
        for x64 in [true, false] {
            if let Some(block) = self.block(x64).filter(|_| found.len() < wanted.len()) {
                found.append(&mut tables::names(&mut read, block, x64, wanted));
            }
        }
        found
    }

    fn module(&self, base: u64) -> Module {
        let mut end = base;
        // Each step goes to a higher address, so it ends at the end of the image
        while let Ok(Some(info)) = self.query(end) {
            let next = info.base.saturating_add(info.size);
            if info.allocation != base || info.kind != MEM_IMAGE || next <= end {
                break;
            }
            end = next;
        }
        if end == base {
            return Module {
                base,
                size: 0,
                name: None,
                build: None,
            };
        }
        let mut read = |offset: u64, into: &mut [u8]| {
            let at = base.checked_add(offset);
            at.is_some_and(|at| self.read(at, into).is_ok())
        };
        Module {
            base,
            size: end - base,
            name: self.file_name(base),
            build: Build::read(&mut read),
        }
    }

    /// Name of the file that is mapped at an address, when Windows tells it.
    fn file_name(&self, at: u64) -> Option<String> {
        let mut name = vec![0u16; MAX_PATH];
        // SAFETY: `name` has room for the number of units that the call is told
        let size = unsafe {
            K32GetMappedFileNameW(
                self.raw(),
                at as usize,
                name.as_mut_ptr(),
                name.len() as u32,
            )
        };
        name.truncate(size as usize);
        let path = String::from_utf16_lossy(&name);
        (!path.is_empty()).then(|| printable(base_name(&path)))
    }
}

/// Why Windows gave no handle to a process.
fn not_opened(pid: u32, error: &io::Error) -> Error {
    match error.raw_os_error() {
        Some(ERROR_INVALID_PARAMETER) => no_process(pid),
        Some(ERROR_ACCESS_DENIED) => Error::Refused(format!(
            "Windows doesn't let this user read process {pid}. It belongs to another user, is protected, or runs with more rights than pe-emu"
        )),
        _ => Error::Refused(format!("process {pid} can't be opened, {error}")),
    }
}

impl MemoryInfo {
    fn access(&self) -> Access {
        match self.state {
            MEM_FREE => Access::Free,
            MEM_COMMIT if self.protection & PAGE_GUARD != 0 => Access::Closed("it is a guard page"),
            MEM_COMMIT if self.protection & 0xFF == PAGE_NOACCESS => {
                Access::Closed("its protection doesn't allow it")
            }
            MEM_COMMIT if self.protection & CAN_WRITE != 0 => Access::Write,
            MEM_COMMIT => Access::Read,
            _ => Access::Empty("the memory is reserved and not in use"),
        }
    }
}

/// SID of the user that a process runs as.
fn user_of(process: RawHandle) -> io::Result<Vec<u8>> {
    let mut token = ptr::null_mut();
    // SAFETY: the caller has the process open, and `token` is a variable of this function
    if unsafe { OpenProcessToken(process, TOKEN_QUERY, &mut token) } == 0 {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: OpenProcessToken returned this handle, nothing else has it, and it is closed with CloseHandle
    let token = unsafe { OwnedHandle::from_raw_handle(token) };
    // Room for TOKEN_USER, which is a pointer and flags, with the longest SID, of 68 bytes. Words keep it aligned
    let mut buffer = [0u64; 16];
    let mut needed = 0;
    // SAFETY: `buffer` has the size that the call is told, and `needed` is a variable of this function
    let done = unsafe {
        GetTokenInformation(
            token.as_raw_handle(),
            TOKEN_USER,
            buffer.as_mut_ptr().cast(),
            size_of_val(&buffer) as u32,
            &mut needed,
        )
    };
    if done == 0 {
        return Err(io::Error::last_os_error());
    }
    // The first word points to the SID, which is in the same buffer
    let offset = buffer[0].wrapping_sub(buffer.as_ptr().addr() as u64);
    let bytes: Vec<u8> = buffer.iter().flat_map(|w| w.to_ne_bytes()).collect();
    let sid = usize::try_from(offset).ok().and_then(|at| bytes.get(at..));
    // A revision, the number of parts, an authority of 6 bytes and 4 bytes for each part
    let size = |sid: &[u8]| Some(8 + 4 * usize::from(*sid.get(1)?));
    let sid = sid.and_then(|sid| sid.get(..size(sid)?));
    let sid = sid.ok_or_else(|| io::Error::other("Windows returned a user that isn't valid"))?;
    Ok(sid.to_vec())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The account of the system, S-1-5-18.
    const SYSTEM: [u8; 12] = [1, 1, 0, 0, 0, 0, 0, 5, 18, 0, 0, 0];

    fn own_program() -> String {
        let path = std::env::current_exe().expect("a path");
        base_name(&path.display().to_string()).into()
    }

    #[test]
    fn a_process_of_another_user_is_refused() {
        let (pid, name) = (std::process::id(), own_program());
        let user = user_of(GetCurrentProcess()).expect("a user");
        assert!(System::open_as(pid, &name, &user).is_ok());
        assert_ne!(user, SYSTEM, "the tests don't run as the system");
        // Another account of the same computer only differs in the last number
        let mut neighbor = user.clone();
        *neighbor.last_mut().expect("a SID") ^= 1;
        for other in [&SYSTEM[..], &neighbor] {
            let Err(Error::Refused(text)) = System::open_as(pid, &name, other) else {
                panic!("another user was accepted");
            };
            assert!(text.contains("belongs to another user"), "{text}");
        }
    }

    #[test]
    fn a_process_that_does_not_open_is_explained() {
        for (code, part) in [
            (ERROR_INVALID_PARAMETER, "there is no process 7"),
            (
                ERROR_ACCESS_DENIED,
                "Windows doesn't let this user read process 7.",
            ),
            (8, "process 7 can't be opened, "),
        ] {
            let text = not_opened(7, &io::Error::from_raw_os_error(code)).to_string();
            assert!(text.contains(part), "{part:?} is not in {text:?}");
        }
    }

    #[test]
    fn each_loader_of_a_32_bit_process_names_its_modules() {
        use std::io::{BufRead, BufReader};
        use std::path::PathBuf;
        use std::process::{Command, Stdio};
        let folder = PathBuf::from(std::env::var_os("SystemRoot").expect("a folder"));
        let mut child = Command::new(folder.join("SysWOW64").join("cmd.exe"))
            .args(["/d", "/q", "/k", "echo ready"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("it starts");
        let output = child.stdout.take().expect("an output");
        let mut lines = BufReader::new(output).lines();
        assert!(lines.any(|line| line.expect("a line") == "ready"));

        let system = System::open(child.id(), "cmd.exe").expect("it opens");
        let modules = system.modules(&|| false).expect("the modules");
        // The 64-bit loader has the first one, and the 32-bit one has the other
        let names = ["wow64.dll", "kernel32.dll"];
        let wanted = names.map(|name| {
            let named = |m: &&Module| m.name.as_deref().is_some_and(|n| same_name(n, name));
            modules.iter().find(named).expect("a module").base
        });
        let listed = system.listed_names(&wanted, &|| false);
        for (base, name) in wanted.iter().zip(names) {
            assert!(listed.get(base).is_some_and(|found| same_name(found, name)));
        }
        // It ends with its input
        drop(child.stdin.take());
        child.wait().expect("it ends");
    }

    #[test]
    fn the_state_and_the_protection_say_what_can_be_done() {
        const MEM_RESERVE: u32 = 0x2000;
        let access = |state, protection| {
            let info = MemoryInfo {
                state,
                protection,
                ..MemoryInfo::default()
            };
            info.access()
        };
        for (protection, expected) in [
            // Read, execute, and execute with read
            (0x02, Access::Read),
            (0x10, Access::Read),
            (0x20, Access::Read),
            // Write, a copy of its own, and the same two with execution
            (0x04, Access::Write),
            (0x08, Access::Write),
            (0x40, Access::Write),
            (0x80, Access::Write),
            // Without cache
            (0x204, Access::Write),
            (0x01, Access::Closed("its protection doesn't allow it")),
            (0x104, Access::Closed("it is a guard page")),
            (0x140, Access::Closed("it is a guard page")),
        ] {
            assert_eq!(access(MEM_COMMIT, protection), expected, "{protection:#x}");
        }
        assert_eq!(access(MEM_FREE, 0x01), Access::Free);
        assert_eq!(
            access(MEM_RESERVE, 0),
            Access::Empty("the memory is reserved and not in use")
        );
    }

    #[test]
    fn the_handle_can_only_query_and_read() {
        #[link(name = "ntdll")]
        unsafe extern "system" {
            fn NtQueryObject(
                handle: RawHandle,
                class: i32,
                into: *mut u32,
                size: u32,
                needed: *mut u32,
            ) -> i32;
        }
        let system = System::open(std::process::id(), &own_program()).expect("it opens");
        // OBJECT_BASIC_INFORMATION, with the granted access in the second field
        let mut info = [0u32; 14];
        let mut needed = 0;
        // SAFETY: `info` has the size that the call is told
        let status = unsafe {
            NtQueryObject(
                system.raw(),
                0,
                info.as_mut_ptr(),
                size_of_val(&info) as u32,
                &mut needed,
            )
        };
        assert_eq!(status, 0);
        // To query, to read, and the limited query that Windows adds to the first
        assert_eq!(info[1], 0x0400 | 0x0010 | 0x1000);
    }
}
