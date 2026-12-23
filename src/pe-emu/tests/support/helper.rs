//! A process for the tests to read. It is the same executable of the tests, which runs only its test called `helper`
//! when it is told what to load, says when it is ready and answers commands until its input closes. So it ends with
//! the test, even when the test fails or is stopped.

// Each test file uses its own part of this module
#![allow(dead_code)]

use std::env;
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::atomic::{AtomicU32, Ordering};
use std::time::Duration;

use pe_emu::process::Process;

pub const PAGE: usize = 0x1000;
/// Past every number that Windows and Linux give to a process, so asking for it opens nobody.
pub const NOBODY: u32 = u32::MAX - 3;
/// More than the list of the modules takes.
pub const TIME: Duration = Duration::from_secs(30);
/// Size of the DLLs that the tests build, a page of header and three sections of one page.
pub const SIZE: usize = 0x4000;

const LOAD: &str = "PE_EMU_TEST_LOAD";
pub const VIEW: &str = "PE_EMU_TEST_VIEW";
pub const PRIVATE: &str = "PE_EMU_TEST_PRIVATE";
/// Loads the DLLs without a file behind their headers.
pub const NAMELESS: &str = "PE_EMU_TEST_NAMELESS";

/// What the test and its helper need from the system. The helper only changes its own memory.
#[cfg(windows)]
mod sys {
    use std::ffi::c_void;
    use std::os::windows::ffi::OsStrExt;

    use super::*;

    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn LoadLibraryW(path: *const u16) -> usize;
        fn LoadLibraryExW(path: *const u16, file: usize, flags: u32) -> usize;
        fn VirtualAlloc(at: usize, size: usize, kind: u32, protection: u32) -> usize;
        fn VirtualProtect(at: usize, size: usize, protection: u32, old: *mut u32) -> i32;
        fn VirtualFree(at: usize, size: usize, kind: u32) -> i32;
        fn VirtualQuery(at: usize, info: *mut c_void, size: usize) -> usize;
        fn UnmapViewOfFile(at: usize) -> i32;
        fn EncodePointer(pointer: usize) -> usize;
        fn TlsAlloc() -> u32;
    }

    fn wide(path: &Path) -> Vec<u16> {
        path.as_os_str().encode_wide().chain([0]).collect()
    }

    pub fn load(path: &Path) -> usize {
        // SAFETY: the path ends in zero, and the DLL is the one that the test built
        let base = unsafe { LoadLibraryW(wide(path).as_ptr()) };
        assert_ne!(base, 0, "{}", std::io::Error::last_os_error());
        base
    }

    /// Maps a DLL only to read it, with LOAD_LIBRARY_AS_DATAFILE. The handle has the lowest bit set.
    pub fn view(path: &Path) -> usize {
        // SAFETY: the path ends in zero
        let base = unsafe { LoadLibraryExW(wide(path).as_ptr(), 0, 2) };
        assert_ne!(base, 0, "{}", std::io::Error::last_os_error());
        base & !3
    }

    pub fn protect(at: usize, protection: u32) -> u32 {
        let mut old = 0;
        // SAFETY: the page belongs to this process and nothing else uses it meanwhile
        let done = unsafe { VirtualProtect(at & !(PAGE - 1), PAGE, protection, &mut old) };
        assert_ne!(done, 0);
        old
    }

    pub fn patch(at: usize, bytes: &[u8]) {
        let old = protect(at, 0x40);
        // SAFETY: the page was made writable, and no thread runs this code
        unsafe { std::ptr::copy_nonoverlapping(bytes.as_ptr(), at as *mut u8, bytes.len()) };
        protect(at, old);
    }

    /// Four pages, where the second is a guard and the last can't be used.
    pub fn pages() -> usize {
        // SAFETY: new memory at any address
        let at = unsafe { VirtualAlloc(0, 4 * PAGE, 0x3000, 4) };
        assert_ne!(at, 0);
        patch(at, &[0x5A; PAGE]);
        patch(at + 2 * PAGE, &[0xA5; PAGE]);
        protect(at + PAGE, 0x104);
        protect(at + 3 * PAGE, 1);
        at
    }

    /// Pages that can be written between others that can only be read.
    pub fn stripes(count: usize) -> usize {
        // SAFETY: new memory at any address
        let at = unsafe { VirtualAlloc(0, count * PAGE, 0x3000, 4) };
        assert_ne!(at, 0);
        for page in (1..count).step_by(2) {
            protect(at + page * PAGE, 2);
        }
        at
    }

    /// Makes a page one that can't be read.
    pub fn close(at: usize) {
        protect(at, 1);
    }

    pub fn open(at: usize) {
        protect(at, 4);
    }

    /// Makes a page one that can only be read.
    pub fn lock(at: usize) {
        protect(at, 2);
    }

    /// Makes code one that can be written.
    pub fn unlock(at: usize) {
        protect(at, 0x40);
    }

    /// Uses a free page, at a multiple of 64 KiB.
    pub fn take(at: usize) {
        // SAFETY: new memory, which Windows only gives where nothing is
        assert_eq!(unsafe { VirtualAlloc(at, PAGE, 0x3000, 4) }, at);
    }

    pub fn free(at: usize) {
        // SAFETY: the pages came from VirtualAlloc, and nothing uses them any more
        assert_ne!(unsafe { VirtualFree(at, 0, 0x8000) }, 0);
    }

    /// State and protection of a page of this process.
    pub fn protection(at: usize) -> String {
        let mut info = [0u32; 12];
        // SAFETY: MEMORY_BASIC_INFORMATION has 48 bytes
        assert_eq!(
            unsafe { VirtualQuery(at, info.as_mut_ptr().cast(), 48) },
            48
        );
        format!("{:#x} {:#x}", info[8], info[9])
    }

    /// Puts a copy of a DLL in common memory, in place of the DLL, as some protections do. The process still lists it.
    pub fn replace(base: usize) {
        // SAFETY: the pages of the DLL can be read, and nothing runs there
        let copy = unsafe { std::slice::from_raw_parts(base as *const u8, SIZE) }.to_vec();
        // SAFETY: nothing uses the DLL any more, and the process ends without calling it
        assert_ne!(unsafe { UnmapViewOfFile(base) }, 0);
        // SAFETY: new memory, which Windows only gives where nothing is
        assert_eq!(unsafe { VirtualAlloc(base, SIZE, 0x3000, 4) }, base);
        // SAFETY: the memory is the one above and has this size
        unsafe { std::ptr::copy_nonoverlapping(copy.as_ptr(), base as *mut u8, SIZE) };
    }

    /// A number as this process encodes a pointer.
    pub fn encode(number: usize) -> usize {
        // SAFETY: it takes any number and uses no memory of the caller
        unsafe { EncodePointer(number) }
    }

    /// Takes a thread slot, and tells which.
    pub fn slot() -> u32 {
        // SAFETY: it takes nothing
        unsafe { TlsAlloc() }
    }

    pub fn allow_readers() {}
}

#[cfg(target_os = "linux")]
mod sys {
    use std::fs::File;
    use std::os::fd::AsRawFd;
    use std::sync::Mutex;

    use pe_emu::Image;

    use super::*;

    const READ: i32 = 1;
    const WRITE: i32 = 2;
    const EXECUTE: i32 = 4;
    const PRIVATE: i32 = 2;
    const FIXED: i32 = 0x10;
    const ANONYMOUS: i32 = 0x20;

    unsafe extern "C" {
        fn mmap(at: usize, size: usize, rights: i32, flags: i32, file: i32, offset: i64) -> usize;
        fn mprotect(at: usize, size: usize, rights: i32) -> i32;
        fn munmap(at: usize, size: usize) -> i32;
        fn prctl(option: i32, ...) -> i32;
    }

    fn map(at: usize, size: usize, rights: i32, flags: i32, file: Option<&File>) -> usize {
        let file = file.map_or(-1, |f| f.as_raw_fd());
        // SAFETY: a fixed address is always inside a range that this file reserved
        let got = unsafe { mmap(at, size, rights, PRIVATE | flags, file, 0) };
        assert_ne!(got, usize::MAX, "{}", std::io::Error::last_os_error());
        got
    }

    /// Reserves room for a DLL at a multiple of 64 KiB, where Wine places every image. The address is a wish, and 0 is
    /// none.
    fn reserve(near: usize) -> usize {
        map(near, SIZE + 0x1_0000, 0, ANONYMOUS, None).next_multiple_of(0x1_0000)
    }

    /// Lays a DLL out as Wine does. The whole range is reserved, the header is mapped from the file, the sections that
    /// aren't aligned to a page in the file go to anonymous memory, and the relocations and the base are written. When
    /// the disk doesn't allow the mapping, the header goes to anonymous memory too.
    pub fn load(path: &Path) -> usize {
        let file = File::open(path).expect("the DLL opens");
        let bytes = fs::read(path).expect("the DLL reads");
        // A 32-bit DLL needs an address of 32 bits, which the kernel gives when it is free
        let x64 = bytes[0x44..0x46] == [0x64, 0x86];
        let base = reserve(if x64 { 0 } else { 0x2000_0000 });
        assert!(x64 || base < 1 << 32);
        let image = Image::load(&bytes, Some(base as u64), 1 << 20).expect("the DLL is valid");
        if env::var_os(NAMELESS).is_some() {
            map(base, PAGE, READ | WRITE, FIXED | ANONYMOUS, None);
            write(base, &bytes[..0x400]);
        } else {
            map(base, PAGE, READ | WRITE, FIXED, Some(&file));
            // Wine clears what is after the headers
            write(base + 0x400, &[0; PAGE - 0x400]);
        }
        let sections = 0x58 + usize::from(u16::from_le_bytes([bytes[0x54], bytes[0x55]]));
        for i in 0..3 {
            // The highest byte of the flags of a section says what the program can do there
            let flags = bytes[sections + 40 * i + 39];
            let all = [(0x40, READ), (0x80, WRITE), (0x20, EXECUTE)];
            let rights = all.iter().filter(|(flag, _)| flags & flag != 0);
            let rights = rights.map(|(_, right)| right).sum();
            let at = base + PAGE * (i + 1);
            map(at, PAGE, READ | WRITE, FIXED | ANONYMOUS, None);
            write(at, &image.memory[at - base..][..PAGE]);
            for import in image.imports.iter().filter(|_| i == 1) {
                let address = exported(&import.name).to_le_bytes();
                write(import.slot as usize, &address[..if x64 { 8 } else { 4 }]);
            }
            protect(at, rights);
        }
        EXPORTS.lock().expect("no panic").extend(image.exports);
        if x64 {
            write(base + 0x58 + 24, &(base as u64).to_le_bytes());
        } else {
            write(base + 0x58 + 28, &(base as u32).to_le_bytes());
        }
        protect(base, READ);
        base
    }

    /// Functions of the DLLs that were loaded, for the imports of the next one.
    static EXPORTS: Mutex<Vec<(u64, String)>> = Mutex::new(Vec::new());

    fn exported(name: &str) -> u64 {
        let exports = EXPORTS.lock().expect("no panic");
        exports
            .iter()
            .find(|(_, n)| n == name)
            .map_or(0, |(at, _)| *at)
    }

    /// Maps a DLL only to read it, and also reads it into a buffer.
    pub fn view(path: &Path) -> usize {
        let file = File::open(path).expect("the DLL opens");
        let bytes = fs::read(path).expect("the DLL reads");
        map(reserve(0), PAGE, READ, FIXED, Some(&file));
        let buffer = reserve(0);
        map(buffer, SIZE, READ | WRITE, FIXED | ANONYMOUS, None);
        write(buffer, &bytes);
        buffer
    }

    fn write(at: usize, bytes: &[u8]) {
        // SAFETY: every caller has the page writable, and nothing else uses it
        unsafe { std::ptr::copy_nonoverlapping(bytes.as_ptr(), at as *mut u8, bytes.len()) };
    }

    fn protect(at: usize, rights: i32) {
        // SAFETY: the page belongs to this process and nothing else uses it meanwhile
        assert_eq!(
            unsafe { mprotect(at & !(PAGE - 1), PAGE, rights) },
            0,
            "{}",
            std::io::Error::last_os_error()
        );
    }

    pub fn patch(at: usize, bytes: &[u8]) {
        let before = protection(at);
        let all = [('r', READ), ('w', WRITE), ('x', EXECUTE)];
        let rights = all.iter().filter(|(letter, _)| before.contains(*letter));
        protect(at, READ | WRITE);
        write(at, bytes);
        protect(at, rights.map(|(_, right)| right).sum());
    }

    /// Four pages, where the second has no rights, as a guard page of Wine, and the last neither.
    pub fn pages() -> usize {
        let at = map(0, 4 * PAGE, READ | WRITE, ANONYMOUS, None);
        write(at, &[0x5A; PAGE]);
        write(at + 2 * PAGE, &[0xA5; PAGE]);
        protect(at + PAGE, 0);
        protect(at + 3 * PAGE, 0);
        at
    }

    /// Pages that can be written between others that can only be read.
    pub fn stripes(count: usize) -> usize {
        // Linux puts new memory next to the one before, and a closed page keeps them apart
        let at = map(0, (count + 1) * PAGE, READ | WRITE, ANONYMOUS, None);
        for page in (1..count).step_by(2) {
            protect(at + page * PAGE, READ);
        }
        protect(at + count * PAGE, 0);
        at
    }

    /// Makes a page one that can't be read.
    pub fn close(at: usize) {
        protect(at, 0);
    }

    pub fn open(at: usize) {
        protect(at, READ | WRITE);
    }

    /// Makes a page one that can only be read.
    pub fn lock(at: usize) {
        protect(at, READ);
    }

    /// Makes code one that can be written.
    pub fn unlock(at: usize) {
        protect(at, READ | WRITE | EXECUTE);
    }

    /// Uses a free page. Linux only takes the address as a wish, and grants it when nothing is there.
    pub fn take(at: usize) {
        assert_eq!(map(at, PAGE, READ | WRITE, ANONYMOUS, None), at);
    }

    pub fn free(at: usize) {
        // SAFETY: the pages came from mmap, and nothing uses them any more
        assert_eq!(unsafe { munmap(at, 4 * PAGE) }, 0);
    }

    /// Rights of a page of this process.
    pub fn protection(at: usize) -> String {
        let maps = fs::read_to_string("/proc/self/maps").expect("the maps");
        let found = maps.lines().find_map(|line| {
            let (range, rest) = line.split_once(' ')?;
            let (start, end) = range.split_once('-')?;
            let number = |text| usize::from_str_radix(text, 16).ok();
            (number(start)?..number(end)?)
                .contains(&at)
                .then(|| rest[..4].to_string())
        });
        found.unwrap_or_else(|| "free".into())
    }

    /// Lets any process of the user read this one, as the setting of Ubuntu needs.
    pub fn allow_readers() {
        // SAFETY: PR_SET_PTRACER takes one number, and PR_SET_PTRACER_ANY is all ones. Without Yama it only fails
        unsafe { prctl(0x5961_6D61, usize::MAX, 0usize, 0usize, 0usize) };
    }
}

/// What the process that the tests read does. It returns at once in a normal run of the tests.
pub fn serve() {
    let Some(files) = env::var_os(LOAD) else {
        return;
    };
    if env::var_os(PRIVATE).is_none() {
        sys::allow_readers();
    }
    let files = env::split_paths(&files).filter(|f| !f.as_os_str().is_empty());
    let bases: Vec<usize> = files.map(|f| sys::load(&f)).collect();
    if let Some(file) = env::var_os(VIEW) {
        sys::view(Path::new(&file));
    }
    let pages = sys::pages();
    let shown: Vec<String> = bases.iter().map(|b| b.to_string()).collect();
    println!("ready {pages} {}", shown.join(" "));
    for line in std::io::stdin().lines() {
        let line = line.expect("a command");
        if let Some((at, bytes)) = line.strip_prefix("patch ").and_then(|l| l.split_once(' ')) {
            let byte = |i: usize| u8::from_str_radix(&bytes[i..i + 2], 16).expect("a byte");
            let bytes: Vec<u8> = (0..bytes.len()).step_by(2).map(byte).collect();
            sys::patch(at.parse().expect("an address"), &bytes);
            println!("done");
            continue;
        }
        if let Some(at) = line.strip_prefix("close ") {
            sys::close(at.parse().expect("an address"));
            println!("done");
            continue;
        }
        if let Some(count) = line.strip_prefix("stripes ") {
            println!("{}", sys::stripes(count.parse().expect("a number")));
            continue;
        }
        if let Some(at) = line.strip_prefix("take ") {
            sys::take(at.parse().expect("an address"));
            println!("done");
            continue;
        }
        if let Some(at) = line.strip_prefix("unlock ") {
            sys::unlock(at.parse().expect("an address"));
            println!("done");
            continue;
        }
        if let Some(at) = line.strip_prefix("open ") {
            sys::open(at.parse().expect("an address"));
            println!("done");
            continue;
        }
        if let Some(at) = line.strip_prefix("lock ") {
            sys::lock(at.parse().expect("an address"));
            println!("done");
            continue;
        }
        #[cfg(windows)]
        if let Some(number) = line.strip_prefix("encode ") {
            println!("{}", sys::encode(number.parse().expect("a number")));
            continue;
        }
        #[cfg(windows)]
        if let Some(base) = line.strip_prefix("replace ") {
            sys::replace(base.parse().expect("an address"));
            println!("done");
            continue;
        }
        #[cfg(windows)]
        if line == "slot" {
            println!("{}", sys::slot());
            continue;
        }
        match line.as_str() {
            "sum" => {
                let images = bases.iter().map(|b| (*b, SIZE));
                let own = [(pages, PAGE), (pages + 2 * PAGE, PAGE)];
                let mut sum = 0xCBF2_9CE4_8422_2325u64;
                for (at, size) in images.chain(own) {
                    // SAFETY: the pages of the images and of `pages` that aren't closed stay mapped and don't change
                    let bytes = unsafe { std::slice::from_raw_parts(at as *const u8, size) };
                    for byte in bytes {
                        sum = (sum ^ u64::from(*byte)).wrapping_mul(0x100_0000_01B3);
                    }
                }
                println!("{sum:#x}");
            }
            "rights" => {
                let places = (0..4).map(|i| pages + PAGE * i);
                let images = bases.iter().flat_map(|b| (0..4).map(move |i| b + PAGE * i));
                let all: Vec<String> = places.chain(images).map(sys::protection).collect();
                println!("{}", all.join(", "));
            }
            "free" => {
                sys::free(pages);
                println!("done");
            }
            other => panic!("unknown command {other}"),
        }
    }
}

pub struct Helper {
    pub child: Child,
    pub input: ChildStdin,
    pub output: BufReader<ChildStdout>,
    /// Four pages, where the second is a guard and the last can't be used.
    pub pages: u64,
    pub bases: Vec<u64>,
}

/// This executable, set to run one of its tests alone.
pub fn this_test(name: &str) -> Command {
    let mut command = Command::new(env::current_exe().expect("a path"));
    command.args(["--exact", name, "--nocapture", "--test-threads=1"]);
    command
}

impl Helper {
    pub fn start(load: &[&Path], change: impl FnOnce(&mut Command)) -> Self {
        let mut command = this_test("helper");
        command.env(LOAD, env::join_paths(load).expect("paths"));
        command.stdin(Stdio::piped()).stdout(Stdio::piped());
        change(&mut command);
        let mut child = command.spawn().expect("the helper starts");
        let input = child.stdin.take().expect("an input");
        let output = BufReader::new(child.stdout.take().expect("an output"));
        let mut helper = Self {
            child,
            input,
            output,
            pages: 0,
            bases: Vec::new(),
        };
        // The test harness writes before the helper, even on the same line
        let ready = loop {
            let line = helper.line();
            if let Some((_, rest)) = line.split_once("ready ") {
                break rest.to_string();
            }
        };
        let mut numbers = ready
            .split_whitespace()
            .map(|n| n.parse().expect("a number"));
        helper.pages = numbers.next().expect("the pages");
        helper.bases = numbers.collect();
        helper
    }

    pub fn line(&mut self) -> String {
        let mut line = String::new();
        let size = self.output.read_line(&mut line).expect("a line");
        assert_ne!(size, 0, "the helper ended");
        line.trim_end().into()
    }

    pub fn ask(&mut self, command: &str) -> String {
        writeln!(self.input, "{command}").expect("the helper reads");
        self.line()
    }

    pub fn pid(&self) -> u32 {
        self.child.id()
    }

    /// Writes over the memory of the helper, which does it itself.
    pub fn patch(&mut self, at: u64, bytes: &[u8]) {
        let text: String = bytes.iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(self.ask(&format!("patch {at} {text}")), "done");
    }

    pub fn open(&self) -> Process {
        Process::open(self.pid(), &own_name()).expect("the helper opens")
    }
}

impl Drop for Helper {
    fn drop(&mut self) {
        // It can have ended already
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// A folder that goes away with the test. Declared before the helper, so that the files are closed by then.
pub struct Folder(PathBuf);

impl Folder {
    pub fn new() -> Self {
        static NEXT: AtomicU32 = AtomicU32::new(0);
        let number = NEXT.fetch_add(1, Ordering::Relaxed);
        let name = format!("pe-emu-process-{}-{number}", std::process::id());
        let folder = env::temp_dir().join(name);
        fs::create_dir_all(&folder).expect("a folder");
        Self(folder)
    }

    pub fn file(&self, name: &str, bytes: &[u8]) -> PathBuf {
        let path = self.0.join(name);
        fs::write(&path, bytes).expect("a file");
        path
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub fn own_name() -> String {
    let path = env::current_exe().expect("a path");
    let name = path.file_name().expect("a name");
    name.to_string_lossy().into()
}
