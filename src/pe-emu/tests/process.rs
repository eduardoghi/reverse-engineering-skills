//! Reads a real process that the test starts.

#![cfg(all(any(windows, target_os = "linux"), target_pointer_width = "64"))]

use std::env;
use std::fs;
use std::io::Read;
use std::time::Duration;
#[cfg(windows)]
use std::{
    io::BufReader,
    path::PathBuf,
    process::{Command, Stdio},
};

use pe_emu::process::{Build, Module, Process, code_changes, find_build, module_at};
use pe_emu::{Error, Result};

#[path = "support/helper.rs"]
mod helper;

use helper::*;

const TEXT: usize = 0x1000;
const DATA: usize = 0x2000;
/// A function that returns the address of the data, an operand that the loader relocates.
const FUNCTION: usize = TEXT + 0x40;
const PREFERRED: u64 = 0x1_8000_0000;

fn put(data: &mut [u8], at: usize, bytes: &[u8]) {
    data[at..at + bytes.len()].copy_from_slice(bytes);
}

/// A DLL for x64 with code, data and one relocation, that Windows really loads.
fn dll(stamp: u32) -> Vec<u8> {
    let mut file = vec![0; 0xA00];
    put(&mut file, 0, b"MZ");
    put(&mut file, 0x3C, &0x40u32.to_le_bytes());
    put(&mut file, 0x40, b"PE\0\0\x64\x86\x03\0");
    put(&mut file, 0x48, &stamp.to_le_bytes());
    // Size of the optional header, then executable, large addresses and DLL
    put(&mut file, 0x54, &[0xF0, 0, 0x22, 0x20]);
    let optional = 0x58;
    put(&mut file, optional, &[0x0B, 2]);
    put(&mut file, optional + 24, &PREFERRED.to_le_bytes());
    for (at, value) in [
        (16, TEXT),
        (20, TEXT),
        (32, PAGE),
        (36, 0x200),
        (40, 6),
        (48, 6),
        (56, SIZE),
        (60, 0x400),
        // Windows subsystem, then random base and no execution of data
        (68, 0x0140_0002),
        (72, 0x10_0000),
        (80, 0x1000),
        (88, 0x10_0000),
        (96, 0x1000),
        (108, 16),
        // Directories of exports and of relocations
        (112, DATA + 0x100),
        (112 + 4, 40),
        (112 + 40, 0x3000),
        (112 + 44, 12),
    ] {
        put(&mut file, optional + at, &(value as u32).to_le_bytes());
    }
    for (i, (name, flags)) in [
        (".text", 0x6000_0020u32),
        (".data", 0xC000_0040),
        (".reloc", 0x4200_0040),
    ]
    .iter()
    .enumerate()
    {
        let at = optional + 0xF0 + 40 * i;
        put(&mut file, at, name.as_bytes());
        for (field, value) in [
            (8, PAGE),
            (12, TEXT + PAGE * i),
            (16, 0x200),
            (20, 0x400 + 0x200 * i),
        ] {
            put(&mut file, at + field, &(value as u32).to_le_bytes());
        }
        put(&mut file, at + 36, &flags.to_le_bytes());
    }
    // The entry point returns true
    put(&mut file, 0x400, &[0xB8, 1, 0, 0, 0, 0xC3]);
    put(&mut file, 0x440, &[0x48, 0xB8]);
    let data = PREFERRED + DATA as u64;
    put(&mut file, 0x442, &data.to_le_bytes());
    put(&mut file, 0x44A, &[0xC3]);
    put(&mut file, 0x600, b"original data");
    // An export table without functions, only with the name of the DLL
    put(&mut file, 0x70C, &(DATA as u32 + 0x140).to_le_bytes());
    put(&mut file, 0x740, b"inside.dll");
    // One block for the page of the code, with a 64-bit address at 0x42
    put(&mut file, 0x800, &(TEXT as u32).to_le_bytes());
    put(&mut file, 0x804, &[12, 0, 0, 0, 0x42, 0xA0, 0, 0]);
    file
}

/// The code of the file as it is in memory at a base.
fn code_at(file: &[u8], base: u64) -> Vec<u8> {
    let mut code = vec![0; PAGE];
    code[..0x200].copy_from_slice(&file[0x400..0x600]);
    put(&mut code, 0x42, &(base + DATA as u64).to_le_bytes());
    code
}

/// The process that the tests read. It does nothing in a normal run of the tests.
#[test]
fn helper() {
    helper::serve();
}

/// Writes over some data of the first module, and a jump to the start of the last one over its function, as a hook.
fn hook(helper: &mut Helper) {
    let base = helper.bases[0];
    let from = base + FUNCTION as u64;
    let to = helper.bases[helper.bases.len() - 1] + TEXT as u64;
    let mut jump = vec![0xE9];
    jump.extend((to.wrapping_sub(from + 5) as i32).to_le_bytes());
    helper.patch(from, &jump);
    helper.patch(base + DATA as u64, b"changed");
}

fn build(file: &[u8]) -> Build {
    Build::of_file(file).expect("a valid header")
}

fn names(modules: &[Module]) -> Vec<String> {
    modules.iter().map(Module::label).collect()
}

#[track_caller]
fn has(text: &str, part: &str) {
    assert!(text.contains(part), "{part:?} is not in {text:?}");
}

#[track_caller]
fn refusal<T>(result: Result<T>) -> String {
    match result {
        Err(Error::Refused(text)) => text,
        Err(other) => panic!("a refusal was expected and not {other:?}"),
        Ok(_) => panic!("a refusal was expected"),
    }
}

/// Reads a range that has to fail, and checks that nothing of it came back.
#[track_caller]
fn fault(process: &Process, at: u64, size: usize) -> String {
    let mut into = vec![0xEE; size];
    let Err(Error::Fault(text)) = process.read(at, &mut into) else {
        panic!("a fault was expected");
    };
    assert!(into.iter().all(|b| *b == 0), "part of the bytes came back");
    text
}

#[test]
fn a_module_is_read_and_compared_with_its_file() {
    let folder = Folder::new();
    let file = dll(1);
    let module = folder.file("Module.dll", &file);
    let target = folder.file("target.dll", &dll(2));
    let mut helper = Helper::start(&[&module, &target], |_| {});
    hook(&mut helper);
    let before = (helper.ask("sum"), helper.ask("rights"));
    let process = helper.open();
    assert_eq!(process.pid(), helper.pid());

    let modules = process.modules(TIME).expect("the modules");
    assert!(modules.is_sorted_by_key(|m| m.base));
    let found = find_build(&modules, "module.DLL", &build(&file)).expect("the module");
    assert_eq!(
        (found.base, found.size, found.label()),
        (helper.bases[0], SIZE as u64, "Module.dll".into())
    );
    let end = found.base + found.size;
    let data = found.base + DATA as u64;
    let written = process.writable(found.base..end).expect("the image");
    assert_eq!(written, std::slice::from_ref(&(data..data + PAGE as u64)));
    assert_eq!(module_at(&modules, end - 1), Some(found));
    assert_ne!(module_at(&modules, end), Some(found));

    let mut data = [0; 13];
    process
        .read(found.base + DATA as u64, &mut data)
        .expect("the data");
    assert_eq!(&data, b"changedl data");

    let at = found.base + TEXT as u64;
    let code = code_at(&file, found.base);
    let mut now = vec![0; code.len()];
    process.read(at, &mut now).expect("the code");
    let changes: Vec<_> = code_changes(at, &code, &now, &[]).collect();
    let [change] = changes[..] else {
        panic!("one change was expected and not {changes:?}");
    };
    assert_eq!(change.at, found.base + FUNCTION as u64);
    assert_eq!(change.file[..2], [0x48, 0xB8]);
    let distance = i32::from_le_bytes(now[0x41..0x45].try_into().expect("four bytes"));
    let to = (change.at + 5).wrapping_add_signed(distance.into());
    let to = module_at(&modules, to).expect("a module");
    assert_eq!(
        (to.base, to.label()),
        (helper.bases[1], "target.dll".into())
    );

    // The slots that the caller names don't count
    let slot = change.at..change.at + change.file.len() as u64;
    assert_eq!(code_changes(at, &code, &now, &[slot]).count(), 0);

    assert_eq!((helper.ask("sum"), helper.ask("rights")), before);
}

#[test]
fn a_range_comes_whole_or_not_at_all() {
    let mut helper = Helper::start(&[], |_| {});
    let process = helper.open();
    let (page, pages) = (PAGE as u64, helper.pages);
    let before = (helper.ask("sum"), helper.ask("rights"));
    let mut into = [0; PAGE];
    process.read(pages, &mut into).expect("the first page");
    assert_eq!(into, [0x5A; PAGE]);
    process
        .read(pages + 2 * page, &mut into)
        .expect("the third page");
    assert_eq!(into, [0xA5; PAGE]);
    process.read(pages + 1, &mut []).expect("nothing to read");

    let guard = if cfg!(windows) {
        "it is a guard page"
    } else {
        "its protection doesn't allow it"
    };
    for (at, size) in [
        (pages + page, PAGE),
        (pages, 2 * PAGE),
        (pages + page - 1, 2),
        (pages, 4 * PAGE),
    ] {
        let text = fault(&process, at, size);
        has(&text, guard);
        has(&text, &format!("{:#x} of process", pages + page));
    }
    has(
        &fault(&process, pages + 2 * page, 2 * PAGE),
        "its protection doesn't allow it",
    );
    has(&fault(&process, 0x10, 16), "can't be read");
    has(&fault(&process, u64::MAX - 1, 16), "past the last address");
    has(&fault(&process, 1 << 63, 16), "can't be read");
    let own = process
        .writable(pages..pages + 4 * page)
        .expect("the pages");
    assert_eq!(
        own,
        [pages..pages + page, pages + 2 * page..pages + 3 * page]
    );

    // The owner still has its guard page, and every other protection and byte
    assert_eq!((helper.ask("sum"), helper.ask("rights")), before);
}

#[test]
fn memory_that_goes_away_is_a_fault() {
    let mut helper = Helper::start(&[], |_| {});
    let process = helper.open();
    let pages = helper.pages;
    process.read(pages, &mut [0; 16]).expect("the page");
    assert_eq!(helper.ask("free"), "done");
    has(&fault(&process, pages, 16), "there is no memory there");

    let (pid, name) = (helper.pid(), own_name());
    let ended = format!("process {pid} has ended");
    helper.child.kill().expect("it ends");
    if cfg!(target_os = "linux") {
        // After the wait, Linux can give the number to another program. The memory goes before the output closes
        let mut rest = Vec::new();
        helper.output.read_to_end(&mut rest).expect("it closes");
        has(&refusal(Process::open(pid, &name)), &ended);
    }
    helper.child.wait().expect("it ended");
    if cfg!(windows) {
        // The number stays taken while the test has a handle to the process
        has(&refusal(Process::open(pid, &name)), &ended);
    }
    has(&fault(&process, pages, 16), &ended);
    has(&refusal(process.modules(TIME)), &ended);
    let range = process.free_range(0x1000, 0x1000, 0..1 << 32);
    has(&refusal(range), &ended);
}

#[test]
fn a_free_range_covers_nothing_of_the_process() {
    let folder = Folder::new();
    let module = folder.file("module.dll", &dll(1));
    let helper = Helper::start(&[&module], |_| {});
    let process = helper.open();
    let base = helper.bases[0];
    let (size, align) = (0x20_0000, 0x1_0000);
    for within in [
        base.saturating_sub(1 << 30)..base + (1 << 30),
        0..1 << 32,
        0x1234..1 << 30,
    ] {
        let at = process
            .free_range(size, align, within.clone())
            .expect("an answer")
            .expect("a range");
        assert!(at.is_multiple_of(align));
        assert!(within.start <= at && at + size <= within.end);
        for page in (at..at + size).step_by(PAGE) {
            fault(&process, page, 1);
        }
    }
    // The module itself, the first 64 KiB, and what is above every program
    for within in [base..base + SIZE as u64, 0..0x1_0000, 1 << 62..1 << 63] {
        let found = process.free_range(0x1000, 0x1000, within);
        assert_eq!(found.expect("an answer"), None);
    }
}

#[test]
fn only_the_same_build_is_accepted() {
    let folder = Folder::new();
    let (file, other) = (dll(1), dll(2));
    let one = folder.file("one.dll", &file);
    let two = folder.file("two.dll", &file);
    let view = folder.file("view.dll", &other);
    let helper = Helper::start(&[&one, &two], |c| {
        c.env(VIEW, &view);
    });
    let modules = helper.open().modules(TIME).expect("the modules");
    let base = |name, file: &[u8]| find_build(&modules, name, &build(file)).map(|m| m.base);
    assert_eq!(base("one.dll", &file).expect("found"), helper.bases[0]);
    assert_eq!(base("two.dll", &file).expect("found"), helper.bases[1]);
    has(&refusal(base("copy.dll", &file)), "2 modules of the same");
    has(
        &refusal(base("one.dll", &other)),
        "another build of one.dll loaded, with another time stamp.",
    );
    // This one is only mapped as data
    has(
        &refusal(base("view.dll", &other)),
        "view.dll isn't loaded in the process",
    );
    assert!(!names(&modules).contains(&"view.dll".into()));
}

/// Windows can put an image right after another one, without any address between them.
#[cfg(windows)]
#[test]
fn a_module_ends_where_the_next_one_starts() {
    const WHOLE: u32 = 0x1_0000;
    let folder = Folder::new();
    let bases = [0x2_4000_0000u64, 0x2_4001_0000];
    let files: Vec<_> = bases
        .iter()
        .map(|base| {
            let mut file = dll(1);
            // At this base and nowhere else, and with as many bytes as the distance between two bases
            put(&mut file, 0x58 + 24, &base.to_le_bytes());
            put(&mut file, 0x58 + 56, &WHOLE.to_le_bytes());
            put(&mut file, 0x58 + 70, &0x0100u16.to_le_bytes());
            put(
                &mut file,
                0x58 + 0xF0 + 80 + 8,
                &(WHOLE - 0x3000).to_le_bytes(),
            );
            folder.file(&format!("{base:x}.dll"), &file)
        })
        .collect();
    let helper = Helper::start(&[&files[0], &files[1]], |_| {});
    assert_eq!(helper.bases, bases);
    let modules = helper.open().modules(TIME).expect("the modules");
    let sizes = bases.map(|base| module_at(&modules, base).map(|m| (m.base, m.size)));
    assert_eq!(sizes, bases.map(|base| Some((base, WHOLE.into()))));
}

#[cfg(windows)]
#[test]
fn a_module_without_its_image_is_told() {
    let folder = Folder::new();
    let file = dll(1);
    let one = folder.file("one.dll", &file);
    let mut helper = Helper::start(&[&one], |_| {});
    let base = helper.bases[0];
    assert_eq!(helper.ask(&format!("replace {base}")), "done");
    let modules = helper.open().modules(TIME).expect("the modules");
    let text = refusal(find_build(&modules, "one.dll", &build(&file)));
    has(
        &text,
        &format!(
            "the process has one.dll in its list of modules, but there is no image of a file at its address, {base:#x},"
        ),
    );
    assert_eq!(module_at(&modules, base), None);
}

#[test]
fn the_list_of_the_modules_has_a_time() {
    let folder = Folder::new();
    let one = folder.file("one.dll", &dll(1));
    let helper = Helper::start(&[&one], |_| {});
    has(
        &refusal(helper.open().modules(Duration::ZERO)),
        "the modules can't be listed, there was no time for all of them, raise --max-seconds",
    );
}

#[test]
fn a_copy_with_another_name_is_the_same_build() {
    let folder = Folder::new();
    let file = dll(1);
    let one = folder.file("one.dll", &file);
    let helper = Helper::start(&[&one], |_| {});
    let modules = helper.open().modules(TIME).expect("the modules");
    let found = find_build(&modules, "copy.dll", &build(&file)).expect("the module");
    assert_eq!(found.base, helper.bases[0]);
}

#[test]
fn another_program_is_refused() {
    let helper = Helper::start(&[], |_| {});
    let text = refusal(Process::open(helper.pid(), "program.exe"));
    has(&text, "and not program.exe");
    has(&text, "--process");
    has(&refusal(Process::open(helper.pid(), "dir/")), "is empty");
    // A path is taken by its last part, in any case
    let name = own_name().to_uppercase();
    assert!(Process::open(helper.pid(), &format!("C:\\dir\\{name}")).is_ok());
}

#[test]
fn a_number_that_is_not_a_process_is_refused() {
    has(
        &refusal(Process::open(NOBODY, "a.exe")),
        "there is no process 4294967292",
    );
    #[cfg(windows)]
    {
        // Windows opens the same process for four numbers, so this is still the one of the helper
        let helper = Helper::start(&[], |_| {});
        let pid = helper.pid() + 1;
        has(
            &refusal(Process::open(pid, &own_name())),
            &format!("there is no process {pid}"),
        );
    }
    #[cfg(target_os = "linux")]
    {
        // A thread has a folder in /proc too
        let refused = std::thread::spawn(|| {
            let link = fs::read_link("/proc/thread-self").expect("a link");
            let name = link.file_name().and_then(|n| n.to_str()?.parse().ok());
            let thread: u32 = name.expect("a number");
            assert_ne!(thread, std::process::id());
            has(
                &refusal(Process::open(thread, &own_name())),
                &format!("there is no process {thread}"),
            );
        });
        refused.join().expect("the thread ends well");
    }
}

/// A 32-bit program of Windows, waiting for a command.
#[cfg(windows)]
#[test]
fn a_32_bit_process_is_read() {
    let folder = PathBuf::from(env::var_os("SystemRoot").expect("a folder"));
    let path = folder.join("SysWOW64").join("cmd.exe");
    let mut child = Command::new(&path)
        .args(["/d", "/q", "/k", "echo ready"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("it starts");
    let input = child.stdin.take().expect("an input");
    let output = BufReader::new(child.stdout.take().expect("an output"));
    let mut helper = Helper {
        child,
        input,
        output,
        pages: 0,
        bases: Vec::new(),
    };
    while helper.line() != "ready" {}

    let process = Process::open(helper.pid(), "cmd.exe").expect("it opens");
    let modules = process.modules(TIME).expect("the modules");
    let file = fs::read(&path).expect("the file");
    let found = find_build(&modules, "cmd.exe", &build(&file)).expect("the program");
    assert!(found.base + found.size < 1 << 32);
    // The 32-bit list and the 64-bit one are joined, and each module comes once
    let programs = names(&modules);
    assert_eq!(programs.iter().filter(|n| *n == "cmd.exe").count(), 1);
    let systems = modules.iter().filter(|m| m.label() == "ntdll.dll");
    let mut low: Vec<bool> = systems.map(|m| m.base < 1 << 32).collect();
    low.sort_unstable();
    assert_eq!(low, [false, true]);
    let mut start = [0; 2];
    process.read(found.base, &mut start).expect("the header");
    assert_eq!(&start, b"MZ");
    let at = process
        .free_range(0x100_0000, 0x1_0000, 0..1 << 32)
        .expect("an answer")
        .expect("a range");
    assert_eq!(module_at(&modules, at), None);

    let native = fs::read(folder.join("System32").join("cmd.exe")).expect("the file");
    has(
        &refusal(find_build(&modules, "cmd.exe", &build(&native))),
        "another build of cmd.exe loaded, with another machine",
    );
}

#[cfg(target_os = "linux")]
#[test]
fn a_program_is_known_by_the_name_that_wine_gives() {
    use std::os::unix::process::CommandExt;
    let helper = Helper::start(&[], |c| {
        c.arg0("C:\\Games\\Some Long Program.exe");
    });
    assert!(Process::open(helper.pid(), "some long program.exe").is_ok());
    // The name in the kernel is the one of this executable, and the command line wins
    refusal(Process::open(helper.pid(), &own_name()));
}

/// Wine reads the whole image into memory when it can't map the file, and then nothing in `maps` names it.
#[cfg(target_os = "linux")]
#[test]
fn a_module_without_a_mapped_file_is_found() {
    let folder = Folder::new();
    let file = dll(1);
    let one = folder.file("one.dll", &file);
    let mut helper = Helper::start(&[&one], |c| {
        c.env(NAMELESS, "1");
    });
    hook(&mut helper);
    let process = helper.open();
    let modules = process.modules(TIME).expect("the modules");
    let found = find_build(&modules, "one.dll", &build(&file)).expect("the module");
    // The name is the one of the export table
    assert_eq!(
        (found.base, found.size, found.label()),
        (helper.bases[0], SIZE as u64, "inside.dll".into())
    );
    has(
        &refusal(find_build(&modules, "inside.dll", &build(&dll(2)))),
        "another build of inside.dll loaded, with another time stamp.",
    );
    let mut data = [0; 13];
    let at = found.base + DATA as u64;
    process.read(at, &mut data).expect("the data");
    assert_eq!(&data, b"changedl data");
}

const READ_FROM: &str = "PE_EMU_TEST_READ";

/// Opens a process that another one started. It does nothing in a normal run of the tests.
#[test]
fn reader() {
    let Ok(pid) = env::var(READ_FROM) else {
        return;
    };
    let pid = pid.parse().expect("a number");
    match Process::open(pid, &own_name()) {
        Ok(_) => println!("result it opened"),
        Err(e) => println!("result {e}"),
    }
}

/// The kernel of Ubuntu only lets a program read its descendants. The helper isn't one of the reader.
#[cfg(target_os = "linux")]
#[test]
fn the_setting_that_forbids_the_read_is_explained() {
    let read = |helper: &Helper| {
        let pid = helper.pid().to_string();
        let output = this_test("reader").env(READ_FROM, pid).output();
        let output = String::from_utf8(output.expect("the reader runs").stdout);
        let output = output.expect("text");
        let (_, rest) = output.split_once("result ").expect("a result");
        rest.lines().next().unwrap_or_default().to_string()
    };
    assert_eq!(read(&Helper::start(&[], |_| {})), "it opened");
    let private = Helper::start(&[], |c| {
        c.env(PRIVATE, "1");
    });
    let scope = fs::read_to_string("/proc/sys/kernel/yama/ptrace_scope").unwrap_or_default();
    let status = fs::read_to_string("/proc/self/status").expect("a status");
    let rights = status.lines().find_map(|l| l.strip_prefix("CapEff:"));
    let rights = u64::from_str_radix(rights.expect("the rights").trim(), 16).expect("a number");
    // CAP_SYS_PTRACE goes around the setting
    if scope.trim() == "1" && rights >> 19 & 1 == 0 {
        has(&read(&private), "kernel.yama.ptrace_scope is 1");
    } else {
        assert_eq!(read(&private), "it opened");
    }
}
