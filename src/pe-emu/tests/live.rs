//! The emulator over a real process, which the test starts and which loads the DLLs that the test builds.

#![cfg(all(any(windows, target_os = "linux"), target_pointer_width = "64"))]

#[path = "support/helper.rs"]
mod helper;
mod support;

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use helper::*;
#[cfg(windows)]
use pe_emu::process::Process;
use pe_emu::{Arg, CodeFrom, Compared, Emu, Image, Options, Source};
#[cfg(windows)]
use pe_emu::{Call, Conv};
use serde_json::{Value, json};
use support::*;

/// The process that the tests read. It does nothing in a normal run of the tests.
#[test]
fn helper() {
    helper::serve();
}

// Functions of `module`, by their order in the code
const DATA_DWORD: u64 = 1;
const READ: u64 = 2;
const WRITE: u64 = 3;
const IMPORT: u64 = 4;
const FIVE: u64 = 5;
const CALL_FIVE: u64 = 6;
const ADDRESS: u64 = 7;
const TLS: u64 = 9;

/// Offset in the data of the index of the thread variables, and of their first values.
const TLS_INDEX: u64 = 0x10;
const TLS_VALUES: u64 = 0x20;

fn module() -> Pe {
    let data = BASE64 + DATA;
    let words = [
        data + TLS_VALUES,
        data + TLS_VALUES + 4,
        data + TLS_INDEX,
        0,
        0,
    ];
    let mut module = pe(&[
        "8b05ba0f0000 c3",                                  // [data]
        "488b01 c3",                                        // [rcx]
        "488911 c3",                                        // [rcx] = rdx
        "4883ec28 ff15f6120000 4883c428 c3",                // the import
        "b805000000 c3",                                    // 5
        "4883ec28 e8b7ffffff 4883c428 c3",                  // the function before
        "48b8 0020004001000000 c3",                         // &data
        "",                                                 // the directory of the thread variables
        "65488b042558000000 8b0dc10d0000 488b04c8 8b00 c3", // the thread variable
    ])
    .x64()
    .library(1)
    .imports("overlay.dll", &["answer"])
    .data(0, b"file")
    .data(TLS_VALUES as usize, &0x1234_5678u32.to_le_bytes());
    module.functions[8] = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    module.relocations = vec![0x1C2, 0x200, 0x208, 0x210];
    module.tls = Some((TEXT as u32 + 0x200, 40));
    module
}

/// Another module of the process, which exports a function.
fn overlay() -> Pe {
    let mut overlay = pe(&["b82a000000 c3"]).x64().library(2);
    overlay.exports = vec![(TEXT as u32 + 0x40, "answer".into())];
    overlay
}

struct Setup {
    helper: Helper,
    file: PathBuf,
    _folder: Folder,
}

fn setup() -> Setup {
    setup_with(&module().build())
}

fn setup_with(module: &[u8]) -> Setup {
    let folder = Folder::new();
    let overlay = folder.file("overlay.dll", &overlay().build());
    let file = folder.file("module.dll", module);
    let helper = Helper::start(&[&overlay, &file], |_| {});
    Setup {
        helper,
        file,
        _folder: folder,
    }
}

/// Changes the rights of a section in a file.
fn set_flags(file: &mut [u8], section: &[u8; 8], flags: u32) {
    let name = file.windows(8).position(|w| w == section);
    let at = name.expect("a section") + 36;
    file[at..at + 4].copy_from_slice(&flags.to_le_bytes());
}

fn source(helper: &Helper, code: CodeFrom) -> Option<Source> {
    Some(Source {
        pid: helper.pid(),
        program: Some(own_name()),
        code,
    })
}

impl Setup {
    fn base(&self) -> u64 {
        self.helper.bases[1]
    }

    fn overlay(&self) -> u64 {
        self.helper.bases[0]
    }

    fn options(&self) -> Options {
        Options {
            process: source(&self.helper, CodeFrom::File),
            ..Options::default()
        }
    }

    fn emu(&self) -> Emu {
        Emu::open(&self.file, self.options()).expect("the emulator starts")
    }
}

fn at(emu: &Emu, function: u64) -> u64 {
    emu.base() + TEXT + 0x40 * function
}

fn ask(emu: &mut Emu, function: u64, args: &[u64]) -> u64 {
    let args: Vec<_> = args.iter().copied().map(Arg::Int).collect();
    let addr = at(emu, function);
    value(emu, &to(addr, &args))
}

fn failed(emu: &mut Emu, function: u64, args: &[u64]) -> String {
    let args: Vec<_> = args.iter().copied().map(Arg::Int).collect();
    let addr = at(emu, function);
    fault(emu, &to(addr, &args))
}

const PAGE: u64 = helper::PAGE as u64;
const PATTERN: u64 = 0x5A5A_5A5A_5A5A_5A5A;
const OTHER_PATTERN: u64 = 0xA5A5_A5A5_A5A5_A5A5;

/// Why the second page of the helper can't be read.
const CLOSED: &str = if cfg!(windows) {
    "it is a guard page"
} else {
    "its protection doesn't allow it"
};

#[test]
fn the_data_is_the_one_of_the_process_and_the_code_can_be_either() {
    let mut s = setup();
    let base = s.base();
    let five = base + TEXT + 0x40 * FIVE;
    s.helper.patch(base + DATA, b"live");
    s.helper.patch(five, &hex("b809000000"));
    let mut emu = s.emu();
    assert_eq!((emu.base(), emu.pid()), (base, Some(s.helper.pid())));
    let live = u64::from(u32::from_le_bytes(*b"live"));
    assert_eq!(ask(&mut emu, DATA_DWORD, &[]), live);
    assert_eq!(ask(&mut emu, ADDRESS, &[]), base + DATA);
    assert_eq!(ask(&mut emu, CALL_FIVE, &[]), 5);

    emu.write(base + DATA, b"mine").expect("it writes");
    emu.write(at(&emu, READ), &hex("31c0 c3"))
        .expect("it writes");
    for (code, result) in [
        (CodeFrom::Live, 9),
        (CodeFrom::File, 5),
        (CodeFrom::Live, 9),
    ] {
        emu.use_code(code).expect("it switches");
        assert_eq!(ask(&mut emu, CALL_FIVE, &[]), result);
        // The data stays, and what was written over the code doesn't
        assert_eq!(emu.read(base + DATA, 4).expect("the data"), b"mine");
        assert_eq!(ask(&mut emu, READ, &[base]) & 0xFFFF, 0x5A4D);
    }
    // A replaced function stays replaced
    emu.stub(five, 7, pe_emu::Ret::Int, None).expect("it stubs");
    for code in [CodeFrom::File, CodeFrom::Live] {
        emu.use_code(code).expect("it switches");
        assert_eq!(ask(&mut emu, CALL_FIVE, &[]), 7);
    }
    assert_eq!(emu.stub_calls(five).expect("a count"), 2);

    let mut options = s.options();
    options.process = source(&s.helper, CodeFrom::Live);
    // Where the file has it
    let named = module().at(FIVE as usize);
    options.names.insert(named, "Update".into());
    let mut emu = Emu::open(&s.file, options).expect("the emulator starts");
    assert_eq!(ask(&mut emu, CALL_FIVE, &[]), 9);
    has(&emu.place_name(five), " Update+0x0");
}

#[test]
fn a_name_leads_to_the_address_in_the_process() {
    let mut module = module();
    module.exports = vec![(TEXT as u32 + 0x40 * FIVE as u32, "Five".into())];
    let mut s = setup_with(&module.build());
    let base = s.base();
    let (five, read) = (base + TEXT + 0x40 * FIVE, base + TEXT + 0x40 * READ);
    s.helper.patch(base + DATA, b"live");
    // Those of --names are as in the file, which the process has somewhere else
    assert_ne!(base, BASE64);
    let names =
        [(READ, "Read"), (DATA_DWORD, "Total")].map(|(n, name)| (module.at(n as usize), name));
    let mut options = s.options();
    options.names = names.map(|(at, name)| (at, name.into())).into();
    let mut emu = Emu::open(&s.file, options).expect("the emulator starts");
    assert_eq!(emu.address("Five").expect("the export"), five);
    assert_eq!(emu.address("Read+1").expect("the name"), read + 1);
    let requests = [
        json!({ "op": "call", "addr": "Total" }),
        json!({ "op": "stub", "addr": "Five", "value": 6 }),
        json!({ "op": "call", "addr": "Five" }),
    ];
    let input: String = requests.iter().map(|r| format!("{r}\n")).collect();
    let mut output = Vec::new();
    pe_emu::serve::serve(&mut emu, &mut input.as_bytes(), &mut output).expect("it ends well");
    let output = String::from_utf8(output).expect("UTF-8");
    let replies: Vec<Value> = output
        .lines()
        .map(|l| serde_json::from_str(l).expect("JSON"))
        .collect();
    let live = u32::from_le_bytes(*b"live");
    assert_eq!(
        (&replies[1]["value"], &replies[3]["value"]),
        (&json!(live), &json!(6))
    );

    let file = s.file.with_extension("txt");
    let text = names.map(|(at, name)| format!("{at:#x} {name}\n")).concat();
    std::fs::write(&file, text).expect("the names");
    let file = file.to_str().expect("a path");
    let (status, out, err) = tool(&s, "call", &["Five"]);
    assert_eq!(
        (status, out.as_str(), err.as_str()),
        (0, "returned 0x5\n", "")
    );
    let pages = s.helper.pages.to_string();
    let read = ["Read", "--names", file, "--arg", &format!("ptr={pages}")];
    let (_, out, _) = tool(&s, "call", &read);
    assert_eq!(out, format!("returned {PATTERN:#x}\n"));
}

#[test]
fn memory_comes_when_it_is_needed_and_stays_as_it_came() {
    let mut s = setup();
    let pages = s.helper.pages;
    let mut emu = s.emu();
    assert!(emu.read(pages, 1).is_err());
    assert_eq!(ask(&mut emu, READ, &[pages + 8]), PATTERN);
    // The page after it can't be read, and the ones around it still can
    assert_eq!(ask(&mut emu, READ, &[pages + 2 * PAGE]), OTHER_PATTERN);
    let text = failed(&mut emu, READ, &[pages + PAGE + 0x10]);
    has(
        &text,
        &format!("read of 8 bytes at {:#x} in ", pages + PAGE + 0x10),
    );
    has(
        &text,
        &format!(
            "\n  {:#x} of process {} can't be read, {CLOSED}",
            pages + PAGE,
            s.helper.pid()
        ),
    );
    // Half of the value is in the page that can't be read
    has(&failed(&mut emu, READ, &[pages + PAGE - 4]), CLOSED);
    has(&failed(&mut emu, WRITE, &[pages + PAGE - 4, 1]), CLOSED);
    has(&failed(&mut emu, READ, &[0x10]), "there is no memory there");
    // Another reason to stop has nothing to do with it. The space between the functions has int3
    let space = at(&emu, FIVE) + 8;
    let text = fault(&mut emu, &to(space, &[]));
    assert!(!text.contains("of process"), "{text}");

    s.helper.patch(pages, &[1; 16]);
    assert_eq!(ask(&mut emu, READ, &[pages]), PATTERN);
    let mut second = s.emu();
    let nothing = second.bring_and_read(pages + 8, 0).expect("nothing");
    assert!(nothing.is_empty());
    has(
        &refusal(second.bring_and_read(pages, (16 << 20) + 1)),
        "one read takes at most",
    );
    assert!(second.read(pages, 1).is_err());
    assert_eq!(second.bring_and_read(pages, 8).expect("the page"), [1; 8]);
    // The process never sees what the code writes
    ask(&mut emu, WRITE, &[pages, 77]);
    assert_eq!(ask(&mut emu, READ, &[pages]), 77);
    let mut there = [0; 8];
    s.helper.open().read(pages, &mut there).expect("the page");
    assert_eq!(there, [1; 8]);
}

#[test]
fn a_page_that_comes_after_a_snapshot_goes_back_to_how_it_came() {
    let s = setup();
    let (first, third) = (s.helper.pages, s.helper.pages + 2 * PAGE);
    let mut emu = s.emu();
    let data = emu.base() + DATA;
    let block = emu.alloc(8, None, 8).expect("a block");
    ask(&mut emu, WRITE, &[first, 1]);
    ask(&mut emu, WRITE, &[data, 2]);
    let before = emu.snapshot().expect("a snapshot");
    assert_eq!(
        emu.changes(before, 40).expect("the changes"),
        (vec![], false)
    );
    for _ in 0..2 {
        for (place, value) in [(first, 3), (third, 4), (block, 5), (data, 6)] {
            ask(&mut emu, WRITE, &[place, value]);
            assert_eq!(ask(&mut emu, READ, &[place]), value);
        }
        let (changes, more) = emu.changes(before, 40).expect("the changes");
        let changes: Vec<_> = changes.iter().map(|c| (c.at, c.old, c.new)).collect();
        let half = (OTHER_PATTERN as u32).to_le_bytes();
        for change in [
            (first, [1, 0, 0, 0], [3, 0, 0, 0]),
            (third, half, [4, 0, 0, 0]),
            (third + 4, half, [0; 4]),
            (block, [0; 4], [5, 0, 0, 0]),
            (data, [2, 0, 0, 0], [6, 0, 0, 0]),
        ] {
            assert!(
                changes.contains(&change),
                "{change:?} is not in {changes:?}"
            );
        }
        assert_eq!((changes.len(), more), (5, false));
        emu.restore(before).expect("it goes back");
        for (place, value) in [(first, 1), (third, OTHER_PATTERN), (block, 0), (data, 2)] {
            assert_eq!(ask(&mut emu, READ, &[place]), value);
        }
        assert_eq!(
            emu.changes(before, 40).expect("the changes"),
            (vec![], false)
        );
    }
    emu.forget(before).expect("it is forgotten");
}

#[test]
fn a_replaced_function_stays_replaced_after_a_restore() {
    let s = setup();
    let mut emu = s.emu();
    let answer = s.overlay() + TEXT + 0x40;
    let before = emu.snapshot().expect("a snapshot");
    emu.stub(answer, 3, pe_emu::Ret::Int, None)
        .expect("it stubs");
    emu.restore(before).expect("it goes back");
    assert_eq!(ask(&mut emu, IMPORT, &[]), 3);
    emu.stub("overlay.dll!answer", 4, pe_emu::Ret::Int, None)
        .expect("it stubs");
    emu.restore(before).expect("it goes back");
    assert_eq!(ask(&mut emu, IMPORT, &[]), 4);
    // The import and the function that it leads to are replaced apart, so a handler can still call the function
    assert_eq!(value(&mut emu, &to(answer, &[])), 3);
    // On Windows, this one is out of the reach of a jump to the harness
    let far = s.helper.pages + 0x10;
    emu.write(far, &hex("b805000000 c3")).expect("it writes");
    let after = emu.snapshot().expect("a snapshot");
    emu.stub(far, 6, pe_emu::Ret::Int, None).expect("it stubs");
    for state in [after, before] {
        emu.restore(state).expect("it goes back");
        assert_eq!(value(&mut emu, &to(far, &[])), 6);
    }
    emu.stub(far, 7, pe_emu::Ret::Int, None).expect("it stubs");
    assert_eq!(value(&mut emu, &to(far, &[])), 7);
    assert_eq!(emu.stub_calls(far).expect("a count"), 1);
}

#[test]
fn code_that_can_be_written_goes_back_and_keeps_what_is_replaced() {
    let mut raw = module().build();
    set_flags(&mut raw, b".text\0\0\0", 0xE000_0020);
    let s = setup_with(&raw);
    let mut emu = s.emu();
    let (five, read) = (at(&emu, FIVE), at(&emu, READ));
    let before = emu.snapshot().expect("a snapshot");
    ask(&mut emu, WRITE, &[five, 0xC300_0000_06B8]);
    assert_eq!(ask(&mut emu, CALL_FIVE, &[]), 6);
    emu.stub(read, 3, pe_emu::Ret::Int, None).expect("it stubs");
    emu.restore(before).expect("it goes back");
    assert_eq!(ask(&mut emu, CALL_FIVE, &[]), 5);
    assert_eq!(ask(&mut emu, READ, &[five]), 3);
}

#[test]
fn a_section_of_code_that_the_program_can_write_comes_from_the_process() {
    for section in [b".text\0\0\0", b".data\0\0\0"] {
        let mut raw = module().build();
        set_flags(&mut raw, section, 0xE000_0020);
        let mut s = setup_with(&raw);
        let (five, data) = (s.base() + TEXT + 0x40 * FIVE, s.base() + DATA);
        s.helper.patch(five + 1, &[9]);
        s.helper.patch(data, b"live");
        let text = section.starts_with(b".text");
        let mut emu = s.emu();
        let live = u64::from(u32::from_le_bytes(*b"live"));
        for (code, result) in [
            (CodeFrom::File, if text { 9 } else { 5 }),
            (CodeFrom::Live, 9),
            (CodeFrom::File, if text { 9 } else { 5 }),
        ] {
            emu.use_code(code).expect("it switches");
            assert_eq!(ask(&mut emu, FIVE, &[]), result);
            assert_eq!(ask(&mut emu, DATA_DWORD, &[]), live);
        }
        // What the program changed there stays with the code of the file, which has no part in it
        let own = if text { five + 0x20 } else { data };
        let was = ask(&mut emu, READ, &[own]);
        ask(&mut emu, WRITE, &[own, 7]);
        emu.use_code(CodeFrom::File).expect("it switches");
        assert_eq!(ask(&mut emu, READ, &[own]), 7);
        emu.use_code(CodeFrom::Live).expect("it switches");
        assert_eq!(ask(&mut emu, READ, &[own]), was);

        // Both kinds of code are compared, and the variables are only there when they are among the code
        let changes = emu.code_changes(1000).expect("it compares").changes;
        let of = |at: u64| changes.iter().filter(|c| c.at & !(PAGE - 1) == at).count();
        assert_eq!(of(s.base() + TEXT), 1);
        assert_eq!(of(data) != 0, !text);
        assert!(changes.is_sorted_by_key(|c| c.at));
        let (_, out, _) = tool(&s, "diff", &[]);
        assert_eq!(out.contains(&format!("    {data:#x}  ")), !text, "{out}");
        has(&out, &format!("    {:#x}  05 -> 09", five + 1));
    }
}

#[test]
fn code_that_the_program_can_write_comes_again() {
    let mut raw = module().build();
    set_flags(&mut raw, b".text\0\0\0", 0xE000_0020);
    let mut s = setup_with(&raw);
    let five = s.base() + TEXT + 0x40 * FIVE;
    let data = s.base() + DATA;
    let mut emu = s.emu();
    let clean = emu.snapshot().expect("a snapshot");
    assert_eq!(ask(&mut emu, CALL_FIVE, &[]), 5);
    // A variable next to the code, in the page that a state keeps because it changed
    ask(&mut emu, WRITE, &[five + 0x20, 7]);
    let changed = emu.snapshot().expect("a snapshot");
    ask(&mut emu, WRITE, &[data, 1234]);
    s.helper.patch(five + 1, &[99]);
    s.helper.patch(five + 0x20, &8u64.to_le_bytes());
    emu.use_code(CodeFrom::File).expect("it switches");
    assert_eq!(ask(&mut emu, CALL_FIVE, &[]), 5);
    emu.use_code(CodeFrom::Live).expect("it switches");
    // Another section is data of the calls
    assert_eq!(ask(&mut emu, READ, &[data]), 1234);
    for state in [None, Some(clean), Some(changed)] {
        if let Some(state) = state {
            emu.restore(state).expect("it goes back");
        }
        assert_eq!(ask(&mut emu, CALL_FIVE, &[]), 99);
        assert_eq!(ask(&mut emu, READ, &[five + 0x20]), 8);
    }

    // What the client wrote goes away, and what replaces a function doesn't
    emu.write(five + 1, &[3]).expect("it writes");
    emu.use_code(CodeFrom::File).expect("it switches");
    assert_eq!(ask(&mut emu, CALL_FIVE, &[]), 3);
    emu.use_code(CodeFrom::Live).expect("it switches");
    assert_eq!(ask(&mut emu, CALL_FIVE, &[]), 99);
    emu.stub(five, 6, pe_emu::Ret::Int, None).expect("it stubs");
    s.helper.patch(five + 1, &[1]);
    s.helper.patch(five + 0x20, &9u64.to_le_bytes());
    emu.use_code(CodeFrom::Live).expect("it switches");
    for state in [None, Some(clean), Some(changed)] {
        if let Some(state) = state {
            emu.restore(state).expect("it goes back");
        }
        assert_eq!(ask(&mut emu, CALL_FIVE, &[]), 6);
        assert_eq!(ask(&mut emu, READ, &[five + 0x20]), 9);
    }

    // The code has to come whole, or none of it does
    s.helper.patch(five + 0x20, &10u64.to_le_bytes());
    let page = five & !(PAGE - 1);
    assert_eq!(s.helper.ask(&format!("close {page}")), "done");
    has(
        &refusal(emu.use_code(CodeFrom::Live)),
        "its protection doesn't allow it",
    );
    assert_eq!(ask(&mut emu, READ, &[five + 0x20]), 9);
}

#[test]
fn an_address_that_no_program_has_ends_the_call() {
    let s = setup();
    let mut emu = s.emu();
    // Pages that the process has at the address without the high bit, and that didn't come yet
    let addr = s.overlay() + TEXT + 0x40;
    for high in [1 << 47, 1 << 51] {
        for (function, kind) in [(high | addr, "fetch of 1"), (at(&emu, READ), "read of 8")] {
            let text = fault(&mut emu, &to(function, &[Arg::Int(high | addr)]));
            has(&text, &format!("{kind} bytes at "));
            has(&text, "outside the ones of a program");
        }
    }
}

#[test]
fn a_restore_also_takes_back_code_of_other_modules() {
    let s = setup();
    let mut emu = s.emu();
    let answer = s.overlay() + TEXT + 0x40;
    let before = emu.snapshot().expect("a snapshot");
    assert_eq!(value(&mut emu, &to(answer, &[])), 42);
    emu.write(answer, &hex("b801000000 c3")).expect("it writes");
    assert_eq!(value(&mut emu, &to(answer, &[])), 1);
    emu.restore(before).expect("it goes back");
    assert_eq!(value(&mut emu, &to(answer, &[])), 42);
}

#[test]
fn an_instruction_can_continue_in_a_page_that_is_still_to_come() {
    let mut s = setup();
    let reloc = s.base() + RELOC;
    s.helper.patch(reloc, &hex("78563412 c3"));
    // The pages of the data come first, and the ones around that can be read with them
    assert_eq!(s.helper.ask(&format!("close {reloc}")), "done");
    let mut emu = s.emu();
    assert_eq!(s.helper.ask(&format!("open {reloc}")), "done");
    assert!(emu.read(reloc, 1).is_err());
    emu.write(reloc - 3, &hex("9090b8")).expect("it writes");
    let returned = run(&mut emu, &to(reloc - 3, &[])).expect("it returns");
    assert_eq!((returned.value, returned.instructions), (0x1234_5678, 4));
    emu.write(reloc, &[0]).expect("it writes");
    assert_eq!(value(&mut emu, &to(reloc - 3, &[])), 0x1234_5600);
}

#[test]
fn memory_and_processes_that_go_away_are_faults() {
    let mut s = setup();
    let (first, third) = (s.helper.pages, s.helper.pages + 2 * PAGE);
    let mut emu = s.emu();
    let pid = s.helper.pid();
    assert_eq!(s.helper.ask("free"), "done");
    has(
        &failed(&mut emu, READ, &[first]),
        "there is no memory there",
    );
    has(
        &refusal(emu.bring_and_read(third, 4)),
        "there is no memory there",
    );
    has(&refusal(emu.write(third, &[1])), "there is no memory there");

    let mut s = setup();
    let first = s.helper.pages;
    let mut emu = s.emu();
    ask(&mut emu, READ, &[first]);
    s.helper.child.kill().expect("it ends");
    s.helper.child.wait().expect("it ended");
    let ended = format!("process {} has ended", s.helper.pid());
    assert_ne!(pid, s.helper.pid());
    // What came is still here
    assert_eq!(ask(&mut emu, READ, &[first]), PATTERN);
    assert_eq!(ask(&mut emu, FIVE, &[]), 5);
    has(&failed(&mut emu, READ, &[s.overlay()]), &ended);
    has(&refusal(emu.use_code(CodeFrom::Live)), &ended);
    has(&refusal(emu.code_changes(10)), &ended);
    emu.use_code(CodeFrom::File)
        .expect("the file is still here");
    assert_eq!(ask(&mut emu, FIVE, &[]), 5);
}

#[test]
fn code_that_comes_is_looked_at_before_it_runs() {
    // More fxch in a row than the emulator can translate at once, inside one page and across two
    let row = hex(&("d9c9".repeat(668) + "b807000000 c3"));
    let mut s = setup();
    let (pages, reloc) = (s.helper.pages, s.base() + RELOC);
    let across = reloc - 600;
    s.helper.patch(pages, &row);
    s.helper.patch(across, &row[..600]);
    s.helper.patch(reloc, &row[600..]);
    // The second page comes when the code gets there
    assert_eq!(s.helper.ask(&format!("close {reloc}")), "done");
    let mut emu = s.emu();
    assert_eq!(s.helper.ask(&format!("open {reloc}")), "done");
    assert!(emu.read(pages, 1).is_err() && emu.read(reloc, 1).is_err());
    for at in [pages, across] {
        for _ in 0..2 {
            let returned = run(&mut emu, &to(at, &[])).expect("it returns");
            assert_eq!((returned.value, returned.instructions), (7, 670));
        }
    }

    // lock bt eax, ecx, which ends the emulator when it is translated
    s.helper.patch(pages, &hex("b801000000 f00fa3c8 c3"));
    s.helper.patch(reloc, &hex("a3c8 c3"));
    s.helper.patch(reloc - 2, &hex("f00f"));
    assert_eq!(s.helper.ask(&format!("close {reloc}")), "done");
    let mut emu = s.emu();
    assert_eq!(s.helper.ask(&format!("open {reloc}")), "done");
    for (at, place) in [(pages, pages + 5), (reloc - 2, reloc - 2)] {
        let text = fault(&mut emu, &to(at, &[]));
        has(&text, &format!("invalid instruction in {place:#x}"));
    }
    // The first instruction of a page
    s.helper.patch(pages, &hex("f00fa3c8 c3"));
    let text = fault(&mut s.emu(), &to(pages, &[]));
    has(&text, &format!("invalid instruction in {pages:#x}"));
}

#[test]
fn an_instruction_that_runs_outside_the_emulator_gets_its_operand() {
    let s = setup();
    let mut emu = s.emu();
    // bzhi eax, [rcx], edx
    let code = emu.alloc(16, None, 16).expect("a block");
    emu.write(code, &hex("c4e268f501 c3")).expect("it writes");
    let mut bits = |at: u64| {
        let args = [Arg::Int(at), Arg::Int(16)];
        run(&mut emu, &to(code, &args)).map_err(|e| e.to_string())
    };
    let low = bits(s.helper.pages).expect("it returns").value;
    assert_eq!(low, PATTERN & 0xFFFF);
    let text = bits(s.helper.pages + PAGE).expect_err("a fault");
    has(
        &text,
        &format!("read of 4 bytes at {:#x}", s.helper.pages + PAGE),
    );
    has(&text, CLOSED);
}

#[test]
fn what_the_process_does_not_let_be_written_is_read_only() {
    let s = setup();
    let mut emu = s.emu();
    // A section, the header of the image and another module
    let places = [
        s.base() + RELOC + 0x100,
        s.base() + 0x800,
        s.overlay() + RELOC + 0x100,
    ];
    let copy = emu.builtin("memcpy", None).expect("a function");
    let data = s.base() + DATA;
    let copied = |emu: &mut Emu, to_place: u64| {
        let args = [to_place, data, 4].map(Arg::Int);
        let returned = run(emu, &to(copy, &args));
        returned.map(|r| r.value).map_err(|e| e.to_string())
    };
    // The function finds the page and its protection by itself, also when nothing of that module is here
    assert!(emu.read(places[2], 1).is_err());
    for at in [places[0], places[2]] {
        has(
            &copied(&mut emu, at).expect_err("a fault"),
            &format!("{at:#x} is read-only"),
        );
    }
    assert_eq!(
        copied(&mut emu, s.helper.pages).expect("a copy"),
        s.helper.pages
    );
    for at in places {
        has(&failed(&mut emu, WRITE, &[at, 1]), ", which is read-only,");
        let before = emu.snapshot().expect("a snapshot");
        // The client writes anywhere, and a state goes back
        emu.write(at, &[1]).expect("it writes");
        assert_eq!(ask(&mut emu, READ, &[at]), 1);
        emu.unlock(at, 4).expect("it can be written now");
        ask(&mut emu, WRITE, &[at, 2]);
        assert_eq!(copied(&mut emu, at).expect("a copy"), at);
        emu.restore(before).expect("it goes back");
        assert_eq!(ask(&mut emu, READ, &[at]), 0);
        ask(&mut emu, WRITE, &[at, 3]);
        emu.restore(before).expect("it goes back");
        emu.forget(before).expect("it is forgotten");
    }
    // The header of a module stays as it is when its code, which is the next page, can be written
    let [header, code] = [0x10, TEXT].map(|at| s.overlay() + at);
    emu.unlock(code, 1).expect("it can be written now");
    assert_eq!(copied(&mut emu, code).expect("a copy"), code);
    has(
        &copied(&mut emu, header).expect_err("a fault"),
        &format!("{header:#x} is read-only"),
    );
    let closed = s.helper.pages + PAGE;
    has(&refusal(emu.unlock(closed, 1)), CLOSED);
    // That reason is only of what was asked there
    let text = failed(&mut emu, WRITE, &[header, 1]);
    assert!(!text.contains("of process"), "{text}");
    has(&refusal(emu.unlock(closed, 1)), CLOSED);
    // The end of these elements isn't an address, so nothing is asked of the process
    let sort = emu.builtin("qsort", None).expect("a function");
    let args = [u64::MAX - 8, 4, 8, code].map(Arg::Int);
    let text = fault(&mut emu, &to(sort, &args));
    has(&text, "qsort got a bad pointer, 0xfffffffffffffff7");
    assert!(!text.contains("of process"), "{text}");
    has(
        &refusal(emu.unlock(emu.teb() + 0x4000, 1)),
        "not all in the image",
    );
}

#[test]
fn code_that_the_process_made_writable_can_be_written() {
    let mut s = setup();
    let five = s.base() + TEXT + 0x40 * FIVE;
    let six = 0xC300_0000_06B8;
    has(
        &failed(&mut s.emu(), WRITE, &[five, six]),
        ", which is read-only,",
    );
    assert_eq!(s.helper.ask(&format!("unlock {five}")), "done");
    let mut emu = s.emu();
    let before = emu.snapshot().expect("a snapshot");
    ask(&mut emu, WRITE, &[five, six]);
    assert_eq!(ask(&mut emu, CALL_FIVE, &[]), 6);
    emu.restore(before).expect("it goes back");
    assert_eq!(ask(&mut emu, CALL_FIVE, &[]), 5);
}

#[test]
fn a_built_in_function_knows_what_the_process_has() {
    let mut s = setup();
    let stripes: u64 = s.helper.ask("stripes 8").parse().expect("an address");
    let mut emu = s.emu();
    let protect = emu.builtin("VirtualProtect", None).expect("a function");
    let old = emu.alloc(4, None, 4).expect("a block");
    let before = |emu: &mut Emu, at: u64, size: u64| {
        let args = [at, size, 0x02, old].map(Arg::Int);
        let done = value(emu, &to(protect, &args));
        (done != 0).then(|| dword(emu, old))
    };
    let (writable, locked) = (Some(0x40), Some(0x20));
    let (pages, teb) = (s.helper.pages, emu.teb());
    // Nothing of these is here before the question, and nothing comes because of it
    for (at, size, answer) in [
        (stripes, PAGE, writable),
        (stripes + PAGE, 8, locked),
        (stripes, 8 * PAGE, writable),
        (s.base() + RELOC, 1, locked),
        (pages, 1, writable),
        (teb, 8, writable),
        (0x10, 1, None),
        ((1 << 47) - PAGE, 2 * PAGE, None),
    ] {
        assert_eq!(before(&mut emu, at, size), answer, "{at:#x} {size:#x}");
    }
    assert!(emu.read(stripes, 1).is_err() && emu.read(pages, 1).is_err());
    // The one before it, which is locked, has nothing to do with it when both are here
    emu.bring_and_read(stripes, 3 * PAGE).expect("the pages");
    assert_eq!(before(&mut emu, stripes + 2 * PAGE, 8), writable);
    // The space around the harness isn't of the process, even when it is in use there by now
    let end = emu.heap() + pe_emu::HEAP;
    assert_eq!(s.helper.ask(&format!("take {end}")), "done");
    assert_eq!(before(&mut emu, end, 8), None);
    assert_eq!(before(&mut emu, end - PAGE, PAGE + 1), None);
}

/// Windows answers that it is done, and the program goes on with memory that nobody can know from here.
#[test]
fn virtual_protect_stops_at_a_page_that_the_process_closed() {
    let s = setup();
    let mut emu = s.emu();
    let protect = emu.builtin("VirtualProtect", None).expect("a function");
    let old = emu.alloc(4, None, 4).expect("a block");
    let pages = s.helper.pages;
    // By itself, at the end, and in the middle, also for a protection that lets nobody write
    for (at, size, new, closed) in [
        (pages + PAGE, 1, 0x04, pages + PAGE),
        (pages, PAGE + 1, 0x04, pages + PAGE),
        (pages + PAGE + 8, PAGE, 0x02, pages + PAGE),
        (pages, 3 * PAGE, 0x04, pages + PAGE),
        (pages + 3 * PAGE, PAGE, 0x40, pages + 3 * PAGE),
    ] {
        let args = [at, size, new, old].map(Arg::Int);
        let text = fault(&mut emu, &to(protect, &args));
        has(&text, "VirtualProtect stopped, ");
        has(
            &text,
            &format!("the process closed the page at {closed:#x}, so what it has can't be read"),
        );
    }
    assert_eq!(dword(&emu, old), 0);
    assert!(emu.read(pages, 1).is_err());
    // Between two of them there is one that came already, and the message has the first
    ask(&mut emu, READ, &[pages + 2 * PAGE]);
    let args = [pages, 4 * PAGE, 0x04, old].map(Arg::Int);
    let text = fault(&mut emu, &to(protect, &args));
    has(&text, &format!("closed the page at {:#x}", pages + PAGE));
}

#[test]
fn virtual_protect_copies_nothing() {
    let mut s = setup();
    let stripes: u64 = s.helper.ask("stripes 2000").parse().expect("an address");
    let mut options = s.options();
    // Less than what the pages would take, and they are in more parts than the engine can have
    options.limits.memory = 24 << 20;
    let mut emu = Emu::open(&s.file, options).expect("the emulator starts");
    let protect = emu.builtin("VirtualProtect", None).expect("a function");
    let old = emu.alloc(4, None, 4).expect("a block");
    let unlock = |emu: &mut Emu, at: u64, size: u64| {
        let args = [at, size, 0x04, old].map(Arg::Int);
        (value(emu, &to(protect, &args)), dword(emu, old))
    };
    let locked = stripes + PAGE;
    assert_eq!(unlock(&mut emu, locked, 1999 * PAGE), (1, 0x20));
    for page in [1, 999, 1999] {
        assert!(emu.read(stripes + page * PAGE, 1).is_err());
    }
    // It is known before the page comes, and holds when it does
    assert_eq!(unlock(&mut emu, locked, 1999 * PAGE), (1, 0x40));
    for page in [1, 999, 1999] {
        let at = stripes + page * PAGE;
        ask(&mut emu, WRITE, &[at, page]);
        assert_eq!(ask(&mut emu, READ, &[at]), page);
    }
    // The client can do the same
    let more: u64 = s.helper.ask("stripes 8").parse().expect("an address");
    emu.unlock(more + PAGE, PAGE).expect("it is unlocked");
    assert!(emu.read(more + PAGE, 1).is_err());
    ask(&mut emu, WRITE, &[more + PAGE, 1]);
    has(
        &failed(&mut emu, WRITE, &[more + 3 * PAGE, 1]),
        ", which is read-only,",
    );
    let pages = s.helper.pages;
    let text = refusal(emu.unlock(pages, 3 * PAGE));
    has(&text, "0x3000 bytes at ");
    has(
        &text,
        &format!(
            ", {:#x} of process {} can't be read, {CLOSED}",
            pages + PAGE,
            s.helper.pid()
        ),
    );
    has(
        &refusal(emu.unlock((1 << 47) - PAGE, 1)),
        "outside the ones of a program",
    );
}

#[test]
fn virtual_protect_unlocks_every_page_that_it_was_asked_for() {
    let mut s = setup();
    let stripes: u64 = s.helper.ask("stripes 8").parse().expect("an address");
    let mut emu = s.emu();
    let protect = emu.builtin("VirtualProtect", None).expect("a function");
    let old = emu.alloc(4, None, 4).expect("a block");
    let unlock = |emu: &mut Emu, at: u64, size: u64| {
        let args = [at, size, 0x04, old].map(Arg::Int);
        run(emu, &to(protect, &args)).map(|returned| returned.value)
    };
    // None of these pages is here, and the ones that can only be read are apart from each other
    assert_eq!(unlock(&mut emu, stripes + PAGE, 5 * PAGE).expect("done"), 1);
    assert_eq!(dword(&emu, old), 0x20);
    for page in 1..6 {
        let at = stripes + page * PAGE;
        ask(&mut emu, WRITE, &[at, page]);
        assert_eq!(ask(&mut emu, READ, &[at]), page);
    }
    let after = stripes + 7 * PAGE;
    has(
        &failed(&mut emu, WRITE, &[after, 1]),
        ", which is read-only,",
    );
    // Only a part of the range is here
    assert_eq!(
        unlock(&mut emu, stripes + 6 * PAGE, 2 * PAGE).expect("done"),
        1
    );
    ask(&mut emu, WRITE, &[after, 1]);

    // The process could write to this one when the program asked, and can't when it comes
    let page = s.helper.pages;
    assert_eq!(unlock(&mut emu, page, PAGE).expect("done"), 1);
    assert_eq!(dword(&emu, old), 0x40);
    assert_eq!(s.helper.ask(&format!("lock {page}")), "done");
    ask(&mut emu, WRITE, &[page, 7]);
    assert_eq!(ask(&mut emu, READ, &[page]), 7);
}

#[test]
fn memory_in_too_many_parts_is_a_fault() {
    const COUNT: u64 = 2100;
    // Two pages of code, one of which stays as it is. The system writes the index of thread variables there
    let mut module = module();
    module.tls = None;
    let mut raw = module.build();
    set_flags(&mut raw, b".data\0\0\0", 0x6000_0020);
    let mut s = setup_with(&raw);
    let stripes = s.helper.ask(&format!("stripes {COUNT}"));
    let stripes: u64 = stripes.parse().expect("an address");
    let mut emu = s.emu();
    // The emulator ends this process when it has 4096 parts
    let stopped = (0..COUNT).step_by(8).find_map(|page| {
        let args = [Arg::Int(stripes + page * PAGE)];
        let addr = at(&emu, READ);
        run(&mut emu, &to(addr, &args)).err()
    });
    has(
        &stopped.expect("it stops").to_string(),
        "
  the code reached too many separate parts of the process",
    );
    // Smaller pieces fit for a while longer. Those of 16 pages would touch each other and come together
    for count in [15, 2] {
        let mut fits = |emu: &mut Emu| {
            let piece = s.helper.ask(&format!("stripes {count}"));
            let args = [Arg::Int(piece.parse().expect("an address"))];
            let addr = at(emu, READ);
            run(emu, &to(addr, &args)).is_ok()
        };
        assert!((0..100).any(|_| !fits(&mut emu)));
    }
    // What is here still runs, and the program can still change its code
    ask(&mut emu, WRITE, &[stripes, 1]);
    has(
        &failed(&mut emu, WRITE, &[stripes + PAGE, 1]),
        ", which is read-only,",
    );
    let text = emu.base() + TEXT;
    emu.unlock(text, 1).expect("it can be written now");
    ask(&mut emu, WRITE, &[text, 1]);
}

#[test]
fn a_harness_without_room_is_refused() {
    let s = setup();
    let mut options = s.options();
    options.heap = 1 << 46;
    options.limits.memory = 1 << 47;
    let text = refusal(Emu::open(&s.file, options));
    has(
        &text,
        "free addresses in a row for the harness, lower --heap",
    );
}

#[test]
fn switching_the_code_reaches_the_saved_states() {
    let mut s = setup();
    let five = s.base() + TEXT + 0x40 * FIVE;
    s.helper.patch(five, &hex("b809000000"));
    let mut emu = s.emu();
    // The page of the code is in the state, with this change
    emu.write(five, &hex("b803000000")).expect("it writes");
    let before = emu.snapshot().expect("a snapshot");
    let stubbed = at(&emu, ADDRESS);
    emu.stub(stubbed, 1, pe_emu::Ret::Int, None)
        .expect("it stubs");
    for (code, result) in [(CodeFrom::Live, 9), (CodeFrom::File, 5)] {
        emu.use_code(code).expect("it switches");
        emu.restore(before).expect("it goes back");
        assert_eq!(ask(&mut emu, CALL_FIVE, &[]), result);
        assert_eq!(ask(&mut emu, ADDRESS, &[]), 1);
    }
}

#[test]
fn a_process_that_ends_between_calls_is_a_fault_of_the_next_one() {
    let mut s = setup();
    let (first, other) = (s.helper.pages, s.overlay());
    let mut emu = s.emu();
    let read = at(&emu, READ);
    ask(&mut emu, READ, &[first]);
    s.helper.child.kill().expect("it ends");
    s.helper.child.wait().expect("it ended");
    let args = |at: u64| json!([["int", at]]);
    let cases = [first, first + 8, other, first].map(args);
    let requests = [
        json!({ "op": "calls", "addr": read, "cases": cases }),
        json!({ "op": "call", "addr": read, "args": args(other) }),
        json!({ "op": "read", "addr": other, "size": 1 }),
        json!({ "op": "use_code", "which": "live" }),
        json!({ "op": "calls", "addr": read, "cases": [args(first)] }),
    ];
    let input: String = requests
        .iter()
        .map(|r| {
            format!(
                "{r}
"
            )
        })
        .collect();
    let mut output = Vec::new();
    pe_emu::serve::serve(&mut emu, &mut input.as_bytes(), &mut output).expect("it ends well");
    let output = String::from_utf8(output).expect("UTF-8");
    let replies: Vec<Value> = output
        .lines()
        .skip(1)
        .map(|l| serde_json::from_str(l).expect("JSON"))
        .collect();
    let ended = format!("process {} has ended", s.helper.pid());
    let why = |reply: &Value, kind: &str| has(reply[kind].as_str().expect("a reason"), &ended);
    // The code needed it while it ran
    why(&replies[0], "fault");
    assert_eq!(replies[0]["values"], json!([PATTERN, PATTERN]));
    assert_eq!(replies[0]["case"], 2);
    why(&replies[1], "fault");
    // The client asked for it
    why(&replies[2], "error");
    why(&replies[3], "error");
    assert_eq!(replies[4], json!({ "values": [PATTERN] }));
}

#[test]
fn an_import_runs_the_code_of_the_process() {
    let s = setup();
    let mut emu = s.emu();
    // Code that comes in the middle of a call doesn't run anything twice
    let import = to(at(&emu, IMPORT), &[]);
    let returned = run(&mut emu, &import).expect("it returns");
    assert_eq!((returned.value, returned.instructions), (42, 6));
    // The pages around it came with it
    emu.read(s.overlay(), 4 * PAGE).expect("the module");
    let answer = s.overlay() + TEXT + 0x40;
    assert_eq!(
        emu.place_name(answer),
        format!("{answer:#x} overlay.dll+0x1040")
    );
    let own = emu.base() + TEXT;
    assert_eq!(emu.place_name(own), format!("{own:#x}"));
    // The place that fails is in the other module, which can be replaced as well
    emu.write(answer, &hex("488b01 c3")).expect("it writes");
    has(
        &failed(&mut emu, IMPORT, &[8]),
        &format!("in {answer:#x} overlay.dll+0x1040, running"),
    );
    emu.stub("overlay.dll!answer", 3, pe_emu::Ret::Int, None)
        .expect("it stubs");
    assert_eq!(ask(&mut emu, IMPORT, &[]), 3);
}

#[test]
fn a_built_in_function_reads_the_memory_of_the_process() {
    let folder = Folder::new();
    let pe = pe(&["4883ec28 ff15b6130000 4883c428 c3"])
        .x64()
        .library(1)
        .imports("msvcrt.dll", &["strlen"]);
    let file = folder.file("module.dll", &pe.build());
    let mut helper = Helper::start(&[&file], |_| {});
    let (pages, options) = (
        helper.pages,
        Options {
            process: source(&helper, CodeFrom::File),
            ..Options::default()
        },
    );
    helper.patch(pages + 0x20, b"text\0");
    let mut emu = Emu::open(&file, options).expect("the emulator starts");
    assert_eq!(ask(&mut emu, 1, &[pages + 0x20]), 4);
    let text = failed(&mut emu, 1, &[pages + PAGE]);
    has(&text, "strlen got a bad pointer");
    has(&text, CLOSED);
}

#[cfg(windows)]
#[test]
fn a_pointer_that_the_process_encoded_is_decoded_with_its_secret() {
    let pe = pe(&[
        "4883ec28 ff15b6130000 4883c428 c3",
        "4883ec28 ff157e130000 4883c428 c3",
    ])
    .x64()
    .library(1)
    .imports("kernel32.dll", &["DecodePointer", "EncodePointer"]);
    let mut s = setup_with(&pe.build());
    let mut emu = s.emu();
    for pointer in [0u64, 0x1_4000_1234] {
        let encoded = s.helper.ask(&format!("encode {pointer}"));
        let encoded = encoded.parse().expect("a number");
        assert_ne!(encoded, pointer);
        assert_eq!(ask(&mut emu, 1, &[encoded]), pointer);
        assert_eq!(ask(&mut emu, 2, &[pointer]), encoded);
    }
}

#[test]
fn a_built_in_function_with_a_secret_is_the_one_of_the_process() {
    let mut s = setup();
    let mut emu = s.emu();
    let names = ["DecodePointer", "kernel32.dll!EncodePointer"];
    let text = refusal(emu.on_builtin(s.base() + TEXT, names[0], None));
    has(
        &text,
        "DecodePointer uses a secret of the process, so it can't",
    );
    if cfg!(windows) {
        let [decode, encode] = names.map(|name| emu.builtin(name, None).expect("an address"));
        let encoded = s.helper.ask("encode 4660").parse().expect("a number");
        let arg = |number| [Arg::Int(number)];
        assert_eq!(value(&mut emu, &to(decode, &arg(encoded))), 4660);
        assert_eq!(value(&mut emu, &to(encode, &arg(4660))), encoded);
        return;
    }
    for name in names {
        let text = refusal(emu.builtin(name, None));
        has(&text, "uses a secret of the process, and process ");
        has(&text, "doesn't have exactly one ntdll.dll of its bits");
    }
}

#[test]
fn a_thread_slot_is_one_that_the_process_has_free() {
    let mut s = setup();
    let mut emu = s.emu();
    let alloc = emu.builtin("TlsAlloc", None).expect("a function");
    if cfg!(windows) {
        let first = value(&mut emu, &to(alloc, &[]));
        assert_eq!(s.helper.ask("slot"), first.to_string());
        // The next emulator sees that one in use
        let mut emu = s.emu();
        let alloc = emu.builtin("TlsAlloc", None).expect("a function");
        let mut taken = vec![first];
        while taken.len() <= 64 {
            let slot = match run(&mut emu, &to(alloc, &[])) {
                Ok(done) => done.value,
                Err(e) => return has(&e.to_string(), "TlsAlloc, all 64 slots are taken"),
            };
            assert!(slot < 64 && !taken.contains(&slot));
            taken.push(slot);
        }
        panic!("the slots don't end");
    }
    let text = fault(&mut emu, &to(alloc, &[]));
    has(
        &text,
        "TlsAlloc stopped, the thread slots that the process uses aren't known, only Windows",
    );
}

#[test]
fn a_built_in_function_finds_arguments_in_a_page_that_is_still_to_come() {
    // It calls sprintf(rdx, r8, 1, 2, ...) with the stack at rcx
    let pe =
        pe(&["53 4889e3 4889cc 4889d1 4c89c2 41b801000000 41b902000000 ff15a1130000 4889dc 5b c3"])
            .x64()
            .library(1)
            .imports("msvcrt.dll", &["sprintf"]);
    let mut s = setup_with(&pe.build());
    // The return address goes to the end of a page and the arguments are in the next one
    let stack = s.base() + RELOC;
    s.helper.patch(stack + 0x20, &3u64.to_le_bytes());
    s.helper.patch(stack + 0x28, &1.5f64.to_le_bytes());
    assert_eq!(s.helper.ask(&format!("close {stack}")), "done");
    for format in [&b"%d %d %d\0"[..], b"%d %d %.0d%.1f\0"] {
        let mut emu = s.emu();
        let text = emu.alloc(64, None, 16).expect("a block");
        emu.write(text + 32, format).expect("it writes");
        assert_eq!(s.helper.ask(&format!("open {stack}")), "done");
        let length = ask(&mut emu, 1, &[stack, text, text + 32]);
        let written = emu.read(text, length).expect("the text");
        assert!(
            [&b"1 2 3"[..], b"1 2 31.5"].contains(&&written[..]),
            "{written:?}"
        );
        assert_eq!(s.helper.ask(&format!("close {stack}")), "done");
    }
}

#[test]
fn a_built_in_function_finds_a_fixed_argument_in_a_page_that_is_still_to_come() {
    // It calls __stdio_common_vsprintf(0, rdx, 64, r8, locale, list) with the stack at rcx
    let pe = pe(&["53 4889e3 4889cc 31c9 4d89c1 41b840000000 ff15a8130000 4889dc 5b c3"])
        .x64()
        .library(1)
        .imports(
            "api-ms-win-crt-stdio-l1-1-0.dll",
            &["__stdio_common_vsprintf"],
        );
    let mut s = setup_with(&pe.build());
    let (stack, list) = (s.base() + RELOC, s.helper.pages);
    s.helper.patch(list, &7u64.to_le_bytes());
    s.helper.patch(stack + 0x20, &[0; 8]);
    s.helper.patch(stack + 0x28, &list.to_le_bytes());
    assert_eq!(s.helper.ask(&format!("close {stack}")), "done");
    let mut emu = s.emu();
    assert_eq!(s.helper.ask(&format!("open {stack}")), "done");
    let text = emu.alloc(64, None, 16).expect("a block");
    emu.write(text + 32, b"%d\0").expect("it writes");
    assert_eq!(ask(&mut emu, 1, &[stack, text, text + 32]), 1);
    assert_eq!(emu.read(text, 2).expect("the text"), b"7\0");
}

#[test]
fn the_options_of_printf_are_the_ones_of_the_process() {
    // The start-up function of Visual C++, which sets 0x24 and 2, and the ones that return where the options are
    let module = pe(&[
        "4883ec28 e837000000 48830824 e86e000000 48830802 4883c428 c3",
        "488d0579100000 c3",
        "488d0541100000 c3",
    ])
    .x64()
    .library(1);
    // By itself the file gives what the function would set
    let options = DATA + 0x100;
    let alone = module.emu().read(BASE64 + options, 1);
    assert_eq!(alone.expect("the options"), [0x24]);
    let mut raw = module.build();
    for among_code in [false, true] {
        if among_code {
            set_flags(&mut raw, b".data\0\0\0", 0xE000_0020);
        }
        let mut s = setup_with(&raw);
        let at = s.base() + options;
        // The bit that is missing rounds a tie to even
        for (value, text) in [(0, "3"), (0x04, "3"), (0x24, "2")] {
            s.helper.patch(at, &[value]);
            let mut emu = s.emu();
            let sprintf = emu.builtin("sprintf", None).expect("a function");
            let block = emu.alloc(0x40, None, 16).expect("a block");
            emu.write(block + 0x20, b"%.0f\0").expect("it writes");
            let args = [Arg::Int(block), Arg::Int(block + 0x20), double(2.5)];
            for code in [CodeFrom::File, CodeFrom::Live, CodeFrom::File] {
                emu.use_code(code).expect("it switches");
                assert_eq!(emu.read(at, 1).expect("the options"), [value]);
                run(&mut emu, &to(sprintf, &args)).expect("it returns");
                let written = emu.read(block, 2).expect("the text");
                assert_eq!(written, format!("{text}\0").as_bytes(), "{value:#x}");
            }
            // They are zero in the file, so another value differs when they are among the code
            let changes = emu.code_changes(10).expect("it compares").changes;
            let places: Vec<_> = changes.iter().map(|c| c.at).collect();
            let expected = if among_code && value != 0 {
                vec![at]
            } else {
                vec![]
            };
            assert_eq!(places, expected);
            let (status, out, _) = tool(&s, "diff", &[]);
            assert_eq!(
                (status, out.contains("no code differs")),
                (0, places.is_empty())
            );
        }
    }
}

#[test]
fn thread_variables_start_as_in_the_file_at_the_index_of_the_process() {
    let mut s = setup();
    let base = s.base();
    s.helper.patch(base + DATA + TLS_VALUES, &[9; 4]);
    s.helper.patch(base + DATA + TLS_INDEX, &[3, 0, 0, 0]);
    assert_eq!(ask(&mut s.emu(), TLS, &[]), 0x1234_5678);
    s.helper.patch(base + DATA + TLS_INDEX, &[0, 2, 0, 0]);
    has(
        &refusal(Emu::open(&s.file, s.options())),
        "gave the index 512 to the thread variables",
    );
}

#[test]
fn memory_of_the_process_counts_in_the_limit() {
    let s = setup();
    let spent = |memory: u64| {
        let mut options = s.options();
        options.heap = 2 * PAGE;
        options.limits.memory = memory;
        Emu::open(&s.file, options)
    };
    let start = (1..2000).map(|n| n * 2 * PAGE).find(|m| spent(*m).is_ok());
    let start = start.expect("a limit that is enough");
    let mut emu = spent(start + 2 * PAGE).expect("the emulator starts");
    // What doesn't come takes nothing
    for _ in 0..3 {
        has(&failed(&mut emu, READ, &[0x10]), "there is no memory there");
    }
    ask(&mut emu, READ, &[s.helper.pages]);
    let text = failed(&mut emu, READ, &[s.helper.pages + 2 * PAGE]);
    has(&text, "memory of the process needs 8192 bytes");
    has(&text, "raise --max-memory");
    // The first one is still there
    ask(&mut emu, READ, &[s.helper.pages]);

    // A group is only taken when all of it fits, and gives back what didn't come. So the limit at which that matters
    // is one of these, and each has room for the two pages
    for pages in (8..=64).step_by(2) {
        let mut emu = spent(start + pages * PAGE).expect("the emulator starts");
        ask(&mut emu, READ, &[s.helper.pages]);
        ask(&mut emu, READ, &[s.helper.pages + 2 * PAGE]);
    }
}

#[test]
fn the_copy_of_the_code_counts_in_the_limit() {
    let mut module = module();
    module.tls = None;
    let one = module.build();
    let mut two = one.clone();
    set_flags(&mut two, b".reloc\0\0", 0x6000_0020);
    let needed = |raw: &[u8]| {
        let s = setup_with(raw);
        let opens = |pages: &u64| {
            let mut options = s.options();
            options.heap = 2 * PAGE;
            options.limits.memory = pages * PAGE;
            Emu::open(&s.file, options).is_ok()
        };
        (1..4000).find(opens).expect("a limit that is enough")
    };
    // One more page of code needs the page and the copy of it
    assert_eq!(needed(&two), needed(&one) + 2);
}

#[test]
fn the_harness_covers_nothing_of_the_process() {
    let mut s = setup();
    let mut emu = s.emu();
    let process = s.helper.open();
    let end = emu.heap() + pe_emu::HEAP;
    // The guard and the stack come before the thread block
    let start = emu.teb() - 0x20_0000;
    for page in (start..end).step_by(PAGE as usize) {
        assert!(process.read(page, &mut [0]).is_err(), "{page:#x} is in use");
    }
    let near = |at: u64| at.abs_diff(emu.base()) < 0x4000_0000;
    assert!(near(start) && near(emu.teb()));
    // An import leads to another module and takes no addresses here
    assert_eq!(emu.heap() - emu.teb(), 0x2_0000);
    emu.stub(at(&emu, FIVE), 1, pe_emu::Ret::Int, None)
        .expect("a jump of five bytes reaches it");
    // The space around the regions is never asked for in the process, even when it is in use there by now
    assert_eq!(s.helper.ask(&format!("take {end}")), "done");
    let text = failed(&mut emu, READ, &[end]);
    has(&text, "read of 8 bytes at ");
    assert!(!text.contains("of process"), "{text}");
}

#[test]
fn a_block_can_have_pages_that_are_here_between_others_that_are_not() {
    // Without a writable section, nothing comes before it is needed
    let mut module = module();
    module.tls = None;
    let mut raw = module.build();
    set_flags(&mut raw, b".data\0\0\0", 0x4000_0040);
    let s = setup_with(&raw);
    let mut emu = s.emu();
    let base = emu.base();
    assert!(emu.read(base, 1).is_err() && emu.read(base + DATA, 1).is_err());
    let all = emu.bring_and_read(base, 4 * PAGE).expect("the image");
    assert_eq!(
        (&all[..2], &all[DATA as usize..][..4]),
        (&b"MZ"[..], &b"file"[..])
    );
}

#[test]
fn data_that_would_take_much_of_the_limit_waits_until_it_is_needed() {
    let mut module = module();
    module.tls = None;
    let s = setup_with(&module.build());
    let spent = |memory: u64| {
        let mut options = s.options();
        options.heap = 2 * PAGE;
        options.limits.memory = memory;
        Emu::open(&s.file, options)
    };
    let start = (1..2000).map(|n| n * 2 * PAGE).find(|m| spent(*m).is_ok());
    let start = start.expect("a limit that is enough");
    let mut emu = spent(start + 2 * PAGE).expect("the emulator starts");
    let data = emu.base() + DATA;
    assert!(emu.read(data, 4).is_err());
    assert_eq!(emu.bring_and_read(data, 4).expect("the data"), b"file");
    let emu = spent(start + 100 * PAGE).expect("the emulator starts");
    assert_eq!(emu.read(data, 4).expect("the data"), b"file");
}

#[test]
fn changed_pages_of_the_process_count_in_a_snapshot() {
    let s = setup();
    let count = |changed: bool| {
        let mut options = s.options();
        options.heap = 2 * PAGE;
        options.limits.memory = 4 << 20;
        let mut emu = Emu::open(&s.file, options).expect("the emulator starts");
        for page in [s.helper.pages, s.helper.pages + 2 * PAGE] {
            ask(&mut emu, READ, &[page]);
            if changed {
                ask(&mut emu, WRITE, &[page, 1]);
            }
        }
        (0..2000).take_while(|_| emu.snapshot().is_ok()).count()
    };
    let (same, changed) = (count(false), count(true));
    assert!(0 < changed && changed < same, "{changed} and {same}");
}

#[test]
fn an_import_among_the_code_keeps_what_the_process_has() {
    let mut module = module();
    module.tls = None;
    let mut raw = module.build();
    set_flags(&mut raw, b".data\0\0\0", 0x6000_0020);
    let s = setup_with(&raw);
    let mut emu = s.emu();
    assert_eq!(emu.code_changes(10).expect("it compares").changes, []);
    let (status, out, _) = tool(&s, "diff", &[]);
    assert_eq!((status, out.as_str()), (0, "no code differs\n"));
    assert_eq!(ask(&mut emu, IMPORT, &[]), 42);
    for code in [CodeFrom::Live, CodeFrom::File] {
        emu.use_code(code).expect("it switches");
        assert_eq!(ask(&mut emu, IMPORT, &[]), 42);
    }
}

fn compared(s: &Setup) -> Compared {
    s.emu().code_changes(1000).expect("it compares")
}

/// Text of the bytes that differ, up to the last one, before and after a change.
fn differing(old: &[u8], new: &[u8]) -> [String; 2] {
    let size = old
        .iter()
        .zip(new)
        .rposition(|(a, b)| a != b)
        .map_or(0, |i| i + 1);
    [old, new].map(|raw| raw[..size].iter().map(|b| format!("{b:02x}")).collect())
}

fn relative(from: u64, to: u64) -> [u8; 4] {
    (to.wrapping_sub(from + 4) as i32).to_le_bytes()
}

#[test]
fn a_hook_is_listed_with_the_module_that_it_leads_to() {
    let mut s = setup();
    let (base, answer) = (s.base(), s.overlay() + TEXT + 0x40);
    assert_eq!(compared(&s).changes, []);
    let place = |s: &Setup| {
        let emu = s.emu();
        let found = emu.code_changes(1000).expect("it compares");
        let [change] = &found.changes[..] else {
            panic!("one change was expected and not {found:?}");
        };
        let jump = change.jump.as_ref();
        (change.at, jump.map(|jump| emu.jump_place(jump)))
    };
    let (five, original) = (
        base + TEXT + 0x40 * FIVE,
        hex("b805000000 c3cccccccccccccccc"),
    );
    let overlay = Some("overlay.dll+0x1040".to_string());

    let near = [&[0xE9][..], &relative(five + 1, answer)].concat();
    let slot = relative(five + 2, base + DATA + 0x900);
    let through = [&[0xFF, 0x25][..], &slot].concat();
    let register = [&[0x48, 0xB8][..], &answer.to_le_bytes(), &[0xFF, 0xE0]].concat();
    s.helper.patch(base + DATA + 0x900, &answer.to_le_bytes());
    for code in [near, through, register] {
        s.helper.patch(five, &code);
        assert_eq!(place(&s), (five, overlay.clone()));
        s.helper.patch(five, &original);
    }

    // Only the operand of the call changes, and the instruction starts before it
    let call = base + TEXT + 0x40 * CALL_FIVE + 4;
    let operand = s.emu().read(call + 1, 4).expect("the code");
    s.helper.patch(call + 1, &relative(call + 1, answer));
    let (at, to) = place(&s);
    assert!((call + 1..call + 5).contains(&at));
    assert_eq!(to, overlay);
    s.helper.patch(call + 1, &relative(call + 1, five + 1));
    assert_eq!(
        place(&s).1,
        Some(format!("{:#x}, in the same image", five + 1))
    );
    s.helper.patch(call + 1, &operand);

    // A stop outside the modules, which leads to one in the end
    let pages = s.helper.pages;
    let absolute = [&[0x48, 0xB8][..], &pages.to_le_bytes(), &[0xFF, 0xE0]].concat();
    s.helper.patch(five, &absolute);
    assert_eq!(
        place(&s),
        (five, Some(format!("{pages:#x}, outside any module")))
    );
    let stop = [&[0xFF, 0x25, 0, 0, 0, 0][..], &answer.to_le_bytes()].concat();
    s.helper.patch(pages, &stop);
    assert_eq!(place(&s), (five, overlay.clone()));
    // The same at the end of a page, before one that can't be read
    let last = pages + PAGE - stop.len() as u64;
    s.helper.patch(last, &stop);
    let absolute = [&[0x48, 0xB8][..], &last.to_le_bytes(), &[0xFF, 0xE0]].concat();
    s.helper.patch(five, &absolute);
    assert_eq!(place(&s), (five, overlay));

    // A constant is only a constant
    s.helper.patch(five, &original);
    s.helper.patch(five + 1, &[0x75]);
    assert_eq!(place(&s), (five + 1, None));
}

#[test]
fn the_changes_have_a_limit_and_code_that_is_closed_is_told() {
    // On Linux a module is found by the code that the process can run, and one section is closed below
    let mut raw = module().build();
    set_flags(&mut raw, b".reloc\0\0", 0x6000_0020);
    let mut s = setup_with(&raw);
    let code = s.base() + TEXT;
    s.helper.patch(code + 0x40 * FIVE + 1, &[6]);
    s.helper.patch(code + 0x40 * READ, &[0x90]);
    // The slot of an import is not code, and is in another section here
    let emu = s.emu();
    let all = emu.code_changes(10).expect("it compares");
    let list: Vec<_> = all
        .changes
        .iter()
        .map(|c| (c.at, &c.file[..], &c.memory[..]))
        .collect();
    assert_eq!(
        list,
        [
            (code + 0x40 * READ, &[0x48][..], &[0x90][..]),
            (code + 0x40 * FIVE + 1, &[5], &[6])
        ]
    );
    assert!(!all.more && all.unread.is_empty());
    let one = emu.code_changes(1).expect("it compares");
    assert_eq!((one.changes.len(), one.more), (1, true));
    assert!(!emu.code_changes(2).expect("it compares").more);

    let mut live = s.emu();
    assert_eq!(s.helper.ask(&format!("close {code}")), "done");
    let closed = emu.code_changes(10).expect("it compares");
    assert_eq!(closed.changes, []);
    assert_eq!(closed.unread.first(), Some(&(code..code + PAGE)));
    assert_eq!(closed.unread.len(), 1);
    let mut output = Vec::new();
    let request = format!("{}\n", json!({ "op": "code_changes" }));
    pe_emu::serve::serve(&mut s.emu(), &mut request.as_bytes(), &mut output).expect("it ends well");
    let output = String::from_utf8(output).expect("UTF-8");
    let reply: Value = serde_json::from_str(output.lines().nth(1).expect("a reply")).expect("JSON");
    // The size and not the end
    assert_eq!(reply["unread"], json!([[code, PAGE]]));
    has(
        &refusal(live.use_code(CodeFrom::Live)),
        "its protection doesn't allow it",
    );
    assert_eq!(ask(&mut live, FIVE, &[]), 5);
    let (status, out, err) = tool(&s, "diff", &[]);
    assert_eq!(
        (status, out),
        (
            1,
            format!(
                "no code differs\n  not compared, the process doesn't let 0x1000 bytes at {code:#x} be read\n"
            )
        )
    );
    assert_eq!(
        err,
        "pe-emu: some of the code wasn't compared, the end of the list says what\n"
    );
}

#[test]
fn the_process_ends_the_run_as_it_started() {
    let mut s = setup();
    let before = (s.helper.ask("sum"), s.helper.ask("rights"));
    let pages = s.helper.pages;
    let mut emu = s.emu();
    let saved = emu.snapshot().expect("a snapshot");
    for place in [
        pages,
        pages + 2 * PAGE,
        emu.base() + DATA,
        s.overlay() + DATA,
    ] {
        ask(&mut emu, WRITE, &[place, 1]);
    }
    failed(&mut emu, WRITE, &[pages + PAGE, 1]);
    assert_eq!(ask(&mut emu, IMPORT, &[]), 42);
    emu.stub(at(&emu, FIVE), 1, pe_emu::Ret::Int, None)
        .expect("it stubs");
    emu.use_code(CodeFrom::Live).expect("it switches");
    emu.code_changes(10).expect("it compares");
    emu.restore(saved).expect("it goes back");
    assert_eq!((s.helper.ask("sum"), s.helper.ask("rights")), before);
}

#[test]
fn only_the_process_that_was_named_and_the_build_that_it_loaded() {
    let s = setup();
    let open = |change: &dyn Fn(&mut Options), file: &Path| {
        let mut options = s.options();
        change(&mut options);
        refusal(Emu::open(file, options))
    };
    let same = |_: &mut Options| {};
    // Without a name, the program has to be the file
    let unnamed = |o: &mut Options| {
        if let Some(source) = &mut o.process {
            source.program = None;
        }
    };
    has(
        &open(&unnamed, &s.file),
        "and not module.dll. Check the number, or name the program with --process",
    );
    has(
        &open(&|o| o.base = Some(0x1000_0000), &s.file),
        "--base can't be used with --pid",
    );
    let folder = Folder::new();
    let mut other = module();
    other.stamp = 7;
    let build = folder.file("module.dll", &other.build());
    has(
        &open(&same, &build),
        "another build of module.dll loaded, with another time stamp",
    );
    let absent = folder.file("absent.dll", &other.build());
    has(
        &open(&same, &absent),
        "absent.dll isn't loaded in the process",
    );
    let nobody = |o: &mut Options| {
        if let Some(source) = &mut o.process {
            source.pid = NOBODY;
        }
    };
    has(&open(&nobody, &s.file), "there is no process 4294967292");
    let image = Image::load(&module().build(), None, 1 << 30).expect("the image loads");
    has(&refusal(Emu::new(image, s.options())), "so it needs open");

    let mut plain = module().emu();
    has(
        &refusal(plain.use_code(CodeFrom::Live)),
        "there is no process",
    );
    has(&refusal(plain.code_changes(1)), "there is no process");
    assert_eq!(plain.pid(), None);
}

#[test]
fn diff_has_a_time_to_list_the_modules() {
    let s = setup();
    let (code, _, text) = tool(&s, "diff", &["--max-seconds", "0"]);
    assert_eq!(code, 2);
    has(&text, "the modules can't be listed, there was no time");
    assert_eq!(tool(&s, "diff", &["--max-seconds", "60"]).0, 0);
}

/// The command with FILE and the options of the process of the test.
fn tool(s: &Setup, command: &str, args: &[&str]) -> (i32, String, String) {
    tool_into(s, command, args, Stdio::piped())
}

fn tool_into(
    s: &Setup,
    command: &str,
    args: &[&str],
    to: impl Into<Stdio>,
) -> (i32, String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_pe-emu"))
        .arg(command)
        .arg(&s.file)
        .args([
            "--pid",
            &s.helper.pid().to_string(),
            "--process",
            &own_name(),
        ])
        .args(args)
        .stdin(Stdio::null())
        .stdout(to)
        .output()
        .expect("the program starts");
    let text = |raw| String::from_utf8(raw).expect("UTF-8");
    (
        output.status.code().expect("a status"),
        text(output.stdout),
        text(output.stderr),
    )
}

#[test]
fn a_reader_that_stops_early_has_its_own_status() {
    let s = setup();
    let (reader, writer) = std::io::pipe().expect("a pipe");
    drop(reader);
    let (status, _, err) = tool_into(&s, "diff", &[], writer);
    assert_eq!((status, err.as_str()), (141, ""));
}

#[test]
#[cfg(unix)]
fn a_comparison_that_cannot_be_written_is_an_error() {
    let s = setup();
    let read_only = std::fs::File::open("/dev/null").expect("the device");
    let (status, _, err) = tool_into(&s, "diff", &[], read_only);
    assert_eq!(status, 2);
    has(&err, "pe-emu: Bad file descriptor");
}

#[test]
fn the_command_line_takes_the_process() {
    let mut s = setup();
    let (base, answer) = (s.base(), s.overlay() + TEXT + 0x40);
    let (five, read) = (base + TEXT + 0x40 * FIVE, base + TEXT + 0x40 * READ);
    let jump = [&[0xE9][..], &relative(five + 1, answer)].concat();
    s.helper.patch(five, &jump);
    s.helper.patch(read, &[0x90; 3]);

    let five_text = format!("{five:#x}");
    for (code, result) in [("file", "0x5"), ("live", "0x2a")] {
        let (status, out, _) = tool(&s, "call", &[&five_text, "--code", code]);
        assert_eq!((status, out), (0, format!("returned {result}\n")));
    }
    let (status, out, _) = tool(&s, "call", &[&five_text]);
    assert_eq!((status, out), (0, "returned 0x5\n".into()));
    let (status, _, err) = tool(&s, "call", &[&five_text, "--code", "other"]);
    assert_eq!(
        (status, err.as_str()),
        (2, "pe-emu: there is no code called other\n")
    );

    let names = s.file.with_extension("txt");
    // As the file has it, and not the process
    let named = module().at(FIVE as usize);
    std::fs::write(&names, format!("{named:#x} Update\n")).expect("the names");
    let names = names.to_str().expect("a path");
    let (status, out, err) = tool(&s, "diff", &["--names", names]);
    assert_eq!((status, err.as_str()), (0, ""));
    let [old, new] = differing(&hex("b805000000"), &jump);
    let update =
        format!("  {five:#x} Update\n    {five:#x}  {old} -> {new}  to overlay.dll+0x1040\n");
    // The operand of the jump can have a byte of the code that was there
    let pairs = hex("488b01b805000000").into_iter();
    let pairs = pairs.zip([&[0x90; 3][..], &jump].concat());
    let size = pairs.filter(|(old, new)| old != new).count();
    let title = format!("{size} bytes of code differ in 2 functions\n");
    let first = format!("  {read:#x}\n    {read:#x}  488b01 -> 909090\n");
    assert_eq!(out, format!("{title}{first}{update}"));
    for only in ["update", &format!("{five:X}")[2..]] {
        let (_, out, _) = tool(&s, "diff", &["--names", names, "--only", only]);
        assert_eq!(out, format!("{title}{update}"));
    }
    let (_, out, _) = tool(&s, "diff", &["--only", "nothing"]);
    assert_eq!(
        out,
        format!("{title}  none of them has the text of --only\n")
    );
    let (_, out, _) = tool(&s, "diff", &["--limit", "1"]);
    assert_eq!(
        out,
        format!("{title}{first}  and 1 more function, raise --limit or choose with --only\n")
    );
    let (status, _, err) = tool(&s, "diff", &["--base", "0x10000"]);
    assert_eq!(status, 2);
    has(&err, "invalid option '--base'");

    // Bytes far from each other after the function, which belong to it because no other has a name
    for i in 0..20 {
        s.helper.patch(five + 0x200 + 0x20 * i, &[0x90]);
    }
    let (_, out, _) = tool(&s, "diff", &["--names", names, "--only", "update"]);
    assert_eq!(out.lines().count(), 2 + 16 + 1);
    has(&out, "\n    and 5 more changes\n");
}

#[test]
fn the_options_of_a_process_need_its_number() {
    let run = |args: &[&str]| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_pe-emu"));
        let output = command.args(args).stdin(Stdio::null()).output();
        let output = output.expect("the program starts");
        let text = String::from_utf8(output.stderr).expect("UTF-8");
        (output.status.code(), text)
    };
    for args in [
        &["call", "a.exe", "1", "--code", "live"][..],
        &["call", "a.exe", "1", "--process", "b.exe"],
        &["diff", "a.exe", "--process", "b.exe"],
    ] {
        let (status, text) = run(args);
        assert_eq!(status, Some(2));
        has(
            &text,
            "--process and --code need the number of the process, in --pid",
        );
    }
    has(
        &run(&["diff", "a.exe"]).1,
        "diff needs the number of the process, in --pid",
    );
    has(
        &run(&["diff", "a.exe", "--pid", "0x100000000"]).1,
        "too large for the number of a process",
    );
}

#[test]
fn the_protocol_switches_and_compares_the_code() {
    let mut s = setup();
    let (five, answer) = (s.base() + TEXT + 0x40 * FIVE, s.overlay() + TEXT + 0x40);
    let jump = [&[0xE9][..], &relative(five + 1, answer)].concat();
    s.helper.patch(five, &jump);
    let mut emu = s.emu();
    let requests = [
        json!({ "op": "call", "addr": five }),
        json!({ "op": "use_code", "which": "live" }),
        json!({ "op": "call", "addr": five }),
        json!({ "op": "use_code", "which": "other" }),
        json!({ "op": "code_changes" }),
        json!({ "op": "code_changes", "limit": 0 }),
        json!({ "op": "read", "addr": s.helper.pages, "size": 2 }),
        json!({ "op": "read", "addr": s.helper.pages + PAGE, "size": 2 }),
        json!({ "op": "on", "addr": five, "handler": 0 }),
        json!({ "op": "call", "addr": five }),
        json!({ "op": "use_code", "which": "file" }),
        json!({ "op": "return", "value": 1 }),
    ];
    let input: String = requests.iter().map(|r| format!("{r}\n")).collect();
    let mut output = Vec::new();
    pe_emu::serve::serve(&mut emu, &mut input.as_bytes(), &mut output).expect("it ends well");
    let output = String::from_utf8(output).expect("UTF-8");
    let replies: Vec<Value> = output
        .lines()
        .map(|l| serde_json::from_str(l).expect("JSON"))
        .collect();
    assert_eq!(replies[0]["pid"], s.helper.pid());
    assert_eq!(replies[1]["value"], 5);
    assert_eq!(replies[3]["value"], 42);
    assert_eq!(replies[4]["error"], "which is not file or live");
    let [old, new] = differing(&hex("b805000000"), &jump);
    let expected = json!({
        "changes": [[five, old, new]],
        "targets": [[five, answer, "overlay.dll+0x1040"]],
        "unread": [],
        "more": false,
    });
    assert_eq!(replies[5], expected);
    assert_eq!(replies[6]["more"], true);
    assert_eq!(replies[7]["data"], "5a5a");
    has(replies[8]["error"].as_str().expect("an error"), CLOSED);
    assert_eq!(replies[10]["handler"], 0);
    has(
        replies[11]["error"].as_str().expect("an error"),
        "can't be switched while a handler is running",
    );
    assert_eq!(replies[12]["value"], 1);
}

/// The names of what would change another process, start code in it, pause it or debug it. A function that is looked
/// up by name while the program runs has its name in the file as well. `OpenThread` and `TerminateProcess` are there, for
/// Unicorn to wait for its own threads and for the C runtime to end the program.
#[test]
fn the_executable_has_no_way_to_change_a_process() {
    let file = std::fs::read(env!("CARGO_BIN_EXE_pe-emu")).expect("the executable");
    let holds = |name: &str| {
        let wide: Vec<u8> = name.encode_utf16().flat_map(u16::to_le_bytes).collect();
        // As a symbol, which ends in zero, because a message can have the word ptrace
        let name = [name.as_bytes(), &[0]].concat();
        let find = |text: &[u8]| {
            let mut places = file.windows(text.len()).enumerate();
            let whole = |at: usize| at == 0 || !file[at - 1].is_ascii_alphanumeric();
            places.any(|(at, w)| w[0] == text[0] && w == text && whole(at))
        };
        find(&name) || find(&wide)
    };
    // The search finds what is there
    if cfg!(windows) {
        assert!(holds("ReadProcessMemory") && holds("OpenProcess"));
    } else {
        assert!(holds("pread64"));
    }
    for name in [
        "WriteProcessMemory",
        "NtWriteVirtualMemory",
        "ZwWriteVirtualMemory",
        "VirtualAllocEx",
        "VirtualAlloc2",
        "VirtualAllocExNuma",
        "VirtualFreeEx",
        "VirtualProtectEx",
        "NtAllocateVirtualMemory",
        "NtProtectVirtualMemory",
        "NtMapViewOfSection",
        "MapViewOfFile2",
        "MapViewOfFile3",
        "CreateRemoteThread",
        "CreateRemoteThreadEx",
        "NtCreateThreadEx",
        "RtlCreateUserThread",
        "QueueUserAPC",
        "NtQueueApcThread",
        "SuspendThread",
        "ResumeThread",
        "NtSuspendProcess",
        "NtResumeProcess",
        "SetThreadContext",
        "Wow64SetThreadContext",
        "DebugActiveProcess",
        "NtDebugActiveProcess",
        "AdjustTokenPrivileges",
        "RtlAdjustPrivilege",
        "SetWindowsHookExA",
        "SetWindowsHookExW",
        "ptrace",
        "process_vm_writev",
        "process_madvise",
        "pidfd_getfd",
    ] {
        assert!(!holds(name), "{name} is in the executable");
    }
}

/// A 32-bit program of Windows, waiting for a command. Its code runs from here, over its own memory.
#[cfg(windows)]
#[test]
fn a_32_bit_process_gives_its_memory() {
    use std::io::BufReader;
    let folder = PathBuf::from(std::env::var_os("SystemRoot").expect("a folder"));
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
    let options = Options {
        // The name of the program is the one of the file
        process: Some(Source {
            pid: helper.pid(),
            program: None,
            code: CodeFrom::Live,
        }),
        ..Options::default()
    };
    let mut emu = Emu::open(&path, options).expect("the emulator starts");
    assert!(!emu.x64() && emu.base() + emu.size() < 1 << 32);
    assert!(emu.heap() + pe_emu::HEAP <= 1 << 31);
    let found = emu.code_changes(10).expect("it compares");
    assert_eq!((found.changes, found.unread), (vec![], vec![]));

    // It keeps its thread slots and its secret in other places than a 64-bit one
    let slot = emu.builtin("TlsAlloc", None).expect("a function");
    let slot = value(&mut emu, &to(slot, &[]));
    assert!((1..64).contains(&slot));
    let text = refusal(emu.builtin("DecodePointer", Some(0)));
    has(&text, "is the one that it has, which removes 4 bytes");
    let [decode, encode] = ["DecodePointer", "EncodePointer"].map(|name| {
        let at = emu.builtin(name, Some(4)).expect("an address");
        assert!(at < 1 << 32);
        at
    });
    let encoded = value(&mut emu, &to(encode, &[Arg::Int(4660)]));
    assert_ne!(encoded, 4660);
    assert_eq!(value(&mut emu, &to(decode, &[Arg::Int(encoded)])), 4660);

    // Reads the header of another module through a pointer that the loader left in the imports
    let slots = emu.import_names();
    let modules = helper_modules(&helper);
    let system = |emu: &mut Emu, slot: u64| {
        let at = emu.bring_and_read(slot, 4).expect("a slot");
        let at = u64::from(u32::from_le_bytes(at.try_into().expect("four bytes")));
        modules
            .iter()
            .find(|m| (m.0..m.0 + m.1).contains(&at))
            .cloned()
    };
    // Code that never ran says how a function of another module returns
    let replaced = slots.iter().any(|(_, slot)| {
        let raw = emu.bring_and_read(*slot, 4).expect("a slot");
        let function = u32::from_le_bytes(raw.try_into().expect("four bytes")).into();
        emu.read(function, 1).is_err() && emu.stub(function, 1, pe_emu::Ret::Int, None).is_ok()
    });
    assert!(replaced);
    let other = slots.iter().find_map(|(_, slot)| system(&mut emu, *slot));
    let (base, _) = other.expect("an import that leads to another module");
    let code = emu.alloc(16, None, 16).expect("a block");
    emu.write(code, &hex("8b442404 8b00 c3"))
        .expect("it writes");
    let header = value(&mut emu, &to(code, &[Arg::Int(base)]));
    assert_eq!(header & 0xFFFF, 0x5A4D);
    // The header of a module that didn't come yet can only be read, until the program asks for more
    let late = modules.iter().map(|(base, _)| *base);
    let late = late.filter(|base| *base < 1 << 32 && emu.read(*base, 1).is_err());
    let late = late.last().expect("a module that isn't here");
    let store = emu.alloc(16, None, 16).expect("a block");
    emu.write(store, &hex("8b442404 c70001000000 c3"))
        .expect("it writes");
    let old = emu.alloc(4, None, 4).expect("a block");
    let protect = emu.builtin("VirtualProtect", None).expect("a function");
    let args = [late, 0x10, 0x04, old].map(Arg::Int);
    let protect = Call {
        conv: Some(Conv::Stdcall),
        ..to(protect, &args)
    };
    assert_eq!((value(&mut emu, &protect), dword(&emu, old)), (1, 0x20));
    run(&mut emu, &to(store, &[Arg::Int(late)])).expect("it writes");
    assert_eq!(dword(&emu, late), 1);
    // An address of 64 bits is not one of the program
    has(
        &refusal(emu.bring_and_read(1 << 32, 4)),
        "outside the ones of a program",
    );
}

#[cfg(windows)]
fn helper_modules(helper: &Helper) -> Vec<(u64, u64)> {
    let process = Process::open(helper.pid(), "cmd.exe").expect("it opens");
    let modules = process.modules(TIME).expect("the modules");
    modules.iter().map(|m| (m.base, m.size)).collect()
}

/// A 32-bit DLL at a low address, as Wine has it.
#[cfg(target_os = "linux")]
#[test]
fn a_32_bit_module_gives_its_memory() {
    let folder = Folder::new();
    let mut pe = pe(&["a1 00204000 c3", "b805000000 c3", "8b442404 8b00 c3"]).library(1);
    pe.relocations = vec![0x41];
    let file = folder.file("module.dll", &pe.build());
    let mut helper = Helper::start(&[&file], |_| {});
    let base = helper.bases[0];
    helper.patch(base + DATA, b"live");
    let five = base + TEXT + 0x80;
    let jump = [&[0x68][..], &(base as u32 + 0x1234).to_le_bytes(), &[0xC3]].concat();
    helper.patch(five, &jump);
    let options = Options {
        process: source(&helper, CodeFrom::File),
        ..Options::default()
    };
    let mut emu = Emu::open(&file, options).expect("the emulator starts");
    assert!(!emu.x64());
    assert_eq!(
        ask(&mut emu, 1, &[]),
        u64::from(u32::from_le_bytes(*b"live"))
    );
    assert_eq!(ask(&mut emu, 2, &[]), 5);
    assert_eq!(ask(&mut emu, 3, &[base]) & 0xFFFF, 0x5A4D);
    let found = emu.code_changes(10).expect("it compares");
    assert_eq!(found.changes.len(), 1);
    let place = found.changes[0]
        .jump
        .as_ref()
        .map(|jump| emu.jump_place(jump));
    assert_eq!(
        place,
        Some(format!("{:#x}, in the same image", base + 0x1234))
    );
}
