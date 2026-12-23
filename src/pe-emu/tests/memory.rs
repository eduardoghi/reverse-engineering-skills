//! What a program can write, functions replaced in place, and the states of a heap that grows.

mod support;

use std::time::{Duration, Instant};

use pe_emu::{Arg, Call, Emu, Options, Ret};
use support::*;

const INT: fn(u64) -> Arg = Arg::Int;

/// The same program for x86 and x64.
fn both<const N: usize>(x86: [&str; N], x64: [&str; N]) -> [Pe; 2] {
    [pe(&x86), pe(&x64).x64()]
}

fn store() -> [Pe; 2] {
    // *a = 7
    both(["8b442404 c70007000000 c3"], ["c70107000000 c3"])
}

// Memory that is read-only

#[test]
fn constants_take_no_writes_until_they_are_unlocked() {
    for pe in store() {
        let mut emu = pe.emu();
        let (code, constant) = (pe.at(0) + 0x800, pe.base() + RELOC + 0x800);
        // The last one starts in the page before, which takes writes
        let last = pe.base() + RELOC;
        for at in [pe.base() + 0x800, code, constant, last - 2] {
            let page = if at == last - 2 { last } else { at };
            let before = emu.read(page, 4).unwrap();
            let text = fault(&mut emu, &to(pe.at(0), &[INT(at)]));
            has(&text, "write of ");
            has(&text, ", which is read-only, in 0x");
            assert_eq!(emu.read(page, 4).unwrap(), before);
        }
        // Only the pages that hold the bytes, or the one of the address when there are none
        emu.unlock(pe.at(0), 0).unwrap();
        for at in [code, pe.at(0) + 0x40, pe.base() + RELOC - 0x1004] {
            value(&mut emu, &to(pe.at(0), &[INT(at)]));
            assert_eq!(dword(&emu, at), 7);
        }
        for at in [pe.base() + 0xFFC, constant] {
            has(&fault(&mut emu, &to(pe.at(0), &[INT(at)])), "read-only");
        }
        emu.unlock(pe.base(), emu.size()).unwrap();
        for at in [pe.base() + 0xFFC, constant, last - 2] {
            value(&mut emu, &to(pe.at(0), &[INT(at)]));
            assert_eq!(dword(&emu, at), 7);
        }
        // The harness writes anywhere
        let mut emu = pe.emu();
        emu.write(constant, &[1, 2, 3, 4]).unwrap();
        assert_eq!(emu.read(constant, 4).unwrap(), [1, 2, 3, 4]);
    }
}

#[test]
fn built_in_functions_respect_what_is_read_only() {
    for pe in store() {
        let mut emu = pe.emu();
        let (constant, block) = (pe.base() + RELOC, emu.alloc(16, None, 16).unwrap());
        let memset = emu.builtin("memset", None).unwrap();
        let text = fault(&mut emu, &to(memset, &[INT(constant), INT(9), INT(4)]));
        assert_eq!(
            text,
            format!(
                "memset stopped, {constant:#x} is read-only, called from {:#x}, running {memset:#x} memset",
                memset & !0xFFF | 8
            )
        );
        let copy = emu.builtin("memcpy", None).unwrap();
        let args = [INT(block), INT(constant), INT(4)];
        assert_eq!(value(&mut emu, &to(copy, &args)), block);
        // The first and the last bytes that take writes
        for at in [pe.base() + DATA, constant - 4] {
            assert_eq!(value(&mut emu, &to(memset, &[INT(at), INT(9), INT(4)])), at);
        }
        // The message names the first byte that takes no writes, not the start of the block
        for (at, refused) in [
            (pe.base() + DATA - 1, pe.base() + DATA - 1),
            (constant - 3, constant),
        ] {
            let text = fault(&mut emu, &to(memset, &[INT(at), INT(9), INT(4)]));
            has(&text, &format!("{refused:#x} is read-only"));
        }
        emu.unlock(constant, 4).unwrap();
        let args = [INT(constant), INT(9), INT(4)];
        assert_eq!(value(&mut emu, &to(memset, &args)), constant);
        assert_eq!(emu.read(constant, 5).unwrap(), [9, 9, 9, 9, 0]);
    }
}

#[test]
fn a_program_can_change_its_code_after_virtual_protect() {
    // f0 makes f1 writable, changes what it returns, and adds the old protection above it
    let code = both(
        [
            "68 00204000 6a40 6a06 68 40104000 ff15 00244000 c605 41104000 09 e8 20000000 8b0d 00204000 c1e108 09c8 c3",
            "b801000000 c3",
        ],
        [
            "4883ec28 488d0d35000000 ba06000000 41b840000000 4c8d0de30f0000 ff15dd130000 c6051700000009 e811000000 8b0dcb0f0000 c1e108 09c8 4883c428 c3",
            "b801000000 c3",
        ],
    );
    for pe in code {
        let pe = pe.imports("KERNEL32.dll", &["VirtualProtect"]);
        let mut emu = pe.emu();
        let start = emu.snapshot().unwrap();
        assert_eq!(value(&mut emu, &to(pe.at(0), &[])) as u32, 0x2009);
        assert_eq!(value(&mut emu, &to(pe.at(1), &[])) as u32, 9);
        // A state from before has the code of before, in a page that stays writable
        assert_eq!(emu.changes(start, 40).unwrap().0[1].at, pe.at(1));
        emu.restore(start).unwrap();
        assert_eq!(value(&mut emu, &to(pe.at(1), &[])) as u32, 1);
        assert_eq!(value(&mut emu, &to(pe.at(0), &[])) as u32, 0x4009);
        has(
            &fault(
                &mut emu,
                &Call {
                    ret: Ret::Int,
                    ..to(pe.at(0) + 1, &[])
                },
            ),
            " in 0x",
        );
    }
}

#[test]
fn virtual_protect_answers_as_windows_does() {
    for pe in store() {
        let mut emu = pe.emu();
        let protect = emu.builtin("VirtualProtect", None).unwrap();
        let last_error = emu.builtin("GetLastError", None).unwrap();
        let (constant, old) = (pe.base() + RELOC, emu.alloc(16, None, 16).unwrap());
        // The result and the protection from before, or the error
        let change = |emu: &mut Emu, at, size, new| {
            let args = [INT(at), INT(size), INT(new), INT(old)];
            match value(emu, &to(protect, &args)) as u32 {
                0 => (0, value(emu, &to(last_error, &[])) as u32),
                done => (done, dword(emu, old)),
            }
        };
        for (size, new, error) in [(4, 4, 487), (0, 4, 87), (4, 3, 87)] {
            assert_eq!(change(&mut emu, 0x10, size, new), (0, error));
        }
        for (size, new) in [(0x8000_0000, 4), (0x8000_0000, 2)] {
            assert_eq!(change(&mut emu, constant, size, new), (0, 487));
        }
        assert_eq!(change(&mut emu, constant, 0, 4), (0, 87));
        // All of it has to be there, up to the last byte
        let end = pe.base() + emu.size();
        assert_eq!(change(&mut emu, end - 0x1000, 0x1000, 2), (1, 0x20));
        assert_eq!(change(&mut emu, end - 0x1000, 0x1001, 2), (0, 487));
        assert_eq!(change(&mut emu, pe.base() - 8, 16, 2), (0, 487));
        // Nothing of that let the program write
        assert_eq!(change(&mut emu, constant, 4, 2), (1, 0x20));
        has(
            &fault(&mut emu, &to(pe.at(0), &[INT(constant)])),
            "read-only",
        );
        // From a page that takes writes to one that doesn't
        assert_eq!(change(&mut emu, constant - 4, 5, 4), (1, 0x40));
        value(&mut emu, &to(pe.at(0), &[INT(constant)]));
        assert_eq!(change(&mut emu, constant, 4, 0x20), (1, 0x40));
        value(&mut emu, &to(pe.at(0), &[INT(constant + 4)]));
        assert_eq!(emu.read(constant, 8).unwrap(), [7, 0, 0, 0, 7, 0, 0, 0]);
        assert_eq!(change(&mut emu, old, 16, 4), (1, 0x40));
        // What the harness has for itself stays as it is
        let args = [emu.teb() + 0x4020, 4, 4, old].map(INT);
        has(
            &fault(&mut emu, &to(protect, &args)),
            "are not all in the image",
        );
    }
}

#[test]
fn a_state_has_what_was_unlocked_after_it() {
    for pe in store() {
        let mut emu = pe.emu();
        let at = pe.base() + RELOC + 0x10;
        emu.write(at, &[1; 4]).unwrap();
        let (first, second) = (emu.snapshot().unwrap(), emu.snapshot().unwrap());
        emu.unlock(at, 4).unwrap();
        emu.unlock(at, 4).unwrap();
        value(&mut emu, &to(pe.at(0), &[INT(at)]));
        for id in [first, second] {
            let changes = emu.changes(id, 40).unwrap().0;
            let found: Vec<_> = changes.iter().map(|c| (c.at, c.old, c.new)).collect();
            assert_eq!(found, [(at, [1; 4], [7, 0, 0, 0])]);
        }
        emu.restore(first).unwrap();
        assert_eq!(emu.read(at, 4).unwrap(), [1; 4]);
        assert_eq!(emu.changes(second, 40).unwrap(), (vec![], false));
        // One that comes later has it from the start
        let third = emu.snapshot().unwrap();
        value(&mut emu, &to(pe.at(0), &[INT(at)]));
        emu.restore(third).unwrap();
        assert_eq!(emu.read(at, 4).unwrap(), [1; 4]);
    }
}

#[test]
fn what_is_unlocked_counts_against_the_limit_in_every_state() {
    for pe in store() {
        let at = pe.base() + RELOC + 0x10;
        let open = || {
            pe.open(Options {
                heap: 0x1000,
                limits: pe_emu::Limits {
                    memory: (2 << 20) + (512 << 10),
                    ..Options::default().limits
                },
                ..Options::default()
            })
        };
        let fill =
            |emu: &mut Emu| -> Vec<_> { std::iter::from_fn(|| emu.snapshot().ok()).collect() };
        let mut emu = open();
        let mut ids = fill(&mut emu);
        has(&refusal(emu.unlock(at, 4)), "the saved states needs");
        has(&fault(&mut emu, &to(pe.at(0), &[INT(at)])), "read-only");
        // Without some of them there is room for what the others get
        for id in ids.split_off(ids.len() / 2) {
            emu.forget(id).unwrap();
        }
        emu.unlock(at, 4).unwrap();
        value(&mut emu, &to(pe.at(0), &[INT(at)]));
        for id in ids {
            emu.forget(id).unwrap();
        }
        // And all of it goes away with them
        let mut other = open();
        other.unlock(at, 4).unwrap();
        assert_eq!(fill(&mut emu).len(), fill(&mut other).len());
    }
}

#[test]
fn what_the_client_writes_over_constants_goes_back_with_a_state() {
    for pe in both(["b801000000 c3"], ["b801000000 c3"]) {
        let mut emu = pe.emu();
        // The second one starts in the page before, which the program can write
        let (constant, edge) = (pe.base() + RELOC + 0x10, pe.base() + RELOC - 2);
        let call = to(pe.at(0), &[]);
        let changed = |emu: &Emu, id| -> Vec<_> {
            let changes = emu.changes(id, 40).unwrap().0;
            changes.iter().map(|c| (c.at, c.old, c.new)).collect()
        };
        let first = emu.snapshot().unwrap();
        assert_eq!(value(&mut emu, &call), 1);
        emu.write(pe.at(0) + 1, &[2]).unwrap();
        emu.write(constant, &[5; 4]).unwrap();
        let second = emu.snapshot().unwrap();
        emu.write(pe.at(0) + 1, &[3]).unwrap();
        assert_eq!(value(&mut emu, &call), 3);
        let code = |n| [0xB8, n, 0, 0];
        assert_eq!(changed(&emu, second), [(pe.at(0), code(2), code(3))]);
        assert_eq!(
            changed(&emu, first),
            [(pe.at(0), code(1), code(3)), (constant, [0; 4], [5; 4])]
        );
        for (id, returned, data) in [(first, 1, [0; 4]), (second, 2, [5; 4]), (first, 1, [0; 4])] {
            emu.restore(id).unwrap();
            assert_eq!(value(&mut emu, &call), returned);
            assert_eq!(emu.read(constant, 4).unwrap(), data);
            assert_eq!(changed(&emu, id), []);
        }
        // A page that takes writes from now on is in the states only once
        emu.unlock(constant, 4).unwrap();
        emu.write(edge, &[9; 4]).unwrap();
        let expected = [
            (edge - 2, [0; 4], [0, 0, 9, 9]),
            (edge + 2, [0; 4], [9, 9, 0, 0]),
        ];
        assert_eq!(changed(&emu, first), expected);
        emu.restore(second).unwrap();
        assert_eq!(emu.read(edge, 4).unwrap(), [0; 4]);
        assert_eq!(emu.read(constant, 4).unwrap(), [5; 4]);
        let third = emu.snapshot().unwrap();
        emu.write(constant, &[6; 4]).unwrap();
        assert_eq!(changed(&emu, third), [(constant, [5; 4], [6; 4])]);
    }
}

// Functions shorter than a jump

/// f0 calls two functions that touch, f1 and the one 3 bytes after it, and returns f1() | next() << 8.
fn close_functions(first: &str) -> [Pe; 2] {
    let two = format!("{first} b805000000 c3");
    both(
        ["e83b000000 50 e838000000 59 c1e008 01c8 c3", &two],
        [
            "4883ec28 e837000000 89442420 e831000000 c1e008 03442420 4883c428 c3",
            &two,
        ],
    )
}

#[test]
fn a_function_without_room_for_a_jump_leaves_the_next_one_alone() {
    for pe in close_functions("31c0 c3") {
        let mut emu = pe.emu();
        let (all, short) = (to(pe.at(0), &[]), pe.at(1));
        assert_eq!(value(&mut emu, &all) as u32, 0x500);
        for result in [9, 8] {
            emu.stub(short, result, Ret::Int, None).unwrap();
            assert_eq!(value(&mut emu, &all) as u32, 0x500 | result as u32);
            assert_eq!(emu.stub_calls(short).unwrap(), 1);
        }
        emu.on(short, 3, Ret::Int, None).unwrap();
        let start = emu.snapshot().unwrap();
        let mut asked = 0;
        let returned = emu.call(&all, &mut |_, handler, _| {
            asked += 1;
            Ok(handler)
        });
        assert_eq!((returned.unwrap().value as u32, asked), (0x503, 1));
        emu.restore(start).unwrap();
        // The next one is only itself, also when it has a stub of its own
        emu.stub(short + 3, 1, Ret::Int, None).unwrap();
        emu.stub(short, 2, Ret::Int, None).unwrap();
        assert_eq!(value(&mut emu, &all) as u32, 0x102);
        let traced = Call {
            trace: true,
            ..to(pe.at(0), &[])
        };
        let trace = run(&mut emu, &traced).unwrap().trace.unwrap();
        assert_eq!(trace.entries, [short, short + 3]);
    }
}

#[test]
fn what_starts_right_after_a_function_is_not_padding() {
    // Three functions that touch, the last one with a `nop` at its start, replaced from the last to the first
    let code = "31c0 c3 31db c3 9090 b805000000 c3";
    for pe in both(["c3", code], ["c3", code]) {
        let named = |names: &[u64]| {
            pe.open(Options {
                names: names.iter().map(|at| (*at, "next".into())).collect(),
                ..Options::default()
            })
        };
        let at = pe.at(1);
        let mut emu = named(&[at + 6]);
        for (place, result) in [(6, 9), (3, 8), (0, 7)] {
            emu.stub(at + place, result, Ret::Int, None).unwrap();
        }
        for (place, result) in [(6, 9), (3, 8), (0, 7)] {
            assert_eq!(value(&mut emu, &to(at + place, &[])), result);
            assert_eq!(emu.stub_calls(at + place).unwrap(), 1);
        }
        // Only its name says that the last one starts where the padding of another could be
        for (names, whole) in [(&[at + 6][..], true), (&[], false)] {
            let mut emu = named(names);
            emu.on(at + 3, 1, Ret::Int, None).unwrap();
            let returned = emu.call(&to(at + 3, &[]), &mut |_, _, _| Ok(9));
            assert_eq!(returned.unwrap().value, 9);
            assert_eq!(emu.read(at + 6, 2).unwrap() == [0x90; 2], whole);
        }
    }
}

#[test]
fn padding_after_a_function_is_room_for_a_jump() {
    for (code, jumps) in [
        ("c3 cccccccc", true),
        ("c3 90909090", true),
        ("31c0 c3 90cc", true),
        ("b801000000 c3", true),
        ("e800000000 c3", true),
        ("7403 90 90 c3", true),
        ("c3 00000000", false),
        ("c3 cccccc31", false),
        ("eb03 cccc31", false),
        ("ffe0 cc cc 90", true),
        ("31c0 c3 31c0 c3", false),
        // Not an instruction, so nothing says where the function ends
        ("0fff 90 90 90", true),
        ("06 31c0 c3 b8", false),
    ] {
        let pe = pe(&[code]).x64();
        let mut emu = pe.emu();
        emu.stub(pe.at(0), 4, Ret::Int, None).unwrap();
        assert_eq!(value(&mut emu, &to(pe.at(0), &[])), 4, "{code}");
        let first = emu.read(pe.at(0), 1).unwrap()[0];
        assert_eq!(first, if jumps { 0xE9 } else { 0xCC }, "{code}");
    }
}

#[test]
fn a_replaced_short_function_still_says_what_it_removes() {
    // f0 pushes two arguments, f1 removes both, and another function comes right after it
    let pe = pe(&["ff742404 ff742404 e833000000 c3", "c20800 b805000000 c3"]);
    let mut emu = pe.emu();
    let args = [INT(1)];
    let call = to(pe.at(0), &args);
    for result in [6, 7] {
        emu.stub(pe.at(1), result, Ret::Int, None).unwrap();
        assert_eq!(value(&mut emu, &call), result);
    }
    emu.on(pe.at(1), 1, Ret::Int, None).unwrap();
    let returned = emu.call(&call, &mut |emu, _, sp| Ok(dword(emu, sp + 8).into()));
    assert_eq!(returned.unwrap().value, 1);
    // A breakpoint of the program is still one
    let pe = support::pe(&["cc c3", "cd03 c3"]);
    for index in [0, 1] {
        has(
            &fault(&mut pe.emu(), &to(pe.at(index), &[])),
            &format!("breakpoint (interrupt 3) in {:#x}", pe.at(index)),
        );
    }
}

#[test]
fn a_built_in_function_takes_the_place_of_another() {
    // f0 calls the pointer that it gets with one argument, and returns how much of it is still on the stack
    let left = "8b442404 8b4c2408 53 89e3 51 ffd0 29e3 89d8 01c4 5b c3";
    let functions = [
        left,
        "a100000000 c3",
        "a100000000 c20400",
        "ebfe",
        "ff2500244000",
    ];
    let pe32 = pe(&functions).imports("ext.dll", &["magic"]);
    let import = |name: &str| (4, pe_emu::Target::from(name));
    let at = |index| (index, pe_emu::Target::from(pe32.at(index)));
    for ((index, target), name, pops, expected) in [
        // What the function in the file removes
        (at(1), "strlen", None, 4),
        (at(1), "lstrlenA", None, 4),
        (at(2), "strlen", None, 0),
        (at(1), "strlen", Some(4), 0),
        // It never returns, so only the new one says it
        (at(3), "strlen", None, 4),
        (at(3), "lstrlenA", None, 0),
        (import("ext.dll!magic"), "strlen", None, 4),
        (import("ext.dll!magic"), "lstrlenA", None, 0),
        (import("ext.dll!magic@0"), "lstrlenA", None, 4),
        (import("ext.dll!magic@4"), "strlen", None, 0),
    ] {
        let mut emu = pe32.emu();
        let text = emu.alloc(8, None, 16).unwrap();
        emu.write(text, b"four").unwrap();
        emu.on_builtin(target, name, pops).unwrap();
        let args = [INT(pe32.at(index)), INT(text)];
        assert_eq!(value(&mut emu, &to(pe32.at(0), &args)), expected);
        assert_eq!(value(&mut emu, &to(pe32.at(index), &args[1..])), 4);
    }
    // The last one that came is the one that answers
    let pe = pe(&["c3", "0f0b c3"]).x64();
    let mut emu = pe.emu();
    let call = to(pe.at(1), &[]);
    emu.on(pe.at(1), 1, Ret::Int, None).unwrap();
    emu.on_builtin(pe.at(1), "GetLastError", None).unwrap();
    assert_eq!(value(&mut emu, &call), 0);
    emu.stub(pe.at(1), 5, Ret::Int, None).unwrap();
    assert_eq!(value(&mut emu, &call), 5);
    emu.on_builtin(pe.at(1), "GetLastError", None).unwrap();
    assert_eq!(value(&mut emu, &call), 0);
    has(
        &refusal(emu.on_builtin(pe.at(1), "nothing", None)),
        "there is no built-in function called nothing",
    );
}

// States

#[test]
fn going_back_to_a_state_keeps_what_was_replaced() {
    // f0 calls the import, whose slot is in a section that the program can write
    for pe in both(["ff1500244000 c3"], ["4883ec28 ff15f6130000 4883c428 c3"]) {
        let pe = pe.imports("ext.dll", &["magic"]);
        let mut emu = pe.emu();
        let code = emu.alloc(16, None, 16).unwrap();
        emu.write(code, &hex("b801000000 c3")).unwrap();
        let before = emu.snapshot().unwrap();
        emu.stub("ext.dll!magic@0", 5, Ret::Int, None).unwrap();
        // A function in the heap, where a saved state has all the bytes
        emu.stub(code, 6, Ret::Int, None).unwrap();
        let (call, inner) = (to(pe.at(0), &[]), to(code, &[]));
        assert_eq!(emu.changes(before, 40).unwrap(), (vec![], false));
        for _ in 0..2 {
            emu.restore(before).unwrap();
            assert_eq!(value(&mut emu, &call), 5);
            assert_eq!(value(&mut emu, &inner), 6);
        }
        let after = emu.snapshot().unwrap();
        emu.on("ext.dll!magic@0", 1, Ret::Int, None).unwrap();
        for id in [before, after] {
            emu.restore(id).unwrap();
            let returned = emu.call(&call, &mut |_, _, _| Ok(8));
            assert_eq!(returned.unwrap().value, 8);
        }
        // What the program itself writes there goes away
        emu.write(pe.base() + DATA + 0x400, &[0; 4]).unwrap();
        assert_eq!(emu.changes(after, 40).unwrap().0.len(), 1);
        assert!(run(&mut emu, &call).is_err());
        emu.restore(after).unwrap();
        assert!(emu.call(&call, &mut |_, _, _| Ok(8)).is_ok());
    }
}

#[test]
fn a_write_past_the_blocks_is_seen_or_stops() {
    for pe in store() {
        let mut emu = pe.emu();
        let block = emu.alloc(16, None, 16).unwrap();
        let start = emu.snapshot().unwrap();
        let changed = |emu: &Emu| -> Vec<u64> {
            let changes = emu.changes(start, 40).unwrap().0;
            changes.iter().map(|c| c.at).collect()
        };
        for at in [block + 16, block + 0x40, block + 0x44] {
            value(&mut emu, &to(pe.at(0), &[INT(at)]));
        }
        assert_eq!(changed(&emu), [block + 16, block + 0x40, block + 0x44]);
        // Blocks that came after the state are not in it
        assert_eq!(emu.alloc(0x22, None, 16).unwrap(), block + 0x10);
        assert_eq!(changed(&emu), [block + 0x40, block + 0x44]);
        // What was written there is not in the new one
        assert_eq!(emu.alloc(2, None, 16).unwrap(), block + 0x40);
        assert_eq!(emu.read(block + 0x40, 2).unwrap(), [0; 2]);
        assert_eq!(changed(&emu), [block + 0x44]);
        value(&mut emu, &to(pe.at(0), &[INT(block + 12)]));
        assert_eq!(changed(&emu), [block + 12, block + 0x44]);
        let far = emu.heap() + (1 << 20);
        for at in [far, emu.heap() + (16 << 20) - 4] {
            has(
                &fault(&mut emu, &to(pe.at(0), &[INT(at)])),
                &format!("write of 4 bytes at {at:#x} in 0x"),
            );
            assert!(emu.read(at, 1).is_err());
        }
        // The heap grows with this one, and what comes after it wasn't there in the state
        let size = 3 << 16;
        let last = emu.alloc(size, None, 16).unwrap() + size;
        value(&mut emu, &to(pe.at(0), &[INT(last + 0x40)]));
        assert_eq!(changed(&emu), [block + 12, last + 0x40]);
        let next = emu.alloc(0x2_0000, None, 16).unwrap();
        assert_eq!(next, last);
        assert!(emu.read(next, 0x2_0000).unwrap().iter().all(|b| *b == 0));
        assert_eq!(changed(&emu), [block + 12]);
    }
}

#[test]
fn the_heap_grows_with_its_blocks_and_shrinks_with_a_state() {
    for pe in store() {
        let mut emu = pe.emu();
        let small = emu.alloc(16, None, 16).unwrap();
        emu.write(small, &[3; 16]).unwrap();
        let start = emu.snapshot().unwrap();
        let mut places = Vec::new();
        for round in 0..100 {
            let large = emu.alloc(3 << 20, None, 4096).unwrap();
            let second = emu.alloc(1 << 20, None, 16).unwrap();
            places.push((large, second));
            assert_eq!(places[0], (large, second));
            for at in [large, large + (3 << 20) - 4, second + (1 << 20) - 4] {
                assert_eq!(dword(&emu, at), 0, "{round}");
                value(&mut emu, &to(pe.at(0), &[INT(at)]));
            }
            emu.restore(start).unwrap();
            assert!(emu.read(second, 1).is_err());
            assert_eq!(emu.read(small, 16).unwrap(), [3; 16]);
        }
        // A state with more heap than there is now
        let large = emu.alloc(3 << 20, None, 4096).unwrap();
        emu.write(large, &[5; 8]).unwrap();
        let later = emu.snapshot().unwrap();
        emu.restore(start).unwrap();
        emu.restore(later).unwrap();
        assert_eq!(emu.read(large, 9).unwrap(), [5, 5, 5, 5, 5, 5, 5, 5, 0]);
        value(&mut emu, &to(pe.at(0), &[INT(large + (3 << 20) - 4)]));
        assert_eq!(emu.changes(later, 40).unwrap().0.len(), 1);
    }
}

#[test]
fn a_later_state_can_be_compared_after_going_back() {
    for pe in store() {
        let mut emu = pe.emu();
        let small = emu.alloc(16, None, 16).unwrap();
        let first = emu.snapshot().unwrap();
        let large = emu.alloc(1 << 20, None, 16).unwrap();
        let last = large + (1 << 20) - 4;
        value(&mut emu, &to(pe.at(0), &[INT(last)]));
        value(&mut emu, &to(pe.at(0), &[INT(small)]));
        let second = emu.snapshot().unwrap();
        emu.restore(first).unwrap();
        assert!(emu.read(last, 4).is_err());
        let changes = emu.changes(second, 40).unwrap().0;
        let found: Vec<_> = changes.iter().map(|c| (c.at, c.old, c.new)).collect();
        assert_eq!(found, [small, last].map(|at| (at, [7, 0, 0, 0], [0; 4])));
    }
}

// Code that changes

#[test]
fn new_code_in_the_same_place_runs() {
    let number = |n: u8| [&[0xB8, n, 0, 0, 0][..], &[0xC3]].concat();
    for pe in both(["c3"], ["c3"]) {
        let mut emu = pe.emu();
        // Written from here, and in a heap that shrinks and grows again
        let start = emu.snapshot().unwrap();
        for n in 1..5 {
            let at = emu.alloc(1 << 20, None, 4096).unwrap() + 0x8_0000;
            emu.write(at, &number(n)).unwrap();
            assert_eq!(value(&mut emu, &to(at, &[])) as u8, n);
            emu.write(at + 1, &[n + 100]).unwrap();
            assert_eq!(value(&mut emu, &to(at, &[])) as u8, n + 100);
            emu.restore(start).unwrap();
        }
        // A block that starts in one page and goes on in the next one
        let page = emu.alloc(0x2000, None, 4096).unwrap() + 0x1000;
        let row = [vec![0x90; 0x20], number(1)].concat();
        emu.write(page - 0x10, &row).unwrap();
        for n in [1, 2, 3] {
            emu.write(page + 0x11, &[n]).unwrap();
            assert_eq!(value(&mut emu, &to(page - 0x10, &[])) as u8, n);
        }
    }
    // The arguments of a call are the code that it runs
    let pe = pe(&["8d442404 ffd0 c3"]);
    let mut emu = pe.emu();
    for n in 1..5 {
        let args = [INT(0xB8 | n << 8), INT(0xC300)];
        assert_eq!(value(&mut emu, &to(pe.at(0), &args)), n);
    }
}

#[test]
fn code_that_writes_over_itself_runs_as_it_is() {
    // It adds 1 to the number in the code that comes next, and goes there. The second time that is in the next page
    for (pe, bump) in both(["8b442404 fe4001 ffe0"], ["fe4101 ffe1"])
        .into_iter()
        .zip([9, 5])
    {
        let mut emu = pe.emu();
        let page = emu.alloc(0x3000, None, 4096).unwrap() + 0x1000;
        let code = &emu.read(pe.at(0), bump).unwrap();
        for at in [page + 0x100, page + 0x1000 - bump - 2] {
            let next = at + bump;
            let number = [&code[..], &hex("b800000000 c3")].concat();
            emu.write(at, &number).unwrap();
            for n in 1..20 {
                assert_eq!(value(&mut emu, &to(at, &[INT(next)])) as u8, n);
            }
            assert_eq!(emu.read(next + 1, 1).unwrap(), [19]);
        }
    }
}

// Limits

#[test]
fn code_that_fills_the_translation_cache_goes_on() {
    // 4000 blocks of 500 instructions with more translated code than the harness keeps
    let pe = pe(&["c3"]);
    let mut emu = pe.emu();
    let block = [&[0x40; 500][..], &[0xEB, 0]].concat();
    let code = [&[0x31, 0xC0][..], &block.repeat(4000), &[0xC3]].concat();
    let at = emu.alloc(code.len() as u64, None, 16).unwrap();
    emu.write(at, &code).unwrap();
    for _ in 0..2 {
        let returned = run(&mut emu, &to(at, &[])).unwrap();
        assert_eq!(
            (returned.value, returned.instructions),
            (4000 * 500, 4000 * 501 + 2)
        );
    }
    let exact = Call {
        instructions: 4000 * 501 + 1,
        ..to(at, &[])
    };
    has(&fault(&mut emu, &exact), "no return after");
}

fn stops_at_the_clock(emu: &mut Emu, addr: u64, args: &[Arg]) -> String {
    let start = Instant::now();
    let call = Call {
        seconds: 0.05,
        ..to(addr, args)
    };
    let text = fault(emu, &call);
    has(&text, "raise --max-seconds");
    assert!(start.elapsed() < Duration::from_secs(20), "{text}");
    text
}

#[test]
fn a_built_in_function_stops_at_the_clock() {
    // The longest format, with conversions of the numbers that have most digits, and a sort of 262143 of them
    let pe = pe(&["31c0 c3"]);
    let mut emu = pe.emu();
    let count = (1 << 18) - 1;
    let format = emu.alloc(4 * count + 1, None, 16).unwrap();
    emu.write(format, &b"%.0e".repeat(count as usize)).unwrap();
    let values = emu.alloc(8 * count, None, 16).unwrap();
    let tiny = f64::from_bits(0xF_FFFF_FFFF_FFFF).to_le_bytes();
    emu.write(values, &tiny.repeat(count as usize)).unwrap();
    let print = emu.builtin("_vsnprintf", None).unwrap();
    let args = [INT(0), INT(0), INT(format), INT(values)];
    // A busy machine can take all of the time before the function starts
    let mut texts = (0..20).map(|_| stops_at_the_clock(&mut emu, print, &args));
    assert!(texts.any(|text| text.contains("the time of the call ran out")));
    let sort = emu.builtin("qsort", None).unwrap();
    let args = [INT(values), INT(count), INT(8), INT(pe.at(0))];
    stops_at_the_clock(&mut emu, sort, &args);
}
