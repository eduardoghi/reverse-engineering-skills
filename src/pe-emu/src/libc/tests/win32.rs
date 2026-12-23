//! The functions of `kernel32.dll`, with the values that Windows gives.

use super::{BASE, BOTH, ENDLESS, Mock};
use crate::libc::{Stop, Value, find};

const KERNEL: &str = "kernel32.dll";

fn call(mock: &mut Mock, name: &str, ints: &[u64]) -> u64 {
    mock.value(KERNEL, name, ints)
}

fn refused(mock: &mut Mock, name: &str, ints: &[u64]) -> String {
    match mock.run(KERNEL, name, ints) {
        Err(Stop::Refused(why)) => why,
        other => panic!("{name} returned {other:?}"),
    }
}

fn last_error(mock: &mut Mock) -> u64 {
    call(mock, "GetLastError", &[])
}

/// The result of a call and the last error that it leaves, over one that no function sets.
fn with_error(mock: &mut Mock, name: &str, ints: &[u64]) -> (u64, u64) {
    call(mock, "SetLastError", &[1234]);
    let result = call(mock, name, ints);
    (result, last_error(mock))
}

/// The largest `SIZE_T` of the program.
fn largest(pointer: usize) -> u64 {
    u64::MAX >> (64 - 8 * pointer)
}

fn teb(mock: &Mock, at: usize, length: usize) -> Vec<u8> {
    mock.teb[at..at + length].to_vec()
}

#[test]
fn which_imports_are_answered() {
    for dll in [KERNEL, "kernelbase.dll", "api-ms-win-core-heap-l1-1-0.dll"] {
        let pops = |name| find(dll, name).map(|builtin| builtin.pops());
        assert_eq!(pops("HeapReAlloc"), Some(16), "{dll}");
        assert_eq!(pops("HeapAlloc"), Some(12));
        assert_eq!(pops("TlsSetValue"), Some(8));
        assert_eq!(pops("GetLastError"), Some(0));
        // Nothing of the C library, and no name by its likeness
        for name in [
            "malloc",
            "memcpy",
            "heapalloc",
            "_HeapAlloc",
            "CreateFileW",
            "GetTickCount",
        ] {
            assert_eq!(pops(name), None, "{name}");
        }
    }
    for dll in [
        "msvcrt.dll",
        "ucrtbase.dll",
        "api-ms-win-crt-heap-l1-1-0.dll",
    ] {
        assert!(find(dll, "HeapAlloc").is_none(), "{dll}");
    }
    // The C library takes nothing off the stack
    assert_eq!(
        find("msvcrt.dll", "malloc").map(|builtin| builtin.pops()),
        Some(0)
    );
}

#[test]
fn the_last_error_is_in_the_thread_block() {
    for (pointer, at) in [(4, 0x34), (8, 0x68)] {
        let mut mock = Mock::new(pointer);
        call(&mut mock, "SetLastError", &[0x1122_3344_5566_7788]);
        assert_eq!(teb(&mock, at, 4), 0x5566_7788u32.to_le_bytes());
        mock.teb[at] = 5;
        assert_eq!(last_error(&mut mock), 0x5566_7705);
    }
}

#[test]
fn heap_blocks_know_their_size() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        let heap = call(&mut mock, "GetProcessHeap", &[]);
        let own = call(&mut mock, "HeapCreate", &[0, 0, 0]);
        assert!(heap != 0 && own != 0 && own != heap);
        assert_eq!(call(&mut mock, "HeapDestroy", &[own]), 1);

        for size in [0, 1, 100] {
            let (block, error) = with_error(&mut mock, "HeapAlloc", &[heap, 0, size]);
            assert!(block != 0 && error == 1234);
            assert_eq!(call(&mut mock, "HeapSize", &[heap, 0, block]), size);
            assert_eq!(call(&mut mock, "HeapFree", &[heap, 0, block]), 1);
        }
        assert_eq!(call(&mut mock, "HeapFree", &[heap, 0, 0]), 1);

        let block = call(&mut mock, "HeapAlloc", &[heap, 8, 4]);
        assert_eq!(mock.get(block, 4), [0; 4]);
        mock.span(block, 4).unwrap().copy_from_slice(b"abcd");
        let grown = call(&mut mock, "HeapReAlloc", &[heap, 8, block, 8]);
        assert_eq!(mock.get(grown, 8), b"abcd\0\0\0\0");
        assert_eq!(call(&mut mock, "HeapSize", &[heap, 0, grown]), 8);
        let shrunk = call(&mut mock, "HeapReAlloc", &[heap, 0, grown, 2]);
        assert_eq!(call(&mut mock, "HeapSize", &[heap, 0, shrunk]), 2);
        assert_eq!(mock.get(shrunk, 2), b"ab");
        let empty = call(&mut mock, "HeapReAlloc", &[heap, 0, shrunk, 0]);
        assert!(empty != 0);
        assert_eq!(
            with_error(&mut mock, "HeapReAlloc", &[heap, 0, 0, 10]),
            (0, 0)
        );

        // In place, a block only gets smaller
        let block = call(&mut mock, "HeapAlloc", &[heap, 0, 100]);
        assert_eq!(
            call(&mut mock, "HeapReAlloc", &[heap, 0x10, block, 100]),
            block
        );
        assert_eq!(
            call(&mut mock, "HeapReAlloc", &[heap, 0x10, block, 50]),
            block
        );
        assert_eq!(call(&mut mock, "HeapSize", &[heap, 0, block]), 50);
        assert_eq!(
            with_error(&mut mock, "HeapReAlloc", &[heap, 0x10, block, 51]),
            (0, 8)
        );
        assert_eq!(call(&mut mock, "HeapSize", &[heap, 0, block]), 50);

        // A block of another allocator
        let foreign = mock.string("not from the heap, but long enough");
        for (name, ints) in [
            ("HeapSize", vec![heap, 0, foreign + 16]),
            ("HeapReAlloc", vec![heap, 0, foreign + 16, 4]),
        ] {
            let why = refused(&mut mock, name, &ints);
            assert!(why.starts_with(name) && why.contains("heap"), "{why}");
        }
    }
}

#[test]
fn a_heap_without_room() {
    let mut mock = Mock::new(8);
    let huge = largest(8);
    assert_eq!(with_error(&mut mock, "HeapAlloc", &[1, 0, huge]), (0, 8));
    let block = call(&mut mock, "HeapAlloc", &[1, 0, 4]);
    assert_eq!(
        with_error(&mut mock, "HeapReAlloc", &[1, 0, block, huge]),
        (0, 8)
    );
    for name in ["GlobalAlloc", "LocalAlloc"] {
        assert_eq!(with_error(&mut mock, name, &[0, huge]), (0, 8), "{name}");
    }
    for (name, ints) in [
        ("HeapAlloc", vec![1, 4, huge]),
        ("HeapReAlloc", vec![1, 4, block, huge]),
        ("HeapReAlloc", vec![1, 0x14, block, 5]),
    ] {
        assert!(refused(&mut mock, name, &ints).contains("exception"));
    }
}

#[test]
fn memory_can_be_made_writable() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        let old = mock.put(&[0xFF; 4]);
        let was = |mock: &Mock| mock.get(old, 4)[0];
        // What takes no writes reads as a page with code, and is only opened by a protection that lets it write
        for (new, opens) in [
            (0x40, true),
            (0x04, true),
            (0x08, true),
            (0x80, true),
            (0x104, true),
            (0x20, false),
            (0x10, false),
            (0x02, false),
            (0x01, false),
        ] {
            mock.unlocked.clear();
            let ints = [ENDLESS + 4, 8, new, old];
            assert_eq!(with_error(&mut mock, "VirtualProtect", &ints), (1, 1234));
            let expected: &[_] = if opens { &[(ENDLESS + 4, 8)] } else { &[] };
            assert_eq!(mock.unlocked, expected, "{new:#x}");
            assert_eq!(was(&mock), 0x20);
        }
        assert_eq!(call(&mut mock, "VirtualProtect", &[BASE, 4096, 2, old]), 1);
        assert_eq!(was(&mock), 0x40);
        mock.unlocked.clear();
        for (at, size, new, error) in [
            (0x10, 1, 4, 487),
            (BASE, 4097, 4, 487),
            (BASE, 4097, 2, 487),
            (BASE, 0, 4, 87),
            (0x10, 0, 4, 87),
            (BASE, 1, 0, 87),
            (BASE, 1, 3, 87),
            (BASE, 1, 0x44, 87),
            (BASE, 1, 0x100, 87),
        ] {
            assert_eq!(
                with_error(&mut mock, "VirtualProtect", &[at, size, new, old]),
                (0, error),
                "{size} bytes at {at:#x} as {new:#x}"
            );
            assert_eq!((was(&mock), mock.unlocked.len()), (0x40, 0));
        }
        let stop = mock.run(KERNEL, "VirtualProtect", &[BASE, 1, 4, 0]);
        assert_eq!(stop, Err(Stop::BadPointer(0)));
    }
}

#[test]
fn global_and_local_memory() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        for (alloc, free) in [("GlobalAlloc", "GlobalFree"), ("LocalAlloc", "LocalFree")] {
            for flags in [0, 0x40, 2, 0x42] {
                let (block, error) = with_error(&mut mock, alloc, &[flags, 10]);
                assert!(block != 0 && error == 1234);
                assert_eq!(call(&mut mock, "GlobalSize", &[block]), 10);
                let start = if flags & 0x40 != 0 { 0 } else { 0xCD };
                assert_eq!(mock.get(block, 10), [start; 10]);
                assert_eq!(call(&mut mock, free, &[block]), 0);
            }
            assert_eq!(call(&mut mock, free, &[0]), 0);
        }
        // A fixed block has no count of locks
        let fixed = call(&mut mock, "GlobalAlloc", &[0, 10]);
        assert_eq!(with_error(&mut mock, "GlobalLock", &[fixed]), (fixed, 1234));
        for _ in 0..2 {
            assert_eq!(with_error(&mut mock, "GlobalUnlock", &[fixed]), (1, 1234));
        }
        let moveable = call(&mut mock, "GlobalAlloc", &[2, 8]);
        assert_eq!(call(&mut mock, "GlobalLock", &[moveable]), moveable);
        assert_eq!(call(&mut mock, "GlobalLock", &[moveable]), moveable);
        for expected in [(1, 1234), (0, 0), (0, 158), (0, 158)] {
            assert_eq!(with_error(&mut mock, "GlobalUnlock", &[moveable]), expected);
        }
        assert_eq!(call(&mut mock, "GlobalSize", &[moveable]), 8);

        let discarded = call(&mut mock, "GlobalAlloc", &[2, 0]);
        assert_eq!(with_error(&mut mock, "GlobalLock", &[discarded]), (0, 157));
        assert_eq!(with_error(&mut mock, "GlobalSize", &[discarded]), (0, 1234));
        let empty = call(&mut mock, "GlobalAlloc", &[0, 0]);
        assert_eq!(with_error(&mut mock, "GlobalLock", &[empty]), (empty, 1234));
        assert_eq!(call(&mut mock, "GlobalSize", &[empty]), 1);
        let empty = call(&mut mock, "LocalAlloc", &[0, 0]);
        assert_eq!(call(&mut mock, "GlobalSize", &[empty]), 0);

        assert_eq!(with_error(&mut mock, "GlobalLock", &[0]), (0, 1234));
        assert_eq!(with_error(&mut mock, "GlobalUnlock", &[0]), (1, 1234));
        assert_eq!(with_error(&mut mock, "GlobalSize", &[0]), (0, 6));
    }
}

#[test]
fn thread_slots() {
    for (pointer, slots) in [(4usize, 0xE10), (8, 0x1480)] {
        let mut mock = Mock::new(pointer);
        for index in 0..3 {
            assert_eq!(with_error(&mut mock, "TlsAlloc", &[]), (index, 1234));
        }
        let value = largest(pointer) - 4;
        assert_eq!(with_error(&mut mock, "TlsSetValue", &[1, value]), (1, 1234));
        assert_eq!(
            teb(&mock, slots + pointer, pointer),
            value.to_le_bytes()[..pointer]
        );
        assert_eq!(with_error(&mut mock, "TlsGetValue", &[1]), (value, 0));
        assert_eq!(with_error(&mut mock, "TlsGetValue", &[2]), (0, 0));

        assert_eq!(with_error(&mut mock, "TlsFree", &[1]), (1, 1234));
        assert_eq!(with_error(&mut mock, "TlsFree", &[1]), (0, 87));
        assert_eq!(call(&mut mock, "TlsGetValue", &[1]), 0);
        // A free slot can still be written, and is cleared when it is given again
        assert_eq!(call(&mut mock, "TlsSetValue", &[1, 9]), 1);
        assert_eq!(call(&mut mock, "TlsGetValue", &[1]), 9);
        assert_eq!(call(&mut mock, "TlsAlloc", &[]), 1);
        assert_eq!(call(&mut mock, "TlsGetValue", &[1]), 0);

        for index in [64, 1087] {
            assert_eq!(with_error(&mut mock, "TlsGetValue", &[index]), (0, 0));
            assert!(refused(&mut mock, "TlsSetValue", &[index, 1]).contains("64"));
            assert_eq!(with_error(&mut mock, "TlsFree", &[index]), (0, 87));
        }
        for index in [1088, 0xFFFF_FFFF] {
            assert_eq!(with_error(&mut mock, "TlsGetValue", &[index]), (0, 87));
            assert_eq!(with_error(&mut mock, "TlsSetValue", &[index, 1]), (0, 87));
            assert_eq!(with_error(&mut mock, "TlsFree", &[index]), (0, 87));
        }
        for index in 3..64 {
            assert_eq!(call(&mut mock, "TlsAlloc", &[]), index);
        }
        assert!(refused(&mut mock, "TlsAlloc", &[]).contains("taken"));
        assert_eq!(call(&mut mock, "TlsFree", &[63]), 1);
        assert_eq!(call(&mut mock, "TlsAlloc", &[]), 63);
    }
}

#[test]
fn thread_slots_of_a_process() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        let all_but_two = !(1u64 << 5 | 1 << 63);
        mock.seed[8..16].copy_from_slice(&all_but_two.to_le_bytes());
        for index in [5, 63] {
            assert_eq!(with_error(&mut mock, "TlsAlloc", &[]), (index, 1234));
        }
        assert!(refused(&mut mock, "TlsAlloc", &[]).contains("taken"));
        // One that the process had
        assert_eq!(with_error(&mut mock, "TlsFree", &[0]), (1, 1234));
        assert_eq!(with_error(&mut mock, "TlsAlloc", &[]), (0, 1234));

        mock.slots = Err(Stop::Refused("nobody knows".into()));
        for (name, args) in [("TlsAlloc", &[][..]), ("TlsFree", &[0])] {
            assert!(refused(&mut mock, name, args).contains("nobody knows"));
        }
        assert_eq!(call(&mut mock, "TlsSetValue", &[1, 9]), 1);
        assert_eq!(call(&mut mock, "TlsGetValue", &[1]), 9);
        assert_eq!(call(&mut mock, "FlsAlloc", &[0]), 1);
    }
}

#[test]
fn fiber_slots() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        for index in 1..4 {
            assert_eq!(with_error(&mut mock, "FlsAlloc", &[0]), (index, 1234));
        }
        let value = largest(pointer) - 4;
        assert_eq!(with_error(&mut mock, "FlsSetValue", &[3, value]), (1, 1234));
        assert_eq!(with_error(&mut mock, "FlsGetValue", &[3]), (value, 0));
        assert_eq!(with_error(&mut mock, "FlsGetValue", &[2]), (0, 0));
        assert_eq!(with_error(&mut mock, "FlsFree", &[3]), (1, 1234));
        assert_eq!(with_error(&mut mock, "FlsFree", &[3]), (0, 87));
        assert_eq!(call(&mut mock, "FlsGetValue", &[3]), 0);
        // A free slot can still be written, and is cleared when it is given again
        assert_eq!(call(&mut mock, "FlsSetValue", &[3, 9]), 1);
        assert_eq!(call(&mut mock, "FlsGetValue", &[3]), 9);
        assert_eq!(call(&mut mock, "FlsAlloc", &[0]), 3);
        assert_eq!(call(&mut mock, "FlsGetValue", &[3]), 0);

        for index in [0, 4080, 0xFFFF_FFFF] {
            assert_eq!(with_error(&mut mock, "FlsGetValue", &[index]), (0, 87));
            assert_eq!(with_error(&mut mock, "FlsSetValue", &[index, 1]), (0, 87));
            assert_eq!(with_error(&mut mock, "FlsFree", &[index]), (0, 87));
        }
        for index in [64, 4079] {
            assert_eq!(with_error(&mut mock, "FlsGetValue", &[index]), (0, 0));
            assert!(refused(&mut mock, "FlsSetValue", &[index, 1]).contains("64"));
        }

        // A slot with a callback can be freed while it holds nothing
        let with_callback = call(&mut mock, "FlsAlloc", &[0x1234]);
        assert_eq!(call(&mut mock, "FlsFree", &[with_callback]), 1);
        let with_callback = call(&mut mock, "FlsAlloc", &[0x1234]);
        call(&mut mock, "FlsSetValue", &[with_callback, 5]);
        assert!(refused(&mut mock, "FlsFree", &[with_callback]).contains("callback"));
        assert_eq!(call(&mut mock, "FlsGetValue", &[with_callback]), 5);
        call(&mut mock, "FlsSetValue", &[with_callback, 0]);
        assert_eq!(call(&mut mock, "FlsFree", &[with_callback]), 1);
        // The callback goes with the slot
        let without = call(&mut mock, "FlsAlloc", &[0]);
        assert_eq!(without, with_callback);
        call(&mut mock, "FlsSetValue", &[without, 5]);
        assert_eq!(call(&mut mock, "FlsFree", &[without]), 1);
        // One block holds all the values
        assert_eq!(mock.allocations.len(), 1);

        for _ in 4..64 {
            call(&mut mock, "FlsAlloc", &[0]);
        }
        assert!(refused(&mut mock, "FlsAlloc", &[0]).contains("taken"));
    }
}

/// The fields of the critical section at `at`: the lock count, the recursion count and the owner.
fn section(mock: &Mock, at: u64, pointer: usize) -> (i32, i32, u64) {
    let dword =
        |offset: usize| i32::from_le_bytes(mock.get(at + offset as u64, 4).try_into().unwrap());
    let mut owner = [0; 8];
    owner[..pointer].copy_from_slice(mock.get(at + pointer as u64 + 8, pointer));
    (
        dword(pointer),
        dword(pointer + 4),
        u64::from_le_bytes(owner),
    )
}

#[test]
fn critical_sections() {
    for (pointer, size, thread) in [(4usize, 24usize, 0x24), (8, 40, 0x48)] {
        let mut mock = Mock::new(pointer);
        mock.teb[thread] = 77;
        let at = mock.put(&vec![0xCC; size + 4]);
        let spin = |mock: &Mock| mock.get(at + (size - pointer) as u64, 4).to_vec();
        const DEFAULT: u32 = 0x0200_07D0;
        const SPIN: &str = "InitializeCriticalSectionAndSpinCount";
        const EX: &str = "InitializeCriticalSectionEx";
        for (name, extra, count) in [
            ("InitializeCriticalSection", vec![], DEFAULT),
            (SPIN, vec![0xFF00_0FA0], 4000),
            (SPIN, vec![0xFF00_0000], DEFAULT),
            (EX, vec![4000, 0], 4000),
            (EX, vec![0, 0], DEFAULT),
            (EX, vec![4000, 0x0100_0000], 0x0100_0FA0),
            (EX, vec![0, 0x0100_0000], 0x0300_07D0),
            (EX, vec![4000, 0x0200_0000], DEFAULT),
        ] {
            mock.span(at, size).unwrap().fill(0xCC);
            let mut ints = vec![at];
            ints.extend(extra);
            call(&mut mock, name, &ints);
            // No debug information, and nothing past the structure
            assert_eq!(mock.get(at, pointer), vec![0xFF; pointer], "{name}");
            assert_eq!(section(&mock, at, pointer), (-1, 0, 0), "{name}");
            assert_eq!(
                mock.get(at + 2 * pointer as u64 + 8, pointer),
                vec![0; pointer]
            );
            assert_eq!(spin(&mock), count.to_le_bytes(), "{name}");
            assert_eq!(mock.get(at + size as u64, 4), [0xCC; 4]);
        }
        mock.span(at, size).unwrap().fill(0xCC);
        let refused_count = [at, 0x0100_0000, 0];
        assert_eq!(
            with_error(&mut mock, "InitializeCriticalSectionEx", &refused_count),
            (0, 87)
        );
        assert_eq!(mock.get(at, size), vec![0xCC; size]);
        assert_eq!(
            call(&mut mock, "InitializeCriticalSectionEx", &[at, 0, 0]),
            1
        );

        call(&mut mock, "EnterCriticalSection", &[at]);
        assert_eq!(section(&mock, at, pointer), (-2, 1, 77));
        call(&mut mock, "EnterCriticalSection", &[at]);
        assert_eq!(call(&mut mock, "TryEnterCriticalSection", &[at]), 1);
        assert_eq!(section(&mock, at, pointer), (-2, 3, 77));
        for left in [2, 1] {
            call(&mut mock, "LeaveCriticalSection", &[at]);
            assert_eq!(section(&mock, at, pointer), (-2, left, 77));
        }
        call(&mut mock, "LeaveCriticalSection", &[at]);
        assert_eq!(section(&mock, at, pointer), (-1, 0, 0));
        call(&mut mock, "LeaveCriticalSection", &[at]);
        assert_eq!(section(&mock, at, pointer), (-1, 0, 0));
        call(&mut mock, "DeleteCriticalSection", &[at]);
        assert_eq!(mock.get(at, size), vec![0; size]);
        // One that a startup which didn't run left as zeros
        assert_eq!(call(&mut mock, "TryEnterCriticalSection", &[at]), 1);
        assert_eq!(section(&mock, at, pointer), (-2, 1, 77));
    }
}

#[test]
fn slim_locks() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        let at = mock.put(&[0xCC; 8]);
        let word = |mock: &Mock| mock.get(at, pointer)[0];
        call(&mut mock, "InitializeSRWLock", &[at]);
        assert_eq!(mock.get(at, pointer), vec![0; pointer]);
        for (name, result, after) in [
            ("AcquireSRWLockExclusive", None, 0x1),
            ("TryAcquireSRWLockExclusive", Some(0), 0x1),
            ("TryAcquireSRWLockShared", Some(0), 0x1),
            ("ReleaseSRWLockExclusive", None, 0x0),
            ("AcquireSRWLockShared", None, 0x11),
            ("AcquireSRWLockShared", None, 0x21),
            ("TryAcquireSRWLockShared", Some(1), 0x31),
            ("TryAcquireSRWLockExclusive", Some(0), 0x31),
            ("ReleaseSRWLockShared", None, 0x21),
            ("ReleaseSRWLockShared", None, 0x11),
            ("ReleaseSRWLockShared", None, 0x0),
            ("TryAcquireSRWLockExclusive", Some(1), 0x1),
            ("ReleaseSRWLockExclusive", None, 0x0),
            ("TryAcquireSRWLockShared", Some(1), 0x11),
            ("ReleaseSRWLockShared", None, 0x0),
        ] {
            let got = call(&mut mock, name, &[at]);
            if let Some(result) = result {
                assert_eq!(got, result, "{name}");
            }
            assert_eq!(word(&mock), after, "{name}");
        }
        // What would wait forever or release what isn't held
        for name in ["ReleaseSRWLockExclusive", "ReleaseSRWLockShared"] {
            assert!(
                refused(&mut mock, name, &[at]).contains("not held"),
                "{name}"
            );
        }
        call(&mut mock, "AcquireSRWLockShared", &[at]);
        assert!(refused(&mut mock, "ReleaseSRWLockExclusive", &[at]).contains("not held"));
        assert!(refused(&mut mock, "AcquireSRWLockExclusive", &[at]).contains("already held"));
        call(&mut mock, "ReleaseSRWLockShared", &[at]);
        call(&mut mock, "AcquireSRWLockExclusive", &[at]);
        assert!(refused(&mut mock, "ReleaseSRWLockShared", &[at]).contains("not held"));
        for name in ["AcquireSRWLockExclusive", "AcquireSRWLockShared"] {
            assert!(
                refused(&mut mock, name, &[at]).contains("already held"),
                "{name}"
            );
        }
    }
}

#[test]
fn interlocked_arithmetic() {
    let mut mock = Mock::new(4);
    let at = mock.put(&i32::MAX.to_le_bytes());
    let value = |mock: &Mock| i32::from_le_bytes(mock.get(at, 4).try_into().unwrap());
    let min = i64::from(i32::MIN) as u64;
    assert_eq!(call(&mut mock, "InterlockedIncrement", &[at]), min);
    assert_eq!(value(&mock), i32::MIN);
    assert_eq!(
        call(&mut mock, "InterlockedDecrement", &[at]),
        i32::MAX as u64
    );
    assert_eq!(
        call(&mut mock, "InterlockedExchange", &[at, 9]),
        i32::MAX as u64
    );
    assert_eq!(call(&mut mock, "InterlockedExchangeAdd", &[at, 3]), 9);
    assert_eq!(value(&mock), 12);
    assert_eq!(
        call(&mut mock, "InterlockedCompareExchange", &[at, 1, 12]),
        12
    );
    assert_eq!(value(&mock), 1);
    assert_eq!(
        call(&mut mock, "InterlockedCompareExchange", &[at, 7, 99]),
        1
    );
    assert_eq!(value(&mock), 1);
    assert!(
        mock.run(KERNEL, "InterlockedIncrement", &[2 * ENDLESS])
            .is_err()
    );
}

#[test]
fn small_helpers() {
    for (pointer, process, thread) in [(4, 0x20, 0x24), (8, 0x40, 0x48)] {
        let mut mock = Mock::new(pointer);
        mock.teb[process] = 11;
        mock.teb[thread] = 22;
        assert_eq!(call(&mut mock, "GetCurrentProcessId", &[]), 11);
        assert_eq!(call(&mut mock, "GetCurrentThreadId", &[]), 22);
        let value = largest(pointer) - 7;
        assert_eq!(call(&mut mock, "EncodePointer", &[value]), value);
        assert_eq!(call(&mut mock, "DecodePointer", &[value]), value);

        let narrow = mock.string("abc");
        let wide = mock.wide("ab\u{141}");
        assert_eq!(call(&mut mock, "lstrlenA", &[narrow]), 3);
        assert_eq!(call(&mut mock, "lstrlenW", &[wide]), 3);
        for name in ["lstrlenA", "lstrlenW"] {
            assert_eq!(with_error(&mut mock, name, &[0]), (0, 1234), "{name}");
            assert_eq!(call(&mut mock, name, &[8]), 0, "{name}");
            // A string without an end stops instead of running on
            assert!(!refused(&mut mock, name, &[ENDLESS]).is_empty());
        }
    }
}

#[test]
fn multiply_then_divide() {
    let mut mock = Mock::new(8);
    const MIN: i32 = i32::MIN;
    const MAX: i32 = i32::MAX;
    for (a, b, c, result) in [
        (1, 1, 2, 1),
        (-1, 1, 2, -1),
        (1, -1, -2, 1),
        (3, 1, 2, 2),
        (5, 5, -10, -3),
        (1, 1, 3, 0),
        (2, 1, 3, 1),
        (MAX, 2, 2, MAX),
        (MAX, 2, 1, -1),
        (MIN, 1, 1, -1),
        (MIN, -1, 1, -1),
        (MIN, 1, -1, -1),
        (1, 1, 0, -1),
        (0, 0, 0, -1),
        (MAX, MAX, MAX, MAX),
        (MIN, MIN, MIN, -1),
        // The smallest int as a factor only gives 0 or -1
        (MIN, 1, 2, -1),
        (1, MIN, 2, -1),
        (-1, MIN, -3, -1),
        (2, MIN, MIN, -1),
        (MIN, 0, 1, 0),
        (0, MIN, 1, 0),
        (1, 1, MIN, 0),
        (0x4000_0000, 4, 2, -1),
        (-0x7FFF_FFFF, 1, 1, -0x7FFF_FFFF),
    ] {
        let args = [a, b, c].map(|value| u64::from(value as u32));
        let got = match mock.run(KERNEL, "MulDiv", &args) {
            Ok(Value::Int(value)) => value,
            other => panic!("MulDiv returned {other:?}"),
        };
        assert_eq!(got, i64::from(result) as u64, "{a} {b} {c}");
    }
    // None of it touches the last error or anything else of the thread block
    assert!(mock.teb.iter().all(|&byte| byte == 0));
}
