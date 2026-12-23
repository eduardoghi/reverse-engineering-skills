//! What the functions leave behind: the contents of new blocks, the bytes that are written and the address that a
//! failure names.

use super::*;

#[test]
fn memory_that_nothing_asked_to_be_zeroed_does_not_start_with_zeros() {
    const KERNEL: &str = "kernel32.dll";
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        let block = mock.value(UCRT, "malloc", &[5]);
        assert_eq!(mock.get(block, 5), [0xCD; 5]);
        for (name, args) in [("calloc", [5, 1]), ("_recalloc", [0, 5])] {
            let mut args = args.to_vec();
            if name == "_recalloc" {
                args.push(1);
            }
            let block = mock.value(UCRT, name, &args);
            assert_eq!(mock.get(block, 5), [0; 5], "{name}");
        }
        // Only what is new in a block that grows
        mock.write(block, b"abcde").unwrap();
        let grown = mock.value(UCRT, "realloc", &[block, 8]);
        assert_eq!(mock.get(grown, 8), b"abcde\xCD\xCD\xCD");
        let fresh = mock.value(UCRT, "realloc", &[0, 3]);
        assert_eq!(mock.get(fresh, 3), [0xCD; 3]);

        for (flags, start) in [(0, 0xCD), (8, 0)] {
            let block = mock.value(KERNEL, "HeapAlloc", &[1, flags, 4]);
            assert_eq!(mock.get(block, 4), [start; 4], "HeapAlloc {flags}");
            mock.write(block, b"wxyz").unwrap();
            let grown = mock.value(KERNEL, "HeapReAlloc", &[1, flags, block, 6]);
            let expected = [b'w', b'x', b'y', b'z', start, start];
            assert_eq!(mock.get(grown, 6), expected, "HeapReAlloc {flags}");
        }
    }
}

#[test]
fn a_block_that_does_not_fit_leaves_enomem() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        let most = (u64::MAX >> (64 - 8 * pointer)) - 15;
        for (name, args) in [
            ("malloc", vec![most]),
            ("calloc", vec![most, 1]),
            ("realloc", vec![0, most]),
            ("_recalloc", vec![0, most, 1]),
        ] {
            assert_eq!(mock.value(UCRT, name, &args), 0, "{name}");
            assert_eq!(mock.errno(), 12, "{name}");
        }
        // Freeing with a size of 0 is no failure
        let block = mock.value(UCRT, "malloc", &[4]);
        assert_eq!(mock.value(UCRT, "realloc", &[block, 0]), 0);
        assert_eq!(mock.errno(), 0);
    }
}

#[test]
fn a_change_of_case_writes_only_the_letters_that_change() {
    for pointer in BOTH {
        for (name, width) in [("_strlwr", 1), ("_wcslwr", 2)] {
            let mut mock = Mock::new(pointer);
            let text = mock.text(width, "ab,cd 12");
            mock.writes = 0;
            mock.value(MSVCRT, name, &[text]);
            assert_eq!(mock.writes, 0, "{name}");
            let text = mock.text(width, "aBCd,E");
            (mock.writes, mock.written) = (0, 0);
            mock.value(MSVCRT, name, &[text]);
            // `BC` together and then `E`
            assert_eq!((mock.writes, mock.written), (2, 3 * width as u64), "{name}");
            assert_eq!(mock.characters(text, width, 6), "abcd,e");
        }
    }
}

#[test]
fn a_failure_names_the_first_address_that_can_not_be_used() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        let at = mock.put(&[b'a'; 16]);
        let end = BASE + mock.memory.len() as u64;
        for (name, args) in [
            ("memset", [at, 0, 0x3000]),
            ("memcpy", [at, at + 1, 0x3000]),
            ("memcmp", [at, at, 0x3000]),
        ] {
            let failed = mock.run(UCRT, name, &args);
            assert_eq!(failed, Err(Stop::BadPointer(end)), "{name}");
        }
    }
}
