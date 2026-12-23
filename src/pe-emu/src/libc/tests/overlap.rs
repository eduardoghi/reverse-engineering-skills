//! `sprintf` with its own buffer as an argument, with the results of the Windows DLL named in each call.

use super::*;

/// What `sprintf` or the universal CRT leaves in a buffer that holds `text`. `b` in `args` is the buffer, `d` the text
/// `DIR` and `i` the number 12.
fn over(pointer: usize, dll: &str, text: &str, format: &str, args: &str) -> (i32, String) {
    let mut mock = Mock::new(pointer);
    let buffer = mock.hashes(1, 64);
    mock.write(buffer, text.as_bytes()).unwrap();
    let (format, dir) = (mock.string(format), mock.string("DIR"));
    let args: Vec<u64> = args
        .chars()
        .map(|arg| match arg {
            'b' => buffer,
            'd' => dir,
            _ => 12,
        })
        .collect();
    let result = if dll == UCRT {
        common(&mut mock, 2, buffer, 64, format, &args).unwrap()
    } else {
        let mut ints = vec![buffer, format];
        ints.extend(args);
        mock.signed(dll, "sprintf", &ints)
    };
    let text = mock.get(buffer, 64);
    let text = text.split(|&byte| byte == 0).next().unwrap_or_default();
    (result, String::from_utf8_lossy(text).into_owned())
}

#[test]
fn the_older_runtimes_copy_a_string_one_character_at_a_time() {
    for pointer in BOTH {
        for dll in [MSVCRT, "msvcr100.dll", "msvcr120.dll"] {
            for (text, format, args, expected) in [
                ("abcdef\0", "x%s", "b", "xxxxxxx"),
                ("abcdef\0", "%s/%s", "db", "DIR/DIR/DI"),
                ("abcdef\0", "<%s>", "b", "<<<<<<<>"),
                ("abcdef\0", "%d%s", "ib", "12121212"),
                ("abcdef\0", "%s!", "b", "abcdef!"),
                ("abcdef\0", "%8s", "b", "        "),
                // The text before it joins the two halves
                ("ab\0cdef\0", "xyz%s", "b", "xyzxyzxyzx"),
            ] {
                let (result, text) = over(pointer, dll, text, format, args);
                assert_eq!(text, expected, "{dll} {format} {pointer}");
                assert_eq!(result as usize, expected.len(), "{dll} {format}");
            }
        }
    }
}

#[test]
fn the_universal_crt_copies_a_string_as_a_block() {
    for pointer in BOTH {
        for (text, format, args, expected) in [
            ("abcdef\0", "x%s", "b", "xxbcdef"),
            ("abcdef\0", "%s!", "b", "abcdef!"),
            ("abcdef\0", "%s%d", "bi", "abcdef12"),
            ("abcdef\0", "%8s", "b", "    cdef"),
            ("ab\0cdef\0", "xyz%s", "b", "xyzxyzcdef"),
        ] {
            let (result, text) = over(pointer, UCRT, text, format, args);
            assert_eq!(text, expected, "{format} {pointer}");
            assert_eq!(result as usize, expected.len(), "{format}");
        }
    }
}

#[test]
fn a_narrow_string_widened_over_itself_fails_at_the_first_nul_it_wrote() {
    for pointer in BOTH {
        for (ahead, older, universal) in [
            (0, &b"a\0\0\0efgh"[..], &b"\0\0cdefgh"[..]),
            (1, b"a\0b\0\0\0fgh", b"\0\0b\0defgh"),
            (5, b"a\0b\0c\0d\0e\0f\0\0\0", b"\0\0b\0c\0d\0e\0f\0h"),
        ] {
            for (dll, expected) in [(MSVCRT, older), (MSVCR, older), (UCRT, universal)] {
                let (result, bytes) = widened(pointer, dll, ahead);
                assert_eq!(result, -1, "{dll} {ahead}");
                assert_eq!(bytes[..expected.len()], *expected, "{dll} {ahead}");
            }
        }
        // Every character is read in time
        for dll in [MSVCRT, MSVCR, UCRT] {
            let (result, bytes) = widened(pointer, dll, 7);
            assert_eq!(result, 8, "{dll}");
            assert_eq!(bytes[..18], *b"a\0b\0c\0d\0e\0f\0g\0h\0\0\0", "{dll}");
        }
    }
}

/// What a wide print of `%hs` returns and leaves in a buffer, for the string `abcdefgh` some bytes into the buffer.
fn widened(pointer: usize, dll: &str, ahead: u64) -> (i32, Vec<u8>) {
    let mut mock = Mock::new(pointer);
    let buffer = mock.hashes(2, 60);
    mock.write(buffer + ahead, b"abcdefgh\0").unwrap();
    let format = mock.wide("%hs");
    let result = if dll == UCRT {
        mock.stack = (buffer + ahead).to_le_bytes()[..pointer].to_vec();
        let mut ints = vec![2];
        ints.extend(&[0; 1][..usize::from(pointer == 4)]);
        ints.extend([buffer, 60, format, 0, STACK]);
        mock.signed(dll, "__stdio_common_vswprintf", &ints)
    } else {
        mock.signed(dll, "_snwprintf", &[buffer, 60, format, buffer + ahead])
    };
    (result, mock.get(buffer, 120).to_vec())
}

#[test]
fn a_format_that_would_be_overwritten_before_it_is_read_stops_the_call() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        let buffer = mock.hashes(1, 64);
        mock.write(buffer, b"ab%s\0").unwrap();
        let text = mock.string("0123456789");
        let why = mock.refusal(MSVCRT, "sprintf", &[buffer, buffer, text]);
        assert!(why.contains("format"), "{why}");
        // Text that goes over the rest of itself, and over what it already gave
        let format = mock.string("abcdefgh");
        for ahead in [1, 3] {
            let args = [format + ahead, 9, format];
            let why = mock.refusal(MSVCRT, "_snprintf", &args);
            assert!(why.contains("format"), "{why}");
        }
        let format = mock.string("abcdefgh") + 2;
        assert_eq!(mock.value(MSVCRT, "_snprintf", &[format - 2, 9, format]), 6);
        assert_eq!(mock.get(format - 2, 9), b"cdefgh\0h\0");
        // Each character takes the place that it was read from
        let format = mock.string("abc");
        assert_eq!(mock.value(MSVCRT, "sprintf", &[format, format]), 3);
        assert_eq!(mock.get(format, 4), b"abc\0");
        // Only what is counted, and not written, goes past the format
        let (buffer, text) = (mock.string("########%s!"), mock.string("0123456789abcdef"));
        let result = common(&mut mock, 2, buffer, 3, buffer + 8, &[text]).unwrap();
        assert_eq!((result, mock.get(buffer, 12)), (17, &b"01\0#####%s!\0"[..]));
    }
}
