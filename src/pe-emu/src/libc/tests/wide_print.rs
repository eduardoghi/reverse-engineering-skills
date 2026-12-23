//! `printf` of wide text and the bounds checked `printf`.

use super::*;

const MSVCR100: &str = "msvcr100.dll";

#[derive(Clone, Copy)]
enum Item<'a> {
    Number(u64),
    Double(f64),
    Narrow(&'a str),
    Wide(&'a str),
}

use Item::{Double, Narrow, Number, Wide};

/// A guest, and the values of the arguments with their strings in its memory.
struct Call {
    mock: Mock,
    values: Vec<u64>,
}

impl Call {
    fn new(pointer: usize, items: &[Item]) -> Call {
        let mut mock = Mock::new(pointer);
        let mut values = Vec::new();
        for &item in items {
            match item {
                Number(value) => values.push(value),
                Double(value) if pointer == 4 => {
                    let bits = value.to_bits();
                    values.extend([bits & 0xFFFF_FFFF, bits >> 32]);
                }
                Double(value) => values.push(value.to_bits()),
                Narrow(text) => {
                    let bytes: Vec<u8> = text.chars().map(|c| c as u8).chain([0]).collect();
                    values.push(mock.put(&bytes));
                }
                Wide(text) => values.push(mock.wide(text)),
            }
        }
        Call { mock, values }
    }

    fn list(&mut self) -> u64 {
        let size = self.mock.pointer;
        self.mock.stack = self
            .values
            .iter()
            .flat_map(|value| value.to_le_bytes().into_iter().take(size))
            .collect();
        STACK
    }

    /// A function of the universal CRT, with `sizes` between the buffer and the format.
    fn common(
        &mut self,
        name: &str,
        options: u64,
        buffer: u64,
        sizes: &[u64],
        format: u64,
    ) -> Result<i32, Stop> {
        let list = self.list();
        let mut ints = vec![options];
        if self.mock.pointer == 4 {
            ints.push(0);
        }
        ints.push(buffer);
        ints.extend(sizes);
        ints.extend([format, 0, list]);
        self.int(UCRT, name, &ints)
    }

    fn int(&mut self, dll: &str, name: &str, ints: &[u64]) -> Result<i32, Stop> {
        match self.mock.run(dll, name, ints)? {
            Value::Int(value) => Ok(value as u32 as i32),
            other => panic!("{name} returned {other:?}"),
        }
    }
}

/// What a wide print writes up to the NUL, and what it returns.
fn print_wide(
    pointer: usize,
    dll: &str,
    options: u64,
    format: &str,
    items: &[Item],
) -> (String, i32) {
    let mut call = Call::new(pointer, items);
    let buffer = call.mock.hashes(2, 80);
    let format = call.mock.wide(format);
    let result = if dll == UCRT {
        call.common("__stdio_common_vswprintf", options, buffer, &[80], format)
    } else {
        let mut ints = vec![buffer, 80, format];
        ints.extend(&call.values);
        call.int(dll, "_snwprintf", &ints)
    }
    .unwrap();
    let units = call.mock.wide_get(buffer, 80);
    let end = units.iter().position(|&unit| unit == 0).unwrap_or(80);
    (String::from_utf16_lossy(&units[..end]), result)
}

#[track_caller]
fn assert_wide(dll: &str, options: u64, format: &str, items: &[Item], expected: &str) {
    for pointer in BOTH {
        let (text, result) = print_wide(pointer, dll, options, format, items);
        assert_eq!(text, expected, "{dll} {options} {format}");
        assert_eq!(result, expected.encode_utf16().count() as i32, "{format}");
    }
}

#[test]
fn strings_and_characters_of_both_widths() {
    let strings = [Wide("w\u{e9}"), Narrow("n\u{e9}")];
    for (dll, options) in [(MSVCRT, 0), (MSVCR100, 0), (UCRT, 4)] {
        assert_wide(dll, options, "%s|%S", &strings, "w\u{e9}|n\u{e9}");
        assert_wide(
            dll,
            options,
            "%hs|%ls|%ws",
            &[Narrow("n"), Wide("w"), Wide("v")],
            "n|w|v",
        );
        let characters = [Number(0x3B1), Number(0x141), Number(0x142), Number(0x3B2)];
        assert_wide(
            dll,
            options,
            "%c|%C|%hc|%lc",
            &characters,
            "\u{3b1}|A|B|\u{3b2}",
        );
        assert_wide(
            dll,
            options,
            "[%-4C|%04S]",
            &[Number(0x41), Narrow("z")],
            "[A   |000z]",
        );
        assert_wide(dll, options, "a\u{3b1}%%\u{e9}", &[], "a\u{3b1}%\u{e9}");
        assert_wide(
            dll,
            options,
            "%s|%S|%.1s|%5s|",
            &[Number(0), Number(0), Wide("ab"), Wide("cd")],
            "(null)|(null)|a|   cd|",
        );
        assert_wide(
            dll,
            options,
            "%d %5.1f|%S",
            &[Number(5), Double(2.25), Narrow("xxx")],
            "5   2.3|xxx",
        );
    }
    // Without the option of the wide specifiers, the universal CRT reads `%s` as narrow
    // A narrow string read as wide ends only at two zero bytes
    let strings = [Wide("w\u{e9}"), Narrow("n\u{e9}\0")];
    assert_wide(UCRT, 0, "%s|%S", &strings, "w|\u{e96e}");
    let characters = [Number(0x3B1), Number(0x141), Number(0x142), Number(0x3B2)];
    assert_wide(
        UCRT,
        0,
        "%c|%C|%hc|%lc",
        &characters,
        "\u{b1}|\u{141}|B|\u{3b2}",
    );
    for options in [0, 4] {
        assert_wide(
            UCRT,
            options,
            "%Ts|%Tc",
            &[Wide("\u{3b1}"), Number(0x3B2)],
            "\u{3b1}|\u{3b2}",
        );
    }
    assert_wide(
        MSVCRT,
        0,
        "%5c|%-3c|",
        &[Number(0x3B1), Number(0x62)],
        "    \u{3b1}|b  |",
    );
}

#[test]
fn wide_text_that_does_not_fit() {
    // Options, room, result and the start of the buffer
    let cases: &[(u64, u64, i32, &str)] = &[
        (0, 6, 5, "12345\0#"),
        (0, 5, -2, "1234\0#"),
        (0, 4, -2, "123\0#"),
        (0, 1, -2, "\0#"),
        (0, 0, -1, "##"),
        (1, 6, 5, "12345\0#"),
        (1, 5, 5, "12345#"),
        (1, 4, -1, "1234#"),
        (2, 5, 5, "1234\0#"),
        (2, 4, 5, "123\0#"),
        (2, 0, 5, "##"),
        (3, 4, -1, "1234#"),
    ];
    for pointer in BOTH {
        for &(options, room, result, start) in cases {
            let mut call = Call::new(pointer, &[Number(12345)]);
            let buffer = call.mock.hashes(2, 8);
            let format = call.mock.wide("%d");
            let got = call.common("__stdio_common_vswprintf", options, buffer, &[room], format);
            assert_eq!(got, Ok(result), "{options} {room}");
            assert_eq!(call.mock.characters(buffer, 2, start.len()), start);
            assert_eq!(call.mock.errno(), 0);
            let counted = call.common("__stdio_common_vswprintf", options, 0, &[0], format);
            assert_eq!(counted, Ok(5));
        }
        for dll in [MSVCRT, MSVCR100] {
            for (room, result, start, errno) in [
                (6, 5, "12345\0#", 0),
                (5, 5, "12345#", 34),
                (4, -1, "1234#", 34),
                (0, -1, "##", 34),
            ] {
                let mut call = Call::new(pointer, &[Number(12345)]);
                let buffer = call.mock.hashes(2, 8);
                let format = call.mock.wide("%d");
                let got = call.int(dll, "_snwprintf", &[buffer, room, format, 12345]);
                assert_eq!(got, Ok(result), "{room}");
                assert_eq!(call.mock.characters(buffer, 2, start.len()), start);
                assert_eq!(call.mock.errno(), errno, "{room}");
                call.values = vec![12345];
                let list = call.list();
                let got = call.int(dll, "_vsnwprintf", &[buffer, room, format, list]);
                assert_eq!(got, Ok(result));
                assert_eq!(call.int(dll, "_snwprintf", &[0, 0, format, 12345]), Ok(5));
                assert_eq!(call.int(dll, "swprintf", &[buffer, format, 7]), Ok(1));
                assert_eq!(call.mock.characters(buffer, 2, 2), "7\0");
                let list = call.list();
                assert_eq!(call.int(dll, "vswprintf", &[buffer, format, list]), Ok(5));
                assert_eq!(call.mock.characters(buffer, 2, 6), "12345\0");
            }
        }
    }
}

/// Calls the bounds checked print of one runtime with `%d` of 12345, and `most` for the `snprintf_s` forms.
fn bounded(
    pointer: usize,
    dll: &str,
    width: usize,
    size: u64,
    most: Option<u64>,
) -> (Result<i32, Stop>, String, u32) {
    let mut call = Call::new(pointer, &[Number(12345)]);
    let buffer = call.mock.hashes(width, 16);
    let format = call.mock.text(width, "%d");
    let wide = width == 2;
    let result = if dll == UCRT {
        let name = match (most.is_some(), wide) {
            (false, false) => "__stdio_common_vsprintf_s",
            (false, true) => "__stdio_common_vswprintf_s",
            (true, false) => "__stdio_common_vsnprintf_s",
            (true, true) => "__stdio_common_vsnwprintf_s",
        };
        let mut sizes = vec![size];
        sizes.extend(most);
        call.common(name, 0, buffer, &sizes, format)
    } else {
        let name = match (most.is_some(), wide) {
            (false, false) => "sprintf_s",
            (false, true) => "swprintf_s",
            (true, false) => "_snprintf_s",
            (true, true) => "_snwprintf_s",
        };
        let mut ints = vec![buffer, size];
        ints.extend(most);
        ints.extend([format, 12345]);
        let listed = {
            let list = call.list();
            let mut ints = ints.clone();
            ints.pop();
            ints.push(list);
            let name = match (most.is_some(), wide) {
                (false, false) => "vsprintf_s",
                (false, true) => "vswprintf_s",
                (true, false) => "_vsnprintf_s",
                (true, true) => "_vsnwprintf_s",
            };
            let before = call.mock.wide_get(buffer, 16 * width / 2);
            let result = call.int(dll, name, &ints);
            let after = call.mock.wide_get(buffer, 16 * width / 2);
            let bytes: Vec<u8> = before.iter().flat_map(|unit| unit.to_le_bytes()).collect();
            call.mock.write(buffer, &bytes).unwrap();
            call.mock.errno();
            (result, after)
        };
        let result = call.int(dll, name, &ints);
        assert_eq!(listed.0.is_ok(), result.is_ok(), "{name}");
        assert_eq!(
            listed.1,
            call.mock.wide_get(buffer, 16 * width / 2),
            "{name}"
        );
        result
    };
    let text = call.mock.characters(buffer, width, 10);
    (result, text, call.mock.errno())
}

#[test]
fn bounds_checked_printing() {
    let all = |pointer: usize| u64::MAX >> (64 - 8 * pointer);
    for pointer in BOTH {
        for width in [1, 2] {
            // Size and what is left of a text that doesn't fit
            for (size, left) in [(5, "\x00234\0#####"), (1, "\0#########")] {
                let (result, text, errno) = bounded(pointer, MSVCRT, width, size, None);
                assert_eq!((result, text.as_str(), errno), (Ok(-1), left, 34));
                for dll in [MSVCR100, UCRT] {
                    let (result, text, errno) = bounded(pointer, dll, width, size, None);
                    let why = match result {
                        Err(Stop::Refused(why)) => why,
                        other => panic!("{dll} returned {other:?}"),
                    };
                    assert!(why.contains("too few for the text"), "{why}");
                    assert_eq!((text.as_str(), errno), (left, 34), "{dll}");
                }
            }
            let (result, text, errno) = bounded(pointer, MSVCRT, width, 0, None);
            assert_eq!((result, text.as_str(), errno), (Ok(-1), "##########", 22));
            assert!(bounded(pointer, UCRT, width, 0, None).0.is_err());

            // Only msvcrt.dll also ends the text at the end of the buffer
            for (dll, left) in [
                (MSVCRT, "12345\0###\0"),
                (MSVCR100, "12345\0####"),
                (UCRT, "12345\0####"),
            ] {
                let (result, text, _) = bounded(pointer, dll, width, 10, None);
                assert_eq!((result, text.as_str()), (Ok(5), left), "{dll}");
                let (result, text, _) = bounded(pointer, dll, width, 6, None);
                assert_eq!((result, text.as_str()), (Ok(5), "12345\0####"), "{dll}");
            }

            for dll in [MSVCRT, MSVCR100, UCRT] {
                // Size, count, result and the start of the buffer
                for (size, most, expected, left) in [
                    (8, 3, -1, "123\0######"),
                    (8, 0, -1, "\0#########"),
                    (8, 8, 5, "12345\0#\0##"),
                    (8, all(pointer), 5, "12345\0#\0##"),
                    (6, 8, 5, "12345\0####"),
                    (6, 5, 5, "12345\0####"),
                    (5, 3, -1, "123\0######"),
                    (5, all(pointer), -1, "1234\0#####"),
                ] {
                    let (result, text, _) = bounded(pointer, dll, width, size, Some(most));
                    assert_eq!(
                        (result, text.as_str()),
                        (Ok(expected), left),
                        "{dll} {size} {most}"
                    );
                }
                for (size, most) in [(5, 5), (5, 8), (3, 3)] {
                    let (result, text, errno) = bounded(pointer, dll, width, size, Some(most));
                    assert_eq!(result.is_ok(), dll == MSVCRT);
                    assert!(text.starts_with('\0'), "{text:?}");
                    assert_eq!(errno, 34);
                }
                let second = if dll == MSVCRT {
                    "12345\0##\0#"
                } else {
                    "12345\0####"
                };
                let (result, text, _) = bounded(pointer, dll, width, 12, Some(8));
                assert_eq!((result, text.as_str()), (Ok(5), second), "{dll}");
            }
        }

        let mut call = Call::new(pointer, &[Number(1)]);
        let format = call.mock.string("%d");
        let buffer = call.mock.hashes(1, 8);
        assert_eq!(
            call.common("__stdio_common_vsnprintf_s", 0, 0, &[0, 0], format),
            Ok(0)
        );
        for sizes in [[8, 0], [0, 4]] {
            let buffer = if sizes[0] == 0 { buffer } else { 0 };
            assert!(
                call.common("__stdio_common_vsnprintf_s", 0, buffer, &sizes, format)
                    .is_err()
            );
        }
        assert!(
            call.common("__stdio_common_vsprintf_s", 0, buffer, &[8], 0)
                .is_err()
        );

        // A wide character without a byte empties the buffer
        let mut call = Call::new(pointer, &[Wide("\u{3b1}")]);
        let format = call.mock.string("a%ls");
        let buffer = call.mock.hashes(1, 8);
        assert_eq!(
            call.common("__stdio_common_vsprintf_s", 0, buffer, &[8], format),
            Ok(-1)
        );
        assert_eq!(call.mock.get(buffer, 3), b"\0\0#");
        assert_eq!(call.mock.errno(), 42);
    }
}

/// Prints `format` into a buffer of 8 characters with a bounds checked function of one runtime.
fn checked(
    pointer: usize,
    dll: &str,
    format: &str,
    items: &[Item],
) -> (Result<i32, Stop>, Vec<u8>, u32) {
    let mut call = Call::new(pointer, items);
    let buffer = call.mock.hashes(1, 8);
    let format = call.mock.string(format);
    let result = if dll == UCRT {
        call.common("__stdio_common_vsprintf_s", 0, buffer, &[8], format)
    } else {
        let list = call.list();
        call.int(dll, "vsprintf_s", &[buffer, 8, format, list])
    };
    (result, call.mock.get(buffer, 8).to_vec(), call.mock.errno())
}

/// `checked` without arguments, for a buffer of `size` characters.
fn checked_in(
    pointer: usize,
    dll: &str,
    format: &str,
    size: u64,
) -> (Result<i32, Stop>, Vec<u8>, u32) {
    let mut call = Call::new(pointer, &[]);
    let buffer = call.mock.hashes(1, 16);
    let format = call.mock.string(format);
    let list = call.list();
    let result = call.int(dll, "vsprintf_s", &[buffer, size, format, list]);
    (
        result,
        call.mock.get(buffer, 16).to_vec(),
        call.mock.errno(),
    )
}

#[test]
fn bounds_checked_formats_must_be_whole() {
    for pointer in BOTH {
        for format in [
            "a%", "a%-", "a%5", "a%.", "a%l", "a%I64", "a%y", "a%5y", "a% %", "a%5%", "a%l%",
            "a%5-d", "a%5.3.2d", "a%q",
        ] {
            let (result, buffer, errno) = checked(pointer, MSVCRT, format, &[]);
            assert_eq!((result, errno), (Ok(-1), 22), "{format}");
            assert_eq!((buffer[0], buffer[7]), (0, 0), "{format}");
            for dll in [MSVCR100, UCRT] {
                let (result, buffer, _) = checked(pointer, dll, format, &[]);
                let refused = matches!(&result, Err(Stop::Refused(why)) if why.contains("format"));
                assert!(refused, "{dll} {format} gave {result:?}");
                assert_eq!(buffer[0], 0, "{dll} {format}");
            }
            // The functions that don't check the bounds write what they don't know
            assert!(print(pointer, MSVCRT, format, &[]).is_ok(), "{format}");
        }
        for dll in [MSVCRT, MSVCR100, UCRT] {
            assert_eq!(checked(pointer, dll, "a%%", &[]).0, Ok(2), "{dll}");
        }
        // Letters that the older runtimes write on purpose
        for (format, old, older) in [("%I", true, true), ("%t", true, false), ("%z", true, false)] {
            assert_eq!(
                checked(pointer, MSVCRT, format, &[]).0.is_ok(),
                old,
                "{format}"
            );
            assert_eq!(
                checked(pointer, MSVCR100, format, &[]).0.is_ok(),
                older,
                "{format}"
            );
            assert!(checked(pointer, UCRT, format, &[]).0.is_err(), "{format}");
        }
    }
}

#[test]
fn unmappable_text_in_bounds_checked_printing() {
    for pointer in BOTH {
        let items = [Wide("\u{3b1}")];
        for dll in [MSVCRT, MSVCR100] {
            let (result, buffer, errno) = checked(pointer, dll, "ab%lscd", &items);
            assert_eq!((result, errno), (Ok(-1), 42), "{dll}");
            assert_eq!(buffer, b"\0b#####\0", "{dll}");
        }
        let (result, buffer, errno) = checked(pointer, UCRT, "ab%lscd", &items);
        assert_eq!((result, errno), (Ok(-1), 42));
        assert_eq!(buffer, b"\0b\0#####");

        // With a count, the older runtimes end the text at it
        for dll in [MSVCRT, MSVCR100] {
            let mut call = Call::new(pointer, &items);
            let buffer = call.mock.hashes(1, 8);
            let format = call.mock.string("ab%ls");
            let list = call.list();
            let got = call.int(dll, "_vsnprintf_s", &[buffer, 8, 3, format, list]);
            assert_eq!(got, Ok(-1));
            assert_eq!(call.mock.get(buffer, 8), b"\0b#\0####", "{dll}");
        }
    }
}

#[test]
fn termination_options_of_the_bounds_checked_functions() {
    // Options, size, count, result and the start of the buffer
    let cases: &[(u64, u64, Option<u64>, i32, &str)] = &[
        (1, 8, None, 5, "12345\0##"),
        (1, 5, None, 5, "12345###"),
        (1, 3, None, -1, "\x0023#####"),
        (2, 3, None, 5, "12\0#####"),
        (3, 3, None, -1, "\x0023#####"),
        (0, 8, Some(2), -1, "12\0#####"),
        (1, 8, Some(2), -1, "\x0023#####"),
        (1, 8, Some(4), 5, "12345###"),
        (2, 8, Some(2), 5, "12\0#####"),
        (1, 8, Some(8), 5, "12345\0#\0"),
        (1, 5, Some(5), 5, "1234\0###"),
        (1, 3, Some(4), -1, "\x002\0#####"),
        (2, 3, Some(4), 5, "12\0#####"),
    ];
    for pointer in BOTH {
        for &(options, size, most, result, left) in cases {
            let mut call = Call::new(pointer, &[Number(12345)]);
            let buffer = call.mock.hashes(1, 8);
            let format = call.mock.string("%d");
            let (name, mut sizes) = ("__stdio_common_vsprintf_s", vec![size]);
            sizes.extend(most);
            let name = if most.is_some() {
                "__stdio_common_vsnprintf_s"
            } else {
                name
            };
            let got = call.common(name, options, buffer, &sizes, format);
            assert_eq!(got, Ok(result), "{options} {size} {most:?}");
            assert_eq!(
                call.mock.characters(buffer, 1, 8).get(..left.len()),
                Some(left)
            );
        }
    }
}

#[test]
fn older_wide_printing_takes_u_ffff_for_an_error() {
    for pointer in BOTH {
        // The format, its argument and the characters written before msvcr gives up
        for (format, item, written) in [
            ("a%cb", Number(0xFFFF), 2),
            ("a\u{ffff}b", Number(0), 2),
            ("[%3s]", Wide("x\u{ffff}y"), 3),
        ] {
            for (dll, stops) in [
                (MSVCR100, true),
                ("msvcr110.dll", true),
                (MSVCR, true),
                (MSVCRT, false),
                (UCRT, false),
            ] {
                let (text, result) = print_wide(pointer, dll, 4, format, &[item]);
                let units = text.encode_utf16().count() as i32;
                if stops {
                    assert_eq!((result, units), (-1, written), "{dll} {format}");
                    assert!(text.ends_with('\u{ffff}'), "{text:?}");
                } else {
                    assert_eq!(result, units, "{dll} {format}");
                    assert!(units > written, "{dll} {text:?}");
                }
            }
        }
        // Counting writes nothing and so finds no error
        let mut call = Call::new(pointer, &[]);
        let format = call.mock.wide("a\u{ffff}b");
        assert_eq!(call.int(MSVCR100, "_snwprintf", &[0, 0, format]), Ok(3));
    }
}

#[test]
fn a_bad_format_right_after_the_text_is_still_seen() {
    for pointer in BOTH {
        // Format, size and whether the bad part is reached before the buffer is full
        for (format, size, seen) in [
            ("abc%y", 8, true),
            ("abcdefgh%y", 8, true),
            ("abcdefghi%y", 8, false),
        ] {
            let (result, buffer, errno) = checked_in(pointer, MSVCRT, format, size);
            assert_eq!(result, Ok(-1), "{format}");
            assert_eq!(errno, if seen { 22 } else { 34 }, "{format}");
            assert_eq!(buffer[0], 0, "{format}");
        }
        // With a count, one character past it is still printed
        for (format, most, result, errno) in [("ab%y", 1, -1, 22), ("abc%y", 1, -1, 34)] {
            let mut call = Call::new(pointer, &[]);
            let buffer = call.mock.hashes(1, 8);
            let format = call.mock.string(format);
            let got = call.int(MSVCRT, "_snprintf_s", &[buffer, 8, most, format]);
            assert_eq!((got, call.mock.errno()), (Ok(result), errno));
        }
        for format in ["%a", "%A"] {
            assert_eq!(checked(pointer, MSVCRT, format, &[Double(1.0)]).0, Ok(-1));
            assert!(print(pointer, MSVCRT, format, &[F(1.0)]).unwrap().1 > 0);
        }
        // The other runtimes take them
        for dll in [MSVCR100, UCRT] {
            for format in ["%.0a", "%.0A"] {
                assert_eq!(
                    checked(pointer, dll, format, &[Double(1.0)]).0,
                    Ok(6),
                    "{dll}"
                );
            }
        }
    }
}

#[test]
fn errno_of_a_text_cut_on_purpose() {
    for pointer in BOTH {
        for (dll, name, errno) in [
            (MSVCRT, "_snprintf_s", 34),
            (MSVCRT, "_snwprintf_s", 0),
            (MSVCR100, "_snwprintf_s", 0),
            (MSVCR100, "_snprintf_s", 0),
        ] {
            for most in [3, u64::MAX >> (64 - 8 * pointer)] {
                let mut call = Call::new(pointer, &[]);
                let buffer = call.mock.hashes(2, 4);
                let format = if name == "_snprintf_s" {
                    call.mock.string("abcde")
                } else {
                    call.mock.wide("abcde")
                };
                let got = call.int(dll, name, &[buffer, 4, most, format]);
                assert_eq!(
                    (got, call.mock.errno()),
                    (Ok(-1), errno),
                    "{dll} {name} {most}"
                );
            }
        }
    }
}

#[test]
fn errno_of_characters_without_a_byte() {
    for pointer in BOTH {
        for dll in [MSVCRT, MSVCR100, UCRT] {
            // `%C` leaves the character out and goes on, while `%ls` fails
            for (format, item, result) in
                [("<%5C>", Number(0x141), 2), ("<%ls>", Wide("a\u{141}"), -1)]
            {
                let mut call = Call::new(pointer, &[item]);
                let buffer = call.mock.hashes(1, 8);
                let format = call.mock.string(format);
                let got = if dll == UCRT {
                    call.common("__stdio_common_vsprintf", 0, buffer, &[8], format)
                } else {
                    let list = call.list();
                    call.int(dll, "vsprintf", &[buffer, format, list])
                };
                assert_eq!((got, call.mock.errno()), (Ok(result), 42), "{dll}");
            }
        }
        // The wide function of msvcrt.dll reports a cut of one character
        for (text, errno) in [("abcd", 34), ("abcde", 0), ("abcdefgh", 0)] {
            let mut call = Call::new(pointer, &[]);
            let buffer = call.mock.hashes(2, 16);
            let format = call.mock.wide(text);
            let got = call.int(MSVCRT, "_snwprintf_s", &[buffer, 16, 3, format]);
            assert_eq!((got, call.mock.errno()), (Ok(-1), errno), "{text}");
        }
    }
}

#[test]
fn a_wide_string_is_converted_past_the_end_of_the_buffer() {
    for pointer in BOTH {
        for dll in [MSVCRT, MSVCR100, UCRT] {
            // Format, argument, count, errno of msvcrt.dll, of msvcr and of the universal CRT
            for (format, item, most, errno) in [
                ("<%ls>", Wide("abcd\u{141}"), 2, [42, 42, 42]),
                ("<%9ls>", Wide("a\u{141}"), 2, [42, 42, 42]),
                // Text before the string stops the function when it doesn't fit
                ("xyz<%ls>", Wide("a\u{141}"), 1, [34, 0, 0]),
                // A character printed alone is left out, and the cut decides what stays in errno
                ("ab%Cdef", Number(0x141), 2, [34, 0, 42]),
            ] {
                let mut call = Call::new(pointer, &[item]);
                let buffer = call.mock.hashes(1, 16);
                let format = call.mock.string(format);
                let (got, expected) = if dll == UCRT {
                    let got =
                        call.common("__stdio_common_vsnprintf_s", 0, buffer, &[16, most], format);
                    (got, errno[2])
                } else {
                    let list = call.list();
                    let got = call.int(dll, "_vsnprintf_s", &[buffer, 16, most, format, list]);
                    (got, errno[usize::from(dll != MSVCRT)])
                };
                assert_eq!((got, call.mock.errno()), (Ok(-1), expected), "{dll} {most}");
                assert!(
                    call.mock.get(buffer, 1) != b"\0",
                    "{dll} cleared a text it only cut"
                );
            }
        }
    }
}
