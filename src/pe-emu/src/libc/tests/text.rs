//! Wide strings, the bounds checked functions, conversions from text and the heap. As in the parent module, the
//! expected values are those of the Windows DLL named in each call.

use super::*;

const MSVCR100: &str = "msvcr100.dll";

impl Mock {
    /// A string of 16 bit characters, with its NUL.
    pub(super) fn wide(&mut self, text: &str) -> u64 {
        let bytes: Vec<u8> = text
            .encode_utf16()
            .chain([0])
            .flat_map(u16::to_le_bytes)
            .collect();
        self.put(&bytes)
    }

    pub(super) fn wide_get(&self, at: u64, count: usize) -> Vec<u16> {
        self.get(at, 2 * count)
            .chunks(2)
            .map(|pair| u16::from_le_bytes([pair[0], pair[1]]))
            .collect()
    }

    /// The characters of `W` bytes at `at`, one `char` for each.
    pub(super) fn characters(&self, at: u64, width: usize, count: usize) -> String {
        let units = if width == 2 {
            self.wide_get(at, count)
        } else {
            self.get(at, count)
                .iter()
                .map(|&byte| byte.into())
                .collect()
        };
        units
            .into_iter()
            .map(|unit| char::from_u32(unit.into()).unwrap_or('?'))
            .collect()
    }

    /// Takes `errno` and clears it.
    pub(super) fn errno(&mut self) -> u32 {
        let code = u32::from_le_bytes(self.seed[4..8].try_into().unwrap());
        self.seed[4..8].fill(0);
        code
    }

    pub(super) fn double(&mut self, dll: &str, name: &str, ints: &[u64]) -> u64 {
        match self.run(dll, name, ints) {
            Ok(Value::F64(value)) => value.to_bits(),
            other => panic!("{name} returned {other:?}"),
        }
    }

    pub(super) fn refusal(&mut self, dll: &str, name: &str, ints: &[u64]) -> String {
        match self.run(dll, name, ints) {
            Err(Stop::Refused(why)) => why,
            other => panic!("{name} returned {other:?}"),
        }
    }

    /// A buffer of `count` characters of `#`.
    pub(super) fn hashes(&mut self, width: usize, count: usize) -> u64 {
        let mut unit = vec![b'#'];
        unit.resize(width, 0);
        self.put(&unit.repeat(count))
    }

    pub(super) fn text(&mut self, width: usize, text: &str) -> u64 {
        if width == 2 {
            self.wide(text)
        } else {
            self.string(text)
        }
    }
}

/// The narrow and the wide name of a function, with the width of its characters.
fn both(narrow: &str, wide: &str) -> [(String, usize); 2] {
    [(narrow.into(), 1), (wide.into(), 2)]
}

fn largest(pointer: usize) -> u64 {
    u64::MAX >> (64 - 8 * pointer)
}

#[test]
fn heap_blocks_move_and_keep_their_contents() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        let block = mock.value(UCRT, "malloc", &[4]);
        mock.write(block, b"abcd").unwrap();
        assert_eq!(mock.value(UCRT, "_msize", &[block]), 4);
        let grown = mock.value(UCRT, "realloc", &[block, 8]);
        assert_ne!(grown, block);
        assert_eq!(mock.get(grown, 8), b"abcd\xCD\xCD\xCD\xCD");
        let shrunk = mock.value(UCRT, "realloc", &[grown, 2]);
        assert_eq!(mock.value(UCRT, "_msize", &[shrunk]), 2);
        assert_eq!(mock.get(shrunk, 2), b"ab");
        assert_eq!(mock.get(shrunk + 2, 1), b"\0", "only what fits is copied");
        let fresh = mock.value(UCRT, "realloc", &[0, 3]);
        assert_eq!(mock.value(UCRT, "_msize", &[fresh]), 3);
        let allocations = mock.allocations.len();
        assert_eq!(mock.value(UCRT, "realloc", &[fresh, 0]), 0);
        assert_eq!(mock.allocations.len(), allocations);

        let zeroed = mock.value(UCRT, "_recalloc", &[shrunk, 3, 2]);
        assert_eq!(mock.get(zeroed, 6), b"ab\0\0\0\0");
        assert_eq!(mock.value(UCRT, "_msize", &[zeroed]), 6);
        assert_eq!(mock.value(UCRT, "_recalloc", &[zeroed, 0, 2]), 0);
        let half = 1u64 << (4 * pointer);
        for (name, args) in [
            ("calloc", vec![half, half]),
            ("_recalloc", vec![zeroed, half, half]),
        ] {
            assert_eq!(mock.value(UCRT, name, &args), 0);
            assert_eq!(mock.errno(), 12, "{name}");
        }

        // A NULL block of no bytes is a new block, and not a freed one
        for (name, args) in [
            ("malloc", vec![0]),
            ("calloc", vec![0, 5]),
            ("realloc", vec![0, 0]),
            ("_recalloc", vec![0, 0, 4]),
        ] {
            let block = mock.value(UCRT, name, &args);
            assert_ne!(block, 0, "{name}");
            assert_eq!(mock.value(UCRT, "_msize", &[block]), 1);
        }

        // What is in front of the block has to be the mark of this heap, whatever else is there
        let other = mock.put(&[0x5A; 32]) + 16;
        assert!(
            mock.refusal(UCRT, "_msize", &[other])
                .contains("did not come")
        );

        let foreign = mock.put(&[0; 32]) + 16;
        for name in ["realloc", "_msize"] {
            let why = mock.refusal(UCRT, name, &[foreign, 8]);
            assert!(why.starts_with(name), "{why}");
            assert!(why.contains("did not come from this heap"), "{why}");
        }

        for (name, width) in both("_strdup", "_wcsdup") {
            let text = mock.text(width, "copy");
            let copy = mock.value(UCRT, &name, &[text]);
            assert_ne!(copy, text);
            assert_eq!(mock.characters(copy, width, 5), "copy\0");
            assert_eq!(mock.value(UCRT, "_msize", &[copy]), 5 * width as u64);
            assert_eq!(mock.value(UCRT, &name, &[0]), 0);
        }
    }
}

#[test]
fn errno_is_the_second_dword_of_the_harness() {
    let mut mock = Mock::new(8);
    assert_eq!(mock.value(UCRT, "_errno", &[]), SEED + 4);
    mock.value(UCRT, "srand", &[7]);
    let text = mock.string("99999999999");
    mock.value(UCRT, "strtol", &[text, 0, 10]);
    assert_eq!(mock.seed[..8], [7, 0, 0, 0, 34, 0, 0, 0]);
}

#[test]
fn wide_and_narrow_string_functions() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        for (name, width) in both("strlen", "wcslen") {
            let text = mock.text(width, "four");
            assert_eq!(mock.value(UCRT, &name, &[text]), 4);
        }
        for (name, width) in both("strnlen", "wcsnlen") {
            let text = mock.text(width, "four");
            assert_eq!(mock.value(UCRT, &name, &[text, 9]), 4);
            assert_eq!(mock.value(UCRT, &name, &[text, 3]), 3);
            assert_eq!(mock.value(UCRT, &name, &[0, 0]), 0);
        }
        for (names, width) in [(["strcpy", "strcat"], 1), (["wcscpy", "wcscat"], 2)] {
            let to = mock.hashes(width, 12);
            let (one, two) = (mock.text(width, "ab"), mock.text(width, "cd"));
            assert_eq!(mock.value(UCRT, names[0], &[to, one]), to);
            assert_eq!(mock.value(UCRT, names[1], &[to, two]), to);
            assert_eq!(mock.characters(to, width, 6), "abcd\0#");
        }
        for (names, width) in [(["strncpy", "strncat"], 1), (["wcsncpy", "wcsncat"], 2)] {
            let to = mock.hashes(width, 12);
            let from = mock.text(width, "ab");
            mock.value(UCRT, names[0], &[to, from, 4]);
            assert_eq!(mock.characters(to, width, 5), "ab\0\0#");
            mock.value(UCRT, names[0], &[to, from, 1]);
            assert_eq!(mock.characters(to, width, 3), "ab\0");
            mock.value(UCRT, names[1], &[to, from, 1]);
            assert_eq!(mock.characters(to, width, 5), "aba\0#");
        }
        for (names, width) in [(["strchr", "strrchr"], 1), (["wcschr", "wcsrchr"], 2)] {
            let text = mock.text(width, "abab");
            let step = width as u64;
            assert_eq!(mock.value(UCRT, names[0], &[text, 0x62]), text + step);
            assert_eq!(mock.value(UCRT, names[1], &[text, 0x62]), text + 3 * step);
            assert_eq!(mock.value(UCRT, names[0], &[text, 0]), text + 4 * step);
            assert_eq!(mock.value(UCRT, names[0], &[text, 0x7A]), 0);
            assert_eq!(mock.value(UCRT, names[1], &[text, 0x7A]), 0);
        }
        // Only the wide functions look at the high byte of the character
        let narrow = mock.string("ab");
        assert_eq!(mock.value(UCRT, "strchr", &[narrow, 0x162]), narrow + 1);
        let wide = mock.wide("ab\u{162}");
        assert_eq!(mock.value(UCRT, "wcschr", &[wide, 0x162]), wide + 4);

        for (name, width) in both("strstr", "wcsstr") {
            let text = mock.text(width, "aaab");
            let step = width as u64;
            let sought = mock.text(width, "aab");
            assert_eq!(mock.value(UCRT, &name, &[text, sought]), text + step);
            let absent = mock.text(width, "ba");
            assert_eq!(mock.value(UCRT, &name, &[text, absent]), 0);
            let empty = mock.text(width, "");
            assert_eq!(mock.value(UCRT, &name, &[text, empty]), text);
        }

        for (names, width) in [
            (["strspn", "strcspn", "strpbrk"], 1),
            (["wcsspn", "wcscspn", "wcspbrk"], 2),
        ] {
            let text = mock.text(width, "aabcd");
            let set = mock.text(width, "ba");
            let other = mock.text(width, "dc");
            let none = mock.text(width, "xy");
            let step = width as u64;
            assert_eq!(mock.value(UCRT, names[0], &[text, set]), 3);
            assert_eq!(mock.value(UCRT, names[0], &[text, none]), 0);
            assert_eq!(mock.value(UCRT, names[1], &[text, other]), 3);
            assert_eq!(mock.value(UCRT, names[1], &[text, none]), 5);
            assert_eq!(mock.value(UCRT, names[2], &[text, other]), text + 3 * step);
            assert_eq!(mock.value(UCRT, names[2], &[text, none]), 0);
        }
    }
}

#[test]
fn comparisons_of_wide_strings() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        let mut compare = |name: &str, a: &str, b: &str| {
            let (a, b) = (mock.wide(a), mock.wide(b));
            mock.signed(UCRT, name, &[a, b, 9])
        };
        for (a, b, sign, difference, folded) in [
            ("a", "c", -1, -2, -2),
            ("\u{ffff}", "a", 1, 65438, 65438),
            ("a", "C", 1, 30, -2),
            ("\u{c9}", "\u{e9}", -1, -32, -32),
            ("abc", "ab", 1, 99, 99),
            ("\u{100}", "\u{1}", 1, 255, 255),
            ("ab", "AB", 1, 32, 0),
        ] {
            assert_eq!(compare("wcscmp", a, b), sign, "{a} {b}");
            assert_eq!(compare("wcsncmp", a, b), difference, "{a} {b}");
            assert_eq!(compare("_wcsicmp", a, b), folded, "{a} {b}");
            assert_eq!(compare("_wcsnicmp", a, b), folded, "{a} {b}");
        }
        let (a, b) = (mock.wide("abX"), mock.wide("abY"));
        assert_eq!(mock.signed(UCRT, "wcsncmp", &[a, b, 2]), 0);
        assert_eq!(mock.signed(UCRT, "_wcsnicmp", &[a, b, 3]), -1);
    }
}

#[test]
fn case_of_whole_strings() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        let text = mock.string("aZ@[`{");
        assert_eq!(mock.value(UCRT, "_strupr", &[text]), text);
        assert_eq!(mock.get(text, 7), b"AZ@[`{\0");
        mock.value(UCRT, "_strlwr", &[text]);
        assert_eq!(mock.get(text, 7), b"az@[`{\0");
        let text = mock.wide("aZ\u{e9}\u{141}");
        mock.value(UCRT, "_wcsupr", &[text]);
        assert_eq!(mock.characters(text, 2, 5), "AZ\u{e9}\u{141}\0");
        mock.value(UCRT, "_wcslwr", &[text]);
        assert_eq!(mock.characters(text, 2, 5), "az\u{e9}\u{141}\0");
        // Longer than a block
        let long = mock.string(&"q".repeat(5000));
        mock.value(UCRT, "_strupr", &[long]);
        assert_eq!(mock.get(long, 5001), [vec![b'Q'; 5000], vec![0]].concat());

        for (names, width) in [
            (["_strlwr_s", "_strupr_s"], 1),
            (["_wcslwr_s", "_wcsupr_s"], 2),
        ] {
            let text = mock.text(width, "Ab");
            assert_eq!(mock.signed(UCRT, names[0], &[text, 3]), 0);
            assert_eq!(mock.characters(text, width, 3), "ab\0");
            assert_eq!(mock.signed(UCRT, names[1], &[text, 9]), 0);
            assert_eq!(mock.characters(text, width, 3), "AB\0");
            assert_eq!(mock.signed(MSVCRT, names[0], &[text, 2]), 22);
            assert_eq!(mock.characters(text, width, 3), "\0B\0");
            assert_eq!(mock.errno(), 22);
            let why = mock.refusal(UCRT, names[1], &[0, 4]);
            assert!(why.starts_with(names[1]), "{why}");
        }
    }
}

#[test]
fn bounds_checked_copies() {
    for pointer in BOTH {
        for (name, width) in both("strcpy_s", "wcscpy_s") {
            let mut mock = Mock::new(pointer);
            let from = mock.text(width, "abc");
            let to = mock.hashes(width, 6);
            assert_eq!(mock.signed(UCRT, &name, &[to, 4, from]), 0);
            assert_eq!(mock.characters(to, width, 5), "abc\0#");

            let to = mock.hashes(width, 6);
            let why = mock.refusal(UCRT, &name, &[to, 3, from]);
            let bytes = 3 * width;
            assert_eq!(
                why,
                format!("{name}, the {bytes} bytes at {to:#x} are too few for the text")
            );
            assert_eq!(mock.characters(to, width, 4), "\0bc#");
            let to = mock.hashes(width, 6);
            assert_eq!(mock.signed(MSVCRT, &name, &[to, 3, from]), 34);
            assert_eq!(mock.errno(), 34);
            assert_eq!(mock.characters(to, width, 4), "\0bc#");

            let to = mock.hashes(width, 2);
            assert_eq!(mock.signed(MSVCRT, &name, &[to, 2, 0]), 22);
            assert_eq!(mock.characters(to, width, 2), "\0#");
            for args in [[0, 4, from], [to, 0, from]] {
                assert_eq!(mock.signed(MSVCRT, &name, &args), 22);
                assert!(mock.refusal(MSVCR, &name, &args).starts_with(&name));
            }
        }

        for (name, width) in both("strcat_s", "wcscat_s") {
            let mut mock = Mock::new(pointer);
            let from = mock.text(width, "cd");
            let to = mock.text(width, "ab");
            mock.put(&[b'#'; 16]);
            assert_eq!(mock.signed(UCRT, &name, &[to, 5, from]), 0);
            assert_eq!(mock.characters(to, width, 5), "abcd\0");

            let to = mock.text(width, "ab");
            mock.put(&[b'#'; 16]);
            assert_eq!(mock.signed(MSVCRT, &name, &[to, 4, from]), 34);
            assert_eq!(mock.characters(to, width, 4), "\0bcd");
            // No NUL within the size of the destination
            let to = mock.text(width, "ab");
            assert_eq!(mock.signed(MSVCRT, &name, &[to, 2, from]), 22);
            assert_eq!(mock.characters(to, width, 3), "\0b\0");
            assert_eq!(mock.signed(MSVCRT, &name, &[to, 4, 0]), 22);
        }

        for (name, width) in both("strncpy_s", "wcsncpy_s") {
            let mut mock = Mock::new(pointer);
            let from = mock.text(width, "abcd");
            let to = mock.hashes(width, 8);
            assert_eq!(mock.signed(UCRT, &name, &[to, 3, from, 2]), 0);
            assert_eq!(mock.characters(to, width, 4), "ab\0#");
            let to = mock.hashes(width, 8);
            let all = largest(pointer);
            assert_eq!(mock.signed(UCRT, &name, &[to, 3, from, all]), 80);
            assert_eq!(mock.characters(to, width, 4), "ab\0#");
            assert_eq!(mock.errno(), 0);
            assert_eq!(mock.signed(UCRT, &name, &[to, 8, from, all]), 0);
            assert_eq!(mock.characters(to, width, 5), "abcd\0");
            assert_eq!(mock.signed(MSVCRT, &name, &[to, 3, from, 3]), 34);
            assert_eq!(mock.characters(to, width, 4), "\0bcd");
            let to = mock.hashes(width, 8);
            assert_eq!(mock.signed(UCRT, &name, &[to, 3, 0, 0]), 0);
            assert_eq!(mock.characters(to, width, 2), "\0#");
            assert_eq!(mock.signed(UCRT, &name, &[0, 0, 0, 0]), 0);
            assert_eq!(mock.signed(MSVCRT, &name, &[to, 3, 0, 2]), 22);
            assert_eq!(mock.signed(MSVCRT, &name, &[0, 0, from, 2]), 22);
        }

        for (name, width) in both("strncat_s", "wcsncat_s") {
            let mut mock = Mock::new(pointer);
            let from = mock.text(width, "cde");
            let to = mock.text(width, "ab");
            mock.put(&[b'#'; 16]);
            assert_eq!(mock.signed(UCRT, &name, &[to, 5, from, 2]), 0);
            assert_eq!(mock.characters(to, width, 5), "abcd\0");
            let to = mock.text(width, "ab");
            mock.put(&[b'#'; 16]);
            let all = largest(pointer);
            assert_eq!(mock.signed(UCRT, &name, &[to, 5, from, all]), 80);
            assert_eq!(mock.characters(to, width, 5), "abcd\0");
            let to = mock.text(width, "ab");
            mock.put(&[b'#'; 16]);
            assert_eq!(mock.signed(MSVCRT, &name, &[to, 4, from, 3]), 34);
            assert_eq!(mock.characters(to, width, 4), "\0bcd");
            let to = mock.text(width, "ab");
            assert_eq!(mock.signed(UCRT, &name, &[to, 3, 0, 0]), 0);
            assert_eq!(mock.signed(UCRT, &name, &[0, 0, 0, 0]), 0);
            assert_eq!(mock.characters(to, width, 3), "ab\0");
            assert_eq!(mock.signed(MSVCRT, &name, &[to, 3, 0, 1]), 22);
            assert_eq!(mock.characters(to, width, 3), "\0b\0");
            assert_eq!(mock.signed(MSVCRT, &name, &[to, 0, from, 1]), 22);
        }

        let mut mock = Mock::new(pointer);
        let from = mock.string("abcd");
        for (name, left) in [("memcpy_s", "\0\0\0##"), ("memmove_s", "#####")] {
            let to = mock.hashes(1, 5);
            assert_eq!(mock.signed(UCRT, name, &[to, 4, from, 4]), 0);
            assert_eq!(mock.get(to, 5), b"abcd#");
            assert_eq!(mock.signed(UCRT, name, &[0, 0, 0, 0]), 0);
            let to = mock.hashes(1, 5);
            let why = mock.refusal(UCRT, name, &[to, 3, from, 4]);
            assert!(why.starts_with(name) && why.contains("too few"), "{why}");
            assert_eq!(mock.characters(to, 1, 5), left);
            let to = mock.hashes(1, 5);
            assert_eq!(mock.signed(MSVCRT, name, &[to, 3, 0, 2]), 22);
            assert_eq!(mock.characters(to, 1, 5), left);
            assert_eq!(mock.signed(MSVCRT, name, &[0, 3, from, 2]), 22);
            assert_eq!(mock.signed(MSVCRT, name, &[to, 3, from, 4]), 34);
        }
    }
}

#[test]
fn integers_to_text() {
    for pointer in BOTH {
        for (names, width) in [
            (["_itoa", "_itoa_s", "_ultoa"], 1),
            (["_itow", "_itow_s", "_ultow"], 2),
        ] {
            let mut mock = Mock::new(pointer);
            let minus = |value: i32| value as u32 as u64;
            for (name, value, radix, expected) in [
                (names[0], minus(-1234), 10, "-1234\0"),
                (names[0], minus(-255), 16, "ffffff01\0"),
                (names[0], 0, 2, "0\0"),
                (names[0], minus(i32::MIN), 10, "-2147483648\0"),
                (names[0], 35, 36, "z\0"),
                (names[2], minus(-1), 10, "4294967295\0"),
            ] {
                let buffer = mock.hashes(width, 40);
                assert_eq!(mock.value(UCRT, name, &[value, buffer, radix]), buffer);
                let text = mock.characters(buffer, width, expected.len() + 1);
                assert_eq!(text, format!("{expected}#"), "{name} {value} {radix}");
            }

            // The digits go in from the last one, and the first character is cleared when they don't fit
            for (value, radix, size, left) in [
                (minus(-1234), 10, 1, "\0####"),
                (minus(-1234), 10, 2, "\0####"),
                (minus(-1234), 10, 3, "\x0043##"),
                (minus(-1234), 10, 5, "\x004321"),
                (1234, 10, 1, "\0####"),
                (1234, 10, 2, "\x003###"),
                (1234, 10, 4, "\x00321#"),
                (255, 16, 2, "\0f###"),
            ] {
                let buffer = mock.hashes(width, 8);
                let result = mock.signed(MSVCRT, names[1], &[value, buffer, size, radix]);
                assert_eq!(result, 34);
                assert_eq!(mock.characters(buffer, width, 5), left, "{value} {size}");
            }
            let buffer = mock.hashes(width, 8);
            assert_eq!(mock.signed(UCRT, names[1], &[minus(-12), buffer, 4, 10]), 0);
            assert_eq!(mock.characters(buffer, width, 5), "-12\0#");
            assert_eq!(mock.signed(MSVCRT, names[1], &[1, buffer, 4, 37]), 22);
            assert_eq!(mock.characters(buffer, width, 2), "\x001");
            assert_eq!(mock.signed(MSVCRT, names[1], &[1, 0, 4, 10]), 22);
            assert_eq!(mock.value(MSVCRT, names[0], &[1, buffer, 1]), buffer);
            assert_eq!(mock.errno(), 22);
            assert!(!mock.refusal(UCRT, names[0], &[1, buffer, 1]).is_empty());
            assert!(!mock.refusal(UCRT, names[1], &[1, buffer, 1, 10]).is_empty());
        }
    }
}

#[test]
fn classes_of_wide_characters() {
    let mut mock = Mock::new(8);
    let mut class = |dll: &str, name: &str, unit: u64| mock.signed(dll, name, &[unit]);
    for dll in [UCRT, MSVCRT, MSVCR, MSVCR100] {
        assert_eq!(class(dll, "iswspace", 0x20), 8);
        assert_eq!(class(dll, "iswspace", 0xA0), 8);
        assert_eq!(class(dll, "iswspace", 0x3000), 8);
        assert_eq!(class(dll, "iswspace", 0x200B), 0);
        assert_eq!(
            class(dll, "iswspace", 0x85),
            if dll == UCRT { 8 } else { 0 }
        );
        let superscript = if dll == MSVCR { 0 } else { 4 };
        assert_eq!(class(dll, "iswdigit", 0xB2), superscript, "{dll}");
        assert_eq!(class(dll, "iswalnum", 0xB9), superscript, "{dll}");
        for (unit, digit) in [(0x30, 4), (0x39, 4), (0x3A, 0), (0x07C0, 4), (0xFF19, 4)] {
            assert_eq!(class(dll, "iswdigit", unit), digit, "{unit:x}");
        }
        assert_eq!(class(dll, "iswalpha", 0x41), 257);
        assert_eq!(class(dll, "iswalpha", 0x7A), 258);
        assert_eq!(class(dll, "iswalpha", 0xC0), 257);
        assert_eq!(class(dll, "iswalpha", 0xD7), 0);
        assert_eq!(class(dll, "iswalpha", 0xDF), 258);
        assert_eq!(class(dll, "iswalpha", 0xF7), 0);
        assert_eq!(
            class(dll, "iswalpha", 0xAA),
            if dll == UCRT { 258 } else { 0 }
        );
        assert_eq!(class(dll, "iswalpha", 0xFFFF), 0);
        assert_eq!(class(dll, "iswalnum", 0x37), 4);
        assert_eq!(class(dll, "iswalnum", 0x61), 258);
        assert_eq!(class(dll, "iswupper", 0x41), 1);
        assert_eq!(class(dll, "iswupper", 0x61), 0);
        assert_eq!(class(dll, "iswlower", 0x61), 2);
        assert_eq!(class(dll, "iswlower", 0x41), 0);
        assert_eq!(class(dll, "towlower", 0x41), 0x61);
        assert_eq!(class(dll, "towlower", 0xC0), 0xC0);
        assert_eq!(class(dll, "towupper", 0x7A), 0x5A);
        assert_eq!(class(dll, "towlower", 0x5A), 0x7A);
        assert_eq!(class(dll, "towupper", 0x61), 0x41);
        assert_eq!(class(dll, "towupper", 0xE9), 0xE9);
        assert_eq!(class(dll, "towlower", u64::MAX), 0xFFFF);
    }
    for name in ["iswalpha", "iswalnum", "iswupper", "iswlower"] {
        assert!(mock.refusal(UCRT, name, &[0x100]).contains("U+0100"));
        assert!(mock.refusal(UCRT, name, &[0xFFFE]).contains("U+FFFE"));
    }
}

#[test]
fn integers_read_from_text() {
    // Result, characters read and errno
    let cases: &[(&str, u64, i32, u64, u32)] = &[
        (" -12x", 10, -12, 4, 0),
        ("0x1f", 0, 31, 4, 0),
        ("0X10", 16, 16, 4, 0),
        ("0x", 0, 0, 0, 0),
        ("0xg", 16, 0, 0, 0),
        ("010", 0, 8, 3, 0),
        ("09", 0, 0, 1, 0),
        ("0", 0, 0, 1, 0),
        ("0x10", 10, 0, 1, 0),
        ("", 10, 0, 0, 0),
        ("-", 10, 0, 0, 0),
        ("+5", 10, 5, 2, 0),
        ("z", 36, 35, 1, 0),
        ("0b1", 0, 0, 1, 0),
        ("\t\n 7 8", 10, 7, 4, 0),
        ("2147483647", 10, i32::MAX, 10, 0),
        ("2147483648", 10, i32::MAX, 10, 34),
        ("-2147483648", 10, i32::MIN, 11, 0),
        ("-2147483649", 10, i32::MIN, 11, 34),
        ("99999999999999999999", 10, i32::MAX, 20, 34),
    ];
    for pointer in BOTH {
        for (name, width) in both("strtol", "wcstol") {
            let mut mock = Mock::new(pointer);
            let slot = mock.put(&[0; 8]);
            for &(text, base, value, end, errno) in cases {
                let at = mock.text(width, text);
                assert_eq!(mock.signed(UCRT, &name, &[at, slot, base]), value, "{text}");
                let read = u64::from_le_bytes(mock.get(slot, 8).try_into().unwrap());
                assert_eq!(read, at + end * width as u64, "{name} {text}");
                assert_eq!(mock.errno(), errno, "{name} {text}");
            }
            let at = mock.text(width, "12");
            assert_eq!(mock.signed(UCRT, &name, &[at, 0, 10]), 12);
            for base in [1, 37, u64::from(u32::MAX)] {
                mock.write(slot, &[0xEE; 8]).unwrap();
                assert_eq!(mock.signed(MSVCRT, &name, &[at, slot, base]), 0);
                assert_eq!(mock.get(slot, pointer), &at.to_le_bytes()[..pointer]);
                assert_eq!(mock.errno(), 22);
                assert!(!mock.refusal(UCRT, &name, &[at, slot, base]).is_empty());
            }
            assert_eq!(mock.signed(MSVCRT, &name, &[0, 0, 10]), 0);
        }

        // For the unsigned ones, the text, what msvcrt.dll and the universal CRT give, and errno
        for (name, width) in both("strtoul", "wcstoul") {
            let mut mock = Mock::new(pointer);
            for (text, old, new, errno) in [
                ("-1", u32::MAX, u32::MAX, 0),
                ("2147483648", 1 << 31, 1 << 31, 0),
                ("-2147483649", 0x7FFF_FFFF, 0x7FFF_FFFF, 0),
                ("4294967295", u32::MAX, u32::MAX, 0),
                ("4294967296", u32::MAX, u32::MAX, 34),
                ("-4294967295", 1, 1, 0),
                ("-4294967296", 1, u32::MAX, 34),
            ] {
                let at = mock.text(width, text);
                for (dll, value) in [(MSVCRT, old), (MSVCR, old), (UCRT, new)] {
                    assert_eq!(
                        mock.signed(dll, &name, &[at, 0, 10]) as u32,
                        value,
                        "{text}"
                    );
                    assert_eq!(mock.errno(), errno, "{text}");
                }
            }
        }
    }
}

#[test]
fn integers_read_from_wide_text() {
    let mut mock = Mock::new(8);
    // The text, its value for msvcrt.dll and for the universal CRT
    for (text, old, new) in [
        ("\u{ff10}x1f", 31, 31),
        ("0\u{ff58}1f", 0, 0),
        ("\u{ff11}\u{ff12}", 12, 12),
        ("\u{661}", 1, 1),
        ("1\u{662}", 12, 12),
        ("1\u{ff21}", 1, 1),
        ("\u{3000}12", 12, 12),
        ("\u{a0}12", 12, 12),
        ("\u{85}12", 0, 12),
        ("1\u{b2}", 1, 1),
    ] {
        let at = mock.wide(text);
        for (dll, value) in [(MSVCRT, old), (UCRT, new)] {
            assert_eq!(
                mock.signed(dll, "wcstol", &[at, 0, 0]),
                value,
                "{dll} {text}"
            );
            // Only `wcstol` with base 0 reads the hexadecimal prefix
            if !text.contains('x') {
                assert_eq!(mock.signed(dll, "_wtoi", &[at]), value, "{dll} {text}");
                assert_eq!(mock.signed(dll, "_wtol", &[at]), value, "{dll} {text}");
            }
        }
    }
    let at = mock.wide("2147483648");
    assert_eq!(mock.signed(MSVCRT, "_wtoi", &[at]), i32::MIN);
    assert_eq!(mock.errno(), 0);
    assert_eq!(mock.signed(UCRT, "_wtoi", &[at]), i32::MAX);
    assert_eq!(mock.errno(), 34);
    let at = mock.string("-2147483648");
    assert_eq!(mock.signed(UCRT, "atol", &[at]), i32::MIN);
    assert_eq!(mock.errno(), 0);
    // A byte above 127 is not a space in narrow text
    let at = mock.put(b"\xa012\0");
    assert_eq!(mock.signed(UCRT, "atoi", &[at]), 0);
}

#[test]
fn doubles_read_from_text() {
    // Bits, and characters read
    let old: &[(&str, u64, u64)] = &[
        ("  1.5x", 0x3FF8_0000_0000_0000, 5),
        ("", 0, 0),
        ("-", 0, 0),
        (".", 0, 0),
        ("-.e1", 0, 0),
        ("1.", 0x3FF0_0000_0000_0000, 2),
        (".5", 0x3FE0_0000_0000_0000, 2),
        ("1e", 0x3FF0_0000_0000_0000, 1),
        ("1e+", 0x3FF0_0000_0000_0000, 1),
        ("1d2", 0x4059_0000_0000_0000, 3),
        ("0x1p4", 0, 1),
        ("inf", 0, 0),
        ("nan(ind)", 0, 0),
        ("0e999", 0, 5),
        ("-0", 0x8000_0000_0000_0000, 2),
    ];
    let new: &[(&str, u64, u64)] = &[
        ("1d2", 0x3FF0_0000_0000_0000, 1),
        ("1e", 0x3FF0_0000_0000_0000, 1),
        ("00x1", 0, 2),
        ("0x1p4", 0x4030_0000_0000_0000, 5),
        ("0x", 0, 1),
        ("0xg", 0, 1),
        ("0x.p1", 0, 1),
        ("0x1p", 0x3FF0_0000_0000_0000, 3),
        ("0x1p+", 0x3FF0_0000_0000_0000, 3),
        ("-0x", 0x8000_0000_0000_0000, 2),
        ("inf", 0x7FF0_0000_0000_0000, 3),
        ("-Infinity9", 0xFFF0_0000_0000_0000, 9),
        ("infinit", 0x7FF0_0000_0000_0000, 3),
        ("in", 0, 0),
        ("-in", 0, 0),
        ("nan", 0x7FFF_FFFF_FFFF_FFFF, 3),
        ("-nan", 0xFFFF_FFFF_FFFF_FFFF, 4),
        ("nanx", 0x7FFF_FFFF_FFFF_FFFF, 3),
        ("nan(", 0x7FFF_FFFF_FFFF_FFFF, 3),
        ("nan()", 0x7FFF_FFFF_FFFF_FFFF, 5),
        ("nan(a_1)x", 0x7FFF_FFFF_FFFF_FFFF, 8),
        ("nan(a b)", 0x7FFF_FFFF_FFFF_FFFF, 3),
        ("nan(ind", 0x7FFF_FFFF_FFFF_FFFF, 3),
        ("nan(IND)", 0xFFF8_0000_0000_0000, 8),
        ("nan(snan)", 0x7FF0_0000_0000_0001, 9),
        ("nan(snanx)", 0x7FFF_FFFF_FFFF_FFFF, 10),
        ("nan(indx)", 0x7FFF_FFFF_FFFF_FFFF, 9),
        ("n", 0, 0),
    ];
    for pointer in BOTH {
        for (name, width) in both("strtod", "wcstod") {
            let mut mock = Mock::new(pointer);
            let slot = mock.put(&[0; 8]);
            for (dll, cases) in [(MSVCRT, old), (MSVCR, old), (UCRT, new)] {
                for &(text, bits, end) in cases {
                    let at = mock.text(width, text);
                    assert_eq!(mock.double(dll, &name, &[at, slot]), bits, "{dll} {text}");
                    let read = u64::from_le_bytes(mock.get(slot, 8).try_into().unwrap());
                    assert_eq!(read, at + end * width as u64, "{dll} {name} {text}");
                    assert_eq!(mock.errno(), 0, "{dll} {text}");
                }
            }
            for (text, errno) in [
                ("1e400", 34),
                ("-1e400", 34),
                ("1e-400", 34),
                ("5e-324", 0),
                ("0e999", 0),
            ] {
                let at = mock.text(width, text);
                for dll in [MSVCRT, UCRT] {
                    mock.double(dll, &name, &[at, 0]);
                    assert_eq!(mock.errno(), errno, "{dll} {text}");
                }
            }
            for text in ["0x1p99999", "0x1p-99999"] {
                let at = mock.text(width, text);
                mock.double(UCRT, &name, &[at, 0]);
                assert_eq!(mock.errno(), 34, "{text}");
            }
        }
    }
    let mut mock = Mock::new(8);
    // Digits of other scripts count only for the universal CRT, and its spaces for all of them
    let at = mock.wide("\u{3000}\u{661}\u{662}");
    assert_eq!(mock.double(UCRT, "wcstod", &[at, 0]), 12.0f64.to_bits());
    assert_eq!(mock.double(UCRT, "_wtof", &[at]), 12.0f64.to_bits());
    assert_eq!(mock.double(MSVCRT, "wcstod", &[at, 0]), 0);
    assert_eq!(mock.double(MSVCRT, "_wtof", &[at]), 0);
    let at = mock.wide("\u{85}2");
    assert_eq!(mock.double(MSVCRT, "_wtof", &[at]), 0);
    assert_eq!(mock.double(UCRT, "_wtof", &[at]), 2.0f64.to_bits());
}

#[test]
fn mathematics_added_for_floats() {
    let mut mock = Mock::new(8);
    mock.floats = vec![2.0, 3.0];
    let single = |mock: &mut Mock, name: &str| match mock.run(UCRT, name, &[]) {
        Ok(Value::F32(value)) => value,
        other => panic!("{name} returned {other:?}"),
    };
    assert_eq!(single(&mut mock, "powf"), 8.0);
    assert_eq!(single(&mut mock, "fmodf"), 2.0);
    assert!((single(&mut mock, "atan2f") - (2.0f32 / 3.0).atan()).abs() < 1e-6);
    mock.floats = vec![1000.0];
    assert_eq!(mock.double(UCRT, "log10", &[]), 3.0f64.to_bits());
    assert_eq!(single(&mut mock, "log10f"), 3.0);
    mock.floats = vec![-2.5];
    assert_eq!(mock.double(UCRT, "round", &[]), (-3.0f64).to_bits());
    assert_eq!(single(&mut mock, "roundf"), -3.0);

    // Only `powf` of the older runtimes lets a NaN survive an exponent of zero
    mock.floats = vec![f64::NAN, -0.0];
    for (dll, nan) in [(MSVCRT, true), (MSVCR, true), (UCRT, false)] {
        match mock.run(dll, "powf", &[]) {
            Ok(Value::F32(value)) => assert_eq!(value.is_nan(), nan, "{dll}"),
            other => panic!("powf returned {other:?}"),
        }
        assert_eq!(mock.double(dll, "pow", &[]), 1.0f64.to_bits(), "{dll}");
    }
}

#[test]
fn quirks_of_single_runtimes() {
    let mut mock = Mock::new(8);
    // msvcrt.dll clears the first character even with a size of 0
    let text = mock.string("Ab");
    assert_eq!(mock.signed(MSVCRT, "_strlwr_s", &[text, 0]), 22);
    assert_eq!(mock.get(text, 3), b"\0b\0");
    // and finds a buffer of one character too small before it looks at the radix
    let buffer = mock.hashes(1, 4);
    assert_eq!(mock.signed(MSVCRT, "_itoa_s", &[5, buffer, 1, 99]), 34);
    assert_eq!(mock.signed(MSVCRT, "_itoa_s", &[5, buffer, 2, 99]), 22);
    assert!(
        mock.refusal(UCRT, "_itoa_s", &[5, buffer, 1, 99])
            .contains("radix")
    );

    // The older strtod loses the sign of an underflow, and atof keeps it
    for (name, width) in both("strtod", "wcstod") {
        let at = mock.text(width, "-1e-400");
        for dll in [MSVCRT, MSVCR] {
            assert_eq!(mock.double(dll, &name, &[at, 0]), 0, "{dll}");
        }
        assert_eq!(mock.double(UCRT, &name, &[at, 0]), 1 << 63);
    }
    let at = mock.string("-1e-400");
    assert_eq!(mock.double(MSVCRT, "atof", &[at]), 1 << 63);
    let at = mock.string("-0.0e-999");
    assert_eq!(mock.double(MSVCRT, "strtod", &[at, 0]), 1 << 63);

    // Only the ASCII zero starts a hexadecimal double
    let at = mock.wide("\u{ff10}x1");
    let slot = mock.put(&[0; 8]);
    assert_eq!(mock.double(UCRT, "wcstod", &[at, slot]), 0);
    assert_eq!(mock.get(slot, 8), (at + 2).to_le_bytes());
}

#[test]
fn the_ends_of_the_alphabet_and_of_a_bounded_comparison() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        for (names, width) in [(["_stricmp", "strncmp"], 1), (["_wcsicmp", "wcsncmp"], 2)] {
            let [fold, bounded] = names;
            let (upper, lower) = (mock.text(width, "AZ"), mock.text(width, "az"));
            assert_eq!(mock.signed(MSVCRT, fold, &[upper, lower]), 0);
            // `strncmp` of the 64 bit `msvcrt.dll` gives the sign, and the others the difference
            let (a, c) = (mock.text(width, "a"), mock.text(width, "c"));
            let expected = if width == 1 && pointer == 8 { -1 } else { -2 };
            assert_eq!(mock.signed(MSVCRT, bounded, &[a, c, 1]), expected);
        }
    }
}

#[test]
fn the_largest_size_leaves_no_room_for_a_second_nul() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        let buffer = mock.hashes(1, 8);
        let format = mock.string("ab");
        let all = u64::MAX >> (64 - 8 * pointer);
        assert_eq!(mock.signed(MSVCRT, "sprintf_s", &[buffer, all, format]), 2);
        assert_eq!(mock.get(buffer, 4), b"ab\0#");
    }
}

#[test]
fn the_universal_crt_can_round_as_the_program_does() {
    // Without the option, and with it when the program rounds to the nearest, down, up and toward zero
    let cases: [(&str, f64, [&str; 5]); 24] = [
        ("%.1f", 0.25, ["0.3", "0.2", "0.2", "0.3", "0.2"]),
        ("%.1f", -0.25, ["-0.3", "-0.2", "-0.3", "-0.2", "-0.2"]),
        ("%.0f", 2.5, ["3", "2", "2", "3", "2"]),
        ("%.0f", 3.5, ["4", "4", "3", "4", "3"]),
        ("%.0f", 0.1, ["0", "0", "0", "1", "0"]),
        ("%.0f", -0.1, ["-0", "-0", "-1", "-0", "-0"]),
        // The first digit is further than the last place, and it stays out in every mode
        ("%.1f", 0.001, ["0.0", "0.0", "0.0", "0.0", "0.0"]),
        ("%.1f", -0.04, ["-0.0", "-0.0", "-0.1", "-0.0", "-0.0"]),
        ("%.2f", 1.0, ["1.00", "1.00", "1.00", "1.00", "1.00"]),
        ("%.0f", 0.0, ["0", "0", "0", "0", "0"]),
        (
            "%.3e",
            1.00049,
            [
                "1.000e+00",
                "1.000e+00",
                "1.000e+00",
                "1.001e+00",
                "1.000e+00",
            ],
        ),
        (
            "%.3e",
            -9.9996,
            [
                "-1.000e+01",
                "-1.000e+01",
                "-1.000e+01",
                "-9.999e+00",
                "-9.999e+00",
            ],
        ),
        (
            "%.4g",
            36325.0,
            [
                "3.633e+04",
                "3.632e+04",
                "3.632e+04",
                "3.633e+04",
                "3.632e+04",
            ],
        ),
        (
            "%.3g",
            9999.0,
            ["1e+04", "1e+04", "9.99e+03", "1e+04", "9.99e+03"],
        ),
        (
            "%.3g",
            -9999.0,
            ["-1e+04", "-1e+04", "-1e+04", "-9.99e+03", "-9.99e+03"],
        ),
        (
            "%.18f",
            0.1,
            [
                "0.100000000000000006",
                "0.100000000000000006",
                "0.100000000000000005",
                "0.100000000000000006",
                "0.100000000000000005",
            ],
        ),
        (
            "%.1a",
            1.96875,
            ["0x2.0p+0", "0x2.0p+0", "0x1.fp+0", "0x2.0p+0", "0x1.fp+0"],
        ),
        (
            "%.1a",
            -1.96875,
            [
                "-0x2.0p+0",
                "-0x2.0p+0",
                "-0x2.0p+0",
                "-0x1.fp+0",
                "-0x1.fp+0",
            ],
        ),
        // Only the next digit counts in hexadecimal, and here it is a zero
        (
            "%.0a",
            1.03125,
            ["0x1p+0", "0x1p+0", "0x1p+0", "0x1p+0", "0x1p+0"],
        ),
        (
            "%.0a",
            1.0625,
            ["0x1p+0", "0x1p+0", "0x1p+0", "0x2p+0", "0x1p+0"],
        ),
        // In decimal every digit counts, even after a zero
        ("%.1f", 1.0078125, ["1.0", "1.0", "1.0", "1.1", "1.0"]),
        (
            "%.0a",
            1.75,
            ["0x2p+0", "0x2p+0", "0x1p+0", "0x2p+0", "0x1p+0"],
        ),
        (
            "%.2a",
            1.0,
            [
                "0x1.00p+0",
                "0x1.00p+0",
                "0x1.00p+0",
                "0x1.00p+0",
                "0x1.00p+0",
            ],
        ),
        (
            "%.0a",
            -1.5,
            ["-0x2p+0", "-0x2p+0", "-0x2p+0", "-0x1p+0", "-0x1p+0"],
        ),
    ];
    for pointer in BOTH {
        let print = |options, mode, format: &str, value| {
            let mut mock = Mock::new(pointer);
            mock.rounding = mode;
            let buffer = mock.put(&[b'#'; 64]);
            let format = mock.string(format);
            let args = slots(&mut mock, &[F(value)]);
            let length = common(&mut mock, options, buffer, 64, format, &args).unwrap();
            String::from_utf8(mock.get(buffer, length as usize).to_vec()).unwrap()
        };
        for (format, value, [without, with @ ..]) in cases {
            for (mode, expected) in (0..).zip(with) {
                assert_eq!(print(2, mode, format, value), without, "{format} {value}");
                let text = print(2 | 32, mode, format, value);
                assert_eq!(text, expected, "{format} {value} {mode}");
            }
        }
    }
}

#[test]
fn the_older_runtimes_round_in_one_way() {
    for mode in 0..4 {
        for dll in [MSVCRT, MSVCR] {
            let mut mock = Mock::new(8);
            mock.rounding = mode;
            let buffer = mock.put(&[b'#'; 64]);
            let format = mock.string("%.0f %.1e");
            let mut ints = vec![buffer, format];
            ints.extend(slots(&mut mock, &[F(2.5), F(0.12)]));
            assert_eq!(mock.signed(dll, "sprintf", &ints), 10, "{dll} {mode}");
            assert_eq!(mock.get(buffer, 11), b"3 1.2e-001\0", "{dll} {mode}");
        }
    }
}
