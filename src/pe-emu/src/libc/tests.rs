//! The built-in functions on a guest that is only a few blocks of memory, for x86 and x64. Expected texts and values
//! are those of the Windows DLL named in each call.

use super::{Guest, Returns, Stop, Value, find};

mod math;
mod named;
mod overlap;
mod state;
mod text;
mod tokens;
mod wide_print;
mod win32;

const BASE: u64 = 0x0100_0000;
const TEB: u64 = 0x0180_0000;
const SEED: u64 = 0x0200_0000;
const STACK: u64 = 0x0300_0000;
/// Memory from here on reads as `filler` without end and takes no writes.
const ENDLESS: u64 = 0x4000_0000;

const BOTH: [usize; 2] = [4, 8];
const UCRT: &str = "ucrtbase.dll";
const MSVCRT: &str = "msvcrt.dll";
const MSVCR: &str = "msvcr120.dll";

struct Mock {
    pointer: usize,
    /// Whole pages, as a real guest maps them.
    memory: Vec<u8>,
    /// How much of `memory` holds what `put` was given.
    used: usize,
    stack: Vec<u8>,
    seed: [u8; 0x100],
    slots: Result<(), Stop>,
    teb: Vec<u8>,
    ints: Vec<u64>,
    floats: Vec<f64>,
    filler: u8,
    reads: usize,
    writes: usize,
    written: u64,
    allocations: Vec<u64>,
    /// The memory that `unlock` was asked for.
    unlocked: Vec<(u64, u64)>,
    /// The arguments of every call to a function of the program.
    calls: Vec<(u64, u64)>,
    comparisons: u64,
    /// The state of the comparator that answers at random.
    random: u32,
    options: u64,
    rounding: u8,
}

impl Mock {
    fn new(pointer: usize) -> Mock {
        Mock {
            pointer,
            memory: Vec::new(),
            used: 0,
            stack: Vec::new(),
            seed: [0; 0x100],
            slots: Ok(()),
            teb: vec![0; 0x2000],
            ints: Vec::new(),
            floats: Vec::new(),
            filler: b'a',
            reads: 0,
            writes: 0,
            written: 0,
            allocations: Vec::new(),
            unlocked: Vec::new(),
            calls: Vec::new(),
            comparisons: 0,
            random: 1,
            options: super::PRINT_OPTIONS,
            rounding: 0,
        }
    }

    /// Puts bytes after the ones before them. Only the zeros up to the end of the page follow the last ones.
    fn put(&mut self, bytes: &[u8]) -> u64 {
        let start = self.used;
        self.used += bytes.len();
        self.memory.resize(self.used.next_multiple_of(4096), 0);
        self.memory[start..self.used].copy_from_slice(bytes);
        BASE + start as u64
    }

    fn string(&mut self, text: &str) -> u64 {
        let at = self.put(text.as_bytes());
        self.put(&[0]);
        at
    }

    fn get(&self, at: u64, length: usize) -> &[u8] {
        &self.memory[(at - BASE) as usize..][..length]
    }

    fn span(&mut self, at: u64, length: usize) -> Option<&mut [u8]> {
        let (base, region): (u64, &mut [u8]) = match at {
            STACK.. => (STACK, &mut self.stack),
            SEED.. => (SEED, &mut self.seed),
            TEB.. => (TEB, &mut self.teb),
            _ => (BASE, &mut self.memory),
        };
        let start = usize::try_from(at.checked_sub(base)?).ok()?;
        region.get_mut(start..start.checked_add(length)?)
    }

    fn run(&mut self, dll: &str, name: &str, ints: &[u64]) -> Result<Value, Stop> {
        self.ints = ints.to_vec();
        find(dll, name).expect("a built-in function").run(self)
    }

    fn value(&mut self, dll: &str, name: &str, ints: &[u64]) -> u64 {
        match self.run(dll, name, ints) {
            Ok(Value::Int(value)) => value,
            other => panic!("{name} returned {other:?}"),
        }
    }

    /// The result as the `int` in the low half of the register.
    fn signed(&mut self, dll: &str, name: &str, ints: &[u64]) -> i32 {
        self.value(dll, name, ints) as u32 as i32
    }
}

impl Guest for Mock {
    fn pointer_size(&self) -> usize {
        self.pointer
    }

    fn read(&mut self, at: u64, into: &mut [u8]) -> Result<(), Stop> {
        self.reads += 1;
        if (ENDLESS..2 * ENDLESS).contains(&at) {
            into.fill(self.filler);
            return Ok(());
        }
        let length = into.len();
        into.copy_from_slice(self.span(at, length).ok_or(Stop::BadPointer(at))?);
        Ok(())
    }

    fn write(&mut self, at: u64, from: &[u8]) -> Result<(), Stop> {
        self.writes += 1;
        self.written += from.len() as u64;
        self.span(at, from.len())
            .ok_or(Stop::BadPointer(at))?
            .copy_from_slice(from);
        Ok(())
    }

    fn alloc(&mut self, size: u64) -> Result<u64, Stop> {
        self.allocations.push(size);
        if size > u64::MAX >> (65 - 8 * self.pointer) {
            return Ok(0);
        }
        if size > 1 << 20 {
            return Err(Stop::Refused("the heap is full".into()));
        }
        self.put(&[0; 16]);
        Ok(self.put(&vec![0; size as usize]))
    }

    /// The program can write to everything but the endless memory.
    fn can_write(&self, at: u64, size: u64) -> Result<Option<bool>, Stop> {
        let used = BASE..BASE + self.memory.len() as u64;
        if (ENDLESS..2 * ENDLESS).contains(&at) {
            return Ok(Some(false));
        }
        Ok((used.contains(&at) && at + size <= used.end).then_some(true))
    }

    fn unlock(&mut self, at: u64, size: u64) -> Result<(), Stop> {
        self.unlocked.push((at, size));
        Ok(())
    }

    fn int(&mut self, index: usize) -> Result<u64, Stop> {
        self.ints.get(index).copied().ok_or(Stop::BadPointer(0))
    }

    fn f32(&mut self, index: usize) -> Result<f32, Stop> {
        Ok(self.floats[index] as f32)
    }

    fn f64(&mut self, index: usize) -> Result<f64, Stop> {
        Ok(self.floats[index])
    }

    fn rest(&mut self, index: usize) -> Result<u64, Stop> {
        let tail = self.ints.get(index..).unwrap_or_default();
        self.stack = tail
            .iter()
            .flat_map(|value| value.to_le_bytes().into_iter().take(self.pointer))
            .collect();
        Ok(STACK)
    }

    fn seed(&self) -> u64 {
        SEED
    }

    fn thread_block(&self) -> u64 {
        TEB
    }

    fn knows_thread_slots(&self) -> Result<(), Stop> {
        self.slots.clone()
    }

    fn print_options(&mut self) -> Result<u64, Stop> {
        Ok(self.options)
    }

    fn rounding(&self) -> u8 {
        self.rounding
    }

    fn call(&mut self, function: u64, args: &[u64]) -> Result<u64, Stop> {
        let &[first, second] = args else {
            panic!("a comparator takes two pointers, not {args:?}");
        };
        self.comparisons += 1;
        if self.comparisons <= 100_000 {
            self.calls.push((first, second));
        }
        let mut read = |at, length| {
            let mut bytes = [0; 4];
            self.read(at, &mut bytes[..length])
                .map(|()| u32::from_le_bytes(bytes))
        };
        let result: i32 = match function {
            COMPARE_INTS => read(first, 4)?.cmp(&read(second, 4)?) as i32,
            COMPARE_BYTES => read(first, 1)?.cmp(&read(second, 1)?) as i32,
            COMPARE_AT_RANDOM => {
                self.random = self.random.wrapping_mul(1_103_515_245).wrapping_add(12_345);
                (self.random >> 16) as i32 % 3 - 1
            }
            ALWAYS_LESS => -1,
            _ => return Err(Stop::Refused("the comparator stopped".into())),
        };
        // The high half of the register is not part of the result
        Ok(u64::from(result as u32) | 0xBAD0_0000_0000_0000)
    }
}

/// An argument of a `printf`.
#[derive(Clone, Copy)]
enum Arg<'a> {
    /// An `int` or a `long`.
    I(i32),
    /// A 64 bit integer.
    Q(u64),
    F(f64),
    S(&'a str),
    W(&'a [u16]),
    /// A pointer sized value.
    P(u64),
}

use Arg::{F, I, P, Q, S, W};

/// Puts the arguments in memory and returns them as one value per stack slot.
fn slots(mock: &mut Mock, args: &[Arg]) -> Vec<u64> {
    let mut slots = Vec::new();
    for &arg in args {
        let (value, wide) = match arg {
            I(value) => (value as u32 as u64, false),
            Q(value) => (value, true),
            F(value) => (value.to_bits(), true),
            S(text) => (mock.string(text), false),
            W(units) => {
                let bytes: Vec<u8> = units
                    .iter()
                    .chain(&[0])
                    .flat_map(|unit| unit.to_le_bytes())
                    .collect();
                (mock.put(&bytes), false)
            }
            P(value) => (value, false),
        };
        if wide && mock.pointer == 4 {
            slots.extend([value & 0xFFFF_FFFF, value >> 32]);
        } else {
            slots.push(value);
        }
    }
    slots
}

/// What `sprintf`, `vsprintf` or the universal CRT writes for a format, and what it returns.
fn print(pointer: usize, dll: &str, format: &str, args: &[Arg]) -> Result<(String, i32), Stop> {
    let mut mock = Mock::new(pointer);
    let buffer = mock.put(&[b'#'; 2048]);
    let format = mock.string(format);
    let args = slots(&mut mock, args);
    let result = if dll == UCRT {
        common(&mut mock, 2, buffer, 2048, format, &args)?
    } else {
        let mut ints = vec![buffer, format];
        ints.extend(args);
        match mock.run(dll, "sprintf", &ints)? {
            Value::Int(value) => value as u32 as i32,
            other => panic!("sprintf returned {other:?}"),
        }
    };
    let text = mock
        .get(buffer, 2048)
        .split(|&byte| byte == 0)
        .next()
        .unwrap_or_default();
    Ok((text.iter().map(|&byte| char::from(byte)).collect(), result))
}

/// `__stdio_common_vsprintf` with the arguments in a `va_list`.
fn common(
    mock: &mut Mock,
    options: u64,
    buffer: u64,
    count: u64,
    format: u64,
    args: &[u64],
) -> Result<i32, Stop> {
    let size = mock.pointer;
    mock.stack = args
        .iter()
        .flat_map(|value| value.to_le_bytes().into_iter().take(size))
        .collect();
    let mut ints = vec![options];
    if size == 4 {
        ints.push(0);
    }
    ints.extend([buffer, count, format, 0, STACK]);
    match mock.run(UCRT, "__stdio_common_vsprintf", &ints)? {
        Value::Int(value) => Ok(value as u32 as i32),
        other => panic!("returned {other:?}"),
    }
}

#[track_caller]
fn assert_print(dll: &str, format: &str, args: &[Arg], expected: &str) {
    for pointer in BOTH {
        let (text, result) = print(pointer, dll, format, args).unwrap();
        assert_eq!(
            text, expected,
            "{dll} {format} with {pointer} byte pointers"
        );
        // One byte of output is one character here
        assert_eq!(result, expected.chars().count() as i32, "{dll} {format}");
    }
}

#[test]
fn names_and_libraries() {
    for name in [
        "strlen",
        "_stricmp",
        "__stdio_common_vsprintf",
        "_snprintf",
        "memchr",
        "abs",
        "_toupper",
    ] {
        assert!(find(UCRT, name).is_some(), "{name}");
    }
    for name in ["CreateFileA", "strlenx", "", "_", "printf", "wcsftime"] {
        assert!(find(MSVCRT, name).is_none(), "{name}");
    }
    let kind = |name| find(UCRT, name).unwrap().returns();
    assert_eq!(kind("sqrt"), Returns::F64);
    assert_eq!(kind("sqrtf"), Returns::F32);
    assert_eq!(kind("atoi"), Returns::Int);
    assert_eq!(kind("atof"), Returns::F64);
    // The exponent has three digits in msvcrt.dll and in msvcr before 14
    for dll in [MSVCRT, "msvcr40.dll", "msvcr71.dll", "msvcr100.dll", MSVCR] {
        assert_print(dll, "%.0e", &[F(1.0)], "1e+000");
    }
    for dll in [
        "ucrtbase.dll",
        "msvcr140.dll",
        "api-ms-win-crt-stdio-l1-1-0.dll",
    ] {
        let mut mock = Mock::new(8);
        let (buffer, format) = (mock.put(&[0; 64]), mock.string("%.0e"));
        mock.value(dll, "sprintf", &[buffer, format, 1.0f64.to_bits()]);
        assert_eq!(mock.get(buffer, 6), b"1e+00\0", "{dll}");
    }
}

#[test]
fn only_the_dlls_of_microsoft_are_answered() {
    // Debug, side by side and split builds of the runtimes keep their functions
    for dll in [
        "msvcrt",
        "msvcrt.dll",
        "msvcrtd.dll",
        "msvcrt40.dll",
        "msvcr80_clr0400.dll",
        "msvcr120d.dll",
        "crtdll.dll",
        "ucrtbase.dll",
        "ucrtbased.dll",
        "ucrtbase_clr0400.dll",
        "vcruntime140.dll",
        "vcruntime140_1.dll",
        "vcruntime140_1d.dll",
        "vcruntime140d.dll",
        "vcruntime140_app.dll",
        "vcruntime140_threads.dll",
        "api-ms-win-crt-math-l1-1-0.dll",
    ] {
        assert!(find(dll, "rand").is_some(), "{dll}");
        assert!(find(dll, "HeapAlloc").is_none(), "{dll}");
    }
    for dll in [
        "engine.dll",
        "user32.dll",
        "ntdll.dll",
        "msvcp140.dll",
        "msvcr.dll",
        "msvcrt_da_empresa.dll",
        "msvcrtx.dll",
        "msvcrx.dll",
        "msvcr120x.dll",
        "msvcr120_.dll",
        "msvcr120_clr.dll",
        "msvcr120_clr04x.dll",
        "msvcr120_mine.dll",
        "ucrtbasex.dll",
        "vcruntime.dll",
        "vcruntime140_1x.dll",
        "mymsvcrt.dll",
        "kernel32x.dll",
        "mykernel32.dll",
        "",
        "kernelbase_2.dll",
        "api-ms-win-crt.dll",
        "api-ms-win-core.dll",
    ] {
        for name in ["rand", "log", "round", "HeapAlloc", "GetLastError"] {
            assert!(find(dll, name).is_none(), "{dll} {name}");
        }
    }

    // The name also says which runtime it is
    for (dll, exponent) in [
        ("msvcrtd.dll", "1e+000"),
        ("crtdll.dll", "1e+000"),
        ("msvcr80_clr0400.dll", "1e+000"),
        ("msvcr120d.dll", "1e+000"),
        ("ucrtbased.dll", "1e+00\0"),
        ("vcruntime140_1.dll", "1e+00\0"),
    ] {
        assert_print(dll, "%.0e", &[F(1.0)], exponent.trim_end_matches('\0'));
    }
    // and `msvcr120.dll` leaves three superscript digits out of the digits
    for (dll, digit) in [
        ("msvcr120d.dll", 0),
        ("msvcr100.dll", 4),
        ("msvcrtd.dll", 4),
    ] {
        assert_eq!(
            Mock::new(8).signed(dll, "iswdigit", &[0xB2]),
            digit,
            "{dll}"
        );
    }
}

#[test]
fn copies_overlap_both_ways_across_blocks() {
    let pattern: Vec<u8> = (0..20_000u32).map(|i| (i * 7 + i / 251) as u8).collect();
    for name in ["memcpy", "memmove"] {
        for (to, from) in [(5, 0), (0, 5), (4096, 0), (0, 4096), (9000, 100), (3, 3)] {
            let mut mock = Mock::new(4);
            let at = mock.put(&pattern);
            let size = 10_000;
            // Pointer sized arguments on x86 ignore what the high half holds
            let garbage = 0xAAAA_0000_0000_0000;
            let result = mock.value(
                MSVCRT,
                name,
                &[garbage | (at + to), at + from, garbage | size],
            );
            assert_eq!(result, at + to);
            let mut expected = pattern.clone();
            expected.copy_within(from as usize..(from + size) as usize, to as usize);
            assert_eq!(mock.get(at, pattern.len()), expected, "{name} {to} {from}");
        }
    }
}

#[test]
fn blocks() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        let at = mock.put(&[1; 9000]);
        assert_eq!(mock.value(UCRT, "memset", &[at + 1, 0x1FE, 8997]), at + 1);
        assert_eq!(mock.get(at, 2), [1, 0xFE]);
        assert_eq!(mock.get(at + 8997, 3), [0xFE, 1, 1]);
        let a = mock.put(b"abc\0\x80");
        let b = mock.put(b"abc\0\x01");
        assert_eq!(mock.signed(UCRT, "memcmp", &[a, b, 4]), 0);
        assert_eq!(mock.signed(UCRT, "memcmp", &[a, b, 5]), 1);
        assert_eq!(mock.signed(UCRT, "memcmp", &[b, a, 5]), -1);
        assert_eq!(mock.signed(UCRT, "memcmp", &[0, 0, 0]), 0);
        assert_eq!(
            mock.value(UCRT, "memchr", &[a, 0x100 + u64::from(b'b'), 5]),
            a + 1
        );
        assert_eq!(mock.value(UCRT, "memchr", &[a, 0x80, 5]), a + 4);
        assert_eq!(mock.value(UCRT, "memchr", &[a, 0x80, 4]), 0);
        // The byte is found before the end of memory, however large the block is said to be
        assert_eq!(mock.value(UCRT, "memchr", &[b, 1, 0xFFFF_FFFF]), b + 4);
        assert_eq!(mock.value(UCRT, "memchr", &[0, 1, 0]), 0);
    }
}

#[test]
fn heap() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        mock.value(UCRT, "malloc", &[24]);
        mock.value(UCRT, "calloc", &[3, 8]);
        // The room for the header is not a part of the block
        assert_eq!(mock.allocations, [24, 24]);
        assert_eq!(mock.value(UCRT, "free", &[BASE]), 0);
        let half = 1u64 << (4 * pointer);
        assert_eq!(
            mock.value(UCRT, "calloc", &[half, half]),
            0,
            "the product doesn't fit in size_t"
        );
        assert_eq!(mock.allocations.len(), 2);
    }
    let mut mock = Mock::new(8);
    assert!(matches!(
        mock.run(UCRT, "calloc", &[1 << 16, 1 << 16]),
        Err(Stop::Refused(_))
    ));
    assert_eq!(mock.allocations, [1 << 32]);
}

#[test]
fn strings() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        let long = "x".repeat(1000);
        for text in ["", "a", "hello", &long] {
            let at = mock.string(text);
            assert_eq!(mock.value(UCRT, "strlen", &[at]), text.len() as u64);
        }
        let source = mock.string("abc");
        let buffer = mock.put(&[b'#'; 12]);
        assert_eq!(mock.value(UCRT, "strcpy", &[buffer, source]), buffer);
        assert_eq!(mock.get(buffer, 5), b"abc\0#");
        assert_eq!(mock.value(UCRT, "strcat", &[buffer, source]), buffer);
        assert_eq!(mock.get(buffer, 8), b"abcabc\0#");
        assert_eq!(mock.value(UCRT, "strncat", &[buffer, source, 2]), buffer);
        assert_eq!(mock.get(buffer, 10), b"abcabcab\0#");
        mock.value(UCRT, "strncat", &[buffer, source, 99]);
        assert_eq!(mock.get(buffer, 12), b"abcabcababc\0");
        let buffer = mock.put(&[b'#'; 8]);
        assert_eq!(mock.value(UCRT, "strncpy", &[buffer, source, 2]), buffer);
        assert_eq!(mock.get(buffer, 4), b"ab##");
        mock.value(UCRT, "strncpy", &[buffer, source, 6]);
        assert_eq!(mock.get(buffer, 8), b"abc\0\0\0##");

        let text = mock.string("abcabc");
        assert_eq!(mock.value(UCRT, "strchr", &[text, b'b'.into()]), text + 1);
        assert_eq!(mock.value(UCRT, "strrchr", &[text, b'b'.into()]), text + 4);
        assert_eq!(mock.value(UCRT, "strchr", &[text, b'z'.into()]), 0);
        assert_eq!(mock.value(UCRT, "strrchr", &[text, b'z'.into()]), 0);
        assert_eq!(mock.value(UCRT, "strchr", &[text, 0x100]), text + 6);
        assert_eq!(mock.value(UCRT, "strrchr", &[text, 0]), text + 6);
    }
}

#[test]
fn strings_at_the_end_of_memory() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        mock.put(&[b'x'; 4090]);
        // The string ends on the last byte of the last page
        let at = mock.put(b"abcde\0");
        assert_eq!(mock.value(UCRT, "strlen", &[at]), 5);
        assert_eq!(mock.value(UCRT, "strchr", &[at, b'e'.into()]), at + 4);
        assert_eq!(mock.signed(UCRT, "strcmp", &[at, at]), 0);
        assert_eq!(mock.signed(UCRT, "atoi", &[at]), 0);
    }
}

#[test]
fn searches() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        let cases = [
            ("abcabc", "cab", Some(2)),
            ("aaaaab", "aaab", Some(2)),
            ("abababc", "ababc", Some(2)),
            ("aabaaabaaac", "aabaaac", Some(4)),
            ("abc", "", Some(0)),
            ("abc", "abcd", None),
            ("abc", "c", Some(2)),
            ("", "a", None),
            ("abaab", "aab", Some(2)),
        ];
        for (text, sought, place) in cases {
            let (text, sought) = (mock.string(text), mock.string(sought));
            let expected = place.map_or(0, |place| text + place);
            assert_eq!(
                mock.value(UCRT, "strstr", &[text, sought]),
                expected,
                "{sought}"
            );
        }
    }
    // A needle that almost matches everywhere still reads the text only once
    let mut mock = Mock::new(8);
    let text = mock.string(&"a".repeat(100_000));
    let sought = mock.string(&("a".repeat(500) + "b"));
    mock.reads = 0;
    assert_eq!(mock.value(UCRT, "strstr", &[text, sought]), 0);
    assert!(mock.reads < 100_000 / 256 + 20, "{} reads", mock.reads);
}

#[test]
fn comparisons() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        let mut compare = |name: &str, a: &str, b: &str, most: u64| {
            let a: Vec<u8> = a.chars().map(|c| c as u8).chain([0]).collect();
            let b: Vec<u8> = b.chars().map(|c| c as u8).chain([0]).collect();
            let (a, b) = (mock.put(&a), mock.put(&b));
            mock.signed(UCRT, name, &[a, b, most])
        };
        assert_eq!(compare("strcmp", "abc", "abc", 0), 0);
        assert_eq!(
            compare("strcmp", "\u{e9}", "z", 0),
            1,
            "bytes compare without a sign"
        );
        assert_eq!(compare("strcmp", "ab", "abc", 0), -1);
        assert_eq!(compare("strcmp", "b", "a", 0), 1);
        assert_eq!(compare("strncmp", "abc", "abd", 2), 0);
        assert_eq!(compare("strncmp", "abc", "abd", 3), -1);
        assert_eq!(compare("strncmp", "a", "b", 0), 0);
        assert_eq!(compare("strncmp", "a", "a", 99), 0);
        assert_eq!(compare("_stricmp", "HeLLo", "hello", 0), 0);
        assert_eq!(
            compare("_stricmp", "a", "C", 0),
            -2,
            "the difference of the lowercase bytes"
        );
        assert_eq!(
            compare("_stricmp", "_", "A", 0),
            -2,
            "lowercase, not uppercase"
        );
        assert_eq!(
            compare("_stricmp", "\u{c9}", "\u{e9}", 0),
            -32,
            "only ASCII has case"
        );
        assert_eq!(compare("_strnicmp", "ABx", "abY", 3), -1);
        assert_eq!(compare("_strnicmp", "ABx", "abY", 2), 0);
    }
}

#[test]
fn wild_sizes_stop_before_any_work() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        let at = mock.string("abc");
        let calls = [
            ("memset", [at, 0, 0xFFFF_FFFF]),
            ("memcpy", [at, at, 0xFFFF_FFFF]),
            ("memmove", [at + 1, at, 0x8000_0000]),
            ("strncpy", [at, at, 0xFFFF_FFFF]),
        ];
        for (name, args) in calls {
            assert!(
                matches!(mock.run(UCRT, name, &args), Err(Stop::BadPointer(_))),
                "{name}"
            );
            assert_eq!(mock.writes, 0, "{name} wrote before it failed");
        }
        assert!(matches!(
            mock.run(UCRT, "strlen", &[BASE + 0x10000]),
            Err(Stop::BadPointer(_))
        ));
        assert!(matches!(
            mock.run(UCRT, "memchr", &[at, 9, 100_000]),
            Err(Stop::BadPointer(_))
        ));
        let end = if pointer == 4 {
            0xFFFF_FFF0
        } else {
            u64::MAX - 15
        };
        assert!(matches!(
            mock.run(UCRT, "memset", &[end, 0, 8192]),
            Err(Stop::BadPointer(_))
        ));
    }
}

#[test]
fn endless_strings_stop() {
    // 16 MiB in pieces of 256 bytes, and a few reads around them
    let most = (16 << 20) / 256 + 8;
    let mut mock = Mock::new(8);
    let found = mock.string("b");
    for (name, args) in [
        ("strlen", vec![ENDLESS]),
        ("strcpy", vec![BASE, ENDLESS]),
        ("strchr", vec![ENDLESS, 0x62]),
        ("strrchr", vec![ENDLESS, 0x61]),
        ("strstr", vec![ENDLESS, found]),
        ("strstr", vec![found, ENDLESS]),
        ("strcmp", vec![ENDLESS, ENDLESS]),
    ] {
        mock.reads = 0;
        assert!(
            matches!(mock.run(UCRT, name, &args), Err(Stop::Refused(_))),
            "{name}"
        );
        assert!(mock.reads <= 2 * most, "{name} made {} reads", mock.reads);
    }
    // Numbers are read from strings with the same limit
    for (name, filler) in [
        ("atoi", b' '),
        ("atoi", b'1'),
        ("atof", b' '),
        ("atof", b'1'),
    ] {
        mock.filler = filler;
        mock.reads = 0;
        assert!(
            matches!(mock.run(UCRT, name, &[ENDLESS]), Err(Stop::Refused(_))),
            "{name}"
        );
        assert!(mock.reads <= most, "{name} made {} reads", mock.reads);
    }
    mock.filler = b'a';
    // A limit that ends before the longest string does is an answer and not an error
    let buffer = mock.put(&[0; 9]);
    assert_eq!(mock.signed(UCRT, "strncmp", &[ENDLESS, ENDLESS, 1000]), 0);
    mock.value(UCRT, "strncat", &[buffer, ENDLESS, 4]);
    assert_eq!(mock.get(buffer, 6), b"aaaa\0\0");
}

#[test]
fn characters() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        let mut ask = |name: &str, c: i32| mock.signed(UCRT, name, &[c as u32 as u64]);
        assert_eq!(
            [ask("toupper", 'a' as i32), ask("toupper", 'z' as i32)],
            [65, 90]
        );
        assert_eq!(
            [ask("tolower", 'A' as i32), ask("tolower", 'Z' as i32)],
            [97, 122]
        );
        assert_eq!(
            [
                ask("toupper", '1' as i32),
                ask("toupper", 0xE9),
                ask("tolower", 321),
                ask("tolower", -1)
            ],
            [49, 233, 321, -1]
        );
        assert_eq!(
            [ask("_toupper", 'a' as i32), ask("_toupper", '1' as i32)],
            [65, 17]
        );
        assert_eq!([ask("_tolower", 'A' as i32), ask("_tolower", -1)], [97, 31]);
        for (c, expected) in [
            ('A', [1, 1, 0, 0, 0, 1]),
            ('q', [2, 2, 0, 2, 0, 0]),
            ('5', [4, 0, 4, 0, 0, 0]),
            (' ', [0, 0, 0, 0, 8, 0]),
            ('\t', [0, 0, 0, 0, 8, 0]),
            ('\r', [0, 0, 0, 0, 8, 0]),
            ('\u{8}', [0, 0, 0, 0, 0, 0]),
            ('\u{e9}', [0, 0, 0, 0, 0, 0]),
        ] {
            let names = [
                "isalnum", "isalpha", "isdigit", "islower", "isspace", "isupper",
            ];
            assert_eq!(names.map(|name| ask(name, c as i32)), expected, "{c:?}");
        }
        assert_eq!([ask("isalpha", -1), ask("isalpha", 321)], [0, 0]);
        assert_eq!(
            [ask("abs", -5), ask("abs", 7), ask("abs", i32::MIN)],
            [5, 7, i32::MIN]
        );
    }
}

#[test]
fn random_numbers() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        for (seed, expected) in [(1, [41, 18467, 6334]), (0xFFFF_FFFF, [35, 29739, 3374])] {
            mock.value(MSVCRT, "srand", &[seed]);
            assert_eq!(expected.map(|_| mock.value(MSVCRT, "rand", &[])), expected);
        }
    }
}

#[test]
fn integers_from_text() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        let cases = [
            ("\t-12x", -12, -12),
            (" \n\u{b}\u{c}\r+7", 7, 7),
            ("", 0, 0),
            ("- 1", 0, 0),
            ("2147483647", i32::MAX, i32::MAX),
            ("2147483648", i32::MIN, i32::MAX),
            ("-2147483649", i32::MAX, i32::MIN),
            ("4294967297", 1, i32::MAX),
            ("-99999999999999999999999", 159383553, i32::MIN),
        ];
        for (text, wrapped, clamped) in cases {
            let at = mock.string(text);
            assert_eq!(mock.signed(MSVCRT, "atoi", &[at]), wrapped, "{text}");
            assert_eq!(mock.signed(UCRT, "atoi", &[at]), clamped, "{text}");
            assert_eq!(mock.signed(MSVCR, "atoi", &[at]), clamped, "{text}");
        }
    }
}

#[track_caller]
fn assert_atof(dll: &str, text: &str, bits: u64) {
    let mut mock = Mock::new(8);
    let at = mock.string(text);
    match mock.run(dll, "atof", &[at]) {
        Ok(Value::F64(value)) => assert_eq!(value.to_bits(), bits, "{dll} {text:?} gave {value:e}"),
        other => panic!("atof returned {other:?}"),
    }
}

#[test]
fn doubles_from_text() {
    for dll in [MSVCRT, MSVCR, UCRT] {
        for (text, value) in [
            ("  -12.5e1x", -125.0),
            ("+.5", 0.5),
            ("5.", 5.0),
            ("1.2.3", 1.2),
            ("1e", 1.0),
        ] {
            assert_atof(dll, text, f64::to_bits(value));
        }
        for text in ["", "-", "-.", "-x", "-.e5", "e5", "--1"] {
            assert_atof(dll, text, 0);
        }
        for text in ["-0", "-0.", "-.0", "-0e", "-1e-999"] {
            assert_atof(dll, text, 1 << 63);
        }
        assert_atof(dll, "1e400", 0x7FF0_0000_0000_0000);
        assert_atof(dll, "-1e99999999999999999999", 0xFFF0_0000_0000_0000);
        assert_atof(dll, "1e-99999999999999999999", 0);
        assert_atof(
            dll,
            &("1".to_string() + &"0".repeat(900) + "e-900"),
            1.0f64.to_bits(),
        );
        assert_atof(
            dll,
            &("0.".to_string() + &"0".repeat(900) + "1e901"),
            1.0f64.to_bits(),
        );
    }
}

#[test]
fn doubles_from_text_of_the_universal_crt() {
    let cases: [(&str, u64); 19] = [
        ("1d2", 0x3FF0_0000_0000_0000),
        ("InFinity", 0x7FF0_0000_0000_0000),
        ("-inf", 0xFFF0_0000_0000_0000),
        ("in", 0),
        ("nan", 0x7FFF_FFFF_FFFF_FFFF),
        ("-NaN", 0xFFFF_FFFF_FFFF_FFFF),
        ("nan(ind)", 0xFFF8_0000_0000_0000),
        ("nan(snan)", 0x7FF0_0000_0000_0001),
        ("nan(x)", 0x7FFF_FFFF_FFFF_FFFF),
        ("0x1.8p1", 0x4008_0000_0000_0000),
        ("0X.8", 0x3FE0_0000_0000_0000),
        ("0x", 0),
        ("0x1p-1074", 1),
        ("0x1p-1075", 0),
        ("0x1.8p-1075", 1),
        ("0x1.00000000000008p0", 0x3FF0_0000_0000_0000),
        ("0x1.000000000000081p0", 0x3FF0_0000_0000_0001),
        ("0x1.00000000000018p0", 0x3FF0_0000_0000_0002),
        ("0x1.fffffffffffff8p1023", 0x7FF0_0000_0000_0000),
    ];
    for (text, bits) in cases {
        assert_atof(UCRT, text, bits);
    }
    assert_atof(UCRT, "0x1p99999", 0x7FF0_0000_0000_0000);
    assert_atof(UCRT, "0x1.fffffffffffffp-1023", 0x0010_0000_0000_0000);
    assert_atof(UCRT, "0x10000000000000000000p-76", 1.0f64.to_bits());
    // Digits beyond the ones kept still break a tie
    assert_atof(
        UCRT,
        "0x1.000000000000080000000000000001p0",
        0x3FF0_0000_0000_0001,
    );
    // Ties go to even, and any digit after the half breaks them
    assert_atof(UCRT, "9007199254740993", 0x4340_0000_0000_0000);
    assert_atof(
        UCRT,
        &("9007199254740993.".to_string() + &"0".repeat(900) + "1"),
        0x4340_0000_0000_0001,
    );
}

#[test]
fn doubles_from_text_of_the_old_crt() {
    for (text, bits) in [
        ("1d2", 100.0f64.to_bits()),
        ("inf", 0),
        ("0x10", 0),
        ("1.#INF", 1.0f64.to_bits()),
        // 24 digits are read, and then a half of the 27 bits that go away rounds down
        ("2206166555113105792", 0x43BE_9DE0_CB08_DD29),
        ("57266170955133616130575384530e-6", 0x44A8_40CF_89C5_0896),
        ("9007199254740995", 0x4340_0000_0000_0001),
        ("18014398509481983", 0x434F_FFFF_FFFF_FFFF),
        // What follows the 24th digit is dropped and not rounded
        ("5811827599377963125241808e-10", 0x4300_84A9_3FA5_3823),
        ("3.6e-324", 0),
        ("4e-324", 1),
        ("36028797018963967", 0x4360_0000_0000_0000),
        ("1.7976931348623158e308", 0x7FEF_FFFF_FFFF_FFFF),
        ("1.7976931348623159e308", 0x7FF0_0000_0000_0000),
        // Denormals round in their own way
        ("2672153723311011151e-342", 0),
        ("2.5e-324", 0),
        ("7.4e-324", 1),
        ("2.2250738585072013e-308", 0x0010_0000_0000_0000),
        ("2.2250738585072009e-308", 0x000F_FFFF_FFFF_FFFF),
    ] {
        assert_atof(MSVCRT, text, bits);
    }
}

#[test]
fn math() {
    let mut mock = Mock::new(8);
    let mut ask = |name: &str, values: &[f64]| {
        mock.floats = values.to_vec();
        match find(UCRT, name).unwrap().run(&mut mock) {
            Ok(Value::F64(value)) => value,
            Ok(Value::F32(value)) => value.into(),
            other => panic!("{name} returned {other:?}"),
        }
    };
    // Exact in every libm
    for suffix in ["", "f"] {
        let mut one = |name: &str, value| ask(&format!("{name}{suffix}"), &[value]);
        assert_eq!(one("sqrt", 6.25), 2.5);
        assert_eq!(one("floor", -2.5), -3.0);
        assert_eq!(one("ceil", -2.5), -2.0);
        assert_eq!(one("fabs", -2.5), 2.5);
        assert_eq!(
            [
                one("sin", 0.0),
                one("tan", 0.0),
                one("asin", 0.0),
                one("atan", 0.0)
            ],
            [0.0; 4]
        );
        assert_eq!([one("cos", 0.0), one("exp", 0.0)], [1.0; 2]);
        assert_eq!([one("acos", 1.0), one("log", 1.0)], [0.0; 2]);
    }
    assert!((ask("log", &[8.0]) - 3.0 * std::f64::consts::LN_2).abs() < 1e-12);
    assert_eq!(ask("atan2", &[0.0, 1.0]), 0.0);
    assert!(ask("atan2", &[1.0, 0.0]) > 1.5);
    assert_eq!(ask("pow", &[2.0, 10.0]), 1024.0);
    assert_eq!(ask("fmod", &[-7.5, 2.0]), -1.5);
}

#[test]
fn integers_in_text() {
    for dll in [MSVCRT, MSVCR, UCRT] {
        assert_print(dll, "%d|%i|%u", &[I(-5), I(7), I(-1)], "-5|7|4294967295");
        assert_print(dll, "%o|%x|%X", &[I(8), I(255), I(-1)], "10|ff|FFFFFFFF");
        assert_print(
            dll,
            "%#o|%#x|%#X|%#x|%#.0o|%#.0x|%#o",
            &[I(8), I(1), I(1), I(0), I(0), I(0), I(0)],
            "010|0x1|0X1|0|0||0",
        );
        assert_print(
            dll,
            "[%5d|%-5d|%05d|%+d|% d|% +d]",
            &[I(42); 6],
            "[   42|42   |00042|+42| 42|+42]",
        );
        assert_print(
            dll,
            "[%+05d|%#08.4x|%05.3d|%.3d]",
            &[I(-7), I(255), I(7), I(-7)],
            "[-0007|  0x00ff|  007|-007]",
        );
        assert_print(dll, "[%.0d|%+.0d|%5.0d]", &[I(0), I(0), I(0)], "[|+|     ]");
        assert_print(
            dll,
            "%.0d|%.*d|%05.*d",
            &[I(5), I(-1), I(0), I(-1), I(7)],
            "5|0|00007",
        );
        assert_print(dll, "[%+u|%+x|%#d]", &[I(1), I(1), I(1)], "[1|1|1]");
        assert_print(
            dll,
            "%lld|%I64u|%llx",
            &[Q(1 << 40), Q(u64::MAX), Q(0x1_0000_0000)],
            "1099511627776|18446744073709551615|100000000",
        );
        assert_print(
            dll,
            "%ld|%I32d|%hd|%hu",
            &[I(-1), I(-2), I(0x1_8000), I(-1)],
            "-1|-2|-32768|65535",
        );
        assert_print(
            dll,
            "[%*d|%-*d|%*d]",
            &[I(4), I(1), I(4), I(2), I(-4), I(3)],
            "[   1|2   |3   ]",
        );
        assert_print(dll, "[%.*d|%.*d]", &[I(3), I(1), I(-2), I(2)], "[001|2]");
    }
    for pointer in BOTH {
        let wide = 2 * pointer;
        let (text, _) = print(
            pointer,
            UCRT,
            "%p|%#p|%05p|%-20p|",
            &[P(0xab), P(1), P(0), P(2)],
        )
        .unwrap();
        let expected = format!(
            "{:0wide$X}|{:0wide$X}|{:0wide$X}|{:<20}|",
            0xab,
            1,
            0,
            format!("{:0wide$X}", 2)
        );
        assert_eq!(text, expected);
        let (text, _) = print(pointer, MSVCRT, "%#p|%#p|%+p", &[P(1), P(0), P(3)]).unwrap();
        assert_eq!(text, format!("0X{:0wide$X}|{:0wide$X}|{:0wide$X}", 1, 0, 3));
        // `I` is as wide as a pointer
        let (text, _) = print(
            pointer,
            UCRT,
            "%Ix|%zd|%td|%d",
            &[P(u64::MAX >> 1), P(5), P(6), I(9)],
        )
        .unwrap();
        let shown = if pointer == 4 {
            "ffffffff"
        } else {
            "7fffffffffffffff"
        };
        assert_eq!(text, format!("{shown}|5|6|9"));
    }
}

#[test]
fn text_and_characters_in_text() {
    for dll in [MSVCRT, MSVCR, UCRT] {
        assert_print(
            dll,
            "%s|%.2s|%5s|%-5s|%05s",
            &[S("abc"), S("abc"), S("ab"), S("ab"), S("ab")],
            "abc|ab|   ab|ab   |000ab",
        );
        assert_print(
            dll,
            "[%c|%3c|%-3c|%03c|%.0c]",
            &[I(65), I(66), I(67), I(68), I(0x145)],
            "[A|  B|C  |00D|E]",
        );
        assert_print(dll, "%s|%.2s|%.0s|", &[P(0), P(0), P(0)], "(null)|(n||");
        assert_print(
            dll,
            "%ls|%S|%.2ls|%hS",
            &[
                W(&[0x61, 0xFF]),
                W(&[0x62]),
                W(&[0x63, 0x64, 0x3B1]),
                S("n"),
            ],
            "a\u{ff}|b|cd|n",
        );
        assert_print(
            dll,
            "%C|%lc|%hC|%wc|",
            &[I(65), I(66), I(0x143), I(0xE9)],
            "A|B|C|\u{e9}|",
        );
        assert_print(dll, "[%3lc|%3C]%d", &[I(0x3B1), I(0x100), I(7)], "[|]7");
        assert_print(dll, "%ls", &[P(0)], "(null)");
    }
    // A wide character without a byte fails the call, after the padding
    for pointer in BOTH {
        assert_eq!(
            print(pointer, MSVCRT, "<%4ls>", &[W(&[0x61, 0x3B1])]).unwrap(),
            ("<  a".into(), -1)
        );
        assert_eq!(
            print(pointer, UCRT, "<%ls>", &[W(&[0x61, 0x3B1])]).unwrap(),
            (String::new(), -1)
        );
    }
}

#[test]
fn formats_that_are_not_conversions() {
    for dll in [MSVCRT, MSVCR, UCRT] {
        assert_print(dll, "100%% sure%", &[], "100% sure");
        assert_print(dll, "abc%", &[], "abc");
        assert_print(dll, "abc%-5", &[], "abc");
        assert_print(dll, "[% y|%5%]", &[], "[y|%]");
    }
    for dll in [MSVCRT, MSVCR] {
        assert_print(
            dll,
            "%5*d|%5-d|%..3d|%l5d|%.*.d",
            &[I(1), I(2)],
            "*d|-d|.3d|5d|.d",
        );
        // A digit after `*` adds to the number that `*` gave
        assert_print(dll, "[%*1d]", &[I(1), I(5)], "[          5]");
        assert_print(dll, "%.4294967297d|%.2147483648d|", &[I(5), I(6)], "5|6|");
        assert_print(dll, "%F|%Nd|%Lf|%d", &[I(3), F(1.0), I(4)], "|3|1.000000|4");
        assert_print(
            dll,
            "%hhd|%hld|%lll d|%Ts",
            &[I(511), I(0x1_0001), I(1)],
            "511|1| d|Ts",
        );
        assert_print(dll, "%I|%Iq|%I64d|%I32d", &[Q(5), I(6)], "I|Iq|5|6");
        // `I32` takes back `I64` but not `ll`
        assert_print(dll, "%I64I32d|%llI32d", &[I(7), Q(1 << 32)], "7|4294967296");
    }
    assert_print(MSVCRT, "%zd|%td|%jd|%zq", &[P(5), P(6), Q(7)], "5|6|7|zq");
    assert_print(MSVCRT, "%jI32d|%I32jd", &[I(8), Q(1 << 32)], "8|4294967296");
    assert_print(MSVCR, "%zd|%td|%jd|%d", &[I(5)], "zd|td|jd|5");
    assert_print(UCRT, "[%*1d|%I3d]", &[I(9), I(5)], "[5|3d]");
    assert_print(UCRT, "%TS|%C", &[S("uv"), I(65)], "uv|A");
    assert_print(
        UCRT,
        "%hhd|%jd|%Ts|%Lf|%llf",
        &[I(511), Q(2), S("t"), F(1.0), F(2.0)],
        "-1|2|t|1.000000|2.000000",
    );
    for format in [
        "%hld",
        "%lhd",
        "%lllu",
        "%I64ld",
        "%Nd",
        "%Ld",
        "%wd",
        "%Ti",
        "%Td",
        "%.2147483648d",
        "%2147483648d",
    ] {
        for pointer in BOTH {
            let result = print(pointer, UCRT, format, &[Q(1)]);
            assert!(
                matches!(result, Err(Stop::Refused(_))),
                "{format} gave {result:?}"
            );
        }
    }
    for dll in [MSVCRT, UCRT] {
        for pointer in BOTH {
            let result = print(pointer, dll, "a%nb", &[P(BASE)]);
            assert!(
                matches!(&result, Err(Stop::Refused(text)) if text.contains("%n")),
                "{result:?}"
            );
            assert!(matches!(
                print(pointer, dll, "%Z", &[P(BASE)]),
                Err(Stop::Refused(_))
            ));
            assert_eq!(print(pointer, dll, "%5Z|", &[P(0)]).unwrap().0, "(null)|");
        }
    }
}

#[test]
fn floating_point_in_text() {
    for dll in [MSVCRT, MSVCR] {
        assert_print(
            dll,
            "%f|%.2f|%.0f|%#.0f",
            &[F(1.5), F(-0.125), F(2.5), F(3.0)],
            "1.500000|-0.13|3|3.",
        );
        assert_print(
            dll,
            "%e|%.0E|%#.0e",
            &[F(12345.678), F(-1e-100), F(5.0)],
            "1.234568e+004|-1E-100|5.e+000",
        );
        assert_print(
            dll,
            "%g|%g|%g|%g|%G",
            &[F(0.0001), F(0.00001), F(100000.0), F(1e6), F(1.5e300)],
            "0.0001|1e-005|100000|1e+006|1.5E+300",
        );
        assert_print(
            dll,
            "%g|%#g|%#.3g|%#.1g|%.0g",
            &[F(0.0), F(0.0), F(0.0), F(0.0), F(25.0)],
            "0|0.000000|0.000|0.0|3e+001",
        );
        assert_print(
            dll,
            "[%010.2f|%-10.1f|%+.1f|% .1f]",
            &[F(-1.5), F(2.0), F(2.0), F(2.0)],
            "[-000001.50|2.0       |+2.0| 2.0]",
        );
        // 17 significant digits and then zeros
        assert_print(dll, "%.20f", &[F(0.1)], "0.10000000000000001000");
        assert_print(
            dll,
            "%.30f",
            &[F(1.0 / 3.0)],
            "0.333333333333333310000000000000",
        );
        assert_print(dll, "%f", &[F(1e23)], "99999999999999992000000.000000");
    }
    assert_print(
        UCRT,
        "%f|%.2f|%.0f|%#.0f",
        &[F(1.5), F(-0.125), F(2.5), F(3.0)],
        "1.500000|-0.13|3|3.",
    );
    assert_print(
        UCRT,
        "%e|%.0E|%#.0e",
        &[F(12345.678), F(-1e-100), F(5.0)],
        "1.234568e+04|-1E-100|5.e+00",
    );
    assert_print(
        UCRT,
        "%g|%g|%g|%g|%G",
        &[F(0.0001), F(0.00001), F(100000.0), F(1e6), F(1.5e300)],
        "0.0001|1e-05|100000|1e+06|1.5E+300",
    );
    assert_print(
        UCRT,
        "%g|%#g|%#.3g|%#.1g|%F",
        &[F(0.0), F(0.0), F(0.0), F(0.0), F(1.5)],
        "0|0.00000|0.00|0.|1.500000",
    );
    assert_print(UCRT, "%.20f", &[F(0.1)], "0.10000000000000000555");
    assert_print(UCRT, "%f", &[F(1e23)], "99999999999999991611392.000000");
    assert_print(
        UCRT,
        "%.3e|%f",
        &[F(5e-324), F(-0.0)],
        "4.941e-324|-0.000000",
    );
    for (dll, expected) in [(MSVCRT, "10.00|100|1e+006"), (UCRT, "10.00|100|1e+06")] {
        assert_print(
            dll,
            "%.2f|%.0f|%g",
            &[F(9.999), F(99.5), F(999999.5)],
            expected,
        );
    }
}

#[test]
fn seventeen_digits_of_the_old_crt() {
    // Values whose digits show each step of the arithmetic, the last two close to half of the last digit
    for (bits, expected) in [
        (0x430F_A1E3_2462_1A66, "1.1129651522609408e+015"),
        (0x431A_6EBD_3C60_6823, "1.8600271088256088e+015"),
        (0x4307_4260_2745_DAF7, "8.1836315094102287e+014"),
        (1, "4.9406564584124654e-324"),
        (0x000F_FFFF_FFFF_FFFF, "2.2250738585072009e-308"),
        (0x7FEF_FFFF_FFFF_FFFF, "1.7976931348623157e+308"),
        (0x3FF0_0000_0000_0000, "1.0000000000000000e+000"),
    ] {
        assert_print(MSVCRT, "%.16e", &[F(f64::from_bits(bits))], expected);
    }
}

#[test]
fn values_that_are_not_finite() {
    let infinity = f64::INFINITY;
    let indefinite = f64::from_bits(0xFFF8_0000_0000_0000);
    let quiet = f64::from_bits(0x7FF8_0000_0000_0000);
    let signaling = f64::from_bits(0x7FF0_0000_0000_0001);
    let negative_quiet = f64::from_bits(0xFFF8_0000_0000_0001);
    for dll in [MSVCRT, MSVCR] {
        assert_print(
            dll,
            "%f|%.0f|%.1f|%.2f|%.3f",
            &[F(infinity); 5],
            "1.#INF00|1|1.$|1.#J|1.#IO",
        );
        assert_print(
            dll,
            "%f|%f|%f|%f",
            &[F(-infinity), F(indefinite), F(quiet), F(signaling)],
            "-1.#INF00|-1.#IND00|1.#QNAN0|1.#SNAN0",
        );
        assert_print(
            dll,
            "%e|%g",
            &[F(infinity), F(infinity)],
            "1.#INF00e+000|1.#INF",
        );
        assert_print(
            dll,
            "%a|%.0a|%.1a|%.2a|%#.0a",
            &[F(infinity); 5],
            "0x1.#INF00p+0|0x1p+0|0x1.$p+0|0x1.#Jp+0|0x1.p+0",
        );
    }
    assert_print(
        UCRT,
        "%f|%F|%e|%g",
        &[F(infinity), F(-infinity), F(quiet), F(indefinite)],
        "inf|-INF|nan|-nan(ind)",
    );
    assert_print(
        UCRT,
        "%a|%A|%+f",
        &[F(signaling), F(negative_quiet), F(infinity)],
        "nan(snan)|-NAN|+inf",
    );
    assert_print(
        UCRT,
        "[%06f|%6.0f|%#.0f|%#.0e|%#.0f]",
        &[
            F(infinity),
            F(-infinity),
            F(infinity),
            F(quiet),
            F(-infinity),
        ],
        "[   inf|  -inf|i.nf|n.an|-.inf]",
    );
    assert_print(
        UCRT,
        "%#.0a|%#.0A|%#.0a|%#.0g",
        &[F(infinity), F(-infinity), F(indefinite), F(infinity)],
        "i.nf|-0X.INF|-0x.nan(ind)|inf",
    );
}

#[test]
fn hexadecimal_floating_point() {
    for dll in [MSVCRT, MSVCR] {
        assert_print(
            dll,
            "%a|%A|%a|%a",
            &[F(1.0), F(-2.5), F(0.0), F(5e-324)],
            "0x1.000000p+0|-0X1.400000P+1|0x0.000000p+0|0x0.000000p-1022",
        );
        // Only a digit above 8 rounds up
        assert_print(
            dll,
            "%.0a|%.0a|%.1a|%.1a",
            &[F(1.5), F(1.5625), F(1.03125), F(1.99999)],
            "0x1p+0|0x2p+0|0x1.0p+0|0x2.0p+0",
        );
        assert_print(
            dll,
            "[%012.1a|%.15a]",
            &[F(-1.0), F(1.0)],
            "[-0000x1.0p+0|0x1.000000000000000p+0]",
        );
    }
    assert_print(
        UCRT,
        "%a|%A|%a",
        &[F(1.0), F(-2.5), F(5e-324)],
        "0x1.0000000000000p+0|-0X1.4000000000000P+1|0x0.0000000000001p-1022",
    );
    assert_print(
        UCRT,
        "%.0a|%.1a|%.1a",
        &[F(1.5), F(1.03125), F(1.99999)],
        "0x2p+0|0x1.1p+0|0x2.0p+0",
    );
    assert_print(
        UCRT,
        "[%012.1a|%.15a]",
        &[F(-1.0), F(1.0)],
        "[-0x0001.0p+0|0x1.000000000000000p+0]",
    );
}

/// Runs the universal CRT on a buffer of `#`, and returns the result and the buffer.
fn bounded(pointer: usize, options: u64, count: u64, format: &str, args: &[Arg]) -> (i32, Vec<u8>) {
    let mut mock = Mock::new(pointer);
    let buffer = mock.put(&[b'#'; 8]);
    let format = mock.string(format);
    let args = slots(&mut mock, args);
    let result = common(&mut mock, options, buffer, count, format, &args).unwrap();
    (result, mock.get(buffer, 8).to_vec())
}

#[test]
fn buffers_that_are_too_small() {
    for pointer in BOTH {
        let run =
            |options, count, format: &str| bounded(pointer, options, count, format, &[I(12345)]);
        // `_snprintf`
        for options in [1, 3] {
            assert_eq!(run(options, 6, "%d"), (5, b"12345\0##".to_vec()));
            assert_eq!(run(options, 5, "%d"), (5, b"12345###".to_vec()));
            assert_eq!(run(options, 4, "%d"), (-1, b"1234####".to_vec()));
            assert_eq!(run(options, 0, "%d"), (-1, b"########".to_vec()));
            assert_eq!(run(options, 0, ""), (0, b"########".to_vec()));
        }
        // C99 `snprintf`
        assert_eq!(run(2, 6, "%d"), (5, b"12345\0##".to_vec()));
        assert_eq!(run(2, 5, "%d"), (5, b"1234\0###".to_vec()));
        assert_eq!(run(2, 1, "ab%d"), (7, b"\0#######".to_vec()));
        assert_eq!(run(2, 0, "%d"), (5, b"########".to_vec()));
        // Neither option
        assert_eq!(run(0, 6, "%d"), (5, b"12345\0##".to_vec()));
        assert_eq!(run(0, 5, "%d"), (-2, b"1234\0###".to_vec()));
        assert_eq!(run(0, 4, "%d"), (-2, b"123\0####".to_vec()));
        assert_eq!(run(0, 0, ""), (-1, b"########".to_vec()));
        // A wide character without a byte
        let wide = |options, count| bounded(pointer, options, count, "ab%ls", &[W(&[0x3B1])]);
        assert_eq!(wide(1, 8), (-1, b"ab\0#####".to_vec()));
        assert_eq!(wide(1, 2), (-1, b"ab######".to_vec()));
        assert_eq!(wide(2, 8), (-1, b"\0b######".to_vec()));
        assert_eq!(wide(2, 2), (-1, b"\0b######".to_vec()));
        // The output stops at the first byte that doesn't fit, so what follows it is never looked at
        assert_eq!(bounded(pointer, 1, 1, "ab%ls", &[W(&[0x3B1])]).0, -1);
        assert_eq!(bounded(pointer, 0, 1, "ab%n", &[P(BASE)]).0, -2);
    }
}

#[test]
fn options_of_the_universal_crt() {
    let args = [F(2.5), F(f64::INFINITY), F(1.0), F(7.0)];
    for pointer in BOTH {
        let run = |options| {
            let mut mock = Mock::new(pointer);
            let buffer = mock.put(&[b'#'; 64]);
            let format = mock.string("%.0f %.2f %F|%.0e");
            let args = slots(&mut mock, &args);
            common(&mut mock, options, buffer, 64, format, &args).unwrap();
            let text = mock
                .get(buffer, 64)
                .split(|&byte| byte == 0)
                .next()
                .unwrap_or_default()
                .to_vec();
            String::from_utf8(text).unwrap()
        };
        assert_eq!(run(2), "3 inf 1.000000|7e+00");
        assert_eq!(run(2 | 32), "2 inf 1.000000|7e+00");
        assert_eq!(run(2 | 16), "3 inf 1.000000|7e+000");
        // A half with something after it is not a tie
        let mut mock = Mock::new(pointer);
        let buffer = mock.put(&[b'#'; 64]);
        let format = mock.string("%.0f");
        let above = slots(&mut mock, &[F(2.500_000_1)]);
        common(&mut mock, 2 | 32, buffer, 64, format, &above).unwrap();
        assert_eq!(mock.get(buffer, 2), b"3\0");
        // With msvcrt compatibility `F` is a size that takes nothing, so the last value goes to `%.0e`
        assert_eq!(run(2 | 8), "3 1.#J |1e+00");
    }
}

#[test]
fn sizes_of_snprintf_and_null() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        let buffer = mock.put(&[b'#'; 8]);
        let format = mock.string("%d");
        assert_eq!(
            mock.signed(MSVCRT, "_snprintf", &[buffer, 4, format, 12345]),
            -1
        );
        assert_eq!(mock.get(buffer, 5), b"1234#");
        assert_eq!(
            mock.signed(MSVCRT, "_snprintf", &[0, 0, format, 12345]),
            5,
            "a NULL buffer measures"
        );
        mock.stack = 77u64.to_le_bytes().to_vec();
        assert_eq!(
            mock.signed(MSVCRT, "vsnprintf", &[buffer, 8, format, STACK]),
            2
        );
        assert_eq!(mock.get(buffer, 3), b"77\0");
        assert_eq!(
            mock.signed(MSVCRT, "_vsnprintf", &[buffer, 1, format, STACK]),
            -1
        );
        mock.stack = 8u64.to_le_bytes().to_vec();
        assert_eq!(mock.signed(MSVCRT, "vsprintf", &[buffer, format, STACK]), 1);
        assert_eq!(mock.get(buffer, 2), b"8\0");
        for (name, args) in [
            ("sprintf", vec![0, format, 1]),
            ("sprintf", vec![buffer, 0]),
            ("_snprintf", vec![0, 1, format, 1]),
            ("vsprintf", vec![0, format, STACK]),
        ] {
            assert_eq!(
                mock.run(MSVCRT, name, &args),
                Err(Stop::BadPointer(0)),
                "{name}"
            );
        }
        assert!(matches!(
            mock.run(MSVCRT, "vsprintf", &[buffer, format, 16]),
            Err(Stop::BadPointer(16))
        ));
    }
}

#[test]
fn wild_printf_sizes_stop() {
    for pointer in BOTH {
        for dll in [MSVCRT, UCRT] {
            for (format, args) in [
                ("%2000000000d", vec![I(1)]),
                ("%-2000000000s|", vec![S("a")]),
                ("%*d", vec![I(2_000_000_000), I(1)]),
                ("%*d", vec![I(i32::MIN), I(1)]),
                ("%2000000000c", vec![I(1)]),
                ("%2000000000ls", vec![W(&[0x61])]),
            ] {
                let result = print(pointer, dll, format, &args);
                // The width of `*` with the smallest int stays negative, and so pads nothing
                if args.first().is_some_and(|arg| matches!(arg, I(i32::MIN))) {
                    assert_eq!(result.unwrap().0, "1");
                } else {
                    assert!(
                        matches!(result, Err(Stop::Refused(_))),
                        "{dll} {format} gave {result:?}"
                    );
                }
            }
        }
        let result = print(pointer, UCRT, "%.2000000000f", &[F(1.0)]);
        assert!(matches!(result, Err(Stop::Refused(_))), "{result:?}");
        // The older runtimes limit a numeric precision to 512
        let (text, _) = print(pointer, MSVCRT, "%.2000000000f|%.999d", &[F(1.0), I(1)]).unwrap();
        assert_eq!(text, format!("1.{}|{}1", "0".repeat(512), "0".repeat(511)));

        // A full buffer ends the work, however wide the field
        let mut mock = Mock::new(pointer);
        let buffer = mock.put(&[b'#'; 8]);
        let format = mock.string("%2000000000d");
        assert_eq!(
            mock.signed(MSVCRT, "_snprintf", &[buffer, 8, format, 1]),
            -1
        );
        assert_eq!(mock.written, 8 + 4, "the buffer and errno");
        // Counting the whole text is still bounded
        let counted = common(&mut mock, 2, buffer, 8, format, &[1]);
        assert!(matches!(counted, Err(Stop::Refused(_))), "{counted:?}");

        for format in ["%s", "%.2000000000s", "%ls"] {
            let format = mock.string(format);
            mock.reads = 0;
            let result = mock.run(MSVCRT, "sprintf", &[buffer, format, ENDLESS]);
            assert!(matches!(result, Err(Stop::Refused(_))), "{result:?}");
        }
        assert!(matches!(
            mock.run(MSVCRT, "sprintf", &[buffer, ENDLESS]),
            Err(Stop::Refused(_))
        ));
    }
}

#[test]
fn long_output_goes_in_blocks() {
    let mut mock = Mock::new(8);
    let buffer = mock.put(&[b'#'; 21_000]);
    let text = "0123456789".repeat(1500);
    let source = mock.string(&text);
    let format = mock.string("<%s>%5000d|");
    assert_eq!(
        mock.signed(MSVCRT, "sprintf", &[buffer, format, source, 7]),
        20_003
    );
    let expected = format!("<{text}>{:5000}|\0#", 7);
    assert_eq!(mock.get(buffer, 20_005), expected.as_bytes());
    assert!(mock.writes <= 8, "{} writes", mock.writes);
}

const COMPARE_INTS: u64 = 0x1001;
const COMPARE_BYTES: u64 = 0x1002;
const COMPARE_AT_RANDOM: u64 = 0x1003;
const ALWAYS_LESS: u64 = 0x1004;

/// Elements of `width` bytes, each with its key first, its index next and then bytes that repeat the index.
fn elements(mock: &mut Mock, keys: &[u8], width: usize) -> u64 {
    let mut bytes = Vec::new();
    for (index, &key) in keys.iter().enumerate() {
        let mut element = vec![index as u8; width];
        element[..width.min(4)].fill(0);
        element[0] = key;
        if width >= 8 {
            element[4..8].copy_from_slice(&(index as u32).to_le_bytes());
        }
        bytes.extend(element);
    }
    mock.put(&bytes)
}

/// The indices that the sorted elements of 8 bytes started with.
fn order(mock: &Mock, at: u64, count: usize) -> Vec<u32> {
    let bytes = mock.get(at, 8 * count);
    bytes
        .chunks(8)
        .map(|element| u32::from_le_bytes(element[4..].try_into().unwrap()))
        .collect()
}

/// Which elements each call compared, folded into one number.
fn fingerprint(mock: &Mock, base: u64, width: u64) -> u64 {
    mock.calls.iter().fold(0, |sum, &(first, second)| {
        (sum * 31 + (first - base) / width * 100 + (second - base) / width) % 1_000_000_007
    })
}

#[test]
fn qsort_orders_and_compares_as_the_dlls() {
    let ties20: Vec<u8> = (0..20).map(|i| i * 7 % 5).collect();
    let ties40: Vec<u8> = (0..40).map(|i| ((i * 31 + i / 3) % 7) as u8).collect();
    let pairs: Vec<u8> = (0..17).rev().map(|i| i / 2).collect();
    let cases: [(&[u8], usize, u64, &[u32]); 7] = [
        (&[5; 8], 28, 599_317_017, &[1, 2, 3, 4, 5, 6, 7, 0]),
        (
            &[3, 1, 2, 3, 1, 2, 0, 3],
            28,
            362_944_038,
            &[6, 4, 1, 5, 2, 3, 7, 0],
        ),
        (&[5; 9], 17, 857_587_588, &[0, 1, 2, 3, 4, 5, 6, 7, 8]),
        (
            &[9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
            28,
            936_188_255,
            &[9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
        ),
        (
            &ties20,
            86,
            796_377_727,
            &[
                0, 15, 10, 5, 3, 8, 18, 13, 6, 16, 1, 11, 9, 14, 4, 19, 17, 7, 12, 2,
            ],
        ),
        (
            &ties40,
            174,
            741_305_419,
            &[
                0, 19, 38, 17, 21, 13, 34, 15, 32, 11, 36, 30, 28, 9, 26, 7, 5, 22, 1, 20, 24, 3,
                18, 37, 16, 35, 14, 39, 12, 29, 10, 31, 8, 33, 25, 4, 23, 2, 6, 27,
            ],
        ),
        (
            &pairs,
            66,
            709_749_403,
            &[15, 16, 13, 14, 12, 11, 9, 10, 8, 7, 5, 6, 3, 4, 1, 2, 0],
        ),
    ];
    for dll in [MSVCRT, MSVCR, UCRT] {
        for pointer in BOTH {
            for (keys, calls, sum, expected) in cases {
                let mut mock = Mock::new(pointer);
                let base = elements(&mut mock, keys, 8);
                mock.value(dll, "qsort", &[base, keys.len() as u64, 8, COMPARE_INTS]);
                assert_eq!(order(&mock, base, keys.len()), expected, "{keys:?}");
                assert_eq!(
                    (mock.calls.len(), fingerprint(&mock, base, 8)),
                    (calls, sum),
                    "{keys:?}"
                );
            }
        }
    }
}

#[test]
fn qsort_moves_elements_of_any_size() {
    let keys: Vec<u8> = (0..60).map(|i| ((i * 37 + i / 5) % 11) as u8).collect();
    let mut reference = Mock::new(8);
    let base = elements(&mut reference, &keys, 8);
    reference.value(UCRT, "qsort", &[base, 60, 8, COMPARE_BYTES]);
    let expected = order(&reference, base, 60);
    for width in [1, 3, 5, 12, 4096, 4097, 9000] {
        let mut mock = Mock::new(8);
        let base = elements(&mut mock, &keys, width);
        mock.value(UCRT, "qsort", &[base, 60, width as u64, COMPARE_BYTES]);
        for (place, &index) in expected.iter().enumerate() {
            let element = mock.get(base + (place * width) as u64, width);
            assert_eq!(element[0], keys[index as usize], "width {width}");
            if width >= 5 {
                assert_eq!(
                    element[width - 1],
                    if width == 8 { 0 } else { index as u8 },
                    "width {width}"
                );
            }
        }
    }
}

#[test]
fn qsort_survives_a_comparator_without_sense() {
    for seed in 0..300 {
        let mut mock = Mock::new(if seed % 2 == 0 { 4 } else { 8 });
        mock.random = seed;
        let count = seed as usize % 120;
        let keys: Vec<u8> = (0..count).map(|i| i as u8).collect();
        let base = elements(&mut mock, &keys, 8);
        let end = base + 8 * count as u64;
        mock.value(UCRT, "qsort", &[base, count as u64, 8, COMPARE_AT_RANDOM]);
        let mut left = order(&mock, base, count);
        left.sort_unstable();
        assert!(
            left.into_iter().eq(0..count as u32),
            "seed {seed} lost an element"
        );
        let inside = |at: u64| at >= base && at < end && (at - base).is_multiple_of(8);
        assert!(
            mock.calls
                .iter()
                .all(|&(first, second)| inside(first) && inside(second)),
            "seed {seed}"
        );
        assert!(
            mock.comparisons <= (count * count) as u64 + 8,
            "seed {seed} made {}",
            mock.comparisons
        );
    }
}

#[test]
fn qsort_stops() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        let base = elements(&mut mock, &[2, 1, 0, 3], 8);
        for (args, reason) in [
            ([base, 4, 0, COMPARE_INTS], "qsort, the element size is 0"),
            ([0, 4, 8, COMPARE_INTS], "qsort, the array is NULL"),
            ([base, 0, 8, 0], "qsort, the comparator is NULL"),
        ] {
            assert_eq!(
                mock.value(MSVCRT, "qsort", &args),
                0,
                "msvcrt.dll ignores it"
            );
            for dll in [MSVCR, UCRT] {
                assert_eq!(
                    mock.run(dll, "qsort", &args),
                    Err(Stop::Refused(reason.into()))
                );
            }
        }
        assert_eq!(mock.value(UCRT, "qsort", &[0, 0, 8, COMPARE_INTS]), 0);
        assert_eq!(
            mock.value(UCRT, "qsort", &[base + 0x10_0000, 1, 8, COMPARE_INTS]),
            0,
            "one element stays"
        );
        assert_eq!(mock.comparisons, 0);

        let stopped = mock.run(UCRT, "qsort", &[base, 4, 8, 0x2000]);
        assert_eq!(stopped, Err(Stop::Refused("the comparator stopped".into())));

        mock.comparisons = 0;
        for args in [
            [base, (1 << 18) + 1, 1, 1],
            [base, 4, 1 << 30, 1],
            [base, 1 << 18, 1 << 9, 1],
        ] {
            assert!(
                matches!(mock.run(UCRT, "qsort", &args), Err(Stop::Refused(_))),
                "{args:?}"
            );
        }
        let past = mock.run(UCRT, "qsort", &[base, 1 << 18, 8, COMPARE_INTS]);
        assert!(matches!(past, Err(Stop::BadPointer(_))), "{past:?}");
        assert_eq!(
            mock.comparisons, 0,
            "nothing runs on an array that isn't all there"
        );
    }
    let mut mock = Mock::new(8);
    let base = mock.put(&[0; 16]);
    let wrapped = mock.run(UCRT, "qsort", &[base, 1 << 62, 16, COMPARE_INTS]);
    assert!(matches!(wrapped, Err(Stop::Refused(_))), "{wrapped:?}");
}

#[test]
fn qsort_bounds_its_comparisons() {
    // A comparator that always says less makes the sort take one element off at a time
    let mut mock = Mock::new(8);
    let base = mock.put(&vec![0; 20_000]);
    let result = mock.run(UCRT, "qsort", &[base, 5000, 4, ALWAYS_LESS]);
    assert!(
        matches!(&result, Err(Stop::Refused(text)) if text.contains("comparisons")),
        "{result:?}"
    );
    assert_eq!(mock.comparisons, 1 << 23);
}

/// The count, and the positions looked at for a key that is equal, smaller and larger.
type Looked = (u64, &'static [u64], &'static [u64], &'static [u64]);

#[test]
fn bsearch_looks_where_the_dlls_look() {
    for dll in [MSVCRT, UCRT] {
        for pointer in BOTH {
            // Positions looked at among equal keys, when the key is equal, smaller and larger
            let cases: [Looked; 9] = [
                (1, &[0], &[0], &[0]),
                (2, &[0], &[0], &[0, 1]),
                (3, &[1], &[1, 0], &[1, 2]),
                (4, &[1], &[1, 0], &[1, 2, 3]),
                (5, &[2], &[2, 0], &[2, 3, 4]),
                (6, &[2], &[2, 0], &[2, 4, 5]),
                (7, &[3], &[3, 1, 0], &[3, 5, 6]),
                (8, &[3], &[3, 1, 0], &[3, 5, 6, 7]),
                (9, &[4], &[4, 1, 0], &[4, 6, 7, 8]),
            ];
            let mut mock = Mock::new(pointer);
            let base = mock.put(&[5u32; 9].map(u32::to_le_bytes).concat());
            let keys = [5u32, 1, 9].map(|key| mock.put(&key.to_le_bytes()));
            for (count, equal, smaller, larger) in cases {
                for (key, expected) in keys.into_iter().zip([equal, smaller, larger]) {
                    mock.calls.clear();
                    let found = mock.value(dll, "bsearch", &[key, base, count, 4, COMPARE_INTS]);
                    let looked: Vec<u64> =
                        mock.calls.iter().map(|&(_, at)| (at - base) / 4).collect();
                    assert_eq!(looked, expected, "{count} elements");
                    assert!(
                        mock.calls.iter().all(|&(first, _)| first == key),
                        "the key goes first"
                    );
                    assert_eq!(
                        found,
                        if key == keys[0] {
                            base + 4 * equal[0]
                        } else {
                            0
                        }
                    );
                }
            }
            assert_eq!(
                mock.value(dll, "bsearch", &[keys[0], base, 0, 4, COMPARE_INTS]),
                0
            );
        }
    }
}

#[test]
fn bsearch_finds_and_stops() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        let values: Vec<u32> = (0..1000).map(|i| 2 * i).collect();
        let base = mock.put(
            &values
                .iter()
                .flat_map(|value| value.to_le_bytes())
                .collect::<Vec<u8>>(),
        );
        for wanted in [0u32, 1, 2, 999, 1000, 1998, 1999] {
            let key = mock.put(&wanted.to_le_bytes());
            let expected = values
                .binary_search(&wanted)
                .map_or(0, |index| base + 4 * index as u64);
            assert_eq!(
                mock.value(UCRT, "bsearch", &[key, base, 1000, 4, COMPARE_INTS]),
                expected,
                "{wanted}"
            );
        }
        let key = mock.put(&7u32.to_le_bytes());
        for count in [0xFFFF_FFFF, 0x8000_0000] {
            mock.comparisons = 0;
            let result = mock.run(UCRT, "bsearch", &[key, base, count, 4, COMPARE_INTS]);
            assert!(
                matches!(result, Err(Stop::BadPointer(_)) | Ok(Value::Int(_))),
                "{result:?}"
            );
            assert!(mock.comparisons <= 33, "{} comparisons", mock.comparisons);
        }
        for dll in [MSVCR, UCRT] {
            let args = [key, base, 4, 0, COMPARE_INTS];
            assert_eq!(
                mock.run(dll, "bsearch", &args),
                Err(Stop::Refused("bsearch, the element size is 0".into()))
            );
            assert_eq!(mock.value(MSVCRT, "bsearch", &args), 0);
        }
    }
    let mut mock = Mock::new(8);
    let key = mock.put(&7u32.to_le_bytes());
    let result = mock.run(
        UCRT,
        "bsearch",
        &[key, BASE, u64::MAX, 1 << 40, COMPARE_INTS],
    );
    assert_eq!(result, Err(Stop::BadPointer(BASE)));
}
