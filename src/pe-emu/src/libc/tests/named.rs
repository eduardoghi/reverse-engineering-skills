//! The runtime of a function that is asked for by hand, by the DLLs and the linker of the program or by the DLL in front
//! of it.

use super::*;
use crate::libc::{Builtin, Crt, Runtime, named};

/// The runtime of a program with this linker and these imports.
fn inside(linker: u8, dlls: &[&str]) -> Runtime {
    Runtime::new(linker, dlls.iter().copied())
}

/// The function that a name gives in a program without a C library among its imports.
fn by_linker(name: &str, linker: u8) -> Option<Builtin> {
    named(name, inside(linker, &["ext.dll", "kernel32.dll"]))
}

impl Mock {
    fn call_named(&mut self, function: Builtin, ints: &[u64]) -> i32 {
        self.ints = ints.to_vec();
        match function.run(self) {
            Ok(Value::Int(value)) => value as u32 as i32,
            other => panic!("returned {other:?}"),
        }
    }
}

#[test]
fn a_name_alone_takes_the_runtime_of_the_linker() {
    for (linker, crt) in [
        (0, Crt::Msvcrt),
        (2, Crt::Msvcrt),
        (3, Crt::Msvcrt),
        (6, Crt::Msvcrt),
        (7, Crt::Msvcr),
        (10, Crt::Msvcr),
        (11, Crt::Msvcr110),
        (12, Crt::Msvcr120),
        (13, Crt::Msvcrt),
        (14, Crt::Universal),
        (48, Crt::Universal),
    ] {
        let function = by_linker("sprintf", linker).unwrap();
        assert_eq!(function.crt, crt, "linker {linker}");
    }
    // One of Windows too, which has a single version
    assert_eq!(by_linker("HeapAlloc", 6).unwrap().pops(), 12);
    assert!(by_linker("CreateFileW", 14).is_none());
}

#[test]
fn the_library_that_the_program_imports_comes_before_its_linker() {
    for (linker, dlls, crt) in [
        // MinGW with the universal CRT, and a DLL of Windows
        (
            2,
            &["kernel32.dll", "api-ms-win-crt-stdio-l1-1-0.dll"][..],
            Crt::Universal,
        ),
        (14, &["ntdll.dll", "msvcrt.dll"], Crt::Msvcrt),
        (14, &["msvcr120.dll"], Crt::Msvcr120),
        (6, &["msvcr90.dll", "msvcrt.dll"], Crt::Msvcr),
    ] {
        let function = named("sprintf", inside(linker, dlls)).unwrap();
        assert_eq!(function.crt, crt, "{dlls:?}");
    }
}

#[test]
fn a_dll_in_front_of_the_name_chooses_the_runtime() {
    for name in ["msvcrt.dll!sprintf", "MSVCRT.DLL!sprintf", "msvcrt!sprintf"] {
        assert_eq!(by_linker(name, 14).unwrap().crt, Crt::Msvcrt, "{name}");
    }
    let universal = by_linker("UcrtBase!sprintf", 6).unwrap();
    assert_eq!(universal.crt, Crt::Universal);
    let windows = by_linker("KERNEL32.dll!HeapAlloc", 6).unwrap();
    assert_eq!(windows.pops(), 12);
    for name in [
        "ext.dll!sprintf",
        "!sprintf",
        "msvcrt.dll!",
        "kernel32!sprintf",
    ] {
        assert!(by_linker(name, 14).is_none(), "{name}");
    }
}

/// What the function returns for `abcdefgh` and a buffer of 4 bytes, and what it leaves there.
fn cut(pointer: usize, name: &str, linker: u8) -> (i32, Vec<u8>) {
    let mut mock = Mock::new(pointer);
    let buffer = mock.put(b"########");
    let (format, list) = (mock.string("abcdefgh"), mock.put(&[0; 8]));
    let function = by_linker(name, linker).unwrap();
    let result = mock.call_named(function, &[buffer, 4, format, list]);
    (result, mock.get(buffer, 5).to_vec())
}

#[test]
fn snprintf_without_the_underscore_is_the_one_of_c99() {
    let terminated = (8, b"abc\0#".to_vec());
    let filled = (-1, b"abcd#".to_vec());
    for pointer in BOTH {
        for linker in [2, 6, 12, 14] {
            assert_eq!(cut(pointer, "snprintf", linker), terminated, "{linker}");
            assert_eq!(cut(pointer, "_snprintf", linker), filled, "{linker}");
            assert_eq!(cut(pointer, "_vsnprintf", linker), filled, "{linker}");
        }
        // Visual Studio before 2015 has `_vsnprintf` under both names, and the others have the one of C99
        for linker in [4, 6, 8, 12, 13] {
            assert_eq!(cut(pointer, "vsnprintf", linker), filled, "{linker}");
        }
        for linker in [0, 2, 3, 14] {
            assert_eq!(cut(pointer, "vsnprintf", linker), terminated, "{linker}");
        }
        // The DLL that exports a name says what it does
        for name in ["msvcrt.dll!vsnprintf", "msvcr90.dll!vsnprintf"] {
            assert_eq!(cut(pointer, name, 14), filled, "{name}");
        }
        assert_eq!(cut(pointer, "ucrtbase.dll!vsnprintf", 6), terminated);
    }
}

#[test]
fn the_functions_of_the_universal_crt_take_the_options_of_the_program() {
    for pointer in BOTH {
        for (options, text, wide) in [
            (0x24, "2 inf 7e+00", "ab"),
            (0x04, "3 inf 7e+00", "ab"),
            (0x20, "2 inf 7e+00", "a"),
            (0x3C, "2 1.#INF00 7e+000", "ab"),
        ] {
            let mut mock = Mock::new(pointer);
            mock.options = options;
            let buffer = mock.put(&[b'#'; 64]);
            let format = mock.string("%.0f %f %.0e");
            let mut ints = vec![buffer, format];
            ints.extend(slots(&mut mock, &[F(2.5), F(f64::INFINITY), F(7.0)]));
            let sprintf = by_linker("sprintf", 14).unwrap();
            assert_eq!(mock.call_named(sprintf, &ints), text.len() as i32);
            let written = mock.get(buffer, text.len()).to_vec();
            assert_eq!(String::from_utf8(written).unwrap(), text, "{options:#x}");

            // `%s` of a wide function, with wide text
            let format = mock.put(b"%\0s\0\0\0");
            let value = mock.put(b"a\0b\0\0\0");
            let ints = [buffer, 32, format, value];
            let swprintf = by_linker("_snwprintf", 14).unwrap();
            let length = mock.call_named(swprintf, &ints);
            assert_eq!(length, wide.len() as i32, "{options:#x}");
        }
    }
}
