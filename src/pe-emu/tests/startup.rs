//! The options of `printf` and `scanf` that the start-up code of a program sets, without running that code. The code is
//! that of Visual C++, by each way to build it.

mod support;

use pe_emu::{Arg, Emu, Options};
use support::{BASE32, DATA, Pe, RELOC, TEXT, hex, pe, run, to};

/// Where the options are in the file, those of `printf` and then those of `scanf`.
const PRINT: u64 = DATA + 0x100;
const SCAN: u64 = DATA + 0x108;
/// Two variables that the program has for itself, one after the other.
const OWN: u64 = DATA + 0x110;

/// Code in which `P` and `S` call the functions that return the options of `printf` and of `scanf`, and `A` and `B` those
/// that return the variables of the program.
#[derive(Clone, Copy, Debug)]
struct Shape {
    x64: bool,
    code: &'static str,
}

const DEFAULTS_64: Shape = Shape {
    x64: true,
    code: "4883EC28 P 48830824 S 48830802 4883C428 C3",
};
const DEFAULTS_32: Shape = Shape {
    x64: false,
    code: "P 8B4804 830824 894804 S 8B4804 830802 894804 C3",
};
/// The defaults before Visual Studio 2019 16.2.
const OLD_64: &str = "4883EC28 P 48830804 S 48830802 4883C428 C3";
const OLD_32: &str = "P 8B4804 830804 894804 S 8B4804 830802 894804 C3";
/// A build for debugging.
const DEBUG_64: Shape = Shape {
    x64: true,
    code: "4883EC38 P 4889442420 488B442420 488B00 4883C824 488B4C2420 488901
        S 4889442428 488B442428 488B00 4883C802 488B4C2428 488901 4883C438 C3",
};
const DEBUG_32: Shape = Shape {
    x64: false,
    code: "558BEC 83EC08 P 8945FC 8B45FC 8B08 83C924 8B5004 8B45FC 8908 895004
        S 8945F8 8B4DF8 8B11 83CA02 8B4104 8B4DF8 8911 894104 8BE5 5D C3",
};

/// How the calls get to the functions that return the options.
#[derive(Clone, Copy, PartialEq)]
enum Link {
    Direct,
    /// Through the jumps of an incremental link.
    Jumps,
    /// To functions with a frame.
    Frame,
    /// To what Visual Studio builds for debugging, which calls the debugger and checks the stack.
    Studio,
    /// To what Clang builds with a check of the stack in every function.
    Protected,
    /// To functions that load the address in another way.
    Lea,
}

/// A program with the functions, one after the other, then the two that return the options, the jumps to them and the
/// two that return its own variables.
fn program(shapes: &[Shape], link: Link) -> Pe {
    let x64 = shapes[0].x64;
    let base = if x64 { pe(&[]).x64() } else { pe(&[]) }.base();
    let at = |index: usize| base + TEXT + 0x40 * index as u64;
    let relative = |to: u64, next: u64| (to.wrapping_sub(next) as u32).to_le_bytes();
    let first = if link == Link::Jumps { 14 } else { 12 };

    let mut functions = Vec::new();
    for shape in shapes {
        assert_eq!(shape.x64, x64);
        let start = at(functions.len());
        let mut code = Vec::new();
        for word in shape.code.split_whitespace() {
            let target = match word {
                "P" => at(first),
                "S" => at(first + 1),
                "A" => at(16),
                "B" => at(17),
                _ => {
                    code.extend(hex(word));
                    continue;
                }
            };
            code.push(0xE8);
            code.extend(relative(target, start + code.len() as u64 + 4));
        }
        functions.extend(code.chunks(0x40).map(<[u8]>::to_vec));
    }
    assert!(functions.len() <= 12);
    functions.resize(12, Vec::new());
    let mut relocations = Vec::new();
    let mut returns = |index: usize, variable: u64, link: Link| {
        let (before, after) = match (link, x64) {
            (Link::Frame, true) => ("57", "5F C3"),
            (Link::Frame, false) => ("55 8BEC", "5D C3"),
            (Link::Studio, true) => (
                "55 57 4881ECE8000000 488D6C2420 488D0D00010000 E800010000 90",
                "488DA5C8000000 5F 5D C3",
            ),
            (Link::Studio, false) => (
                "55 8BEC 81ECC0000000 53 56 57 8BFD 33C9 B8CCCCCCCC F3AB B900104000 E800010000 90",
                "5F 5E 5B 81C4C0000000 3BEC E800010000 8BE5 5D C3",
            ),
            (Link::Protected, true) => (
                "4883EC28 488B0500010000 4831E0 4889442420 488B442420 4831E0 488B0D00010000 4839C1 750C",
                "4883C428 C3 CC",
            ),
            (Link::Protected, false) => (
                "55 89E5 50 A100204000 31E8 8945FC 8B45FC 31E8 8B0D00204000 39C1 750A",
                "83C404 5D C3 CC",
            ),
            _ => ("", "C3"),
        };
        let mut code = hex(before);
        if x64 {
            code.extend(hex("488D05"));
            let next = at(index) + code.len() as u64 + 4;
            code.extend(relative(base + variable, next));
        } else {
            code.extend(hex(if link == Link::Lea { "8D05" } else { "B8" }));
            relocations.push((0x40 * index + code.len()) as u16);
            code.extend(((base + variable) as u32).to_le_bytes());
        }
        code.extend(hex(after));
        code
    };
    functions.push(returns(12, PRINT, link));
    functions.push(returns(13, SCAN, link));
    for index in [14, 15] {
        let mut code = vec![0xE9];
        code.extend(relative(at(index - 2), at(index) + 5));
        functions.push(code);
    }
    functions.push(returns(16, OWN, Link::Direct));
    functions.push(returns(17, OWN + 8, Link::Direct));
    Pe {
        x64,
        functions,
        relocations,
        ..Pe::default()
    }
}

/// The options of `printf` and of `scanf`.
fn options(emu: &Emu, base: u64) -> [u64; 2] {
    [PRINT, SCAN].map(|at| variable(emu, base + at))
}

fn variable(emu: &Emu, at: u64) -> u64 {
    let bytes = emu.read(at, 8).expect("mapped");
    u64::from_le_bytes(bytes.try_into().expect("eight bytes"))
}

#[track_caller]
fn assert_options(shapes: &[Shape], link: Link, expected: [u64; 2]) {
    let program = program(shapes, link);
    let what = shapes.iter().map(|shape| shape.code).collect::<Vec<_>>();
    assert_eq!(
        options(&program.emu(), program.base()),
        expected,
        "{what:?}"
    );
}

#[test]
fn the_defaults_are_set_in_every_kind_of_build() {
    use Link::*;
    for link in [Direct, Jumps, Frame, Studio, Protected, Lea] {
        for shape in [DEFAULTS_64, DEFAULTS_32, DEBUG_64, DEBUG_32] {
            assert_options(&[shape], link, [0x24, 0x02]);
        }
    }
}

#[test]
fn a_program_can_be_linked_with_other_options() {
    let x64 = |code| Shape { x64: true, code };
    let x86 = |code| Shape { x64: false, code };
    assert_options(&[x64(OLD_64)], Link::Direct, [0x04, 0x02]);
    assert_options(&[x86(OLD_32)], Link::Direct, [0x04, 0x02]);
    // The ones of `msvcrt.dll`, which come on top of the defaults
    let msvcrt = "4883EC28 P 48830818 S 48830804 33C0 4883C428 C3";
    assert_options(&[x64(msvcrt), DEFAULTS_64], Link::Direct, [0x3C, 0x06]);
    let msvcrt = "P 8B4804 830818 894804 S 8B4804 830804 894804 33C0 C3";
    assert_options(&[DEFAULTS_32, x86(msvcrt)], Link::Direct, [0x3C, 0x06]);
    let standard = "4883EC28 P 48830820 33C0 4883C428 C3";
    assert_options(&[x64(standard), x64(OLD_64)], Link::Direct, [0x24, 0x02]);
    let standard = "P 8B4804 830820 894804 33C0 C3";
    assert_options(&[x86(OLD_32), x86(standard)], Link::Direct, [0x24, 0x02]);
}

#[test]
fn a_function_that_changes_one_option_is_told_by_the_defaults() {
    let x64 = |code| Shape { x64: true, code };
    // Alone, and about another variable
    let standard = "4883EC28 P 48830820 33C0 4883C428 C3";
    assert_options(&[x64(standard)], Link::Direct, [0, 0]);
    let other = "4883EC28 S 48830820 33C0 4883C428 C3";
    assert_options(&[x64(other), x64(OLD_64)], Link::Direct, [0x04, 0x02]);
}

#[test]
fn flags_of_the_program_are_not_options() {
    let x64 = |code| Shape { x64: true, code };
    let x86 = |code| Shape { x64: false, code };
    let old = [x64(OLD_64), x86(OLD_32)];
    // The program sets the bits of the old defaults, those of the new ones, and both in one variable
    let like_old = [
        x64("4883EC28 A 48830804 B 48830802 4883C428 C3"),
        x86("A 8B4804 830804 894804 B 8B4804 830802 894804 C3"),
    ];
    let like_new = [
        x64("4883EC28 A 48830824 B 48830802 4883C428 C3"),
        x86("A 8B4804 830824 894804 B 8B4804 830802 894804 C3"),
    ];
    let in_debug = [
        x64("4883EC38 A 48830824 B 48830802 4883C438 C3"),
        x86("558BEC 83EC08 A 8B08 83C924 8908 B 8B08 83C902 8908 8BE5 5D C3"),
    ];
    let twice = [
        x64("4883EC28 A 48830824 A 48830802 4883C428 C3"),
        x86("A 8B4804 830824 894804 A 8B4804 830802 894804 C3"),
    ];
    // Something that only starts with the variable of `printf`
    let half = [
        x64("4883EC28 P 48830818 B 48830804 33C0 4883C428 C3"),
        x86("P 8B4804 830818 894804 B 8B4804 830804 894804 33C0 C3"),
    ];
    let new = [DEFAULTS_64, DEFAULTS_32];
    for index in [0, 1] {
        let at = |shapes: &[Shape; 2]| shapes[index];
        for (shapes, expected) in [
            ([at(&like_old), at(&new)], 0x24),
            ([at(&new), at(&like_old)], 0x24),
            ([at(&twice), at(&new)], 0x24),
            ([at(&new), at(&twice)], 0x24),
            ([at(&half), at(&new)], 0x24),
            // Nothing but the place tells these
            ([at(&like_new), at(&new)], 0x24),
            ([at(&in_debug), at(&new)], 0x24),
            ([at(&like_old), at(&old)], 0x04),
        ] {
            let program = program(&shapes, Link::Direct);
            let (emu, base) = (program.emu(), program.base());
            assert_eq!(options(&emu, base), [expected, 0x02], "{shapes:?}");
            let own = [OWN, OWN + 8].map(|at| variable(&emu, base + at));
            assert_eq!(own, [0, 0], "{shapes:?}");
        }
    }
}

#[test]
fn a_file_inside_the_data_has_its_own_options() {
    let old = Shape {
        x64: true,
        code: OLD_64,
    };
    let mut program = program(&[old], Link::Direct);
    let mut code = hex("4883EC28");
    for (function, change) in [(16, "48830824"), (17, "48830802")] {
        code.push(0xE8);
        let next = DATA + 0x800 + code.len() as u64 + 4;
        let offset = (TEXT + 0x40 * function).wrapping_sub(next) as u32;
        code.extend(offset.to_le_bytes());
        code.extend(hex(change));
    }
    code.extend(hex("4883C428 C3"));
    program.data.push((0x800, code));
    let (emu, base) = (program.emu(), program.base());
    assert_eq!(options(&emu, base), [0x04, 0x02]);
    assert_eq!(variable(&emu, base + OWN), 0);
}

#[test]
fn a_variable_with_more_than_options_is_another_one() {
    for (at, value, expected) in [
        (PRINT, 0x40, [0x40, 0]),
        (PRINT + 1, 0x01, [0x0100, 0]),
        (PRINT + 7, 0x01, [0x01 << 56, 0]),
        (SCAN, 0x40, [0, 0x40]),
        (SCAN + 7, 0x80, [0, 0x80 << 56]),
    ] {
        let mut program = program(&[DEFAULTS_64], Link::Direct);
        program.data.push(((at - DATA) as usize, vec![value]));
        assert_eq!(options(&program.emu(), program.base()), expected, "{at:#x}");
    }
    // A function counts with all of its variables or not at all
    let more = Shape {
        x64: true,
        code: "4883EC28 P 48830818 B 48830804 33C0 4883C428 C3",
    };
    let mut program = program(&[DEFAULTS_64, more], Link::Direct);
    program.data.push(((OWN + 8 - DATA) as usize, vec![0x40]));
    assert_eq!(options(&program.emu(), program.base()), [0x24, 0x02]);
}

#[test]
fn a_copy_of_the_memory_of_a_program_has_its_options() {
    for (kept, half) in [
        ([0x04, 0x02], "3"),
        ([0x20, 0], "2"),
        ([0, 0x02], "3"),
        ([0x3F, 0x07], "2"),
    ] {
        let mut program = program(&[DEFAULTS_64], Link::Direct);
        for (at, value) in [PRINT, SCAN].into_iter().zip(kept) {
            program.data.push(((at - DATA) as usize, vec![value as u8]));
        }
        let mut emu = program.emu();
        assert_eq!(options(&emu, program.base()), kept);
        assert_eq!(printed(&mut emu)[0], half, "{kept:x?}");
    }
}

#[test]
fn what_clears_an_option_comes_after_the_defaults() {
    let x64 = |code| Shape { x64: true, code };
    let x86 = |code| Shape { x64: false, code };
    let half_up = "4883EC28 P 488320DF 33C0 4883C428 C3";
    assert_options(&[x64(half_up), DEFAULTS_64], Link::Direct, [0x04, 0x02]);
    assert_options(&[DEFAULTS_64, x64(half_up)], Link::Direct, [0x04, 0x02]);
    let half_up = "P 8B4804 8320DF 894804 33C0 C3";
    assert_options(&[x86(half_up), DEFAULTS_32], Link::Jumps, [0x04, 0x02]);
    let iso = "4883EC28 P 488320FB S 488320FD 33C0 4883C428 C3";
    assert_options(&[x64(iso), DEFAULTS_64], Link::Jumps, [0x20, 0]);
    let iso = "P 8B4804 8320FB 894804 S 8B4804 8320FD 894804 33C0 C3";
    assert_options(&[x86(iso), DEFAULTS_32], Link::Direct, [0x20, 0]);
}

#[test]
fn only_the_whole_functions_of_visual_c_count() {
    for code in [
        // Another option, the two in the other order, one more change and one less
        "4883EC28 P 48830840 S 48830802 4883C428 C3",
        "4883EC28 S 48830802 P 48830824 4883C428 C3",
        "4883EC28 P 48830824 S 48830802 P 48830824 4883C428 C3",
        "4883EC28 P 48830824 4883C428 C3",
        // Something else in the function, and one that doesn't end
        "4883EC28 P 48830824 S 48830802 FFC0 4883C428 C3",
        "4883EC28 P 48830824 S 48830802 4883C428",
        // A mask in a register, and a call through one
        "4883EC28 P 480908 S 48830802 4883C428 C3",
        "4883EC28 FFD0 48830824 S 48830802 4883C428 C3",
        // Flags of 32 bits, others further on in a structure, and a longer mask that ends in the same byte
        "4883EC28 P 830824 S 830802 4883C428 C3",
        "4883EC28 P 4883480824 S 4883480802 4883C428 C3",
        "4883EC28 P 48810824010000 S 48830802 4883C428 C3",
    ] {
        assert_options(&[Shape { x64: true, code }], Link::Direct, [0, 0]);
    }
    for code in [
        // The first address doesn't come from a call
        "B800204000 8B4804 830824 894804 S 8B4804 830802 894804 C3",
        // The upper half, and a longer mask
        "P 8B4804 83480424 894804 S 8B4804 83480402 894804 C3",
        "P 8B4804 810824010000 894804 S 8B4804 830802 894804 C3",
    ] {
        assert_options(&[Shape { x64: false, code }], Link::Direct, [0, 0]);
    }
}

#[test]
fn the_options_are_where_the_program_can_write() {
    let program = program(&[DEFAULTS_64], Link::Direct);
    let base = program.base();
    let end = base + DATA + 0x1000;
    // The last place with room for them and one without it, zeros before and after that it can only read, the code, none
    // of the image, and the highest address, where nothing fits
    for (at, expected) in [
        (end - 8, 0x02),
        (end - 4, 0),
        (base + 0x800, 0),
        (base + RELOC + 0x100, 0),
        (base + TEXT, 0),
        (5, 0),
        (u64::MAX, 0),
    ] {
        let mut program = program.clone();
        program.functions[12] = [&[0x48, 0xB8][..], &at.to_le_bytes(), &[0xC3]].concat();
        let mut emu = program.emu();
        assert_eq!(options(&emu, base)[1], expected, "{at:#x}");
        // A function by name doesn't look for them anywhere else
        assert_eq!(printed(&mut emu), ["2", "ab"], "{at:#x}");
    }
}

#[test]
fn a_function_that_returns_options_always_gives_the_same_address() {
    let with = |before: &str, after: &str| {
        let mut program = program(&[DEFAULTS_64], Link::Direct);
        let code = &mut program.functions[12];
        code.splice(..0, hex(before));
        code.pop();
        code.extend(hex(after));
        options(&program.emu(), program.base())
    };
    assert_eq!(with("", "C3"), [0x24, 0x02]);
    // What is at the address, two that depend on a register, one after an interrupt, and one after too much code
    let long = "90".repeat(32);
    for (before, after) in [
        ("", "488B00 C3"),
        ("", "488D8100010000 C3"),
        ("", "488D048D00010000 C3"),
        ("CC", "C3"),
        (&long, "C3"),
    ] {
        assert_eq!(with(before, after), [0, 0], "{before} {after}");
    }
    // In 32 bits, the address can be next to a register
    for (code, expected) in [
        ("8D05 00214000 C3", [0x24, 0x02]),
        ("8D81 00214000 C3", [0, 0]),
        ("8D048D 00214000 C3", [0, 0]),
    ] {
        let mut program = program(&[DEFAULTS_32], Link::Direct);
        program.functions[12] = hex(code);
        assert_eq!(options(&program.emu(), BASE32), expected, "{code}");
    }
}

#[test]
fn the_options_are_found_at_another_base() {
    for (shape, base) in [(DEFAULTS_64, 0x7FF6_1230_0000), (DEFAULTS_32, 0x1234_0000)] {
        let program = program(&[shape], Link::Direct);
        let emu = program.open(Options {
            base: Some(base),
            ..Options::default()
        });
        assert_eq!(options(&emu, base), [0x24, 0x02]);
    }
}

/// What the functions that a name alone gives write for `%.0f` with 2.5, which shows how they round, and for `%s` with a
/// wide text in a wide function, which can take it for a narrow one.
fn printed(emu: &mut Emu) -> [String; 2] {
    let block = emu.alloc(0x40, None, 16).expect("room");
    for (at, text) in [
        (0x10, b"%.0f\0\0"),
        (0x20, b"%\0s\0\0\0"),
        (0x30, b"a\0b\0\0\0"),
    ] {
        emu.write(block + at, text).expect("mapped");
    }
    let half = [
        Arg::Int(block),
        Arg::Int(block + 0x10),
        support::double(2.5),
    ];
    let wide = [block, 8, block + 0x20, block + 0x30].map(Arg::Int);
    [("sprintf", &half[..]), ("_snwprintf", &wide)].map(|(name, args)| {
        emu.write(block, &[0; 0x10]).expect("mapped");
        let function = emu.builtin(name, None).expect("a built-in function");
        run(emu, &to(function, args)).expect("it returns");
        let mut text = emu.read(block, 0x10).expect("mapped");
        text.retain(|&byte| byte != 0);
        String::from_utf8(text).expect("a text")
    })
}

#[test]
fn a_function_by_name_follows_the_options_of_the_program() {
    let with = |x64, code| Shape { x64, code };
    for (shape, expected) in [
        (DEFAULTS_64, ["2", "ab"]),
        (DEFAULTS_32, ["2", "ab"]),
        (with(true, OLD_64), ["3", "ab"]),
        (with(false, OLD_32), ["3", "ab"]),
        // Without any, those of a new Visual Studio
        (with(true, "C3"), ["2", "ab"]),
        (with(false, "C3"), ["2", "ab"]),
    ] {
        let mut emu = program(&[shape], Link::Direct).emu();
        assert_eq!(printed(&mut emu), expected);
    }
    // What the program changes later
    let program = program(&[DEFAULTS_64], Link::Direct);
    let mut emu = program.emu();
    for (options, expected) in [(0x04, ["3", "ab"]), (0x20, ["2", "a"])] {
        emu.write(program.base() + PRINT, &[options])
            .expect("mapped");
        assert_eq!(printed(&mut emu), expected);
    }
}
#[test]
fn the_rounding_is_that_of_the_processor() {
    // Sets `mxcsr` and the control word of the x87, and calls `sprintf` with a value
    let x64 = pe(&[
        "4883EC38 894C2420 0FAE542420 89542424 D96C2424 4C89C1 4C89CA 4C8B442460
        FF542468 4883C438 C3",
    ])
    .x64();
    let x86 = pe(&["0FAE542404 D96C2408 FF742418 FF742418 FF742418 FF742418 FF54242C 83C410 C3"]);
    let texts = [["2", "-2"], ["1", "-2"], ["2", "-1"], ["1", "-1"]];
    for (program, x64) in [(x64, true), (x86, false)] {
        let mut emu = program.emu();
        let sprintf = emu.builtin("sprintf", None).expect("a built-in function");
        let block = emu.alloc(0x40, None, 16).expect("room");
        emu.write(block + 0x20, b"%.0f\0").expect("mapped");
        for (sse, x87) in (0..16).map(|both| (both / 4, both % 4)) {
            // Toward zero when a 32-bit program has two that differ
            let mode = if x64 || sse == x87 { sse } else { 3 };
            for (value, text) in [1.7f64, -1.7].into_iter().zip(texts[mode as usize]) {
                let (control, word) = (0x1F80 | sse << 13, 0x027F | x87 << 10);
                let bits = value.to_bits();
                let mut args = vec![control, word, block, block + 0x20];
                if x64 {
                    args.push(bits);
                } else {
                    args.extend([bits & 0xFFFF_FFFF, bits >> 32]);
                }
                args.push(sprintf);
                let args: Vec<_> = args.into_iter().map(Arg::Int).collect();
                run(&mut emu, &to(program.at(0), &args)).expect("it returns");
                let written = emu.read(block, text.len() as u64 + 1).expect("mapped");
                let expected = format!("{text}\0");
                assert_eq!(written, expected.as_bytes(), "{x64} {sse} {x87} {value}");
            }
        }
    }
}
