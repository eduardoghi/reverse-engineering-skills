//! Calls, replaced functions, faults and states.

mod support;

use pe_emu::{Arg, Call, Conv, Emu, Error, Limits, Options, Ret};
use support::*;

const INT: fn(u64) -> Arg = Arg::Int;

#[test]
fn x86_conventions() {
    let pe = pe(&[
        "8b442404 2b442408 c3",               // cdecl a - b
        "8b442404 2b442408 c20800",           // stdcall a - b
        "8b01 03442404 c20400",               // thiscall [this] + a
        "29d0 29c8 2b442404 2b442408 c20800", // borland a - b - c - [last] - [first pushed]
        "89c8 29d0 2b442404 c20400",          // fastcall a - b - c
    ]);
    let mut emu = pe.emu();
    let pair = [INT(9), INT(4)];
    assert_eq!(value(&mut emu, &to(pe.at(0), &pair)), 5);
    assert_eq!(value(&mut emu, &to(pe.at(1), &pair)), 5);
    let object = emu.alloc(8, None, 16).unwrap();
    emu.write(object, &30u32.to_le_bytes()).unwrap();
    assert_eq!(
        value(
            &mut emu,
            &Call {
                this: Some(object),
                ..to(pe.at(2), &[INT(12)])
            }
        ),
        42
    );
    let five = [INT(100), INT(20), INT(3), INT(7), INT(1)];
    assert_eq!(
        value(
            &mut emu,
            &Call {
                conv: Some(Conv::Borland),
                ..to(pe.at(3), &five)
            }
        ),
        69
    );
    assert_eq!(
        value(
            &mut emu,
            &Call {
                conv: Some(Conv::Fastcall),
                ..to(pe.at(4), &five[..3])
            }
        ),
        77
    );
}

#[test]
fn borland_pushes_from_left_to_right() {
    // The last argument is next to the return address, and the first three are in eax, edx and ecx
    let pe = pe(&[
        "8b442404 c1e004 0b442408 c20800",
        "c1e004 09d0 c1e004 09c8 c3",
    ]);
    let mut emu = pe.emu();
    let three = [INT(1), INT(2), INT(3)];
    let call = Call {
        conv: Some(Conv::Borland),
        ..to(pe.at(1), &three)
    };
    assert_eq!(value(&mut emu, &call), 0x123);
    let args = [INT(0), INT(0), INT(0), INT(1), INT(2)];
    assert_eq!(
        value(
            &mut emu,
            &Call {
                conv: Some(Conv::Borland),
                ..to(pe.at(0), &args)
            }
        ),
        0x21
    );
}

#[test]
fn floats_and_wide_integers_never_take_an_x86_register() {
    // fastcall ecx + edx + [esp+4] with a float and an i64 between the integers
    let pe = pe(&[
        "8d0411 c21000",
        "8b442404 8b542408 c21000",
        "8b44240c c21000",
    ]);
    let mut emu = pe.emu();
    let args = [
        single(1.0),
        INT(3),
        Arg::I64(0x1_0000_0002),
        INT(40),
        INT(5),
    ];
    let call = |index| Call {
        conv: Some(Conv::Fastcall),
        ret: Ret::I64,
        ..to(pe.at(index), &args)
    };
    assert_eq!(value(&mut emu, &call(0)) as u32, 43);
    assert_eq!(value(&mut emu, &call(1)), 0x2_3F80_0000);
    assert_eq!(value(&mut emu, &call(2)) as u32, 1);
}

#[test]
fn x64_arguments_and_float_results() {
    let pe = pe(&[
        "4889c8 4829d0 4c29c0 4c29c8 482b442428 c3",
        "f30f58c1 c3",
        "f20f59c1 c3",
        "4889d0 c3",
    ])
    .x64();
    let mut emu = pe.emu();
    let five: Vec<_> = [100, 1, 2, 3, 4].map(INT).into();
    assert_eq!(value(&mut emu, &to(pe.at(0), &five)), 90);
    let floats = [single(1.5), single(2.25)];
    let sum = Call {
        ret: Ret::F32,
        ..to(pe.at(1), &floats)
    };
    assert_eq!(f64::from_bits(value(&mut emu, &sum)), 3.75);
    let doubles = [double(0.1), double(3.0)];
    let product = Call {
        ret: Ret::F64,
        ..to(pe.at(2), &doubles)
    };
    assert_eq!(f64::from_bits(value(&mut emu, &product)), 0.1 * 3.0);
    // A function with variable arguments finds the float in the integer register
    assert_eq!(
        value(&mut emu, &to(pe.at(3), &[INT(1), double(2.5)])),
        2.5f64.to_bits()
    );
}

#[test]
fn x86_float_result_and_mixed_arguments() {
    let pe = pe(&["d9442404 dc442408 da4c2410 c3", "8b442404 8b542408 c3"]); // (float + double) * int
    let mut emu = pe.emu();
    let args = [single(0.5), double(0.25), INT(8)];
    for ret in [Ret::F64, Ret::F32] {
        assert_eq!(
            f64::from_bits(value(
                &mut emu,
                &Call {
                    ret,
                    ..to(pe.at(0), &args)
                }
            )),
            6.0
        );
    }
    let wide = [Arg::I64(0x1122_3344_5566_7788)];
    assert_eq!(
        value(
            &mut emu,
            &Call {
                ret: Ret::I64,
                ..to(pe.at(1), &wide)
            }
        ),
        0x1122_3344_5566_7788
    );
    assert_eq!(value(&mut emu, &to(pe.at(1), &wide)), 0x5566_7788);
}

#[test]
fn a_narrow_result_drops_what_is_above_it() {
    let programs = [
        pe(&["b8febad0ba ba00000080 c3"]),
        pe(&["48b8febad0ba00000080 c3"]).x64(),
    ];
    for pe in programs {
        let mut emu = pe.emu();
        let at = pe.at(0);
        for (name, seen) in [
            ("bool", 0xFE),
            ("u8", 0xFE),
            ("i8", -2i64 as u64),
            ("u16", 0xBAFE),
            ("i16", -17_666i64 as u64),
            ("u32", 0xBAD0_BAFE),
            ("i32", -1_160_725_762i64 as u64),
            ("u64", 0x8000_0000_BAD0_BAFE),
            ("i64", 0x8000_0000_BAD0_BAFE),
        ] {
            let call = Call {
                ret: Ret::parse(name).unwrap(),
                ..to(at, &[])
            };
            assert_eq!(value(&mut emu, &call), seen, "{name}");
        }
        let whole = value(&mut emu, &to(at, &[]));
        let above = if pe.x64 { 0x8000_0000 << 32 } else { 0 };
        assert_eq!(whole, above | 0xBAD0_BAFE);
        // A replaced function fills the register, and a positive result has no sign to extend
        let ret = Ret::parse("i16").unwrap();
        for given in [0x7FFF, 0xFFFB, -5i64 as u64] {
            emu.stub(at, given, ret, None).unwrap();
            let narrow = Call { ret, ..to(at, &[]) };
            assert_eq!(value(&mut emu, &narrow), given as u16 as i16 as i64 as u64);
            assert_eq!(value(&mut emu, &to(at, &[])) as u32, given as u32);
        }
    }
    for name in [
        "", "i", "u", "i7", "u128", "int8", "f16", "ptr", "void", "é8",
    ] {
        assert!(Ret::parse(name).is_none(), "{name}");
    }
}

#[test]
fn an_integer_has_to_fit_the_program() {
    let pe = pe(&["8b442404 c3"]);
    let mut emu = pe.emu();
    for (given, seen) in [
        (u64::MAX, 0xFFFF_FFFF),
        (0xFFFF_FFFF, 0xFFFF_FFFF),
        (0x8000_0000u64.wrapping_neg(), 0x8000_0000),
    ] {
        assert_eq!(value(&mut emu, &to(pe.at(0), &[INT(given)])), seen);
    }
    for given in [0x1_0000_0000, 0x8000_0001u64.wrapping_neg(), 1 << 63] {
        has(
            &refusal(run(&mut emu, &to(pe.at(0), &[INT(given)]))),
            "doesn't fit in 32 bits",
        );
    }
    has(
        &refusal(run(&mut emu, &to(0x1_0040_1000, &[]))),
        "not an address of a 32-bit program",
    );
    let many = vec![INT(0); 1025];
    has(
        &refusal(run(&mut emu, &to(pe.at(0), &many))),
        "at most 1024 arguments",
    );
    assert_eq!(value(&mut emu, &to(pe.at(0), &many[..1024])), 0);
}

#[test]
fn a_preserved_register_that_changed_is_reported() {
    let pe = pe(&[
        "bb01000000 c3",
        "be01000000 c3",
        "bf01000000 c3",
        "bd01000000 c3",
    ]);
    let mut emu = pe.emu();
    for (index, name) in ["(ebx)", "(esi)", "(edi)", "(ebp)"].iter().enumerate() {
        has(
            &fault(&mut emu, &to(pe.at(index), &[])),
            &format!("changed a register it must preserve {name}"),
        );
    }
    let pe = support::pe(&["4d31ff c3", "660fefff c3", "660fefed c3", "31db 31f6 c3"]).x64();
    let mut emu = pe.emu();
    has(&fault(&mut emu, &to(pe.at(0), &[])), "must preserve (r15)");
    has(&fault(&mut emu, &to(pe.at(1), &[])), "must preserve (xmm7)");
    assert!(run(&mut emu, &to(pe.at(2), &[])).is_ok());
    has(
        &fault(&mut emu, &to(pe.at(3), &[])),
        "must preserve (rbx, rsi)",
    );
}

#[test]
fn an_unbalanced_stack_is_reported() {
    let pe = pe(&["c20400", "c20800", "c3"]);
    let mut emu = pe.emu();
    let args = [INT(1), INT(2)];
    let text = fault(&mut emu, &to(pe.at(0), &args));
    has(
        &text,
        "left the stack +4 bytes off, check the arguments and the convention",
    );
    assert!(run(&mut emu, &to(pe.at(0), &args[..1])).is_ok());
    assert!(run(&mut emu, &to(pe.at(1), &args)).is_ok());
    assert!(run(&mut emu, &to(pe.at(2), &args)).is_ok());
    let borland = Call {
        conv: Some(Conv::Borland),
        ..to(pe.at(1), &args)
    };
    has(&fault(&mut emu, &borland), "+8 bytes off");
    let pe = support::pe(&["c20800"]).x64();
    has(&fault(&mut pe.emu(), &to(pe.at(0), &args)), "+8 bytes off");
}

#[test]
fn a_relocated_image_uses_its_new_addresses() {
    let mut pe = pe(&["a100204000 c3"]); // mov eax, [0x402000]
    pe.relocations = vec![1];
    let mut emu = pe.open(Options {
        base: Some(0x1000_0000),
        ..Options::default()
    });
    assert_eq!(emu.base(), 0x1000_0000);
    emu.write(emu.base() + DATA, &77u32.to_le_bytes()).unwrap();
    assert_eq!(value(&mut emu, &to(0x1000_1000, &[])), 77);

    let mut pe = support::pe(&["48b80020004001000000 488b00 c3"]).x64();
    pe.relocations = vec![2];
    let mut emu = pe.open(Options {
        base: Some(0x7FF6_1234_0000),
        ..Options::default()
    });
    emu.write(emu.base() + DATA, &77u64.to_le_bytes()).unwrap();
    let at = emu.base() + TEXT;
    assert_eq!(value(&mut emu, &to(at, &[])), 77);
}

#[test]
fn an_image_can_be_anywhere_in_its_address_space() {
    // The code returns its own address
    for base in [
        0x1_0000,
        0x6FFF_0000,
        0x7FFE_0000,
        0x7FFF_0000,
        0xEFFF_0000,
        0xFFFE_0000,
    ] {
        let mut pe = pe(&["e800000000 58 83e805 c3", "e8bbffffff 83c004 c3"]);
        pe.base = Some(base);
        let mut emu = pe.emu();
        assert_eq!(value(&mut emu, &to(pe.at(0), &[])), pe.at(0), "{base:#x}");
        // The jump to the harness reaches it from everywhere
        emu.stub(pe.at(0), 38, Ret::Int, None).unwrap();
        assert_eq!(value(&mut emu, &to(pe.at(1), &[])), 42, "{base:#x}");
        // A program below 2 GiB doesn't get addresses above it
        let limit = if base < 0x7FFF_0000 {
            0x7FFF_0000
        } else {
            1 << 32
        };
        assert!(emu.teb() < limit && emu.heap() + (16 << 20) <= limit);
        let traced = run(
            &mut emu,
            &Call {
                trace: true,
                ..to(pe.at(1), &[])
            },
        )
        .unwrap();
        assert_eq!(traced.trace.unwrap().entries, [pe.at(0)], "{base:#x}");
    }
    for base in [0x1_0000, 0x1_4000_0000, 0x7FF6_1234_0000, 0x7FFF_FFFE_0000] {
        let mut pe = pe(&[
            "488d05f9ffffff c3",
            "4883ec28 e8b7ffffff 4883c02a 4883ec28 4883c450 c3",
        ])
        .x64();
        pe.base = Some(base);
        let mut emu = pe.emu();
        assert_eq!(value(&mut emu, &to(pe.at(0), &[])), pe.at(0), "{base:#x}");
        emu.stub(pe.at(0), 0, Ret::Int, None).unwrap();
        assert_eq!(value(&mut emu, &to(pe.at(1), &[])), 42, "{base:#x}");
    }
}

#[test]
fn a_heap_that_only_fits_past_2_gib_goes_there() {
    let pe = pe(&["c3"]);
    let (heap, half) = (0x7800_0000, 0x7FFF_0000);
    let mut options = Options {
        heap,
        ..Options::default()
    };
    options.limits.memory = 1 << 32;
    let mut emu = pe.open(options);
    assert!(emu.heap() > pe.at(0) && emu.heap() < half);
    assert!(emu.heap() + heap > half);
    run(&mut emu, &to(pe.at(0), &[])).unwrap();
}

#[test]
fn a_heap_that_would_cross_2_gib_goes_before_the_image() {
    // After the image it would start at 0x70200000
    let mut pe = pe(&["c3"]);
    pe.base = Some(0x6000_0000);
    let mut emu = pe.open(Options {
        heap: 0x1000_0000,
        ..Options::default()
    });
    assert!(emu.heap() + 0x1000_0000 < pe.at(0));
    run(&mut emu, &to(pe.at(0), &[])).unwrap();
}

#[test]
fn the_same_file_gives_the_same_addresses() {
    let pe = pe(&["c3"]);
    let (a, b) = (pe.emu(), pe.emu());
    assert_eq!((a.teb(), a.heap()), (b.teb(), b.heap()));
    assert_eq!((a.teb(), a.heap()), (0x1012_0000 + 0xC_0000, 0x1020_0000));
    let emu = pe.x64().emu();
    assert_eq!(
        (emu.teb(), emu.heap()),
        (0x1_5012_0000 + 0xC_0000, 0x1_5020_0000)
    );
}

#[test]
fn the_stack_is_aligned_as_compilers_expect() {
    // The low bits of the stack pointer, where the return address is
    for (x64, code, low) in [
        (false, "89e0 83e00f c3", 0xC),
        (true, "4889e0 83e00f c3", 8),
    ] {
        let mut pe = pe(&[code]);
        pe.x64 = x64;
        let mut emu = pe.emu();
        for count in 0..7 {
            let args = vec![INT(0); count];
            assert_eq!(
                value(&mut emu, &to(pe.at(0), &args)),
                low,
                "{count} arguments, x64 {x64}"
            );
        }
    }
}

// Processor state

#[test]
fn an_exception_frame_goes_through_fs() {
    // push -1, push handler, push fs:[0], mov fs:[0] = esp, read it back, unlink
    let pe = pe(&[
        "6aff 6811111111 64ff3500000000 64892500000000 64a100000000 29e0 648f0500000000 83c408 c3",
    ]);
    let mut emu = pe.emu();
    for _ in 0..2 {
        assert_eq!(value(&mut emu, &to(pe.at(0), &[])), 0);
    }
    assert_eq!(dword(&emu, emu.teb()), 0xFFFF_FFFF);
}

#[test]
fn segment_registers_can_be_saved_and_loaded() {
    // push ds, pop es, push fs, pop fs, push ss, pop ss, and then the thread block still answers
    let pe = pe(&["1e 07 0fa0 0fa1 16 17 64a118000000 c3"]);
    let mut emu = pe.emu();
    for _ in 0..2 {
        assert_eq!(value(&mut emu, &to(pe.at(0), &[])), emu.teb());
    }
}

#[test]
fn the_thread_block_is_there_on_both() {
    // mov rax, gs:[0x30], and then the bounds of the stack
    let pe = pe(&[
        "65488b042530000000 c3",
        "65488b042508000000 4829e0 c3",
        "4889e0 65482b042510000000 c3",
    ])
    .x64();
    let mut emu = pe.emu();
    assert_eq!(value(&mut emu, &to(pe.at(0), &[])), emu.teb());
    for index in [1, 2] {
        assert!((1..=0x10_0000).contains(&value(&mut emu, &to(pe.at(index), &[]))));
    }
}

#[test]
fn static_thread_variables_come_from_their_template() {
    for x64 in [false, true] {
        let code = if x64 {
            "65488b042558000000 488b00 8b4004 c3"
        } else {
            "64a12c000000 8b00 8b4004 c3"
        };
        let mut pe = pe(&[code]);
        pe.x64 = x64;
        let word = |v: u64| v.to_le_bytes()[..if x64 { 8 } else { 4 }].to_vec();
        let (template, index) = (pe.base() + DATA + 0x100, pe.base() + DATA + 0x140);
        let directory: Vec<u8> = [template, template + 8, index, 0]
            .into_iter()
            .flat_map(word)
            .collect();
        let pe = Pe {
            tls: Some((DATA as u32, 24)),
            ..pe
        }
        .data(0, &directory)
        .data(if x64 { 32 } else { 16 }, &0x20u32.to_le_bytes())
        .data(0x100, &[1, 0, 0, 0, 99, 0, 0, 0])
        .data(0x140, &[7]);
        let mut emu = pe.emu();
        assert_eq!(value(&mut emu, &to(pe.at(0), &[])), 99, "x64 {x64}");
        assert_eq!(dword(&emu, index), 0);
        // The copy of the thread is not the template
        assert!(emu.place_name(emu.heap() + 0x1004).starts_with("tls+0x4"));
    }
}

#[test]
fn the_x87_control_word_sets_the_precision() {
    // 1/3 after saving and loading the control word, as a conversion from float to integer does
    let pe = pe(&["83ec04 d93c24 d92c24 d9e8 db442408 def9 83c404 c3"]);
    for (word, digits) in [(0x027F, 1.0 / 3.0), (0x007F, f64::from(1.0f32 / 3.0))] {
        let mut emu = pe.open(Options {
            fpcw: word,
            ..Options::default()
        });
        let args = [INT(3)];
        let call = to(pe.at(0), &args);
        assert_eq!(
            f64::from_bits(value(
                &mut emu,
                &Call {
                    ret: Ret::F64,
                    ..call
                }
            )),
            digits,
            "{word:#x}"
        );
    }
}

#[test]
fn every_call_starts_from_the_same_processor() {
    // The first function leaves the direction flag, the control words and the x87 stack changed
    let pe = pe(&[
        "fd 6a00 d92c24 c70424801f0000 800c2440 0fae1424 58 d9e8 d9e8 c3", // std, fldcw 0, ldmxcsr 0x1FC0, two fld1
        "9c 58 c3",                                                        // eflags
        "83ec1c d93424 0fb70424 0fb7542408 c1e210 09d0 83c41c c3",         // control and tag words
        "50 0fae1c24 58 c3",                                               // mxcsr
        "89c8 c3",                                                         // ecx, which nobody set
    ]);
    let mut emu = pe.emu();
    for _ in 0..2 {
        assert_eq!(value(&mut emu, &to(pe.at(1), &[])), 0x202);
        assert_eq!(value(&mut emu, &to(pe.at(2), &[])), 0xFFFF_027F);
        assert_eq!(value(&mut emu, &to(pe.at(3), &[])), 0x1F80);
        assert_eq!(value(&mut emu, &to(pe.at(4), &[])), 0xBAD0_BAD0);
        assert!(run(&mut emu, &to(pe.at(0), &[])).is_ok());
    }
}

#[test]
fn every_call_starts_from_the_same_stack() {
    // They return a local that nobody wrote and then store the argument in it, the second one 64 KiB further down and
    // the fourth one 8 KiB. The third one returns its second argument, or the fifth one in 64 bits. The last one, called
    // with one argument, returns what is in the place where a call with five had one of them
    let x86 = pe(&[
        "83ec08 8b0424 8b4c240c 890c24 83c408 c3",
        "8b84240000ffff 8b4c2404 898c240000ffff c3",
        "8b442408 c3",
        "8b842400e0ffff 8b4c2404 898c2400e0ffff c3",
        "89e0 c3",
        "8b4424fc c3",
    ]);
    let x64 = pe(&[
        "4883ec08 8b0424 890c24 4883c408 c3",
        "8b84240000ffff 898c240000ffff c3",
        "8b442428 c3",
        "8b842400e0ffff 898c2400e0ffff c3",
        "4889e0 c3",
        "8b442418 c3",
    ])
    .x64();
    for pe in [x86, x64] {
        let several = [INT(1), INT(2), INT(3), INT(4), INT(5)];
        let missing = |emu: &mut Emu| value(emu, &to(pe.at(2), &[INT(1)])) as u32;
        let left = |emu: &mut Emu| value(emu, &to(pe.at(5), &[INT(1)])) as u32;
        // The first call of all, with its arguments in a page above the one that it reaches
        let mut emu = pe.emu();
        value(&mut emu, &to(pe.at(1), &several));
        assert_eq!(left(&mut emu), 0xCCCC_CCCC);
        let mut emu = pe.emu();
        for index in [0, 0, 1, 0, 1, 1, 0, 0, 3, 3, 0, 3, 1, 3] {
            for argument in [5, 6] {
                let args = [INT(argument)];
                let returned = value(&mut emu, &to(pe.at(index), &args));
                assert_eq!(returned as u32, 0xCCCC_CCCC);
            }
            let expected = if pe.x64 { 5 } else { 2 };
            assert_eq!(value(&mut emu, &to(pe.at(2), &several)), expected);
            assert_eq!(left(&mut emu), 0xCCCC_CCCC);
            assert_eq!(missing(&mut emu), 0xCCCC_CCCC);
            value(&mut emu, &to(pe.at(1), &several));
            assert_eq!(left(&mut emu), 0xCCCC_CCCC);
        }
        // What the client writes there goes away too, far from what the program used
        let stack = value(&mut emu, &to(pe.at(4), &[]));
        let place = stack - 0x4_0000;
        emu.write(place, &[1; 4]).unwrap();
        assert_eq!(value(&mut emu, &to(pe.at(4), &[])), stack);
        assert_eq!(dword(&emu, place), 0xCCCC_CCCC);
    }
}

// Replaced functions

const ONE_THEN_CALL: [&str; 2] = ["e83b000000 40 c3", "b801000000 c3"]; // f0 = f1() + 1
const ONE_THEN_CALL_64: [&str; 2] = ["4883ec28 e837000000 ffc0 4883c428 c3", "b801000000 c3"];

#[test]
fn code_written_after_it_ran_takes_effect() {
    let pe = pe(&ONE_THEN_CALL);
    let mut emu = pe.emu();
    assert_eq!(value(&mut emu, &to(pe.at(0), &[])), 2);
    emu.write(pe.at(1), &hex("b809000000c3")).unwrap();
    assert_eq!(value(&mut emu, &to(pe.at(0), &[])), 10);
}

#[test]
fn code_with_the_same_size_is_counted_again() {
    let pe = pe(&["b801000000 c3"]);
    let mut emu = pe.emu();
    for (code, result, instructions) in [
        ("b801000000", 1, 2),
        ("31c0 40 40 40", 3, 5),
        ("b807000000", 7, 2),
    ] {
        emu.write(pe.at(0), &hex(code)).unwrap();
        let returned = run(&mut emu, &to(pe.at(0), &[])).unwrap();
        assert_eq!(
            (returned.value, returned.instructions),
            (result, instructions)
        );
    }
}

#[test]
fn a_stub_returns_a_constant_and_counts() {
    for x64 in [false, true] {
        let mut pe = pe(if x64 {
            &ONE_THEN_CALL_64
        } else {
            &ONE_THEN_CALL
        });
        pe.x64 = x64;
        let mut emu = pe.emu();
        emu.stub(pe.at(1), 40, Ret::Int, None).unwrap();
        for _ in 0..2 {
            assert_eq!(value(&mut emu, &to(pe.at(0), &[])) as u32, 41);
        }
        assert_eq!(emu.stub_calls(pe.at(1)).unwrap(), 2);
        // The same function can get another value, and the count starts again
        emu.stub(pe.at(1), 50, Ret::Int, None).unwrap();
        assert_eq!(value(&mut emu, &to(pe.at(0), &[])) as u32, 51);
        assert_eq!(emu.stub_calls(pe.at(1)).unwrap(), 1);
        assert_eq!(emu.stubbed().unwrap(), [(format!("{:#x}", pe.at(1)), 1)]);
        has(&refusal(emu.stub_calls(pe.at(0))), "has no stub");
    }
}

#[test]
fn a_result_has_to_fit_its_type() {
    let narrow = Ret::Sized {
        bits: 8,
        signed: false,
    };
    for x64 in [false, true] {
        let mut pe = pe(if x64 {
            &ONE_THEN_CALL_64
        } else {
            &ONE_THEN_CALL
        });
        pe.x64 = x64;
        let mut emu = pe.emu();
        let min = i64::from(i32::MIN) as u64;
        let mut cases = vec![
            (narrow, 0xFF, true),
            (narrow, 0x100, false),
            (narrow, -0x80_i64 as u64, true),
            (narrow, -0x81_i64 as u64, false),
            (Ret::I64, 1 << 32, true),
            (Ret::Int, u32::MAX.into(), true),
            (Ret::Int, min, true),
            (Ret::Int, 1 << 32, x64),
            (Ret::Int, min - 1, x64),
        ];
        cases.push((Ret::F64, 1f64.to_bits(), true));
        for (ret, value, fits) in cases {
            let stub = emu.stub(pe.at(1), value, ret, None);
            let mut other = pe.emu();
            other.on(pe.at(1), 1, ret, None).unwrap();
            let handled = other.call(&to(pe.at(0), &[]), &mut |_, _, _| Ok(value));
            if fits {
                stub.unwrap();
                handled.unwrap();
                continue;
            }
            let bits = if ret == narrow { 8 } else { 32 };
            let text = format!("{value:#x} doesn't fit in a result of {bits} bits");
            assert_eq!(refusal(stub), text);
            assert_eq!(
                refusal(handled),
                format!("the handler of {:#x} gave no result, {text}", pe.at(1))
            );
        }
    }
}

#[test]
fn a_stub_can_return_every_kind() {
    for x64 in [false, true] {
        let mut pe = pe(&["b801000000 c3"]);
        pe.x64 = x64;
        let mut emu = pe.emu();
        for (ret, bits, seen) in [
            (Ret::I64, 0x1122_3344_5566_7788, 0x1122_3344_5566_7788),
            (Ret::F64, 0.1f64.to_bits(), 0.1f64.to_bits()),
            (
                Ret::F32,
                0.1f32.to_bits().into(),
                f64::from(0.1f32).to_bits(),
            ),
        ] {
            emu.stub(pe.at(0), bits, ret, None).unwrap();
            assert_eq!(
                value(
                    &mut emu,
                    &Call {
                        ret,
                        ..to(pe.at(0), &[])
                    }
                ),
                seen,
                "{ret:?} x64 {x64}"
            );
        }
    }
}

#[test]
fn a_handler_pops_what_the_function_pops() {
    let pe = pe(&["6a05 6a07 e837000000 c3", "8b442404 c20800"]);
    let mut emu = pe.emu();
    emu.on(pe.at(1), 3, Ret::Int, None).unwrap();
    let mut asked = Vec::new();
    let returned = emu.call(&to(pe.at(0), &[]), &mut |emu, handler, sp| {
        asked.push(handler);
        Ok(u64::from(dword(emu, sp + 4)) * 10 + u64::from(dword(emu, sp + 8)))
    });
    assert_eq!(returned.unwrap().value, 75);
    assert_eq!(asked, [3]);
}

#[test]
fn the_bytes_to_pop_come_from_a_reachable_ret() {
    // A branch over a jump table that doesn't decode to a ret, and a function that never returns
    let pe = pe(&[
        "85c0 7402 eb03 c20c00 90 90 90 ebf6",
        "ebfe",
        "ff2500204000",
        "c20400",
        // A call that doesn't come back, and an instruction that never goes on
        "e800000000",
        "0f0b c20c00",
        "ce c20400",
        "7405 cd29 c20c00 c20400",
    ]);
    let mut emu = pe.emu();
    emu.on(pe.at(0), 1, Ret::Int, None).unwrap();
    assert!(
        emu.call(&to(pe.at(0), &[INT(1), INT(2), INT(3)]), &mut |_, _, _| Ok(
            0
        ))
        .is_ok()
    );
    let text = emu
        .call(&to(pe.at(0), &[INT(1)]), &mut |_, _, _| Ok(0))
        .unwrap_err()
        .to_string();
    has(&text, "left the stack +12 bytes off");
    for index in [1, 2, 4, 5] {
        has(
            &refusal(emu.on(pe.at(index), 1, Ret::Int, None)),
            "no ret found from",
        );
        emu.on(pe.at(index), 1, Ret::Int, Some(4)).unwrap();
        assert!(
            emu.call(&to(pe.at(index), &[INT(1)]), &mut |_, _, _| Ok(0))
                .is_ok()
        );
    }
    // A stub over a function that already has one keeps the count of the original
    for _ in 0..2 {
        emu.stub(pe.at(3), 5, Ret::Int, None).unwrap();
        assert_eq!(value(&mut emu, &to(pe.at(3), &[INT(1)])), 5);
    }
    has(&fault(&mut emu, &to(pe.at(3), &[])), "+4 bytes off");
    // A test of the overflow flag goes on, and nothing comes back from another interrupt
    for index in [6, 7] {
        emu.stub(pe.at(index), 5, Ret::Int, None).unwrap();
        assert_eq!(value(&mut emu, &to(pe.at(index), &[INT(1)])), 5);
    }
}

#[test]
fn imports_stop_the_run_until_they_have_a_handler() {
    for (x64, code) in [
        (false, "ff1500244000 c3"),
        (true, "4883ec28 ff15f6130000 4883c428 c3"),
    ] {
        let mut pe = pe(&[code]).imports("Ext.dll", &["Magic", "Other"]);
        pe.x64 = x64;
        let mut emu = pe.emu();
        let text = fault(&mut emu, &to(pe.at(0), &[]));
        let back = pe.at(0) + if x64 { 10 } else { 6 };
        let size = if x64 {
            ""
        } else {
            ", as ext.dll!Magic@N when it removes N bytes of arguments"
        };
        assert_eq!(
            text,
            format!(
                "import ext.dll!Magic was called from {back:#x}, give it a value with --stub or a handler with emu.on{size}, running {:#x}",
                pe.at(0)
            )
        );
        // The functions of x64 leave their arguments to the caller
        let plain = emu.on("EXT.dll!magic", 1, Ret::Int, None);
        if x64 {
            plain.unwrap();
        } else {
            has(
                &refusal(plain),
                "say how many bytes of arguments EXT.dll!magic removes, as in EXT.dll!magic@8",
            );
            emu.on("EXT.dll!magic@0", 1, Ret::Int, None).unwrap();
        }
        let returned = emu
            .call(&to(pe.at(0), &[]), &mut |_, _, _| Ok(1234))
            .unwrap();
        assert_eq!(returned.value, 1234);
        has(
            &refusal(emu.on("ext.dll!None", 1, Ret::Int, None)),
            "doesn't import ext.dll!None",
        );
        let slots = [
            ("ext.dll!Magic".to_string(), 0x400),
            ("ext.dll!Other".into(), if x64 { 0x408 } else { 0x404 }),
        ];
        assert_eq!(
            emu.import_names(),
            slots.map(|(name, at)| (name, pe.base() + DATA + at))
        );
    }
}

#[test]
fn the_data_of_another_file_is_named_when_the_code_reads_it() {
    // f0 returns the dword that the import points to, f1 stores there and f2 calls it. f3 reads it with `blsi`, which
    // runs outside the emulator, and f4 reads a field that is far from the start
    let x86 = [
        "a100244000 8b00 c3",
        "a100244000 c70007000000 c3",
        "ff1500244000 c3",
        "a100244000 c4e278f318 c3",
        "a100244000 8b8000090000 c3",
    ];
    let x64 = [
        "488b05f9130000 8b00 c3",
        "488b05b9130000 c70007000000 c3",
        "4883ec28 ff1576130000 4883c428 c3",
        "488b0539130000 c4e278f318 c3",
        "488b05f9120000 8b8000090000 c3",
    ];
    for pe in [pe(&x86), pe(&x64).x64()] {
        let pe = pe.imports("ext.dll", &["Table", "Other"]);
        let mut emu = pe.emu();
        let (slot, word) = (pe.base() + DATA + 0x400, if pe.x64 { 8 } else { 4 });
        let place = |emu: &Emu, slot| {
            let mut raw = [0; 8];
            raw[..word].copy_from_slice(&emu.read(slot, word as u64).unwrap());
            u64::from_le_bytes(raw)
        };
        let (table, other) = (place(&emu, slot), place(&emu, slot + word as u64));
        // Also after the code went there
        for index in [0, 0, 1, 1, 2, 3, 0, 1] {
            let text = fault(&mut emu, &to(pe.at(index), &[]));
            let what = ["read", "write", "call", "read"][index];
            if what == "call" {
                has(&text, "import ext.dll!Table was called from");
                continue;
            }
            has(
                &text,
                &format!("{what} of 4 bytes at {table:#x}, the import ext.dll!Table, in 0x"),
            );
            has(
                &text,
                &format!("so write the address of a block with its value to {slot:#x}\n"),
            );
        }
        // The register that the code reads from says which import it is, also where another one or none has its room
        for (import, name, at) in [(table, "Table", slot), (other, "Other", slot + word as u64)] {
            emu.write(slot, &import.to_le_bytes()[..word]).unwrap();
            let text = fault(&mut emu, &to(pe.at(4), &[]));
            has(
                &text,
                &format!(
                    "read of 4 bytes at {:#x}, the import ext.dll!{name}, in 0x",
                    import + 0x900
                ),
            );
            has(&text, &format!("with its value to {at:#x}\n"));
        }
        // A field after the start is still that import, and so is one before it, as in a class of Delphi. The first of
        // them is where the program calls when it takes a method from there
        for field in [4, 0x280, -0x38_i64] {
            let field = other.wrapping_add_signed(field);
            emu.write(slot, &field.to_le_bytes()[..word]).unwrap();
            has(
                &fault(&mut emu, &to(pe.at(0), &[])),
                &format!("at {field:#x}, the import ext.dll!Other, in 0x"),
            );
        }
        // What isn't its first byte can't be called, and neither a built-in function nor the client reads anything
        emu.write(slot, &(table + 2).to_le_bytes()[..word]).unwrap();
        let text = fault(&mut emu, &to(pe.at(2), &[]));
        has(
            &text,
            &format!("at {:#x}, the import ext.dll!Table, in", table + 2),
        );
        assert!(!text.contains("it is data"), "{text}");
        let strlen = emu.builtin("strlen", None).unwrap();
        has(
            &fault(&mut emu, &to(strlen, &[INT(table + 3)])),
            &format!(
                "strlen got the import ext.dll!Table as data, so write the address of a block with its value to {slot:#x}, called from"
            ),
        );
        let missing = |size| {
            format!(
                "{size:#x} bytes at {table:#x} are not all mapped, they stand for the import ext.dll!Table, which has its pointer at {slot:#x}"
            )
        };
        assert_eq!(refusal(emu.read(table, 16)), missing(16));
        assert_eq!(refusal(emu.write(table, &[1, 2])), missing(2));
        let block = emu.alloc(4, None, 16).unwrap();
        emu.write(block, &[42]).unwrap();
        emu.write(slot, &block.to_le_bytes()[..word]).unwrap();
        assert_eq!(value(&mut emu, &to(pe.at(0), &[])), 42);
    }
}

#[test]
fn an_import_can_get_its_function_after_the_program_kept_its_address() {
    // f0 copies the pointer to a global, and f1 calls what the global has
    let x86 = pe(&["a104244000 a310204000 c3", "ff1510204000 c3"]);
    let x64 = pe(&[
        "488b0501140000 48890502100000 c3",
        "4883ec28 ff15c60f0000 4883c428 c3",
    ]);
    for pe in [x86, x64.x64()] {
        let pe = pe.imports("ext.dll", &["First", "Get"]);
        let mut emu = pe.emu();
        run(&mut emu, &to(pe.at(0), &[])).unwrap();
        for _ in 0..2 {
            has(
                &fault(&mut emu, &to(pe.at(1), &[])),
                "import ext.dll!Get was called from",
            );
        }
        emu.on("ext.dll!Get@0", 1, Ret::Int, None).unwrap();
        let call = to(pe.at(1), &[]);
        let returned = emu
            .call(&call, &mut |_, handler, _| Ok(40 + handler))
            .unwrap();
        assert_eq!(returned.value, 41);
        // There was no function at the address, so the client gets the handler too
        let word = if pe.x64 { 8 } else { 4 };
        let kept = emu.read(pe.base() + DATA + 0x10, word).unwrap();
        let kept = kept
            .iter()
            .rev()
            .fold(0, |all, &byte| all << 8 | u64::from(byte));
        let returned = emu
            .call(&to(kept, &[]), &mut |_, handler, _| Ok(50 + handler))
            .unwrap();
        assert_eq!(returned.value, 51);
        emu.stub("ext.dll!Get@0", 7, Ret::Int, None).unwrap();
        assert_eq!(value(&mut emu, &call), 7);
        assert_eq!(emu.stub_calls("ext.dll!Get").unwrap(), 1);
        // It stays the function of that import, whatever the program does with the pointers
        emu.stub("ext.dll!First@0", 8, Ret::Int, None).unwrap();
        let first = pe.base() + DATA + 0x400;
        let pointer = emu.read(first, word).unwrap();
        emu.write(first + word, &pointer).unwrap();
        assert_eq!(value(&mut emu, &call), 7);
        run(&mut emu, &to(pe.at(0), &[])).unwrap();
        assert_eq!(value(&mut emu, &call), 8);
    }
}

#[test]
fn a_copy_of_the_pointer_to_a_built_in_function_follows_what_replaces_it() {
    // f0 copies the pointer to a global, and f1 calls what the global has
    let x86 = pe(&["a100244000 a310204000 c3", "ff1510204000 c3"]);
    let x64 = pe(&[
        "488b05f9130000 48890502100000 c3",
        "4883ec28 ff15c60f0000 4883c428 c3",
    ]);
    for pe in [x86, x64.x64()] {
        let pe = pe.imports("msvcrt.dll", &["rand", "rand"]);
        let mut emu = pe.emu();
        let call = to(pe.at(1), &[]);
        run(&mut emu, &to(pe.at(0), &[])).unwrap();
        // The first number of the C library without a seed
        assert_eq!(value(&mut emu, &call), 41);
        emu.stub("msvcrt.dll!rand", 7, Ret::Int, None).unwrap();
        assert_eq!(value(&mut emu, &call), 7);
        emu.on("msvcrt.dll!rand", 1, Ret::Int, None).unwrap();
        let returned = emu.call(&call, &mut |_, _, _| Ok(5)).unwrap();
        assert_eq!(returned.value, 5);
        emu.on_builtin("msvcrt.dll!rand", "rand", None).unwrap();
        assert_eq!(value(&mut emu, &call), 18467);
    }
}

#[test]
fn a_handler_can_call_the_function_that_it_replaced() {
    // f0 calls the import
    let x64 = pe(&["4883ec28 ff15f6130000 4883c428 c3"]).x64();
    for pe in [pe(&["ff1500244000 c3"]), x64] {
        let pe = pe.imports("msvcrt.dll", &["rand"]);
        let mut emu = pe.emu();
        let word = if pe.x64 { 8 } else { 4 };
        let mut first = emu.read(pe.base() + DATA + 0x400, word).unwrap();
        first.resize(8, 0);
        let first = u64::from_le_bytes(first.try_into().unwrap());
        emu.on("msvcrt.dll!rand", 1, Ret::Int, None).unwrap();
        let mut handler = |emu: &mut Emu, _: u64, _: u64| {
            let inner = emu.call(&to(first, &[]), &mut |_, _, _| panic!("not the handler"))?;
            Ok(inner.value + 1000)
        };
        for expected in [1041, 19467] {
            let returned = emu.call(&to(pe.at(0), &[]), &mut handler).unwrap();
            assert_eq!(returned.value, expected);
        }
    }
}

#[test]
fn a_comparator_that_was_an_import_follows_what_replaced_it() {
    for (dll, name) in [("msvcrt.dll", "_stricmp"), ("ext.dll", "Compare")] {
        for pe in [pe(&["c3"]), pe(&["c3"]).x64()] {
            let mut emu = pe.clone().imports(dll, &[name]).emu();
            let word = if pe.x64 { 8 } else { 4 };
            let mut first = emu.read(pe.base() + DATA + 0x400, word).unwrap();
            first.resize(8, 0);
            let first = u64::from_le_bytes(first.try_into().unwrap());
            let block = emu.alloc(12, None, 16).unwrap();
            emu.write(block, b"c\0\0\0a\0\0\0b\0\0\0").unwrap();
            let sort = emu.builtin("qsort", None).unwrap();
            let search = emu.builtin("bsearch", None).unwrap();
            let sorted = [block, 3, 4, first].map(Arg::Int);
            let found = [block, block, 3, 4, first].map(Arg::Int);

            let name = format!("{dll}!{name}");
            emu.on(&name[..], 1, Ret::Int, Some(0)).unwrap();
            let mut calls = 0;
            let mut handler = |_: &mut Emu, _: u64, _: u64| {
                calls += 1;
                Ok(0)
            };
            emu.call(&to(sort, &sorted), &mut handler).unwrap();
            let returned = emu.call(&to(search, &found), &mut handler).unwrap();
            assert_eq!((calls, returned.value), (4, block + 4), "{name}");

            emu.stub(&name[..], 0, Ret::Int, Some(0)).unwrap();
            assert_eq!(value(&mut emu, &to(search, &found)), block + 4, "{name}");
            assert_eq!(emu.stub_calls(&name[..]).unwrap(), 1);
        }
    }
}

#[test]
fn imports_that_differ_only_in_their_case_are_two() {
    // f0 returns get() * 16 + Get()
    let pe = pe(&["ff1504244000 c1e004 50 ff1500244000 59 01c8 c3"]);
    let pe = pe.imports("Ext.dll", &["Get", "get", "_run@4"]);
    let mut emu = pe.emu();
    let names: Vec<_> = emu.import_names().into_iter().map(|(n, _)| n).collect();
    assert_eq!(names, ["ext.dll!Get", "ext.dll!get", "ext.dll!_run@4"]);
    emu.stub("ext.dll!Get@0", 1, Ret::Int, None).unwrap();
    emu.stub("EXT.dll!get@0", 2, Ret::Int, None).unwrap();
    assert_eq!(value(&mut emu, &to(pe.at(0), &[])), 0x21);
    assert_eq!(emu.stub_calls("ext.dll!Get").unwrap(), 1);
    for name in ["ext.dll!GET", "ext.dll!GET@0"] {
        assert_eq!(
            refusal(emu.stub(name, 3, Ret::Int, None)),
            format!("{name} can be ext.dll!Get or ext.dll!get, write it as the file does")
        );
    }
    // One name in any case, with the number that is a part of it
    emu.stub("ext.dll!_RUN@4", 3, Ret::Int, None).unwrap();
}

#[test]
fn what_the_harness_answers_with_is_not_replaced() {
    let mut emu = pe(&["c3"]).imports("ext.dll", &["Magic"]).emu();
    let slot = u64::from(dword(&emu, BASE32 + DATA + 0x400));
    let callback = emu.callback(1, Ret::Int, 0).unwrap();
    emu.stub(BASE32 + TEXT, 1, Ret::Int, None).unwrap();
    for at in [slot, callback, emu.builtin("strlen", None).unwrap()] {
        let text = format!("{at:#x} is code of the harness, replace an import by its name");
        has(&refusal(emu.on(at, 1, Ret::Int, Some(0))), &text);
        has(&refusal(emu.stub(at, 1, Ret::Int, Some(0))), &text);
        has(&refusal(emu.on_builtin(at, "strcmp", None)), &text);
    }
}

#[test]
fn an_import_can_return_a_constant() {
    // Push 1 and 2, call the first import, and add the stack pointer back when it left something there
    let code = "55 89e5 6a01 6a02 ff1500244000 ff1504244000 89ec 5d c3";
    let pe = pe(&[
        code,
        "6a01 6a02 ff1500244000 c3",
        "6a01 6a02 ff1508244000 c3",
    ]);
    let pe = pe.imports("ext.dll", &["Pair", "Sleep", "Old@8", "Old"]);
    let mut emu = pe.emu();
    emu.stub("ext.dll!pair@0", 5, Ret::Int, None).unwrap();
    emu.stub("ext.dll!Sleep", 6, Ret::Int, Some(0)).unwrap();
    assert_eq!(value(&mut emu, &to(pe.at(0), &[])), 6);
    assert_eq!(
        (
            emu.stub_calls("Ext.dll!Pair").unwrap(),
            emu.stub_calls("ext.dll!sleep").unwrap()
        ),
        (1, 1)
    );
    let counts = [("ext.dll!Pair".to_string(), 1), ("ext.dll!Sleep".into(), 1)];
    assert_eq!(emu.stubbed().unwrap(), counts);
    // With a wrong number, its caller keeps the arguments on the stack
    assert!(!fault(&mut emu, &to(pe.at(1), &[])).is_empty());
    has(
        &refusal(emu.stub("ext.dll!Pair", 5, Ret::Int, None)),
        "say how many bytes of arguments ext.dll!Pair removes",
    );
    emu.stub("ext.dll!Pair@8", 5, Ret::Int, None).unwrap();
    assert_eq!(value(&mut emu, &to(pe.at(1), &[])), 5);
    assert_eq!(emu.stub_calls("ext.dll!Pair@8").unwrap(), 1);
    // The number can be in the name of the import itself, and what the caller gives wins
    emu.stub("ext.dll!Old@8", 7, Ret::Int, None).unwrap();
    assert_eq!(value(&mut emu, &to(pe.at(2), &[])), 7);
    emu.stub("ext.dll!Old@8", 7, Ret::Int, Some(0)).unwrap();
    assert!(!fault(&mut emu, &to(pe.at(2), &[])).is_empty());
    // The same names work for a handler
    emu.on("ext.dll!pair@8", 1, Ret::Int, None).unwrap();
    assert_eq!(
        emu.call(&to(pe.at(1), &[]), &mut |_, _, _| Ok(9))
            .unwrap()
            .value,
        9
    );
    has(
        &refusal(emu.stub_calls("ext.dll!nothing")),
        "doesn't import ext.dll!nothing",
    );
    has(
        &refusal(emu.stub("ext.dll!Pair@x", 0, Ret::Int, None)),
        "doesn't import ext.dll!Pair@x",
    );

    let pe = support::pe(&["4883ec28 ff15f6130000 4883c428 c3"])
        .x64()
        .imports("ext.dll", &["Sleep"]);
    let mut emu = pe.emu();
    emu.stub("ext.dll!Sleep@4", u64::MAX, Ret::Int, None)
        .unwrap();
    assert_eq!(value(&mut emu, &to(pe.at(0), &[])), u64::MAX);
    emu.stub("ext.dll!Sleep", 3, Ret::Int, None).unwrap();
    assert_eq!(value(&mut emu, &to(pe.at(0), &[])), 3);
    has(
        &refusal(pe.emu().stub_calls("ext.dll!Sleep")),
        "ext.dll!Sleep has no stub",
    );
}

#[test]
fn a_built_in_function_answers_an_import() {
    for (x64, code) in [
        (false, "ff742404 ff1500244000 59 c3"),
        (true, "4883ec28 ff15f6130000 4883c428 c3"),
    ] {
        for dll in ["msvcrt.dll", "kernel32.dll"] {
            let mut pe = pe(&[code]).imports(dll, &["_strlen"]);
            pe.x64 = x64;
            let mut emu = pe.emu();
            let text = emu.alloc(16, Some("text"), 16).unwrap();
            emu.write(text, b"four\0").unwrap();
            let args = [INT(text)];
            if dll == "msvcrt.dll" {
                assert_eq!(value(&mut emu, &to(pe.at(0), &args)), 4);
                let text = fault(&mut emu, &to(pe.at(0), &[INT(0x10)]));
                has(&text, "msvcrt.dll!_strlen got a bad pointer, 0x10, from 0x");
                has(&text, &format!(", running {:#x}", pe.at(0)));
            } else {
                has(
                    &fault(&mut emu, &to(pe.at(0), &args)),
                    "import kernel32.dll!_strlen was called",
                );
            }
        }
    }
}

#[test]
fn built_in_functions_get_their_arguments_and_return_their_kind() {
    for x64 in [false, true] {
        let mut pe = pe(&["c3"]);
        pe.x64 = x64;
        let mut emu = pe.emu();
        let mut call = |name: &str, ret, args: &[Arg]| {
            let at = emu.builtin(name, None).unwrap();
            value(
                &mut emu,
                &Call {
                    ret,
                    ..to(at, args)
                },
            )
        };
        assert_eq!(
            f64::from_bits(call("sqrt", Ret::F64, &[double(2.0)])),
            2f64.sqrt()
        );
        assert_eq!(
            f64::from_bits(call("sqrtf", Ret::F32, &[single(2.0)])),
            f64::from(2f32.sqrt())
        );
        let angle = call("atan2", Ret::F64, &[double(1.0), double(3.0)]);
        assert_eq!(f64::from_bits(angle), 1f64.atan2(3.0));
        let text = emu.alloc(16, None, 16).unwrap();
        let format = emu.alloc(16, None, 16).unwrap();
        emu.write(format, b"<%d>\0").unwrap();
        let at = emu.builtin("sprintf", None).unwrap();
        assert_eq!(
            value(&mut emu, &to(at, &[INT(text), INT(format), INT(7)])) as u32,
            3
        );
        assert_eq!(emu.read(text, 4).unwrap(), b"<7>\0");
        has(
            &refusal(emu.builtin("nothing", None)),
            "no built-in function called nothing",
        );
    }
}

#[test]
fn arguments_in_registers_reach_a_variable_list() {
    // sprintf(buffer, format, 7) from the image, which leaves the registers out of the stack
    let pe = pe(&["4883ec28 41b807000000 ff15f0130000 4883c428 c3"])
        .x64()
        .imports("msvcrt.dll", &["sprintf"]);
    let mut emu = pe.emu();
    let text = emu.alloc(16, None, 16).unwrap();
    let format = emu.alloc(16, None, 16).unwrap();
    emu.write(format, b"<%d>\0").unwrap();
    assert_eq!(
        value(&mut emu, &to(pe.at(0), &[INT(text), INT(format)])) as u32,
        3
    );
    assert_eq!(emu.read(text, 4).unwrap(), b"<7>\0");
}

#[test]
fn a_name_alone_takes_the_runtime_that_the_file_points_to() {
    // `MajorLinkerVersion`, after the 4 bytes of the signature, the 20 of the COFF header and the 2 of the magic
    const LINKER: usize = 0x40 + 4 + 20 + 2;
    let (older, universal) = ("1.500000e+000", "1.500000e+00");
    for pe in [pe(&["c3"]), pe(&["c3"]).x64()] {
        for (linker, dll, expected) in [
            (2, "ext.dll", older),
            (14, "ext.dll", universal),
            (2, "API-MS-Win-CRT-stdio-l1-1-0.dll", universal),
            (14, "MSVCRT.dll", older),
        ] {
            let mut file = pe.clone().imports(dll, &["puts"]).build();
            file[LINKER] = linker;
            let options = Options::default();
            let image = pe_emu::Image::load(&file, None, options.limits.memory).unwrap();
            let mut emu = Emu::new(image, options).unwrap();
            let text = emu.alloc(32, None, 16).unwrap();
            let format = emu.alloc(16, None, 16).unwrap();
            emu.write(format, b"%e\0").unwrap();
            let at = emu.builtin("sprintf", None).unwrap();
            let half = Arg::F64(1.5f64.to_bits());
            value(&mut emu, &to(at, &[INT(text), INT(format), half]));
            let written = emu.read(text, expected.len() as u64 + 1).unwrap();
            assert_eq!(written, [expected.as_bytes(), b"\0"].concat(), "{dll}");
        }
    }
}

#[test]
fn a_handler_can_change_the_program_while_it_waits() {
    let pe = pe(&ONE_THEN_CALL);
    let mut emu = pe.emu();
    emu.on(pe.at(1), 1, Ret::Int, None).unwrap();
    let returned = emu.call(&to(pe.at(0), &[]), &mut |emu, _, _| {
        // It replaces itself, and changes the caller after the call
        emu.stub(pe.at(1), 100, Ret::Int, None)?;
        emu.on(pe.at(1), 2, Ret::F64, None)?;
        emu.write(pe.at(0) + 5, &[0x48])?;
        Ok(7)
    });
    assert_eq!(returned.unwrap().value, 6);
    let returned = emu.call(
        &Call {
            ret: Ret::F64,
            ..to(pe.at(1), &[])
        },
        &mut |_, handler, _| {
            assert_eq!(handler, 2);
            Ok(0.5f64.to_bits())
        },
    );
    assert_eq!(f64::from_bits(returned.unwrap().value), 0.5);
}

#[test]
fn a_handler_sees_the_registers_with_arguments() {
    let pe = pe(&["c3"]).x64();
    let mut emu = pe.emu();
    let at = emu.callback(5, Ret::F32, 0).unwrap();
    let args = [INT(1), double(0.5), INT(3), single(2.0)];
    let mut seen = Vec::new();
    let call = Call {
        ret: Ret::F32,
        ..to(at, &args)
    };
    let returned = emu.call(&call, &mut |emu, _, _| {
        seen = emu.argument_registers();
        Ok(1.5f32.to_bits().into())
    });
    assert_eq!(f64::from_bits(returned.unwrap().value), 1.5);
    let half = 0.5f64.to_bits();
    let two = u64::from(2f32.to_bits());
    let junk = 0xBAD0_BAD0_BAD0_BAD0;
    let names = ["rcx", "rdx", "r8", "r9", "xmm0", "xmm1", "xmm2", "xmm3"];
    let values = [1, half, 3, two, junk, half, junk, two];
    assert_eq!(seen, names.into_iter().zip(values).collect::<Vec<_>>());
}

#[test]
fn there_is_a_limit_of_handlers_and_stubs() {
    let pe = pe(&["c3"]);
    let mut emu = pe.emu();
    let mut made = 0;
    let text = loop {
        match emu.callback(1, Ret::Int, 0) {
            Ok(_) => made += 1,
            Err(e) => break e.to_string(),
        }
    };
    assert_eq!(
        (made, text.as_str()),
        (8191, "there are already 8192 handlers")
    );
    // Replacing the same function again takes no more room
    let room = support::pe(&["c3"]);
    let mut emu = room.emu();
    for value in 0..9000 {
        emu.on(room.at(0), value, Ret::Int, None).unwrap();
    }
}

// Faults

#[test]
fn a_missing_field_is_named() {
    let pe = pe(&["8b442404 8b8888010000 8b4110 c3"]); // [[object + 0x188] + 0x10]
    let mut emu = pe.emu();
    let object = emu.alloc(0x200, Some("player"), 16).unwrap();
    assert_eq!(
        fault(&mut emu, &to(pe.at(0), &[INT(object)])),
        "read of 4 bytes at 0x10 in 0x40100a, running 0x401000\n\
         \x20 0x401000  mov eax, [esp + 0x4]\n\
         \x20 0x401004  mov ecx, [eax + 0x188]\n\
         \x20 0x40100a  mov eax, [ecx + 0x10]\n\
         \x20 ecx = 0x0\n\
         \x20 loaded from [player+0x188]"
    );
}

#[test]
fn a_missing_global_is_named_on_x64() {
    // The nop keeps the load away from the fault, since its operand counts from the next instruction
    let pe = pe(&["488b05f90f0000 90 8b4008 c3"]).x64();
    let names = [(BASE64 + DATA, "g_world".to_string())].into();
    let mut emu = pe.open(Options {
        names,
        ..Options::default()
    });
    let text = fault(&mut emu, &to(pe.at(0), &[]));
    has(
        &text,
        "read of 4 bytes at 0x8 in 0x140001008, running 0x140001000",
    );
    has(&text, "loaded from [0x140002000 g_world+0x0]");
}

#[test]
fn the_place_of_a_load_is_left_out_when_its_base_changed() {
    // The first one clears the base of the load, and the last one loads ecx through itself
    let pe = pe(&[
        "8b442404 8b08 31c0 8b01 c3",
        "648b0d2c000000 8b01 c3",
        "8b4c2404 8b4908 8b01 c3",
    ]);
    let mut emu = pe.emu();
    let object = emu.alloc(16, Some("object"), 16).unwrap();
    let text = fault(&mut emu, &to(pe.at(0), &[INT(object)]));
    has(&text, "ecx = 0x0");
    assert!(!text.contains("loaded from"), "{text}");
    let text = fault(&mut emu, &to(pe.at(2), &[INT(object)]));
    has(&text, "ecx = 0x0");
    assert!(!text.contains("loaded from"), "{text}");
    emu.write(emu.teb() + 0x2C, &[0; 4]).unwrap();
    let text = fault(&mut emu, &to(pe.at(1), &[]));
    has(&text, &format!("loaded from [{:#x}]", emu.teb() + 0x2C));
}

#[test]
fn the_place_of_a_load_is_left_out_when_the_value_is_another() {
    // The first one calls a function that clears the register, and the second one jumps over the load
    let pe = pe(&[
        "8b442404 8b08 e835000000 8b01 c3",
        "31c9 c3",
        "8b442404 31c9 39c9 7402 8b08 8b01 c3",
    ]);
    for (value, expected) in [(5, false), (0, true)] {
        let mut emu = pe.emu();
        let object = emu.alloc(16, Some("object"), 16).unwrap();
        emu.write(object, &[value]).unwrap();
        for index in [0, 2] {
            let text = fault(&mut emu, &to(pe.at(index), &[INT(object)]));
            has(&text, "ecx = 0x0");
            assert_eq!(text.contains("loaded from [object]"), expected, "{text}");
        }
    }
    // Only the bytes of the load count, and in 64 bits it clears the rest of the register
    let pe = support::pe(&["8b0a 8b01 c3", "488b0a 8b01 c3"]).x64();
    let mut emu = pe.emu();
    let object = emu.alloc(16, Some("object"), 16).unwrap();
    emu.write(object, &[8, 0, 0, 0, 9]).unwrap();
    for index in [0, 1] {
        let text = fault(&mut emu, &to(pe.at(index), &[INT(0), INT(object)]));
        has(&text, "loaded from [object]");
    }
}

#[test]
fn a_bad_write_shows_the_registers_of_its_own_instruction() {
    // mov eax, 5; mov [eax], eax; mov eax, 6; mov [0x402000], eax; ret
    let pe = pe(&["b805000000 8900 b806000000 a300204000 c3"]);
    let mut emu = pe.emu();
    let text = fault(&mut emu, &to(pe.at(0), &[]));
    has(
        &text,
        "write of 4 bytes at 0x5 in 0x401005, running 0x401000",
    );
    has(&text, "eax = 0x5");
    assert_eq!(dword(&emu, pe.base() + DATA), 0);
}

#[test]
fn a_jump_to_nowhere_says_who_called() {
    let pe = pe(&["31c0 ffd0 c3", "6a10 c3", "6800080000 c3"]);
    let mut emu = pe.emu();
    let text = fault(&mut emu, &to(pe.at(0), &[]));
    has(
        &text,
        "fetch of 1 bytes at 0x0 in 0x0, running 0x401000\n  return address 0x401004",
    );
    has(
        &fault(&mut emu, &to(pe.at(1), &[])),
        "fetch of 1 bytes at 0x10 in 0x10, running 0x401040",
    );
    // The middle of a page is where the imports are, and only in theirs
    has(
        &fault(&mut emu, &to(pe.at(2), &[])),
        "fetch of 1 bytes at 0x800 in 0x800, running 0x401080",
    );
}

#[test]
fn exceptions_have_names() {
    let pe = pe(&[
        "31c9 f7f1 c3",
        "90 cc c3",
        "b905000000 cd29",
        "90 0f0b c3",
        "90 0f34 c3",
        "cd2e c3",
        "f4 c3",
        "90 cd03 c3",
        "0faef0 0fc7c8 0fff c3",
    ]);
    let mut emu = pe.emu();
    for (index, text) in [
        "division error (interrupt 0) in 0x401002, running",
        "breakpoint (interrupt 3) in 0x401041, running",
        "fast fail with code 0x5 (interrupt 0x29) in 0x401085, running",
        "invalid instruction in 0x4010c1, running",
        "system call in 0x401101, running",
        "system call (interrupt 0x2e) in 0x401140, running",
        "general protection fault (interrupt 13) in 0x401180, running",
        "breakpoint (interrupt 3) in 0x4011c1, running",
    ]
    .iter()
    .enumerate()
    {
        let seen = fault(&mut emu, &to(pe.at(index), &[]));
        assert!(seen.starts_with(text), "{seen}");
    }
    let pe = support::pe(&["90 0f05 c3"]).x64();
    has(
        &fault(&mut pe.emu(), &to(pe.at(0), &[])),
        "system call in 0x140001001, running",
    );
}

#[test]
fn a_stack_overflow_is_a_fault_and_leaves_the_heap_alone() {
    for x64 in [false, true] {
        let mut pe = pe(&["6a01 e8f9ffffff c3"]);
        pe.x64 = x64;
        let mut emu = pe.emu();
        let block = emu.alloc(0x10000, None, 16).unwrap();
        has(
            &fault(&mut emu, &to(pe.at(0), &[])),
            ", below the end of the stack, in 0x",
        );
        assert!(emu.read(block, 0x10000).unwrap().iter().all(|b| *b == 0));
    }
}

#[test]
fn a_jump_into_the_harness_is_a_fault() {
    let pe = pe(&["ff642404", "c3"]);
    let mut emu = pe.emu();
    let first = emu.callback(1, Ret::Int, 0).unwrap();
    for target in [first - 0x20, first + 0x20, first + 0x10_0000] {
        assert!(!fault(&mut emu, &to(pe.at(0), &[INT(target)])).is_empty());
    }
}

// Limits

#[test]
fn an_endless_loop_stops_at_the_clock() {
    let pe = pe(&["ebfe", "b801000000 c3"]);
    let mut emu = pe.emu();
    let text = fault(
        &mut emu,
        &Call {
            seconds: 0.2,
            instructions: u64::MAX,
            ..to(pe.at(0), &[])
        },
    );
    assert!(text.starts_with("no return after 0.2 s and "), "{text}");
    has(&text, "running 0x401000, at 0x401000, raise --max-seconds");
    assert_eq!(value(&mut emu, &to(pe.at(1), &[])), 1);
}

#[test]
fn an_endless_loop_stops_at_the_same_instruction() {
    // inc eax; nop; jmp back, after two instructions
    let pe = pe(&["31c0 90 40 90 ebfc"]);
    for (limit, ran) in [(1001, 1001), (1003, 1001), (4, 0), (5, 5), (0, 0)] {
        for _ in 0..2 {
            let mut emu = pe.emu();
            let text = fault(
                &mut emu,
                &Call {
                    instructions: limit,
                    ..to(pe.at(0), &[])
                },
            );
            let at = if ran == 0 { "0x401000" } else { "0x401003" };
            has(
                &text,
                &format!(
                    "no return after {ran} instructions, running 0x401000, at {at}, raise --max-instructions"
                ),
            );
        }
    }
}

#[test]
fn instructions_are_counted_one_by_one() {
    for (code, count) in [
        ("c3", 1),
        ("b90a000000 49 75fd c3", 22),
        // Each step of a repeated instruction counts, and so does the last look at the counter
        ("57 bf00204000 b903000000 f3aa 5f c3", 9),
        // A jump into the middle of a block that already ran
        ("31c0 40 40 83f806 72fa c3", 1 + 4 + 4 * 3 + 1),
    ] {
        let pe = pe(&[code]);
        let mut emu = pe.emu();
        for _ in 0..2 {
            assert_eq!(
                run(&mut emu, &to(pe.at(0), &[])).unwrap().instructions,
                count,
                "{code}"
            );
        }
        let exact = Call {
            instructions: count,
            ..to(pe.at(0), &[])
        };
        assert!(run(&mut emu, &exact).is_ok());
        has(
            &fault(
                &mut emu,
                &Call {
                    instructions: count - 1,
                    ..exact
                },
            ),
            "no return after",
        );
    }
    // The code that stores a float adds nothing of its own
    let pe = pe(&["d9e8 c3"]);
    let call = Call {
        ret: Ret::F64,
        instructions: 2,
        ..to(pe.at(0), &[])
    };
    let returned = run(&mut pe.emu(), &call).unwrap();
    assert_eq!(
        (f64::from_bits(returned.value), returned.instructions),
        (1.0, 2)
    );
}

#[test]
fn a_long_repeated_instruction_stops_at_the_limits() {
    // rep lodsb over a count of 0xFFFFFFFF that stays in one byte, since the direction doesn't matter
    let pe = pe(&[
        "56 be00204000 b9ffffffff f390 e2fc 5e c3",
        "57 bf00204000 b900100000 f3ab 5f c3",
    ]);
    let mut emu = pe.emu();
    let call = to(pe.at(0), &[]);
    has(
        &fault(
            &mut emu,
            &Call {
                instructions: 100_000,
                ..call
            },
        ),
        "raise --max-instructions",
    );
    has(
        &fault(
            &mut emu,
            &Call {
                instructions: 100,
                ..to(pe.at(1), &[])
            },
        ),
        "no return after 100 instructions",
    );
}

#[test]
fn code_that_changes_itself_is_counted_again() {
    // The first run writes a jump over the next function's first bytes, which already ran
    let pe = pe(&[
        "c70540104000 9090b807 66c705441040000000 c6054610400000 c3",
        "b801000000 c3",
        "c60587104000 09 b801000000 c3",
    ]);
    let mut emu = pe.emu();
    emu.unlock(pe.at(0), 0x80).unwrap();
    let before = run(&mut emu, &to(pe.at(1), &[])).unwrap();
    assert_eq!((before.value, before.instructions), (1, 2));
    run(&mut emu, &to(pe.at(0), &[])).unwrap();
    emu.write(pe.at(1) + 7, &[0xC3]).unwrap();
    let after = run(&mut emu, &to(pe.at(1), &[])).unwrap();
    assert_eq!((after.value, after.instructions), (7, 4));
    // The byte that changes is in the block that is running
    let pe = support::pe(&["c60508104000 09 b801000000 c3"]);
    let mut emu = pe.emu();
    emu.unlock(pe.at(0), 1).unwrap();
    assert_eq!(value(&mut emu, &to(pe.at(0), &[])), 9);
}

#[test]
fn blocks_that_look_alike_are_counted_apart() {
    let pe = pe(&["c3"]);
    let mut emu = pe.emu();
    let code = emu.alloc(0x9000, None, 0x1000).unwrap();
    let mut count = |at: u64, text: &str| {
        if !text.is_empty() {
            emu.write(at, &hex(text)).unwrap();
        }
        run(&mut emu, &to(at, &[])).unwrap().instructions
    };
    // The same size with more instructions, first in other places and then over the old ones
    assert_eq!(count(code, "b801000000 c3"), 2);
    for at in [code + 0x1000, code + 0x2000, code + 0x4000, code + 0x8000] {
        assert_eq!(count(at, "9090909090 c3"), 6);
        assert_eq!(count(code, ""), 2);
    }
    assert_eq!(count(code, "9090909090 c3"), 6);
}

#[test]
fn memory_has_a_limit() {
    let pe = pe(&["c3"]);
    let limits = |memory| Limits {
        memory,
        ..Options::default().limits
    };
    let open = |options: Options| {
        let image = pe_emu::Image::load(&pe.build(), None, options.limits.memory)?;
        pe_emu::Emu::new(image, options)
    };
    let small = open(Options {
        limits: limits(0x2000),
        ..Options::default()
    });
    has(&refusal(small), "the image takes 0 MiB of memory");
    let small = open(Options {
        limits: limits(8 << 20),
        ..Options::default()
    });
    has(
        &refusal(small),
        "the heap, which --heap sets, needs 16777216 bytes and the limit of 8 MiB is reached",
    );
    let options = Options {
        limits: limits(4 << 20),
        heap: 1 << 20,
        ..Options::default()
    };
    let mut emu = open(options).unwrap();
    emu.alloc(0x8_0000, None, 16).unwrap();
    let first = emu.snapshot().unwrap();
    let mut saved = vec![first];
    let text = loop {
        match emu.snapshot() {
            Ok(id) => saved.push(id),
            Err(e) => break e.to_string(),
        }
    };
    has(&text, "a snapshot needs ");
    has(&text, "raise --max-memory");
    assert!((2..5).contains(&saved.len()), "{}", saved.len());
    // Forgetting one gives its room back
    emu.forget(first).unwrap();
    assert!(emu.snapshot().is_ok());
    has(&refusal(emu.restore(first)), "there is no snapshot 1");
    for heap in [1 << 32, u64::MAX] {
        has(
            &refusal(open(Options {
                heap,
                limits: limits(u64::MAX),
                ..Options::default()
            })),
            "doesn't fit next to the image",
        );
    }
}

#[test]
fn the_heap_has_a_limit() {
    let pe = pe(&["ff742404 e8f7ff0000 c3"]);
    let mut emu = pe.open(Options {
        heap: 0x3000,
        ..Options::default()
    });
    has(
        &refusal(emu.alloc(0x2001, None, 16)),
        "8192 bytes left and 8193 were asked for, raise --heap",
    );
    has(&refusal(emu.alloc(u64::MAX, None, 16)), "raise --heap");
    // No program gets a block of half its addresses, and a smaller one is a matter of the harness
    let malloc = emu.builtin("malloc", None).unwrap();
    assert_eq!(value(&mut emu, &to(malloc, &[INT(0x8000_0000)])), 0);
    let text = fault(&mut emu, &to(malloc, &[INT(0x7000_0000)]));
    has(
        &text,
        "malloc stopped, the harness heap has 8176 bytes left and 1879048192 were asked for",
    );
    emu.alloc(0x2000, None, 16).unwrap();
    assert!(emu.alloc(0, None, 1).is_err());
    for align in [0, 3, 1 << 21] {
        has(
            &refusal(emu.alloc(1, None, align)),
            "is not a power of two up to 1 MiB",
        );
    }
}

#[test]
fn a_trace_and_a_list_of_reads_are_cut() {
    // A loop that reads 20000 different places of one block, and a loop that calls 12000 different places
    let pe = pe(&["8b542404 b9204e0000 8a02 42 49 75fa c3"]);
    let mut emu = pe.emu();
    let block = emu.alloc(20000, None, 16).unwrap();
    let args = [INT(block)];
    let call = Call {
        reads: true,
        ..to(pe.at(0), &args)
    };
    let reads = run(&mut emu, &call).unwrap().reads.unwrap();
    assert!(reads.cut);
    assert_eq!(
        (reads.entries.len(), reads.entries[9999]),
        (10000, (block + 9999, 1))
    );
}

// State

const ADD: &str = "8b442404 d94010 d80500204000 d95810 c3"; // object->f10 += [0x402000]

#[test]
fn changes_reads_and_restore() {
    let pe = pe(&[ADD]);
    let mut emu = pe.emu();
    let object = emu.alloc(0x20, Some("object"), 16).unwrap();
    let other = emu.alloc(0x20, None, 16).unwrap();
    emu.write(BASE32 + DATA, &0.5f32.to_le_bytes()).unwrap();
    // The hook of the reads comes after the code ran once
    run(&mut emu, &to(pe.at(0), &[INT(other)])).unwrap();
    let start = emu.snapshot().unwrap();
    let args = [INT(object)];
    let reads = run(
        &mut emu,
        &Call {
            reads: true,
            ..to(pe.at(0), &args)
        },
    )
    .unwrap()
    .reads
    .unwrap();
    let (changes, more) = emu.changes(start, 40).unwrap();
    let changes: Vec<_> = changes
        .iter()
        .map(|c| (c.at, c.old, f32::from_le_bytes(c.new)))
        .collect();
    assert_eq!((changes, more), (vec![(object + 0x10, [0; 4], 0.5)], false));
    assert_eq!(
        (reads.entries, reads.cut),
        (vec![(object + 0x10, 4)], false)
    );
    // The next call pays nothing for the list
    assert!(run(&mut emu, &to(pe.at(0), &args)).unwrap().reads.is_none());
    emu.restore(start).unwrap();
    assert_eq!(emu.changes(start, 40).unwrap(), (vec![], false));
}

#[test]
fn reads_are_seen_in_code_that_ran_before() {
    // The first read of a page is seen anyway
    let pe = pe(&["8b442404 8b4804 8b4008 c3"]);
    let mut emu = pe.emu();
    let block = emu.alloc(12, Some("point"), 4).unwrap();
    let args = [INT(block)];
    for reads in [false, true, false, true] {
        let call = Call {
            reads,
            ..to(pe.at(0), &args)
        };
        let seen = run(&mut emu, &call).unwrap().reads;
        let expected = reads.then(|| vec![(block + 4, 4), (block + 8, 4)]);
        assert_eq!(seen.map(|list| list.entries), expected);
    }
}

#[test]
fn a_list_of_changes_says_when_there_are_more() {
    let pe = pe(&["c3"]);
    let mut emu = pe.emu();
    let block = emu.alloc(0x3000, None, 16).unwrap();
    let start = emu.snapshot().unwrap();
    emu.write(block + 0xFFC, &[1; 12]).unwrap();
    for (limit, count, more) in [(2, 2, true), (3, 3, false), (0, 0, true)] {
        let (changes, seen) = emu.changes(start, limit).unwrap();
        assert_eq!((changes.len(), seen), (count, more));
    }
    assert_eq!(emu.changes(start, 3).unwrap().0[1].at, block + 0x1000);
}

#[test]
fn restore_rewinds_rand_and_clears_new_blocks() {
    let pe = pe(&["c3"]);
    let mut emu = pe.emu();
    let rand = emu.builtin("rand", None).unwrap();
    // A block of `calloc` shows what the heap itself holds after a restore
    let calloc = emu.builtin("calloc", None).unwrap();
    let start = emu.snapshot().unwrap();
    for _ in 0..2 {
        emu.restore(start).unwrap();
        let numbers = [0; 3].map(|_| value(&mut emu, &to(rand, &[])));
        assert_eq!(numbers, [41, 18467, 6334]);
        let block = value(&mut emu, &to(calloc, &[INT(1), INT(0x5000)]));
        assert!(emu.read(block, 0x5000).unwrap().iter().all(|b| *b == 0));
        // Its header is in front of it, and the name starts where the program sees it
        assert_eq!(block, emu.heap() + 0x1010);
        assert_eq!(emu.place_name(block + 4), "mem0+0x4");
        emu.write(block, &[7; 0x5000]).unwrap();
    }
}

#[test]
fn a_later_snapshot_still_works_after_an_older_one() {
    let pe = pe(&["c3"]);
    let mut emu = pe.emu();
    let first = emu.snapshot().unwrap();
    let block = emu.alloc(8, Some("kept"), 16).unwrap();
    emu.write(block, &[1; 8]).unwrap();
    let second = emu.snapshot().unwrap();
    emu.restore(first).unwrap();
    assert_eq!(emu.read(block, 8).unwrap(), [0; 8]);
    assert_eq!(emu.place_name(block), format!("{block:#x}"));
    emu.restore(second).unwrap();
    assert_eq!(emu.read(block, 8).unwrap(), [1; 8]);
    assert_eq!(emu.place_name(block), "kept");
    assert!(emu.alloc(8, None, 16).unwrap() > block);
}

#[test]
fn restore_takes_back_code_in_the_heap() {
    let pe = pe(&["c3"]);
    let mut emu = pe.emu();
    let code = emu.alloc(16, None, 16).unwrap();
    emu.write(code, &hex("b801000000c3")).unwrap();
    let start = emu.snapshot().unwrap();
    assert_eq!(value(&mut emu, &to(code, &[])), 1);
    emu.write(code, &hex("b802000000c3")).unwrap();
    assert_eq!(value(&mut emu, &to(code, &[])), 2);
    emu.restore(start).unwrap();
    assert_eq!(value(&mut emu, &to(code, &[])), 1);
}

#[test]
fn names_come_from_blocks_labels_the_file_and_the_exports() {
    let mut pe = pe(&["c3", "c3"]);
    pe.exports = vec![
        (TEXT as u32, "first".into()),
        (TEXT as u32, "alias".into()),
        (TEXT as u32 + 0x40, "se\x1Bcond".into()),
    ];
    let names = [
        (BASE32 + TEXT, "main"),
        (BASE32 + TEXT + 0x80, "main"),
        (BASE32 + RELOC + 0x20, "table"),
    ];
    let names = names.map(|(at, name)| (at, name.to_string())).into();
    let mut emu = pe.open(Options {
        names,
        ..Options::default()
    });
    assert_eq!(emu.place_name(pe.at(0) + 2), "0x401002 main+0x2");
    assert_eq!(emu.place_name(pe.at(1)), "0x401040 se?cond+0x0");
    let table = BASE32 + RELOC + 0x20;
    let all = [
        (pe.at(0), "main"),
        (pe.at(1), "se?cond"),
        (pe.at(2), "main"),
        (table, "table"),
        (pe.at(0), "first"),
        (pe.at(0), "alias"),
    ];
    assert_eq!(emu.names(), all);
    // The last function of the code is not in the sections after it
    assert_eq!(emu.place_name(BASE32 + DATA - 1), "0x401fff main+0xf7f");
    assert_eq!(emu.place_name(BASE32 + DATA), "0x402000");
    assert_eq!(emu.place_name(table - 1), format!("{:#x}", table - 1));
    assert_eq!(emu.place_name(table + 4), "0x403024 table+0x4");
    // The oldest region wins
    let block = emu.alloc(0x20, Some("block"), 16).unwrap();
    emu.label(block + 8, 8, "field").unwrap();
    assert_eq!(emu.place_name(block + 8), "block+0x8");
    emu.label(0x5000, 0x10, "far").unwrap();
    assert_eq!(emu.place_name(0x5000), "far");
    assert_eq!(emu.place_name(0x5010), "0x5010");
    for name in ["", "a\nb", "a\u{202E}b", &"x".repeat(257)] {
        has(
            &refusal(emu.label(0, 1, name)),
            "a name has 1 to 256 characters, all of them visible",
        );
    }
}

#[test]
fn a_text_stands_for_an_address() {
    let imports = ["Get", "Set", "_run@4", "Same", "same"];
    let mut pe = pe(&["c3", "c3", "c3"]).imports("Ext.dll", &imports);
    let exports = [
        (0, "first"),
        (0, "alias"),
        (0, "alias"),
        (1, "second"),
        (1, "twice"),
        (2, "twice"),
        (2, "a+b"),
        (2, "operator!"),
    ];
    pe.exports = exports
        .map(|(index, name)| (TEXT as u32 + 0x40 * index, name.into()))
        .into();
    let names = [
        (pe.at(0), "given".into()),
        (pe.at(2), "second".into()),
        (pe.at(1) + 4, "app!twice".into()),
        (pe.at(2) + 4, "app!twice".into()),
    ]
    .into();
    let emu = pe.open(Options {
        names,
        ..Options::default()
    });
    for (text, index) in [
        ("first", 0),
        ("alias", 0),
        ("given", 0),
        ("a+b", 2),
        ("operator!", 2),
        ("0x401040", 1),
        ("4198464", 1),
        ("first+0x40", 1),
        ("a+b+-64", 1),
        ("0x401000+64", 1),
    ] {
        assert_eq!(emu.address(text).unwrap(), pe.at(index), "{text}");
        let target = emu.target(text).unwrap().to_string();
        assert_eq!(target, format!("{:#x}", pe.at(index)));
    }
    let slot = "is an import, and the file only has its slot, at 0x402404";
    let other = "which has to be a number, an export of the file or a name of --names";
    for (text, part) in [
        (
            "second",
            "is at 0x401040 and at 0x401080, give one of the addresses",
        ),
        (
            "twice",
            "is at 0x401040 and at 0x401080, give one of the addresses",
        ),
        (
            "app!twice",
            "is at 0x401044 and at 0x401084, give one of the addresses",
        ),
        (
            "ext.dll!SAME",
            "can be ext.dll!Same or ext.dll!same, write it as the file does",
        ),
    ] {
        let expected = format!("{text} {part}");
        assert_eq!(refusal(emu.address(text)), expected);
        assert_eq!(refusal(emu.target(text)), expected);
    }
    for text in ["ext.dll!Set", "EXT.dll!set@8"] {
        assert_eq!(refusal(emu.address(text)), format!("{text} {slot}"));
        assert_eq!(emu.target(text).unwrap().to_string(), text);
    }
    for (text, part) in [
        ("Set", "which the file imports as ext.dll!Set"),
        ("Set@4", "which the file imports as ext.dll!Set"),
        ("_run@4", "which the file imports as ext.dll!_run@4"),
        ("", other),
        ("First", other),
        ("firs", other),
        ("first2", other),
        ("first+zz", other),
        ("zz", other),
        ("0x40l000", other),
    ] {
        let expected = format!("no address is called {text}, {part}");
        assert_eq!(refusal(emu.address(text)), expected);
        assert_eq!(refusal(emu.target(text)), expected);
    }
    for text in ["ext.dll!Put", "other!"] {
        let expected = format!("the file doesn't import {text}");
        assert_eq!(refusal(emu.address(text)), expected);
        assert_eq!(refusal(emu.target(text)), expected);
    }
}

#[test]
fn an_import_comes_before_a_name_like_it() {
    let pe = pe(&["ff1500244000 c3", "c3"]).imports("Ext.dll", &["Get"]);
    let mut emu = pe.open(Options {
        names: [(pe.at(1), "ext.dll!Get".into())].into(),
        ..Options::default()
    });
    assert_eq!(emu.address("ext.dll!Get").unwrap(), pe.at(1));
    let target = emu.target("ext.dll!Get").unwrap();
    emu.stub(target, 5, Ret::Int, Some(0)).unwrap();
    assert_eq!(value(&mut emu, &to(pe.at(0), &[])), 5);
}

#[test]
fn names_move_with_the_base() {
    let pe = pe(&["c3", "c3"]);
    let emu = pe.open(Options {
        base: Some(BASE32 + 0x1_0000),
        names: [(pe.at(1), "second".into())].into(),
        ..Options::default()
    });
    assert_eq!(emu.address("second").unwrap(), pe.at(1) + 0x1_0000);
    assert_eq!(emu.place_name(pe.at(1) + 0x1_0002), "0x411042 second+0x2");
    assert_eq!(emu.place_name(pe.at(1)), "0x401040");
}

#[test]
fn a_trace_lists_the_functions_that_were_called() {
    // f0 calls f1 twice and f2 through a pointer, both have a loop, and a call to the next instruction is no call
    let pe = pe(&[
        "e83b000000 e836000000 e800000000 58 b880104000 ffd0 c3",
        "b903000000 49 75fd c3",
        "b903000000 49 75fd eb00 c3",
    ]);
    let mut emu = pe.emu();
    let call = Call {
        trace: true,
        ..to(pe.at(0), &[])
    };
    for _ in 0..2 {
        let trace = run(&mut emu, &call).unwrap().trace.unwrap();
        assert_eq!(
            (trace.entries, trace.cut),
            (vec![pe.at(1), pe.at(2)], false)
        );
    }
}

#[test]
fn a_trace_has_the_imports_with_their_names() {
    // f0 calls a built-in function, a handler, a stub, an import by its address and a replaced function
    let code = [
        "68 80104000 ff1500244000 59 ff1504244000 ff1508244000",
        "ff150c244000 e81d000000 c3",
    ];
    let pe = pe(&[&code.concat(), "c3", "6869000000"]);
    let pe = pe.imports("msvcrt.dll", &["strlen", "a", "b", "c"]);
    let mut emu = pe.emu();
    emu.on("msvcrt.dll!a@0", 1, Ret::Int, None).unwrap();
    emu.stub("msvcrt.dll!b@0", 2, Ret::Int, None).unwrap();
    emu.stub(pe.at(1), 3, Ret::Int, None).unwrap();
    let call = Call {
        trace: true,
        ..to(pe.at(0), &[])
    };
    let answer = |emu: &mut Emu| emu.call(&call, &mut |_, _, _| Ok(1));
    let Err(Error::Fault(text)) = answer(&mut emu) else {
        panic!("one of them has no function yet")
    };
    has(&text, "import msvcrt.dll!c was called from 0x40101e,");
    emu.on_builtin("msvcrt.dll!c", "GetLastError", None)
        .unwrap();
    let entries = answer(&mut emu).unwrap().trace.unwrap().entries;
    let slots: Vec<_> = (0..4)
        .map(|i| u64::from(dword(&emu, BASE32 + DATA + 0x400 + 4 * i)))
        .collect();
    assert_eq!(entries, [&slots[..], &[pe.at(1)]].concat());
    let names = [
        "msvcrt.dll!strlen",
        "msvcrt.dll!a",
        "msvcrt.dll!b",
        "GetLastError",
    ];
    for (at, name) in slots.iter().zip(names) {
        assert_eq!(emu.place_name(*at), format!("{at:#x} {name}"));
    }
    // The first thunk is of the harness itself, and the place after the last one has nothing yet
    let first = u64::from(dword(&emu, BASE32 + DATA + 0x400)) & !0xFFF;
    for at in [first, first + 0x3FFE0, first + 0x40040, first - 4] {
        assert_eq!(emu.place_name(at), format!("{at:#x}"));
    }
}

#[test]
fn memory_that_is_not_mapped_is_refused() {
    let pe = pe(&["c3"]);
    let mut emu = pe.emu();
    let end = pe.base() + 0x4000;
    assert!(emu.read(end - 4, 4).is_ok());
    for (at, size) in [
        (end - 4, 5),
        (end, 1),
        (0, 1),
        (u64::MAX, 1),
        (u64::MAX - 1, 4),
    ] {
        has(&refusal(emu.read(at, size)), "are not all mapped");
        has(
            &refusal(emu.write(at, &vec![0; size as usize])),
            "are not all mapped",
        );
    }
    has(
        &refusal(emu.read(pe.base(), (16 << 20) + 1)),
        "one read takes at most 16 MiB",
    );
    assert!(emu.read(end, 0).unwrap().is_empty());
}

#[test]
fn an_error_of_the_client_ends_the_call_and_not_the_emulator() {
    let pe = pe(&["b801000000 c3"]);
    let mut emu = pe.emu();
    let at = emu.callback(1, Ret::Int, 0).unwrap();
    let text = emu
        .call(&to(at, &[]), &mut |_, _, _| Err(Error::Fault("no".into())))
        .unwrap_err()
        .to_string();
    assert_eq!(text, format!("no, running {at:#x} callback 1"));
    assert_eq!(value(&mut emu, &to(pe.at(0), &[])), 1);
}

// Calls inside a call

const COMPARE: &str = "8b442404 8b00 8b4c2408 2b01 c3"; // *a - *b
const COMPARE_64: &str = "8b01 2b02 c3";

#[test]
fn a_built_in_function_calls_the_program() {
    for (x64, code) in [(false, COMPARE), (true, COMPARE_64)] {
        let mut pe = pe(&[code]);
        pe.x64 = x64;
        let mut emu = pe.emu();
        let numbers = [5u32, 3, 9, 1, 7, 3];
        let table = emu.alloc(24, None, 16).unwrap();
        emu.write(table, &numbers.map(u32::to_le_bytes).concat())
            .unwrap();
        let sort = emu.builtin("qsort", None).unwrap();
        let args = [INT(table), INT(6), INT(4), INT(pe.at(0))];
        let instructions = run(&mut emu, &to(sort, &args)).unwrap().instructions;
        let sorted: Vec<_> = (0..6).map(|i| dword(&emu, table + 4 * i)).collect();
        assert_eq!(sorted, [1, 3, 3, 5, 7, 9], "x64 {x64}");
        // Those of the program count, and the outer call can be too short for them
        assert!(instructions > 5 * if x64 { 3 } else { 5 });
        let short = Call {
            instructions: 12,
            ..to(sort, &args)
        };
        let text = fault(&mut emu, &short);
        has(&text, &format!("running {:#x}", pe.at(0)));
        has(
            &text,
            "raise --max-instructions\n  called by qsort, called from ",
        );
    }
}

#[test]
fn a_fault_under_a_built_in_function_has_both_ends() {
    let pe = pe(&["31c9 8b01 c3"]);
    let mut emu = pe.emu();
    let table = emu.alloc(8, None, 16).unwrap();
    let sort = emu.builtin("qsort", None).unwrap();
    let text = fault(
        &mut emu,
        &to(sort, &[INT(table), INT(2), INT(4), INT(pe.at(0))]),
    );
    has(
        &text,
        "read of 4 bytes at 0x0 in 0x401002, running 0x401000\n",
    );
    has(&text, "\n  called by qsort, called from ");
    let end = format!(", running {sort:#x} qsort");
    assert!(text.ends_with(&end), "{text}");
    // An error of the client goes through the built-in function as it is
    emu.on(pe.at(0), 1, Ret::Int, None).unwrap();
    let args = [INT(table), INT(2), INT(4), INT(pe.at(0))];
    let result = emu.call(&to(sort, &args), &mut |_, _, _| {
        Err(std::io::Error::other("gone").into())
    });
    assert!(matches!(result, Err(Error::Io(_))));
}

#[test]
fn an_inner_call_leaves_the_registers_of_the_outer_one() {
    // 1 in st(0), 5 in ecx and in xmm0, a call to a handler, and their sum
    let pe = pe(&[
        "d9e8 b905000000 f30f2ac1 e830000000 f30f2dc0 01c8 50 da0424 db1c24 58 c3",
        "c3",
        "d9ee d9ee 31c9 0f57c0 fd 31d2 c3",
    ]);
    let mut emu = pe.emu();
    emu.on(pe.at(1), 1, Ret::Int, None).unwrap();
    let returned = emu.call(&to(pe.at(0), &[]), &mut |emu, _, sp| {
        let before = (emu.argument_registers(), emu.read(sp, 16).unwrap());
        for ret in [Ret::Int, Ret::F64] {
            run(
                emu,
                &Call {
                    ret,
                    ..to(pe.at(2), &[INT(1), INT(2)])
                },
            )?;
        }
        assert_eq!(
            (emu.argument_registers(), emu.read(sp, 16).unwrap()),
            before
        );
        Ok(0)
    });
    assert_eq!(returned.unwrap().value, 11);

    let pe = support::pe(&[
        "4883ec28 b905000000 f20f2ac1 e82e000000 f20f2cc0 01c8 4883c428 c3",
        "c3",
        "31c9 0f57c0 c3",
    ]);
    let pe = pe.x64();
    let mut emu = pe.emu();
    emu.on(pe.at(1), 1, Ret::I64, None).unwrap();
    let returned = emu.call(&to(pe.at(0), &[]), &mut |emu, _, _| {
        run(
            emu,
            &to(pe.at(2), &[INT(1), INT(2), INT(3), INT(4), INT(5)]),
        )
        .map(|r| r.value)
    });
    assert_eq!(returned.unwrap().value, 10);

    // The function can write over the place of four arguments, even when it gets none
    let pe = support::pe(&[
        "4883ec28 e837000000 4883c428 c3",
        "c3",
        "48894c2408 4c894c2420 c3",
    ])
    .x64();
    let mut emu = pe.emu();
    emu.on(pe.at(1), 1, Ret::Int, None).unwrap();
    let returned = emu.call(&to(pe.at(0), &[]), &mut |emu, _, sp| {
        let before = emu.read(sp, 64)?;
        run(emu, &to(pe.at(2), &[]))?;
        assert_eq!(emu.read(sp, 64)?, before);
        Ok(0)
    });
    assert!(returned.is_ok());
}

#[test]
fn a_replaced_function_can_reach_itself() {
    // The handler works out n! with a call to the function that it replaced
    fn factorial(emu: &mut Emu, _: u64, sp: u64) -> Result<u64, Error> {
        let n = u64::from(dword(emu, sp + 4));
        let args = [INT(n.saturating_sub(1))];
        let at = BASE32 + TEXT;
        Ok(if n == 0 {
            1
        } else {
            (n * emu.call(&to(at, &args), &mut factorial)?.value) & 0xFFFF_FFFF
        })
    }
    let pe = pe(&["c3"]);
    let mut emu = pe.emu();
    emu.on(pe.at(0), 1, Ret::Int, None).unwrap();
    let mut answer = |n| emu.call(&to(pe.at(0), &[INT(n)]), &mut factorial);
    assert_eq!(answer(10).unwrap().value, 3_628_800);
    // Sixteen calls inside the first one, and no more
    assert_eq!(
        answer(16).unwrap().value,
        (1..=16u64).product::<u64>() & 0xFFFF_FFFF
    );
    has(&refusal(answer(17)), "at most 16 levels deep");
    assert_eq!(answer(3).unwrap().value, 6);
}

#[test]
fn a_fault_in_an_inner_call_is_only_its_own() {
    let pe = pe(&[
        "e83b000000 40 c3",
        "c3",
        "31c9 8b01 c3",
        "53 bb01000000 c3",
        "0f0b",
        "b907000000 89c8 c3",
    ]);
    let mut emu = pe.emu();
    emu.on(pe.at(1), 1, Ret::Int, None).unwrap();
    for _ in 0..2 {
        let returned = emu.call(&to(pe.at(0), &[]), &mut |emu, _, _| {
            has(
                &fault(emu, &to(pe.at(2), &[])),
                "read of 4 bytes at 0x0 in 0x401082, running 0x401080",
            );
            has(&fault(emu, &to(pe.at(3), &[])), "running 0x4010c0");
            has(&fault(emu, &to(pe.at(4), &[])), "invalid instruction");
            has(
                &refusal(run(emu, &to(pe.at(5), &[INT(1 << 40)]))),
                "doesn't fit in 32 bits",
            );
            run(emu, &to(pe.at(5), &[])).map(|r| r.value)
        });
        assert_eq!(returned.unwrap().value, 8);
    }
}

#[test]
fn the_outer_call_pays_for_the_inner_one() {
    // The outer call takes 7, which are a call, a jump, two of the thunk and three after them
    let pe = pe(&[
        "e83b000000 40 40 c3",
        "c3",
        "ebfe",
        "b90a000000 49 75fd c3",
        "9090909090909090 ebf6",
        "e8fbfeffff ebfe",
    ]);
    let mut emu = pe.emu();
    emu.on(pe.at(1), 1, Ret::Int, None).unwrap();
    let mut call = |limit, inner: Call| {
        let mut seen = String::new();
        let outer = Call {
            instructions: limit,
            ..to(pe.at(0), &[])
        };
        let result = emu.call(&outer, &mut |emu, _, _| {
            seen = match run(emu, &inner) {
                Ok(returned) => returned.instructions.to_string(),
                Err(e) => e.to_string(),
            };
            Ok(5)
        });
        (
            seen,
            result
                .map(|r| (r.value, r.instructions))
                .map_err(|e| e.to_string()),
        )
    };
    let alone = 7;
    assert_eq!(
        call(1000, to(pe.at(3), &[])),
        ("22".into(), Ok((7, alone + 22)))
    );
    // The inner call has a limit of its own
    let (seen, result) = call(
        1000,
        Call {
            instructions: 100,
            ..to(pe.at(2), &[])
        },
    );
    has(&seen, "no return after 100 instructions, running 0x401080");
    assert_eq!(result, Ok((7, alone + 100)));
    // It runs out of what is left of the outer one, which ends as well
    let (seen, result) = call(1000, to(pe.at(2), &[]));
    has(&seen, "no return after 998 instructions, running 0x401080");
    has(
        &result.unwrap_err(),
        "no return after 1000 instructions, running 0x401000, at 0x401005, in the call that a handler made to 0x401080, raise",
    );
    // Even when the next block is shorter than the one that didn't fit
    let (seen, result) = call(
        1000,
        Call {
            instructions: 998,
            ..to(pe.at(2), &[])
        },
    );
    has(&seen, "no return after 998 instructions");
    has(&result.unwrap_err(), "raise --max-instructions");
    let (seen, result) = call(24, to(pe.at(3), &[]));
    assert_eq!(seen, "22");
    has(&result.unwrap_err(), "no return after 24 instructions");
    // The last block of the inner call has 1 instruction and 2 are missing
    let (seen, result) = call(22, to(pe.at(3), &[]));
    has(&seen, "no return after ");
    has(
        &result.unwrap_err(),
        "no return after 22 instructions, running 0x401000",
    );
    // Nothing of the inner call fits, and the outer one could still have used what is left
    for limit in [8, 9] {
        let (seen, result) = call(
            10,
            Call {
                instructions: limit,
                ..to(pe.at(4), &[])
            },
        );
        has(&seen, "no return after 0 instructions, running 0x401100");
        has(
            &result.unwrap_err(),
            "no return after 10 instructions, running 0x401000",
        );
    }
    assert_eq!(
        call(
            10,
            Call {
                instructions: 7,
                ..to(pe.at(4), &[])
            }
        )
        .1,
        Ok((7, 7))
    );
    // An inner call that ended well is not where the limit ran out
    let looping = emu.call(
        &Call {
            instructions: 50,
            ..to(pe.at(5), &[])
        },
        &mut |emu, _, _| run(emu, &to(pe.at(3), &[])).map(|r| r.value),
    );
    let text = looping.unwrap_err().to_string();
    has(
        &text,
        "no return after 50 instructions, running 0x401140, at 0x401145, raise --max-instructions",
    );
    // A replaced function that is called on its own has no caller in the program
    let own = emu.call(
        &Call {
            instructions: 50,
            ..to(pe.at(1), &[])
        },
        &mut |emu, _, _| {
            fault(emu, &to(pe.at(2), &[]));
            fault(emu, &to(pe.at(3), &[]));
            Ok(0)
        },
    );
    let text = "no return after 50 instructions, running 0x401040, in a replaced function, in the call that a \
                handler made to 0x4010c0, raise --max-instructions";
    assert_eq!(own.unwrap_err().to_string(), text);
}

#[test]
fn the_outer_call_pays_with_its_time_too() {
    let pe = pe(&["e83b000000 40 c3", "c3", "ebfe"]);
    let mut emu = pe.emu();
    emu.on(pe.at(1), 1, Ret::Int, None).unwrap();
    let limited = |seconds, index| Call {
        seconds,
        instructions: u64::MAX,
        ..to(pe.at(index), &[])
    };
    let mut seen = String::new();
    let result = emu.call(&limited(0.05, 0), &mut |emu, _, _| {
        seen = fault(emu, &limited(1e6, 2));
        Ok(0)
    });
    has(&seen, "no return after the time of the outer call and ");
    has(
        &result.unwrap_err().to_string(),
        "no return after 0.05 s and ",
    );
    // A shorter time of the inner call leaves the rest to the outer one
    let result = emu.call(&limited(60.0, 0), &mut |emu, _, _| {
        has(
            &fault(emu, &limited(0.02, 2)),
            "no return after 0.02 s and ",
        );
        Ok(1)
    });
    assert_eq!(result.unwrap().value, 2);
}

#[test]
fn the_trace_and_the_reads_see_the_inner_call() {
    let pe = pe(&[
        "e83b000000 c3",
        "c3",
        "ff742404 e837000000 59 c3",
        "8b442404 8b4004 c3",
    ]);
    let mut emu = pe.emu();
    emu.on(pe.at(1), 1, Ret::Int, None).unwrap();
    let block = emu.alloc(8, None, 16).unwrap();
    let call = Call {
        trace: true,
        reads: true,
        ..to(pe.at(0), &[])
    };
    let returned = emu.call(&call, &mut |emu, _, _| {
        for (trace, reads) in [(true, false), (false, true)] {
            let refused = run(
                emu,
                &Call {
                    trace,
                    reads,
                    ..to(pe.at(3), &[INT(block)])
                },
            );
            has(&refusal(refused), "belong to the outer call");
        }
        let late = emu.alloc(8, None, 16)?;
        for at in [block, late] {
            assert!(run(emu, &to(pe.at(2), &[INT(at)]))?.trace.is_none());
        }
        Ok(late)
    });
    let returned = returned.unwrap();
    assert_eq!(
        returned.trace.unwrap().entries,
        [pe.at(1), pe.at(2), pe.at(3)]
    );
    assert_eq!(
        returned.reads.unwrap().entries,
        [(block + 4, 4), (returned.value + 4, 4)]
    );
}

#[test]
fn a_state_covers_what_an_inner_call_did() {
    let pe = pe(&["e83b000000 c3", "c3", "ff0500204000 a100204000 c3"]); // f2 counts in a global
    let mut emu = pe.emu();
    emu.on(pe.at(1), 1, Ret::Int, None).unwrap();
    let start = emu.snapshot().unwrap();
    let mut inside = None;
    for _ in 0..2 {
        let returned = emu.call(&to(pe.at(0), &[]), &mut |emu, _, _| {
            assert_eq!(value(emu, &to(pe.at(2), &[])), 1);
            inside = Some(emu.snapshot()?);
            run(emu, &to(pe.at(2), &[])).map(|r| r.value)
        });
        assert_eq!(returned.unwrap().value, 2);
        emu.restore(start).unwrap();
        assert_eq!(dword(&emu, pe.base() + DATA), 0);
    }
    emu.restore(inside.unwrap()).unwrap();
    assert_eq!(value(&mut emu, &to(pe.at(2), &[])), 2);
}

#[test]
fn an_inner_call_needs_a_stack() {
    // The code jumps to the handler with a stack pointer that is not one
    let pe = pe(&["8b442404 bc10000000 ffe0", "c3"]);
    let mut emu = pe.emu();
    let handler = emu.callback(1, Ret::Int, 0).unwrap();
    let text = emu.call(&to(pe.at(0), &[INT(handler)]), &mut |emu, _, _| {
        has(&refusal(run(emu, &to(pe.at(1), &[]))), "are not all mapped");
        Ok(0)
    });
    has(&text.unwrap_err().to_string(), "read of 4 bytes at 0x10");
    assert!(run(&mut emu, &to(pe.at(1), &[])).is_ok());
}
