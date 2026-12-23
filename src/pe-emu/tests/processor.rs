//! What the program sees of the processor, and the instructions that the emulator gets wrong.

mod support;

use pe_emu::{Arg, Call, Emu, Options, Ret};
use support::*;

const INT: fn(u64) -> Arg = Arg::Int;

fn float<'a>(addr: u64, args: &'a [Arg]) -> Call<'a> {
    Call {
        ret: Ret::F64,
        ..to(addr, args)
    }
}

// Ring 3

#[test]
fn segments_are_those_of_a_program_in_64_bit_windows() {
    // Two selectors each, in the halves of eax
    let pe = pe(&[
        "8cc8 c1e010 668cd0 c3", // cs and ss
        "8ce0 c1e010 668cd8 c3", // fs and ds
        "8cc0 c1e010 668ce8 c3", // es and gs
        "b853000000 0f03c0 c3",  // the limit of the one in fs
    ]);
    let mut emu = pe.emu();
    assert_eq!(value(&mut emu, &to(pe.at(0), &[])), 0x0023_002B);
    assert_eq!(value(&mut emu, &to(pe.at(1), &[])), 0x0053_002B);
    assert_eq!(value(&mut emu, &to(pe.at(2), &[])), 0x002B_002B);
    assert_eq!(value(&mut emu, &to(pe.at(3), &[])), 0xFFF);
    let pe = support::pe(&["8cc8 c1e010 668cd0 c3"]).x64();
    assert_eq!(value(&mut pe.emu(), &to(pe.at(0), &[])), 0x0033_002B);
}

#[test]
fn instructions_of_the_system_are_faults() {
    let code = [
        "f4 c3",                         // hlt
        "fa c3",                         // cli
        "ec c3",                         // in al, dx
        "0f20c0 c3",                     // mov eax, cr0
        "0f011424 c3",                   // lgdt [esp]
        "0f23f8 c3",                     // mov dr7, eax
        "0f32 c3",                       // rdmsr
        "b818000000 8ed8 c3",            // the data segment of the system in ds
        "9a00000000 1800 c3",            // a far call to it
        "9a00000000 0000 c3",            // a far call to nothing
        "6a18 6800104000 cb",            // a far return to it
        "6800104000 6a18 6800104000 cf", // a return from an interrupt to it
    ];
    let pe = pe(&code);
    let mut emu = pe.emu();
    for (index, code) in code.iter().enumerate() {
        let text = fault(&mut emu, &to(pe.at(index), &[]));
        assert!(
            text.starts_with("general protection fault (interrupt 13) in 0x401"),
            "{code}, {text}"
        );
    }
    // The next call has the processor of the first one
    let pe = support::pe(&["f4 c3", "b807000000 c3"]).x64();
    let mut emu = pe.emu();
    has(
        &fault(&mut emu, &to(pe.at(0), &[])),
        "general protection fault (interrupt 13) in 0x140001000",
    );
    assert_eq!(value(&mut emu, &to(pe.at(1), &[])), 7);
}

#[test]
fn the_descriptors_and_the_harness_take_no_writes() {
    for x64 in [false, true] {
        let mut pe = pe(&[if x64 {
            "c70107000000 c3"
        } else {
            "8b442404 c70007000000 c3"
        }]);
        pe.x64 = x64;
        let mut emu = pe.emu();
        let callback = emu.callback(1, Ret::Int, 0).unwrap();
        for at in [emu.teb() + 0x4020, callback, callback - 0x10] {
            has(
                &fault(&mut emu, &to(pe.at(0), &[INT(at)])),
                &format!("write of 4 bytes at {at:#x}, which is read-only, in 0x"),
            );
        }
        // The rest of the thread block belongs to the program
        let at = emu.teb() + 0x34;
        value(&mut emu, &to(pe.at(0), &[INT(at)]));
        assert_eq!(dword(&emu, at), 7);
    }
}

#[test]
fn every_bit_of_an_address_counts() {
    let pe = pe(&[
        "488b01 c3",         // mov rax, [rcx]
        "488911 c3",         // mov [rcx], rdx
        "ffe1",              // jmp rcx
        "48893424 5e 5e c3", // a write and two reads of the stack, and rsi is lost
    ])
    .x64();
    let mut emu = pe.emu();
    let block = emu.alloc(8, None, 16).unwrap();
    value(&mut emu, &to(pe.at(1), &[INT(block), INT(7)]));
    assert_eq!(value(&mut emu, &to(pe.at(0), &[INT(block)])), 7);
    for bit in 47..64 {
        let at = block | 1 << bit;
        for (index, kind) in [(0, "read"), (1, "write")] {
            has(
                &fault(&mut emu, &to(pe.at(index), &[INT(at), INT(8)])),
                &format!("{kind} of 8 bytes at {at:#x} in 0x14000"),
            );
        }
        let code = pe.at(0) | 1 << bit;
        for call in [to(pe.at(2), &[INT(code), INT(8)]), to(code, &[INT(block)])] {
            has(&fault(&mut emu, &call), &format!("at {code:#x}"));
        }
        assert!(emu.read(at, 1).is_err() && emu.write(at, &[1]).is_err());
    }
    assert_eq!(value(&mut emu, &to(pe.at(0), &[INT(block)])), 7);
}

// Instructions that the emulator gets wrong

#[test]
fn avx_stops_the_run_and_the_rest_of_vex_goes_on() {
    let pe = pe(&[
        // A store, and then an addition in the same block
        "c70500204000 01000000 c5f858c1 c3",
        "c5fa59c1 c3",                     // vmulss
        "62f17c4858c1 c3",                 // vaddps of 512 bits
        "c5f877 c3",                       // vzeroupper
        "8b4c2404 8b542408 c4e270f2c2 c3", // andn
        "8b4c2404 8b542408 c4e271f7c2 c3", // shlx
    ]);
    let mut emu = pe.emu();
    let args = [INT(0b1100), INT(0b1010)];
    let text = fault(&mut emu, &to(pe.at(0), &[]));
    assert_eq!(
        text,
        "unsupported instruction in 0x40100a, running 0x401000\n  0x401000  mov dword ptr [0x402000], 0x1\n  0x40100a  vaddps xmm0, xmm0, xmm1"
    );
    assert_eq!(dword(&emu, pe.base() + DATA), 1);
    for index in [1, 2, 3] {
        for _ in 0..2 {
            let text = fault(&mut emu, &to(pe.at(index), &args));
            let start = format!("unsupported instruction in {:#x}, ", pe.at(index));
            assert!(text.starts_with(&start), "{text}");
        }
    }
    assert_eq!(value(&mut emu, &to(pe.at(4), &args)), 0b0010);
    assert_eq!(value(&mut emu, &to(pe.at(5), &args)), 0b1010 << 0b1100);
    let pe = support::pe(&["c5fb59c1 c3"]).x64();
    has(
        &fault(&mut pe.emu(), &float(pe.at(0), &[double(2.0), double(3.0)])),
        "vmulsd xmm0, xmm0, xmm1",
    );
}

#[test]
fn instructions_that_no_processor_has_are_invalid() {
    // A `lock` in front of `fsin`, and `extrq` with an operand in memory
    for code in ["f0d9fe c3", "660f7844240c04 c3", "0fff c3"] {
        for x64 in [false, true] {
            let mut pe = pe(&[code]);
            pe.x64 = x64;
            let text = fault(&mut pe.emu(), &to(pe.at(0), &[]));
            let start = format!("invalid instruction in {:#x}, running ", pe.at(0));
            assert!(text.starts_with(&start), "{code}, {text}");
        }
    }
}

#[test]
fn instructions_that_the_processor_lacks_stop_the_run() {
    for code in [
        "c7f800000000 c3", // xbegin
        "66c7f80000 c3",
        "c6f801 c3",       // xabort
        "660f78c1080c c3", // extrq xmm1, 8, 12
        "660f79ca c3",     // extrq xmm1, xmm2
        "f20f78ca080c c3", // insertq xmm1, xmm2, 8, 12
        "f20f79ca c3",     // insertq xmm1, xmm2
    ] {
        for x64 in [false, true] {
            let mut pe = pe(&[code]);
            pe.x64 = x64;
            let text = fault(&mut pe.emu(), &to(pe.at(0), &[]));
            let start = format!("unsupported instruction in {:#x}, running ", pe.at(0));
            assert!(text.starts_with(&start), "{code}, {text}");
        }
    }
}

#[test]
fn an_instruction_that_would_end_this_process_is_a_fault() {
    for x64 in [false, true] {
        let argument = if x64 { "89c8" } else { "8b442404" };
        let mut pe = pe(&[
            // lock bts eax, ecx, alone and after more prefixes
            "f00fabc8 c3",
            "66f0670fbae001 c3",
            // The same after a division by zero
            "31c9 f7f1 f00fabc8 c3",
            // It only gets there with an argument of zero
            &format!("{argument} 85c0 7406 b807000000 c3 f00fbbc8 c3"),
            // It is only data
            "b809000000 c3 f00fa3c8 f00fb3c8",
            // A float, which goes through the code of the harness on x86
            if x64 { "f20f2ac1 c3" } else { "d9e8 c3" },
        ]);
        pe.x64 = x64;
        let mut emu = pe.emu();
        for _ in 0..2 {
            for index in [0, 1] {
                let text = fault(&mut emu, &to(pe.at(index), &[]));
                let start = format!("invalid instruction in {:#x}, running ", pe.at(index));
                assert!(text.starts_with(&start), "{text}");
            }
            let text = fault(&mut emu, &to(pe.at(2), &[]));
            has(&text, "division error (interrupt 0) in ");
            let returned = run(&mut emu, &to(pe.at(3), &[INT(1)])).unwrap();
            assert_eq!((returned.value, returned.instructions), (7, 5));
            let text = fault(&mut emu, &to(pe.at(3), &[INT(0)]));
            let place = pe.at(3) + if x64 { 12 } else { 14 };
            has(&text, &format!("invalid instruction in {place:#x}, "));
            assert_eq!(value(&mut emu, &to(pe.at(4), &[])), 9);
            let one = value(&mut emu, &float(pe.at(5), &[INT(1)]));
            assert_eq!(f64::from_bits(one), 1.0);
        }
        // Other code in the same place, and that one again
        emu.write(pe.at(0), &hex("31c0 ffc0 c3")).unwrap();
        assert_eq!(value(&mut emu, &to(pe.at(0), &[])), 1);
        emu.write(pe.at(0), &hex("f00fabc8 c3")).unwrap();
        has(
            &fault(&mut emu, &to(pe.at(0), &[])),
            "invalid instruction in ",
        );
    }
}

#[test]
fn bmi_has_the_results_of_a_processor() {
    const CARRY: u64 = 1;
    const ZERO: u64 = 0x40;
    const SIGN: u64 = 0x80;
    let high = 0xFFFF_FFFF_0000_0000;
    // The flags at the start of a call are all clear
    for (code, args, result, flags) in [
        ("c4e2f8f3d9", [0b1100, 0], 0b100, CARRY), // blsi rax, rcx
        ("c4e2f8f3d9", [1 << 63, 0], 1 << 63, CARRY | SIGN),
        ("c4e278f3d9", [high, 0], 0, ZERO), // blsi eax, ecx
        ("c4e278f3d9", [high | 6, 0], 2, CARRY),
        ("c4e2e8f7c1", [0x1234_5678, 0x0C04], 0x567, 0), // bextr rax, rcx, rdx
        ("c4e2e8f7c1", [u64::MAX, 0x4000], u64::MAX, SIGN),
        ("c4e268f7c1", [high, 0x0410], 0, ZERO), // bextr eax, ecx, edx
        ("c4e268f7c1", [high | 1 << 31, 0x2000], 1 << 31, SIGN),
        ("c4e2e8f5c1", [u64::MAX, 63], u64::MAX >> 1, 0), // bzhi rax, rcx, rdx
        ("c4e2e8f5c1", [0, 64], 0, CARRY | ZERO),
        ("c4e268f5c1", [u64::MAX, high | 4], 0xF, 0), // bzhi eax, ecx, edx
        ("c4e268f5c1", [u64::MAX, 32], 0xFFFF_FFFF, CARRY | SIGN),
        ("c4e273f5c2", [u64::MAX, high | 0x8000_0001], 0x8000_0001, 0), // pdep eax, ecx, edx
        ("c4e2f3f5c2", [u64::MAX, high], high, 0),                      // pdep rax, rcx, rdx
    ] {
        let pe = pe(&[&format!("{code} c3"), &format!("{code} 9c 58 c3")]).x64();
        let mut emu = pe.emu();
        let args = args.map(INT);
        let what = format!("{code} {args:x?}");
        let returned = run(&mut emu, &to(pe.at(0), &args)).unwrap();
        assert_eq!(
            (returned.value, returned.instructions),
            (result, 2),
            "{what}"
        );
        let seen = value(&mut emu, &to(pe.at(1), &args));
        assert_eq!(seen & (0x801 | ZERO | SIGN), flags, "{what}");
    }
    // The flags that they leave aren't those of before, and `rorx` and `pdep` leave them alone
    for (code, flags) in [
        ("c4e2f8f3d9", CARRY),
        ("c4e268f7c1", ZERO),
        ("c4e273f5c2", 0x8C1),
        ("c4e37bf0c108", 0x8C1),
    ] {
        // push 0x8C1, popfq, the instruction, pushfq, pop rax
        let pe = pe(&[&format!("68c1080000 9d {code} 9c 58 c3")]).x64();
        let seen = value(&mut pe.emu(), &to(pe.at(0), &[INT(2), INT(0)]));
        assert_eq!(seen & 0x8C1, flags, "{code}");
    }
}

#[test]
fn bmi_takes_an_operand_from_memory() {
    let pe64 = pe(&[
        "c4e2f8f35cd108 c3",                                   // blsi rax, [rcx+rdx*8+8]
        "c4e37bf0050600000008 c3 cccccccccc 78563412",         // rorx eax, [rip+6], 8
        "c4e3fbf0050600000008 c3 cccccccccc f0debc9a78563412", // rorx rax, [rip+6], 8
        "65c4e2f8f31c2510100000 c3",                           // blsi rax, gs:[0x1010]
        "0fa40d0000000004 c3",                                 // shld [rip], ecx, 4
        "480fac0d0000000004 c3",                               // shrd [rip], rcx, 4
    ])
    .x64();
    let mut emu = pe64.emu();
    let block = emu.alloc(32, Some("numbers"), 16).unwrap();
    emu.write(block + 24, &0xC000u64.to_le_bytes()).unwrap();
    let args = [INT(block), INT(2)];
    let call = Call {
        reads: true,
        ..to(pe64.at(0), &args)
    };
    let returned = run(&mut emu, &call).unwrap();
    assert_eq!(returned.value, 0x4000);
    assert_eq!(returned.reads.unwrap().entries, [(block + 24, 8)]);
    assert_eq!(value(&mut emu, &to(pe64.at(1), &[])), 0x7812_3456);
    assert_eq!(value(&mut emu, &to(pe64.at(2), &[])), 0xF012_3456_789A_BCDE);
    emu.write(emu.teb() + 0x1010, &6u64.to_le_bytes()).unwrap();
    assert_eq!(value(&mut emu, &to(pe64.at(3), &[])), 2);
    for index in [4, 5] {
        has(
            &fault(&mut emu, &to(pe64.at(index), &[])),
            &format!("unsupported instruction in {:#x}", pe64.at(index)),
        );
    }
    has(
        &fault(&mut emu, &to(pe64.at(0), &[INT(16), INT(1)])),
        &format!("read of 8 bytes at 0x20 in {:#x}", pe64.at(0)),
    );
    // mov eax, [esp+8] and bextr eax, [esp+4], eax, and then blsi eax, fs:[0x1010]
    let pe32 = pe(&[
        "8b442408 c4e278f7442404 c3",
        "64c4e278f31d10100000 c3",
        "8b4c2404 64c4e278f319 c3",
    ]);
    let mut emu = pe32.emu();
    let args = [INT(0x1234_5678), INT(0x0C04)];
    assert_eq!(value(&mut emu, &to(pe32.at(0), &args)), 0x567);
    emu.write(emu.teb() + 0x1010, &6u32.to_le_bytes()).unwrap();
    assert_eq!(value(&mut emu, &to(pe32.at(1), &[])), 2);
    // An address before the start of the segment goes around
    let number = pe32.base() + DATA;
    emu.write(number, &12u32.to_le_bytes()).unwrap();
    let below = number.wrapping_sub(emu.teb()) & 0xFFFF_FFFF;
    assert_eq!(value(&mut emu, &to(pe32.at(2), &[INT(below)])), 4);
}

#[test]
fn both_halves_of_a_result_are_right_when_the_operands_are_one_register() {
    let words = [1, 2, 3, 4, 0x7FFF, 1, 0x8000, 1];
    let values: Vec<u8> = words.iter().flat_map(|w: &u16| w.to_le_bytes()).collect();
    for (opcode, half) in [
        ("01", [3, 7, 0x8000, 0x8001]),           // phaddw
        ("02", [4, 6, 0xFFFF, 2]),                // phaddd
        ("03", [3, 7, 0x7FFF, 0x8001]),           // phaddsw
        ("05", [0xFFFF, 0xFFFF, 0x7FFE, 0x7FFF]), // phsubw
        ("06", [0xFFFE, 0xFFFD, 0xFFFF, 0xFFFF]), // phsubd
        ("07", [0xFFFF, 0xFFFF, 0x7FFE, 0x8000]), // phsubsw
    ] {
        for x64 in [false, true] {
            let argument = if x64 { "" } else { "8b4c2404" };
            // Loads a register, runs the instruction and stores the result
            let mut functions = vec![
                format!("{argument} f30f6f19 660f38{opcode}db f30f7f19 c3"), // xmm3
                format!("{argument} 0f6f29 0f38{opcode}ed 0f7f29 0f77 c3"),  // mm5
                format!("{argument} f30f6f19 660fefe4 660f38{opcode}dc f30f7f19 c3"), // xmm3 and a zero in xmm4
            ];
            if x64 {
                // xmm9, which xmm1 keeps for the caller
                functions.push(format!(
                    "66410f6fc9 f3440f6f09 66450f38{opcode}c9 f3440f7f09 66440f6fc9 c3"
                ));
            }
            let functions: Vec<&str> = functions.iter().map(String::as_str).collect();
            let mut pe = pe(&functions);
            pe.x64 = x64;
            let mut emu = pe.emu();
            let block = emu.alloc(16, None, 16).unwrap();
            for index in 0..functions.len() {
                emu.write(block, &values).unwrap();
                value(&mut emu, &to(pe.at(index), &[INT(block)]));
                let seen = emu.read(block, 16).unwrap();
                let (seen, _) = seen.as_chunks::<2>();
                let seen: Vec<u16> = seen.iter().map(|w| u16::from_le_bytes(*w)).collect();
                let expected = match index {
                    1 => [&half[..2], &half[..2], &words[4..]].concat(),
                    2 => [&half[..], &[0; 4]].concat(),
                    _ => half.repeat(2),
                };
                assert_eq!(seen, expected, "{opcode} {index} {x64}");
            }
        }
    }
}

#[test]
fn an_mmx_instruction_takes_the_whole_x87_stack() {
    // fld1, phaddd mm2, mm2 and fnstenv [ecx], and the same with paddd mm2, mm3, which only the emulator runs
    let pe = pe(&[
        "8b4c2404 d9e8 0f3802d2 d931 c3",
        "8b4c2404 d9e8 0ffed3 d931 c3",
    ]);
    let mut emu = pe.emu();
    let block = emu.alloc(28, None, 16).unwrap();
    for index in [0, 1] {
        value(&mut emu, &to(pe.at(index), &[INT(block)]));
        let top = dword(&emu, block + 4) >> 11 & 7;
        let tags = dword(&emu, block + 8);
        let empty = (0..8).filter(|n| tags >> (2 * n) & 3 == 3).count();
        assert_eq!((top, empty), (0, 0), "{index}");
    }
}

#[test]
fn texts_are_found_inside_others() {
    // The text to look for, where to look, and in the last one the lengths of both
    let pe64 = pe(&[
        "f30f6f01 660f3a63020c 89c8 c3",                        // pcmpistri
        "f30f6f09 660f3a620a4c f30f7f01 c3", // pcmpistrm that leaves a mask in the first text
        "f30f6f01 4989d2 4489c0 4489ca 66410f3a61020c 89c8 c3", // pcmpestri
        "f30f6f01 4989d2 4c89c0 4c89ca 66490f3a61020c 89c8 c3", // the one with 64-bit lengths
        "f30f6f01 660f3a63020c 9c 58 c3",    // the flags of the first one
        "f30f6f01 660f3a630218 89c8 c3",     // the first place where they differ
        "f30f6f01 4989d2 4489c0 4489ca 66410f3a60020c 660f7ec0 c3", // pcmpestrm, with a bit for each place
        "f30f6f01 4989d2 4c89c0 4c89ca 66490f3a60020c 660f7ec0 c3", // the one with 64-bit lengths
    ])
    .x64();
    let mut emu = pe64.emu();
    let (short, long) = (
        emu.alloc(16, None, 16).unwrap(),
        emu.alloc(32, None, 16).unwrap(),
    );
    emu.write(short, b"lo").unwrap();
    emu.write(long + 1, b"hello lo world").unwrap();
    let texts = [INT(short), INT(long + 1)];
    let returned = run(&mut emu, &to(pe64.at(0), &texts)).unwrap();
    assert_eq!((returned.value, returned.instructions), (3, 4));
    // Carry for something found, and zero and sign for texts that end there
    assert_eq!(value(&mut emu, &to(pe64.at(4), &texts)) & 0x8D5, 0xC1);
    assert_eq!(
        value(&mut emu, &to(pe64.at(5), &[INT(short), INT(long + 4)])),
        2
    );
    for index in [2, 3] {
        for (lengths, place) in [
            ([2, 14], 3),
            ([-2, -14], 3),
            ([2, 3], 16),
            ([0, 14], 0),
            // Its positive value doesn't fit in 32 bits
            ([2, i32::MIN.into()], 3),
            ([2, i64::MIN], if index == 2 { 16 } else { 3 }),
        ] {
            let lengths = lengths.map(|n: i64| INT(n.cast_unsigned()));
            let args = [&texts[..], &lengths].concat();
            let seen = value(&mut emu, &to(pe64.at(index), &args));
            assert_eq!(seen, place, "{index} {lengths:x?}");
            let mask = value(&mut emu, &to(pe64.at(index + 4), &args)) as u16;
            assert_eq!(u64::from(mask.trailing_zeros()), place, "{lengths:x?}");
        }
    }
    value(&mut emu, &to(pe64.at(1), &texts));
    let mut mask = [0; 16];
    [3, 6].iter().for_each(|n| mask[*n] = 0xFF);
    assert_eq!(emu.read(short, 16).unwrap(), mask);
    has(
        &fault(&mut emu, &to(pe64.at(0), &[INT(short), INT(8)])),
        "read of 16 bytes at 0x8 in 0x140001004",
    );
    let pe32 = pe(&["8b4c2404 f30f6f01 8b4c2408 660f3a63010c 89c8 c3"]);
    let mut emu = pe32.emu();
    let block = emu.alloc(32, None, 16).unwrap();
    emu.write(block, b"wo").unwrap();
    emu.write(block + 16, b"hello world").unwrap();
    let args = [INT(block), INT(block + 16)];
    assert_eq!(value(&mut emu, &to(pe32.at(0), &args)), 6);
}

/// The remainder as the C library of x86 works it out.
const FMOD: &str = "dd44240c dd442404 d9f8 dfe0 9e 7af9 ddd9 c3";
const SIN: &str = "dd442404 d9fe c3";
const LN: &str = "d9ed dd442404 d9f1 c3";
const TWO_TO_X_LESS_1: &str = "dd442404 d9f0 c3";

#[test]
fn x87_functions_have_the_precision_of_a_processor() {
    let pe = pe(&[FMOD, SIN, LN, TWO_TO_X_LESS_1]);
    let mut emu = pe.emu();
    let mut call =
        |index: usize, args: &[Arg]| f64::from_bits(value(&mut emu, &float(pe.at(index), args)));
    // The remainder is always exact
    let mut seed = 1u64;
    let mut random = |scale: i32| {
        seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
        (1.0 + (seed >> 12) as f64 / (1u64 << 52) as f64) * 2f64.powi((seed % 61) as i32 - scale)
    };
    for (x, y) in [(100_000.3, 0.1), (1e15, 0.1), (5.5, 2.0), (-7.5, 2.0)]
        .into_iter()
        .chain((0..200).map(|_| (random(10), random(40))))
    {
        assert_eq!(call(0, &[double(x), double(y)]), x % y, "{x} % {y}");
    }
    // The processor divides by a pi of 66 bits, and the real sine is -0.4875060250875107
    let sine = call(1, &[double(1e10)]);
    assert!((sine - -0.487_506_025_076_270_06).abs() < 1e-15, "{sine}");
    assert!((call(1, &[double(1.0)]) - 1f64.sin()).abs() < 2e-16);
    assert!((call(2, &[double(10.0)]) - 10f64.ln()).abs() < 5e-16);
    assert_eq!(call(2, &[double(0.0)]), f64::NEG_INFINITY);
    assert!(call(2, &[double(-1.0)]).is_nan());
    let small = call(3, &[double(1e-10)]);
    let real = (1e-10 * std::f64::consts::LN_2).exp_m1();
    assert!((small / real - 1.0).abs() < 1e-15, "{small} {real}");
}

#[test]
fn each_x87_function_has_its_own_result() {
    use std::f64::consts::{LN_2, SQRT_2};
    let infinity = f64::INFINITY;
    // The second argument is the one on top of the stack
    for (name, code, args, expected) in [
        ("f2xm1", "d9f0", [0.0, 0.5], SQRT_2 - 1.0),
        ("fyl2x", "d9f1", [3.0, 8.0], 9.0),
        ("fptan", "d9f2 ddd8", [0.0, 0.5], 0.5f64.tan()),
        ("the 1 of fptan", "d9f2", [0.0, 0.5], 1.0),
        ("fpatan", "d9f3", [1.0, 2.0], 0.5f64.atan()),
        ("the exponent of fxtract", "d9f4 ddd8", [0.0, 10.0], 3.0),
        ("the fraction of fxtract", "d9f4 ddd9", [0.0, 10.0], 1.25),
        ("fxtract", "d9f4 ddd8", [0.0, -infinity], infinity),
        ("fprem1", "d9f5", [2.0, 5.5], -0.5),
        ("fprem", "d9f8", [2.0, 5.5], 1.5),
        ("fyl2xp1", "d9f9", [2.0, 0.25], 2.0 * 0.25f64.ln_1p() / LN_2),
        ("the sine of fsincos", "d9fb ddd8", [0.0, 0.5], 0.5f64.sin()),
        (
            "the cosine of fsincos",
            "d9fb ddd9",
            [0.0, 0.5],
            0.5f64.cos(),
        ),
        ("fscale", "d9fd", [2.7, 3.0], 12.0),
        ("fscale", "d9fd", [infinity, 3.0], infinity),
        ("fscale", "d9fd", [infinity, 0.0], f64::NAN),
        ("fsin", "d9fe", [0.0, 0.5], 0.5f64.sin()),
        ("fcos", "d9ff", [0.0, 0.5], 0.5f64.cos()),
    ] {
        let pe = pe(&[&format!("dd442404 dd44240c {code} c3")]);
        let args = args.map(double);
        let result = f64::from_bits(value(&mut pe.emu(), &float(pe.at(0), &args)));
        let near = (result / expected - 1.0).abs() < 1e-15;
        let same = result == expected || (result.is_nan() && expected.is_nan());
        assert!(near || same, "{name}, {result}");
    }
}

#[test]
fn an_exception_that_the_program_unmasks_stays_out_of_this_process() {
    // 1 * log2(-1) and the sine of that, and then the control word after a function
    let pe = pe(&[
        "d9e8 d9e8 d9e0 d9f1 d9fe c3",
        "d9e8 d9fe ddd8 51 d93c24 58 0fb7c0 c3",
    ]);
    let mut emu = pe.open(Options {
        fpcw: 0x1332,
        ..Options::default()
    });
    let result = value(&mut emu, &float(pe.at(0), &[]));
    assert!(f64::from_bits(result).is_nan());
    assert_eq!(value(&mut emu, &to(pe.at(1), &[])), 0x1332);
}

/// Writes code to the heap, at some place of its pages.
fn place(emu: &mut Emu, code: &[u8], offset: u64) -> u64 {
    let size = offset + code.len() as u64;
    let at = emu.alloc(size, None, 4096).unwrap() + offset;
    emu.write(at, code).unwrap();
    at
}

#[test]
fn code_can_have_any_number_of_instructions_that_run_outside_the_emulator() {
    // 1 and its cosine many times over, alone, between other instructions, and in blocks of their own that are more
    // than the hooks that the emulator can have
    let pe = pe(&["c3"]);
    for (after, each, count) in [
        ("", 1, 600),
        ("9090909090909090", 9, 100),
        ("eb00", 2, 1500),
    ] {
        let step = hex(&format!("d9ff {after}"));
        let code = [&hex("d9e8")[..], &step.repeat(count), &hex("ddd8 c3")].concat();
        let mut emu = pe.emu();
        let at = place(&mut emu, &code, 0);
        let all = each * count as u64 + 3;
        for _ in 0..2 {
            assert_eq!(run(&mut emu, &to(at, &[])).unwrap().instructions, all);
        }
        for instructions in [all - 1, all / 2, 2, 1] {
            let short = Call {
                instructions,
                ..to(at, &[])
            };
            has(&fault(&mut emu, &short), "no return after ");
        }
    }
}

#[test]
fn a_row_of_x87_instructions_can_have_any_length() {
    // 1 doubled many times over, in one page or in more, reached from another page and without leaving the first
    for x64 in [false, true] {
        let mut pe = pe(&[if x64 {
            "4883ec28 ffd2 4883c428 c3"
        } else {
            "8b4c2404 ff542408 c3"
        }]);
        pe.x64 = x64;
        for (count, offset) in [
            (200, 0x100),
            (230, 0),
            // Two pages that would each fit without hooks
            (236, 0x1000 - 238),
            (300, 0x1000 - 302),
            // One that needs them, before or after one that doesn't
            (235, 0x1000 - 282),
            (1000, 0x1000 - 200),
            (460, 0x1000 - 460),
            (1000, 0xE00),
            (1000, 0x1000 - 2),
        ] {
            // The result goes to where rcx or ecx points
            let code = [hex("d9e8"), hex("d8c0").repeat(count), hex("dd19 c3")].concat();
            let mut emu = pe.emu();
            let result = emu.alloc(8, None, 16).unwrap();
            let at = place(&mut emu, &code, offset);
            let args = [INT(result), INT(at)];
            let call = to(pe.at(0), &args);
            // To list the reads, it drops what was translated and its hooks
            for reads in [false, false, true, false] {
                let call = Call { reads, ..call };
                let returned = run(&mut emu, &call).unwrap();
                let calls = if x64 { 4 } else { 3 };
                assert_eq!(returned.instructions, count as u64 + 3 + calls);
                let seen = emu.read(result, 8).unwrap();
                let seen = f64::from_le_bytes(seen.try_into().unwrap());
                assert_eq!(seen, 2f64.powi(count as i32), "{x64} {count} {offset:#x}");
                emu.write(result, &[0; 8]).unwrap();
            }
            // The limit is as exact as in other code
            let short = Call {
                instructions: count as u64 + 2,
                ..call
            };
            has(&fault(&mut emu, &short), "no return after ");
        }
    }
}

#[test]
fn a_row_that_the_emulator_cannot_hold_runs_in_pieces() {
    // fxch, insertps that clears a register, pshufd, a load of fs, two of these with instructions of other lengths, and
    // into, which only 32 bits have
    let both = &[false, true][..];
    for (row, each, count, programs) in [
        ("d9c9", 1, 600, both),
        ("d9c9", 1, 2500, both),
        ("660f3a21c00f", 1, 1500, both),
        ("660f70c104", 1, 600, both),
        ("8ee0", 1, 1500, both),
        ("d9c9 660f3a21c00f 6666d9c9", 3, 300, both),
        ("dcc9 90 dcc9 dcc9 0f1f00", 5, 400, both),
        ("ce", 1, 3000, &[false]),
        ("d9c9 cecece 8ee0", 5, 400, &[false]),
    ] {
        for &x64 in programs {
            let mut pe = pe(&["b807000000 c3"]);
            pe.x64 = x64;
            for offset in [0x7F, 0x80, 0xFFF] {
                let mut emu = pe.emu();
                // It goes three times over the row
                let row = hex(row).repeat(count);
                let back = (-(row.len() as i32) - 8).to_le_bytes();
                let code = [
                    &hex("b903000000 8ce0")[..],
                    &row,
                    &hex("ffc9 0f85"),
                    &back,
                    &hex("c3"),
                ];
                let at = place(&mut emu, &code.concat(), offset);
                let all = 3 * (each * count as u64 + 2) + 3;
                for reads in [false, true, false] {
                    let call = Call {
                        reads,
                        ..to(at, &[])
                    };
                    assert_eq!(run(&mut emu, &call).unwrap().instructions, all);
                }
                let short = Call {
                    instructions: all - 1,
                    ..to(at, &[])
                };
                has(&fault(&mut emu, &short), "no return after ");
                assert_eq!(value(&mut emu, &to(pe.at(0), &[])), 7);
            }
        }
    }
}

#[test]
fn a_row_of_an_instruction_that_stops_the_run_is_also_translated_in_pieces() {
    // extrq, which the emulator translates with the rest of its block before anything runs
    let row = [hex("90"), hex("660f78c10408").repeat(600)].concat();
    for x64 in [false, true] {
        let mut pe = pe(&["b807000000 c3"]);
        pe.x64 = x64;
        for offset in [0x7F, 0x80, 0xFFF] {
            let mut emu = pe.emu();
            let at = place(&mut emu, &row, offset);
            let text = fault(&mut emu, &to(at, &[]));
            has(
                &text,
                &format!("unsupported instruction in mem0+{:#x}", offset + 1),
            );
            assert_eq!(value(&mut emu, &to(pe.at(0), &[])), 7);
        }
    }
}

#[test]
fn a_row_that_grows_with_the_next_page_is_cut_before_it() {
    // 224 fxch and an fadd that ends in the next page. They still fit in one block when a return comes after them
    let row = [hex("d9c9").repeat(224), hex("d805")].concat();
    let start = 0x1000 - row.len();
    // The operand of the fadd and the byte after it are a jump to the start of the row, and more fxch come then
    let back = (start as i32 - 0x1005).to_le_bytes();
    let more = [
        &[0xE9][..],
        &back,
        &hex("c9"),
        &hex("d9c9").repeat(100),
        &hex("c3"),
    ]
    .concat();
    let pe = pe(&["b807000000 c3"]);
    let mut emu = pe.emu();
    let at = emu.alloc(0x2000, None, 4096).unwrap();
    emu.write(at + start as u64, &row).unwrap();
    emu.write(at + 0x1000, &hex("10000000 c3")).unwrap();
    let text = fault(&mut emu, &to(at + start as u64, &[]));
    has(&text, "read of 4 bytes at 0x10 in mem0+0xffe, ");
    // It starts in the middle of the fadd, and gets to it again from the row
    emu.write(at + 0x1000, &more).unwrap();
    for _ in 0..2 {
        let text = fault(&mut emu, &to(at + 0x1000, &[]));
        has(&text, "read of 4 bytes at 0x");
        has(&text, " in mem0+0xffe, running mem0+0x1000");
    }
    assert_eq!(value(&mut emu, &to(pe.at(0), &[])), 7);
}

#[test]
fn a_row_can_start_before_code_that_already_ran() {
    // Each of them fits in a block with hooks, and both don't
    let pe = pe(&["c3"]);
    let mut emu = pe.emu();
    let at = emu.alloc(0x3000, None, 4096).unwrap();
    let row = |count| hex("660f3a21c00f").repeat(count);
    let later = [row(110), hex("b807000000 c3")].concat();
    // The first page is long on its own only with the second one of these
    for before in [45, 50] {
        emu.write(at, &[0; 0x1000]).unwrap();
        emu.write(at + 0x1000, &later).unwrap();
        assert_eq!(value(&mut emu, &to(at + 0x1000, &[])), 7);
        let first = row(before);
        let start = at + 0x1000 - first.len() as u64;
        emu.write(start, &first).unwrap();
        for _ in 0..2 {
            assert_eq!(value(&mut emu, &to(start, &[])), 7);
        }
    }
}

#[test]
fn a_row_can_start_before_a_page_that_needs_hooks() {
    // The first page has few of them and no need of hooks. A block that comes from there has to have them too, or it
    // gets to more of the second one, and keeps too many values
    let pe = pe(&["c3"]);
    let mut emu = pe.emu();
    let page = emu.alloc(0x3000, None, 4096).unwrap() + 0x1000;
    let first = hex("d9c9").repeat(95);
    let second = hex("d9c9 d9c9 d9c9 d9c9 d9c9 90").repeat(60);
    let start = page - first.len() as u64;
    let code = [first, second, hex("b807000000 c3")].concat();
    emu.write(start, &code).unwrap();
    for _ in 0..2 {
        assert_eq!(value(&mut emu, &to(start, &[])), 7);
    }
}

#[test]
fn a_run_goes_on_from_any_place_of_a_piece() {
    // A jump into the middle of a row that is too long, around the 15 places where the run can end
    let pe = pe(&["c3"]);
    let mut emu = pe.emu();
    let row = |count| hex("d9c9").repeat(count);
    for start in 126..145i32 {
        let jump = [&[0xE9][..], &(start - 5).to_le_bytes()].concat();
        let before = [vec![0x90; start as usize % 2 + 1], row(70)].concat();
        let end = hex("b807000000 c3");
        let code = [&jump, &before[..start as usize - 5], &row(600), &end].concat();
        let at = emu.alloc(code.len() as u64, None, 4096).unwrap();
        emu.write(at, &code).unwrap();
        for _ in 0..3 {
            let returned = run(&mut emu, &to(at, &[])).unwrap();
            assert_eq!((returned.value, returned.instructions), (7, 603), "{start}");
        }
    }
}

#[test]
fn code_that_changes_where_a_run_goes_on_is_counted_again() {
    // The blocks of this row have the same places and sizes with six other instructions in the middle of one
    let pe = pe(&["c3"]);
    let mut emu = pe.emu();
    let at = emu.alloc(0x1000, None, 4096).unwrap();
    let one = hex("660f3a21c00f");
    for (other, instructions) in [(&one, 233), (&vec![0x90; 6], 238), (&one, 233)] {
        let end = hex("b807000000 c3");
        let code = [&one.repeat(30)[..], other, &one.repeat(200), &end].concat();
        emu.write(at, &code).unwrap();
        let returned = run(&mut emu, &to(at, &[])).unwrap();
        let seen = (returned.value, returned.instructions);
        assert_eq!(seen, (7, instructions));
    }
}

#[test]
fn an_instruction_that_would_end_this_process_can_be_in_two_pages() {
    // `lock nop` with half of it in each page, and `lock bt` once either half changes
    let pe = pe(&["c3"]);
    let (nop, bt) = (hex("1f00"), hex("a3c8"));
    let seven = hex("b807000000 c3");
    for page_that_changes in [1, 2] {
        let mut emu = pe.emu();
        let page = emu.alloc(0x2000, None, 4096).unwrap() + 0x1000;
        let start = page - 2;
        if page_that_changes == 1 {
            // The second page runs alone before that
            emu.write(page, &[&bt[..], &seven].concat()).unwrap();
            assert_eq!(value(&mut emu, &to(page + 2, &[])), 7);
            emu.write(start, &hex("f00f")).unwrap();
        } else {
            emu.write(start, &[&hex("f00f")[..], &nop, &seven].concat())
                .unwrap();
            has(
                &fault(&mut emu, &to(start, &[])),
                "instruction in mem0+0xffe",
            );
            emu.write(page, &bt).unwrap();
        }
        for _ in 0..2 {
            let text = fault(&mut emu, &to(start, &[]));
            has(&text, "invalid instruction in mem0+0xffe");
            assert_eq!(value(&mut emu, &to(page + 2, &[])), 7);
        }
    }
}

#[test]
fn an_instruction_that_would_end_this_process_can_be_in_a_long_row() {
    // Where the run could also end only to go on
    let pe = pe(&["b807000000 c3"]);
    let mut emu = pe.emu();
    let page = emu.alloc(0x3000, None, 4096).unwrap() + 0x1000;
    let row = |count| hex("d9c9").repeat(count);
    let later = [row(128), hex("909090 f00fa3c8"), row(500), hex("c3")].concat();
    emu.write(page, &later).unwrap();
    let first = row(300);
    let start = page - first.len() as u64;
    let expected = "invalid instruction in mem0+0x1103";
    has(&fault(&mut emu, &to(page, &[])), expected);
    emu.write(start, &first).unwrap();
    for from in [start, page, start] {
        has(&fault(&mut emu, &to(from, &[])), expected);
        assert_eq!(value(&mut emu, &to(pe.at(0), &[])), 7);
    }
}

#[test]
fn a_page_is_looked_at_again_after_the_program_reads_it() {
    // Reads a dword of its first argument, copies some bytes there and jumps to it
    for (x64, code) in [
        (
            false,
            "56 57 8b7c240c 8b742410 8b4c2414 8b07 ffb42418000000 58 f3a4 8b44240c ffd0 5f 5e c3",
        ),
        (
            true,
            "56 57 4883ec28 488bf9 488bf2 418bc8 488bd7 8b07 f3a4 ffd2 4883c428 5f 5e c3",
        ),
    ] {
        let mut pe = pe(&[code]);
        pe.x64 = x64;
        let seven = "ddd8 b807000000 c3";
        // One that needs hooks, and one that has to end in the middle
        for row in [hex("d8c0").repeat(400), hex("d9c9").repeat(600)] {
            let long = [&hex("d9e8")[..], &row, &hex(seven)].concat();
            let mut emu = pe.emu();
            // The first page of a block has the place of the code in the table of pages, which hides a write that
            // should be seen
            let at = emu.alloc(0x3000, None, 4096).unwrap() + 0x1000;
            let from = emu.alloc(0x2000, None, 4096).unwrap();
            emu.write(from, &long).unwrap();
            emu.write(at, &hex("d9e8 ddd8 b807000000 c3")).unwrap();
            // Without bytes to copy, and then over the short code that was there and that already ran
            for (size, reads) in [
                (0, false),
                (0, true),
                (long.len(), true),
                (0, true),
                (0, false),
            ] {
                let args = [INT(at), INT(from), INT(size as u64), INT(0)];
                let call = Call {
                    reads,
                    ..to(pe.at(0), &args)
                };
                assert_eq!(value(&mut emu, &call), 7, "{x64} {size} {reads}");
            }
        }
    }
}

#[test]
fn there_is_a_limit_of_places_that_cannot_be_translated() {
    // Pages full of `lock bt`, where each one jumps to the next
    let pe = pe(&["b807000000 c3"]);
    let mut emu = pe.emu();
    let page = [hex("e9fb0f0000"), hex("f0f0f00fa3c8").repeat(600)].concat();
    let mut code = page.clone();
    for _ in 0..12 {
        code.resize(code.len().next_multiple_of(4096), 0xCC);
        code.extend(&page);
    }
    code.resize(code.len().next_multiple_of(4096), 0xCC);
    code.extend(hex("b809000000 c3"));
    let at = place(&mut emu, &code, 0);
    for _ in 0..2 {
        let text = fault(&mut emu, &to(at, &[]));
        let start = "too many instructions that the emulator can't translate in the code that ran so far, running mem0";
        assert!(text.starts_with(start), "{text}");
        assert!(text.ends_with(", open the file again"), "{text}");
        assert_eq!(value(&mut emu, &to(pe.at(0), &[])), 7);
    }
    // The last page is fine, and so are eight others full of them, once the ones before have other code
    let last = at + code.len() as u64 - 6;
    assert_eq!(value(&mut emu, &to(last, &[])), 9);
    let size = 8 * 0x1000;
    let eight = [&code[..size], &hex("b80b000000 c3")].concat();
    let others = place(&mut emu, &eight, 0);
    has(&fault(&mut emu, &to(at, &[])), "too many ");
    has(&fault(&mut emu, &to(others, &[])), "too many ");
    emu.write(at, &vec![0x90; code.len() - 6]).unwrap();
    assert_eq!(value(&mut emu, &to(others, &[])), 11);
    assert_eq!(value(&mut emu, &to(at, &[])), 9);
    // The ones of memory that is gone don't count, in what the heap had at the start and after it
    for before in [0x1000, 0x2_0000] {
        let mut emu = pe.emu();
        let start = emu.snapshot().unwrap();
        for _ in 0..3 {
            emu.alloc(before, None, 4096).unwrap();
            let first = place(&mut emu, &eight, 0);
            assert_eq!(value(&mut emu, &to(first, &[])), 11);
            emu.restore(start).unwrap();
            // The next ones are in other pages
            emu.alloc(size as u64, None, 4096).unwrap();
        }
    }
}

#[test]
fn what_only_the_emulator_runs_counts_in_a_row_too() {
    // 1 doubled, something in the middle, and many more times. The second one is `mov` with a bad opcode, and the
    // others an `xbegin` and a shuffle with a prefix that it can't have
    for (code, kind) in [
        ("c6c800", "invalid"),
        ("c7f800000000", "unsupported"),
        ("c5f870c100", "invalid"),
    ] {
        for x64 in [false, true] {
            let mut pe = pe(&["b807000000 c3"]);
            pe.x64 = x64;
            let mut emu = pe.emu();
            let row = hex("d8c0").repeat(150);
            let code = [&hex("d9e8")[..], &row, &hex(code), &row, &hex("ddd8 c3")].concat();
            let at = place(&mut emu, &code, 0);
            let text = fault(&mut emu, &to(at, &[]));
            let start = format!("{kind} instruction in mem0+0x12e, running mem0");
            assert!(text.starts_with(&start), "{text}");
            assert_eq!(value(&mut emu, &to(pe.at(0), &[])), 7);
        }
    }
    // More prefixes than an instruction can have, in a page that has to be looked at
    let pe = pe(&["c3"]);
    let mut emu = pe.emu();
    let row = [hex("d8c0").repeat(250), hex("b807000000 c3")].concat();
    let code = [&row[..], &hex("66").repeat(13), &hex("0f78"), &row].concat();
    let at = place(&mut emu, &code, 0);
    assert_eq!(value(&mut emu, &to(at, &[])), 7);
}

#[test]
fn code_that_the_program_writes_is_looked_at_before_it_runs() {
    // Copies some bytes to a place that runs after that, so each code goes over the one before
    let pe = pe(&["56 57 8b7c240c 8b742410 8b4c2414 f3a4 8b44240c ffd0 5f 5e c3"]);
    let seven = "b807000000 c3";
    let row = |one: &str, count| [hex(one).repeat(count), hex("ddd8"), hex(seven)].concat();
    let codes = [
        (hex(seven), Ok(7)),
        (row("d9e8 ddd8", 250), Ok(7)),
        (row("d9c9", 600), Ok(7)),
        (
            hex("b801000000 f00fabc8 c3"),
            Err("invalid instruction in mem0"),
        ),
        (hex("b809000000 c3"), Ok(9)),
        (row("d9e8 d9fe ddd8", 3), Ok(7)),
    ];
    for size in [0x1000, 0x5000] {
        let mut emu = pe.emu();
        let at = emu.alloc(0x2000, None, 4096).unwrap();
        let from = emu.alloc(size, None, 4096).unwrap();
        for (code, expected) in codes.iter().chain(&codes) {
            emu.write(from, code).unwrap();
            let args = [INT(at), INT(from), INT(code.len() as u64)];
            for _ in 0..2 {
                let call = to(pe.at(0), &args);
                match expected {
                    Ok(expected) => assert_eq!(value(&mut emu, &call), *expected, "{code:x?}"),
                    Err(why) => has(&fault(&mut emu, &call), why),
                }
            }
        }
    }
}

#[test]
fn a_copy_to_an_x87_register_that_was_just_emptied_fills_it() {
    let sine = 1f64.sin();
    let quarter = std::f64::consts::FRAC_PI_4;
    for (what, code, expected) in [
        ("fninit", "dbe3 dd442404 ddd9 d9fe", sine),
        ("fninit and fst", "dbe3 dd442404 ddd1 d9f3", quarter),
        ("emms", "0f6ec0 0f77 dd442404 ddd1 ddd8 d9fe", sine),
        (
            "fnsave",
            "81ec80000000 dd3424 dd842484000000 ddd1 ddd8 d9fe 81c480000000",
            sine,
        ),
        ("ffree", "d9eb dd442404 ddc1 ddd1 d9f3", quarter),
        ("faddp", "d9eb dd442404 dec1 ddd1 d9f3", quarter),
        (
            "what was taken off before the last place",
            "dd442404 ddd9 d9e8 ddd7 ddd8 d9fe",
            sine,
        ),
        (
            "two in a row",
            "dbe3 dd442404 ddd1 ddd2 ddd8 ddd8 d9fe",
            sine,
        ),
    ] {
        let pe = pe(&[&format!("{code} c3")]);
        let mut emu = pe.emu();
        let args = [double(1.0)];
        for _ in 0..3 {
            let seen = f64::from_bits(value(&mut emu, &float(pe.at(0), &args)));
            assert!((seen - expected).abs() < 2e-16, "{what}, {seen}");
        }
    }
    // The register stays empty until then. fld1, ffree st(1), fnstenv, fst st(1), another one, and the two states
    let pe = pe(&["8b4c2404 d9e8 ddc1 d931 ddd1 d9711c ddd8 ddd8 c3"]);
    let mut emu = pe.emu();
    let block = emu.alloc(56, None, 16).unwrap();
    value(&mut emu, &to(pe.at(0), &[INT(block)]));
    let tags = [dword(&emu, block + 8), dword(&emu, block + 28 + 8)];
    // The registers 7 and 0, the only ones in use
    assert_eq!(tags.map(|t| t & 0xFFFF), [0x3FFF, 0x3FFC]);
    // Other code takes the place of the store
    let pe = support::pe(&["dbe3 d9e8 ddd1 c3"]);
    let mut emu = pe.emu();
    for (code, expected) in [("ddd1", 1.0), ("d9e0", -1.0), ("ddd1", 1.0)] {
        emu.write(pe.at(0) + 4, &hex(code)).unwrap();
        let seen = value(&mut emu, &float(pe.at(0), &[]));
        assert_eq!(f64::from_bits(seen), expected, "{code}");
    }
}

#[test]
fn a_copy_to_an_empty_x87_register_fills_it() {
    let pe = pe(&[
        // fstp st(1) right after a load, alone, before a function and with each one in a block of its own
        "dd442404 ddd9 c3",
        "dd442404 ddd9 d9fe c3",
        "dd442404 eb00 ddd9 eb00 d9fe c3",
        // fst st(2) and then two registers less
        "dd442404 ddd2 ddd8 d9f7 c3",
        // The same without the copy, and with only one register less
        "dd442404 ddd8 d9f7 c3",
        "dd442404 ddd2 ddd8 c3",
        // fstp st(0) only takes it off
        "dd442404 ddd8 c3",
    ]);
    let mut emu = pe.emu();
    let args = [double(0.5)];
    let sine = 0.5f64.sin();
    for (index, expected) in [(0, 0.5), (1, sine), (2, sine), (3, 0.5)] {
        for _ in 0..2 {
            let result = value(&mut emu, &float(pe.at(index), &args));
            assert_eq!(f64::from_bits(result), expected, "{index}");
        }
    }
    for index in [4, 5, 6] {
        let text = fault(&mut emu, &float(pe.at(index), &args));
        has(&text, "left no number in st(0)");
    }
}

#[test]
fn an_x87_function_only_changes_its_own_registers() {
    // Six constants under the argument, a comparison before the sine, and the sum of the constants after it
    let six =
        "d9e8d9eed9eb d9e8d9eed9eb dd442404 39c0 d9fe 750d ddd8 dec1dec1dec1dec1dec1 c3 ddd8 c3";
    let pe = pe(&[
        six,
        "d9e8 d9fe d9fe ddd8 b807000000 c3",
        "d9e8 d9fb dec1 c3",
    ]);
    let mut emu = pe.emu();
    let sum = value(&mut emu, &float(pe.at(0), &[double(2.0)]));
    let real = 2.0 * (1.0 + std::f64::consts::PI);
    assert!((f64::from_bits(sum) - real).abs() < 1e-14);
    // Each one counts once, and so does what comes after it
    let returned = run(&mut emu, &to(pe.at(1), &[])).unwrap();
    assert_eq!((returned.value, returned.instructions), (7, 6));
    let exact = Call {
        instructions: 6,
        ..to(pe.at(1), &[])
    };
    assert!(run(&mut emu, &exact).is_ok());
    let short = Call {
        instructions: 5,
        ..exact
    };
    has(&fault(&mut emu, &short), "no return after ");
    // One that leaves two results
    let both = value(&mut emu, &float(pe.at(2), &[]));
    assert!((f64::from_bits(both) - (1f64.sin() + 1f64.cos())).abs() < 1e-15);
    // The single precision of the program holds for them too
    let pe = support::pe(&[LN]);
    let mut emu = pe.open(Options {
        fpcw: 0x007F,
        ..Options::default()
    });
    let ln = f64::from_bits(value(&mut emu, &float(pe.at(0), &[double(10.0)])));
    assert!((ln - 10f64.ln()).abs() < 1e-6);
}

#[test]
fn code_that_takes_the_place_of_an_x87_function_runs() {
    let pe = pe(&["d9e8 d9fe c3"]);
    let mut emu = pe.emu();
    let call = float(pe.at(0), &[]);
    let one = |emu: &mut _| {
        let returned = run(emu, &call).unwrap();
        (f64::from_bits(returned.value), returned.instructions)
    };
    let (sine, count) = one(&mut emu);
    assert!((sine - 1f64.sin()).abs() < 2e-16);
    assert_eq!(count, 3);
    // fchs, two nops and fcos
    for (code, result, count) in [
        ("d9e0", -1.0, 3),
        ("9090", 1.0, 4),
        ("d9ff", 1f64.cos(), 3),
        ("d9fe", 1f64.sin(), 3),
    ] {
        emu.write(pe.at(0) + 2, &hex(code)).unwrap();
        let (seen, ran) = one(&mut emu);
        assert!((seen - result).abs() < 2e-16, "{code}, {seen}");
        assert_eq!(ran, count, "{code}");
    }
}

#[test]
fn a_function_that_leaves_no_float_is_a_fault() {
    for (x64, code, place) in [
        (false, "b801000000 c3", "st(0)"),
        // A float where the 64-bit programs return it
        (false, "f30f2ac0 c3", "st(0)"),
        (true, "b801000000 c3", "xmm0"),
    ] {
        let mut pe = pe(&[code]);
        pe.x64 = x64;
        let mut emu = pe.emu();
        for ret in [Ret::F32, Ret::F64] {
            let call = Call {
                ret,
                ..to(pe.at(0), &[])
            };
            assert_eq!(
                fault(&mut emu, &call),
                format!(
                    "{:#x} left no number in {place}, where a function returns a float, check --ret",
                    pe.at(0)
                )
            );
        }
    }
    // An argument that comes back as it is, and a register with only its low half written
    let pe = pe(&["c3", "f20f2ac1 c3"]).x64();
    let mut emu = pe.emu();
    let same = value(&mut emu, &float(pe.at(0), &[double(2.5)]));
    assert_eq!(f64::from_bits(same), 2.5);
    let converted = value(&mut emu, &float(pe.at(1), &[INT(3)]));
    assert_eq!(f64::from_bits(converted), 3.0);
}
