//! The options that the start-up code of a program gives to `printf` and `scanf`.
//!
//! The universal CRT takes them from two variables of the program, which are zero in the file, and small functions of
//! Visual C++ set them before `main`. That code never runs here. With zeros, `%s` of a wide function reads narrow text
//! and a tie is rounded away from zero, and nothing tells that the text is wrong.

use std::cmp::Reverse;
use std::ops::Range;

use iced_x86::{Decoder, DecoderOptions, FlowControl, Instruction, Mnemonic, OpKind, Register};
use memchr::memmem;

use crate::image::Image;

/// What each of those functions does to the options of `printf`, and to the ones of `scanf` after them. Those that
/// clear an option are last, because they run after the defaults.
const KNOWN: [&[(Mnemonic, u8)]; 6] = [
    // The defaults, and what they were before Visual Studio 2019 16.2
    &[(Mnemonic::Or, 0x24), (Mnemonic::Or, 0x02)],
    &[(Mnemonic::Or, 0x04), (Mnemonic::Or, 0x02)],
    // What a program gets when it is linked with one more object
    &[(Mnemonic::Or, 0x18), (Mnemonic::Or, 0x04)],
    &[(Mnemonic::Or, 0x20)],
    &[(Mnemonic::And, 0xDF)],
    &[(Mnemonic::And, 0xFB), (Mnemonic::And, 0xFD)],
];
/// Code near the start of each one, optimized or for debugging, and how far from the start it is.
const CODE_64: [(&[u8], u64); 2] = [(b"\x48\x83\xEC\x28\xE8", 0), (b"\x48\x83\xEC\x38\xE8", 0)];
const CODE_32: [(&[u8], u64); 2] = [
    (b"\x8B\x48\x04\x83", 5),
    (b"\x55\x8B\xEC\x83\xEC\x08\xE8", 0),
];
/// The most places with that code to look at, and the most functions to follow. No real program comes near.
const MAX_PLACES: usize = 1 << 16;
const MAX_FUNCTIONS: usize = 16;
/// The first number with a bit that no option has.
const NO_OPTIONS: u64 = 0x40;
/// The most instructions of one of those functions, and of one that returns the address of a variable.
const LONGEST: usize = 32;

/// Does to the image what those functions would. Returns the address of the options of `printf`, when it has them.
pub(crate) fn set_options(image: &mut Image) -> Option<u64> {
    // Not in the data, because a file inside it has such functions of its own
    let parts = image.code.iter().filter_map(|range| {
        let part = offset(image, range.start)?..offset(image, range.end)?;
        Some((range.start, image.memory.get(part)?))
    });
    let starts = if image.x64 { &CODE_64 } else { &CODE_32 };
    let places = starts.iter().flat_map(|&(bytes, distance)| {
        let found = parts.clone().flat_map(move |(start, code)| {
            memmem::find_iter(code, bytes).map(move |at| start + at as u64)
        });
        found
            .take(MAX_PLACES)
            .map(move |at| at.wrapping_sub(distance))
    });
    let mut functions: Vec<_> = places
        .filter_map(|at| {
            let (index, variables) = known(image, at)?;
            Some((index, Reverse(at), variables))
        })
        .take(MAX_FUNCTIONS)
        .collect();
    // In the order above, and then from the end of the file, because a program can have such code for flags of its own and
    // the C library comes after it
    functions.sort();
    // Every program that prints has the defaults, with both variables. The other functions are told by them
    let options = functions.iter().find_map(|(.., at)| match at[..] {
        [print, scan] if print != scan => Some([print, scan]),
        _ => None,
    })?;
    let address = image.base + options[0] as u64;
    // They are only on in a copy of the memory of a program that ran, which can have changed them since
    if options.iter().any(|&at| image.memory[at] != 0) {
        return Some(address);
    }
    functions.retain(|(.., at)| options.starts_with(at));
    for (index, _, variables) in functions {
        for (&(operation, mask), at) in KNOWN[index].iter().zip(variables) {
            match operation {
                Mnemonic::Or => image.memory[at] |= mask,
                _ => image.memory[at] &= mask,
            }
        }
    }
    Some(address)
}

/// Where a variable of 64 bits is in the image, when the program can write to it and it has nothing but options.
fn variable(image: &Image, at: u64) -> Option<usize> {
    let end = at.checked_add(8)?;
    let has_it = |range: &Range<u64>| range.start <= at && end <= range.end;
    if !image.writable.iter().any(has_it) {
        return None;
    }
    let at = offset(image, at)?;
    let value = image.memory.get(at..at + 8)?.try_into().ok()?;
    (u64::from_le_bytes(value) < NO_OPTIONS).then_some(at)
}

fn offset(image: &Image, at: u64) -> Option<usize> {
    usize::try_from(at.checked_sub(image.base)?).ok()
}

fn decoder(image: &Image, at: u64) -> Option<Decoder<'_>> {
    let code = image.memory.get(offset(image, at)?..)?;
    let bits = if image.x64 { 64 } else { 32 };
    Some(Decoder::with_ip(bits, code, at, DecoderOptions::NONE))
}

/// Which of those functions is at an address, and where the variables that it changes are in the image.
fn known(image: &Image, at: u64) -> Option<(usize, Vec<usize>)> {
    // They have 64 bits, and code of 32 bits changes the lower half. A flag that a program sets has 32, and often is
    // further inside a structure
    let kind = if image.x64 {
        OpKind::Immediate8to64
    } else {
        OpKind::Immediate8to32
    };
    // Each change, and the function that returns the address for it
    let (mut changes, mut functions) = (Vec::new(), Vec::new());
    let mut called = None;
    for instruction in decoder(image, at)?.into_iter().take(LONGEST) {
        match instruction.mnemonic() {
            Mnemonic::Call => called = Some(instruction.near_branch_target()),
            operation @ (Mnemonic::Or | Mnemonic::And)
                if instruction.op1_kind() == kind && instruction.memory_displacement64() == 0 =>
            {
                changes.push((operation, instruction.immediate8()));
                functions.push(called?);
            }
            Mnemonic::Ret => {
                let index = KNOWN.iter().position(|known| **known == changes[..])?;
                let places = functions
                    .into_iter()
                    .map(|function| variable(image, returned(image, function)?));
                return Some((index, places.collect::<Option<_>>()?));
            }
            Mnemonic::Mov
            | Mnemonic::Xor
            | Mnemonic::Sub
            | Mnemonic::Add
            | Mnemonic::Push
            | Mnemonic::Pop => {}
            _ => return None,
        }
    }
    None
}

/// The address that a function leaves in the register of the result. An incremental link puts a jump before it, a build
/// for debugging makes it call others that don't touch that register, and one that checks the stack makes it jump away
/// when the check fails.
fn returned(image: &Image, at: u64) -> Option<u64> {
    let mut code = decoder(image, at)?;
    let mut address = None;
    for _ in 0..LONGEST {
        let instruction = code.decode();
        match instruction.flow_control() {
            FlowControl::Return => return address,
            FlowControl::UnconditionalBranch => {
                code = decoder(image, instruction.near_branch_target())?;
            }
            FlowControl::Next if instruction.op0_register().full_register() == Register::RAX => {
                address = constant(&instruction);
            }
            FlowControl::Next | FlowControl::Call | FlowControl::ConditionalBranch => {}
            _ => return None,
        }
    }
    None
}

/// The number that an instruction puts in a register, when it is always the same one.
fn constant(instruction: &Instruction) -> Option<u64> {
    let fixed = matches!(instruction.memory_base(), Register::None | Register::RIP)
        && instruction.memory_index() == Register::None;
    match instruction.mnemonic() {
        Mnemonic::Lea if fixed => Some(instruction.memory_displacement64()),
        Mnemonic::Mov => instruction.try_immediate(1).ok(),
        _ => None,
    }
}
