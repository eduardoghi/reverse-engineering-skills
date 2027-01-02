//! A small assembler for the programs of the tests, one statement after each `;` or line.

#![allow(dead_code)]

use std::collections::BTreeMap;

use super::class_images::{BASE, Package};
use super::locate_images::{CODE, with_section};

/// A section of code of its own, farther than a flow goes.
pub const FAR: u32 = BASE + 0x10_0000;

/// The file of `program` and its labels. Each label in `exports` has the name after it. The section that has
/// `Far` takes `size` bytes, and the limits of a session grow with it.
pub fn assemble(
    program: &str,
    exports: &[(&str, String)],
    size: u32,
) -> (Vec<u8>, BTreeMap<String, u32>) {
    let mut labels = BTreeMap::new();
    write(program, &mut labels);
    let mut package = write(program, &mut labels);
    for (label, name) in exports {
        package.export(name, labels[*label]);
    }
    let data = with_section(package.build(), FAR - BASE, &[0xc3; 0x200], size, CODE);
    (data, labels)
}

/// The code of `program`, with the addresses that `labels` already has, which then
/// has the ones of it.
fn write(program: &str, labels: &mut BTreeMap<String, u32>) -> Package {
    let mut package = Package::new("Limits.bpl");
    package.put(&[0xcc; 0x20]);
    let known = std::mem::take(labels);
    let of = |label: &str| match label {
        "Far" => FAR,
        _ => known.get(label).copied().unwrap_or(BASE),
    };
    // A label, or `LABEL+BYTES` or `LABEL-BYTES`.
    let address = |text: &str| match text.find(['+', '-']) {
        Some(sign) => of(&text[..sign]).wrapping_add_signed(text[sign..].parse().unwrap()),
        None => of(text),
    };
    let register = |name: &str| ["eax", "ecx"].iter().position(|&of| of == name).unwrap() as u8;
    let statements = program.split([';', '\n']).map(str::trim);
    for mut statement in statements.filter(|statement| !statement.is_empty()) {
        while let Some((label, rest)) = statement.split_once(':') {
            assert!(
                labels.insert(label.to_owned(), package.here()).is_none(),
                "{label}"
            );
            statement = rest.trim();
        }
        let (name, operands) = statement.split_once(' ').unwrap_or((statement, ""));
        let next = package.here();
        let distance = |length: u32| address(operands).wrapping_sub(next + length).to_le_bytes();
        match name {
            "" => {}
            "nop" => drop(package.put(&vec![0x90; operands.parse().unwrap()])),
            "int3" => drop(package.put(&vec![0xcc; operands.parse().unwrap()])),
            "ret" => drop(package.put(&[0xc3])),
            // Up to a multiple of 16, as before a function.
            "align" => drop(package.put(&vec![0xcc; (next.next_multiple_of(16) - next) as usize])),
            // Blocks of one `je +0` each.
            "blocks" => drop(package.put(&[0x74, 0].repeat(operands.parse().unwrap()))),
            // Bytes in hexadecimal.
            "db" => {
                let bytes = operands.split(' ');
                let bytes = bytes.map(|byte| u8::from_str_radix(byte, 16).unwrap());
                package.put(&bytes.collect::<Vec<_>>());
            }
            // cmp REGISTER, imm32
            "cmp" => {
                let (of, value) = operands.split_once(", ").unwrap();
                package.put(&[0x81, 0xf8 + register(of)]);
                package.dword(value.parse().unwrap());
            }
            // jmp [REGISTER*4 + TABLE]
            "table" => {
                let (of, table) = operands.split_once(' ').unwrap();
                package.put(&[0xff, 0x24, 0x85 + 8 * register(of)]);
                package.pointer(address(table));
            }
            // The addresses of labels, or COUNT times the one of a label.
            "dd" => {
                let targets: Vec<&str> = operands.split(' ').collect();
                let (count, targets) = match targets[0].parse() {
                    Ok(count) => (count, &targets[1..]),
                    Err(_) => (1, &targets[..]),
                };
                for _ in 0..count {
                    for target in targets {
                        package.pointer(address(target));
                    }
                }
            }
            "short" => drop(package.put(&[0xeb, distance(2)[0]])),
            "call" => drop(package.put(&[&[0xe8][..], &distance(5)].concat())),
            "jmp" => drop(package.put(&[&[0xe9][..], &distance(5)].concat())),
            "jz" => drop(package.put(&[&[0x0f, 0x84][..], &distance(6)].concat())),
            "jg" => drop(package.put(&[&[0x0f, 0x8f][..], &distance(6)].concat())),
            "ja" => drop(package.put(&[&[0x0f, 0x87][..], &distance(6)].concat())),
            _ => panic!("{statement}"),
        }
    }
    package
}
