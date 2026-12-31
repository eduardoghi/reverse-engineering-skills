//! The registers that an instruction reads to calculate, against the machine and against the
//! accesses that the decoder lists for every encoding.

use super::*;
use crate::semantics::notes::note;
use crate::semantics::ops::{EBX, EDI, ESI};
use crate::x86::OpAccess;

/// A string instruction, sometimes repeated and sometimes at addresses of 16 bits.
pub(super) fn string_instruction(random: &mut Random) -> Vec<u8> {
    let opcode = [0xa4, 0xa5, 0xaa, 0xab, 0xac, 0xad, 0xae, 0xaf, 0xa6, 0xa7];
    let opcode = opcode[random.below(10) as usize];
    let mut bytes = Vec::new();
    // A repeated comparison stops at a value that the machine does not compare.
    if opcode < 0xae && opcode > 0xa7 || opcode < 0xa6 {
        bytes.extend(random.coin(8).then_some(0xf3));
    }
    bytes.extend(random.coin(4).then_some(0x66));
    bytes.extend(random.coin(8).then_some(0x67));
    bytes.push(opcode);
    bytes
}

/// An instruction with no operation of its own that uses its registers in more than one way.
fn unusual(random: &mut Random) -> Vec<u8> {
    let (d, s) = (random.reg(), random.reg());
    let disp = (4 * random.below(8) as i32 - 16) as i8;
    // A second operand in memory or in a register.
    let operand = |random: &mut Random, d: u8| {
        if random.coin(2) {
            memory(d, s, disp)
        } else {
            vec![0xc0 | (d << 3) | s]
        }
    };
    let byte = random.next() as u8;
    match random.below(18) {
        0 => [vec![0x0f, 0xc1], operand(random, d)].concat(),
        1 => [vec![0x0f, 0xc0], operand(random, d)].concat(),
        2 => [vec![0x0f, 0xb1], operand(random, d)].concat(),
        3 => [vec![0x0f, 0xc7], memory(1, s, disp)].concat(),
        4 => [vec![0x11], operand(random, d)].concat(),
        5 => [vec![0x19], operand(random, d)].concat(),
        6 => [vec![0xf7], operand(random, 4)].concat(),
        7 => [vec![0xf7], operand(random, 5)].concat(),
        8 => [vec![0x6b], operand(random, d), vec![byte]].concat(),
        9 => [vec![0x0f, 0xa4], operand(random, d), vec![byte]].concat(),
        10 => [vec![0x0f, 0xa5], operand(random, d)].concat(),
        11 => vec![0x0f, 0xc8 + d],
        12 => vec![0x98],
        13 => vec![0xd7],
        // lea with addressing of 16 bits.
        14 => vec![0x67, 0x8d, (d << 3) | random.below(8) as u8 | 0x40, byte],
        // mulx.
        15 => {
            let second = random.reg();
            let mut bytes = vec![0xc4, 0xe2, 0x03 | (!second & 0xf) << 3, 0xf6];
            bytes.extend(operand(random, d));
            bytes
        }
        16 => vec![0xc8, byte & 0x3c, 0, 0],
        _ => string_instruction(random),
    }
}

/// What an instruction leaves, apart from where it leaves it.
fn outcome(
    mut machine: Machine,
    instruction: &Instruction,
    mut random: Random,
) -> ([u32; GPRS], u32, Vec<(u32, u32)>) {
    machine.step(instruction, &[], &mut 0, HypothesisSet::EMPTY, &mut random);
    let stored = machine.accesses.iter().filter(|access| access.write);
    let stored = stored.map(|access| (access.size, access.value)).collect();
    (machine.regs, machine.xmm.0, stored)
}

/// Every byte of the memory is the same, so an address changes nothing by itself. When another
/// value in one register changes what the instruction leaves, the note has the register.
#[test]
fn a_register_that_changes_the_result_is_a_value() {
    let mut random = Random(0x1405_7b7e_f767_814f);
    let mut changed = [0u32; GPRS];
    let mut kinds = HashSet::new();
    for _ in 0..30_000 {
        let bytes = if random.coin(3) {
            instruction(&mut random)
        } else {
            unusual(&mut random)
        };
        if bytes[0] == 0xe8 {
            continue;
        }
        let instruction = decode_bytes(&bytes, Va(0x40_1000)).expect("valid instruction");
        let values = note(&instruction).values;
        let full = instruction.access.write_gpr32.0 & !instruction.access.conditional_write_gpr.0;
        let seed = random.next() | 1;
        let start = || {
            let mut random = Random(seed);
            let mut machine = Machine::new(&mut random);
            machine.uniform = Some(random.next() as u8);
            machine.down = random.coin(2);
            (machine, random)
        };
        let (machine, rest) = start();
        let before = outcome(machine, &instruction, rest);
        for (reg, changes) in changed.iter_mut().enumerate() {
            let (mut machine, rest) = start();
            let other = if random.coin(2) {
                machine.regs[reg] ^ 1 << random.below(32)
            } else {
                random.next() as u32
            };
            machine.regs[reg] = other;
            let after = outcome(machine, &instruction, rest);
            // What the instruction does not replace whole is still the register itself.
            let differs = (0..GPRS)
                .any(|out| before.0[out] != after.0[out] && (out != reg || full & 1 << reg != 0));
            if !differs && (before.1, &before.2) == (after.1, &after.2) {
                continue;
            }
            *changes += 1;
            kinds.insert(instruction.code);
            assert!(
                values & 1 << reg != 0,
                "{bytes:02x?} calculates with {reg}, and the note has {values:#010b}"
            );
        }
    }
    eprintln!("results changed {changed:?}, {} encodings", kinds.len());
    assert!(changed.iter().all(|&count| count > 1_000));
    assert!(kinds.len() > 80, "{}", kinds.len());
}

/// The encodings of an opcode of each map with `modrm`, an index byte when it asks for one, and
/// enough bytes for any displacement and immediate.
fn encodings(modrm: u8, mut visit: impl FnMut(&[u8])) {
    let tail = [8, 0, 0, 0, 0, 0, 0, 0];
    for opcode in 0..=255u8 {
        for map in [&[][..], &[0x0f], &[0x0f, 0x38], &[0x0f, 0x3a]] {
            for prefix in [&[][..], &[0x66], &[0xf2], &[0xf3], &[0x67]] {
                visit(&[prefix, map, &[opcode, modrm], &tail].concat());
            }
        }
        for second in 0..32u8 {
            let (long, pp) = (second & 4, second & 3);
            // No register beside the operand, or EAX.
            let third = (second & 8) << 4 | 0x78 | long | pp;
            for map in 1..=3 {
                visit(&[&[0xc4, 0xe0 | map, third, opcode, modrm], &tail[..]].concat());
            }
            let evex = [0x62, 0xf1 + (second >> 4), third | 4, 8 | long << 3];
            visit(&[&evex[..], &[opcode, modrm], &tail].concat());
        }
    }
}

/// The decoder joins the read of a base with any other read of the register. The same encoding
/// with another base tells them apart, for every encoding.
#[test]
fn a_base_is_a_value_only_when_something_else_reads_it() {
    let memory = |reg: u8, base: u8| 0x40 | reg << 3 | base;
    let mut seen = [0u32; 2];
    let mut alone = HashSet::new();
    for reg in 0..8 {
        for base in [0u8, 1, 2, 3, 5, 6, 7] {
            let mut own = Vec::new();
            encodings(memory(reg, base), |bytes| own.push(decode(bytes)));
            // Neither a base nor an operand of the first encoding.
            let other = if base == 6 { 7 } else { 6 };
            let mut others = Vec::new();
            encodings(memory(reg, other), |bytes| others.push(decode(bytes)));
            let memory_of = |instruction: &Instruction| {
                let mut operands = instruction.operands().iter();
                operands.find_map(|operand| match operand.kind {
                    OperandKind::Memory(memory) => Some((operand.access, gpr(memory.base))),
                    _ => None,
                })
            };
            for (one, two) in own.iter().zip(&others) {
                let (Some(one), Some(two)) = (one, two) else {
                    continue;
                };
                // The byte that names the base is the opcode after an escape, and an address of
                // 16 bits or of a string instruction names other registers.
                let index = [0, 2, 3, 1, 6, 7, 4, 5];
                let named = |base: u8| Some(index[usize::from(base)]);
                let (Some((access, first)), Some((_, second))) = (memory_of(one), memory_of(two))
                else {
                    continue;
                };
                if one.code != two.code || (first, second) != (named(base), named(other)) {
                    continue;
                }
                let bit = 1u16 << index[usize::from(base)];
                let unused = matches!(access, OpAccess::None | OpAccess::NoMemAccess);
                let read = one.access.read_gpr.0 & bit != 0;
                let elsewhere = two.access.read_gpr.0 & bit != 0;
                let written = one.access.write_gpr.0 & bit != 0;
                let expected = read && (elsewhere || written || unused);
                let found = u16::from(note(one).values) & bit != 0;
                assert_eq!(found, expected, "{one:?}");
                seen[usize::from(expected)] += 1;
                if elsewhere && !written && !unused {
                    alone.insert(one.mnemonic);
                }
                // No register that the instruction reads otherwise is missing.
                let rest = one.access.read_gpr.0 & !bit;
                assert_eq!(u16::from(note(one).values) & !bit, rest, "{one:?}");
            }
        }
    }
    eprintln!("bases {seen:?}, read beside the address {}", alone.len());
    assert!(seen[0] > 10_000 && seen[1] > 1_000);
    for mnemonic in [Mnemonic::Cmpxchg8b, Mnemonic::Mulx, Mnemonic::Pcmpestri] {
        assert!(alone.contains(&mnemonic), "{mnemonic:?}");
    }
}

/// An operation says one of the two, so no instruction may ask for both, in any encoding.
#[test]
fn no_instruction_that_reads_a_flag_may_leave_the_memory_unwritten() {
    let mut seen = [0u32; 2];
    for modrm in (0..8).map(|reg| 0x41 | reg << 3) {
        encodings(modrm, |bytes| {
            let Some(one) = decode(bytes) else {
                return;
            };
            let operands = one.operands().iter();
            let implicit = one.access.implicit_memory().iter();
            let may_store = operands
                .filter(|operand| matches!(operand.kind, OperandKind::Memory(_)))
                .map(|operand| operand.access)
                .chain(implicit.map(|memory| memory.access))
                .any(|access| matches!(access, OpAccess::CondWrite | OpAccess::ReadCondWrite));
            let reads_flag = one.access.read_flags & !iced_x86::RflagsBits::DF != 0;
            assert!(!(may_store && reads_flag), "{one:?}");
            seen[0] += u32::from(may_store);
            seen[1] += u32::from(reads_flag);
        });
    }
    assert!(seen[0] > 50 && seen[1] > 500, "{seen:?}");
}

fn decode(bytes: &[u8]) -> Option<Instruction> {
    decode_bytes(bytes, Va(0x40_1000)).ok()
}

/// The forms whose registers are easy to get wrong, one by one.
#[test]
fn the_values_of_the_forms_that_mix_addresses_and_values() {
    let mask = |regs: &[Gpr]| regs.iter().fold(0u8, |mask, reg| mask | 1 << reg);
    for (name, bytes, regs) in [
        ("mov eax, [ebx+ecx]", &[0x8b, 0x04, 0x0b][..], &[][..]),
        ("mov [ebx], eax", &[0x89, 0x03], &[EAX]),
        ("mov [eax], eax", &[0x89, 0x00], &[EAX]),
        ("add [eax], eax", &[0x01, 0x00], &[EAX]),
        ("inc dword [ebx]", &[0xff, 0x03], &[]),
        ("movsd", &[0xa5], &[ESI, EDI]),
        ("rep movsd", &[0xf3, 0xa5], &[ESI, EDI, ECX]),
        ("stosb", &[0xaa], &[EAX, EDI]),
        ("lodsd", &[0xad], &[ESI]),
        ("scasd", &[0xaf], &[EAX, EDI]),
        ("cmpsd", &[0xa7], &[ESI, EDI]),
        ("a movsd of SI and DI", &[0x67, 0xa5], &[ESI, EDI]),
        ("xadd [ebx], ecx", &[0x0f, 0xc1, 0x0b], &[ECX]),
        ("cmpxchg [ebx], ecx", &[0x0f, 0xb1, 0x0b], &[EAX, ECX]),
        (
            "cmpxchg8b [ebx]",
            &[0x0f, 0xc7, 0x0b],
            &[EAX, EBX, ECX, EDX],
        ),
        ("xlatb", &[0xd7], &[EAX]),
        ("enter 8, 0", &[0xc8, 8, 0, 0], &[ESP, EBP]),
        ("lea eax, [ebx+ecx]", &[0x8d, 0x04, 0x0b], &[EBX, ECX]),
        ("lea eax, [bx+si]", &[0x67, 0x8d, 0x00], &[EBX, ESI]),
        ("push eax", &[0x50], &[EAX, ESP]),
        ("push [ebx]", &[0xff, 0x33], &[ESP]),
        ("bts [ebx], ecx", &[0x0f, 0xab, 0x0b], &[ECX]),
        ("shl dword [ebx], cl", &[0xd3, 0x23], &[ECX]),
        ("mul dword [edx]", &[0xf7, 0x22], &[EAX, EDX]),
        ("xor eax, eax", &[0x31, 0xc0], &[]),
        ("movsd xmm0, [ebx]", &[0xf2, 0x0f, 0x10, 0x03], &[]),
        ("cmpltsd xmm0, [ebx]", &[0xf2, 0x0f, 0xc2, 0x03, 1], &[]),
        // The decoder does not say that the register makes an address.
        ("clzero", &[0x0f, 0x01, 0xfc], &[EAX]),
        ("fstp dword [ebx]", &[0xd9, 0x1b], &[]),
    ] {
        let instruction = decode_bytes(bytes, Va(0x40_1000)).unwrap();
        assert_eq!(note(&instruction).values, mask(regs), "{name}");
    }
}

/// How far a string instruction moves its registers, and what the other marks say.
#[test]
fn the_marks_of_a_note() {
    let note = |bytes: &[u8]| note(&decode_bytes(bytes, Va(0x40_1000)).unwrap());
    for (bytes, advance) in [
        (&[0xa4][..], 1),
        (&[0x66, 0xa5], 2),
        (&[0xa5], 4),
        (&[0xaa], 1),
        (&[0xab], 4),
        (&[0xad], 4),
        (&[0xaf], 4),
        (&[0xa7], 4),
        (&[0x64, 0xa5], 4),
        (&[0xf3, 0xa5], 0),
        (&[0xf2, 0xae], 0),
        (&[0x67, 0xa5], 0),
        (&[0xf2, 0x0f, 0x10, 0x03], 0),
        (&[0xf2, 0x0f, 0xc2, 0x03, 1], 0),
        (&[0x8d, 0x76, 4], 0),
    ] {
        assert_eq!(note(bytes).advance, advance, "{bytes:02x?}");
    }
    // Repeated, it still moves each register by itself and ECX alone.
    assert!(note(&[0xf3, 0xa5]).string() && note(&[0xa5]).string());
    assert!(!note(&[0x67, 0xa5]).string() && !note(&[0xf2, 0x0f, 0x10, 0x03]).string());
    // cld, std, popfd.
    for bytes in [&[0xfc][..], &[0xfd], &[0x9d]] {
        assert!(note(bytes).direction(), "{bytes:02x?}");
    }
    assert!(!note(&[0x01, 0xc8]).direction() && !note(&[0xa5]).direction());
    // mov ds, ax, pop es, lds eax, [ebx], and then mov ax, ds, push fs, mov fs:[eax], esp.
    for bytes in [&[0x8e, 0xd8][..], &[0x07], &[0xc5, 0x03]] {
        assert!(note(bytes).segment(), "{bytes:02x?}");
    }
    for bytes in [&[0x8c, 0xd8][..], &[0x0f, 0xa0], &[0x64, 0x89, 0x20]] {
        assert!(!note(bytes).segment(), "{bytes:02x?}");
    }
    // cmpsd reads twice, a rotation of memory once.
    assert!(note(&[0xa7]).more_loads());
    assert!(!note(&[0xa5]).more_loads() && !note(&[0xd1, 0x03]).more_loads());
    // bt with the offset in a register, on memory, in a register, and with a fixed one.
    assert!(note(&[0x0f, 0xa3, 0x0b]).moved_load());
    assert!(!note(&[0x0f, 0xa3, 0xcb]).moved_load());
    assert!(!note(&[0x0f, 0xba, 0x23, 1]).moved_load());
    // fnstenv, fnsave, fxsave, xsave, xsavec and xsaveopt [ebx].
    for bytes in [
        &[0xd9, 0x33][..],
        &[0xdd, 0x33],
        &[0x0f, 0xae, 0x03],
        &[0x0f, 0xae, 0x23],
        &[0x0f, 0xc7, 0x23],
        &[0x0f, 0xae, 0x33],
    ] {
        assert!(note(bytes).fpu_pointer(), "{bytes:02x?}");
    }
    assert!(!note(&[0xd9, 0x1b]).fpu_pointer() && !note(&[0xd9, 0x3b]).fpu_pointer());
    // mov dr0, eax, movd xmm0, eax, fld [ebx], mov ds, ax, sahf, popfd, ldmxcsr [ebx] and fldcw [ebx].
    for bytes in [
        &[0x0f, 0x23, 0xc0][..],
        &[0x66, 0x0f, 0x6e, 0xc0],
        &[0xd9, 0x03],
        &[0x8e, 0xd8],
        &[0x9e],
        &[0x9d],
        &[0x0f, 0xae, 0x13],
        &[0xd9, 0x2b],
    ] {
        assert!(note(bytes).leaves(), "{bytes:02x?}");
    }
    // add eax, [ebx], cmp eax, [ebx], imul eax, ebx, bsf eax, ebx and xadd [ebx], eax.
    for bytes in [
        &[0x03, 0x03][..],
        &[0x3b, 0x03],
        &[0x0f, 0xaf, 0xc3],
        &[0x0f, 0xbc, 0xc3],
        &[0x0f, 0xc1, 0x03],
    ] {
        assert!(!note(bytes).leaves(), "{bytes:02x?}");
    }
}
