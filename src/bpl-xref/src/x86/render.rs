//! Initial Capstone-compatible renderer.
//!
//! This is deliberately separate from decoding and from semantic consumers.
//! It formats the typed IR and records where Capstone syntax cannot be
//! reproduced without copying a Capstone defect.

use iced_x86::{Mnemonic, OpAccess, Register};

use super::ir::{
    Instruction, MemoryOperand, Operand, OperandKind, Prefixes, mnemonic_name, register_name,
};

pub fn format_instruction(instruction: &Instruction) -> String {
    let mut out = String::new();
    if instruction.prefixes.contains(Prefixes::LOCK) {
        out.push_str("lock ");
    }
    if string_operation(instruction.mnemonic)
        || matches!(instruction.mnemonic, Mnemonic::Ret | Mnemonic::Retf)
    {
        if instruction.prefixes.contains(Prefixes::REPE)
            && matches!(instruction.mnemonic, Mnemonic::Ret | Mnemonic::Retf)
        {
            out.push_str("repz ");
        } else if instruction.prefixes.contains(Prefixes::REP) {
            out.push_str("rep ");
        } else if instruction.prefixes.contains(Prefixes::REPE) {
            out.push_str("repe ");
        } else if instruction.prefixes.contains(Prefixes::REPNE) {
            out.push_str("repne ");
        }
    }
    let mnemonic = mnemonic_name(instruction.mnemonic);
    out.push_str(match mnemonic.as_str() {
        "popad" => "popal",
        "pushad" => "pushal",
        _ => &mnemonic,
    });
    let operands = instruction.operands();
    let mut emitted = 0usize;
    if !operands.is_empty() {
        out.push(' ');
        for (index, operand) in operands.iter().enumerate() {
            if matches!(instruction.mnemonic, Mnemonic::Xlatb)
                && matches!(operand.kind, OperandKind::Memory(_))
            {
                continue;
            }
            if index > 0
                && is_x87_pop(instruction.mnemonic)
                && matches!(operand.kind, OperandKind::Register(Register::ST0))
            {
                continue;
            }
            if emitted != 0 {
                out.push_str(", ");
            }
            out.push_str(&format_operand(instruction, operand, index));
            emitted += 1;
        }
        if emitted == 0 {
            out.pop();
        }
    }
    out.trim_end().to_owned()
}

fn format_operand(instruction: &Instruction, operand: &Operand, index: usize) -> String {
    match operand.kind {
        OperandKind::Register(register) => operand_register_name(instruction, register),
        OperandKind::Immediate { value, kind, size } => {
            format_immediate(instruction, value, kind, size, index)
        }
        OperandKind::Memory(memory) => format_memory(instruction, &memory, operand.access),
        OperandKind::NearBranch { target, .. } => format!("0x{target:x}"),
        OperandKind::FarBranch {
            selector, offset, ..
        } => format!("0x{selector:x}:0x{offset:x}"),
    }
}

fn string_operation(mnemonic: Mnemonic) -> bool {
    matches!(
        mnemonic,
        Mnemonic::Movsb
            | Mnemonic::Movsw
            | Mnemonic::Movsd
            | Mnemonic::Stosb
            | Mnemonic::Stosw
            | Mnemonic::Stosd
            | Mnemonic::Lodsb
            | Mnemonic::Lodsw
            | Mnemonic::Lodsd
            | Mnemonic::Scasb
            | Mnemonic::Scasw
            | Mnemonic::Scasd
            | Mnemonic::Cmpsb
            | Mnemonic::Cmpsw
            | Mnemonic::Cmpsd
            | Mnemonic::Insb
            | Mnemonic::Insw
            | Mnemonic::Insd
            | Mnemonic::Outsb
            | Mnemonic::Outsw
            | Mnemonic::Outsd
    )
}

fn is_x87_pop(mnemonic: Mnemonic) -> bool {
    matches!(
        mnemonic,
        Mnemonic::Faddp
            | Mnemonic::Fsubp
            | Mnemonic::Fsubrp
            | Mnemonic::Fmulp
            | Mnemonic::Fdivp
            | Mnemonic::Fdivrp
    )
}

fn operand_register_name(instruction: &Instruction, register: Register) -> String {
    if let Some(index) = x87_index(register) {
        return format!("st({index})");
    }
    // ARPL uses r16 operands but iced exposes the enclosing 32-bit register.
    if instruction.mnemonic == Mnemonic::Arpl {
        return match register {
            Register::ESI => "si".to_owned(),
            Register::EDI => "di".to_owned(),
            Register::EBP => "bp".to_owned(),
            Register::ESP => "sp".to_owned(),
            _ => register_name(register),
        };
    }
    register_name(register)
}

fn format_immediate(
    instruction: &Instruction,
    value: u32,
    kind: super::ir::ImmediateKind,
    _size: u8,
    index: usize,
) -> String {
    if instruction.mnemonic == Mnemonic::Enter && index == 1 {
        let signed = value as i8;
        if signed < 0 {
            return format!("-{}", format_magnitude(u64::from(signed.unsigned_abs())));
        }
        return if value <= 9 {
            value.to_string()
        } else {
            format!("0x{value:x}")
        };
    }
    if kind == super::ir::ImmediateKind::Signed {
        let signed = value as i32;
        if signed < 0 {
            if matches!(
                instruction.mnemonic,
                Mnemonic::And | Mnemonic::Or | Mnemonic::Xor | Mnemonic::Test
            ) {
                return format!("0x{value:x}");
            }
            return format!("-{}", format_magnitude(u64::from(signed.unsigned_abs())));
        }
    }
    if value <= 9 {
        value.to_string()
    } else {
        format!("0x{value:x}")
    }
}

fn format_memory(instruction: &Instruction, memory: &MemoryOperand, access: OpAccess) -> String {
    let mut out = String::new();
    let show_size = access != OpAccess::NoMemAccess && instruction.mnemonic != Mnemonic::Lea;
    if show_size {
        if memory.size.size() == 6 {
            out.push_str("ptr ");
        } else if let Some(size) = memory_size_name(instruction, memory) {
            out.push_str(size);
            out.push_str(" ptr ");
        }
    }
    let segment = if memory.segment_prefix != Register::None {
        Some(memory.segment_prefix)
    } else if memory.segment_visible {
        Some(memory.segment)
    } else {
        None
    };
    if let Some(segment) = segment
        && segment != Register::None
    {
        out.push_str(&register_name(segment));
        out.push(':');
    }
    out.push('[');
    let mut terms = false;
    if memory.base != Register::None {
        out.push_str(&register_name(memory.base));
        terms = true;
    }
    if memory.index != Register::None {
        if terms {
            out.push_str(" + ");
        }
        out.push_str(&register_name(memory.index));
        if memory.scale != 1 {
            out.push('*');
            out.push_str(&memory.scale.to_string());
        }
        terms = true;
    }
    let displacement = memory.displacement;
    if displacement != 0 || !terms {
        if !terms {
            if displacement == 0 {
                out.push('0');
            } else {
                out.push_str(&format!("0x{displacement:x}"));
            }
        } else {
            let signed = displacement as i32;
            if signed < 0 {
                out.push_str(" - ");
                out.push_str(&format_magnitude(signed.unsigned_abs() as u64));
            } else {
                out.push_str(" + ");
                out.push_str(&format_magnitude(u64::from(displacement)));
            }
        }
    }
    out.push(']');
    out
}

fn memory_size_name(instruction: &Instruction, memory: &MemoryOperand) -> Option<&'static str> {
    let size = memory.size.size();
    if size != 0 {
        return match size {
            1 => Some("byte"),
            2 => Some("word"),
            4 => Some("dword"),
            6 => Some("fword"),
            8 => Some("qword"),
            10 if matches!(instruction.mnemonic, Mnemonic::Fbld | Mnemonic::Fbstp) => Some("tbyte"),
            10 => Some("xword"),
            16 => Some("xmmword"),
            32 => Some("ymmword"),
            64 => Some("zmmword"),
            _ => None,
        };
    }
    string_memory_size(instruction.mnemonic)
}

fn string_memory_size(mnemonic: Mnemonic) -> Option<&'static str> {
    match mnemonic {
        Mnemonic::Movsb | Mnemonic::Stosb | Mnemonic::Lodsb | Mnemonic::Scasb | Mnemonic::Cmpsb => {
            Some("byte")
        }
        Mnemonic::Movsw | Mnemonic::Stosw | Mnemonic::Lodsw | Mnemonic::Scasw | Mnemonic::Cmpsw => {
            Some("word")
        }
        Mnemonic::Movsd | Mnemonic::Stosd | Mnemonic::Lodsd | Mnemonic::Scasd | Mnemonic::Cmpsd => {
            Some("dword")
        }
        _ => None,
    }
}

fn x87_index(register: Register) -> Option<u8> {
    Some(match register {
        Register::ST0 => 0,
        Register::ST1 => 1,
        Register::ST2 => 2,
        Register::ST3 => 3,
        Register::ST4 => 4,
        Register::ST5 => 5,
        Register::ST6 => 6,
        Register::ST7 => 7,
        _ => return None,
    })
}

fn format_magnitude(magnitude: u64) -> String {
    if magnitude <= 9 {
        magnitude.to_string()
    } else {
        format!("0x{magnitude:x}")
    }
}

#[cfg(test)]
mod tests {
    use super::super::decode::decode_bytes;
    use super::format_instruction;
    use crate::Va;

    fn decoded(bytes: &[u8]) -> String {
        format_instruction(&decode_bytes(bytes, Va(0x401000)).expect("instruction"))
    }

    #[test]
    fn renders_the_preserved_capstone_probe_corpus() {
        let cases: &[(&str, &[u8], &str)] = &[
            ("mov al", b"\xb0\x7f", "mov al, 0x7f"),
            ("mov ah", b"\xb4\x7f", "mov ah, 0x7f"),
            ("mov ax", b"\x66\x89\xd0", "mov ax, dx"),
            ("xor", b"\x31\xc0", "xor eax, eax"),
            ("xchg", b"\x87\x04\x24", "xchg dword ptr [esp], eax"),
            ("stos", b"\xf3\xab", "rep stosd dword ptr es:[edi], eax"),
            (
                "movs",
                b"\xf3\xa4",
                "rep movsb byte ptr es:[edi], byte ptr [esi]",
            ),
            ("fld1", b"\xd9\xe8", "fld1"),
            ("cmp", b"\x83\xf8\x04", "cmp eax, 4"),
            ("ja", b"\x77\x02", "ja 0x401004"),
            ("loop", b"\xe2\xfe", "loop 0x401000"),
            ("ret", b"\xc2\x08\x00", "ret 8"),
            ("call mem", b"\xff\x50\x34", "call dword ptr [eax + 0x34]"),
            (
                "add",
                b"\x83\x83\xfc\xff\xff\xff\x00",
                "add dword ptr [ebx - 4], 0",
            ),
            ("pop fs", b"\x64\x8f\x00", "pop dword ptr fs:[eax]"),
            ("push fs", b"\x64\xff\x30", "push dword ptr fs:[eax]"),
            (
                "call abs",
                b"\xff\x15\x00\x10\x40\x00",
                "call dword ptr [0x401000]",
            ),
            ("call rel", b"\xe8\xf0\xff\xff\xff", "call 0x400ff5"),
            (
                "case",
                b"\xff\x24\x85\x00\x10\x40\x00",
                "jmp dword ptr [eax*4 + 0x401000]",
            ),
            (
                "index byte",
                b"\x8a\x80\x00\x10\x40\x00",
                "mov al, byte ptr [eax + 0x401000]",
            ),
            ("lea", b"\x8d\x45\xf0", "lea eax, [ebp - 0x10]"),
            (
                "high abs",
                b"\xa1\x00\xf0\xff\xff",
                "mov eax, dword ptr [0xfffff000]",
            ),
            (
                "address size",
                b"\x67\x8b\x00",
                "mov eax, dword ptr [bx + si]",
            ),
        ];
        for (name, bytes, expected) in cases {
            assert_eq!(&decoded(bytes), expected, "{name}");
        }
    }

    #[test]
    fn enter_nesting_immediate_uses_the_signed_byte_value() {
        assert_eq!(decoded(b"\xc8\xa5\x19\x10"), "enter 0x19a5, 0x10");
        assert_eq!(decoded(b"\xc8\xa5\x19\x00"), "enter 0x19a5, 0");
        assert_eq!(decoded(b"\xc8\xa5\x19\x0a"), "enter 0x19a5, 0xa");
        assert_eq!(decoded(b"\xc8\xa5\x19\x90"), "enter 0x19a5, -0x70");
    }

    #[test]
    fn resolves_the_operand_size_jump_target() {
        // Capstone prints 0x411000 here. GNU objdump and ndisasm both print
        // 0x1000, matching iced. A 16-bit near jump truncates the next IP to
        // 16 bits. The Rust renderer keeps the independently verified target.
        assert_eq!(decoded(b"\x66\xe9\xfc\xff"), "jmp 0x1000");
    }
}
