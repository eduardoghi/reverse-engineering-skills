//! The instructions that give the control to other code, which goes on after them with
//! registers and memory that the decoder does not list.

use super::super::domain::{EAX, ESP, GPRS, Kind, Value};
use super::super::state::State;
use super::super::transfer::{self, Op};
use super::lattice::op;

/// Every form of the list is one operation that destroys everything, whatever its operands are.
#[test]
fn an_instruction_that_gives_the_control_away_destroys_every_value() {
    let keys = [-8, -4, 4];
    let forms: [(&str, &[u8]); 31] = [
        ("hlt", &[0xf4]),
        ("in al, dx", &[0xec]),
        ("in eax, 0x80", &[0xe5, 0x80]),
        ("out dx, al", &[0xee]),
        ("insd", &[0x6d]),
        ("outsb", &[0x6e]),
        ("cli", &[0xfa]),
        ("sti", &[0xfb]),
        ("clts", &[0x0f, 0x06]),
        ("invd", &[0x0f, 0x08]),
        ("wbinvd", &[0x0f, 0x09]),
        ("wrmsr", &[0x0f, 0x30]),
        ("mov cr3, ecx", &[0x0f, 0x22, 0xd9]),
        ("mov eax, cr0", &[0x0f, 0x20, 0xc0]),
        ("mov dr7, eax", &[0x0f, 0x23, 0xf8]),
        ("lgdt [ebx]", &[0x0f, 0x01, 0x13]),
        ("bound ecx, [ebx]", &[0x62, 0x0b]),
        ("getsec", &[0x0f, 0x37]),
        ("enclu", &[0x0f, 0x01, 0xd7]),
        ("encls", &[0x0f, 0x01, 0xcf]),
        ("enclv", &[0x0f, 0x01, 0xc0]),
        ("vmfunc", &[0x0f, 0x01, 0xd4]),
        ("montmul", &[0xf3, 0x0f, 0xa6, 0xc0]),
        ("rep xsha1", &[0xf3, 0x0f, 0xa6, 0xc8]),
        ("rep xsha256", &[0xf3, 0x0f, 0xa6, 0xd0]),
        ("rep xsha512", &[0xf3, 0x0f, 0xa6, 0xe0]),
        ("rep ccs_hash", &[0xf3, 0x0f, 0xa6, 0xe8]),
        ("xstore", &[0x0f, 0xa7, 0xc0]),
        ("rep xcryptcbc", &[0xf3, 0x0f, 0xa7, 0xd0]),
        ("rep ccs_encrypt", &[0xf3, 0x0f, 0xa7, 0xf0]),
        ("undocumented", &[0xf3, 0x0f, 0xa6, 0xf0]),
    ];
    for (text, bytes) in forms {
        let mut state = State::entry();
        state.regs[usize::from(ESP)] = Value::entry(ESP, -8);
        state.regs[usize::from(EAX)] = Value::constant(1);
        for index in 0..keys.len() {
            state.set_slot(index, Value::constant(7), &keys);
        }
        let op = op(bytes);
        assert!(
            matches!(
                op,
                Op::Generic {
                    incomplete: true,
                    ..
                }
            ),
            "{text} {op:?}"
        );
        transfer::apply_test(&mut state, &op, 0x1000, &[], &keys);
        for reg in 0..GPRS as u8 {
            assert_eq!(state.reg(reg).kind(), Kind::TopF, "{text} {reg}");
        }
        for index in 0..keys.len() {
            assert_eq!(
                state.slot(index, &keys).kind(),
                Kind::TopF,
                "{text} {index}"
            );
        }
        assert!(state.escaped, "{text}");
    }
    for bytes in [
        &[0x90][..],
        &[0x0f, 0x31],
        &[0x0f, 0xa2],
        &[0x9b],
        &[0xfc],
        &[0xf3, 0xab],
    ] {
        assert!(
            matches!(
                op(bytes),
                Op::Generic {
                    incomplete: false,
                    ..
                }
            ),
            "{bytes:02x?}"
        );
    }
}
