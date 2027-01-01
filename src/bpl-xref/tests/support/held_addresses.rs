//! Ways in which a function may hold the address of one of its instructions
//! and go there without an edge of its flow.

#![allow(dead_code)]

/// Code that holds `address` and returns, by its text. Only the last one goes
/// there with a transfer whose target the flow knows and does not follow.
pub fn holders(address: u32) -> Vec<(&'static str, Vec<u8>)> {
    let shapes: [(&str, &[u8], &[u8]); 13] = [
        ("push imm32 / ret", &[0x68], &[0xc3]),
        ("push imm32 / pop ecx / ret", &[0x68], &[0x59, 0xc3]),
        ("cs push imm32 / ret", &[0x2e, 0x68], &[0xc3]),
        ("repne push imm32 / ret", &[0xf2, 0x68], &[0xc3]),
        ("cs cs push imm32 / ret", &[0x2e, 0x2e, 0x68], &[0xc3]),
        (
            "push eax / mov [esp], imm32 / ret",
            &[0x50, 0xc7, 0x04, 0x24],
            &[0xc3],
        ),
        (
            "mov [0x10], imm32 / ret",
            &[0xc7, 0x05, 0x10, 0, 0, 0],
            &[0xc3],
        ),
        (
            "lea ecx, [disp32] / push ecx / ret",
            &[0x8d, 0x0d],
            &[0x51, 0xc3],
        ),
        (
            "mov ecx, imm32 / call ecx / ret",
            &[0xb9],
            &[0xff, 0xd1, 0xc3],
        ),
        (
            "mov ecx, imm32 / call ecx / ret, in the longer form",
            &[0xc7, 0xc1],
            &[0xff, 0xd1, 0xc3],
        ),
        ("cmp ecx, imm32 / ret", &[0x81, 0xf9], &[0xc3]),
        ("mov eax, [disp32] / ret", &[0xa1], &[0xc3]),
        ("call 0x23:address / ret", &[0x9a], &[0x23, 0x00, 0xc3]),
    ];
    shapes
        .into_iter()
        .map(|(text, before, after)| (text, [before, &address.to_le_bytes(), after].concat()))
        .collect()
}
