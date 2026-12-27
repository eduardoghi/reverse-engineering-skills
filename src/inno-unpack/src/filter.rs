//! The filter that makes the operands of CALL and JMP absolute, so that x86 code compresses better.

/// Undoes the filter in place. Only the low 24 bits change. The high byte is flipped when bit 23 is set, and operands
/// whose high byte isn't 00 or FF were left alone by the compiler.
pub fn undo(block: &mut [u8], address: u32) {
    let limit = block.len().saturating_sub(4);
    let mut pos = 0;
    while let Some(found) = block
        .get(pos..limit)
        .and_then(|rest| memchr::memchr2(0xE8, 0xE9, rest))
    {
        pos += found + 1;
        if let Some([low, middle, high, top]) =
            block.get_mut(pos..).and_then(|rest| rest.first_chunk_mut())
            && matches!(*top, 0x00 | 0xFF)
        {
            // Addresses are modulo 2^24, so cutting the position to 32 bits loses nothing.
            let next = address.wrapping_add(pos as u32).wrapping_add(4);
            let relative = u32::from_le_bytes([*low, *middle, *high, 0]).wrapping_sub(next);
            if relative & 0x80_0000 != 0 {
                *top ^= 0xFF;
            }
            [*low, *middle, *high, _] = relative.to_le_bytes();
        }
        pos += 4;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The definition, one byte at a time, as TransformCallInstructions has it.
    fn reference(block: &mut [u8], address: u32) {
        let size = block.len().saturating_sub(4);
        let mut i = 0;
        while i < size {
            i += 1;
            if !matches!(block[i - 1], 0xE8 | 0xE9) {
                continue;
            }
            if block[i + 3] == 0x00 || block[i + 3] == 0xFF {
                let next = address.wrapping_add(i as u32 + 4) & 0xFF_FFFF;
                let absolute = [block[i], block[i + 1], block[i + 2], 0];
                let relative = u32::from_le_bytes(absolute).wrapping_sub(next);
                block[i..i + 3].copy_from_slice(&relative.to_le_bytes()[..3]);
                if relative & 0x80_0000 != 0 {
                    block[i + 3] = !block[i + 3];
                }
            }
            i += 4;
        }
    }

    fn compare(block: &[u8], address: u32) {
        let (mut ours, mut theirs) = (block.to_vec(), block.to_vec());
        undo(&mut ours, address);
        reference(&mut theirs, address);
        let end = &block[block.len().saturating_sub(12)..];
        assert!(ours == theirs, "address {address:#x}, end {end:x?}");
    }

    #[test]
    fn every_short_block_matches_the_definition() {
        const BYTES: [u8; 5] = [0xE8, 0xE9, 0x00, 0xFF, 0x7F];
        for size in 0..=8 {
            for number in 0..5usize.pow(size) {
                let digits = (0..size).map(|digit| BYTES[number / 5usize.pow(digit) % 5]);
                compare(&digits.collect::<Vec<u8>>(), 0x00FF_FFF0);
            }
        }
    }
}
