//! Unpacks the start of the data of an installer.
//!
//! The installer goes on after some errors that the libraries stop at, such as a distance that goes past the start, and
//! then what it gives can depend on memory that the file doesn't tell. No compiler writes such a stream, so it gives
//! nothing here.
//!
//! Every error that doesn't come from the system or from too little memory is about the stream.

use std::io::{self, BufRead, Read};

use lzma_rust2::LzmaReader;
use miniz_oxide::inflate::TINFLStatus;
use miniz_oxide::inflate::core::inflate_flags::{
    TINFL_FLAG_HAS_MORE_INPUT, TINFL_FLAG_STOP_ON_BLOCK_BOUNDARY,
    TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF,
};
use miniz_oxide::inflate::core::{DecompressorOxide, decompress};

/// The pieces in which a solid installer reads its data and writes what it unpacks.
const INPUT_PIECE: usize = 1 << 14;
const OUTPUT_PIECE: usize = 1 << 15;

fn unreadable() -> io::Error {
    io::ErrorKind::InvalidData.into()
}

/// The first `length` bytes that LZMA gives, from a stream with its header of 5 bytes.
pub fn lzma(mut data: impl Read, length: usize) -> io::Result<Vec<u8>> {
    let mut start = [0; 6];
    data.read_exact(&mut start)?;
    let [properties, a, b, c, d, _] = start;
    let [lc, lp, pb] = [properties % 9, properties / 9 % 5, properties / 45].map(u32::from);
    let dictionary = u32::from_le_bytes([a, b, c, d]) as usize;
    // The installer makes the table of literals for lc + pb bits, so with a larger lp it goes on to the memory after it. It
    // also wraps a distance that is longer than the dictionary. The library refuses one, but it makes the dictionary larger
    // when it is under 4096 bytes or not a multiple of 16.
    let wraps = dictionary < length && (dictionary < 4096 || !dictionary.is_multiple_of(16));
    if lp > pb || wraps {
        return Err(unreadable());
    }
    // The installer ignores the first byte of the range coder, which the library wants to be zero.
    let input = [0].as_slice().chain(data);
    let dictionary = dictionary.min(length.max(4096)) as u32;
    let mut stream = LzmaReader::new(input, u64::MAX, lc, lp, pb, dictionary, None)?;
    let mut plain = vec![0; length];
    stream.read_exact(&mut plain)?;
    Ok(plain)
}

/// The first `length` bytes that deflate gives, from the data of a solid installer or from a part of it.
pub fn deflate(mut data: impl BufRead, length: usize, solid: bool) -> io::Result<Vec<u8>> {
    let flags = TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF
        | TINFL_FLAG_STOP_ON_BLOCK_BOUNDARY
        | TINFL_FLAG_HAS_MORE_INPUT;
    let mut plain = vec![0; length];
    let mut state = DecompressorOxide::new();
    let (mut read, mut written) = (0, 0);
    // A block takes time even when it gives nothing, and the ones of a compiler give thousands of bytes.
    let mut blocks = length / 64 + (1 << 14);
    while written < length {
        let piece = data.fill_buf()?;
        let ended = piece.is_empty();
        let (status, used, given) = decompress(&mut state, piece, &mut plain, written, flags);
        data.consume(used);
        read += used;
        written += given;
        match status {
            TINFLStatus::BlockBoundary => {
                blocks = blocks.checked_sub(1).ok_or_else(unreadable)?;
                let boundary = state.block_boundary_state().ok_or_else(unreadable)?;
                let left = usize::from(boundary.num_bits);
                if solid && written < length && goes_back(8 * read - left, written) {
                    return Err(unreadable());
                }
            }
            TINFLStatus::NeedsMoreInput if !ended => {}
            _ if written < length => return Err(unreadable()),
            _ => {}
        }
    }
    Ok(plain)
}

/// Whether a solid installer may read the last byte of its output as data after a block that ends here.
///
/// It goes back one byte then, when it has 8 bits or more that it didn't use. It can have at most 22, and when they are
/// the last ones of a piece of the input and it stopped there because a piece of output was full, it goes back to before
/// the buffer of the input, where the buffer of the output ends. This doesn't follow where it would have stopped, so every
/// block that ends there after a full piece of output counts.
fn goes_back(bits: usize, written: usize) -> bool {
    let left = bits.next_multiple_of(8 * INPUT_PIECE) - bits;
    written >= OUTPUT_PIECE && (8..=22).contains(&left)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lzma(data: &[u8], length: usize) -> Option<Vec<u8>> {
        super::lzma(data, length).ok()
    }

    /// The same whether the data comes whole or in pieces of any size.
    fn deflate(data: &[u8], length: usize, solid: bool) -> Option<Vec<u8>> {
        let whole = super::deflate(data, length, solid).ok();
        for size in [1, 7, INPUT_PIECE] {
            let pieces = io::BufReader::with_capacity(size, data);
            assert_eq!(super::deflate(pieces, length, solid).ok(), whole, "{size}");
        }
        whole
    }

    #[test]
    fn deflate_that_only_the_installer_unpacks_is_refused() {
        let stored = b"\x01\x03\x00\xfc\xffabc";
        assert_eq!(deflate(stored, 3, false).unwrap(), b"abc");
        assert_eq!(deflate(stored, 2, false).unwrap(), b"ab");
        // It ends before that, the data is cut, and the complement of the length is wrong.
        assert_eq!(deflate(stored, 4, false), None);
        assert_eq!(deflate(&stored[..7], 3, false), None);
        assert_eq!(deflate(b"\x01\x03\x00\x00\x00abc", 3, false), None);
        // A match at a distance of 2 after a single byte.
        assert_eq!(deflate(b"\x4b\x04\x42\x00", 4, false), None);
    }

    #[test]
    fn a_block_that_ends_right_before_a_piece_of_the_input_does_is_refused() {
        let stream = |length: u16| {
            let mut data = vec![0];
            data.extend(length.to_le_bytes());
            data.extend((!length).to_le_bytes());
            data.resize(5 + usize::from(length), 0);
            data.extend([1, 1, 0, 0xfe, 0xff, 0]);
            data
        };
        // The header of the block takes 5 bytes.
        let piece = 3 * (1 << 14) - 5;
        for (length, known) in [
            (piece, true),
            (piece - 1, false),
            (piece - 2, false),
            (piece - 3, true),
        ] {
            let (data, size) = (stream(length), usize::from(length));
            assert_eq!(deflate(&data, size + 1, true).is_some(), known, "{length}");
            assert!(deflate(&data, size + 1, false).is_some());
            // What comes after doesn't matter when the block already gives everything.
            assert!(deflate(&data, size, true).is_some());
        }
        for (left, written, known) in [
            (7, 1 << 15, true),
            (8, 1 << 15, false),
            (22, 1 << 15, false),
            (23, 1 << 15, true),
            (8, (1 << 15) - 1, true),
        ] {
            assert_eq!(goes_back((1 << 17) - left, written), !known, "{left}");
        }
        // Without a full piece of output the bits come from the same piece of the input.
        let short = stream((1 << 14) - 6);
        assert!(deflate(&short, (1 << 14) - 5, true).is_some());
    }

    #[test]
    fn blocks_that_give_too_little_are_refused() {
        // Empty blocks, then one with a byte.
        let after = |empty: usize| {
            let mut data = [0, 0, 0, 0xff, 0xff].repeat(empty);
            data.extend([1, 1, 0, 0xfe, 0xff, 7]);
            deflate(&data, 1, false)
        };
        assert_eq!(after(1 << 14).unwrap(), [7]);
        assert_eq!(after((1 << 14) + 1), None);
    }

    /// "ab" 40 times, as liblzma packs it.
    const LZMA: [u8; 19] = [
        93, 0, 0, 128, 0, 0, 48, 152, 168, 240, 24, 61, 255, 255, 255, 252, 32, 0, 0,
    ];

    #[test]
    fn lzma_that_only_the_installer_unpacks_is_refused() {
        let with = |at: usize, value: &[u8]| {
            let mut data = LZMA;
            data[at..at + value.len()].copy_from_slice(value);
            data
        };
        let expected = b"ab".repeat(40);
        assert_eq!(lzma(&LZMA, 80).unwrap(), expected);
        assert_eq!(lzma(&LZMA, 79).unwrap(), expected[..79]);
        assert_eq!(lzma(&with(5, &[7]), 80).unwrap(), expected);
        assert_eq!(lzma(&LZMA, 81), None);
        assert_eq!(lzma(&LZMA[..12], 80), None);
        assert_eq!(lzma(&LZMA[..5], 80), None);
        // The installer takes this one, with 5 bits of position.
        assert_eq!(lzma(&with(0, &[225]), 80), None);
        // The dictionary holds less than what comes out, so the installer could wrap a distance.
        assert_eq!(lzma(&with(1, &[79, 0, 0, 0]), 80), None);
        assert_eq!(lzma(&with(1, &[64, 0, 0, 0]), 80), None);
        assert_eq!(lzma(&with(1, &[80, 0, 0, 0]), 80).unwrap(), expected);
        assert_eq!(lzma(&with(1, &[0xff; 4]), 80).unwrap(), expected);
    }

    #[test]
    fn literals_past_the_table_of_the_installer_are_refused() {
        // Without lc and pb the table holds one set of literals, and lp gives the second byte another.
        let mut data = [0; 40];
        data[3] = 1;
        for (lp, pb, fits) in [(0, 0, true), (1, 0, false), (1, 1, true), (4, 3, false)] {
            data[0] = 9 * lp + 45 * pb;
            assert_eq!(lzma(&data, 9).is_some(), fits, "{lp} {pb}");
        }
    }
}
