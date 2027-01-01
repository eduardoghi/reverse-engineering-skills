//! A compressed block, which holds the metadata or the engine. It is split in 4 KiB pieces, each with a checksum that covers
//! the encrypted bytes, so decryption comes after it.

use std::io::{self, ErrorKind, Read};

use chacha20::XChaCha20;
use chacha20::cipher::StreamCipher;
use lzma_rust2::LzmaReader;

use crate::crypto::Checksum;
use crate::cursor::{array, u8_at, u32_at, u64_at};
use crate::error::{Error, NOT_ENOUGH_MEMORY, Result, fail};
use crate::source::Source;

const PIECE: usize = 4096;
/// Doesn't depend on the sizes the file declares, which are untrusted.
const MAX_BLOCK: usize = 1 << 28;

/// How the blocks of one installer are stored.
#[derive(Clone, Copy)]
pub struct Format {
    pub checksum: Checksum,
    /// Stored sizes went from 32 to 64 bits in 6.7. The version decides, because a header can pass the checksum at both
    /// widths.
    pub wide: bool,
}

/// Decodes the block at `pos` and returns its data and the position after it.
pub fn read(
    source: &Source,
    pos: u64,
    format: Format,
    cipher: Option<XChaCha20>,
) -> Result<(Vec<u8>, u64)> {
    read_up_to(source, pos, format, cipher, MAX_BLOCK)
}

/// Where the data of the block at `pos` starts, its stored size and whether it is compressed.
pub fn header(source: &Source, pos: u64, format: Format) -> Result<(u64, u64, bool)> {
    let size = if format.wide { 13 } else { 9 };
    let head = source.bytes(pos, size)?;
    let covered = head.get(4..).unwrap_or_default();
    if head.len() < size || format.checksum.of(covered) != u32_at(&head, 0)? {
        return fail(format!("no valid block header at {pos:#x}"));
    }
    let stored = if format.wide {
        u64_at(&head, 4)?
    } else {
        u32_at(&head, 4)?.into()
    };
    let compressed = u8_at(&head, size - 1)? != 0;
    Ok((pos + size as u64, stored, compressed))
}

fn read_up_to(
    source: &Source,
    pos: u64,
    format: Format,
    mut cipher: Option<XChaCha20>,
    limit: usize,
) -> Result<(Vec<u8>, u64)> {
    let (mut pos, stored, compressed) = header(source, pos, format)?;
    let end = match pos.checked_add(stored) {
        Some(end) if end <= source.len => end,
        _ => return fail("block runs past the end of the file"),
    };
    let mut data = Vec::new();
    while pos < end {
        let left = usize::try_from(end - pos).unwrap_or(usize::MAX);
        let mut raw = source.bytes(pos, left.min(4 + PIECE))?;
        let Some((stored, piece)) = raw
            .split_first_chunk_mut()
            .filter(|(_, piece)| !piece.is_empty())
        else {
            return fail("incomplete block data piece");
        };
        if format.checksum.of(piece) != u32::from_le_bytes(*stored) {
            return fail(format!("bad CRC in block data at {:#x}", pos + 4));
        }
        if let Some(cipher) = &mut cipher {
            cipher.apply_keystream(piece);
        }
        if data.len() + piece.len() > limit {
            return fail(format!("stored block grows past {limit} bytes"));
        }
        data.extend_from_slice(piece);
        pos += raw.len() as u64;
    }
    if compressed {
        data = decompress(&data, limit)?;
    }
    Ok((data, end))
}

/// Decompresses raw LZMA behind its properties, up to an end marker or to the end of the input. Setup reads as much as it
/// needs and wants no marker.
fn decompress(packed: &[u8], limit: usize) -> Result<Vec<u8>> {
    let Some((props, packed)) = packed.split_first_chunk::<5>() else {
        return fail("incomplete LZMA properties in block");
    };
    // The output is limited, so it never needs a longer history.
    let dictionary = u32::from_le_bytes(array(props, 1)?).clamp(4096, MAX_BLOCK as u32);
    let mut piece = vec![0; 1 << 16];
    // From this size on, the data is asked for byte by byte.
    let mut careful = usize::MAX;
    loop {
        let decoder = LzmaReader::new_with_props(packed, u64::MAX, props[0], dictionary, None);
        let mut decoder = match decoder {
            Ok(decoder) => decoder,
            Err(error) => return Err(corrupt(&error)),
        };
        let mut data = Vec::new();
        loop {
            let wanted = careful.saturating_sub(data.len()).clamp(1, piece.len());
            match decoder.read(piece.get_mut(..wanted).unwrap_or_default()) {
                Ok(0) => return Ok(data),
                Ok(size) if data.len() + size > limit => {
                    return fail(format!("block expands past {limit} bytes"));
                }
                Ok(size) => data.extend_from_slice(piece.get(..size).unwrap_or_default()),
                Err(error) if error.kind() != ErrorKind::UnexpectedEof => {
                    return Err(corrupt(&error));
                }
                Err(_) if data.len() >= careful => return Ok(data),
                // The input ended inside this request, and the decoder doesn't tell how much of it is real.
                Err(_) => {
                    careful = data.len();
                    break;
                }
            }
        }
    }
}

/// What the decoder says about bad data, or about memory that it didn't get, which says nothing about the data.
fn corrupt(error: &io::Error) -> Error {
    if error.kind() == ErrorKind::OutOfMemory {
        return Error::Other(NOT_ENOUGH_MEMORY.to_owned());
    }
    Error::Installer(format!("corrupt LZMA data: {error}"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::error::Error;
    use crate::source::with_file;

    /// 64 KiB of zeros, after the five bytes of properties.
    #[rustfmt::skip]
    const ZEROS: &[u8] = &[
        0x5D, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x6F, 0xFD, 0xFF, 0xFF, 0xA3, 0xB7, 0xFF, 0x47, 0x3E, 0x48, 0x15,
        0x72, 0x39, 0x61, 0x51, 0xB8, 0x92, 0x28, 0xE6, 0xA3, 0x86, 0x07, 0xF9, 0xEE, 0xE4, 0x1E, 0x82, 0xD3, 0x2F,
        0xC5, 0x3A, 0x3C, 0x01, 0x4B, 0xB1, 0x7E, 0xC9, 0x8A, 0x8A, 0x4D, 0x2F, 0xA3, 0x0D, 0xD9, 0x7F, 0xA6, 0xE3,
        0x8C, 0x23, 0x11, 0x53, 0xE0, 0x59, 0x18, 0xC5, 0x75, 0x8A, 0xE2, 0x77, 0xF8, 0xB6, 0x94, 0x7F, 0x0C, 0x6A,
        0xC0, 0xDE, 0x74, 0x49, 0x64, 0x5C, 0xA3, 0xCD, 0xE7, 0xA3, 0xFF, 0xFF, 0x0C, 0x1C, 0x00, 0x00,
    ];

    fn block(payload: &[u8], compressed: bool, wide: bool) -> Vec<u8> {
        let stored = payload.len() + 4 * payload.len().div_ceil(PIECE);
        let width = if wide { 8 } else { 4 };
        let mut head = stored.to_le_bytes()[..width].to_vec();
        head.push(compressed.into());
        let mut data = crc32fast::hash(&head).to_le_bytes().to_vec();
        data.extend(head);
        for piece in payload.chunks(PIECE) {
            data.extend(crc32fast::hash(piece).to_le_bytes());
            data.extend(piece);
        }
        data
    }

    fn read_file(data: &[u8], limit: usize) -> std::result::Result<Vec<u8>, String> {
        let format = Format {
            checksum: Checksum::Crc32,
            wide: true,
        };
        match with_file(data, |source| read_up_to(source, 0, format, None, limit)) {
            Ok((plain, _)) => Ok(plain),
            Err(Error::Installer(message)) => Err(message),
            Err(error) => panic!("{error:?}"),
        }
    }

    #[test]
    fn a_block_stops_at_its_limit() {
        let zeros = block(ZEROS, true, true);
        assert_eq!(read_file(&zeros, 1 << 16), Ok(vec![0; 1 << 16]));
        let error = Err("block expands past 65535 bytes".into());
        assert_eq!(read_file(&zeros, 0xFFFF), error);
        let plain = vec![7; 2 * PIECE + 1];
        let stored = block(&plain, false, true);
        assert_eq!(read_file(&stored, plain.len()), Ok(plain));
        let error = Err("stored block grows past 8192 bytes".into());
        assert_eq!(read_file(&stored, 8192), error);
    }

    #[test]
    fn everything_the_decoder_of_setup_takes_is_read() {
        // lc 8, lp 4 and pb 4, without an end marker. liblzma refuses lc and lp above 4 together.
        #[rustfmt::skip]
        let packed = [
            0xE0, 0x00, 0x10, 0x00, 0x00, 0x00, 0x29, 0x99, 0x4A, 0x87, 0x53, 0x80, 0x80, 0xE4, 0x65, 0x30, 0x99, 0x0E,
            0x62, 0x03, 0xA1, 0xA0, 0xD3, 0x00, 0x83, 0xB9, 0xA6, 0x01, 0x6A, 0x3A, 0x87, 0x7A, 0x87, 0x0D, 0xB5, 0x87,
            0xEA, 0x65, 0x45, 0x5C, 0x56, 0x19, 0x57, 0x6B, 0xD5, 0xF4, 0xC7, 0xA1, 0x22, 0xB8, 0x46, 0x8B, 0x5F, 0x19,
            0xD7, 0xC0, 0x4F, 0x65, 0x24, 0xD8, 0x5E, 0x7A, 0xB5, 0xFC, 0x65, 0x97, 0x48, 0x80, 0x00,
        ];
        let plain = b"Setup reads this with its own decoder, and so must the tool.";
        assert_eq!(decompress(&packed, 100).unwrap(), plain);
        // A cut one gives what its bytes hold and nothing made up.
        for size in 10..packed.len() {
            let short = decompress(&packed[..size], 100).unwrap();
            assert!(plain.starts_with(&short), "{size} bytes");
        }
    }

    #[test]
    fn damage_is_reported() {
        let good = block(ZEROS, true, true);
        let mut bad = good.clone();
        *bad.last_mut().unwrap() ^= 1;
        let cut = &good[..good.len() - 1];
        // A header of 9 bytes has a valid checksum of its own, but it isn't what this format stores.
        let narrow = block(ZEROS, true, false);
        // Only the checksum of a piece, with nothing after it.
        let head = [4, 0, 0, 0, 0, 0, 0, 0, 0];
        let empty = [&crc32fast::hash(&head).to_le_bytes(), &head[..], &[0; 4]].concat();
        for (data, message) in [
            (&*bad, "bad CRC in block data at 0x11"),
            (cut, "block runs past the end of the file"),
            (
                &block(&ZEROS[..4], true, true),
                "incomplete LZMA properties in block",
            ),
            (
                &block(&[], true, true),
                "incomplete LZMA properties in block",
            ),
            (&narrow, "no valid block header at 0x0"),
            (&empty, "incomplete block data piece"),
        ] {
            assert_eq!(read_file(data, 1 << 16), Err(message.into()));
        }
    }
}
