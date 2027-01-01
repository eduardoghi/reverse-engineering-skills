//! The zstd stream of the records that `perf record -z` writes. perf flushes the stream and never ends it, so the blocks are
//! handed to `ruzstd` one at a time, which also bounds the memory of each step.

use std::io::Read;

use ruzstd::decoding::FrameDecoder;

use crate::perfdata::DAMAGED;

/// Magic, descriptor, window, dictionary and content size at their longest.
const MAX_FRAME_HEADER: usize = 18;
/// Output allowed besides `RATIO` times the compressed bytes. A program that waits in a loop gives samples with 64 KB of the
/// same stack, which perf compresses by more than 2,300 times.
const FLOOR: u64 = 1 << 28;
const RATIO: u64 = 8192;
const CEILING: u64 = 1 << 36;
/// Output given at a time, since the end of a frame releases the whole window.
const STEP: u64 = 1 << 18;
/// The last block of a frame, with nothing in it.
const LAST_BLOCK: [u8; 3] = [1, 0, 0];

#[derive(Default)]
pub struct Zstd {
    decoder: FrameDecoder,
    in_frame: bool,
    /// What came after the last whole block.
    pending: Vec<u8>,
    /// Output that wasn't taken yet.
    out: Vec<u8>,
    read: u64,
    written: u64,
}

impl Zstd {
    /// Decompresses the blocks that `chunk` completes. `take` removes what it can use from the output so far.
    pub fn feed(
        &mut self,
        chunk: &[u8],
        take: &mut impl FnMut(&mut Vec<u8>) -> Result<(), String>,
    ) -> Result<(), String> {
        self.read += chunk.len() as u64;
        let mut pending = std::mem::take(&mut self.pending);
        pending.extend_from_slice(chunk);
        let mut rest = pending.as_slice();
        while !rest.is_empty() {
            if !self.in_frame {
                let mut after = rest;
                if self.decoder.reset(&mut after).is_err() {
                    if rest.len() < MAX_FRAME_HEADER {
                        break;
                    }
                    return Err(DAMAGED.to_string());
                }
                self.in_frame = true;
                rest = after;
            }
            let Some((block, after)) = block_length(rest).and_then(|n| rest.split_at_checked(n))
            else {
                break;
            };
            self.block(block, take)?;
            rest = after;
        }
        // Without a copy, since a block can come in many records.
        pending.drain(..pending.len() - rest.len());
        self.pending = pending;
        Ok(())
    }

    /// Gives what the decoder still holds, and returns whether the data stops at the end of a block and of a record.
    pub fn finish(
        &mut self,
        take: &mut impl FnMut(&mut Vec<u8>) -> Result<(), String>,
    ) -> Result<bool, String> {
        if self.in_frame {
            self.block(&LAST_BLOCK, take)?;
        }
        Ok(self.pending.is_empty() && self.out.is_empty())
    }

    fn block(
        &mut self,
        block: &[u8],
        take: &mut impl FnMut(&mut Vec<u8>) -> Result<(), String>,
    ) -> Result<(), String> {
        let damaged = |_| DAMAGED.to_string();
        if self.decoder.decode_from_to(block, &mut []).is_err() {
            return Err(DAMAGED.to_string());
        }
        self.in_frame = !self.decoder.is_finished();
        loop {
            let mut part = (&mut self.decoder).take(STEP);
            let read = part.read_to_end(&mut self.out).map_err(damaged)?;
            if read == 0 {
                return Ok(());
            }
            self.written += read as u64;
            if self.written > (FLOOR + RATIO * self.read).min(CEILING) {
                return Err("the compressed data expands too much".to_string());
            }
            take(&mut self.out)?;
        }
    }
}

/// The length of the block that starts `data`, header included.
fn block_length(data: &[u8]) -> Option<usize> {
    let &[a, b, c] = data.first_chunk()?;
    let header = u32::from_le_bytes([a, b, c, 0]);
    // A block of one repeated byte holds only the byte.
    let content = if (header >> 1) & 3 == 1 {
        1
    } else {
        header >> 3
    };
    Some(3 + content as usize)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn output_that_expands_too_much_is_refused() {
        // Each four bytes are 128 KB of ones, and there are 512 MB of them.
        let bomb = [
            &[0x28, 0xb5, 0x2f, 0xfd, 0, 0x48][..],
            &[2, 0, 0x10, 1].repeat(4096),
        ]
        .concat();
        let mut take = |out: &mut Vec<u8>| {
            out.clear();
            Ok(())
        };
        let refused = Zstd::default().feed(&bomb, &mut take);
        assert_eq!(refused.unwrap_err(), "the compressed data expands too much");
    }

    #[test]
    fn a_block_in_many_records_is_not_copied_for_each_one() {
        const SIZE: usize = 1 << 17;
        let frame = [0x28, 0xb5, 0x2f, 0xfd, 0, 0x48];
        let header = &(SIZE as u32 * 8).to_le_bytes()[..3];
        let stream = [&frame, header, &vec![7; SIZE]].concat();
        let (mut zstd, mut moves, mut taken) = (Zstd::default(), 0, 0);
        for byte in stream.chunks(1) {
            let before = zstd.pending.as_ptr();
            let mut take = |out: &mut Vec<u8>| {
                taken += out.len();
                out.clear();
                Ok(())
            };
            zstd.feed(byte, &mut take).unwrap();
            moves += usize::from(zstd.pending.as_ptr() != before);
        }
        assert!(moves < 100, "{moves}");
        let mut take = |out: &mut Vec<u8>| {
            taken += out.len();
            out.clear();
            Ok(())
        };
        assert!(zstd.finish(&mut take).unwrap());
        assert_eq!(taken, SIZE);
    }
}
