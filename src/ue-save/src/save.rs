//! The GVAS data of a save, decompressed a block at a time when the file holds Unreal's chunks.

use std::ffi::OsString;

use miniz_oxide::inflate::TINFLStatus;
use miniz_oxide::inflate::core::inflate_flags::{
    TINFL_FLAG_PARSE_ZLIB_HEADER, TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF,
};
use miniz_oxide::inflate::core::{DecompressorOxide, decompress};

use crate::cursor::{Cursor, Data};
use crate::error::{Error, Result, malformed};
use crate::input::{Input, Window};
use crate::oodle::Oodle;

const GVAS: &[u8] = b"GVAS";
const PACKAGE_FILE_TAG: u64 = 0x9E2A_83C1;
const CHUNK_TAG: [u8; 8] = PACKAGE_FILE_TAG.to_le_bytes();
/// How far into the file a game's own header can put the first chunk.
const MAX_PREFIX: u64 = 4096;
const CHUNK_HEADER: u64 = 32;
/// The saves this was tried on used blocks of 128 KiB. The cap only rejects nonsense sizes before
/// memory is allocated for them.
const MAX_BLOCK: u64 = 64 << 20;
/// The most a block can take in the file. A real one isn't much larger than its data.
const MAX_PACKED: u64 = 2 * MAX_BLOCK;
/// Unreal writes the tag itself as the block size in old files and reads it as its default.
const LEGACY_BLOCK: u64 = 128 << 10;
const MAX_TOTAL: u64 = 1 << 30;
const MAX_BLOCKS: usize = 1 << 20;
/// A save up to this size is decompressed once and stays in memory. A larger one is decompressed
/// again as it is read.
const MAX_KEPT: u64 = 16 << 20;

/// The room for a zlib block starts at this and doubles as the data comes, so that a size that the
/// stream doesn't hold is never filled.
const FIRST_ROOM: usize = LEGACY_BLOCK as usize;

#[derive(Clone, Copy)]
struct Block {
    /// Where it is in the file, and how many bytes it takes there.
    at: u64,
    packed: u64,
    /// Where its data ends in the whole.
    end: u64,
    size: u64,
}

pub struct Save {
    input: Input,
    /// Empty when the file is the GVAS data itself.
    blocks: Vec<Block>,
    len: u64,
    /// Decompressed data.
    window: Window,
    zlib: Box<DecompressorOxide>,
    library: Option<OsString>,
    oodle: Option<Oodle>,
    /// How many texts have UTF-16 that isn't valid, and where the last of them starts.
    pub replaced: u64,
    last_replaced: u64,
}

impl Save {
    /// Finds the GVAS data and checks every block before any of it is used. `warn` gets a message
    /// about bytes that aren't read.
    pub fn open(input: Input, library: Option<OsString>, warn: impl FnOnce(&str)) -> Result<Self> {
        let mut save = Self {
            len: input.len(),
            input,
            blocks: Vec::new(),
            window: Window::default(),
            zlib: Box::default(),
            library,
            oodle: None,
            replaced: 0,
            last_replaced: 0,
        };
        let mut at = Cursor {
            pos: 0,
            end: save.len,
        };
        let head = { at }.take(&mut save.input, save.len.min(MAX_PREFIX) as usize)?;
        if head.starts_with(GVAS) {
            return Ok(save);
        }
        let tag = head.windows(CHUNK_TAG.len()).position(|w| w == CHUNK_TAG);
        at.pos = tag.ok_or_else(|| {
            malformed!("neither GVAS nor a compressed chunk tag in the first {MAX_PREFIX} bytes")
        })? as u64;
        save.len = 0;
        while at.left() >= CHUNK_HEADER && { at }.array(&mut save.input)? == CHUNK_TAG {
            save.read_chunk(&mut at)?;
        }
        let (pos, left) = (at.pos, at.left());
        if left > 0 {
            let rest = at.take(&mut save.input, left.min(CHUNK_TAG.len() as u64) as usize)?;
            if CHUNK_TAG.starts_with(rest) {
                return Err(malformed!("the chunk at {pos} is cut short"));
            }
            warn(&format!(
                "{left} bytes after the last compressed chunk aren't read, from offset {pos}"
            ));
        }
        if save.len < GVAS.len() as u64 || save.bytes(0, GVAS.len())? != GVAS {
            return Err(malformed!("the decompressed data doesn't start with GVAS"));
        }
        Ok(save)
    }

    pub fn len(&self) -> u64 {
        self.len
    }

    /// Reads the chunk at `at` and decompresses its blocks, which checks them.
    fn read_chunk(&mut self, at: &mut Cursor) -> Result<()> {
        let chunk = at.pos;
        at.skip(CHUNK_TAG.len() as u64)?;
        let mut largest = at.u64(&mut self.input)?;
        let packed = at.u64(&mut self.input)?;
        let size = at.u64(&mut self.input)?;
        if largest == PACKAGE_FILE_TAG {
            largest = LEGACY_BLOCK;
        }
        if !(1..=MAX_BLOCK).contains(&largest) {
            return Err(malformed!(
                "block size {largest} at {} is outside 1 to {MAX_BLOCK}",
                chunk + 8
            ));
        }
        if size > MAX_TOTAL - self.len {
            return Err(malformed!(
                "the chunk at {chunk} expands to {size} bytes, past the limit of {MAX_TOTAL} in all"
            ));
        }
        let mut blocks = Vec::new();
        let (mut total, mut packed_total) = (0, 0u128);
        while total < size {
            let row = at.pos;
            { *at }.skip(16)?;
            let packed = at.u64(&mut self.input)?;
            let size = at.u64(&mut self.input)?;
            // Every block but the last holds exactly the block size, so a larger one is corrupt.
            if !(1..=largest).contains(&size) {
                return Err(malformed!(
                    "block of {size} bytes at {row} is outside 1 to {largest}"
                ));
            }
            if self.blocks.len() + blocks.len() == MAX_BLOCKS {
                return Err(malformed!("more than {MAX_BLOCKS} compressed blocks"));
            }
            total += size;
            packed_total += u128::from(packed);
            blocks.push(Block {
                at: 0,
                packed,
                end: self.len + total,
                size,
            });
        }
        if total != size || packed_total != u128::from(packed) {
            return Err(malformed!(
                "the block table of the chunk at {chunk} doesn't add up to its totals \
                 ({packed_total} and {total} for {packed} and {size})"
            ));
        }
        self.len += size;
        for block in &mut blocks {
            block.at = at.pos;
            at.skip(block.packed)?;
            self.append(*block)?;
            if self.len > MAX_KEPT {
                self.window.start = block.end;
                self.window.data.clear();
            }
        }
        self.blocks.append(&mut blocks);
        Ok(())
    }

    /// Decompresses a block at the end of the window.
    fn append(&mut self, block: Block) -> Result<()> {
        let Block {
            at, packed, size, ..
        } = block;
        if packed > MAX_PACKED {
            return Err(malformed!(
                "the block at {at} takes {packed} bytes, past the limit of {MAX_PACKED}"
            ));
        }
        let packed = self.input.bytes(at, packed as usize)?;
        let out = &mut self.window.data;
        if is_zlib(packed) {
            return inflate(&mut self.zlib, packed, out, size as usize, at);
        }
        let oodle = match (&self.oodle, &self.library) {
            (Some(oodle), _) => oodle,
            (None, Some(library)) => self.oodle.insert(Oodle::load(library)?),
            (None, None) => {
                return Err(malformed!(
                    "the blocks are compressed with Oodle, pass --oodle with the library"
                ));
            }
        };
        oodle.decompress(packed, out, size as usize)
    }

    /// Moves the window so that it has the bytes from `pos` to `end`.
    fn load(&mut self, pos: u64, end: u64) -> Result<()> {
        if (self.window.start..=self.window.end()).contains(&pos) {
            let used = (pos - self.window.start) as usize;
            self.window.data.drain(..used);
            self.window.start = pos;
        } else if let Some(block) = self.block(pos) {
            self.window.data.clear();
            self.window.start = block.end - block.size;
        }
        while self.window.end() < end
            && let Some(block) = self.block(self.window.end())
        {
            // Every block was right when the save was opened.
            self.append(block).map_err(|error| match error {
                Error::Malformed(reason) => {
                    Error::Fatal(format!("the file changed while it was read, {reason}"))
                }
                error => error,
            })?;
        }
        Ok(())
    }

    /// The block that has the byte at `pos` of the whole.
    fn block(&self, pos: u64) -> Option<Block> {
        let index = self.blocks.partition_point(|block| block.end <= pos);
        self.blocks.get(index).copied()
    }
}

impl Data for Save {
    fn bytes(&mut self, pos: u64, n: usize) -> Result<&[u8]> {
        if self.blocks.is_empty() {
            return self.input.bytes(pos, n);
        }
        if self.window.get(pos, n).is_none() {
            self.load(pos, pos + n as u64)?;
        }
        self.window
            .get(pos, n)
            .ok_or_else(|| malformed!("read of {n} bytes at {pos} runs past the data"))
    }

    // A text can be read twice, when what follows it decides how to go on.
    fn replaced(&mut self, at: u64) {
        if at > self.last_replaced {
            self.last_replaced = at;
            self.replaced += 1;
        }
    }
}

/// Whether `block` starts with a zlib header, deflate with a window of at most 32 KiB and the check
/// bits that make the first two bytes a multiple of 31.
fn is_zlib(block: &[u8]) -> bool {
    let Some(&[method, flags]) = block.first_chunk() else {
        return false;
    };
    method & 0x0F == 8 && method >> 4 <= 7 && u16::from_be_bytes([method, flags]) % 31 == 0
}

/// Adds to `out` the `size` bytes of the zlib stream in `block`, which has to end with its checksum
/// right where the block ends.
fn inflate(
    zlib: &mut DecompressorOxide,
    block: &[u8],
    out: &mut Vec<u8>,
    size: usize,
    at: u64,
) -> Result<()> {
    let flags = TINFL_FLAG_PARSE_ZLIB_HEADER | TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF;
    zlib.init();
    let start = out.len();
    let (mut read, mut written, mut room) = (0, 0, size.min(FIRST_ROOM));
    let status = loop {
        out.resize(start + room, 0);
        // A slice of its own, because a block can't refer to the data of the one before.
        let (_, data) = out.split_at_mut(start);
        let rest = block.get(read..).unwrap_or_default();
        let (status, taken, added) = decompress(zlib, rest, data, written, flags);
        read += taken;
        written += added;
        if status != TINFLStatus::HasMoreOutput || room == size {
            break status;
        }
        let more = size.min(2 * room) - room;
        // Not one byte further than the size of the block, which a Vec that grows by itself can pass
        // by almost as much again.
        out.reserve_exact(more);
        room += more;
    };
    Err(match status {
        TINFLStatus::Done if written == size && read == block.len() => return Ok(()),
        TINFLStatus::Done | TINFLStatus::FailedCannotMakeProgress if written == size => {
            malformed!("zlib block at {at} isn't one complete stream")
        }
        TINFLStatus::Done | TINFLStatus::FailedCannotMakeProgress | TINFLStatus::HasMoreOutput => {
            malformed!("zlib block at {at} doesn't hold the {size} bytes the table gives")
        }
        TINFLStatus::Adler32Mismatch => malformed!("zlib block at {at} doesn't match its checksum"),
        _ => malformed!("zlib block at {at} is corrupt"),
    })
}

#[cfg(test)]
mod tests {
    use miniz_oxide::deflate::compress_to_vec_zlib;

    use super::*;

    /// Inflates a block after the data of another one, and gives the error and the room made for it.
    fn read(packed: &[u8], size: usize) -> (Result<()>, Vec<u8>) {
        let mut out = vec![1; 100];
        let done = inflate(&mut Box::default(), packed, &mut out, size, 0);
        (done, out.split_off(100))
    }

    #[test]
    fn room_is_made_only_for_data_that_comes() {
        for (held, room) in [(4, 128 << 10), ((128 << 10) + 1, 256 << 10)] {
            let (done, out) = read(&compress_to_vec_zlib(&vec![7; held], 1), 64 << 20);
            let error = done.unwrap_err();
            assert!(matches!(&error, Error::Malformed(reason) if reason.contains("doesn't hold")));
            assert_eq!(out.len(), room, "{held}");
        }
    }

    #[test]
    fn a_block_larger_than_the_first_room_is_read_whole() {
        // Neither the data nor the stream repeats, so each step has to go on from where the last one
        // stopped in both.
        let mut state = 1u32;
        let data: Vec<u8> = std::iter::repeat_with(|| {
            state = state.wrapping_mul(0x0019_660D).wrapping_add(0x3C6E_F35F);
            (state >> 26) as u8
        })
        .take(1 << 20)
        .collect();
        let mut packed = compress_to_vec_zlib(&data, 1);
        let (done, out) = read(&packed, data.len());
        assert!(done.is_ok() && out == data);
        for size in [data.len() - 1, data.len() + 1] {
            assert!(read(&packed, size).0.is_err(), "{size}");
        }
        packed.push(0);
        assert!(read(&packed, data.len()).0.is_err());
    }

    #[test]
    fn a_block_takes_no_more_memory_than_its_size() {
        let size = 3 * (128 << 10);
        let (packed, mut out) = (compress_to_vec_zlib(&vec![7; size], 1), Vec::new());
        inflate(&mut Box::default(), &packed, &mut out, size, 0).unwrap();
        assert_eq!(out.capacity(), size);
    }
}
