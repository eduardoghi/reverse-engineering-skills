//! The zlib streams of the blocks.
//!
//! `miniz_oxide` reads them, except for the deflate blocks with the fixed codes of RFC 1951. It builds
//! the tables of those codes again at each block, some 25,000 instructions, and such a block can take
//! only 10 bits. A small hostile file, or a save in tiny blocks, would spend nearly all of its time
//! there.

use miniz_oxide::inflate::TINFLStatus;
use miniz_oxide::inflate::core::inflate_flags::{
    TINFL_FLAG_STOP_ON_BLOCK_BOUNDARY, TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF,
};
use miniz_oxide::inflate::core::{BlockBoundaryState, DecompressorOxide, decompress};
use miniz_oxide::mz_adler32_oxide;

/// The room for a stream starts at this and doubles as the data comes, so that a size that the
/// stream doesn't hold is never filled.
const FIRST_ROOM: usize = 128 << 10;
/// The bit of the second byte of a stream that asks for a dictionary.
const DICTIONARY: u8 = 0x20;
/// The type of a deflate block with the fixed codes.
const FIXED: u64 = 1;
/// The symbol of the fixed literal code that the next 9 bits start with, and the size of the code.
static CODES: [(u16, u8); 512] = codes();

/// Whether `block` starts with a zlib header, deflate with a window of at most 32 KiB and the check
/// bits that make the first two bytes a multiple of 31.
pub fn is_zlib(block: &[u8]) -> bool {
    let Some(&[method, flags]) = block.first_chunk() else {
        return false;
    };
    method & 0x0F == 8 && method >> 4 <= 7 && u16::from_be_bytes([method, flags]) % 31 == 0
}

#[derive(Default)]
pub struct Inflater {
    state: Box<DecompressorOxide>,
    /// How many times `miniz_oxide` was called.
    #[cfg(test)]
    calls: usize,
}

impl Inflater {
    /// Adds to `out` the `size` bytes of the zlib stream in `block`, which has to end with its
    /// checksum right where the block ends. An error says what is wrong with the block.
    pub fn inflate(&mut self, block: &[u8], out: &mut Vec<u8>, size: usize) -> Result<(), String> {
        let mut room = Room::new(out, size);
        let read = self.stream(block, &mut room);
        verdict(read, block.len(), room.written, size)
    }

    /// Reads a whole stream and gives how many bytes of `block` it took.
    fn stream(&mut self, block: &[u8], room: &mut Room) -> Result<usize, TINFLStatus> {
        if block.get(1).is_none_or(|flags| flags & DICTIONARY != 0) {
            return Err(TINFLStatus::Failed);
        }
        let (mut pos, mut last) = (16, false);
        while !last {
            // One that is cut short is found by what reads the block.
            let header = load(block, pos);
            if header >> 1 & 3 == FIXED {
                pos = fixed(block, pos + 3, room)?;
                last = header & 1 == 1;
            } else {
                last = self.others(block, &mut pos, room)?;
            }
        }
        let end = pos.div_ceil(8);
        let sum = block.get(end..).and_then(|rest| rest.first_chunk());
        let sum = sum.ok_or(TINFLStatus::FailedCannotMakeProgress)?;
        if mz_adler32_oxide(1, room.data()) != u32::from_be_bytes(*sum) {
            return Err(TINFLStatus::Adler32Mismatch);
        }
        Ok(end + sum.len())
    }

    /// Reads from the block at the bit `pos` to the next one with the fixed codes, and moves `pos`.
    /// Gives whether the stream ended.
    fn others(
        &mut self,
        block: &[u8],
        pos: &mut usize,
        room: &mut Room,
    ) -> Result<bool, TINFLStatus> {
        let flags = TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF | TINFL_FLAG_STOP_ON_BLOCK_BOUNDARY;
        // The bits of a byte that is only partly read belong to the state.
        let num_bits = (pos.wrapping_neg() % 8) as u8;
        *self.state = DecompressorOxide::from_block_boundary_state(&BlockBoundaryState {
            num_bits,
            bit_buf: load(block, *pos) as u8 & ((1 << num_bits) - 1),
            ..BlockBoundaryState::default()
        });
        let mut read = pos.div_ceil(8);
        loop {
            #[cfg(test)]
            {
                self.calls += 1;
            }
            let (rest, written) = (block.get(read..).unwrap_or_default(), room.written);
            let (status, taken, added) =
                decompress(&mut self.state, rest, room.all(), written, flags);
            read += taken;
            room.written += added;
            match status {
                TINFLStatus::HasMoreOutput if room.grow() => {}
                TINFLStatus::BlockBoundary => {
                    let bits = self
                        .state
                        .block_boundary_state()
                        .map_or(0, |at| at.num_bits);
                    *pos = 8 * read - usize::from(bits);
                    if load(block, *pos) >> 1 & 3 == FIXED {
                        return Ok(false);
                    }
                }
                TINFLStatus::Done => {
                    *pos = 8 * read;
                    return Ok(true);
                }
                status => return Err(status),
            }
        }
    }
}

/// Judges a stream by how many of the `packed` bytes of its block it took, or by why it stopped, and
/// by how many of the `size` bytes it gave.
fn verdict(
    read: Result<usize, TINFLStatus>,
    packed: usize,
    written: usize,
    size: usize,
) -> Result<(), String> {
    Err(match read {
        Ok(read) if written == size && read == packed => return Ok(()),
        Ok(_) | Err(TINFLStatus::FailedCannotMakeProgress) if written == size => {
            "isn't one complete stream".to_owned()
        }
        Ok(_) | Err(TINFLStatus::FailedCannotMakeProgress | TINFLStatus::HasMoreOutput) => {
            format!("doesn't hold the {size} bytes the table gives")
        }
        Err(TINFLStatus::Adler32Mismatch) => "doesn't match its checksum".to_owned(),
        Err(_) => "is corrupt".to_owned(),
    })
}

/// Where the data of a stream goes, after what the vector already has.
struct Room<'a> {
    out: &'a mut Vec<u8>,
    start: usize,
    written: usize,
    size: usize,
}

impl<'a> Room<'a> {
    fn new(out: &'a mut Vec<u8>, size: usize) -> Self {
        let start = out.len();
        // The memory for the whole block is asked for at once, but it isn't used before the data comes.
        // Growing a step at a time can move the data and fail where the whole block fits. If this fails,
        // the block may still hold less than its size.
        let _ = out.try_reserve(size);
        out.resize(start + size.min(FIRST_ROOM), 0);
        Self {
            out,
            start,
            written: 0,
            size,
        }
    }

    /// The room made so far, without the data of the block before, which this one can't refer to.
    fn all(&mut self) -> &mut [u8] {
        self.out.split_at_mut(self.start).1
    }

    fn data(&self) -> &[u8] {
        let end = self.start + self.written;
        self.out.get(self.start..end).unwrap_or_default()
    }

    /// Makes more room, unless there is already as much as the stream should need.
    fn grow(&mut self) -> bool {
        let made = self.out.len() - self.start;
        let more = self.size.min(2 * made) - made;
        self.out.resize(self.out.len() + more, 0);
        more > 0
    }

    /// Room for as many literals as the 57 bits of a word can have.
    fn next(&mut self) -> Option<&mut [u8; 6]> {
        let (_, next) = self.out.split_at_mut_checked(self.start + self.written)?;
        next.first_chunk_mut()
    }

    fn push(&mut self, byte: u8) -> Result<(), TINFLStatus> {
        loop {
            if let Some(next) = self.out.get_mut(self.start + self.written) {
                *next = byte;
                self.written += 1;
                return Ok(());
            }
            if !self.grow() {
                return Err(TINFLStatus::HasMoreOutput);
            }
        }
    }

    /// Repeats the `size` bytes that start `distance` bytes back, which can be fewer than `size`.
    fn repeat(&mut self, distance: usize, size: usize) -> Result<(), TINFLStatus> {
        if distance > self.written {
            return Err(TINFLStatus::Failed);
        }
        let (mut at, end) = (self.start + self.written, self.start + self.written + size);
        while self.out.len() < end {
            if !self.grow() {
                return Err(TINFLStatus::HasMoreOutput);
            }
        }
        let from = at - distance;
        while at < end {
            let ready = (at - from).min(end - at);
            self.out.copy_within(from..from + ready, at);
            at += ready;
        }
        self.written += size;
        Ok(())
    }
}

/// At least 57 bits of `block` from the bit `pos` on, the first one lowest. Past the end they are 0.
fn load(block: &[u8], pos: usize) -> u64 {
    let rest = block.get(pos / 8..).unwrap_or_default();
    let word = match rest.first_chunk() {
        Some(word) => u64::from_le_bytes(*word),
        None => rest
            .iter()
            .rev()
            .fold(0, |word, byte| word << 8 | u64::from(*byte)),
    };
    word >> (pos % 8)
}

/// The bits that come next, and where they are in the block.
struct Bits<'a> {
    block: &'a [u8],
    word: u64,
    pos: usize,
}

impl Bits<'_> {
    fn take(&mut self, size: usize) -> Result<usize, TINFLStatus> {
        let bits = self.word as usize & ((1 << size) - 1);
        self.word >>= size;
        self.pos += size;
        if self.pos > 8 * self.block.len() {
            return Err(TINFLStatus::FailedCannotMakeProgress);
        }
        Ok(bits)
    }

    /// The symbol that comes next and the size of its code.
    fn symbol(&self) -> (u16, u8) {
        let code = CODES.get(self.word as usize % CODES.len());
        code.copied().unwrap_or_default()
    }

    /// Reads literals while there is a word of the block and room for the most that fit in it.
    fn literals(&mut self, room: &mut Room) {
        while self.pos + 64 <= 8 * self.block.len() {
            let Some(next) = room.next() else { return };
            self.word = load(self.block, self.pos);
            let mut read = 0;
            for byte in next {
                let (symbol, size) = self.symbol();
                let Ok(literal) = u8::try_from(symbol) else {
                    room.written += read;
                    return;
                };
                *byte = literal;
                self.word >>= size;
                self.pos += usize::from(size);
                read += 1;
            }
            room.written += read;
        }
    }
}

/// Reads the codes of a fixed block from the bit `pos` on, and gives where they end.
fn fixed(block: &[u8], pos: usize, room: &mut Room) -> Result<usize, TINFLStatus> {
    let mut bits = Bits {
        block,
        word: 0,
        pos,
    };
    loop {
        bits.literals(room);
        bits.word = load(block, bits.pos);
        let (symbol, size) = bits.symbol();
        bits.take(size.into())?;
        match symbol {
            0..=255 => room.push(symbol as u8)?,
            256 => return Ok(bits.pos),
            257..=285 => {
                let (base, extra) = match usize::from(symbol) - 257 {
                    code @ 0..=7 => (3 + code, 0),
                    28 => (258, 0),
                    code => (3 + ((4 + code % 4) << (code / 4 - 1)), code / 4 - 1),
                };
                let length = base + bits.take(extra)?;
                let (base, extra) = match (bits.take(5)? as u8).reverse_bits() >> 3 {
                    code @ 0..=3 => (1 + usize::from(code), 0),
                    code @ 4..=29 => {
                        let extra = usize::from(code / 2 - 1);
                        (1 + (usize::from(2 + code % 2) << extra), extra)
                    }
                    _ => return Err(TINFLStatus::Failed),
                };
                let distance = base + bits.take(extra)?;
                room.repeat(distance, length)?;
            }
            _ => return Err(TINFLStatus::Failed),
        }
    }
}

// An index out of range doesn't compile, because this only runs for the value of `CODES`.
#[allow(clippy::indexing_slicing)]
const fn codes() -> [(u16, u8); 512] {
    let mut codes = [(0, 0); 512];
    let mut next = 0;
    while next < codes.len() {
        // A code starts at its highest bit, which is the first one in the stream.
        let code = (next as u16).reverse_bits() >> 7;
        codes[next] = match code >> 2 {
            0..0x18 => (256 + (code >> 2), 7),
            0x18..0x60 => ((code >> 1) - 0x30, 8),
            0x60..0x64 => (280 + (code >> 1) - 0xC0, 8),
            _ => (144 + code - 0x190, 9),
        };
        next += 1;
    }
    codes
}

#[cfg(test)]
mod tests {
    use miniz_oxide::deflate::compress_to_vec_zlib;
    use miniz_oxide::inflate::core::inflate_flags::TINFL_FLAG_PARSE_ZLIB_HEADER;

    use super::*;

    /// Numbers that don't repeat in the length of a test.
    struct Random(u32);

    impl Random {
        fn below(&mut self, limit: usize) -> usize {
            self.0 = self.0.wrapping_mul(0x0019_660D).wrapping_add(0x3C6E_F35F);
            (self.0 >> 8) as usize % limit
        }
    }

    /// Writes a zlib stream a bit at a time.
    struct Writer {
        bytes: Vec<u8>,
        used: u32,
    }

    impl Writer {
        fn new() -> Self {
            Self {
                bytes: vec![0x78, 0x9C],
                used: 8,
            }
        }

        /// Adds the `size` lowest bits of `value`, the lowest one first.
        fn put(&mut self, value: usize, size: u32) {
            for bit in 0..size {
                if self.used == 8 {
                    self.bytes.push(0);
                    self.used = 0;
                }
                *self.bytes.last_mut().unwrap() |= ((value >> bit & 1) as u8) << self.used;
                self.used += 1;
            }
        }

        /// Adds a Huffman code, which goes from its highest bit.
        fn code(&mut self, code: usize, size: u32) {
            self.put(code.reverse_bits() >> (usize::BITS - size), size);
        }

        /// Adds a symbol of a fixed block, as the table of the RFC gives its code.
        fn symbol(&mut self, symbol: usize) {
            match symbol {
                0..=143 => self.code(0b0011_0000 + symbol, 8),
                144..=255 => self.code(0b1_1001_0000 + symbol - 144, 9),
                256..=279 => self.code(symbol - 256, 7),
                _ => self.code(0b1100_0000 + symbol - 280, 8),
            }
        }

        /// Adds a copy of 258 bytes from 300 bytes back to a fixed block.
        fn copy(&mut self) {
            self.symbol(285);
            self.code(16, 5);
            self.put(300 - 257, 7);
        }

        fn stored(&mut self, last: usize, data: &[u8]) {
            self.put(last, 3);
            self.used = 8;
            self.bytes.extend((data.len() as u16).to_le_bytes());
            self.bytes.extend((!data.len() as u16).to_le_bytes());
            self.bytes.extend(data);
        }

        /// Adds a block with codes of its own, which only has the end of the block.
        fn dynamic(&mut self) {
            self.put(0b100, 3);
            // 257 literals, 1 distance and 18 lengths for the code of the lengths, in the order of the
            // RFC. 18 repeats zeros and takes 1 bit, 0 and 1 take 2.
            self.put(0, 5);
            self.put(0, 5);
            self.put(14, 4);
            for symbol in 0..18 {
                let size = match symbol {
                    2 => 1,
                    3 | 17 => 2,
                    _ => 0,
                };
                self.put(size, 3);
            }
            for zeros in [138, 118] {
                self.code(0, 1);
                self.put(zeros - 11, 7);
            }
            self.code(0b11, 2);
            self.code(0b10, 2);
            self.code(0, 1);
        }

        /// Ends a stream that holds `data`.
        fn end(mut self, data: &[u8]) -> Vec<u8> {
            self.bytes.extend(mz_adler32_oxide(1, data).to_be_bytes());
            self.bytes
        }
    }

    /// Inflates a block after the data of another one, and gives the room made for it too.
    fn read(packed: &[u8], size: usize) -> (Result<(), String>, Vec<u8>) {
        let mut out = vec![1; 100];
        let done = Inflater::default().inflate(packed, &mut out, size);
        (done, out.split_off(100))
    }

    /// The same by `miniz_oxide` alone, in a single step. Gives also how much data came.
    fn reference(packed: &[u8], size: usize) -> (Result<(), String>, Vec<u8>, usize) {
        let flags = TINFL_FLAG_PARSE_ZLIB_HEADER | TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF;
        let mut out = vec![0; size];
        let (status, taken, added) = decompress(&mut Box::default(), packed, &mut out, 0, flags);
        let read = match status {
            TINFLStatus::Done => Ok(taken),
            status => Err(status),
        };
        (verdict(read, packed.len(), added, size), out, added)
    }

    #[test]
    fn room_is_made_only_for_data_that_comes() {
        // There is never memory for the second size.
        for size in [64 << 20, isize::MAX as usize] {
            for (held, room) in [(4, FIRST_ROOM), (FIRST_ROOM + 1, 2 * FIRST_ROOM)] {
                let (done, out) = read(&compress_to_vec_zlib(&vec![7; held], 1), size);
                let error = done.unwrap_err();
                assert!(error.starts_with("doesn't hold"), "{error}");
                assert_eq!(out.len(), room, "{size} {held}");
            }
        }
    }

    #[test]
    fn a_block_larger_than_the_first_room_is_read_whole() {
        // Neither the data nor the stream repeats, so each step has to go on from where the last one
        // stopped in both.
        let mut random = Random(1);
        let data: Vec<u8> = std::iter::repeat_with(|| random.below(64) as u8)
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
    fn the_memory_of_a_block_is_asked_for_once() {
        let (mut out, size) = (Vec::new(), 3 * FIRST_ROOM);
        let mut room = Room::new(&mut out, size);
        assert_eq!((room.out.len(), room.out.capacity()), (FIRST_ROOM, size));
        while room.grow() {}
        assert_eq!((out.len(), out.capacity()), (size, size));
    }

    /// Literals and copies of a fixed block that start up to 7 bytes before the end of the room.
    #[test]
    fn a_fixed_block_goes_on_past_the_room_made_so_far() {
        for end in [FIRST_ROOM, 2 * FIRST_ROOM] {
            for held in end - 7..=end {
                for copy in [false, true] {
                    let (mut random, mut stream) = (Random(3), Writer::new());
                    stream.put(0b011, 3);
                    for _ in 0..300 + (held - 300) % 258 {
                        stream.symbol(random.below(256));
                    }
                    for _ in 0..(held - 300) / 258 {
                        stream.copy();
                    }
                    if copy {
                        stream.copy();
                    } else {
                        for _ in 0..20 {
                            stream.symbol(random.below(256));
                        }
                    }
                    stream.symbol(256);
                    let (_, data, size) = reference(&stream.bytes, 3 * FIRST_ROOM);
                    assert_eq!(size, held + if copy { 258 } else { 20 });
                    let packed = stream.end(&data[..size]);
                    let (done, out) = read(&packed, size);
                    assert!(done.is_ok(), "{held} {copy}: {done:?}");
                    assert!(out == data[..size], "{held} {copy}");
                    // The room still grows, but not enough.
                    let error = read(&packed, size - 1).0.unwrap_err();
                    assert!(error.starts_with("doesn't hold"), "{held} {copy}: {error}");
                }
            }
        }
    }

    /// `miniz_oxide` would build the tables of every one of these blocks.
    #[test]
    fn blocks_with_the_fixed_codes_are_read_here() {
        let data = [b'a'; 1000];
        for stored in [0, 1] {
            let mut stream = Writer::new();
            for _ in 0..stored {
                stream.stored(0, b"");
            }
            for _ in 0..1000 {
                stream.put(0b010, 3);
                stream.symbol(usize::from(b'a'));
                stream.symbol(256);
            }
            stream.put(0b011, 3);
            stream.symbol(256);
            let (mut zlib, mut out) = (Inflater::default(), Vec::new());
            zlib.inflate(&stream.end(&data), &mut out, 1000).unwrap();
            assert_eq!((zlib.calls, out.as_slice()), (stored, data.as_slice()));
        }
    }

    /// Cut at every byte and with every size that is near, for a match as far back as the data goes and
    /// for one that goes a byte further.
    #[test]
    fn a_short_stream_is_judged_as_by_miniz_oxide() {
        let data = b"GVAS\xC8\xC9\xCA\xCBGVAS\xC8\xC9";
        for (code, extra, size) in [(5, 1, 1), (6, 0, 2)] {
            let mut stream = Writer::new();
            stream.put(0b011, 3);
            for &literal in &data[..8] {
                stream.symbol(literal.into());
            }
            stream.symbol(260);
            stream.code(code, 5);
            stream.put(extra, size);
            stream.symbol(256);
            let whole = stream.end(data);
            let mut good = 0;
            for cut in 2..=whole.len() {
                for size in 1..20 {
                    let (done, out) = read(&whole[..cut], size);
                    assert_eq!(done, reference(&whole[..cut], size).0, "{cut} {size}");
                    good += usize::from(done.is_ok() && out == data);
                }
            }
            assert_eq!(good, usize::from(code == 5));
        }
    }

    #[test]
    fn streams_are_read_as_by_miniz_oxide() {
        let mut random = Random(2);
        let noise: Vec<u8> = std::iter::repeat_with(|| random.below(256) as u8)
            .take(1 << 15)
            .collect();
        let mut broken = 0;
        for round in 0..300 {
            let mut stream = Writer::new();
            // Every distance is valid after this.
            stream.stored(0, &noise);
            for _ in 0..random.below(12) {
                match random.below(6) {
                    0 => stream.dynamic(),
                    1 => stream.stored(0, &noise[..random.below(20)]),
                    _ => {
                        stream.put(0b010, 3);
                        // Once, more literals than the first room has.
                        let most = if round == 0 { 150_000 } else { 40 };
                        for _ in 0..random.below(most) {
                            stream.symbol(random.below(256));
                        }
                        for _ in 0..random.below(40) {
                            let length = 257 + random.below(29);
                            stream.symbol(length);
                            let extra = match length {
                                265..=284 => (length as u32 - 261) / 4,
                                _ => 0,
                            };
                            stream.put(random.below(1 << extra), extra);
                            let distance = random.below(30);
                            stream.code(distance, 5);
                            let extra = (distance as u32 / 2).saturating_sub(1);
                            stream.put(random.below(1 << extra), extra);
                            if random.below(2) == 0 {
                                stream.symbol(random.below(256));
                            }
                        }
                        stream.symbol(256);
                    }
                }
            }
            stream.put(0b011, 3);
            stream.symbol(256);
            let (_, data, size) = reference(&stream.bytes, 2 << 20);
            let good = stream.end(&data[..size]);
            let (done, out) = read(&good, size);
            assert!(done.is_ok() && out == data[..size], "{round}: {done:?}");
            for _ in 0..40 {
                let mut bad = good.clone();
                let mut declared = size;
                // Past the header and most of the noise, where a change only breaks the checksum.
                let at = (1 << 15) + random.below(bad.len() - (1 << 15));
                match random.below(4) {
                    0 => bad.truncate(at),
                    1 => declared = (size + random.below(7)).saturating_sub(3),
                    2 => bad.extend([0; 3]),
                    _ => bad[at] ^= 1 << random.below(8),
                }
                let (expected, data, _) = reference(&bad, declared);
                let (done, out) = read(&bad, declared);
                assert_eq!(done, expected, "{round}");
                match done {
                    Ok(()) => assert!(out == data, "{round}"),
                    Err(_) => broken += 1,
                }
            }
        }
        assert!(broken > 9000, "{broken}");
    }

    #[test]
    fn a_stream_that_asks_for_a_dictionary_is_corrupt() {
        let packed = [&[0x78, 0x20], &compress_to_vec_zlib(b"GVAS", 1)[2..]].concat();
        assert!(is_zlib(&packed));
        assert_eq!(read(&packed, 4).0, reference(&packed, 4).0);
        assert_eq!(read(&packed, 4).0.unwrap_err(), "is corrupt");
    }
}
