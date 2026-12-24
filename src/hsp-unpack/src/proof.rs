//! What a file says about itself that a wrong key wouldn't give.
//!
//! One key hides a whole file, so a structure that goes from its first byte to its last one, with
//! the sizes and sums that it declares, proves the key. It doesn't prove that the author packed a
//! good file.

use std::array;
use std::io::{self, BufRead};

use crate::scramble::Table;

/// How much of a text is tried with every key.
pub const TRIED_SIZE: u64 = 4096;
/// How many texts of an archive are tried, since it can have a million of them.
const TRIED_TEXTS: u64 = 1024;
/// How much of a text every key reads. Few wrong ones go past it.
const TRIED_HEAD: usize = 64;
/// How many keys can go past it in an archive, since a text can be made to let thousands pass.
const TRIED_KEYS: u64 = 65536;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Proof {
    /// A structure that no wrong key gives.
    Structure,
    /// The characters of a text. Some wrong keys give these too, mostly when the file has few
    /// different bytes, so this proves the key only when `is_only_text` agrees.
    Text,
}

/// A file that can be read again from its start.
pub trait Stream: BufRead {
    fn rewind(&mut self);
}

/// What the texts of an archive took.
#[derive(Default)]
pub struct Tried {
    texts: u64,
    keys: u64,
}

impl Tried {
    /// Counts one more text, and tells whether there is room to try it.
    pub fn takes_text(&mut self) -> bool {
        self.texts += 1;
        self.texts <= TRIED_TEXTS && self.keys <= TRIED_KEYS
    }
}

/// Whether no other key gives a text from the start of a file, `stored`. A key undoes one byte, and
/// one that reads alike every byte `used` in the file isn't another one. The answer is no when the
/// archive takes too many keys.
pub fn is_only_text<Undo: Fn(u8) -> u8>(
    stored: &[u8],
    used: &[bool; 256],
    table: &Table,
    keys: impl Iterator<Item = Undo>,
    tried: &mut Tried,
) -> bool {
    // With 65,536 keys to try, each byte has to cost one look at a table.
    let steps: Vec<[u8; 256]> = (0..Text::STATES)
        .map(|state| array::from_fn(|byte| Text::from_state(state).next(byte as u8).state()))
        .collect();
    for undo in keys {
        let mut last = 0_u8;
        let goes_on = stored.iter().take(TRIED_HEAD).all(|value| {
            last = last.wrapping_add(undo(*value));
            matches!(last, b'\t' | b'\r' | b'\n' | b' '..=b'~' | 0x80..=0xfc)
        });
        if !goes_on {
            continue;
        }
        tried.keys += 1;
        if tried.keys > TRIED_KEYS {
            return false;
        }
        let (mut state, mut last) = (Text::default().state(), 0_u8);
        let is_text = stored.iter().all(|value| {
            last = last.wrapping_add(undo(*value));
            state = steps
                .get(usize::from(state))
                .map_or(0, |step| at(step, last));
            state > 0
        });
        if is_text && (0..=u8::MAX).any(|value| at(used, value) && at(table, value) != undo(value))
        {
            return false;
        }
    }
    true
}

/// What the `size` bytes of the stream follow from the first to the last, if anything.
pub fn find(stream: &mut impl Stream, size: u64) -> io::Result<Option<Proof>> {
    let mut input = Input { stream, left: size };
    let start = match input.take::<4>() {
        Ok(start) => start,
        // A shorter file can only be a text.
        Err(Stop::Differs) => [0; 4],
        Err(Stop::Read(error)) => return Err(error),
    };
    input.stream.rewind();
    input.left = size;
    let (proof, checked) = match start {
        [0x89, b'P', b'N', b'G'] => (Proof::Structure, input.png()),
        [b'G', b'I', b'F', b'8'] => (Proof::Structure, input.gif()),
        [0xff, 0xd8, 0xff, _] => (Proof::Structure, input.jpeg()),
        [b'B', b'M', ..] => (Proof::Structure, input.bmp()),
        [b'R', b'I', b'F', b'F'] => (Proof::Structure, input.riff()),
        [b'O', b'g', b'g', b'S'] => (Proof::Structure, input.ogg()),
        [b'M', b'T', b'h', b'd'] => (Proof::Structure, input.midi()),
        [0, 0, 1 | 2, 0] => (Proof::Structure, input.icon()),
        _ => (Proof::Text, input.text()),
    };
    match checked {
        Ok(()) if input.left == 0 => Ok(Some(proof)),
        Ok(()) | Err(Stop::Differs) => Ok(None),
        Err(Stop::Read(error)) => Err(error),
    }
}

enum Stop {
    /// The bytes aren't of the format.
    Differs,
    Read(io::Error),
}

type Checked<T = ()> = Result<T, Stop>;

fn require(fits: bool) -> Checked {
    if fits { Ok(()) } else { Err(Stop::Differs) }
}

struct Input<'s, S> {
    stream: &'s mut S,
    left: u64,
}

impl<S: Stream> Input<'_, S> {
    /// Shows the next bytes in parts, so that a declared size takes no memory.
    fn visit(&mut self, size: u64, mut show: impl FnMut(&[u8]) -> Checked) -> Checked {
        require(size <= self.left)?;
        self.left -= size;
        let mut left = size;
        while left > 0 {
            let part = self.stream.fill_buf().map_err(Stop::Read)?;
            let taken = usize::try_from(left).map_or(part.len(), |left| left.min(part.len()));
            require(taken > 0)?;
            show(part.get(..taken).unwrap_or_default())?;
            self.stream.consume(taken);
            left -= taken as u64;
        }
        Ok(())
    }

    fn skip(&mut self, size: u64) -> Checked {
        self.visit(size, |_| Ok(()))
    }

    fn take<const SIZE: usize>(&mut self) -> Checked<[u8; SIZE]> {
        let mut taken = [0; SIZE];
        let mut rest = taken.iter_mut();
        self.visit(SIZE as u64, |part| {
            part.iter()
                .zip(&mut rest)
                .for_each(|(from, to)| *to = *from);
            Ok(())
        })?;
        Ok(taken)
    }

    fn byte(&mut self) -> Checked<u8> {
        self.take().map(|[byte]| byte)
    }

    fn u16_le(&mut self) -> Checked<u16> {
        self.take().map(u16::from_le_bytes)
    }

    fn u32_le(&mut self) -> Checked<u32> {
        self.take().map(u32::from_le_bytes)
    }

    fn u32_be(&mut self) -> Checked<u32> {
        self.take().map(u32::from_be_bytes)
    }

    /// Every chunk has the CRC-32 of its bytes.
    fn png(&mut self) -> Checked {
        let table = crc_table(|sum| {
            if sum & 1 == 1 {
                sum >> 1 ^ 0xedb8_8320
            } else {
                sum >> 1
            }
        });
        let add = |sum: u32, byte: u8| at(&table, sum as u8 ^ byte) ^ sum >> 8;
        require(self.take()? == *b"\x89PNG\r\n\x1a\n")?;
        let mut is_first = true;
        loop {
            let size = self.u32_be()?;
            let kind: [u8; 4] = self.take()?;
            require(!is_first || kind == *b"IHDR")?;
            is_first = false;
            let mut sum = kind.into_iter().fold(u32::MAX, add);
            self.visit(size.into(), |part| {
                sum = part.iter().copied().fold(sum, add);
                Ok(())
            })?;
            require(self.u32_be()? == !sum)?;
            if kind == *b"IEND" {
                return Ok(());
            }
        }
    }

    /// Every page has a CRC-32 of its bytes.
    fn ogg(&mut self) -> Checked {
        let table = crc_table(|sum| {
            if sum >> 31 == 1 {
                sum << 1 ^ 0x04c1_1db7
            } else {
                sum << 1
            }
        });
        let add = |sum: u32, byte: u8| at(&table, (sum >> 24) as u8 ^ byte) ^ sum << 8;
        while self.left > 0 {
            let start: [u8; 22] = self.take()?;
            require(start.starts_with(b"OggS\0"))?;
            let declared = self.u32_le()?;
            let count = self.byte()?;
            let mut sum = start.into_iter().chain([0; 4]).chain([count]).fold(0, add);
            let mut size = 0;
            self.visit(count.into(), |sizes| {
                sum = sizes.iter().copied().fold(sum, add);
                size += sizes.iter().copied().map(u64::from).sum::<u64>();
                Ok(())
            })?;
            self.visit(size, |part| {
                sum = part.iter().copied().fold(sum, add);
                Ok(())
            })?;
            require(sum == declared)?;
        }
        Ok(())
    }

    /// The blocks lead from one to the next up to the trailer.
    fn gif(&mut self) -> Checked {
        let start: [u8; 6] = self.take()?;
        require(matches!(&start, b"GIF87a" | b"GIF89a"))?;
        let _size: [u8; 4] = self.take()?;
        let [flags, _, _] = self.take()?;
        self.colors(flags)?;
        let mut has_image = false;
        loop {
            match self.byte()? {
                b'!' => {
                    self.byte()?;
                }
                b',' => {
                    let _place: [u8; 8] = self.take()?;
                    let flags = self.byte()?;
                    self.colors(flags)?;
                    require((2..=8).contains(&self.byte()?))?;
                    has_image = true;
                }
                b';' => return require(has_image),
                _ => return Err(Stop::Differs),
            }
            loop {
                match self.byte()? {
                    0 => break,
                    size => self.skip(size.into())?,
                }
            }
        }
    }

    fn colors(&mut self, flags: u8) -> Checked {
        match flags >> 7 {
            0 => Ok(()),
            _ => self.skip(3 << (flags % 8 + 1)),
        }
    }

    /// The segments lead from one to the next, and an 0xff in the image is escaped, up to the end of
    /// the image.
    fn jpeg(&mut self) -> Checked {
        require(self.take()? == [0xff, 0xd8])?;
        let (mut marker, mut has_frame) = (self.marker()?, false);
        loop {
            match marker {
                0xd9 => return Err(Stop::Differs),
                0xc0..=0xc3 | 0xc5..=0xc7 | 0xc9..=0xcb | 0xcd..=0xcf => has_frame = true,
                0xc4 | 0xda..=0xef | 0xfe => {}
                _ => return Err(Stop::Differs),
            }
            let size = u16::from_be_bytes(self.take()?);
            require(size >= 2)?;
            self.skip(u64::from(size) - 2)?;
            if marker != 0xda {
                marker = self.marker()?;
                continue;
            }
            require(has_frame)?;
            // The byte after an 0xff, which can end a part.
            let mut last = 0;
            marker = loop {
                let byte = self.byte()?;
                if last == 0xff && !matches!(byte, 0 | 0xd0..=0xd7 | 0xff) {
                    break byte;
                }
                last = byte;
            };
            if marker == 0xd9 {
                return Ok(());
            }
        }
    }

    fn marker(&mut self) -> Checked<u8> {
        require(self.byte()? == 0xff)?;
        loop {
            match self.byte()? {
                0xff => {}
                marker => return Ok(marker),
            }
        }
    }

    /// The size of the file is the declared one, and the image has the size that its fields give.
    fn bmp(&mut self) -> Checked {
        let size = self.left;
        require(self.take()? == *b"BM")?;
        require(u64::from(self.u32_le()?) == size && self.u32_le()? == 0)?;
        let start = u64::from(self.u32_le()?);
        let header = self.u32_le()?;
        require(matches!(header, 40 | 52 | 56 | 108 | 124))?;
        let [width, height] = [self.u32_le()?, self.u32_le()?]
            .map(|side| u64::from(side.cast_signed().unsigned_abs()));
        let [planes, depth] = [self.u16_le()?, self.u16_le()?];
        require(planes == 1 && matches!(depth, 1 | 4 | 8 | 16 | 24 | 32))?;
        let packing = self.u32_le()?;
        let image = match packing {
            // Sides near 2^31 take more than 64 bits, and no file is that long.
            0 | 3 => ((width * u64::from(depth)).div_ceil(32) * 4).saturating_mul(height),
            1 | 2 => u64::from(self.u32_le()?),
            _ => return Err(Stop::Differs),
        };
        // Some programs pad the file to a multiple of 4.
        let end = start.saturating_add(image);
        require(start >= 14 + u64::from(header) && (end..=end.saturating_add(3)).contains(&size))?;
        self.skip(self.left)
    }

    /// The chunks lead from one to the next, one ends where the declared size does, and any after it
    /// end with the file, as in the ones that a program added tags to.
    fn riff(&mut self) -> Checked {
        require(self.take()? == *b"RIFF")?;
        let declared = u64::from(self.u32_le()?);
        let end = self.left.checked_sub(declared).ok_or(Stop::Differs)?;
        let form: [u8; 4] = self.take()?;
        let mut is_right = false;
        while self.left > 0 {
            let kind: [u8; 4] = self.take()?;
            require(kind.iter().all(|byte| matches!(byte, b' '..=b'~')))?;
            let size = u64::from(self.u32_le()?);
            if form == *b"WAVE" && kind == *b"fmt " {
                self.wave_format(size)?;
            } else {
                self.skip(size)?;
            }
            // The last pad byte is often missing.
            self.skip((size % 2).min(self.left))?;
            is_right |= self.left == end;
        }
        require(is_right)
    }

    fn wave_format(&mut self, size: u64) -> Checked {
        let kind = self.u16_le()?;
        let channels = u32::from(self.u16_le()?);
        let [rate, bytes] = [self.u32_le()?, self.u32_le()?];
        let [frame, depth] = [self.u16_le()?, self.u16_le()?].map(u32::from);
        let is_whole = u64::from(rate) * u64::from(frame) == u64::from(bytes);
        require(kind != 1 || frame == channels * depth.div_ceil(8) && is_whole)?;
        self.skip(size.checked_sub(16).ok_or(Stop::Differs)?)
    }

    /// The tracks lead from one to the next, and each has its end mark.
    fn midi(&mut self) -> Checked {
        require(self.take()? == *b"MThd\0\0\0\x06")?;
        let [kind, count, _] = [(); 3]
            .map(|()| self.take())
            .map(|field| field.map(u16::from_be_bytes));
        let count = count?;
        require(kind? <= 2 && count > 0)?;
        for _ in 0..count {
            require(self.take()? == *b"MTrk")?;
            let size = self.u32_be()?;
            self.skip(u64::from(size).checked_sub(3).ok_or(Stop::Differs)?)?;
            require(self.take()? == [0xff, 0x2f, 0])?;
        }
        Ok(())
    }

    /// The images follow the list in its order, and each repeats what the list says.
    fn icon(&mut self) -> Checked {
        let size = self.left;
        let [_, _, _, _, count, 0] = self.take()? else {
            return Err(Stop::Differs);
        };
        require(count > 0)?;
        let images: Vec<[u8; 16]> = (0..count).map(|_| self.take()).collect::<Checked<_>>()?;
        for image in images {
            let [width, height, _, 0, _, _, _, _, rest @ ..] = image else {
                return Err(Stop::Differs);
            };
            let rest = u64::from_le_bytes(rest);
            let (length, start) = (rest & 0xffff_ffff, rest >> 32);
            require(start == size - self.left && length >= 40)?;
            let header: [u8; 16] = self.take()?;
            let is_png = header.starts_with(b"\x89PNG\r\n\x1a\n");
            let [40, 0, 0, 0, across, 0, 0, 0, up, up_high, 0, 0, 1, 0, _, 0] = header else {
                require(is_png)?;
                self.skip(length - 16)?;
                continue;
            };
            // The image has a mask of the same height after it.
            let up = u16::from_le_bytes([up, up_high]);
            require(across == width && up == 2 * u16::from(height))?;
            self.skip(length - 16)?;
        }
        Ok(())
    }

    /// The characters of CP932 or UTF-8, with no control other than the ones of a text.
    fn text(&mut self) -> Checked {
        let mut text = Text::default();
        self.visit(self.left, |part| {
            text = part.iter().fold(text, |text, byte| text.next(*byte));
            require(text.state() > 0)
        })?;
        let Text { cp932, utf8 } = text;
        require(
            cp932.is_some_and(|state| !state.is_open) || utf8.is_some_and(|state| state.left == 0),
        )
    }
}

fn is_text(byte: u8) -> bool {
    matches!(byte, b' '..=b'~' | b'\t' | b'\r' | b'\n')
}

/// The encodings that the bytes of a text still fit.
#[derive(Clone, Copy)]
struct Text {
    cp932: Option<Cp932>,
    utf8: Option<Utf8>,
}

impl Default for Text {
    fn default() -> Self {
        Self {
            cp932: Some(Cp932::default()),
            utf8: Some(Utf8::default()),
        }
    }
}

impl Text {
    const STATES: u8 = 15;

    fn next(self, byte: u8) -> Self {
        Self {
            cp932: self.cp932.and_then(|state| state.next(byte)),
            utf8: self.utf8.and_then(|state| state.next(byte)),
        }
    }

    /// A number for each state, which is 0 for what is no longer a text.
    fn state(self) -> u8 {
        let cp932 = self.cp932.map_or(0, |state| 1 + u8::from(state.is_open));
        let utf8 = self.utf8.map_or(0, |state| 1 + state.left);
        5 * cp932 + utf8
    }

    fn from_state(state: u8) -> Self {
        let cp932 = (state / 5).checked_sub(1);
        Self {
            cp932: cp932.map(|open| Cp932 { is_open: open == 1 }),
            utf8: (state % 5).checked_sub(1).map(|left| Utf8 { left }),
        }
    }
}

/// The state of a reader of CP932 between two bytes.
#[derive(Clone, Copy, Default)]
struct Cp932 {
    /// The next byte is the second one of a character.
    is_open: bool,
}

impl Cp932 {
    fn next(self, byte: u8) -> Option<Self> {
        let is_open = matches!(byte, 0x81..=0x9f | 0xe0..=0xee | 0xfa..=0xfc);
        let fits = match self.is_open {
            true => matches!(byte, 0x40..=0x7e | 0x80..=0xfc),
            false => is_open || is_text(byte) || matches!(byte, 0xa1..=0xdf),
        };
        fits.then_some(Self {
            is_open: is_open && !self.is_open,
        })
    }
}

/// The state of a reader of UTF-8 between two bytes.
#[derive(Clone, Copy, Default)]
struct Utf8 {
    /// How many bytes the character still has.
    left: u8,
}

impl Utf8 {
    fn next(self, byte: u8) -> Option<Self> {
        let left = match (self.left, byte) {
            (0, 0xc2..=0xdf) => 1,
            (0, 0xe0..=0xef) => 2,
            (0, 0xf0..=0xf4) => 3,
            (0, _) => return is_text(byte).then_some(self),
            (left, 0x80..=0xbf) => left - 1,
            _ => return None,
        };
        Some(Self { left })
    }
}

fn crc_table(step: impl Fn(u32) -> u32) -> [u32; 256] {
    // The two CRCs put the byte at opposite ends of the sum.
    let is_reflected = step(1) != 2;
    array::from_fn(|byte| {
        let byte = byte as u32;
        let start = if is_reflected { byte } else { byte << 24 };
        (0..8).fold(start, |sum, _| step(sum))
    })
}

fn at<T: Copy + Default>(table: &[T; 256], index: u8) -> T {
    table.get(usize::from(index)).copied().unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A file that counts what is read of it, `part` bytes at a time.
    struct Counted<'a> {
        data: &'a [u8],
        at: usize,
        part: usize,
        read: u64,
    }

    impl io::Read for Counted<'_> {
        fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
            unreachable!()
        }
    }

    impl BufRead for Counted<'_> {
        fn fill_buf(&mut self) -> io::Result<&[u8]> {
            let end = self.data.len().min(self.at + self.part);
            Ok(&self.data[self.at..end])
        }

        fn consume(&mut self, amount: usize) {
            self.at += amount;
            self.read += amount as u64;
        }
    }

    impl Stream for Counted<'_> {
        fn rewind(&mut self) {
            self.at = 0;
        }
    }

    fn found(data: &[u8], part: usize) -> (Option<Proof>, u64) {
        let mut stream = Counted {
            data,
            at: 0,
            part,
            read: 0,
        };
        (find(&mut stream, data.len() as u64).unwrap(), stream.read)
    }

    /// The bytes of a PNG with this chunk after its header.
    fn png(size: u32, data: &[u8]) -> Vec<u8> {
        let mut png = b"\x89PNG\r\n\x1a\n\0\0\0\x0dIHDR".to_vec();
        png.extend([0; 13]);
        png.extend([0x2e, 0x90, 0x68, 0x0f]);
        png.extend(size.to_be_bytes());
        png.extend(data);
        png
    }

    #[test]
    fn the_parts_of_a_file_change_nothing() {
        let end = b"IEND\xae\x42\x60\x82";
        let wave = b"RIFF\x28\0\0\0WAVEfmt \x10\0\0\0\x01\0\x01\0\x40\x1f\0\0\x40\x1f\0\0\x01\0\x08\0data\x03\0\0\0abc\0";
        let jpeg = b"\xff\xd8\xff\xc0\0\x02\xff\xda\0\x02a\xff\0\xff\xff\xd9";
        for (data, expected) in [
            (png(0, end), Some(Proof::Structure)),
            (png(1, end), None),
            (wave.to_vec(), Some(Proof::Structure)),
            (jpeg.to_vec(), Some(Proof::Structure)),
            ("流れ\r\n".as_bytes().to_vec(), Some(Proof::Text)),
            (b"\x97\xac\x82\xea".to_vec(), Some(Proof::Text)),
            (b"\x97\xac\x82".to_vec(), None),
        ] {
            for part in 1..=data.len() {
                assert_eq!(found(&data, part).0, expected, "{data:?} {part}");
            }
        }
    }

    #[test]
    fn a_declared_size_costs_no_more_than_the_file() {
        let after = |start: &[u8]| [start, &[0; 4096]].concat();
        for data in [
            png(u32::MAX, &[0; 4096]),
            after(b"RIFF\xff\xff\xff\xffWAVEdata\xff\xff\xff\xff"),
            after(b"MThd\0\0\0\x06\0\0\xff\xff\0\0MTrk\xff\xff\xff\xff"),
            after(
                b"BM\x46\x10\0\0\0\0\0\0\xff\xff\xff\xff\x28\0\0\0\0\0\0\x80\0\0\0\x80\x01\0\x20\0",
            ),
            after(b"OggS\0\0"),
            after(b"\0\0\x01\0\xff\0"),
            after(b"\xff\xd8\xff\xe0\xff\xff"),
            after(b"GIF89a\xff\xff\xff\xff\xff\0\0"),
        ] {
            let (proof, read) = found(&data, 64);
            assert_eq!(proof, None);
            assert!(read <= data.len() as u64 + 4, "{data:?}");
        }
    }

    #[test]
    fn no_field_of_a_file_makes_a_sum_overflow() {
        let bmp =
            b"BM\x46\0\0\0\0\0\0\0\x36\0\0\0\x28\0\0\0\x01\0\0\0\x04\0\0\0\x01\0\x20\0\0\0\0\0\0\0\0\0";
        let samples = [
            (bmp.to_vec(), 70),
            (b"RIFF\x28\0\0\0WAVEfmt \x10\0\0\0\x01\0\x01\0\x40\x1f\0\0\x40\x1f\0\0\x01\0\x08\0data\x04\0\0\0".to_vec(), 48),
            (b"\0\0\x01\0\x01\0\x10\x10\0\0\x01\0\x20\0\x28\0\0\0\x16\0\0\0\x28\0\0\0\x10\0\0\0\x20\0\0\0\x01\0\x20\0".to_vec(), 62),
            (b"MThd\0\0\0\x06\0\0\0\x01\0\x60MTrk\0\0\0\x03\xff\x2f\0".to_vec(), 25),
            (png(0, b"IEND\xae\x42\x60\x82"), 45),
            (b"\xff\xd8\xff\xc0\0\x02\xff\xda\0\x02a\xff\xd9".to_vec(), 13),
            (b"GIF89a\x04\0\x04\0\x80\0\0\0\0\0\0\0\0,\0\0\0\0\x04\0\x04\0\0\x02\x01a\0;".to_vec(), 33),
            (b"OggS\0\x02\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\x01\x04".to_vec(), 32),
        ];
        let values = [0, 1, 0x7fff_ffff, 0x8000_0000, u32::MAX].map(u32::to_le_bytes);
        for (mut data, size) in samples {
            data.resize(size, 0);
            let fields: Vec<_> = (0..size - 4)
                .flat_map(|at| values.map(|value| (at, value)))
                .collect();
            for (at, value) in &fields {
                let mut first = data.clone();
                first[*at..at + 4].copy_from_slice(value);
                for (other, value) in fields.iter().filter(|(other, _)| *other >= at + 4) {
                    let mut data = first.clone();
                    data[*other..other + 4].copy_from_slice(value);
                    // A sum that overflows panics here.
                    found(&data, 64);
                }
            }
        }
    }

    #[test]
    fn a_text_that_another_key_gives_proves_nothing() {
        let table = array::from_fn(|value| value as u8);
        let mut used = [false; 256];
        used[usize::from(b'a')] = true;
        // This key reads the file alike until the file has a byte 1.
        let other = |value| if value == 1 { 2 } else { value };
        let tried = &mut Tried::default();
        assert!(is_only_text(
            b"a",
            &used,
            &table,
            [other].into_iter(),
            tried
        ));
        used[1] = true;
        assert!(!is_only_text(
            b"a",
            &used,
            &table,
            [other].into_iter(),
            tried
        ));
        assert!(is_only_text(
            b"a",
            &used,
            &table,
            [|_| 0].into_iter(),
            tried
        ));
    }

    #[test]
    fn only_so_many_keys_of_an_archive_go_past_the_start_of_a_text() {
        let table = array::from_fn(|value| value as u8);
        let mut used = [false; 256];
        used[usize::from(b'a')] = true;
        let passes = |value| value;
        let is_proven = |keys: u64, tried: &mut Tried| {
            let keys = (0..keys).map(|_| passes);
            is_only_text(b"a", &used, &table, keys, tried)
        };
        let mut tried = Tried::default();
        assert!(is_proven(TRIED_KEYS, &mut tried));
        assert!(tried.takes_text());
        assert!(is_proven(0, &mut tried));
        assert!(!is_proven(1, &mut tried));
        assert!(!tried.takes_text());
    }
}
