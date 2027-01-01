//! A chunk of file data, decompressed on demand, since a solid one can hold gigabytes.

use std::cell::Cell;
use std::io::{self, BufRead, BufReader, Read};
use std::rc::Rc;

use chacha20::XChaCha20;
use chacha20::cipher::StreamCipher;
use lzma_rust2::{Lzma2Reader, LzmaReader};

use crate::error::{Error, NOT_ENOUGH_MEMORY, Result, fail};
use crate::layout::Method;
use crate::source::Source;

const CHUNK_ID: &[u8] = b"zlb\x1a";
const BUFFER: usize = 1 << 18;
/// The largest block of LZMA2, compressed.
const LZMA2_BLOCK: usize = 1 << 16;
/// Real chunks do use windows of hundreds of MiB, so a lower limit would break them.
const MAX_DICTIONARY: u64 = 1 << 31;

/// Where a chunk is and how it is stored.
pub struct Place {
    pub pos: u64,
    pub compressed_size: u64,
    pub method: Method,
    /// Bytes that will be read from it, which is all the history its decoder can need.
    pub total: u64,
}

impl Place {
    /// Where the chunk ends in the file.
    pub fn end(&self) -> u64 {
        let start = self.pos.saturating_add(CHUNK_ID.len() as u64);
        start.saturating_add(self.compressed_size)
    }
}

/// The bytes of a chunk as they are in the file, decrypted.
struct Input<'a> {
    source: &'a Source,
    pos: u64,
    end: u64,
    cipher: Option<XChaCha20>,
    /// Made-up bytes still to give after the end.
    padding: usize,
    /// Whether it gave any of them.
    padded: Rc<Cell<bool>>,
}

impl Read for Input<'_> {
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        if self.pos == self.end && self.padding > 0 {
            let size = buffer.len().min(self.padding);
            for part in buffer.get_mut(..size).unwrap_or_default().chunks_mut(8) {
                let made_up = noise(self.padding);
                part.iter_mut()
                    .zip(made_up)
                    .for_each(|(byte, value)| *byte = value);
                self.padding -= part.len();
            }
            self.padded.set(self.padded.get() || size > 0);
            return Ok(size);
        }
        let left = usize::try_from(self.end - self.pos).unwrap_or(usize::MAX);
        let size = buffer.len().min(left);
        let piece = buffer.get_mut(..size).unwrap_or_default();
        let read = self.source.read_at(self.pos, piece)?;
        if let Some(cipher) = &mut self.cipher {
            cipher.apply_keystream(piece);
        }
        self.pos += read as u64;
        Ok(read)
    }
}

/// Bytes that look random. The decoder soon finds an impossible distance in them, while zeros can be a valid stream, in which
/// five bytes of a chunk are enough for 2 MiB of output.
fn noise(place: usize) -> [u8; 8] {
    let value = (place as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    (value ^ value >> 32).to_le_bytes()
}

/// A chunk whose properties were read, before its decoder takes any memory.
pub struct Opened<'a> {
    input: Input<'a>,
    method: Method,
    props: u8,
    dictionary: u32,
}

impl<'a> Opened<'a> {
    pub fn new(source: &'a Source, place: &Place, cipher: Option<XChaCha20>) -> Result<Self> {
        if source.bytes(place.pos, CHUNK_ID.len())? != CHUNK_ID {
            return fail(format!("no chunk at {:#x}", place.pos));
        }
        let mut input = Input {
            source,
            pos: place.pos + CHUNK_ID.len() as u64,
            // The files before the end of a cut chunk are still good, and their hashes prove it.
            end: place.end().min(source.len),
            cipher,
            padding: 0,
            padded: Rc::default(),
        };
        let mut raw = [0; 5];
        let size = match place.method {
            Method::Lzma => 5,
            Method::Lzma2 => 1,
            Method::Stored | Method::Zip | Method::Bzip2 => 0,
        };
        if input
            .read_exact(raw.get_mut(..size).unwrap_or_default())
            .is_err()
        {
            return fail("incomplete LZMA properties in chunk");
        }
        let [props, size @ ..] = raw;
        let declared = match place.method {
            Method::Lzma2 if props < 40 => (2 | u64::from(props & 1)) << (props / 2 + 11),
            Method::Lzma2 if props == 40 => u32::MAX.into(),
            Method::Lzma2 => return fail("bad LZMA2 properties in chunk"),
            _ => u32::from_le_bytes(size).into(),
        };
        // No distance goes past the data to read, so a larger dictionary has no use.
        let limit = place.total.clamp(1 << 16, MAX_DICTIONARY);
        let dictionary = declared.clamp(4096, limit) as u32;
        Ok(Opened {
            input,
            method: place.method,
            props,
            dictionary,
        })
    }

    /// Memory the decoder will take, apart from small tables.
    pub fn memory(&self) -> u64 {
        match self.method {
            Method::Lzma | Method::Lzma2 => self.dictionary.into(),
            Method::Bzip2 => 4 << 20,
            Method::Stored | Method::Zip => 0,
        }
    }

    pub fn start(mut self) -> Result<Decoder<'a>> {
        let (props, dictionary) = (self.props, self.dictionary);
        if let Method::Lzma2 = self.method {
            // The decoder reads each block whole, so without the end of one it would give none of the files in it.
            self.input.padding = LZMA2_BLOCK;
        }
        let padded = self.input.padded.clone();
        let input = BufReader::with_capacity(BUFFER, self.input);
        let reader: Box<dyn Read + 'a> = match self.method {
            Method::Stored => Box::new(input.into_inner()),
            Method::Zip => Box::new(flate2::bufread::ZlibDecoder::new(input)),
            Method::Bzip2 => Box::new(Bzip2Reader::new(input)),
            Method::Lzma => {
                let decoder = LzmaReader::new_with_props(input, u64::MAX, props, dictionary, None);
                Box::new(decoder.map_err(corrupt)?)
            }
            Method::Lzma2 => Box::new(Lzma2Reader::new(input, dictionary, None)),
        };
        Ok(Decoder { reader, padded })
    }
}

/// Decompresses bzip2. The reader of the crate goes on when memory is refused, and the library then takes what comes next
/// for damage.
struct Bzip2Reader<R> {
    input: R,
    data: bzip2::Decompress,
    is_done: bool,
}

impl<R: BufRead> Bzip2Reader<R> {
    fn new(input: R) -> Self {
        Bzip2Reader {
            input,
            data: bzip2::Decompress::new(false),
            is_done: false,
        }
    }
}

impl<R: BufRead> Read for Bzip2Reader<R> {
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        while !self.is_done && !buffer.is_empty() {
            let input = self.input.fill_buf()?;
            let has_ended = input.is_empty();
            let (taken, given) = (self.data.total_in(), self.data.total_out());
            let status = self.data.decompress(input, buffer);
            let taken = (self.data.total_in() - taken) as usize;
            let given = (self.data.total_out() - given) as usize;
            self.input.consume(taken);
            match status.map_err(|error| io::Error::new(io::ErrorKind::InvalidInput, error))? {
                bzip2::Status::MemNeeded => return Err(io::ErrorKind::OutOfMemory.into()),
                bzip2::Status::StreamEnd => self.is_done = true,
                _ if has_ended && given == 0 => return Err(io::ErrorKind::UnexpectedEof.into()),
                _ => {}
            }
            if given > 0 {
                return Ok(given);
            }
        }
        Ok(0)
    }
}

/// The data of a chunk.
pub struct Decoder<'a> {
    reader: Box<dyn Read + 'a>,
    padded: Rc<Cell<bool>>,
}

impl Decoder<'_> {
    /// Whether the decoder asked for more than the chunk has. What it gave since then can be made up, so only a hash tells
    /// whether it is the data.
    pub fn is_past_end(&self) -> bool {
        self.padded.get()
    }

    /// Fills the block, or fails. The decoders write what they have before they fail, and all of it can be there when the
    /// damage only comes after it, which again only a hash tells.
    pub fn read_exact(&mut self, block: &mut [u8]) -> Result<()> {
        let read = self.reader.read_exact(block);
        read.map_err(|error| {
            if self.is_past_end() && error.kind() != io::ErrorKind::OutOfMemory {
                Error::Installer(ENDS_EARLY.to_owned())
            } else {
                corrupt(error)
            }
        })
    }
}

pub const ENDS_EARLY: &str = "a chunk ends before the files it holds";

/// What a decoder says about bad data, or about memory that it didn't get, which says nothing about the data.
fn corrupt(error: io::Error) -> Error {
    if error.kind() == io::ErrorKind::OutOfMemory {
        return Error::Other(NOT_ENOUGH_MEMORY.to_owned());
    }
    Error::Installer(if error.kind() == io::ErrorKind::UnexpectedEof {
        ENDS_EARLY.to_owned()
    } else {
        format!("can't decompress a chunk: {error}")
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::with_file;

    /// 64 KiB of zeros as raw LZMA with lc 3, lp 0 and pb 2, without the end marker and what goes with it.
    #[rustfmt::skip]
    const ZEROS: &[u8] = &[
        0x00, 0x00, 0x6F, 0xFD, 0xFF, 0xFF, 0xA3, 0xB7, 0xFF, 0x47, 0x3E, 0x48, 0x15, 0x72, 0x39, 0x61, 0x51, 0xB8,
        0x92, 0x28, 0xE6, 0xA3, 0x86, 0x07, 0xF9, 0xEE, 0xE4, 0x1E, 0x82, 0xD3, 0x2F, 0xC5, 0x3A, 0x3C, 0x01, 0x4B,
        0xB1, 0x7E, 0xC9, 0x8A, 0x8A, 0x4D, 0x2F, 0xA3, 0x0D, 0xD9, 0x7F, 0xA6, 0xE3, 0x8C, 0x23, 0x11, 0x53, 0xE0,
        0x59, 0x18, 0xC5, 0x75, 0x8A, 0xE2, 0x77, 0xF8, 0xB6, 0x94, 0x7F, 0x0C, 0x6A, 0xC0, 0xDE, 0x74, 0x49, 0x64,
        0x5C, 0xA3, 0xCD, 0xE7,
    ];

    fn message(result: Result<()>) -> String {
        match result {
            Err(Error::Installer(message)) => message,
            other => panic!("{other:?}"),
        }
    }

    fn opened<T>(
        data: &[u8],
        method: Method,
        total: u64,
        test: impl FnOnce(Result<Opened>) -> T,
    ) -> T {
        let place = Place {
            pos: 0,
            compressed_size: data.len() as u64,
            method,
            total,
        };
        with_file(&[CHUNK_ID, data].concat(), |source| {
            test(Opened::new(source, &place, None))
        })
    }

    #[test]
    fn the_dictionary_stays_under_the_limit_and_the_data() {
        let dictionary = |data: &[u8], method, total| {
            opened(data, method, total, |opened| opened.unwrap().dictionary)
        };
        for (declared, total, expected) in [
            (u32::MAX, 1 << 40, 1 << 31),
            (u32::MAX, 1 << 20, 1 << 20),
            (1 << 23, 1 << 40, 1 << 23),
            (0, 1 << 40, 4096),
        ] {
            let props = [&[0x5D], &declared.to_le_bytes()[..]].concat();
            assert_eq!(dictionary(&props, Method::Lzma, total), expected);
        }
        assert_eq!(dictionary(&[40], Method::Lzma2, 1 << 40), 1 << 31);
        assert_eq!(dictionary(&[24], Method::Lzma2, 1 << 40), 1 << 24);
        assert_eq!(dictionary(&[1], Method::Lzma2, 1 << 40), 3 << 11);
    }

    #[test]
    fn lzma2_properties_that_setup_refuses_are_an_error() {
        for props in [41, 255] {
            opened(&[props, 0], Method::Lzma2, 1 << 16, |opened| {
                assert!(matches!(opened, Err(Error::Installer(_))));
            });
        }
    }

    #[test]
    fn a_cut_chunk_is_read_to_the_end_of_the_file() {
        for (compressed_size, start, expected) in [
            (2, &b"zlb\x1a"[..], Ok(&b"ab"[..])),
            (3, b"zlb\x1a", Ok(b"abc")),
            (4, b"zlb\x1a", Ok(b"abc")),
            (u64::MAX, b"zlb\x1a", Ok(b"abc")),
            (3, b"zlb\x1b", Err("no chunk at 0x0")),
        ] {
            let place = Place {
                pos: 0,
                compressed_size,
                method: Method::Stored,
                total: 3,
            };
            with_file(&[start, b"abc"].concat(), |source| {
                let mut data = Vec::new();
                let read = match Opened::new(source, &place, None) {
                    Ok(opened) => {
                        let mut chunk = opened.start().unwrap();
                        chunk.reader.read_to_end(&mut data).unwrap();
                        Ok(&data[..])
                    }
                    Err(Error::Installer(message)) if message == "no chunk at 0x0" => {
                        Err("no chunk at 0x0")
                    }
                    Err(error) => panic!("{error:?}"),
                };
                assert_eq!(read, expected);
            });
        }
    }

    #[test]
    fn everything_before_the_damage_is_read() {
        let data = [&[0x5D, 0, 0, 1, 0], ZEROS, &[0xFF; 64]].concat();
        opened(&data, Method::Lzma, 1 << 16, |opened| {
            let mut chunk = opened.unwrap().start().unwrap();
            let mut plain = vec![1; 1 << 16];
            // The decoder already holds the damaged bytes when these come out.
            for piece in plain.chunks_mut(1000) {
                chunk.read_exact(piece).unwrap();
            }
            assert_eq!(plain, vec![0; 1 << 16]);
            let error = message(chunk.read_exact(&mut [0; 4096]));
            assert!(error.starts_with("can't decompress a chunk: "), "{error}");
        });
    }

    #[test]
    fn little_is_made_up_after_the_end() {
        // A block that announces 2 MiB from 64 KiB, with only its first bytes. More zeros would be a valid rest.
        let head = [24, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x5D];
        for size in 5..80 {
            let data = [&head[..], &vec![0; size]].concat();
            opened(&data, Method::Lzma2, 1 << 21, |opened| {
                let mut chunk = opened.unwrap().start().unwrap();
                let mut given = 0;
                while chunk.read_exact(&mut [0; 1 << 12]).is_ok() {
                    given += 1 << 12;
                }
                assert!(chunk.is_past_end());
                assert!(given <= 1 << 14, "{given} bytes from {size}");
            });
        }
    }

    #[test]
    fn bzip2_ends_where_its_stream_does() {
        let mut stream = Vec::new();
        bzip2::read::BzEncoder::new(&b"some text"[..], bzip2::Compression::best())
            .read_to_end(&mut stream)
            .unwrap();
        let read = |data: &[u8]| {
            let mut plain = Vec::new();
            let result = Bzip2Reader::new(data).read_to_end(&mut plain);
            (plain, result.map_err(|error| error.kind()))
        };
        assert_eq!(read(&stream), (b"some text".to_vec(), Ok(9)));
        // What comes after the end is not for the decoder.
        let more = [&stream[..], b"more"].concat();
        assert_eq!(read(&more), (b"some text".to_vec(), Ok(9)));
        // Without the end, the data could go on.
        let (_, result) = read(&stream[..stream.len() - 1]);
        assert_eq!(result, Err(io::ErrorKind::UnexpectedEof));
    }

    #[test]
    fn a_short_chunk_is_reported() {
        let zip = [0x78, 0x9C, 0x01, 5, 0, 0xFA, 0xFF, b'a'];
        let lzma = [&[0x5D, 0, 0, 1, 0], &ZEROS[..40]].concat();
        let lzma2 = [24, 1, 0, 4, b'a'];
        let bzip2 = b"BZh91AY&SY";
        for (data, method) in [
            (&b"abc"[..], Method::Stored),
            (&zip, Method::Zip),
            (bzip2, Method::Bzip2),
            (&lzma, Method::Lzma),
            (&lzma2, Method::Lzma2),
        ] {
            opened(data, method, 1 << 16, |opened| {
                let mut chunk = opened.unwrap().start().unwrap();
                let error = message(chunk.read_exact(&mut vec![0; 1 << 16]));
                assert_eq!(error, ENDS_EARLY, "{method:?}");
            });
        }
    }
}
