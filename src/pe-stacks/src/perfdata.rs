//! The `perf.data` file, read record by record. The layout is the one of `tools/perf/Documentation/perf.data-file-format.txt`
//! and `perf_event.h` of the kernel.

use std::collections::HashMap;
use std::fs::File;
use std::io::{self, BufRead, BufReader, Cursor, ErrorKind, Read, Seek, SeekFrom, Take};

use crate::bytes::{u16_at, u32_at, u64_at};
use crate::zst::Zstd;

const RECORD_LOST: u32 = 2;
const RECORD_SAMPLE: u32 = 9;
const RECORD_LOST_SAMPLES: u32 = 13;
/// The records from here on are of perf, and the ones before are of the kernel.
const RECORD_ATTR: u32 = 64;
const RECORD_TRACING_DATA: u32 = 66;
const RECORD_AUXTRACE: u32 = 71;
/// The size of the recording of a pipe is unknown, so no limit is reached before its end.
const NO_END: u64 = u64::MAX;
const RECORD_COMPRESSED: u32 = 81;
const RECORD_COMPRESSED2: u32 = 83;
/// The kernel and perf number the types of their records in order, from 1 and from `RECORD_ATTR`, and no version comes near
/// these two.
const KERNEL_END: u32 = 32;
const RECORD_END: u32 = 128;

const HEADER: u64 = 104;
/// The header of a recording that perf wrote to a pipe. The events are records of their own.
const PIPE_HEADER: u64 = 16;
const FEATURE_DIR_FORMAT: u64 = 1 << 24;

const IP: u64 = 1 << 0;
const TID: u64 = 1 << 1;
const TIME: u64 = 1 << 2;
const ADDR: u64 = 1 << 3;
const READ: u64 = 1 << 4;
const CALLCHAIN: u64 = 1 << 5;
const ID: u64 = 1 << 6;
const CPU: u64 = 1 << 7;
const PERIOD: u64 = 1 << 8;
const STREAM_ID: u64 = 1 << 9;
const RAW: u64 = 1 << 10;
const BRANCH_STACK: u64 = 1 << 11;
const REGS_USER: u64 = 1 << 12;
const STACK_USER: u64 = 1 << 13;
const IDENTIFIER: u64 = 1 << 16;
/// The first bit that `perf_event.h` doesn't define.
const SAMPLE_MAX: u64 = 1 << 25;

const FORMAT_TIME_ENABLED: u64 = 1 << 0;
const FORMAT_TIME_RUNNING: u64 = 1 << 1;
const FORMAT_ID: u64 = 1 << 2;
const FORMAT_GROUP: u64 = 1 << 3;
const FORMAT_LOST: u64 = 1 << 4;
const BRANCH_HW_INDEX: u64 = 1 << 17;
const BRANCH_COUNTERS: u64 = 1 << 19;

const MAX_EVENTS_BYTES: u64 = 1 << 20;
const MAX_IDS_BYTES: u64 = 1 << 23;

pub const DAMAGED: &str = "damaged or incomplete recording";
pub const MANY_FILES: &str =
    "perf record --threads writes many files, which aren't read. Record without it";

pub struct Sample<'a> {
    /// The process, when the recording says it and the process still had a number.
    pub process: Option<u32>,
    /// Nanoseconds of the clock of perf, zero when the recording has no time.
    pub time: u64,
    pub ip: u64,
    /// The copy of the user stack, from the stack pointer up.
    pub stack: &'a [u8],
}

/// How the samples of an event are laid out.
#[derive(Clone, Copy, PartialEq)]
struct Event {
    sample_type: u64,
    read_format: u64,
    branch_type: u64,
    regs_bytes: u64,
}

/// What is left of the body of a record.
struct Fields<'a>(&'a [u8]);

impl<'a> Fields<'a> {
    fn bytes(&mut self, length: u64) -> Option<&'a [u8]> {
        let (head, rest) = self.0.split_at_checked(usize::try_from(length).ok()?)?;
        self.0 = rest;
        Some(head)
    }

    /// Passes over a number of entries of `each` bytes.
    fn skip(&mut self, entries: u64, each: u64) -> Option<()> {
        self.bytes(entries.checked_mul(each)?).map(|_| ())
    }

    fn u64(&mut self) -> Option<u64> {
        u64_at(self.bytes(8)?, 0)
    }
}

impl Event {
    /// Reads what perf calls an attribute.
    fn new(raw: &[u8]) -> Result<Event, String> {
        let field = |at| u64_at(raw, at).ok_or(DAMAGED);
        let event = Event {
            sample_type: field(24)?,
            read_format: field(32)?,
            branch_type: field(72)?,
            regs_bytes: 8 * u64::from(field(80)?.count_ones()),
        };
        if event.sample_type >= SAMPLE_MAX {
            return Err("its samples have fields that this version doesn't know".to_string());
        }
        Ok(event)
    }

    fn sample<'a>(&self, body: &'a [u8]) -> Option<Sample<'a>> {
        let has = |bit| self.sample_type & bit != 0;
        let mut fields = Fields(body);
        fields.skip(has(IDENTIFIER).into(), 8)?;
        let ip = if has(IP) { fields.u64()? } else { 0 };
        let process = if has(TID) {
            u32_at(fields.bytes(8)?, 0).filter(|&pid| pid != u32::MAX)
        } else {
            None
        };
        let time = if has(TIME) { fields.u64()? } else { 0 };
        for bit in [ADDR, ID, STREAM_ID, CPU, PERIOD] {
            fields.skip(has(bit).into(), 8)?;
        }
        if has(READ) {
            let words = |bits: u64| u64::from((self.read_format & bits).count_ones());
            let group = self.read_format & FORMAT_GROUP != 0;
            let members = if group { fields.u64()? } else { 1 };
            fields.skip(words(FORMAT_TIME_ENABLED | FORMAT_TIME_RUNNING), 8)?;
            fields.skip(members, 8 * (1 + words(FORMAT_ID | FORMAT_LOST)))?;
        }
        if has(CALLCHAIN) {
            let entries = fields.u64()?;
            fields.skip(entries, 8)?;
        }
        if has(RAW) {
            let size = u32_at(fields.bytes(4)?, 0)?;
            fields.skip(size.into(), 1)?;
        }
        if has(BRANCH_STACK) {
            let entries = fields.u64()?;
            fields.skip((self.branch_type & BRANCH_HW_INDEX != 0).into(), 8)?;
            let counters = self.branch_type & BRANCH_COUNTERS != 0;
            fields.skip(entries, if counters { 32 } else { 24 })?;
        }
        if has(REGS_USER) && fields.u64()? != 0 {
            fields.skip(self.regs_bytes, 1)?;
        }
        let size = fields.u64()?;
        let copy = fields.bytes(size)?;
        let used = if size > 0 { fields.u64()? } else { 0 };
        let stack = copy.get(..usize::try_from(used).ok()?)?;
        Some(Sample {
            process,
            time,
            ip,
            stack,
        })
    }
}

pub struct Recording {
    /// The records, from the first one, limited to where perf says that they end.
    data: Take<Box<dyn BufRead>>,
    events: Events,
    format: Format,
    /// Whether the file ends before something that follows the data.
    cut_file: bool,
}

#[derive(Clone, Copy, PartialEq)]
enum Format {
    /// Perf wrote the length of the data, which it does when it ends.
    Finished,
    Unfinished,
    /// Nothing says where the data ends.
    Pipe,
}

#[derive(Clone, Copy, PartialEq)]
pub enum Incomplete {
    /// Perf didn't write the length of the data, or a record goes past the end.
    Unfinished,
    /// The input of a pipe ends in a sample.
    EndsInSample,
    /// The data is whole, and the file ends before something that follows it.
    CutFile,
}

impl Incomplete {
    pub fn line(self) -> &'static str {
        match self {
            Self::Unfinished => {
                "perf didn't finish this recording, so samples after its end are missing"
            }
            Self::EndsInSample => {
                "the input ends in a sample, which an ordinary perf record doesn't do when it ends, so it may be cut. Recording to a file with -o settles it"
            }
            Self::CutFile => {
                "the file is cut, since it ends before all that its header declares, though its data is whole"
            }
        }
    }
}

pub struct Summary {
    /// Sample records, with a copy of the user stack or not.
    pub samples: u64,
    /// Samples lost while recording.
    pub lost: u64,
    /// What the recording lacks or may lack, if anything.
    pub incomplete: Option<Incomplete>,
    /// Whether it is in the format of a pipe, where nothing says how far the data goes.
    pub piped: bool,
}

impl Recording {
    /// Reads the file header and the events, and leaves the samples to `samples`.
    pub fn open(file: File) -> Result<Recording, String> {
        let length = file.metadata().map_err(failed)?.len();
        if length == 0 {
            return Err("empty recording".to_string());
        }
        let mut file = BufReader::with_capacity(1 << 18, file);
        let header = read_at(&mut file, 0, length.min(HEADER))?;
        if !header.starts_with(b"PERFILE2") {
            return Err("not a perf.data file of this byte order".to_string());
        }
        let field = |at| u64_at(&header, at).ok_or(DAMAGED);
        match field(8)? {
            PIPE_HEADER => {
                file.seek(SeekFrom::Start(PIPE_HEADER)).map_err(failed)?;
                return Recording::piped(Box::new(file.take(length - PIPE_HEADER)));
            }
            HEADER => {}
            _ => return Err(DAMAGED.to_string()),
        }
        if field(72)? & FEATURE_DIR_FORMAT != 0 {
            return Err(MANY_FILES.to_string());
        }
        let events = Events::read(&mut file, field(16)?, field(24)?, field(32)?)?;
        let (start, size) = (field(40)?, field(48)?);
        let (format, end) = match size {
            0 => (Format::Unfinished, Some(length)),
            _ => (Format::Finished, start.checked_add(size)),
        };
        let end = end
            .filter(|&end| start <= end && end <= length)
            .ok_or(DAMAGED)?;
        // Perf writes the header of a finished recording after all that it declares, and one that lacks any of it was cut.
        let cut_file =
            format == Format::Finished && !sections_fit(&mut file, &header, end, length)?;
        file.seek(SeekFrom::Start(start)).map_err(failed)?;
        let data: Box<dyn BufRead> = Box::new(file);
        Ok(Recording {
            data: data.take(end - start),
            events,
            format,
            cut_file,
        })
    }

    /// The recording that comes through a stream, which can only be read once. perf writes that format to a pipe.
    pub fn stream(mut input: impl BufRead + 'static) -> Result<Recording, String> {
        let mut header = Vec::new();
        (&mut input)
            .take(PIPE_HEADER)
            .read_to_end(&mut header)
            .map_err(failed)?;
        if header.is_empty() {
            return Err("empty recording".to_string());
        }
        if !header.starts_with(b"PERFILE2") {
            return Err("not a perf.data file of this byte order".to_string());
        }
        match u64_at(&header, 8).ok_or(DAMAGED)? {
            PIPE_HEADER => Recording::piped(Box::new(input)),
            HEADER.. => Err("standard input takes only what perf writes to a pipe, with -o -. Give the path of this file".to_string()),
            _ => Err(DAMAGED.to_string()),
        }
    }

    /// The recording of a pipe, from after its header. The events are read ahead, and what that takes is kept to be read again.
    fn piped(mut input: Box<dyn BufRead>) -> Result<Recording, String> {
        let mut head = Kept {
            input: (&mut input).take(MAX_IDS_BYTES - PIPE_HEADER),
            bytes: Vec::new(),
        };
        let events = Events::of_pipe(&mut head)?;
        let data: Box<dyn BufRead> = Box::new(Cursor::new(head.bytes).chain(input));
        Ok(Recording {
            data: data.take(NO_END),
            events,
            format: Format::Pipe,
            cut_file: false,
        })
    }

    /// Calls `sink` with every sample that has a copy of the stack, in the order of the file. A recording that stops before its
    /// end is read up to the last record that is whole, unless perf wrote where the end is.
    pub fn samples(
        self,
        sink: impl FnMut(Sample) -> Result<(), String>,
    ) -> Result<Summary, String> {
        let mut data = self.data;
        let mut records = Records {
            events: self.events,
            sink,
            samples: 0,
            lost_records: 0,
            lost_samples: 0,
        };
        let mut whole = true;
        let mut zstd = Zstd::default();
        let mut body = Vec::new();
        let mut last = 0;
        let piped = self.format == Format::Pipe;
        while data.limit() > 0 && !(piped && data.fill_buf().map_err(failed)?.is_empty()) {
            let kind = match next_record(&mut data, &mut body) {
                Ok(kind) => kind,
                Err(error) if error.kind() == ErrorKind::UnexpectedEof => {
                    whole = false;
                    break;
                }
                Err(error) => return Err(failed(error)),
            };
            last = kind;
            let chunk = match kind {
                RECORD_COMPRESSED => body.as_slice(),
                RECORD_COMPRESSED2 => {
                    let mut fields = Fields(&body);
                    fields
                        .u64()
                        .and_then(|size| fields.bytes(size))
                        .ok_or(DAMAGED)?
                }
                _ => {
                    records.take(kind, &body)?;
                    continue;
                }
            };
            zstd.feed(chunk, &mut |out| records.take_whole(out))?;
        }
        whole &= zstd.finish(&mut |out| records.take_whole(out))?;
        if !whole && self.format == Format::Finished {
            return Err(DAMAGED.to_string());
        }
        // perf marks the end of each pass over its buffers, so what it writes to a pipe doesn't end in samples.
        let cut = piped && [RECORD_SAMPLE, RECORD_COMPRESSED, RECORD_COMPRESSED2].contains(&last);
        Ok(Summary {
            samples: records.samples,
            // The two count the same losses in different ways, so they aren't added.
            lost: records.lost_records.max(records.lost_samples),
            incomplete: if !whole || self.format == Format::Unfinished {
                Some(Incomplete::Unfinished)
            } else if cut {
                Some(Incomplete::EndsInSample)
            } else if self.cut_file {
                Some(Incomplete::CutFile)
            } else {
                None
            },
            piped,
        })
    }
}

/// Reads a record into `body` and returns its type. The data that can follow the trace of a processor is passed over.
fn next_record(data: &mut impl Read, body: &mut Vec<u8>) -> io::Result<u32> {
    let mut head = [0; 8];
    data.read_exact(&mut head)?;
    let [a, b, c, d, _, _, low, high] = head;
    let size = usize::from(u16::from_le_bytes([low, high]));
    let kind = u32::from_le_bytes([a, b, c, d]);
    if !can_be_a_record(kind, size) {
        return Err(ErrorKind::InvalidData.into());
    }
    body.resize(size - 8, 0);
    data.read_exact(body)?;
    let after = match kind {
        RECORD_AUXTRACE => u64_at(body, 0),
        RECORD_TRACING_DATA => u32_at(body, 0).map(|size| u64::from(size).next_multiple_of(8)),
        _ => Some(0),
    };
    let after = after.ok_or(ErrorKind::InvalidData)?;
    if io::copy(&mut data.take(after), &mut io::sink())? != after {
        return Err(ErrorKind::UnexpectedEof.into());
    }
    Ok(kind)
}

/// Keeps a copy of what is read from `input`.
struct Kept<R> {
    input: R,
    bytes: Vec<u8>,
}

impl<R: Read> Read for Kept<R> {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        let read = self.input.read(out)?;
        self.bytes.extend(out.iter().take(read));
        Ok(read)
    }
}

/// Whether perf or the kernel can write a record of this type and size. Types of later versions are passed over, but no record
/// has these, and one of them means that bytes were damaged, which can hide samples.
fn can_be_a_record(kind: u32, size: usize) -> bool {
    size >= 8 && ((1..KERNEL_END).contains(&kind) || (RECORD_ATTR..RECORD_END).contains(&kind))
}

/// The events of the recording.
struct Events {
    first: Event,
    /// Empty when every event has samples of the same layout.
    by_id: HashMap<u64, Event>,
}

impl Events {
    fn read(file: &mut BufReader<File>, entry: u64, at: u64, size: u64) -> Result<Events, String> {
        if entry < 112 || !size.is_multiple_of(entry) || size > MAX_EVENTS_BYTES {
            return Err(DAMAGED.to_string());
        }
        let mut events = Vec::new();
        let mut left = MAX_IDS_BYTES;
        for raw in read_at(file, at, size)?.chunks_exact(entry as usize) {
            let field = |at| u64_at(raw, at).ok_or(DAMAGED);
            // Where the identifiers of the event are, and their size.
            let (at, size) = (field(raw.len() - 16)?, field(raw.len() - 8)?);
            left = left.checked_sub(size).ok_or(DAMAGED)?;
            events.push((Event::new(raw)?, read_at(file, at, size)?));
        }
        Events::new(events)
    }

    /// The events of a recording that perf wrote to a pipe, which come before the records of the kernel.
    fn of_pipe(data: &mut Kept<impl Read>) -> Result<Events, String> {
        let (mut events, mut body) = (Vec::new(), Vec::new());
        loop {
            let before = data.bytes.len();
            let kind = match next_record(data, &mut body) {
                // The data can end right after the events.
                Err(error)
                    if error.kind() == ErrorKind::UnexpectedEof && data.bytes.len() == before =>
                {
                    break;
                }
                kind => kind.map_err(failed)?,
            };
            if kind == RECORD_ATTR {
                let size = u32_at(&body, 4).ok_or(DAMAGED)?.max(64) as usize;
                let ids = body.get(size..).ok_or(DAMAGED)?.to_vec();
                events.push((Event::new(&body)?, ids));
            } else if kind < RECORD_ATTR || kind == RECORD_COMPRESSED || kind == RECORD_COMPRESSED2
            {
                break;
            }
        }
        Events::new(events)
    }

    fn new(events: Vec<(Event, Vec<u8>)>) -> Result<Events, String> {
        let &(first, _) = events.first().ok_or(DAMAGED)?;
        let mut by_id = HashMap::new();
        if events.iter().all(|e| e.0 == first) {
            return Ok(Events { first, by_id });
        }
        // An event without identifiers would leave its samples to the layout of another.
        let nameless =
            |(event, ids): &(Event, Vec<u8>)| event.sample_type & IDENTIFIER == 0 || ids.len() < 8;
        if events.iter().any(nameless) {
            return Err(
                "its events have different samples and nothing tells them apart".to_string(),
            );
        }
        for (event, ids) in events {
            for &id in ids.as_chunks().0 {
                // perf gives every identifier to one event. A damaged one that is also another's would give the samples of that
                // event the layout of this one, which can pass over them without a message.
                let other = by_id.insert(u64::from_le_bytes(id), event);
                if other.is_some_and(|other| other != event) {
                    return Err(DAMAGED.to_string());
                }
            }
        }
        Ok(Events { first, by_id })
    }

    fn of(&self, body: &[u8]) -> Option<&Event> {
        if self.by_id.is_empty() {
            return Some(&self.first);
        }
        self.by_id.get(&u64_at(body, 0)?)
    }
}

/// What the records of a recording add up to.
struct Records<F> {
    events: Events,
    sink: F,
    samples: u64,
    /// What the kernel says it dropped, and what perf says when it ends.
    lost_records: u64,
    lost_samples: u64,
}

impl<F: FnMut(Sample) -> Result<(), String>> Records<F> {
    fn take(&mut self, kind: u32, body: &[u8]) -> Result<(), String> {
        let field = |at| u64_at(body, at).ok_or(DAMAGED);
        match kind {
            RECORD_LOST => self.lost_records = self.lost_records.saturating_add(field(8)?),
            RECORD_LOST_SAMPLES => self.lost_samples = self.lost_samples.saturating_add(field(0)?),
            RECORD_SAMPLE => {
                let event = self.events.of(body).ok_or(DAMAGED)?;
                self.samples += 1;
                if event.sample_type & STACK_USER != 0 {
                    (self.sink)(event.sample(body).ok_or(DAMAGED)?)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// Takes the whole records at the start of decompressed bytes and leaves the rest.
    fn take_whole(&mut self, data: &mut Vec<u8>) -> Result<(), String> {
        let mut used = 0;
        while let Some(rest) = data.get(used..)
            && let (Some(kind), Some(size)) = (u32_at(rest, 0), u16_at(rest, 6))
        {
            let size = usize::from(size);
            if !can_be_a_record(kind, size) {
                return Err(DAMAGED.to_string());
            }
            let Some(body) = rest.get(8..size) else { break };
            self.take(kind, body)?;
            used += size;
        }
        data.drain(..used);
        Ok(())
    }
}

fn failed(error: io::Error) -> String {
    match error.kind() {
        // No file has an offset of 2^63 or more, so the system refuses it.
        ErrorKind::UnexpectedEof | ErrorKind::InvalidData | ErrorKind::InvalidInput => {
            DAMAGED.to_string()
        }
        _ => error.to_string(),
    }
}

/// Whether the file holds what the header declares besides the events and the data. A table follows the data, with the
/// place and size of a section for each feature that the header flags.
fn sections_fit(
    file: &mut BufReader<File>,
    header: &[u8],
    end: u64,
    length: u64,
) -> Result<bool, String> {
    let field = |at| u64_at(header, at).ok_or(DAMAGED);
    let fits = |at: u64, size: u64| at.checked_add(size).is_some_and(|end| end <= length);
    let features = u64::from(
        field(72)?.count_ones()
            + field(80)?.count_ones()
            + field(88)?.count_ones()
            + field(96)?.count_ones(),
    );
    // The types of the events, which perf no longer writes.
    if !fits(field(56)?, field(64)?) || !fits(end, 16 * features) {
        return Ok(false);
    }
    let table = read_at(file, end, 16 * features)?;
    let (sections, _) = table.as_chunks::<16>();
    Ok(sections.iter().all(|section| {
        matches!((u64_at(section, 0), u64_at(section, 8)), (Some(at), Some(size)) if fits(at, size))
    }))
}

fn read_at(file: &mut BufReader<File>, at: u64, length: u64) -> Result<Vec<u8>, String> {
    file.seek(SeekFrom::Start(at)).map_err(failed)?;
    // Every caller keeps the length within 8 MiB.
    let mut out = vec![0; length as usize];
    file.read_exact(&mut out).map_err(failed)?;
    Ok(out)
}
