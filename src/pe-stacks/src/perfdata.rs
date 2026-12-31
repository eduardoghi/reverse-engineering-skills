//! The `perf.data` file, read record by record. The layout is the one of `tools/perf/Documentation/perf.data-file-format.txt`
//! and `perf_event.h` of the kernel.

use std::collections::HashMap;
use std::fs::File;
use std::io::{self, BufReader, ErrorKind, Read, Seek, SeekFrom};

use crate::bytes::{u16_at, u32_at, u64_at};
use crate::zst::Zstd;

const RECORD_LOST: u32 = 2;
const RECORD_SAMPLE: u32 = 9;
const RECORD_LOST_SAMPLES: u32 = 13;
/// The records from here on are of perf, and the ones before are of the kernel.
const RECORD_ATTR: u32 = 64;
const RECORD_TRACING_DATA: u32 = 66;
const RECORD_AUXTRACE: u32 = 71;
const RECORD_COMPRESSED: u32 = 81;
const RECORD_COMPRESSED2: u32 = 83;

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
    file: BufReader<File>,
    events: Events,
    start: u64,
    end: u64,
    format: Format,
}

#[derive(Clone, Copy, PartialEq)]
enum Format {
    /// Perf wrote the length of the data, which it does when it ends.
    Finished,
    Unfinished,
    /// Nothing says where the data ends.
    Pipe,
}

pub struct Summary {
    /// Sample records, with a copy of the user stack or not.
    pub samples: u64,
    /// Samples lost while recording.
    pub lost: u64,
    /// Whether the data goes to its end, as far as the recording tells.
    pub finished: bool,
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
                return Ok(Recording {
                    events: Events::of_pipe(&mut file, length)?,
                    file,
                    start: PIPE_HEADER,
                    end: length,
                    format: Format::Pipe,
                });
            }
            HEADER.. => {}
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
        Ok(Recording {
            file,
            events,
            start,
            end,
            format,
        })
    }

    /// Calls `sink` with every sample that has a copy of the stack, in the order of the file. A recording that stops before its
    /// end is read up to the last record that is whole, unless perf wrote where the end is.
    pub fn samples(
        mut self,
        sink: impl FnMut(Sample) -> Result<(), String>,
    ) -> Result<Summary, String> {
        self.file
            .seek(SeekFrom::Start(self.start))
            .map_err(failed)?;
        let mut data = self.file.take(self.end - self.start);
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
        while data.limit() > 0 {
            let kind = match next_record(&mut data, &mut body) {
                Ok(kind) => kind,
                Err(error) if error.kind() == ErrorKind::UnexpectedEof => {
                    whole = false;
                    break;
                }
                Err(error) => return Err(failed(error)),
            };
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
        Ok(Summary {
            samples: records.samples,
            // The two count the same losses in different ways, so they aren't added.
            lost: records.lost_records.max(records.lost_samples),
            finished: whole && self.format != Format::Unfinished,
        })
    }
}

/// Reads a record into `body` and returns its type. The data that can follow the trace of a processor is passed over.
fn next_record(data: &mut impl Read, body: &mut Vec<u8>) -> io::Result<u32> {
    let mut head = [0; 8];
    data.read_exact(&mut head)?;
    let [a, b, c, d, _, _, low, high] = head;
    let size = usize::from(u16::from_le_bytes([low, high]));
    body.resize(size.checked_sub(8).ok_or(ErrorKind::InvalidData)?, 0);
    data.read_exact(body)?;
    let kind = u32::from_le_bytes([a, b, c, d]);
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
    fn of_pipe(file: &mut BufReader<File>, length: u64) -> Result<Events, String> {
        file.seek(SeekFrom::Start(PIPE_HEADER)).map_err(failed)?;
        let mut data = file.take(length.min(PIPE_HEADER + MAX_IDS_BYTES) - PIPE_HEADER);
        let (mut events, mut body) = (Vec::new(), Vec::new());
        while data.limit() > 0 {
            let kind = next_record(&mut data, &mut body).map_err(failed)?;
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
            let ids = ids.as_chunks().0.iter();
            by_id.extend(ids.map(|&id| (u64::from_le_bytes(id), event)));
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
            if size < 8 {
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

fn read_at(file: &mut BufReader<File>, at: u64, length: u64) -> Result<Vec<u8>, String> {
    file.seek(SeekFrom::Start(at)).map_err(failed)?;
    // Every caller keeps the length within 8 MiB.
    let mut out = vec![0; length as usize];
    file.read_exact(&mut out).map_err(failed)?;
    Ok(out)
}
