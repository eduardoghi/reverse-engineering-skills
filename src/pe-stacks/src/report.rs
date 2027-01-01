//! The frames of each sample, and the counts that the report shows.
//!
//! Samples are counted as they come from the file, so memory doesn't grow with the recording.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::io::{self, Write};
use std::rc::Rc;

use crate::cli::Args;
use crate::common::escape_os;
use crate::pe::Image;
use crate::perfdata::Sample;

const MAX_FRAMES: usize = 1 << 20;
const MAX_FRAME_BYTES: usize = 1 << 27;
const MAX_PATHS: usize = 1 << 20;
const MAX_PATH_FRAMES: usize = 1 << 24;
const MAX_SECONDS: usize = 1 << 20;
const MAX_KNOWN: usize = 1 << 20;
const MAX_PROCESSES: usize = 1 << 20;

pub const UNFINISHED: &str =
    "perf didn't finish this recording, so samples after its end are missing";

const NAMES: &[u8] = b"

names are the export at or before each address, and name+... is code past its start, which can
be another function without an export

running code, from the instruction pointer:
";
const PATHS: &[u8] = b"
innermost frames, deepest first (ip is where the sample ran, the rest are candidates):
";

/// How many samples have something, and the first of them by time, by place in the file and then by depth in the stack. Ties
/// are listed in that order.
#[derive(Clone, Copy)]
struct Count {
    samples: u64,
    first: (u64, u64, usize),
}

impl Count {
    fn add(&mut self, other: Count) {
        self.samples += other.samples;
        self.first = self.first.min(other.first);
    }
}

fn count(counts: &mut HashMap<u32, Count>, key: u32, one: Count) {
    counts.entry(key).and_modify(|c| c.add(one)).or_insert(one);
}

/// The `top` entries with more samples.
fn most_common<K>(entries: impl Iterator<Item = (K, Count)>, top: usize) -> Vec<(K, u64)> {
    let mut all: Vec<(K, Count)> = entries.collect();
    all.sort_by_key(|(_, count)| (u64::MAX - count.samples, count.first));
    all.truncate(top);
    all.into_iter().map(|(key, c)| (key, c.samples)).collect()
}

/// Texts by number, each kept once.
#[derive(Default)]
struct Texts {
    texts: Vec<Rc<str>>,
    numbers: HashMap<Rc<str>, u32>,
}

impl Texts {
    fn number(&mut self, text: &str) -> u32 {
        if let Some(&number) = self.numbers.get(text) {
            return number;
        }
        let (text, number) = (Rc::<str>::from(text), self.texts.len() as u32);
        self.texts.push(text.clone());
        self.numbers.insert(text, number);
        number
    }

    fn text(&self, number: u32) -> &str {
        self.texts.get(number as usize).map_or("", |text| text)
    }
}

/// The number of a frame times two, plus one when it is where the instruction pointer was.
type Frame = u32;

pub struct Report<'a> {
    images: &'a [Image],
    args: &'a Args,
    /// The start of the frames of the image that was asked for, which is its name and `!`.
    module: Option<String>,
    /// Code addresses with the image of each range, sorted.
    code: Vec<(u64, u64, usize)>,
    /// The 64 KB pages that hold code, which leave out most words of a stack with one look.
    pages: Box<[bool; 1 << 16]>,
    /// The frame of each address already looked at, `None` when it isn't one. The key is the address times two, plus one when it
    /// is an instruction pointer.
    known: HashMap<u64, Option<Frame>>,
    frames: Texts,
    frame_bytes: usize,
    /// What the summaries count, by number of frame. Only the address of a frame is certain, and its name is the export at or
    /// before it, so code past the start of an export counts as `export+...` and not as the export itself.
    area_of: Vec<u32>,
    areas: Texts,
    running: HashMap<u32, Count>,
    candidates: HashMap<u32, Count>,
    paths: HashMap<Vec<Frame>, Count>,
    path_frames: usize,
    seconds: BTreeMap<u64, u64>,
    /// The last sample that counted each area.
    counted: Vec<u64>,
    /// Samples with a copy of the stack.
    pub read: u64,
    /// The ones of them that the report is about.
    pub total: u64,
    /// The processes of those. perf also records the children that a process starts.
    processes: HashSet<u32>,
    /// The ones in the time asked for that ran 64-bit code.
    wide: u64,
    /// Samples that perf lost while recording.
    pub lost: u64,
    /// Images that couldn't be read.
    pub unread: usize,
    /// Whether the recording goes to its end.
    pub finished: bool,
    /// The sample records of a recording in the format of a pipe, which doesn't say where it ends.
    pub piped: Option<u64>,
}

impl<'a> Report<'a> {
    pub fn new(images: &'a [Image], args: &'a Args) -> Self {
        let mut code = Vec::new();
        let mut pages = Box::new([false; 1 << 16]);
        for (i, image) in images.iter().enumerate() {
            for (low, high) in image.code().filter(|(low, high)| low < high) {
                code.push((low, high, i));
                let last = ((high - 1) >> 16).min(0xffff) as usize;
                if let Some(pages) = pages.get_mut((low >> 16) as usize..=last) {
                    pages.fill(true);
                }
            }
        }
        code.sort();
        Report {
            images,
            args,
            module: args.module.as_ref().map(|m| escape_os(m) + "!"),
            code,
            pages,
            known: HashMap::new(),
            frames: Texts::default(),
            frame_bytes: 0,
            area_of: Vec::new(),
            areas: Texts::default(),
            running: HashMap::new(),
            candidates: HashMap::new(),
            paths: HashMap::new(),
            path_frames: 0,
            seconds: BTreeMap::new(),
            counted: Vec::new(),
            read: 0,
            total: 0,
            processes: HashSet::new(),
            wide: 0,
            lost: 0,
            unread: 0,
            finished: true,
            piped: None,
        }
    }

    fn image_at(&self, address: u32) -> Option<&'a Image> {
        let address = u64::from(address);
        let after = self.code.partition_point(|range| range.0 <= address);
        let &(_, high, image) = self.code.get(after.checked_sub(1)?)?;
        self.images.get(image).filter(|_| address < high)
    }

    /// The frame at an address of code, which a stack word is only right after the bytes of a call.
    fn frame(&mut self, address: u32, running: bool) -> Result<Option<Frame>, String> {
        let key = u64::from(address) << 1 | u64::from(running);
        if let Some(&known) = self.known.get(&key) {
            return Ok(known);
        }
        let image = self.image_at(address);
        let frame = match image.filter(|image| running || image.follows_call(address)) {
            Some(image) => {
                let text = format!("{}!{}", image.name, image.symbol(address));
                Some(self.number(&text)? << 1 | u32::from(running))
            }
            None => None,
        };
        if self.known.len() >= MAX_KNOWN {
            self.known.clear();
        }
        self.known.insert(key, frame);
        Ok(frame)
    }

    fn number(&mut self, text: &str) -> Result<u32, String> {
        let number = self.frames.number(text);
        if number as usize == self.area_of.len() {
            self.frame_bytes += text.len();
            if self.area_of.len() >= MAX_FRAMES || self.frame_bytes > MAX_FRAME_BYTES {
                return Err("too many different frames".to_string());
            }
            self.area_of.push(match text.rsplit_once('+') {
                Some((name, "0")) => self.areas.number(name),
                Some((name, _)) => self.areas.number(&format!("{name}+...")),
                None => self.areas.number(text),
            });
            self.counted.resize(self.areas.texts.len(), 0);
        }
        Ok(number)
    }

    fn area(&self, frame: Frame) -> u32 {
        self.area_of.get(frame as usize >> 1).copied().unwrap_or(0)
    }

    pub fn add(&mut self, sample: Sample) -> Result<(), String> {
        self.read += 1;
        let seconds = sample.time as f64 / 1e9;
        if !(self.args.from <= seconds && seconds < self.args.to) {
            return Ok(());
        }
        let Ok(ip) = u32::try_from(sample.ip) else {
            self.wide += 1;
            return Ok(());
        };
        self.total += 1;
        self.processes.extend(sample.process);
        if self.processes.len() > MAX_PROCESSES {
            return Err("samples of too many different processes".to_string());
        }
        *self.seconds.entry(seconds as u64).or_insert(0) += 1;
        if self.seconds.len() > MAX_SECONDS {
            return Err("samples in too many different seconds".to_string());
        }

        let place = self.read;
        let one = |depth| Count {
            samples: 1,
            first: (sample.time, place, depth),
        };
        let mut path = Vec::new();
        if let Some(frame) = self.frame(ip, true)? {
            path.push(frame);
            let area = self.area(frame);
            count(&mut self.running, area, one(0));
        }
        let words = sample.stack.as_chunks().0.iter().copied();
        let on_code_page = |word: &u32| self.pages.get(*word as usize >> 16) == Some(&true);
        let words: Vec<u32> = words.map(u32::from_le_bytes).filter(on_code_page).collect();
        for word in words {
            if let Some(frame) = self.frame(word, false)? {
                let area = self.area(frame);
                if let Some(last) = self.counted.get_mut(area as usize)
                    && *last != self.total
                {
                    *last = self.total;
                    count(&mut self.candidates, area, one(path.len()));
                }
                path.push(frame);
            }
        }

        if let Some(module) = &self.module {
            let of_module = |&frame: &Frame| self.frames.text(frame >> 1).starts_with(module);
            let start = path.iter().position(of_module).unwrap_or(path.len());
            path.drain(..start);
        }
        path.truncate(self.args.depth);
        if let Some(known) = self.paths.get_mut(&path) {
            known.add(one(0));
            return Ok(());
        }
        self.path_frames += path.len();
        if self.paths.len() >= MAX_PATHS || self.path_frames > MAX_PATH_FRAMES {
            return Err("too many different paths, use a smaller --depth".to_string());
        }
        path.shrink_to_fit();
        self.paths.insert(path, one(0));
        Ok(())
    }

    fn write_areas(
        &self,
        out: &mut impl Write,
        counts: impl Iterator<Item = (u32, Count)>,
    ) -> io::Result<()> {
        for (area, n) in most_common(counts, self.args.top) {
            let percent = 100.0 * n as f64 / self.total as f64;
            writeln!(out, "{n:6} {percent:5.1}%  {}", self.areas.text(area))?;
        }
        Ok(())
    }

    pub fn write(&self, out: &mut impl Write) -> io::Result<()> {
        let total = self.total;
        writeln!(out, "{total} samples of 32-bit code")?;
        if self.wide > 0 {
            writeln!(out, "{} samples of 64-bit code left out", self.wide)?;
        }
        if self.lost > 0 {
            let lost = self.lost;
            writeln!(
                out,
                "{lost} samples lost while recording, so the counts are partial"
            )?;
        }
        if self.processes.len() > 1 {
            let processes = self.processes.len();
            writeln!(
                out,
                "samples of {processes} processes, and the names come from the maps of one, so frames of the others can be wrong"
            )?;
        }
        if self.unread > 0 {
            let inside: u64 = self.running.values().map(|count| count.samples).sum();
            writeln!(
                out,
                "{} images couldn't be read, so their frames are missing. {} of the samples ran outside the images read",
                self.unread,
                total.saturating_sub(inside)
            )?;
        }
        if !self.finished {
            writeln!(out, "{UNFINISHED}")?;
        }
        // A cut between two passes of perf can't be told from the end, so no report of a pipe is taken as of it all.
        if let Some(samples) = self.piped {
            writeln!(
                out,
                "the input ended after {samples} samples, and a recording in the format of a pipe doesn't say whether it is complete"
            )?;
        }
        write!(out, "\nsamples per second:")?;
        for (second, n) in &self.seconds {
            write!(out, " {second}:{n}")?;
        }
        out.write_all(NAMES)?;
        self.write_areas(out, self.running.iter().map(|(&k, &c)| (k, c)))?;

        out.write_all(b"\ncode on the stack, from return-address candidates (inclusive):\n")?;
        let in_all = |c: &Count| c.samples == total && !self.args.all;
        let hidden = self.candidates.values().filter(|c| in_all(c)).count();
        if hidden > 0 {
            writeln!(
                out,
                "  {hidden} functions found in every sample are hidden, --all lists them"
            )?;
        }
        let shown = self.candidates.iter().filter(|(_, c)| !in_all(c));
        self.write_areas(out, shown.map(|(&k, &c)| (k, c)))?;

        out.write_all(PATHS)?;
        for (path, n) in most_common(self.paths.iter().map(|(k, &c)| (k, c)), self.args.top) {
            write!(out, "{n:6}  ")?;
            if path.is_empty() {
                out.write_all(b"(none)")?;
            }
            for (i, &frame) in path.iter().enumerate() {
                let between = if i > 0 { "  <  " } else { "" };
                let ip = if frame & 1 == 1 { "ip " } else { "" };
                write!(out, "{between}{ip}{}", self.frames.text(frame >> 1))?;
            }
            writeln!(out)?;
        }
        Ok(())
    }
}
