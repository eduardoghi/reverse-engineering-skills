//! The memory of an open process, brought to the emulator when something there is needed.
//!
//! Each page comes once and stays as it came, while the process keeps running. Several come together, because the
//! cost of a new range in Unicorn grows with the number of ranges that it already has.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::ops::Range;
use std::path::Path;
use std::rc::Rc;
use std::time::Duration;

use unicorn_engine::{Prot, Unicorn};

use crate::Result;
use crate::image::{PAGE, address_limit, merge, without};
use crate::process::{Build, Module, Process, find_build, module_at};
use crate::run::Run;

/// Memory that comes together, a multiple of its own size. It doubles with every `STEP` ranges, up to 16 times.
const GROUP: u64 = 0x1_0000;
const STEP: usize = 128;
/// Ranges with a protection of their own that all of it can take. Each one costs more than the one before, and the engine
/// ends this process with 4096. In a row, these hold more than 600 MiB.
const MAX_RANGES: usize = 1 << 10;

/// Which code the image runs.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum CodeFrom {
    File,
    /// The process, with its hooks and patches.
    Live,
}

impl CodeFrom {
    pub fn parse(name: &str) -> Option<Self> {
        Some(match name {
            "file" => Self::File,
            "live" => Self::Live,
            _ => return None,
        })
    }
}

/// The process that the state comes from.
pub struct Source {
    pub pid: u32,
    /// Name of the program that the process has to be running, when it isn't the one of the file.
    pub program: Option<String>,
    pub code: CodeFrom,
}

pub(crate) struct Live {
    pub process: Process,
    pub modules: Vec<Module>,
    /// Address of the image in the process.
    pub base: u64,
    /// The regions of the harness, in a range that was free. What the process puts there later isn't seen.
    pub harness: Range<u64>,
    /// Memory that came from the process, by address and as it came, besides what replaces functions.
    pages: RefCell<BTreeMap<u64, Rc<[u8]>>>,
    /// Start and end of what the program can't write of that memory, without overlaps.
    locked: RefCell<BTreeMap<u64, u64>>,
    /// What the program made writable before it came, in order and without overlaps.
    unlocked: RefCell<Vec<Range<u64>>>,
    /// How many ranges that memory takes in the engine.
    ranges: Cell<usize>,
    /// Why the last page that was needed didn't come.
    why: RefCell<String>,
}

impl Live {
    /// Opens the process and finds the module that is the same build as the file.
    pub fn open(path: &Path, data: &[u8], source: &Source, time: Duration) -> Result<Self> {
        let build = Build::of_file(data)?;
        let name = path.file_name().unwrap_or_default().to_string_lossy();
        let process = Process::open(source.pid, source.program.as_deref().unwrap_or(&name))?;
        let modules = process.modules(time)?;
        let base = find_build(&modules, &name, &build)?.base;
        Ok(Self::new(process, modules, base))
    }

    pub fn new(process: Process, modules: Vec<Module>, base: u64) -> Self {
        Self {
            process,
            modules,
            base,
            harness: 0..0,
            pages: RefCell::default(),
            locked: RefCell::default(),
            unlocked: RefCell::default(),
            ranges: Cell::default(),
            why: RefCell::default(),
        }
    }

    /// Ranges that came from the process, as they came.
    pub fn pages(&self) -> Vec<(u64, Rc<[u8]>)> {
        let pages = self.pages.borrow();
        pages.iter().map(|(at, raw)| (*at, raw.clone())).collect()
    }

    /// Makes some bytes part of how the memory came.
    pub fn replace(&self, at: u64, code: &[u8]) {
        let end = at + code.len() as u64;
        let mut pages = self.pages.borrow_mut();
        for (start, raw) in pages.range_mut(..end).rev() {
            if start + raw.len() as u64 <= at {
                break;
            }
            overwrite(*start, Rc::make_mut(raw), at, code);
        }
    }

    /// Reads what is still only in the process, without bringing it.
    pub fn read(&self, at: u64, into: &mut [u8]) -> bool {
        !self.harness.contains(&at) && self.process.read(at, into).is_ok()
    }

    /// What the program can't write of some addresses that are here.
    pub fn locked_parts(&self, range: &Range<u64>) -> Vec<Range<u64>> {
        let locked = self.locked.borrow();
        let near = locked.range(..range.end).rev();
        let near = near.take_while(|(_, end)| **end > range.start);
        near.map(|(start, end)| range.start.max(*start)..range.end.min(*end))
            .collect()
    }

    /// Lets the program write to addresses that aren't here, when they come. It answers false with too many ranges.
    pub fn unlock_later(&self, parts: Vec<Range<u64>>) -> bool {
        let mut unlocked = self.unlocked.borrow_mut();
        let mut all = [&unlocked[..], &parts].concat();
        merge(&mut all);
        let fits = all.len() <= MAX_RANGES;
        if fits {
            *unlocked = all;
        }
        fits
    }

    /// The part of some addresses that `unlock_later` was given.
    pub fn unlocked_parts(&self, range: &Range<u64>) -> Vec<Range<u64>> {
        let unlocked = self.unlocked.borrow();
        let first = unlocked.partition_point(|part| part.end <= range.start);
        let near = unlocked[first..].iter();
        near.take_while(|part| part.start < range.end)
            .map(|part| range.start.max(part.start)..range.end.min(part.end))
            .collect()
    }

    /// Lets the program write to a part of what it couldn't, or says that the engine has too many ranges for it.
    pub fn unlock(&self, part: &Range<u64>) -> bool {
        let mut locked = self.locked.borrow_mut();
        let found = locked.range(..=part.start).next_back();
        let Some((start, end)) = found.map(|(start, end)| (*start, *end)) else {
            return true;
        };
        let whole = start..end;
        let rest = without(std::slice::from_ref(&whole), part);
        if !self.has_room(rest.len()) {
            return false;
        }
        self.ranges.set(self.ranges.get() + rest.len());
        locked.remove(&start);
        locked.extend(rest.into_iter().map(|rest| (rest.start, rest.end)));
        true
    }

    pub fn ranges(&self) -> usize {
        self.ranges.get()
    }

    fn has_room(&self, more: usize) -> bool {
        more == 0 || self.ranges.get() + more <= MAX_RANGES
    }

    pub fn forget_why(&self) {
        self.why.take();
    }

    pub fn why(&self) -> Option<String> {
        Some(self.why.borrow().clone()).filter(|why| !why.is_empty())
    }

    /// An address of another module of the process, as `name+offset`.
    pub fn place_name(&self, at: u64) -> Option<String> {
        let module = module_at(&self.modules, at).filter(|m| m.base != self.base)?;
        Some(format!("{}+{:#x}", module.label(), at - module.base))
    }
}

/// Copies the part of `code`, which starts at `at`, that falls in the bytes that start at `start`.
pub(crate) fn overwrite(start: u64, raw: &mut [u8], at: u64, code: &[u8]) {
    let common = at.max(start)..(at + code.len() as u64).min(start + raw.len() as u64);
    if !common.is_empty() {
        let [from, to] = [common.start, common.end].map(|p| (p - at) as usize);
        raw[(common.start - start) as usize..][..to - from].copy_from_slice(&code[from..to]);
    }
}

fn has(uc: &Unicorn<Run>, page: u64) -> bool {
    uc.mem_read(page, &mut [0]).is_ok()
}

/// Brings the pages of a range that the emulator doesn't have. When it answers false, `why` has the reason.
pub(crate) fn bring(uc: &mut Unicorn<Run>, at: u64, size: u64) -> bool {
    let run = uc.get_data();
    let Some(live) = &run.live else {
        return false;
    };
    let last = at.saturating_add(size.saturating_sub(1));
    if last >= address_limit(run.x64) {
        // The engine ignores the highest bits, so such an address could look like one that is here
        let why = "the address is outside the ones of a program";
        live.why.replace(why.into());
        return false;
    }
    for page in (at / PAGE..=last / PAGE).map(|index| index * PAGE) {
        if has(uc, page) {
            continue;
        }
        if let Err(why) = bring_page(uc, page) {
            if let Some(live) = &uc.get_data().live {
                live.why.replace(why);
            }
            return false;
        }
    }
    true
}

fn bring_page(uc: &mut Unicorn<Run>, page: u64) -> std::result::Result<(), String> {
    let run = uc.get_data();
    let Some(live) = &run.live else {
        return Err(String::new());
    };
    if live.harness.contains(&page) {
        // Unmapped space of the harness, such as the one below the stack
        return Err(String::new());
    }
    let wide = GROUP << (live.ranges() / STEP).min(4);
    let window = page / wide * wide;
    let free = |at: u64| !live.harness.contains(&at) && !has(uc, at);
    let mut group = page..page + PAGE;
    while group.start > window && free(group.start - PAGE) {
        group.start -= PAGE;
    }
    while group.end < window + wide && free(group.end) {
        group.end += PAGE;
    }
    // The page and the copy that it goes back to
    let cost = |range: &Range<u64>| 2 * (range.end - range.start);
    if cost(&group) > run.memory_left() {
        group = page..page + PAGE;
    }
    run.charge(cost(&group), "memory of the process")?;
    let found = live.process.read_group(page, group.clone());
    let mut found = found.map_err(|e| {
        run.release(cost(&group));
        e.to_string()
    })?;
    let came = found.at..found.at + found.data.len() as u64;
    found.writable.extend(live.unlocked_parts(&came));
    merge(&mut found.writable);
    run.release(cost(&group) - cost(&came));
    let mut locked = vec![came.clone()];
    for part in &found.writable {
        locked = without(&locked, part);
    }
    let ranges = found.writable.len() + locked.len();
    if !live.has_room(ranges) {
        run.release(cost(&came));
        return Err("the code reached too many separate parts of the process".into());
    }
    let writable = found.writable.iter().map(|part| (part, Prot::ALL));
    let parts = writable.chain(locked.iter().map(|part| (part, Prot::READ | Prot::EXEC)));
    let mut mapped = Ok(());
    for (part, rights) in parts {
        mapped = mapped.and_then(|()| uc.mem_map(part.start, part.end - part.start, rights));
    }
    if let Err(e) = mapped.and_then(|()| uc.mem_write(found.at, &found.data)) {
        for part in found.writable.iter().chain(&locked) {
            // It fails for the ones that weren't mapped
            let _ = uc.mem_unmap(part.start, part.end - part.start);
        }
        uc.get_data().release(cost(&came));
        return Err(format!("the emulator can't have that range, {e:?}"));
    }
    // The engine forgot what it knew of its pages when it mapped these, so code in them goes through `on_page`
    if let Some(live) = &uc.get_data().live {
        live.ranges.set(live.ranges() + ranges);
        live.pages.borrow_mut().insert(found.at, found.data.into());
        let locked = locked.into_iter().map(|part| (part.start, part.end));
        live.locked.borrow_mut().extend(locked);
    }
    Ok(())
}

#[cfg(all(test, any(windows, target_os = "linux")))]
mod tests {
    use super::*;

    #[test]
    fn a_part_that_is_unlocked_leaves_the_rest_as_it_is() {
        let program = std::env::current_exe().expect("a program");
        let program = program.file_name().expect("a name").to_string_lossy();
        let process = Process::open(std::process::id(), &program).expect("this process");
        let live = Live {
            locked: RefCell::new([(0x1000, 0x6000)].into()),
            // Room for one more division in three
            ranges: Cell::new(MAX_RANGES - 3),
            ..Live::new(process, Vec::new(), 0)
        };
        assert!(live.unlock(&(0x2000..0x3000)));
        assert_eq!(live.ranges(), MAX_RANGES - 1);
        assert_eq!(
            live.locked_parts(&(0..0x1_0000)),
            [0x3000..0x6000, 0x1000..0x2000]
        );
        assert_eq!(live.locked_parts(&(0x2000..0x3000)), []);
        assert!(!live.unlock(&(0x4000..0x5000)));
        assert_eq!(
            live.locked_parts(&(0x4000..0x5000)),
            vec![0x4000..0x5000; 1]
        );
        assert!(live.unlock(&(0x1000..0x2000)));
        assert_eq!(live.locked_parts(&(0..0x1_0000)), vec![0x3000..0x6000; 1]);
    }

    #[test]
    fn what_is_unlocked_before_it_comes_has_a_limit() {
        let program = std::env::current_exe().expect("a program");
        let program = program.file_name().expect("a name").to_string_lossy();
        let process = Process::open(std::process::id(), &program).expect("this process");
        let live = Live::new(process, Vec::new(), 0);
        let part = |index: u64| 2 * index * PAGE..(2 * index + 1) * PAGE;
        let all = |live: &Live| live.unlocked_parts(&(0..u64::MAX));
        assert!(live.unlock_later((1..MAX_RANGES as u64).map(part).collect()));
        assert!(live.unlock_later(vec![part(0)]));
        assert!(!live.unlock_later(vec![part(MAX_RANGES as u64)]));
        assert_eq!(all(&live).len(), MAX_RANGES);
        // What joins others takes no more room
        assert!(live.unlock_later(vec![PAGE..2 * PAGE; 1]));
        assert_eq!(all(&live)[0], 0..3 * PAGE);
        assert_eq!(
            live.unlocked_parts(&(0x2800..0x4800)),
            [0x2800..0x3000, 0x4000..0x4800]
        );
        assert_eq!(live.unlocked_parts(&(0x3000..0x4000)), []);
    }
}
