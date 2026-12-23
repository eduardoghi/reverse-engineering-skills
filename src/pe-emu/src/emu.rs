//! The program in the emulator, its memory, the functions that replace its own and its saved states.
//!
//! The harness puts its regions near the image, at offsets that never change, so the same file and options give
//! the same addresses everywhere. Unmapped space around the stack turns an overflow into a fault.

use std::cell::OnceCell;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::ops::{Range, RangeInclusive};
use std::rc::Rc;
use std::slice;
use std::sync::{Mutex, MutexGuard, PoisonError};
use std::time::Duration;

use iced_x86::{Code, Decoder, DecoderOptions, FlowControl, Mnemonic, OpKind};
use unicorn_engine::{Arch, Context, Mode, Prot, RegisterX86 as Reg, Unicorn, uc_error};

use crate::diff::{self, Compared};
use crate::image::{self, Image, Import, MAX_WRITABLE, PAGE, without};
use crate::libc::{self, Builtin, Guest, Returns, Runtime, Stop, Value};
use crate::live::{CodeFrom, Live, Source, bring, overwrite};
use crate::pages::code_at;
use crate::process::{Holds, Process};
use crate::run::{Arg, Call, Client, Conv, JUNK, Ret, Run, duration};
use crate::{Error, Result, startup, win32};

/// Default size of the harness heap.
pub const HEAP: u64 = 16 << 20;
/// Largest block of memory that one read returns.
pub const MAX_READ: u64 = 16 << 20;
const MAX_BLOCKS: usize = 1 << 20;
const MAX_LABELS: usize = 1 << 14;
const MAX_LABEL: usize = 256;
const MAX_ALIGN: u64 = 1 << 20;

const GUARD: u64 = 0x1_0000;
const STACK: u64 = GUARD;
const STACK_SIZE: u64 = 0x10_0000;
const THUNKS: u64 = STACK + STACK_SIZE + GUARD;
/// Room for the functions that run outside the emulator, and the same for the stubs after them.
pub const THUNK_AREA: u64 = 0x4_0000;
pub const THUNK: u64 = 0x20;
/// Place in the first thunk of the code that leaves ring 0.
const LEAVE: u64 = 4;
/// Place in the first thunk of the address that a function returns to, by the kind of its result.
const RETURN: u64 = 8;
pub const RESULT_CODE: u64 = 0x10;
const STUBS: u64 = THUNKS + THUNK_AREA;
const SLOTS: u64 = STUBS + THUNK_AREA;
const SLOT: u64 = 0x10;
const TEB: u64 = SLOTS + 2 * THUNK_AREA / THUNK * SLOT;
/// The part of the thread block that a snapshot keeps. The descriptor table comes after it.
const TEB_STATE: u64 = 0x4000;
const TEB_SIZE: u64 = 0x5000;
const TLS_SLOTS: u64 = 0x2000;
const SEED: u64 = 0x3000;
const TRAPS: u64 = TEB + GUARD;
/// Room for an import without a function, in addresses that are never mapped, so that nothing can use it in silence.
/// It stands in the middle, since the import can be data with something before it, as the classes of Delphi have.
pub const TRAP: u64 = 0x1000;
/// The smallest part of the heap to map at once.
const HEAP_STEP: u64 = 0x1_0000;
/// Room in front of a block that a built-in function allocates.
const BLOCK_HEADER: u64 = 16;
/// Bytes of a jump to the harness, and the distance that it covers in 64 bits.
const JUMP: usize = 5;
const REACH: u64 = 0x7FFF_0000;
/// Bytes to write at once in a large block.
const PIECE: usize = 0x1_0000;
/// What a call finds in the stack below and above its arguments, so that a local or an argument that nobody wrote is
/// the same in every call and doesn't look like a good value.
const UNWRITTEN: [u8; PAGE as usize] = [0xCC; PAGE as usize];
/// Pages of the stack to clean before every call. When earlier ones used more, the emulator tells again which ones
/// the next call uses, and that has a cost of its own.
const KEPT_STACK: u64 = 8;
/// End of the addresses that a 32-bit program has, unless it says that it can use the ones from 2 GiB on.
const HALF: u64 = 0x7FFF_0000;
static ZEROS: [u8; PIECE] = [0; PIECE];
/// Parts of the memory with a protection of their own. The engine gets much slower with thousands of them, and ends
/// the process at 4096.
const MAX_REGIONS: usize = 1 << 10;

// Selectors in a 64-bit Windows, the first one of the system and the rest of a program
const SYSTEM_DATA: u64 = 0x18;
const CODE_32: u64 = 0x23;
const DATA: u64 = 0x2B;
const CODE_64: u64 = 0x33;
const THREAD: u64 = 0x53;
const PROCESS_ID: u64 = 0x1000;
const THREAD_ID: u64 = 0x1004;
/// Functions of Windows that use a secret number of the process. The built-in ones have none, and would give a wrong
/// pointer for one that the process encoded. The real ones find the number in its memory, or stop at the system call
/// that asks for it.
const WITH_SECRET: [&str; 2] = ["EncodePointer", "DecodePointer"];
const ONLY_THERE: &str = "uses a secret of the process";

#[derive(Clone)]
pub struct Limits {
    /// Instructions of one call.
    pub instructions: u64,
    /// Seconds of one call.
    pub seconds: f64,
    /// Bytes of emulated memory, snapshots and pages of a process, which count twice because a copy stays as it came.
    pub memory: u64,
}

pub struct Options {
    pub base: Option<u64>,
    /// The x87 control word at the start of a call. 0x027F rounds to 53 bits, as Windows programs start.
    pub fpcw: u16,
    pub heap: u64,
    pub limits: Limits,
    /// Names of addresses, which win over the exports of the file. They are addresses at the base that the file prefers,
    /// and move with it.
    pub names: BTreeMap<u64, String>,
    /// A process that has the file loaded, which gives the data and the base.
    pub process: Option<Source>,
}

impl Default for Options {
    fn default() -> Self {
        Self {
            base: None,
            fpcw: 0x027F,
            heap: HEAP,
            limits: Limits {
                instructions: 200_000_000,
                seconds: 10.0,
                memory: 1 << 30,
            },
            names: BTreeMap::new(),
            process: None,
        }
    }
}

/// A block of memory with a name for the messages.
#[derive(Clone)]
struct Region {
    start: u64,
    size: u64,
    /// `None` for a block that is called `mem` and its order.
    name: Option<Box<str>>,
    /// Position among all the regions, because the oldest one names an address.
    order: usize,
}

impl Region {
    fn contains(&self, at: u64) -> bool {
        at >= self.start && at - self.start < self.size.max(1)
    }
}

struct Snapshot {
    top: u64,
    mapped: u64,
    blocks: Rc<Vec<Region>>,
    labels: Rc<Vec<Region>>,
    parts: Vec<(u64, Vec<u8>)>,
    /// Pages of the process that differ from how they came.
    pages: BTreeMap<u64, Box<[u8]>>,
    bytes: u64,
}

/// A function to replace.
pub enum Target {
    Address(u64),
    /// An import as `dll!name`, in any case. In 32 bits, `dll!name@8` also says how many bytes of arguments the
    /// function removes, as Windows writes it.
    Import(String),
}

impl From<u64> for Target {
    fn from(at: u64) -> Self {
        Self::Address(at)
    }
}

impl From<&str> for Target {
    fn from(name: &str) -> Self {
        Self::Import(name.into())
    }
}

impl std::fmt::Display for Target {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Self::Address(at) => write!(f, "{at:#x}"),
            Self::Import(name) => f.write_str(name),
        }
    }
}

/// Decimal or 0x hexadecimal. A negative number becomes its two's complement.
pub(crate) fn integer(text: &str) -> Result<u64> {
    let (negative, digits) = match text.strip_prefix('-') {
        Some(digits) => (true, digits),
        None => (false, text.strip_prefix('+').unwrap_or(text)),
    };
    let hex = digits
        .strip_prefix("0x")
        .or_else(|| digits.strip_prefix("0X"));
    // The parser of the language would take one more sign here
    let value = match hex.unwrap_or(digits) {
        plain if plain.starts_with(['+', '-']) => None,
        plain => u64::from_str_radix(plain, if hex.is_some() { 16 } else { 10 }).ok(),
    };
    match value {
        Some(value) if !negative => Ok(value),
        Some(value) if value <= 1 << 63 => Ok(value.wrapping_neg()),
        _ => Err(Error::Refused(format!(
            "{text} is not an integer of 64 bits"
        ))),
    }
}

/// Names at another base.
pub(crate) fn moved(names: BTreeMap<u64, String>, distance: u64) -> BTreeMap<u64, String> {
    let move_one = |(at, name): (u64, String)| (at.wrapping_add(distance), name);
    names.into_iter().map(move_one).collect()
}

/// What answers when the code reaches a thunk.
#[derive(Clone)]
pub(crate) enum Action {
    Builtin(Builtin),
    /// A handler of the client, by the number that it chose.
    Client(u64),
}

#[derive(Clone)]
pub(crate) struct Thunk {
    pub name: Rc<str>,
    pub action: Action,
    pub ret: Ret,
}

/// Four bytes that differ from a snapshot.
#[derive(Debug, PartialEq)]
pub struct Change {
    pub at: u64,
    pub old: [u8; 4],
    pub new: [u8; 4],
}

pub struct Emu {
    pub(crate) uc: Unicorn<'static, Run>,
    /// State of the processor at the start of every call.
    pub(crate) start: Context,
    pub(crate) x64: bool,
    /// The C library that the image has inside, for the functions that are asked for by name.
    runtime: Runtime,
    /// Address of the options that the program gives to `printf`, when it has them.
    print_options: Option<u64>,
    pub(crate) limits: Limits,
    base: u64,
    size: u64,
    /// Start of the regions of the harness.
    at: u64,
    /// Where each section of the image starts, in order.
    sections: Vec<u64>,
    /// What the program can write in the image, and what it can't there and in the harness. With a process, only the
    /// code is here, and the rest are pages of it.
    writable: Vec<Range<u64>>,
    locked: Vec<Range<u64>>,
    /// Why nobody knows the thread slots that the process has in use.
    slots_unknown: Option<&'static str>,
    /// Code of the file by address, and what was written over some code to replace functions, kept when there is a
    /// process to take the other code from.
    code: Vec<FileCode>,
    replacements: BTreeMap<u64, Box<[u8]>>,
    /// Pages of the image that the program can't write and the client did. The saved states have them too.
    patched: Vec<Range<u64>>,
    names: BTreeMap<u64, String>,
    exports: Vec<(u64, String)>,
    /// All of them in the order of the names, made when the first one is asked for.
    by_name: OnceCell<Vec<(String, u64)>>,
    pub(crate) imports: Vec<Import>,
    heap: u64,
    /// End of the blocks of the heap, of its mapped part and of the heap.
    top: u64,
    mapped: u64,
    heap_end: u64,
    blocks: Rc<Vec<Region>>,
    labels: Rc<Vec<Region>>,
    pub(crate) thunks: Vec<Thunk>,
    /// The thunks that wait for their answers, from the outer call to the inner one. Their code can't change now.
    pub(crate) waiting: Vec<usize>,
    /// Time that the call which waits for an answer can still run.
    pub(crate) time_left: Duration,
    /// The function that an answer called when a limit of the call that waits ran out.
    pub(crate) spent_in: Option<u64>,
    /// Address that each import slot got at the start, and what answers it since the import was replaced. The program
    /// can have copied the address before that. A slot that a process filled isn't here, because a copy of what it has
    /// is the function itself, which a handler can still want to call.
    loaded: HashMap<u64, u64>,
    pub(crate) given: HashMap<u64, u64>,
    /// Thunk of each replaced function or import slot, to use it again.
    replaced: HashMap<u64, usize>,
    /// Address of each function replaced by a constant, and the order of its stub.
    stubs: BTreeMap<u64, usize>,
    /// Functions without room for a jump, which start with an `int3` now, and the thunk of each one.
    pub(crate) short: HashMap<u64, u64>,
    snapshots: BTreeMap<u64, Snapshot>,
    next_snapshot: u64,
}

fn engine_failed(e: uc_error) -> Error {
    Error::Refused(format!("the emulator refused a step of the setup, {e:?}"))
}

/// First address of the harness, after the image when it fits and before it otherwise. In 64 bits, the code of the image
/// has to reach what stands for a function.
fn place(base: u64, end: u64, span: u64, x64: bool) -> Option<u64> {
    let limit = image::address_limit(x64);
    let near = |at: &u64| {
        !x64 || (*at + TRAPS)
            .saturating_sub(base)
            .max(end.saturating_sub(*at))
            < REACH
    };
    let low = |at: &u64| x64 || *at + span <= HALF;
    let after = || {
        let at = end
            .checked_add(GUARD)?
            .checked_next_multiple_of(0x1000_0000)?;
        (at.checked_add(span)? <= limit).then_some(at)
    };
    let before = || {
        let at = base.checked_sub(span + GUARD)? & !(GUARD - 1);
        (at >= GUARD).then_some(at)
    };
    after()
        .filter(|at| near(at) && low(at))
        .or_else(|| before().filter(near))
        .or_else(|| after().filter(near))
}

/// Where the harness can be when its range has to be free in a process, the best places first.
fn places(base: u64, end: u64, span: u64, x64: bool) -> [Range<u64>; 2] {
    let limit = image::address_limit(x64);
    let within = |reach: u64| {
        let first = end.saturating_sub(reach - 1);
        let last = base + reach - 1 - TRAPS;
        first..last.saturating_add(span).min(limit)
    };
    if x64 {
        // Half the distance leaves room for jumps from modules that are near the image, on both sides of it
        [within(REACH / 2), within(REACH)]
    } else {
        [0..HALF, 0..limit]
    }
}

fn place_in(process: &Process, base: u64, end: u64, span: u64, x64: bool) -> Result<u64> {
    for place in places(base, end, span, x64) {
        if let Some(at) = process.free_range(span, GUARD, place)? {
            return Ok(at);
        }
    }
    Err(Error::Refused(format!(
        "process {} has no {span:#x} free addresses in a row for the harness, lower --heap",
        process.pid()
    )))
}

/// What the program can write of its code in a process. Each part costs the engine, so with too many of them it is all
/// of the code.
fn writable_code(code: &[Range<u64>], parts: Vec<Range<u64>>) -> Vec<Range<u64>> {
    if parts.len() > MAX_WRITABLE {
        code.to_vec()
    } else {
        parts
    }
}

/// A part of the code of the file, as the file has it.
struct FileCode {
    at: u64,
    raw: Vec<u8>,
    /// Whether the image can run it. The rest is only compared.
    runs: bool,
}

impl FileCode {
    fn range(&self) -> Range<u64> {
        self.at..self.at + self.raw.len() as u64
    }

    /// Keeps the code of the file when there is a process, to go from one to the other and to compare them. What the
    /// program can write there comes from the process, because it has variables, and in a packed file the code itself
    /// is only in memory.
    fn of_file(image: &Image, run: &Run) -> Result<Vec<Self>> {
        let only_code = without_all(&image.code, &image.writable);
        if only_code.len() > MAX_WRITABLE {
            return Err(Error::Refused(format!(
                "the file has code in more than {MAX_WRITABLE} parts"
            )));
        }
        let mixed = without_all(&image.code, &only_code);
        let mut code = Vec::new();
        for (parts, runs) in [(only_code, true), (mixed, false)] {
            for part in parts {
                let raw = part.start - image.base..part.end - image.base;
                let raw = image.memory.get(raw.start as usize..raw.end as usize);
                let charged = run.charge(length(&part), "a copy of the code");
                charged.map_err(Error::Refused)?;
                code.push(Self {
                    at: part.start,
                    raw: raw.unwrap_or_default().to_vec(),
                    runs,
                });
            }
        }
        code.sort_unstable_by_key(|part| part.at);
        Ok(code)
    }
}

/// What is left of some ranges without others.
fn without_all(ranges: &[Range<u64>], taken: &[Range<u64>]) -> Vec<Range<u64>> {
    let all = taken.iter();
    all.fold(ranges.to_vec(), |left, taken| without(&left, taken))
}

/// A failure of the setup, or of a change of it, whatever it is when the code runs.
fn refused(e: Error) -> Error {
    match e {
        Error::Fault(text) => Error::Refused(text),
        e => e,
    }
}

fn no_process() -> Error {
    Error::Refused("there is no process to take code from, open the file with --pid".into())
}

fn length(range: &Range<u64>) -> u64 {
    range.end - range.start
}

/// Waits for the other threads that had emulators to end. On Windows, Unicorn frees the exception handler of an emulator
/// while another thread of the process can still be running it, which ends the process. A panic runs it too, so one in a
/// thread without emulators can still do that.
pub(crate) fn take_turn() {
    static TURN: Mutex<()> = Mutex::new(());
    thread_local! {
        static HELD: MutexGuard<'static, ()> = TURN.lock().unwrap_or_else(PoisonError::into_inner);
    }
    HELD.with(|_| ());
}

impl Emu {
    /// Only one thread at a time has emulators. Another one waits here until that thread ends, so a thread that opened one
    /// can't join another that does.
    pub fn new(image: Image, options: Options) -> Result<Self> {
        if options.process.is_some() {
            return Err(Error::Refused(
                "a process is compared with the file, so it needs open".into(),
            ));
        }
        Self::build(image, options, None)
    }

    fn build(mut image: Image, options: Options, mut live: Option<Live>) -> Result<Self> {
        take_turn();
        let Options {
            fpcw,
            heap,
            limits,
            names,
            ..
        } = options;
        let names = moved(names, image.moved);
        let (x64, base, size) = (image.x64, image.base, image.memory.len() as u64);
        let heap = heap
            .max(1)
            .checked_next_multiple_of(PAGE)
            .unwrap_or(u64::MAX);
        let no_room = || {
            Error::Refused(format!(
                "a heap of {heap:#x} bytes doesn't fit next to the image"
            ))
        };
        // The imports of a process lead to its other modules
        let trapped = if live.is_some() {
            0
        } else {
            image.imports.len()
        };
        let traps = TRAPS + trapped as u64 * TRAP;
        let heap_at = traps + GUARD;
        let span = heap_at
            .checked_add(heap)
            .and_then(|n| n.checked_add(GUARD))
            .ok_or_else(no_room)?;
        let at = match &mut live {
            None => place(base, base + size, span, x64).ok_or_else(no_room)?,
            Some(live) => {
                let at = place_in(&live.process, base, base + size, span, x64)?;
                live.harness = at..at + span;
                at
            }
        };

        let mode = if x64 { Mode::MODE_64 } else { Mode::MODE_32 };
        let traps = at + TRAPS..at + traps;
        let stack = at + STACK..at + STACK + STACK_SIZE;
        let mut run = Run::new(x64, at + THUNKS, traps, stack, limits.memory);
        let (mut code, mut writable) = (Vec::new(), image.writable.clone());
        if let Some(live) = &live {
            code = FileCode::of_file(&image, &run)?;
            let own: Vec<_> = code
                .iter()
                .filter(|c| c.runs)
                .map(FileCode::range)
                .collect();
            let parts = own.iter().map(|part| live.process.writable(part.clone()));
            let parts = parts.collect::<Result<Vec<_>>>()?.concat();
            writable = writable_code(&own, parts);
        }
        let from_process = live.is_some();
        run.live = live;
        let mut uc = Unicorn::new_with_data(Arch::X86, mode, run).map_err(engine_failed)?;
        Run::watch(&mut uc).map_err(engine_failed)?;
        let start = uc.context_init().map_err(engine_failed)?;
        let runtime = Runtime::new(image.linker, image.imports.iter().map(|i| i.dll.as_str()));
        let print_options = startup::set_options(&mut image);
        let mut emu = Self {
            uc,
            start,
            x64,
            runtime,
            print_options,
            limits,
            base,
            size,
            at,
            sections: image.sections,
            writable,
            locked: Vec::new(),
            slots_unknown: None,
            code,
            replacements: BTreeMap::new(),
            patched: Vec::new(),
            names,
            exports: image.exports,
            by_name: OnceCell::new(),
            imports: image.imports,
            heap: at + heap_at,
            top: at + heap_at + PAGE,
            mapped: at + heap_at,
            heap_end: at + heap_at + heap,
            blocks: Rc::default(),
            labels: Rc::default(),
            thunks: Vec::new(),
            waiting: Vec::new(),
            time_left: Duration::ZERO,
            spent_in: None,
            loaded: HashMap::new(),
            given: HashMap::new(),
            replaced: HashMap::new(),
            stubs: BTreeMap::new(),
            short: HashMap::new(),
            snapshots: BTreeMap::new(),
            next_snapshot: 1,
        };
        emu.map_image(&image.memory)?;
        for (bytes, what) in [
            (STACK_SIZE, "the stack"),
            (TEB + TEB_SIZE - THUNKS, "the harness"),
            (heap, "the heap, which --heap sets,"),
        ] {
            emu.charge(bytes, what)?;
        }
        for (start, end) in [
            (STACK, STACK + STACK_SIZE),
            (THUNKS, SLOTS),
            (SLOTS, TEB + TEB_STATE),
            (TEB + TEB_STATE, TEB + TEB_SIZE),
        ] {
            emu.map(at + start..at + end)?;
        }
        emu.grow_heap(emu.top)?;
        if from_process {
            emu.bring_data(&image.writable)?;
        }
        for (at, name) in &emu.exports {
            emu.names.entry(*at).or_insert_with(|| name.clone());
        }
        for page in emu.stack().step_by(PAGE as usize) {
            emu.poke(page, &UNWRITTEN)?;
        }
        emu.write_first_thunk()?;
        emu.fill_thread_block(image.tls, &image.memory)?;
        drop(image.memory);
        emu.fill_imports()?;
        emu.set_registers(fpcw).map_err(engine_failed)?;
        emu.uc.context_save(&mut emu.start).map_err(engine_failed)?;
        // Everything is in place, and from here on the program can only write to what is its own
        emu.locked = emu.locked_ranges();
        for range in emu.locked.clone() {
            emu.uc
                .mem_protect(range.start, length(&range), Prot::READ | Prot::EXEC)
                .map_err(engine_failed)?;
        }
        Ok(emu)
    }

    /// Opens a PE file.
    pub fn open(path: &std::path::Path, mut options: Options) -> Result<Self> {
        let data = image::read_file(path)?;
        let Some(source) = options.process.take() else {
            let image = Image::load(&data, options.base, options.limits.memory)?;
            return Self::new(image, options);
        };
        if options.base.is_some() {
            return Err(Error::Refused(
                "the base is the one that the process gave to the image, so --base can't be used with --pid".into(),
            ));
        }
        let live = Live::open(path, &data, &source, duration(options.limits.seconds))?;
        let image = Image::load(&data, Some(live.base), options.limits.memory)?;
        let mut emu = Self::build(image, options, Some(live))?;
        if source.code == CodeFrom::Live {
            emu.use_code(CodeFrom::Live)?;
        }
        Ok(emu)
    }

    pub fn x64(&self) -> bool {
        self.x64
    }

    pub fn base(&self) -> u64 {
        self.base
    }

    pub fn size(&self) -> u64 {
        self.size
    }

    pub fn teb(&self) -> u64 {
        self.at + TEB
    }

    pub fn heap(&self) -> u64 {
        self.heap
    }

    pub fn limits(&self) -> &Limits {
        &self.limits
    }

    fn live(&self) -> Option<&Live> {
        self.uc.get_data().live.as_ref()
    }

    /// The process that the state comes from.
    pub fn pid(&self) -> Option<u32> {
        self.live().map(|live| live.process.pid())
    }

    pub(crate) fn forget_why(&self) {
        if let Some(live) = self.live() {
            live.forget_why();
        }
    }

    /// Why the last thing that was needed from the process didn't come.
    pub(crate) fn why_not_brought(&self) -> Option<String> {
        self.live()?.why()
    }

    pub(crate) fn stack(&self) -> Range<u64> {
        self.at + STACK..self.at + STACK + STACK_SIZE
    }

    /// Whether an address is in the unmapped space that the stack grows into.
    pub(crate) fn below_stack(&self, at: u64) -> bool {
        (self.at..self.at + STACK).contains(&at)
    }

    /// The import that an address stands for, when nothing answers it.
    pub(crate) fn unanswered(&self, at: u64) -> Option<&Import> {
        let index = self.uc.get_data().trap_index(at)?;
        self.imports.get(index)
    }

    /// Whether an address is in the code that stands for replaced functions.
    pub(crate) fn in_harness(&self, at: u64) -> bool {
        (self.at + THUNKS..self.at + SLOTS).contains(&at)
    }

    pub(crate) fn word(&self) -> usize {
        if self.x64 { 8 } else { 4 }
    }

    pub(crate) fn bits(&self) -> u32 {
        if self.x64 { 64 } else { 32 }
    }

    fn charge(&mut self, bytes: u64, what: &str) -> Result<()> {
        let charged = self.uc.get_data().charge(bytes, what);
        charged.map_err(Error::Refused)
    }

    fn map(&mut self, range: Range<u64>) -> Result<()> {
        if range.is_empty() {
            return Ok(());
        }
        self.uc
            .mem_map(range.start, length(&range), Prot::ALL)
            .map_err(engine_failed)
    }

    /// The parts of the image that come from the file. With a process, they are the code that the program can't write.
    fn parts_of_file(&self) -> Vec<Range<u64>> {
        if self.live().is_none() {
            return vec![self.image()];
        }
        let code = self.code.iter().filter(|part| part.runs);
        code.map(FileCode::range).collect()
    }

    /// Maps what comes from the file in the parts that have a protection of their own, and fills it.
    fn map_image(&mut self, memory: &[u8]) -> Result<()> {
        let parts = self.parts_of_file();
        self.charge(parts.iter().map(length).sum(), "the image")?;
        for part in [self.locked_in(&parts), self.writable.clone()].concat() {
            self.map(part)?;
        }
        // New memory is zeroed, and it is only real where something writes to it
        for part in parts {
            let raw = memory.get((part.start - self.base) as usize..);
            let raw = raw.and_then(|raw| raw.get(..length(&part) as usize));
            for (index, piece) in raw.unwrap_or_default().chunks(PIECE).enumerate() {
                if piece.iter().any(|b| *b != 0) {
                    self.poke(part.start + (index * PIECE) as u64, piece)?;
                }
            }
        }
        Ok(())
    }

    /// Brings the globals of the process together, so that they agree with each other. A page that doesn't come now
    /// is asked for again when it is needed.
    fn bring_data(&mut self, ranges: &[Range<u64>]) -> Result<()> {
        // Large ones come only where they are needed, to leave memory for the rest of the process
        let size: u64 = ranges.iter().map(length).sum();
        if size > self.uc.get_data().memory_left() / 4 {
            return Ok(());
        }
        for range in ranges {
            let Some(live) = self.live() else {
                return Ok(());
            };
            for part in live.process.readable(range.clone())? {
                self.bring(part.start, length(&part));
            }
        }
        Ok(())
    }

    fn in_code(&self, at: u64) -> bool {
        self.parts_of_file().iter().any(|part| part.contains(&at))
    }

    /// Maps the heap up to an address and some more. A write far past the blocks is then a fault, and the states
    /// that are saved have what a closer one changes.
    fn grow_heap(&mut self, end: u64) -> Result<()> {
        let step = ((self.mapped - self.heap()) / 4).max(HEAP_STEP);
        let end = end
            .max(self.mapped + step)
            .next_multiple_of(HEAP_STEP)
            .min(self.heap_end);
        self.map(self.mapped..end)?;
        self.mapped = end;
        Ok(())
    }

    fn locked_ranges(&self) -> Vec<Range<u64>> {
        let mut locked = self.locked_in(&self.parts_of_file());
        locked.extend(
            [(THUNKS, SLOTS), (TEB + TEB_STATE, TEB + TEB_SIZE)]
                .map(|(start, end)| self.at + start..self.at + end),
        );
        locked
    }

    /// Some parts of the image without what the program can write.
    fn locked_in(&self, parts: &[Range<u64>]) -> Vec<Range<u64>> {
        without_all(parts, &self.writable)
    }

    /// Whether the program can write to a place, when it is mapped at all.
    pub(crate) fn can_write(&self, at: u64, size: u64) -> bool {
        let end = at.saturating_add(size);
        let locked = |range: &Range<u64>| range.start < end && at < range.end;
        let live = self.live();
        !self.locked.iter().any(locked)
            && live.is_none_or(|live| live.locked_parts(&(at..end)).is_empty())
    }

    /// The pages of a range that aren't here.
    fn missing(&self, range: RangeInclusive<u64>) -> Vec<Range<u64>> {
        let pages = range.start() & !(PAGE - 1)..(range.end() | (PAGE - 1)).saturating_add(1);
        let here = self.uc.mem_regions().unwrap_or_default();
        here.iter().fold(vec![pages], |left, region| {
            without(&left, &(region.begin..region.end.saturating_add(1)))
        })
    }

    /// What the process has where nothing is here. A page that the program made writable counts as one that it can write.
    /// The answer ends when `late` says so.
    fn holds(&self, missing: &[Range<u64>], late: &dyn Fn() -> bool) -> Result<Holds> {
        let mut found = Holds::Memory { writable: true };
        let Some(live) = self.live() else {
            return Ok(found);
        };
        // What isn't here in the middle of the harness is nobody's
        let harness = &live.harness;
        let gap = |part: &&Range<u64>| part.start < harness.end && harness.start < part.end;
        if let Some(part) = missing.iter().find(gap) {
            let (at, why) = (part.start, "it is next to the memory of the emulator");
            return Ok(Holds::Nothing { at, why });
        }
        for part in missing {
            for part in without_all(slice::from_ref(part), &live.unlocked_parts(part)) {
                match (live.process.holds(part, late).map_err(refused)?, found) {
                    (nothing @ Holds::Nothing { .. }, _) => return Ok(nothing),
                    (_, Holds::Closed { .. }) | (Holds::Memory { writable: true }, _) => {}
                    (other, _) => found = other,
                }
            }
        }
        Ok(found)
    }

    /// Lets the program write to the pages of the image that hold some bytes, as `VirtualProtect` does, or to those of
    /// a process, which don't have to be here. The states that were already saved get the pages of the image as they are
    /// now.
    pub fn unlock(&mut self, at: u64, size: u64) -> Result<()> {
        let (image, start) = (self.image(), at & !(PAGE - 1));
        let end = at
            .checked_add(size.max(1))
            .and_then(|end| end.checked_next_multiple_of(PAGE))
            .filter(|end| match self.live() {
                None => start >= image.start && *end <= image.end,
                Some(live) => start >= live.harness.end || *end <= live.harness.start,
            });
        let Some(end) = end else {
            return Err(Error::Refused(format!(
                "{size:#x} bytes at {at:#x} are not all in the image"
            )));
        };
        let missing = match self.live() {
            Some(_) => self.missing(start..=end - 1),
            None => Vec::new(),
        };
        let held = self.holds(&missing, &|| false)?;
        if let Holds::Closed { at: hole, why } | Holds::Nothing { at: hole, why } = held {
            let e = self.unmapped(at, size);
            return Err(Error::Refused(format!(
                "{e}, {hole:#x} of process {} can't be read, {why}",
                self.pid().unwrap_or_default()
            )));
        }
        let parts = self.locked_parts(start..end);
        // Only the first and the last one can leave a rest behind
        let cut = |at: &u64| self.locked.iter().any(|r| r.start < *at && *at < r.end);
        let more = [start, end].iter().filter(|at| cut(at)).count();
        let regions = self.uc.mem_regions().map_err(engine_failed)?.len();
        let brought = self.live().map_or(0, Live::ranges);
        let too_many = || {
            Error::Refused(
                "too many separate parts were made writable, do it once for all of them".into(),
            )
        };
        if more != 0 && regions.saturating_sub(brought) + more > MAX_REGIONS {
            return Err(too_many());
        }
        // Also what can be written now, because the process can change that before it comes
        if self.live().is_some_and(|live| !live.unlock_later(missing)) {
            return Err(too_many());
        }
        let of_process = self.live().map(|live| live.locked_parts(&(start..end)));
        for part in of_process.unwrap_or_default() {
            if self.live().is_some_and(|live| !live.unlock(&part)) {
                return Err(too_many());
            }
            self.uc
                .mem_protect(part.start, length(&part), Prot::ALL)
                .map_err(engine_failed)?;
        }
        self.add_to_states(start..end)?;
        for part in parts {
            self.uc
                .mem_protect(part.start, length(&part), Prot::ALL)
                .map_err(engine_failed)?;
            self.writable.push(part);
        }
        image::merge(&mut self.writable);
        self.locked = without(&self.locked, &(start..end));
        self.patched = without(&self.patched, &(start..end));
        Ok(())
    }

    /// What the program can't write of some addresses.
    fn locked_parts(&self, range: Range<u64>) -> Vec<Range<u64>> {
        let common = |r: &Range<u64>| r.start.max(range.start)..r.end.min(range.end);
        let parts = self.locked.iter().map(common);
        parts.filter(|part| !part.is_empty()).collect()
    }

    /// Puts pages in the saved states as they are now, except the ones that every state already has.
    fn add_to_states(&mut self, pages: Range<u64>) -> Result<()> {
        let mut parts = self.locked_parts(pages);
        for known in &self.patched {
            parts = without(&parts, known);
        }
        if parts.is_empty() {
            return Ok(());
        }
        let bytes: u64 = parts.iter().map(length).sum();
        self.charge(bytes * self.snapshots.len() as u64, "the saved states")?;
        for part in &parts {
            let mut raw = vec![0; length(part) as usize];
            self.peek(part.start, &mut raw)?;
            for snapshot in self.snapshots.values_mut() {
                snapshot.bytes += length(part);
                snapshot.parts.push((part.start, raw.clone()));
            }
        }
        self.patched.extend(parts);
        image::merge(&mut self.patched);
        Ok(())
    }

    // Setup

    /// Address that a function returns to, by the kind of its result. In 32 bits the code there stores the
    /// floating point result, which comes in st(0).
    pub(crate) fn return_address(&self, float: bool) -> u64 {
        self.at
            + THUNKS
            + if float && !self.x64 {
                RESULT_CODE
            } else {
                RETURN
            }
    }

    /// Where the run stops, after the code above.
    pub(crate) fn end_address(&self, float: bool) -> u64 {
        self.return_address(float) + if float && !self.x64 { 6 } else { 0 }
    }

    /// Where the code of a floating point return stores the result.
    pub(crate) fn float_result(&self) -> u64 {
        self.at + SLOTS
    }

    /// The code that leaves ring 0, an `iret`, and the one that a function returns to.
    fn write_first_thunk(&mut self) -> Result<()> {
        let mut code = [0xF4; THUNK as usize];
        let leave: &[u8] = if self.x64 { &[0x48, 0xCF] } else { &[0xCF] };
        code[LEAVE as usize..][..leave.len()].copy_from_slice(leave);
        code[0x10..0x12].copy_from_slice(&[0xDD, 0x1D]);
        code[0x12..0x16].copy_from_slice(&(self.float_result() as u32).to_le_bytes());
        self.poke(self.at + THUNKS, &code)?;
        // The code above takes the place of the first thunk
        self.thunks.push(Thunk {
            name: "".into(),
            action: Action::Client(0),
            ret: Ret::Int,
        });
        Ok(())
    }

    /// Thread block with an empty chain of exception handlers, the bounds of the stack, the ids and the static
    /// thread variables of the image.
    fn fill_thread_block(&mut self, tls: Option<image::Tls>, memory: &[u8]) -> Result<()> {
        let teb = self.teb();
        let stack = self.stack();
        let no_handler = if self.x64 { 0 } else { u32::MAX.into() };
        for (index, value) in [
            (0, no_handler),
            (1, stack.end),
            (2, stack.start),
            (6, teb),
            (8, PROCESS_ID),
            (9, THREAD_ID),
            (11, teb + TLS_SLOTS),
        ] {
            self.write_word(teb + index * self.word() as u64, value)?;
        }
        self.poke(teb + SEED, &1u32.to_le_bytes())?;
        if let Some(live) = self.live() {
            match live.process.thread_slots(self.x64) {
                Ok(used) => {
                    let used = used.to_le_bytes();
                    self.poke(teb + SEED + win32::THREAD_SLOTS_USED, &used)?;
                }
                Err(why) => self.slots_unknown = Some(why),
            }
        }
        if let Some(tls) = tls {
            let length = tls.template.end - tls.template.start;
            let block = self.alloc(length + u64::from(tls.zero_fill) + 16, Some("tls"), 16)?;
            let start = tls.template.start.saturating_sub(self.base) as usize;
            let template = memory.get(start..).and_then(|m| m.get(..length as usize));
            self.poke(block, template.unwrap_or_default())?;
            let mut index = [0; 4];
            if self.live().is_some() {
                self.fetch(tls.index, &mut index)?;
            } else if self.image().contains(&tls.index) {
                self.poke(tls.index, &index)?;
            }
            let index = u32::from_le_bytes(index);
            let slot = TLS_SLOTS + u64::from(index) * self.word() as u64;
            if slot >= SEED {
                return Err(Error::Refused(format!(
                    "the process gave the index {index} to the thread variables of the image, which is too high"
                )));
            }
            self.write_word(teb + slot, block)?;
        }
        Ok(())
    }

    /// Fills each import slot with a built-in function or with an address that stops the run. With a process, the
    /// others keep the address that they have there.
    fn fill_imports(&mut self) -> Result<()> {
        let mut known = HashMap::new();
        let from_process = self.live().is_some();
        for index in 0..self.imports.len() {
            let Import { dll, name, slot } = &self.imports[index];
            let (slot, full) = (*slot, format!("{dll}!{name}"));
            let builtin = libc::find(dll, name)
                .filter(|_| !from_process || !WITH_SECRET.contains(&name.as_str()));
            let target = match (known.get(&full), builtin) {
                (Some(thunk), _) => *thunk,
                (None, None) if from_process => {
                    if self.in_code(slot) {
                        // The code comes from the file, where nobody filled the slot
                        let word = self.word_of_process(slot)?;
                        self.replace(slot, &word.to_le_bytes()[..self.word()])?;
                    }
                    continue;
                }
                (None, None) => self.at + TRAPS + index as u64 * TRAP + TRAP / 2,
                (None, Some(builtin)) => {
                    let thunk =
                        self.add_thunk(None, builtin_thunk(&full, builtin), builtin.pops())?;
                    known.insert(full, thunk);
                    thunk
                }
            };
            self.replace(slot, &target.to_le_bytes()[..self.word()])?;
            self.loaded.insert(slot, target);
        }
        Ok(())
    }

    fn word_of_process(&self, at: u64) -> Result<u64> {
        let mut raw = [0; 8];
        if let Some(live) = self.live() {
            let read = live.process.read(at, &mut raw[..self.word()]);
            read.map_err(refused)?;
        }
        Ok(u64::from_le_bytes(raw))
    }

    /// Puts the processor in ring 3, where programs run, so an instruction of the system is a fault. Only a return
    /// from an interrupt goes there.
    fn leave_ring_0(&mut self) -> std::result::Result<(), uc_error> {
        // The accessed bit is set in all of them, or the processor would write it to a table that is read-only
        let descriptor = |base: u32, limit: u32, access: u8, flags: u8| {
            let ([l0, l1, l2, _], [b0, b1, b2, b3]) = (limit.to_le_bytes(), base.to_le_bytes());
            [l0, l1, b0, b1, b2, access, flags << 4 | l2 & 0xF, b3]
        };
        let (code, size) = if self.x64 {
            (CODE_64, 0xA)
        } else {
            (CODE_32, 0xC)
        };
        let table = self.teb() + TEB_STATE;
        for (selector, entry) in [
            (SYSTEM_DATA, descriptor(0, 0xF_FFFF, 0x93, 0xC)),
            (code, descriptor(0, 0xF_FFFF, 0xFB, size)),
            (DATA, descriptor(0, 0xF_FFFF, 0xF3, 0xC)),
            (THREAD, descriptor(self.teb() as u32, 0xFFF, 0xF3, 4)),
        ] {
            self.uc.mem_write(table + (selector & !7), &entry)?;
        }
        // Unicorn takes a selector, a base at byte 8, a limit at byte 16 and flags
        let mut register = [0; 24];
        register[8..16].copy_from_slice(&table.to_le_bytes());
        register[16] = THREAD as u8 | 7;
        self.uc.reg_write_long(Reg::GDTR, &register)?;

        // No thunk has a result yet, so what the return takes off the stack can be there
        let (sp, back) = (self.slot(0), self.return_address(false));
        let word = self.word();
        let frame = [back, code, 0x202, sp, DATA].map(u64::to_le_bytes);
        let frame: Vec<u8> = frame.iter().flat_map(|raw| &raw[..word]).copied().collect();
        self.uc.mem_write(sp, &frame)?;
        if self.x64 {
            self.uc.reg_write(Reg::RSP, sp)?;
        } else {
            // Until it gets a segment, the stack has 16-bit addresses
            self.uc.reg_write(Reg::SS, SYSTEM_DATA)?;
            self.uc.reg_write(Reg::ESP, sp)?;
        }
        self.run_harness(self.at + THUNKS + LEAVE, back)
    }

    fn set_registers(&mut self, fpcw: u16) -> std::result::Result<(), uc_error> {
        self.leave_ring_0()?;
        let teb = self.teb();
        let uc = &mut self.uc;
        if self.x64 {
            uc.reg_write(Reg::GS_BASE, teb)?;
            for reg in [
                Reg::RAX,
                Reg::RCX,
                Reg::RDX,
                Reg::R8,
                Reg::R9,
                Reg::R10,
                Reg::R11,
            ] {
                uc.reg_write(reg, JUNK)?;
            }
        } else {
            // fs needs a descriptor, because a base written straight to it is lost when the code saves and loads fs
            for (reg, selector) in [
                (Reg::DS, DATA),
                (Reg::ES, DATA),
                (Reg::GS, DATA),
                (Reg::FS, THREAD),
            ] {
                uc.reg_write(reg, selector)?;
            }
            for reg in [Reg::EAX, Reg::ECX, Reg::EDX] {
                uc.reg_write(reg, JUNK & 0xFFFF_FFFF)?;
            }
        }
        for (reg, value) in crate::run::preserved(self.x64) {
            uc.reg_write(*reg, *value)?;
        }
        for (index, reg) in crate::run::vectors(self.x64).iter().enumerate() {
            uc.reg_write_long(*reg, &crate::run::vector_value(index))?;
        }
        uc.reg_write(Reg::EFLAGS, 0x202)?;
        uc.reg_write(Reg::MXCSR, 0x1F80)?;
        // Without this, the control word is 0, which turns into single precision when the code loads it back
        uc.reg_write(Reg::FPCW, fpcw.into())?;
        uc.reg_write(Reg::FPTAG, 0xFFFF)
    }

    // Memory

    fn image(&self) -> Range<u64> {
        self.base..self.base + self.size
    }

    /// Reads memory that the harness or the image has.
    pub(crate) fn peek(&self, at: u64, into: &mut [u8]) -> Result<()> {
        let fits = at.checked_add(into.len() as u64).is_some();
        if fits && self.uc.mem_read(at, into).is_ok() {
            return Ok(());
        }
        Err(self.unmapped(at, into.len() as u64))
    }

    fn unmapped(&self, at: u64, size: u64) -> Error {
        let import = self.unanswered(at).map(|import| {
            let (name, slot) = (import_name(import), import.slot);
            format!(", they stand for the import {name}, which has its pointer at {slot:#x}")
        });
        Error::Refused(format!(
            "{size:#x} bytes at {at:#x} are not all mapped{}",
            import.unwrap_or_default()
        ))
    }

    /// The same for memory that `bring` was asked for, with what the process answered.
    fn not_brought(&self, at: u64, size: u64) -> Error {
        let e = self.unmapped(at, size);
        match self.why_not_brought() {
            Some(why) => Error::Refused(format!("{e}, {why}")),
            None => e,
        }
    }

    /// Reads memory that may still be only in the process.
    pub(crate) fn fetch(&mut self, at: u64, into: &mut [u8]) -> Result<()> {
        let size = into.len() as u64;
        match self.peek(at, into) {
            Err(_) if self.bring(at, size) => self.peek(at, into),
            Err(_) => Err(self.not_brought(at, size)),
            done => done,
        }
    }

    fn bring(&mut self, at: u64, size: u64) -> bool {
        bring(&mut self.uc, at, size)
    }

    /// Reads a block for the client, also what is still only in the process.
    pub fn bring_and_read(&mut self, at: u64, size: u64) -> Result<Vec<u8>> {
        let few = (1..=MAX_READ).contains(&size);
        if few && self.live().is_some() && !self.bring(at, size) {
            return Err(self.not_brought(at, size));
        }
        self.read(at, size)
    }

    pub fn read(&self, at: u64, size: u64) -> Result<Vec<u8>> {
        if size > MAX_READ {
            return Err(Error::Refused(format!(
                "one read takes at most {} MiB",
                MAX_READ >> 20
            )));
        }
        // The end is checked before the buffer exists
        if size > 0 {
            let last = at.checked_add(size - 1).unwrap_or(at);
            self.peek(at, &mut [0])
                .and_then(|()| self.peek(last, &mut [0]))
                .map_err(|_| self.unmapped(at, size))?;
        }
        let mut data = vec![0; size as usize];
        self.peek(at, &mut data)?;
        Ok(data)
    }

    /// Writes to any memory for the client. What the program can't write goes back with a state as well.
    pub fn write(&mut self, at: u64, data: &[u8]) -> Result<()> {
        let image = self.image();
        let end = at.saturating_add(data.len() as u64);
        let pages = at.max(image.start) & !(PAGE - 1)..end.min(image.end).next_multiple_of(PAGE);
        if at < end && !pages.is_empty() {
            self.add_to_states(pages)?;
        }
        self.poke(at, data)
    }

    /// Writes for the harness, which doesn't ask what the program can do.
    pub(crate) fn poke(&mut self, at: u64, data: &[u8]) -> Result<()> {
        let size = data.len() as u64;
        let end = at
            .checked_add(size)
            .ok_or_else(|| self.unmapped(at, size))?;
        for page in self.uc.get_data().pages.with_code(&(at..end)) {
            let common = page.max(at)..end.min(page + PAGE);
            let [from, to] = [common.start, common.end].map(|p| (p - at) as usize);
            let mut now = [0; PAGE as usize];
            let now = &mut now[..to - from];
            self.peek(common.start, now)?;
            if *now != data[from..to] {
                self.forget_code(page).map_err(engine_failed)?;
            }
        }
        self.uc.get_data().uses_stack(at..end);
        if self.uc.mem_write(at, data).is_ok()
            || self.bring(at, size) && self.uc.mem_write(at, data).is_ok()
        {
            return Ok(());
        }
        Err(self.not_brought(at, size))
    }

    /// Makes the stack the same for every call of the client.
    pub(crate) fn clean_stack(&mut self) -> Result<()> {
        let used = self.uc.get_data().used_stack();
        for page in used.clone().step_by(PAGE as usize) {
            self.poke(page, &UNWRITTEN)?;
        }
        if length(&used) > KEPT_STACK * PAGE {
            self.uc.get_data().ask_for_stack();
        }
        Ok(())
    }

    /// Drops what the emulator translated from a page, which gets other bytes. The emulator doesn't see the writes
    /// that come from here.
    fn forget_code(&mut self, page: u64) -> std::result::Result<(), uc_error> {
        let range = page..page + PAGE;
        self.uc.ctl_remove_cache(range.start, range.end)?;
        self.uc.get_data().pages.forget(&range);
        Ok(())
    }

    pub fn read_word(&self, at: u64) -> Result<u64> {
        let mut raw = [0; 8];
        self.peek(at, &mut raw[..self.word()])?;
        Ok(u64::from_le_bytes(raw))
    }

    fn write_word(&mut self, at: u64, value: u64) -> Result<()> {
        self.poke(at, &value.to_le_bytes()[..self.word()])
    }

    /// A zeroed block of the harness heap.
    pub fn alloc(&mut self, size: u64, name: Option<&str>, align: u64) -> Result<u64> {
        self.alloc_after(0, size, name, align)
    }

    /// A block with room in front of it, which is not a part of it.
    fn alloc_after(&mut self, room: u64, size: u64, name: Option<&str>, align: u64) -> Result<u64> {
        if !align.is_power_of_two() || align > MAX_ALIGN {
            return Err(Error::Refused(format!(
                "alignment {align} is not a power of two up to 1 MiB"
            )));
        }
        if self.blocks.len() == MAX_BLOCKS {
            return Err(Error::Refused(format!(
                "there are already {MAX_BLOCKS} blocks in the harness heap"
            )));
        }
        let name = name.map(checked_name).transpose()?;
        let start = (self.top + room).next_multiple_of(align);
        let end = start
            .checked_add(size.max(1))
            .filter(|end| *end <= self.heap_end);
        let Some(end) = end else {
            let left = self.heap_end.saturating_sub(start);
            return Err(Error::Refused(format!(
                "the harness heap has {left} bytes left and {size} were asked for, raise --heap"
            )));
        };
        // The program can have written past the last block
        let mut at = self.top;
        while at < end.min(self.mapped) {
            let next = (at + PIECE as u64).min(end).min(self.mapped);
            self.poke(at, &ZEROS[..(next - at) as usize])?;
            at = next;
        }
        if end > self.mapped {
            self.grow_heap(end)?;
        }
        self.top = end;
        let order = self.blocks.len() + self.labels.len();
        Rc::make_mut(&mut self.blocks).push(Region {
            start,
            size,
            name,
            order,
        });
        Ok(start)
    }

    /// Names a block that already exists.
    pub fn label(&mut self, start: u64, size: u64, name: &str) -> Result<()> {
        if self.labels.len() == MAX_LABELS {
            return Err(Error::Refused(format!(
                "there are already {MAX_LABELS} labels"
            )));
        }
        let (name, order) = (
            Some(checked_name(name)?),
            self.blocks.len() + self.labels.len(),
        );
        Rc::make_mut(&mut self.labels).push(Region {
            start,
            size,
            name,
            order,
        });
        Ok(())
    }

    /// Ranges that have a name, for the list of reads.
    pub(crate) fn named_ranges(&self) -> Vec<Range<u64>> {
        let range = |r: &Region| r.start..r.start.saturating_add(r.size);
        let mut ranges: Vec<_> = self.blocks.iter().chain(&*self.labels).map(range).collect();
        image::merge(&mut ranges);
        ranges
    }

    pub(crate) fn region_count(&self) -> usize {
        self.blocks.len() + self.labels.len()
    }

    fn region(&self, at: u64) -> Option<&Region> {
        let after = self.blocks.partition_point(|r| r.start <= at);
        let block = after
            .checked_sub(1)
            .and_then(|i| self.blocks.get(i))
            .filter(|r| r.contains(at));
        let label = self.labels.iter().find(|r| r.contains(at));
        block.into_iter().chain(label).min_by_key(|r| r.order)
    }

    /// The nearest named function at or before an address, in the same section of the image. The last one of the code
    /// says nothing about a global.
    pub(crate) fn function(&self, at: u64) -> Option<(u64, &str)> {
        let (start, name) = self.names.range(..=at).next_back()?;
        let section = |at: u64| self.sections.partition_point(|start| *start <= at);
        (section(*start) == section(at)).then_some((*start, name))
    }

    /// An address with the block or the function that holds it.
    pub fn place_name(&self, at: u64) -> String {
        if let Some(region) = self.region(at) {
            let name = match &region.name {
                Some(name) => name.to_string(),
                None => format!("mem{}", region.order),
            };
            let offset = at - region.start;
            return if offset == 0 {
                name
            } else {
                format!("{name}+{offset:#x}")
            };
        }
        if let Some(name) = self.stands_for(at) {
            return format!("{at:#x} {name}");
        }
        match self.function(at) {
            Some((start, name)) if self.image().contains(&at) && at - start < 0x1_0000 => {
                format!("{at:#x} {name}+{:#x}", at - start)
            }
            _ => match self.live().and_then(|live| live.place_name(at)) {
                Some(module) => format!("{at:#x} {module}"),
                None => format!("{at:#x}"),
            },
        }
    }

    /// The import or the function that an address of the harness stands for.
    fn stands_for(&self, at: u64) -> Option<String> {
        if let Some(import) = self.unanswered(at) {
            return Some(import_name(import));
        }
        let index = at.checked_sub(self.at + THUNKS)? / THUNK;
        match index.checked_sub(THUNK_AREA / THUNK) {
            // The first one belongs to the harness itself
            None => {
                let thunk = self
                    .thunks
                    .iter()
                    .skip(1)
                    .nth(index.checked_sub(1)? as usize)?;
                Some(thunk.name.to_string())
            }
            Some(stub) => {
                let mut stubs = self.stubs.iter();
                let (place, _) = stubs.find(|(_, index)| **index as u64 == stub)?;
                Some(self.replaced_name(*place))
            }
        }
    }

    /// The import that has its pointer at an address, or the function that starts there.
    fn replaced_name(&self, at: u64) -> String {
        match self.imports.iter().find(|i| i.slot == at) {
            Some(import) => import_name(import),
            None => self.place_name(at),
        }
    }

    /// Every address with a name, first with the one that messages use. The others are exports of the same address.
    pub fn names(&self) -> Vec<(u64, &str)> {
        let used = self.names.iter().map(|(at, name)| (*at, name.as_str()));
        let exported = self.exports.iter().map(|(at, name)| (*at, name.as_str()));
        let others = exported.filter(|(at, name)| self.names.get(at).is_some_and(|n| n != name));
        used.chain(others).collect()
    }

    /// The address that a text stands for, a number or a name, with an offset after it or not.
    pub fn address(&self, text: &str) -> Result<u64> {
        let place = |text| integer(text).or_else(|_| self.named(text));
        // The whole text first, since a name of C++ can have this sign, as `operator+` does
        place(text).or_else(|e| {
            let split = text.rsplit_once('+');
            match split.map(|(name, offset)| (name, integer(offset))) {
                Some((name, Ok(offset))) => Ok(place(name)?.wrapping_add(offset)),
                _ => Err(e),
            }
        })
    }

    /// The function to replace that a text stands for, an import as `dll!name` or an address.
    pub fn target(&self, text: &str) -> Result<Target> {
        match self.import_slots(text) {
            Ok(_) => Ok(text.into()),
            Err(_) => self.address(text).map(Target::Address),
        }
    }

    /// The address that has a name, in the file or in the options.
    fn named(&self, name: &str) -> Result<u64> {
        let all = self.by_name.get_or_init(|| {
            let names = self.names().into_iter();
            let mut all: Vec<_> = names.map(|(at, name)| (name.to_string(), at)).collect();
            all.sort_unstable();
            all.dedup();
            all
        });
        let first = all.partition_point(|(other, _)| other.as_str() < name);
        let mut found = all[first..].iter().take_while(|(other, _)| other == name);
        let text = match (found.next(), found.next()) {
            (Some((_, at)), None) => return Ok(*at),
            (Some((_, at)), Some((_, other))) => {
                format!("{name} is at {at:#x} and at {other:#x}, give one of the addresses")
            }
            (None, _) => self.unnamed(name),
        };
        Err(Error::Refused(text))
    }

    /// Why no address has a name, which can be the one of an import.
    fn unnamed(&self, name: &str) -> String {
        match self.import_slots(name) {
            Ok((slots, _)) => {
                return format!(
                    "{name} is an import, and the file only has its slot, at {:#x}",
                    slots[0]
                );
            }
            Err(e) if name.contains('!') => return e.to_string(),
            Err(_) => {}
        }
        let bare = name.rsplit_once('@').map_or(name, |(bare, _)| bare);
        let same = |i: &&Import| i.name == name || i.name == bare;
        match self.imports.iter().find(same) {
            Some(import) => format!(
                "no address is called {name}, which the file imports as {}",
                import_name(import)
            ),
            None => format!(
                "no address is called {name}, which has to be a number, an export of the file or a name of --names"
            ),
        }
    }

    /// Name of each import, as `dll!function` with the DLL in lowercase, and the address of its slot.
    pub fn import_names(&self) -> Vec<(String, u64)> {
        let mut seen = HashSet::new();
        let all = self.imports.iter().map(|i| (import_name(i), i.slot));
        all.filter(|(name, _)| seen.insert(name.clone())).collect()
    }

    // Replacing functions

    pub(crate) fn slot(&self, thunk: usize) -> u64 {
        self.at + SLOTS + thunk as u64 * SLOT
    }

    /// Machine code that returns the value of a slot the way the convention expects. A stub counts its calls,
    /// and a handler starts with a `nop`, where the run stops to answer it.
    fn thunk_code(&self, at: u64, slot: u64, ret: Ret, pops: u16, counts: bool) -> Vec<u8> {
        let mut code = Vec::with_capacity(THUNK as usize);
        let x64 = self.x64;
        let access = |code: &mut Vec<u8>, opcode: &[u8], place: u64| {
            code.extend(opcode);
            let next = at + code.len() as u64 + 4;
            let operand = if x64 { place.wrapping_sub(next) } else { place };
            code.extend((operand as u32).to_le_bytes());
        };
        if counts {
            access(&mut code, &[0xFF, 0x05], slot + 8);
        } else {
            code.push(0x90);
        }
        let load: &[u8] = match (x64, ret) {
            (true, Ret::F32) => &[0xF3, 0x0F, 0x10, 0x05],
            (true, Ret::F64) => &[0xF2, 0x0F, 0x10, 0x05],
            (true, _) => &[0x48, 0x8B, 0x05],
            (false, Ret::F32 | Ret::F64) => &[0xDD, 0x05],
            (false, _) => &[0xA1],
        };
        access(&mut code, load, slot);
        if !x64 && ret.is_wide() {
            access(&mut code, &[0x8B, 0x15], slot + 4);
        }
        if x64 || pops == 0 {
            code.push(0xC3);
        } else {
            code.push(0xC2);
            code.extend(pops.to_le_bytes());
        }
        code
    }

    /// Puts a result where the code of a thunk loads it from. A float comes as its own bits.
    pub(crate) fn set_result(&mut self, thunk: usize, ret: Ret, value: u64) -> Result<()> {
        let wide = !self.x64 && ret == Ret::F32;
        let value = if wide {
            f64::from(f32::from_bits(value as u32)).to_bits()
        } else {
            value
        };
        self.poke(self.slot(thunk), &value.to_le_bytes())
    }

    /// Refuses an integer that is too large for its type, which the code would get as another one.
    pub(crate) fn check_result(&self, ret: Ret, value: u64) -> Result<()> {
        let bits = match ret {
            Ret::Int => self.bits(),
            Ret::Sized { bits, .. } => bits,
            Ret::F32 | Ret::F64 => return Ok(()),
        };
        // A negative one comes in two's complement
        if bits == 64 || (-1 << (bits - 1)..1 << bits).contains(&value.cast_signed()) {
            return Ok(());
        }
        Err(Error::Refused(format!(
            "{value:#x} doesn't fit in a result of {bits} bits"
        )))
    }

    /// Adds a thunk, or changes the one that `place` already has.
    fn add_thunk(&mut self, place: Option<u64>, thunk: Thunk, pops: u16) -> Result<u64> {
        let old = place.and_then(|p| self.replaced.get(&p)).copied();
        let index = old
            .filter(|i| !self.waiting.contains(i))
            .unwrap_or(self.thunks.len());
        if index as u64 == THUNK_AREA / THUNK {
            return Err(Error::Refused(format!(
                "there are already {index} handlers"
            )));
        }
        let at = self.at + THUNKS + index as u64 * THUNK;
        let code = self.thunk_code(at, self.slot(index), thunk.ret, pops, false);
        self.poke(at, &code)?;
        match self.thunks.get_mut(index) {
            Some(old) => *old = thunk,
            None => self.thunks.push(thunk),
        }
        if let Some(place) = place {
            self.replaced.insert(place, index);
        }
        Ok(at)
    }

    /// Address that runs a built-in function, by name or by `dll!name`. In 32 bits it removes the arguments that the
    /// real one does, unless the caller says how many bytes. With a process, `EncodePointer` and `DecodePointer` are the
    /// ones of its `ntdll.dll`, which has them under these names.
    pub fn builtin(&mut self, name: &str, pops: Option<u16>) -> Result<u64> {
        let builtin = named_builtin(name, self.runtime)?;
        if let Some((name, live)) = secret_name(name).zip(self.live()) {
            let own = builtin.pops();
            if !self.x64 && pops.is_some_and(|pops| pops != own) {
                return Err(Error::Refused(format!(
                    "with a process, {name} is the one that it has, which removes {own} bytes of arguments"
                )));
            }
            let time = duration(self.limits.seconds);
            let real = format!("Rtl{name}");
            let found = live.process.system_function(&real, self.x64, time);
            return found.map_err(|e| Error::Refused(format!("{name} {ONLY_THERE}, and {e}")));
        }
        let pops = pops.unwrap_or(builtin.pops());
        self.add_thunk(None, builtin_thunk(name, builtin), pops)
    }

    /// Address that asks the client when the code calls it, for a function pointer in a structure.
    pub fn callback(&mut self, handler: u64, ret: Ret, pops: u16) -> Result<u64> {
        let name = format!("callback {handler}").into();
        self.add_thunk(
            None,
            Thunk {
                name,
                action: Action::Client(handler),
                ret,
            },
            pops,
        )
    }

    /// The places to change to replace a function, and the bytes of arguments that it removes, which are those of
    /// `new` when nothing else says it.
    fn resolve(
        &self,
        target: &Target,
        pops: Option<u16>,
        new: Option<u16>,
    ) -> Result<(Vec<u64>, u16)> {
        let name = match target {
            Target::Address(at) => {
                if self.in_harness(*at) || self.unanswered(*at).is_some() {
                    return Err(Error::Refused(format!(
                        "{at:#x} is code of the harness, replace an import by its name, as in dll!name"
                    )));
                }
                let pops = self.pops(*at, pops).or_else(|e| new.ok_or(e))?;
                return Ok((vec![*at], pops));
            }
            Target::Import(name) => name,
        };
        let (slots, size) = self.import_slots(name)?;
        let pops = if self.x64 {
            Some(0)
        } else {
            pops.or(size).or(new)
        };
        // A wrong guess here moves the stack of the caller, and what fails is far from the cause
        let pops = pops.ok_or_else(|| {
            Error::Refused(format!(
                "say how many bytes of arguments {name} removes, as in {name}@8, or {name}@0 when its caller does it"
            ))
        })?;
        Ok((slots, pops))
    }

    /// The slots of an import, and the bytes of arguments that it removes when the name or the DLL says it.
    fn import_slots(&self, name: &str) -> Result<(Vec<u64>, Option<u16>)> {
        let (dll, function) = name.split_once('!').unwrap_or(("", name));
        let dll = &dll.to_lowercase();
        let sized = function
            .rsplit_once('@')
            .and_then(|(name, size)| Some((name, size.parse().ok()?)));
        // An import can have the number in its own name
        let names = [Some(function), sized.map(|(name, _)| name)];
        let named = |is_same: fn(&str, &str) -> bool| {
            names.into_iter().flatten().map(move |name| {
                let imports = self.imports.iter();
                let same = |i: &&Import| i.dll == *dll && is_same(&i.name, name);
                imports.filter(same).collect::<Vec<_>>()
            })
        };
        // Two names of C++ can differ only in their case
        let found = named(|a, b| a == b)
            .chain(named(str::eq_ignore_ascii_case))
            .find(|found| !found.is_empty())
            .unwrap_or_default();
        let Some(first) = found.first() else {
            return Err(Error::Refused(format!("the file doesn't import {name}")));
        };
        if let Some(other) = found.iter().find(|i| i.name != first.name) {
            let [first, other] = [first, other].map(|i| import_name(i));
            return Err(Error::Refused(format!(
                "{name} can be {first} or {other}, write it as the file does"
            )));
        }
        let size = sized
            .map(|(_, size)| size)
            .or_else(|| libc::pops(&first.dll, &first.name));
        Ok((found.iter().map(|i| i.slot).collect(), size))
    }

    /// Sends the calls to a function or to an import to other code.
    fn redirect_all(&mut self, target: &Target, places: &[u64], to: u64) -> Result<()> {
        let word = self.word();
        places.iter().try_for_each(|place| match target {
            Target::Address(_) => self.redirect(*place, to),
            Target::Import(_) => {
                if let Some(first) = self.loaded.get(place) {
                    self.given.insert(*first, to);
                }
                self.replace(*place, &to.to_le_bytes()[..word])
            }
        })
    }

    /// Writes what sends calls to other code, which stays there.
    fn replace(&mut self, at: u64, code: &[u8]) -> Result<()> {
        if self.live().is_some() {
            self.replacements.insert(at, code.into());
        }
        self.write_everywhere(at, code)
    }

    /// Writes in the saved states as well, so going back to one keeps it.
    fn write_everywhere(&mut self, at: u64, code: &[u8]) -> Result<()> {
        self.poke(at, code)?;
        for snapshot in self.snapshots.values_mut() {
            for (start, raw) in &mut snapshot.parts {
                overwrite(*start, raw, at, code);
            }
            let pages = at & !(PAGE - 1)..at + code.len() as u64;
            for (start, raw) in snapshot.pages.range_mut(pages) {
                overwrite(*start, raw, at, code);
            }
        }
        if let Some(live) = self.live() {
            live.replace(at, code);
        }
        Ok(())
    }

    /// Asks the client instead of running a function or an import.
    pub fn on(
        &mut self,
        target: impl Into<Target>,
        handler: u64,
        ret: Ret,
        pops: Option<u16>,
    ) -> Result<()> {
        let target = target.into();
        let (places, pops) = self.resolve(&target, pops, None)?;
        let name = places.first().map(|at| self.replaced_name(*at));
        let thunk = Thunk {
            name: name.unwrap_or_default().into(),
            action: Action::Client(handler),
            ret,
        };
        let at = self.add_thunk(places.first().copied(), thunk, pops)?;
        self.redirect_all(&target, &places, at)
    }

    /// Runs a built-in function instead of another, such as one of a C library that is inside the file and that
    /// nothing started.
    pub fn on_builtin(
        &mut self,
        target: impl Into<Target>,
        name: &str,
        pops: Option<u16>,
    ) -> Result<()> {
        let (target, builtin) = (target.into(), named_builtin(name, self.runtime)?);
        if let Some((name, _)) = secret_name(name).zip(self.live()) {
            return Err(Error::Refused(format!(
                "{name} {ONLY_THERE}, so it can't replace another function. callback gives the address of the one of the process"
            )));
        }
        let (places, pops) = self.resolve(&target, pops, Some(builtin.pops()))?;
        let thunk = builtin_thunk(name, builtin);
        let at = self.add_thunk(places.first().copied(), thunk, pops)?;
        self.redirect_all(&target, &places, at)
    }

    /// Makes a function or an import return a constant. It runs as machine code and counts its calls.
    pub fn stub(
        &mut self,
        target: impl Into<Target>,
        value: u64,
        ret: Ret,
        pops: Option<u16>,
    ) -> Result<()> {
        let target = target.into();
        self.check_result(ret, value)?;
        let (places, pops) = self.resolve(&target, pops, None)?;
        let Some(first) = places.first() else {
            return Ok(());
        };
        let index = self.stubs.get(first).copied().unwrap_or(self.stubs.len());
        let room = (THUNK_AREA / THUNK) as usize;
        if index == room {
            return Err(Error::Refused(format!("there are already {room} stubs")));
        }
        let (at, slot) = (
            self.at + STUBS + index as u64 * THUNK,
            self.slot(room + index),
        );
        let code = self.thunk_code(at, slot, ret, pops, true);
        self.poke(at, &code)?;
        self.set_result(room + index, ret, value)?;
        self.poke(slot + 8, &[0; 8])?;
        self.redirect_all(&target, &places, at)?;
        self.stubs.insert(*first, index);
        Ok(())
    }

    /// How many times the code called a function that `stub` replaced.
    pub fn stub_calls(&self, target: impl Into<Target>) -> Result<u32> {
        let target = target.into();
        let place = match &target {
            Target::Address(at) => Some(*at),
            Target::Import(name) => self.import_slots(name)?.0.first().copied(),
        };
        match place.and_then(|at| self.stubs.get(&at)) {
            Some(index) => self.stub_count(*index),
            None => Err(Error::Refused(format!("{target} has no stub"))),
        }
    }

    fn stub_count(&self, index: usize) -> Result<u32> {
        let mut count = [0; 4];
        self.peek(
            self.slot((THUNK_AREA / THUNK) as usize + index) + 8,
            &mut count,
        )?;
        Ok(u32::from_le_bytes(count))
    }

    /// Name of each function that `stub` replaced, and how many times the code called it.
    pub fn stubbed(&self) -> Result<Vec<(String, u32)>> {
        self.stubs
            .iter()
            .map(|(at, index)| Ok((self.replaced_name(*at), self.stub_count(*index)?)))
            .collect()
    }

    /// Makes a function jump to a thunk. One that is shorter than the jump, or too far as another module of a process
    /// can be, gets an `int3`, and the run goes on at the thunk after it stops there.
    fn redirect(&mut self, target: u64, thunk: u64) -> Result<()> {
        let distance = thunk.wrapping_sub(target).wrapping_sub(JUMP as u64);
        let far = self.x64 && i32::try_from(distance as i64).is_err();
        if far || self.short.contains_key(&target) || !self.has_room(target) {
            self.replace(target, &[0xCC])?;
            self.short.insert(target, thunk);
            return Ok(());
        }
        let mut code = [0xE9; JUMP];
        code[1..].copy_from_slice(&(distance as u32).to_le_bytes());
        self.replace(target, &code)
    }

    /// Whether a jump fits in a function, or in the padding after it.
    fn has_room(&self, target: u64) -> bool {
        // What starts there isn't padding, even when it is an `int3` that was written here
        let is_start = |at: u64| {
            self.names.contains_key(&at)
                || self.replaced.contains_key(&at)
                || self.stubs.contains_key(&at)
        };
        if (1..JUMP as u64).any(|n| is_start(target.wrapping_add(n))) {
            return false;
        }
        let raw = code_at(&self.uc, target, JUMP + 15);
        let mut decoder = Decoder::with_ip(self.bits(), &raw, target, DecoderOptions::NONE);
        while decoder.position() < JUMP {
            if !decoder.can_decode() {
                return false;
            }
            let goes_on = matches!(
                decoder.decode().flow_control(),
                FlowControl::Next
                    | FlowControl::Call
                    | FlowControl::IndirectCall
                    | FlowControl::ConditionalBranch
            );
            if !goes_on {
                let after = raw.get(decoder.position()..JUMP).unwrap_or_default();
                return raw.len() >= JUMP && after.iter().all(|b| matches!(b, 0x90 | 0xCC));
            }
        }
        true
    }

    fn pops(&self, target: u64, given: Option<u16>) -> Result<u16> {
        match given {
            _ if self.x64 => Ok(0),
            Some(pops) => Ok(pops),
            None => self.callee_pops(target),
        }
    }

    /// Bytes of arguments that a 32-bit function removes, from a `ret` that its own code reaches.
    fn callee_pops(&self, target: u64) -> Result<u16> {
        let (mut seen, mut todo) = (HashSet::new(), vec![target]);
        while let Some(mut at) = todo.pop() {
            while seen.len() < 4000 && seen.insert(at) {
                at = self.short.get(&at).copied().unwrap_or(at);
                let raw = code_at(&self.uc, at, 15);
                let i = Decoder::with_ip(self.bits(), &raw, at, DecoderOptions::NONE).decode();
                match i.flow_control() {
                    _ if i.is_invalid() => break,
                    FlowControl::Return if matches!(i.code(), Code::Retnd | Code::Retnd_imm16) => {
                        return Ok(if i.op_count() == 0 {
                            0
                        } else {
                            i.immediate16()
                        });
                    }
                    FlowControl::UnconditionalBranch if i.op0_kind() == OpKind::NearBranch32 => {
                        todo.push(i.near_branch_target());
                        break;
                    }
                    FlowControl::ConditionalBranch => todo.push(i.near_branch_target()),
                    // This one is a test of the overflow flag, and nothing comes back from the others
                    FlowControl::Interrupt if i.mnemonic() == Mnemonic::Into => {}
                    FlowControl::IndirectBranch
                    | FlowControl::Return
                    | FlowControl::Interrupt
                    | FlowControl::Exception => break,
                    _ => {}
                }
                at = i.next_ip();
            }
        }
        Err(Error::Refused(format!(
            "no ret found from {target:#x}, pass pops"
        )))
    }

    // The code of the process

    /// Runs the code of the file or the one that the process has now, over the same data. A replaced function stays
    /// replaced, and any other change that was written over the code goes away, also in the saved states. Code that the
    /// program can write only comes from the process, so it stays as it is with the one of the file, and with the one of
    /// the process it comes again with the variables that are among it.
    pub fn use_code(&mut self, from: CodeFrom) -> Result<()> {
        let Some(live) = self.live() else {
            return Err(no_process());
        };
        if !self.waiting.is_empty() {
            return Err(Error::Refused(
                "the code can't be switched while a handler is running".into(),
            ));
        }
        let mut code = Vec::new();
        for part in &self.code {
            if part.runs {
                code.push((part.at, part.raw.clone()));
            } else if from == CodeFrom::Live {
                // What isn't here yet comes later, as the process has it then
                for (start, raw) in live.pages() {
                    let end = start + raw.len() as u64;
                    let here = start.max(part.at)..end.min(part.range().end);
                    if !here.is_empty() {
                        code.push((here.start, vec![0; length(&here) as usize]));
                    }
                }
            }
        }
        for (at, raw) in &mut code {
            if from == CodeFrom::Live {
                live.process.read(*at, raw).map_err(refused)?;
            }
            for (place, replacement) in &self.replacements {
                overwrite(*at, raw, *place, replacement);
            }
        }
        code.iter()
            .try_for_each(|(at, raw)| self.write_everywhere(*at, raw))
    }

    /// What differs between the code of the file and the one that the process has now, up to `limit` changes.
    pub fn code_changes(&self, limit: usize) -> Result<Compared> {
        let live = self.live().ok_or_else(no_process)?;
        let code: Vec<_> = self
            .code
            .iter()
            .map(|part| (part.at, &part.raw[..]))
            .collect();
        let slots = diff::slots(&self.imports, self.x64);
        let time = duration(self.limits.seconds);
        diff::compare(live, &self.image(), self.bits(), &code, &slots, limit, time)
    }

    /// The destination of a jump of `code_changes`, for people to read.
    pub fn jump_place(&self, jump: &diff::Jump) -> String {
        jump.place(&self.image(), &self.names)
    }

    // State

    fn pages_of_process(&self) -> Vec<(u64, Rc<[u8]>)> {
        self.live().map(Live::pages).unwrap_or_default()
    }

    /// Pages of the process as a state has them, or as they came.
    fn saved_pages<'a>(
        saved: &'a BTreeMap<u64, Box<[u8]>>,
        came: &'a [(u64, Rc<[u8]>)],
    ) -> impl Iterator<Item = (u64, &'a [u8])> {
        let pages = came.iter().flat_map(|(start, raw)| {
            let starts = (*start..).step_by(PAGE as usize);
            starts.zip(raw.chunks(PAGE as usize))
        });
        pages.map(|(at, raw)| (at, saved.get(&at).map_or(raw, |saved| &saved[..])))
    }

    /// Saves what the program can write in the image, what the client wrote in the rest of it, the mapped part of the
    /// heap, the thread block and what changed in the pages of the process. The stack is the same at the start of every
    /// call.
    pub fn snapshot(&mut self) -> Result<u64> {
        let mut ranges = [&self.writable[..], &self.patched].concat();
        ranges.extend([self.heap()..self.mapped, self.teb()..self.teb() + TEB_STATE]);
        let regions = (self.region_count() * size_of::<Region>()) as u64;
        let (mut pages, mut now) = (BTreeMap::new(), [0; PAGE as usize]);
        for (at, raw) in Self::saved_pages(&BTreeMap::new(), &self.pages_of_process()) {
            self.peek(at, &mut now)?;
            if now[..] != *raw {
                pages.insert(at, Box::from(now));
            }
        }
        let bytes = regions + ranges.iter().map(length).sum::<u64>() + pages.len() as u64 * PAGE;
        self.charge(bytes, "a snapshot")?;
        let mut parts = Vec::with_capacity(ranges.len());
        for range in ranges {
            let mut raw = vec![0; length(&range) as usize];
            self.peek(range.start, &mut raw)?;
            parts.push((range.start, raw));
        }
        let id = self.next_snapshot;
        self.next_snapshot += 1;
        let (blocks, labels) = (Rc::clone(&self.blocks), Rc::clone(&self.labels));
        self.snapshots.insert(
            id,
            Snapshot {
                top: self.top,
                mapped: self.mapped,
                blocks,
                labels,
                parts,
                pages,
                bytes,
            },
        );
        Ok(id)
    }

    /// Goes back to a snapshot, which can be used again. A page of the process that came after it goes back to how it
    /// came.
    pub fn restore(&mut self, id: u64) -> Result<()> {
        let snapshot = self.snapshots.remove(&id).ok_or_else(|| no_snapshot(id))?;
        let result = self.restore_from(&snapshot);
        self.snapshots.insert(id, snapshot);
        result
    }

    fn restore_from(&mut self, snapshot: &Snapshot) -> Result<()> {
        // What the heap grew since then goes away, and is zeroed when it comes back
        let grown = snapshot.mapped..self.mapped;
        if !grown.is_empty() {
            self.uc
                .mem_unmap(grown.start, length(&grown))
                .map_err(engine_failed)?;
            self.uc.get_data().pages.forget(&grown);
        }
        self.map(self.mapped..snapshot.mapped)?;
        (self.top, self.mapped) = (snapshot.top, snapshot.mapped);
        self.blocks = Rc::clone(&snapshot.blocks);
        self.labels = Rc::clone(&snapshot.labels);
        let mut now = [0; PAGE as usize];
        for (at, raw) in Self::saved_pages(&snapshot.pages, &self.pages_of_process()) {
            self.peek(at, &mut now)?;
            if now[..] != *raw {
                self.poke(at, raw)?;
            }
        }
        snapshot
            .parts
            .iter()
            .try_for_each(|(at, raw)| self.poke(*at, raw))
    }

    pub fn forget(&mut self, id: u64) -> Result<()> {
        let snapshot = self.snapshots.remove(&id).ok_or_else(|| no_snapshot(id))?;
        self.uc.get_data().release(snapshot.bytes);
        Ok(())
    }

    /// Dwords that differ from a snapshot, up to `limit`, and whether there are more. Writes past the blocks count,
    /// and the blocks that came after the snapshot don't.
    pub fn changes(&self, id: u64, limit: usize) -> Result<(Vec<Change>, bool)> {
        let snapshot = self.snapshots.get(&id).ok_or_else(|| no_snapshot(id))?;
        let later = snapshot.top..self.top;
        let saved = snapshot.parts.iter().flat_map(|(start, raw)| {
            let pages = raw.chunks(PAGE as usize).enumerate();
            pages.map(move |(index, raw)| (start + index as u64 * PAGE, raw))
        });
        // The heap is zeroed when it grows
        let grown = (snapshot.mapped..self.mapped).step_by(PAGE as usize);
        let grown = grown.map(|at| (at, &ZEROS[..PAGE as usize]));
        let came = self.pages_of_process();
        let came = Self::saved_pages(&snapshot.pages, &came);
        let mut changes = Vec::new();
        let mut now = [0; PAGE as usize];
        for (page, saved) in saved.chain(grown).chain(came) {
            let now = &mut now[..saved.len()];
            if self.peek(page, now).is_err() {
                // It was smaller in the state that came back
                now.fill(0);
            }
            if now == saved {
                continue;
            }
            let dwords = saved.as_chunks().0.iter().zip(now.as_chunks().0);
            for (index, (old, new)) in dwords.enumerate() {
                let at = page + index as u64 * 4;
                if old == new || later.contains(&at) {
                    continue;
                }
                if changes.len() == limit {
                    return Ok((changes, true));
                }
                changes.push(Change {
                    at,
                    old: *old,
                    new: *new,
                });
            }
        }
        Ok((changes, false))
    }
}

fn named_builtin(name: &str, runtime: Runtime) -> Result<Builtin> {
    libc::named(name, runtime)
        .ok_or_else(|| Error::Refused(format!("there is no built-in function called {name}")))
}

/// The function in `name` or `dll!name`, when it is one that needs the secret of the process.
fn secret_name(name: &str) -> Option<&str> {
    let name = name.split_once('!').map_or(name, |(_, name)| name);
    WITH_SECRET.contains(&name).then_some(name)
}

fn builtin_thunk(name: &str, builtin: Builtin) -> Thunk {
    let ret = match builtin.returns() {
        Returns::Int => Ret::Int,
        Returns::F32 => Ret::F32,
        Returns::F64 => Ret::F64,
    };
    Thunk {
        name: name.into(),
        action: Action::Builtin(builtin),
        ret,
    }
}

fn no_snapshot(id: u64) -> Error {
    Error::Refused(format!("there is no snapshot {id}"))
}

fn checked_name(name: &str) -> Result<Box<str>> {
    if name.is_empty() || name.len() > MAX_LABEL || name.contains(image::is_hidden) {
        return Err(Error::Refused(format!(
            "a name has 1 to {MAX_LABEL} characters, all of them visible"
        )));
    }
    Ok(name.into())
}

pub(crate) fn import_name(import: &Import) -> String {
    format!("{}!{}", import.dll, import.name)
}

/// The arguments of a call to a built-in function, and the memory that it works on.
pub(crate) struct Frame<'a, 'c> {
    pub emu: &'a mut Emu,
    pub client: &'a mut Client<'c>,
    /// Address of the return address.
    pub sp: u64,
    /// Why a function of the program that this one called didn't return.
    pub error: Option<Error>,
}

impl Frame<'_, '_> {
    /// Stops a function that takes longer than the call has.
    fn check_time(&self) -> std::result::Result<(), Stop> {
        if self.emu.late() {
            return Err(Stop::Refused(
                "the time of the call ran out, raise --max-seconds".into(),
            ));
        }
        Ok(())
    }

    fn argument(&self, offset: u64) -> u64 {
        self.sp
            .wrapping_add(self.emu.word() as u64)
            .wrapping_add(offset)
    }

    fn stacked<const N: usize>(&mut self, offset: u64) -> std::result::Result<[u8; N], Stop> {
        let (mut raw, at) = ([0; N], self.argument(offset));
        self.emu
            .fetch(at, &mut raw)
            .map_err(|_| Stop::BadPointer(at))?;
        Ok(raw)
    }

    fn vector(&self, index: usize) -> std::result::Result<[u8; 8], Stop> {
        let low = self
            .emu
            .vector(index)
            .ok_or_else(|| Stop::Refused("an argument is missing".into()))?;
        Ok(low.to_le_bytes())
    }
}

impl Guest for Frame<'_, '_> {
    fn pointer_size(&self) -> usize {
        self.emu.word()
    }

    fn read(&mut self, at: u64, into: &mut [u8]) -> std::result::Result<(), Stop> {
        self.check_time()?;
        self.emu.fetch(at, into).map_err(|_| Stop::BadPointer(at))
    }

    fn write(&mut self, at: u64, from: &[u8]) -> std::result::Result<(), Stop> {
        self.check_time()?;
        // Its protection comes with it
        self.emu.bring(at, from.len() as u64);
        if !self.emu.can_write(at, from.len() as u64) {
            return Err(Stop::Refused(format!("{at:#x} is read-only")));
        }
        self.emu.poke(at, from).map_err(|_| Stop::BadPointer(at))
    }

    fn alloc(&mut self, size: u64) -> std::result::Result<u64, Stop> {
        // No program has half of its addresses free in one place
        if size >= image::address_limit(self.emu.x64) / 2 {
            return Ok(0);
        }
        let block = self.emu.alloc_after(BLOCK_HEADER, size, None, 16);
        block.map_err(|e| Stop::Refused(e.to_string()))
    }

    fn can_write(&self, at: u64, size: u64) -> std::result::Result<Option<bool>, Stop> {
        let Some(last) = at.checked_add(size.saturating_sub(1)) else {
            return Ok(None);
        };
        let here = |at| self.emu.peek(at, &mut [0]).is_ok();
        if self.emu.live().is_none() {
            let all = here(at) && here(last);
            return Ok(all.then(|| self.emu.can_write(at, 1)));
        }
        let holds = |missing: &[Range<u64>]| {
            let held = self.emu.holds(missing, &|| self.emu.late());
            held.map_err(|e| Stop::Refused(e.to_string()))
        };
        match holds(&self.emu.missing(at..=last))? {
            Holds::Nothing { .. } => Ok(None),
            Holds::Closed { at, why } => Err(Stop::Refused(format!(
                "the process closed the page at {at:#x}, so what it has can't be read ({why})"
            ))),
            Holds::Memory { .. } if here(at) => Ok(Some(self.emu.can_write(at, 1))),
            Holds::Memory { .. } => {
                let first = holds(&self.emu.missing(at..=at))?;
                Ok(Some(first == Holds::Memory { writable: true }))
            }
        }
    }

    fn unlock(&mut self, at: u64, size: u64) -> std::result::Result<(), Stop> {
        // The harness has memory that is always writable, and `unlock` only takes the one of the program
        let last = at.saturating_add(size.saturating_sub(1));
        let here = self.emu.live().is_none() || self.emu.missing(at..=last).is_empty();
        if here && self.emu.can_write(at, size) {
            return Ok(());
        }
        let unlocked = self.emu.unlock(at, size);
        unlocked.map_err(|e| Stop::Refused(e.to_string()))
    }

    fn int(&mut self, index: usize) -> std::result::Result<u64, Stop> {
        if self.emu.x64 && index < 4 {
            return Ok(self.emu.argument_register(index));
        }
        let at = self.argument((index as u64).saturating_mul(self.emu.word() as u64));
        let (mut raw, word) = ([0; 8], self.emu.word());
        let read = self.emu.fetch(at, &mut raw[..word]);
        read.map_err(|_| Stop::BadPointer(at))?;
        Ok(u64::from_le_bytes(raw))
    }

    fn f32(&mut self, index: usize) -> std::result::Result<f32, Stop> {
        if self.emu.x64 && index < 4 {
            let [a, b, c, d, ..] = self.vector(index)?;
            return Ok(f32::from_le_bytes([a, b, c, d]));
        }
        let offset = (index as u64).saturating_mul(self.emu.word() as u64);
        self.stacked(offset).map(f32::from_le_bytes)
    }

    fn f64(&mut self, index: usize) -> std::result::Result<f64, Stop> {
        if self.emu.x64 && index < 4 {
            return self.vector(index).map(f64::from_le_bytes);
        }
        self.stacked((index as u64).saturating_mul(8))
            .map(f64::from_le_bytes)
    }

    fn rest(&mut self, index: usize) -> std::result::Result<u64, Stop> {
        if self.emu.x64 {
            // The caller leaves room next to the stacked arguments for the four that come in registers
            for register in 0..4 {
                let (at, value) = (self.argument(register * 8), self.int(register as usize)?);
                self.write(at, &value.to_le_bytes())?;
            }
        }
        Ok(self.argument((index as u64).saturating_mul(self.emu.word() as u64)))
    }

    fn seed(&self) -> u64 {
        self.emu.teb() + SEED
    }

    fn thread_block(&self) -> u64 {
        self.emu.teb()
    }

    fn knows_thread_slots(&self) -> std::result::Result<(), Stop> {
        match self.emu.slots_unknown {
            None => Ok(()),
            Some(why) => Err(Stop::Refused(format!(
                "the thread slots that the process uses aren't known, {why}"
            ))),
        }
    }

    fn print_options(&mut self) -> std::result::Result<u64, Stop> {
        let Some(at) = self.emu.print_options else {
            return Ok(libc::PRINT_OPTIONS);
        };
        let mut options = [0; 8];
        self.read(at, &mut options)?;
        Ok(u64::from_le_bytes(options))
    }

    /// `fegetround` only looks at `mxcsr` in 64 bits. In 32 bits it also looks at the x87, and says toward zero when the
    /// two don't agree.
    fn rounding(&self) -> u8 {
        let mode = |reg, bit: u32| self.emu.uc.reg_read(reg).unwrap_or(0) >> bit & 3;
        let sse = mode(Reg::MXCSR, 13);
        if self.emu.x64 || mode(Reg::FPCW, 10) == sse {
            sse as u8
        } else {
            3
        }
    }

    fn call(&mut self, function: u64, args: &[u64]) -> std::result::Result<u64, Stop> {
        let args: Vec<_> = args.iter().copied().map(Arg::Int).collect();
        // The program can give the address that an import had, and it gets what replaced the import
        let replaced = self.emu.given.get(&function);
        let call = Call {
            addr: replaced.copied().unwrap_or(function),
            this: None,
            args: &args,
            conv: Some(Conv::Cdecl),
            ret: Ret::Int,
            // What is left of the outer call
            instructions: u64::MAX,
            seconds: f64::MAX,
            trace: false,
            reads: false,
        };
        self.emu.stop_clock();
        let result = self.emu.call(&call, self.client);
        self.emu.start_clock();
        result.map(|returned| returned.value).map_err(|e| {
            self.error = Some(e);
            Stop::Refused("a function that it called didn't return".into())
        })
    }
}

/// The bits of a result, as wide as its own type.
pub(crate) fn value_bits(value: &Value) -> u64 {
    match value {
        Value::Int(v) => *v,
        Value::F32(v) => v.to_bits().into(),
        Value::F64(v) => v.to_bits(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_code_of_the_image_reaches_the_whole_harness() {
        // Only the start of the harness would be within reach after this image
        let (base, end) = (0x2_0010_0000, 0x2_7800_0000);
        assert_eq!(place(base, end, TRAPS, true), Some(base - TRAPS - GUARD));
    }

    #[test]
    fn a_harness_among_the_memory_of_a_process_stays_within_reach() {
        let (base, end, span) = (0x1_4000_0000, 0x1_4010_0000, 4 * TRAPS);
        for (place, reach) in places(base, end, span, true).iter().zip([REACH / 2, REACH]) {
            assert_eq!(end - place.start, reach - 1);
            assert_eq!(place.end - span + TRAPS - base, reach - 1);
        }
        let limit = image::address_limit(true);
        let [near, _] = places(limit - 2 * PAGE, limit - PAGE, span, true);
        assert_eq!(near.end, limit);
        let limit = image::address_limit(false);
        assert_eq!(
            places(0x40_0000, 0x50_0000, span, false),
            [0..HALF, 0..limit]
        );
    }

    /// The code of the file in an image with code and writable parts in these pages, and whether each one runs.
    fn code_of_file(
        code: &[Range<u64>],
        writable: &[Range<u64>],
    ) -> Result<Vec<(Range<u64>, bool)>> {
        let base = 0x40_0000;
        let of_pages = |parts: &[Range<u64>]| -> Vec<_> {
            let part = |p: &Range<u64>| base + p.start * PAGE..base + p.end * PAGE;
            parts.iter().map(part).collect()
        };
        let image = Image {
            x64: false,
            linker: 14,
            base,
            moved: 0,
            memory: (0..600 * PAGE).map(|at| (at / PAGE) as u8).collect(),
            sections: Vec::new(),
            writable: of_pages(writable),
            code: of_pages(code),
            exports: Vec::new(),
            imports: Vec::new(),
            tls: None,
        };
        let run = Run::new(false, 0, 0..0, 0..0, 1 << 30);
        let parts = FileCode::of_file(&image, &run)?;
        let pages = parts.iter().map(|part| {
            let pages = (part.at - base) / PAGE..(part.range().end - base) / PAGE;
            for (page, raw) in pages.clone().zip(part.raw.chunks(PAGE as usize)) {
                assert_eq!(raw, [page as u8; PAGE as usize]);
            }
            (pages, part.runs)
        });
        Ok(pages.collect())
    }

    #[test]
    fn code_that_the_program_can_write_is_only_compared() {
        let found = code_of_file(&[1..4, 6..9], &[2..3, 4..5, 8..12]).expect("the code");
        assert_eq!(
            found,
            [
                (1..2, true),
                (2..3, false),
                (3..4, true),
                (6..8, true),
                (8..9, false)
            ]
        );
        assert_eq!(code_of_file(&[], &[1..2, 3..4]).expect("no code"), []);
    }

    #[test]
    fn code_in_too_many_parts_is_refused() {
        let every_other = |count: u64| -> Vec<_> { (0..count).map(|n| n * 2..n * 2 + 1).collect() };
        let most = MAX_WRITABLE as u64;
        assert!(code_of_file(&every_other(most), &[]).is_ok());
        let refused = code_of_file(&every_other(most + 1), &[]).map_err(|e| e.to_string());
        assert_eq!(
            refused.expect_err("a refusal"),
            "the file has code in more than 256 parts"
        );
        // One that isn't run from here takes nothing of the engine
        let mixed = code_of_file(&every_other(most + 1), std::slice::from_ref(&(0..1)));
        assert_eq!(mixed.expect("the code").len(), 257);
    }

    #[cfg(any(all(windows, target_pointer_width = "64"), target_os = "linux"))]
    #[test]
    fn a_range_can_be_written_only_when_every_page_of_it_can() {
        use std::sync::atomic::AtomicU32;
        // It is in the data of this program. After the last page of it there is one that can only be read, or nothing
        static DATA: AtomicU32 = AtomicU32::new(1);
        let program = std::env::current_exe().expect("a program");
        let program = program.file_name().expect("a name").to_string_lossy();
        let process = Process::open(std::process::id(), &program).expect("this process");
        let at = DATA.as_ptr() as u64;
        let parts = process.writable(at..at + (1 << 30)).expect("the data");
        let end = parts[0].end;
        let base = process
            .free_range(PAGE, GUARD, 0..1 << 46)
            .expect("an answer")
            .expect("a free page");
        let image = Image {
            x64: true,
            linker: 14,
            base,
            moved: 0,
            memory: vec![0; PAGE as usize],
            sections: Vec::new(),
            writable: Vec::new(),
            code: Vec::new(),
            exports: Vec::new(),
            imports: Vec::new(),
            tls: None,
        };
        let live = Live::new(process, Vec::new(), base);
        let mut emu = Emu::build(image, Options::default(), Some(live)).expect("it opens");
        let writable = |range| match emu.holds(&emu.missing(range), &|| false) {
            Ok(held) => held == Holds::Memory { writable: true },
            Err(e) => panic!("{e}"),
        };
        assert!(writable(at..=end - 1));
        assert!(!writable(end - 1..=end));
        assert!(!writable(end - PAGE..=end));

        // The time of a call ends the search as well, and no call gave any
        emu.start_clock();
        emu.uc.get_data().look_at_clock();
        let frame = Frame {
            emu: &mut emu,
            client: &mut |_, _, _| Ok(0),
            sp: 0,
            error: None,
        };
        match Guest::can_write(&frame, at, 4) {
            Err(Stop::Refused(why)) => assert!(why.contains("raise --max-seconds"), "{why}"),
            other => panic!("it answered {other:?}"),
        }
    }

    #[test]
    fn code_in_too_many_writable_parts_is_all_writable() {
        let code = [0x1000..0x40_0000, 0x50_0000..0x50_1000];
        let parts = |count: u64| -> Vec<_> {
            let starts = (1..=count).map(|n| n * 2 * PAGE);
            starts.map(|at| at..at + PAGE).collect()
        };
        assert_eq!(writable_code(&code, parts(256)), parts(256));
        assert_eq!(writable_code(&code, parts(257)), code);
    }
}
