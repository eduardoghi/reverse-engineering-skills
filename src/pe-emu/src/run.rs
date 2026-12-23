//! Runs one function, from the arguments to the checks after it returns.
//!
//! The hooks stay for the whole life of the emulator, because Unicorn may skip one added after it translated the
//! code. They only take notes and stop the run. A replaced function is answered between two runs, outside any
//! hook, so the answer can use the emulator freely and a mistake there can't unwind through C code.

use std::cell::{Cell, RefCell};
use std::collections::HashSet;
use std::ops::Range;
use std::time::{Duration, Instant};

use iced_x86::{Code, Decoder, DecoderOptions, FlowControl, Instruction, Mnemonic};
use unicorn_engine::{
    HookType, MemType, RegisterX86 as Reg, TlbType, UcHookId, Unicorn, X86Insn, uc_error,
};

use crate::emu::{
    Action, Emu, Frame, RESULT_CODE, THUNK, THUNK_AREA, TRAP, import_name, value_bits,
};
use crate::fixes;
use crate::image::PAGE;
use crate::libc::{self, Builtin, Stop as Refusal};
use crate::live::{Live, bring};
use crate::pages::{Pages, code_at, on_page};
use crate::{Error, Result};

/// Entries of a trace or of a list of reads.
const MAX_LIST: usize = 10_000;
const MAX_ARGS: usize = 1024;
/// Calls inside a call, each one from an answer to the one before.
const MAX_DEPTH: usize = 16;
/// Blocks between two looks at the clock, or instructions where each one calls a hook.
const CLOCK: u32 = 1024;
/// Blocks whose size in instructions is remembered.
const BLOCKS: usize = 1 << 13;
/// Hooks that some of the code needs. An instruction with one goes through all of them, so with more than these the
/// code starts again without any.
const MAX_HOOKS: usize = 1 << 10;
/// Room for translated code. Unicorn takes up to 1 GiB, and on Windows the process ends when it is full. What a
/// block takes is an estimate from above.
const MAX_TRANSLATED: u64 = 256 << 20;
const BLOCK_COST: u64 = 512;
const INSTRUCTION_COST: u64 = 512;
const LARGEST_BLOCK: u64 = 80 << 10;
/// More than enough for the code that prepares the processor.
const HARNESS_TIME: Duration = Duration::from_secs(60);
/// Room above the first argument, for code that looks past its arguments.
const ABOVE: u64 = 0x8000;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Arg {
    /// An integer or pointer as wide as a register.
    Int(u64),
    /// A 64-bit integer, which takes two places of the stack on x86.
    I64(u64),
    /// The bits of a float.
    F32(u32),
    F64(u64),
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Conv {
    Cdecl,
    Stdcall,
    Thiscall,
    Fastcall,
    Borland,
}

impl Conv {
    pub fn parse(name: &str) -> Option<Self> {
        Some(match name {
            "cdecl" => Self::Cdecl,
            "stdcall" => Self::Stdcall,
            "thiscall" => Self::Thiscall,
            "fastcall" => Self::Fastcall,
            "borland" => Self::Borland,
            _ => return None,
        })
    }

    /// Registers of the first integer arguments, in order.
    fn registers(self) -> &'static [Reg] {
        match self {
            Self::Cdecl | Self::Stdcall => &[],
            Self::Thiscall => &[Reg::ECX],
            Self::Fastcall => &[Reg::ECX, Reg::EDX],
            Self::Borland => &[Reg::EAX, Reg::EDX, Reg::ECX],
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Ret {
    /// The whole register, `eax` or `rax`.
    Int,
    /// An integer of 8 to 64 bits. A function that returns a narrow one leaves anything above it in the register.
    Sized {
        bits: u32,
        signed: bool,
    },
    F32,
    F64,
}

impl Ret {
    pub const I64: Self = Self::Sized {
        bits: 64,
        signed: true,
    };
    /// The names that `parse` takes.
    pub const NAMES: &'static str = "int, bool, i8 to i64, u8 to u64, f32 or f64";

    pub fn parse(name: &str) -> Option<Self> {
        Some(match name {
            "int" => Self::Int,
            "f32" => Self::F32,
            "f64" => Self::F64,
            "bool" => Self::Sized {
                bits: 8,
                signed: false,
            },
            "i8" | "u8" | "i16" | "u16" | "i32" | "u32" | "i64" | "u64" => Self::Sized {
                bits: name[1..].parse().ok()?,
                signed: name.starts_with('i'),
            },
            _ => return None,
        })
    }

    pub fn is_float(self) -> bool {
        matches!(self, Self::F32 | Self::F64)
    }

    pub fn is_signed(self) -> bool {
        matches!(self, Self::Sized { signed: true, .. })
    }

    /// Whether the result takes two registers on x86.
    pub(crate) fn is_wide(self) -> bool {
        matches!(self, Self::Sized { bits: 64, .. })
    }

    /// An integer of this type out of what a register holds, with its sign up to 64 bits.
    fn cut(self, value: u64) -> u64 {
        match self {
            Self::Sized { bits, signed } => {
                let above = 64 - bits;
                if signed {
                    ((value << above) as i64 >> above).cast_unsigned()
                } else {
                    value << above >> above
                }
            }
            _ => value,
        }
    }
}

/// One function to run, with everything that a caller chooses.
pub struct Call<'a> {
    pub addr: u64,
    /// The object of a method, which goes before the other arguments.
    pub this: Option<u64>,
    pub args: &'a [Arg],
    /// By default, `thiscall` with an object and `cdecl` without one. It has no effect on x64.
    pub conv: Option<Conv>,
    pub ret: Ret,
    pub instructions: u64,
    pub seconds: f64,
    /// Collects the functions that were entered.
    pub trace: bool,
    /// Collects the fields of named blocks that were read.
    pub reads: bool,
}

#[derive(Debug)]
pub struct Returned {
    /// An integer, in two's complement when its type has a sign, or the bits of a 64-bit float when the result is a
    /// float of any size.
    pub value: u64,
    pub instructions: u64,
    pub trace: Option<Listed<u64>>,
    pub reads: Option<Listed<(u64, u32)>>,
}

/// Different entries in the order they came. `cut` says that there were more than the limit.
#[derive(Debug)]
pub struct Listed<T> {
    pub entries: Vec<T>,
    pub cut: bool,
    seen: HashSet<T>,
}

impl<T: Copy + Eq + std::hash::Hash> Listed<T> {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
            cut: false,
            seen: HashSet::new(),
        }
    }

    fn add(&mut self, entry: T) {
        if self.seen.contains(&entry) {
            return;
        }
        if self.entries.len() == MAX_LIST {
            self.cut = true;
            return;
        }
        self.seen.insert(entry);
        self.entries.push(entry);
    }
}

/// Why a hook stopped the run.
#[derive(Clone, Copy, Debug)]
pub enum Trouble {
    /// The code reached a function that runs outside the emulator, or an import without one.
    Thunk(u64),
    /// The code reached an instruction that the emulator gets wrong.
    Wrong(u64),
    /// The code reached one that no processor has.
    Invalid(u64),
    /// A block has such an instruction, or a store that needs help, and there is no hook in it yet.
    Unwatched {
        block: u64,
        at: u64,
    },
    /// There is no more room for translated code or for hooks, and this block is the next one to run.
    Full(u64),
    /// A page came from a process, or got hooks or places where the run ends, and the code that goes into it has to be
    /// translated with what it has now.
    Again,
    /// The run ended in a row of instructions that is too long, and goes on from there.
    Cut(u64),
    /// The code has too many places where the run would have to end.
    Crowded,
    /// A function that should return a float left nothing in st(0).
    NoFloat,
    Instructions,
    Seconds,
    Access {
        kind: Access,
        at: u64,
        size: usize,
    },
    /// An exception of the processor, with the address after a software interrupt or of the instruction itself.
    Interrupt {
        number: u32,
        pc: u64,
    },
    System {
        pc: u64,
    },
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Access {
    Read,
    Write,
    Fetch,
}

#[derive(Clone, Copy)]
struct Block {
    at: u64,
    size: u32,
    /// Up to the first one that the emulator gets wrong, where the run stops.
    instructions: u32,
    wrong: Option<u64>,
    stores: Stores,
}

/// The stores of a block to x87 registers by their number. The emulator doesn't mark the register as in use.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
struct Stores {
    /// The registers to mark before the block runs, as bits that count from the top of the stack at that moment.
    early: u8,
    /// The first store that has to wait, because something before it empties the register or looks at all of them.
    late: Option<u64>,
}

const NO_BLOCK: Block = Block {
    at: 0,
    size: 0,
    instructions: 0,
    wrong: None,
    stores: Stores {
        early: 0,
        late: None,
    },
};

/// What a call can spend.
pub(crate) struct Budget {
    pub instructions: u64,
    pub time: Duration,
    /// Whether each one is what is left of the outer call, which ends as well when it runs out.
    pub outer_instructions: bool,
    pub outer_time: bool,
}

pub(crate) fn duration(seconds: f64) -> Duration {
    Duration::try_from_secs_f64(seconds.clamp(0.0, 1e9)).unwrap_or_default()
}

/// The functions of the client that answer a call to a replaced one. It gets the number of the handler and the
/// stack pointer, and returns the bits of the result.
pub type Client<'a> = dyn FnMut(&mut Emu, u64, u64) -> Result<u64> + 'a;

/// The ranges with a name, sorted, and the places in them that were read.
type Reads = (Vec<Range<u64>>, Listed<(u64, u32)>);

/// What the hooks share with the call. Everything is in cells, and no borrow lasts beyond one hook.
pub(crate) struct Run {
    pub x64: bool,
    pub pages: Pages,
    /// Whether the emulator is running code now.
    pub running: Cell<bool>,
    /// Addresses where the run stops for an answer.
    thunks: Range<u64>,
    traps: Range<u64>,
    stack: Range<u64>,
    /// The pages of it that may not have what every call starts with, from the first one to the last one.
    used_stack: Cell<Range<u64>>,
    /// Code of the harness that stores a floating point result, which doesn't count.
    result_code: u64,
    /// Instructions with a hook in front of them.
    watched: RefCell<HashSet<u64>>,
    /// The hooks that some of the translated code needs.
    pub hooks: RefCell<Vec<UcHookId>>,
    /// Bytes that the translated code can take by now.
    translated: Cell<u64>,
    stop: Cell<Option<Trouble>>,
    /// Instructions that the call can still run.
    left: Cell<u64>,
    deadline: Cell<Instant>,
    until_clock: Cell<u32>,
    blocks: RefCell<Vec<Block>>,
    /// The end of the last block, and the functions entered.
    trace: RefCell<Option<(u64, Listed<u64>)>>,
    reads: RefCell<Option<Reads>>,
    /// Bytes that `--max-memory` still allows, of the whole limit.
    memory: Cell<u64>,
    memory_limit: u64,
    /// The process that gives the memory that isn't here yet.
    pub live: Option<Live>,
}

impl Run {
    pub(crate) fn new(
        x64: bool,
        thunks: u64,
        traps: Range<u64>,
        stack: Range<u64>,
        memory: u64,
    ) -> Self {
        Self {
            x64,
            pages: Pages::default(),
            running: Cell::new(false),
            thunks: thunks..thunks + THUNK_AREA,
            traps,
            stack,
            used_stack: Cell::default(),
            result_code: thunks + RESULT_CODE,
            watched: RefCell::default(),
            hooks: RefCell::default(),
            translated: Cell::new(0),
            stop: Cell::new(None),
            left: Cell::new(0),
            deadline: Cell::new(Instant::now()),
            until_clock: Cell::new(CLOCK),
            blocks: RefCell::new(vec![NO_BLOCK; BLOCKS]),
            trace: RefCell::new(None),
            reads: RefCell::new(None),
            memory: Cell::new(memory),
            memory_limit: memory,
            live: None,
        }
    }

    pub(crate) fn memory_left(&self) -> u64 {
        self.memory.get()
    }

    /// Takes memory from what the limit allows, or says that there isn't enough.
    pub(crate) fn charge(&self, bytes: u64, what: &str) -> std::result::Result<(), String> {
        let left = self.memory.get().checked_sub(bytes).ok_or_else(|| {
            let limit = self.memory_limit >> 20;
            format!(
                "{what} needs {bytes} bytes and the limit of {limit} MiB is reached, raise --max-memory"
            )
        })?;
        self.memory.set(left);
        Ok(())
    }

    pub(crate) fn release(&self, bytes: u64) {
        self.memory.set(self.memory.get().saturating_add(bytes));
    }

    /// Adds the hooks that stay.
    pub(crate) fn watch(uc: &mut Unicorn<'static, Self>) -> std::result::Result<(), uc_error> {
        uc.add_block_hook(1, 0, on_block)?;
        // Every block but the first one that runs, also the ones without instructions, which are where a run ends
        uc.add_edge_gen_hook(1, 0, |uc, block, _| uc.get_data().new_block(block.pc))?;
        uc.add_mem_hook(HookType::MEM_INVALID, 1, 0, |uc, kind, at, size, _| {
            if let Some(live) = &uc.get_data().live {
                live.forget_why();
            }
            let protected = matches!(kind, MemType::WRITE_PROT | MemType::FETCH_PROT);
            let came = !protected && bring(uc, at, size as u64);
            let kind = match kind {
                MemType::WRITE_UNMAPPED | MemType::WRITE_PROT => Access::Write,
                MemType::FETCH_UNMAPPED | MemType::FETCH_PROT => Access::Fetch,
                _ => Access::Read,
            };
            if came && kind != Access::Fetch {
                return true;
            }
            let run = uc.get_data();
            run.halt(if came {
                // The code of the page has to be looked at before any of it is translated
                Trouble::Again
            } else if kind == Access::Fetch && run.is_import(at) {
                Trouble::Thunk(at)
            } else {
                Trouble::Access { kind, at, size }
            });
            false
        })?;
        uc.add_intr_hook(|uc, number| {
            uc.get_data().halt(Trouble::Interrupt {
                number,
                pc: program_counter(uc),
            });
            // It only fails before the first run
            let _ = uc.emu_stop();
        })?;
        // The translation of the emulated processor also drops the bits of an address from 52 on, so a pointer with
        // garbage there would be a good one
        uc.ctl_set_tlb_type(TlbType::VIRTUAL)?;
        uc.add_tlb_hook(1, 0, on_page)?;
        for insn in [X86Insn::SYSCALL, X86Insn::SYSENTER] {
            uc.add_insn_sys_hook(insn, 1, 0, |uc| {
                uc.get_data().halt(Trouble::System {
                    pc: program_counter(uc),
                });
                let _ = uc.emu_stop();
            })?;
        }
        Ok(())
    }

    /// Takes note of the first reason to stop. What comes after it is a consequence.
    pub fn halt(&self, why: Trouble) {
        if self.stop.get().is_none() {
            self.stop.set(Some(why));
        }
    }

    /// Unicorn translated a block at this address, so its bytes may have changed.
    fn new_block(&self, at: u64) {
        self.translated.set(self.translated.get() + BLOCK_COST);
        if let Ok(mut blocks) = self.blocks.try_borrow_mut()
            && let Some(block) = blocks.get_mut(at as usize % BLOCKS)
            && block.at == at
        {
            *block = NO_BLOCK;
        }
    }

    fn known(&self, at: u64, size: u32) -> Option<Block> {
        let block = *self.blocks.try_borrow().ok()?.get(at as usize % BLOCKS)?;
        (block.at == at && block.size == size && size != 0).then_some(block)
    }

    fn remember(&self, block: Block) {
        if let Ok(mut blocks) = self.blocks.try_borrow_mut()
            && let Some(place) = blocks.get_mut(block.at as usize % BLOCKS)
        {
            *place = block;
        }
    }

    fn needs_answer(&self, at: u64) -> bool {
        self.thunks.contains(&at) && (at - self.thunks.start).is_multiple_of(THUNK)
    }

    /// Whether an address is the one that an import without a function has in its slot.
    pub(crate) fn is_import(&self, at: u64) -> bool {
        self.traps.contains(&at) && at % TRAP == TRAP / 2
    }

    /// Position of the import that an address stands for.
    pub(crate) fn trap_index(&self, at: u64) -> Option<usize> {
        let traps = &self.traps;
        traps
            .contains(&at)
            .then(|| ((at - traps.start) / TRAP) as usize)
    }

    /// Takes note of a part of the stack, from the start of its first page, before anything is written there.
    pub(crate) fn uses_stack(&self, range: Range<u64>) {
        let start = range.start.max(self.stack.start) & !(PAGE - 1);
        let end = range.end.min(self.stack.end);
        if start < end {
            let used = self.used_stack.take();
            self.used_stack.set(if used.is_empty() {
                start..end
            } else {
                used.start.min(start)..used.end.max(end)
            });
        }
    }

    /// The part of the stack to clean. Writing to its pages takes note of them again.
    pub(crate) fn used_stack(&self) -> Range<u64> {
        self.used_stack.take()
    }

    /// Starts to take note again, once the stack is clean.
    pub(crate) fn ask_for_stack(&self) {
        self.used_stack.take();
        self.pages.ask_again();
    }

    /// Why a block can't run now. It pays for its instructions otherwise.
    fn refuse(&self, block: &Block) -> Option<Trouble> {
        let mut places = [block.stores.late, block.wrong].into_iter().flatten();
        if let Some(at) = places.find(|at| !self.watched.borrow().contains(at)) {
            return Some(Trouble::Unwatched {
                block: block.at,
                at,
            });
        }
        if self.translated.get() > MAX_TRANSLATED || self.hooks.borrow().len() > MAX_HOOKS {
            return Some(Trouble::Full(block.at));
        }
        let Some(left) = self.left.get().checked_sub(block.instructions.into()) else {
            return Some(Trouble::Instructions);
        };
        if self.late() {
            return Some(Trouble::Seconds);
        }
        self.left.set(left);
        None
    }

    /// Makes the next block look at the clock.
    pub(crate) fn look_at_clock(&self) {
        self.until_clock.set(1);
    }

    /// Whether the time is over, looking at the clock only now and then.
    fn late(&self) -> bool {
        let blocks = self.until_clock.get();
        if blocks > 1 {
            self.until_clock.set(blocks - 1);
            return false;
        }
        self.until_clock.set(CLOCK);
        Instant::now() >= self.deadline.get()
    }

    /// Takes note of a read, when it is in a block with a name and the caller asked for them.
    pub fn read(&self, at: u64, size: usize) {
        if let Ok(mut reads) = self.reads.try_borrow_mut()
            && let Some((named, list)) = reads.as_mut()
            && let Some(range) = named.get(named.partition_point(|r| r.end <= at))
            && range.contains(&at)
        {
            list.add((at, size as u32));
        }
    }
}

fn program_counter(uc: &Unicorn<Run>) -> u64 {
    uc.reg_read(if uc.get_data().x64 {
        Reg::RIP
    } else {
        Reg::EIP
    })
    .unwrap_or(0)
}

/// Counts the instructions of a block before it runs, and stops the run in front of it when it can't.
fn on_block(uc: &mut Unicorn<Run>, at: u64, size: u32) {
    let run = uc.get_data();
    if run.stop.get().is_some() {
        return;
    }
    let why = if at == run.result_code {
        if !st0_is_empty(uc) {
            return;
        }
        Some(Trouble::NoFloat)
    } else if run.needs_answer(at) {
        Some(Trouble::Thunk(at))
    } else {
        let block = run.known(at, size);
        let block = block.unwrap_or_else(|| read_block(uc, at, size));
        let why = run.refuse(&block);
        if why.is_none() && block.stores.early != 0 {
            fill(uc, block.stores.early);
        }
        why
    };
    let run = uc.get_data();
    if let Some(why) = why {
        run.halt(why);
        let _ = uc.emu_stop();
    } else if let Ok(mut trace) = run.trace.try_borrow_mut()
        && let Some((before, trace)) = trace.as_mut()
    {
        if is_called(uc, at, *before) {
            // The code of a thunk goes on after its first byte
            let is_thunk = run.thunks.contains(&at);
            trace.add(if is_thunk { at & !(THUNK - 1) } else { at });
        }
        *before = at.wrapping_add(size.into());
    }
}

/// The instructions that start in some bytes of the memory.
fn decode(uc: &Unicorn<Run>, at: u64, size: usize) -> Vec<Instruction> {
    let raw = code_at(uc, at, size + 14);
    let bits = if uc.get_data().x64 { 64 } else { 32 };
    Decoder::with_ip(bits, &raw, at, DecoderOptions::NONE)
        .iter()
        .take_while(|i| i.ip().wrapping_sub(at) < size as u64)
        .collect()
}

/// Looks at the instructions of a block that was just translated.
fn read_block(uc: &Unicorn<Run>, at: u64, size: u32) -> Block {
    let all = decode(uc, at, (size as usize).min(2 * PAGE as usize));
    let wrong = all.iter().position(fixes::is_wrong);
    let run_here = &all[..wrong.map_or(all.len(), |index| index + 1)];
    let block = Block {
        at,
        size,
        instructions: run_here.len().max(1) as u32,
        wrong: wrong.map(|index| all[index].ip()),
        stores: stores(run_here),
    };
    let cost = all.iter().map(translation_cost).sum::<u64>();
    let run = uc.get_data();
    run.translated
        .set(run.translated.get() + cost.min(LARGEST_BLOCK));
    run.remember(block);
    block
}

/// Bytes that the translation of an instruction can take.
fn translation_cost(i: &Instruction) -> u64 {
    match i.code() {
        Code::Pushaw | Code::Pushad | Code::Popaw | Code::Popad => 4 * INSTRUCTION_COST,
        // It copies as many pointers as its second operand says
        Code::Enterw_imm16_imm8 | Code::Enterd_imm16_imm8 | Code::Enterq_imm16_imm8 => {
            (1 + u64::from(i.immediate8_2nd() & 31)) * INSTRUCTION_COST
        }
        _ => INSTRUCTION_COST,
    }
}

/// The register that an instruction stores to by its number, other than the one on top.
fn stored_to(i: &Instruction) -> Option<i32> {
    let to = i.op0_register();
    let stores = matches!(
        i.mnemonic(),
        Mnemonic::Fst | Mnemonic::Fstp | Mnemonic::Fstpnce
    );
    (stores && to.is_st() && to.number() != 0).then_some(to.number() as i32)
}

fn stores(code: &[Instruction]) -> Stores {
    let mut found = Stores::default();
    // Whether each register is in use, when the code before says it. They count from the top at the start
    let (mut top, mut used) = (0, [None; 8]);
    for i in code {
        let place = |number: i32| ((top + number) & 7) as usize;
        if let Some(number) = stored_to(i) {
            let used = &mut used[place(number)];
            match used.replace(true) {
                None => found.early |= 1 << place(number),
                Some(false) => found.late = found.late.or(Some(i.ip())),
                Some(true) => {}
            }
        }
        match i.mnemonic() {
            Mnemonic::Ffree | Mnemonic::Ffreep => {
                used[place(i.op0_register().number() as i32)] = Some(false);
            }
            // They set or read the state of every register
            Mnemonic::Finit
            | Mnemonic::Fninit
            | Mnemonic::Fldenv
            | Mnemonic::Fstenv
            | Mnemonic::Fnstenv
            | Mnemonic::Frstor
            | Mnemonic::Fsave
            | Mnemonic::Fnsave
            | Mnemonic::Fxrstor
            | Mnemonic::Fxrstor64
            | Mnemonic::Fxsave
            | Mnemonic::Fxsave64
            | Mnemonic::Xrstor
            | Mnemonic::Xrstor64
            | Mnemonic::Xsave
            | Mnemonic::Xsave64
            | Mnemonic::Fxam
            | Mnemonic::Emms
            | Mnemonic::Femms => used = [Some(false); 8],
            _ => {}
        }
        let moved = i.fpu_stack_increment_info().increment();
        (0..moved).for_each(|number| used[place(number)] = Some(false));
        top += moved;
        if moved < 0 && i.mnemonic() != Mnemonic::Fdecstp {
            used[(top & 7) as usize] = Some(true);
        }
    }
    found
}

/// Marks x87 registers as in use before a store to them. The bits count from the top of the stack.
fn fill(uc: &mut Unicorn<Run>, stored: u8) {
    let (top, tags) = x87_stack(uc);
    let stored = stored.rotate_left(top);
    let empty = |n: &u32| stored >> n & 1 == 1 && tags >> (2 * n) & 3 == 3;
    let now = (0..8)
        .filter(empty)
        .fold(tags, |tags, n| tags & !(3 << (2 * n)));
    if now != tags {
        // It only fails for a register that doesn't exist
        let _ = uc.reg_write(Reg::FPTAG, now);
    }
}

/// The register on top of the x87 stack, and two bits for each one that say if it is empty.
fn x87_stack(uc: &Unicorn<Run>) -> (u32, u64) {
    let read = |reg| uc.reg_read(reg).unwrap_or(0);
    (read(Reg::FPSW) as u32 >> 11 & 7, read(Reg::FPTAG))
}

fn st0_is_empty(uc: &Unicorn<Run>) -> bool {
    let (top, tags) = x87_stack(uc);
    tags >> (2 * top) & 3 == 3
}

/// Helps a store to an x87 register, or stops the run in front of an instruction that the emulator gets wrong. Other
/// code may have taken the place of both.
fn on_wrong(uc: &mut Unicorn<Run>, at: u64, size: u32) {
    if !uc.get_data().watched.borrow().contains(&at) {
        return on_hooked(uc, at, size);
    }
    let code = decode(uc, at, 1);
    if let Some(number) = code.first().and_then(stored_to) {
        return fill(uc, 1 << number);
    }
    let Some(i) = code.first().filter(|i| fixes::is_wrong(i)) else {
        return;
    };
    uc.get_data().halt(if i.is_privileged() {
        Trouble::Interrupt { number: 13, pc: at }
    } else if i.is_invalid() {
        Trouble::Invalid(at)
    } else {
        Trouble::Wrong(at)
    });
    let _ = uc.emu_stop();
}

/// Looks at the clock where each instruction calls a hook, because a block can then take long.
pub(crate) fn on_hooked(uc: &mut Unicorn<Run>, _: u64, _: u32) {
    if uc.get_data().late() {
        uc.get_data().halt(Trouble::Seconds);
        let _ = uc.emu_stop();
    }
}

/// Whether a block is the start of a function that was just called. The return address on the stack is then the
/// end of the block that ran before.
fn is_called(uc: &Unicorn<Run>, at: u64, before: u64) -> bool {
    let (sp, width) = if uc.get_data().x64 {
        (Reg::RSP, 8)
    } else {
        (Reg::ESP, 4)
    };
    let mut raw = [0; 8];
    let read = uc
        .reg_read(sp)
        .and_then(|sp| uc.mem_read(sp, &mut raw[..width]));
    read.is_ok() && u64::from_le_bytes(raw) == before && at != before
}

/// Registers that a function has to give back as it got them, with the value that each one has at its start.
pub(crate) fn preserved(x64: bool) -> &'static [(Reg, u64)] {
    if x64 {
        &[
            (Reg::RBX, 0x1111_1111_1111_0000),
            (Reg::RSI, 0x1111_1111_1111_0001),
            (Reg::RDI, 0x1111_1111_1111_0002),
            (Reg::RBP, 0x1111_1111_1111_0003),
            (Reg::R12, 0x1111_1111_1111_0004),
            (Reg::R13, 0x1111_1111_1111_0005),
            (Reg::R14, 0x1111_1111_1111_0006),
            (Reg::R15, 0x1111_1111_1111_0007),
        ]
    } else {
        &[
            (Reg::EBX, 0x1111_1111),
            (Reg::ESI, 0x2222_2222),
            (Reg::EDI, 0x3333_3333),
            (Reg::EBP, 0x4444_4444),
        ]
    }
}

/// General registers by their number in the instructions, from rax to r15.
pub(crate) fn general(x64: bool) -> &'static [Reg] {
    if x64 {
        &[
            Reg::RAX,
            Reg::RCX,
            Reg::RDX,
            Reg::RBX,
            Reg::RSP,
            Reg::RBP,
            Reg::RSI,
            Reg::RDI,
            Reg::R8,
            Reg::R9,
            Reg::R10,
            Reg::R11,
            Reg::R12,
            Reg::R13,
            Reg::R14,
            Reg::R15,
        ]
    } else {
        &[
            Reg::EAX,
            Reg::ECX,
            Reg::EDX,
            Reg::EBX,
            Reg::ESP,
            Reg::EBP,
            Reg::ESI,
            Reg::EDI,
        ]
    }
}

const VECTORS: [Reg; 16] = [
    Reg::XMM0,
    Reg::XMM1,
    Reg::XMM2,
    Reg::XMM3,
    Reg::XMM4,
    Reg::XMM5,
    Reg::XMM6,
    Reg::XMM7,
    Reg::XMM8,
    Reg::XMM9,
    Reg::XMM10,
    Reg::XMM11,
    Reg::XMM12,
    Reg::XMM13,
    Reg::XMM14,
    Reg::XMM15,
];
/// The first vector register that a function preserves on x64.
const KEPT_VECTORS: usize = 6;
/// What the registers that hold nothing for the function have at its start.
pub(crate) const JUNK: u64 = 0xBAD0_BAD0_BAD0_BAD0;

pub(crate) fn vectors(x64: bool) -> &'static [Reg] {
    if x64 { &VECTORS } else { &VECTORS[..8] }
}

/// What a vector register holds at the start of a call, its number after the junk.
pub(crate) fn vector_value(index: usize) -> [u8; 16] {
    let mut value = [0; 16];
    value[..8].copy_from_slice(&JUNK.to_le_bytes());
    value[8..].copy_from_slice(&(JUNK + index as u64).to_le_bytes());
    value
}

const INT_ARGS: [Reg; 4] = [Reg::RCX, Reg::RDX, Reg::R8, Reg::R9];

/// The processor when the run stopped.
pub(crate) struct Cpu {
    pub pc: u64,
    /// In the order of `general`.
    pub regs: Vec<u64>,
}

impl Emu {
    fn reg(&self, wide: Reg, narrow: Reg) -> u64 {
        self.uc
            .reg_read(if self.x64 { wide } else { narrow })
            .unwrap_or(0)
    }

    pub(crate) fn instructions_left(&self) -> u64 {
        self.uc.get_data().left.get()
    }

    pub(crate) fn sp(&self) -> u64 {
        self.reg(Reg::RSP, Reg::ESP)
    }

    /// An integer argument that comes in a register on x64.
    pub(crate) fn argument_register(&self, index: usize) -> u64 {
        INT_ARGS
            .get(index)
            .and_then(|reg| self.uc.reg_read(*reg).ok())
            .unwrap_or(0)
    }

    /// The low half of a vector register.
    pub(crate) fn vector(&self, index: usize) -> Option<u64> {
        let raw = self.uc.reg_read_long(*VECTORS.get(index)?).ok()?;
        Some(u64::from_le_bytes(*raw.first_chunk()?))
    }

    /// Registers that hold arguments, by name, for the handler of a client.
    pub fn argument_registers(&self) -> Vec<(&'static str, u64)> {
        let read = |reg: Reg| self.uc.reg_read(reg).unwrap_or(0);
        if !self.x64 {
            return vec![
                ("eax", read(Reg::EAX)),
                ("ecx", read(Reg::ECX)),
                ("edx", read(Reg::EDX)),
            ];
        }
        let ints = ["rcx", "rdx", "r8", "r9"]
            .into_iter()
            .zip(INT_ARGS.map(read));
        let floats = ["xmm0", "xmm1", "xmm2", "xmm3"].into_iter().enumerate();
        ints.chain(floats.map(|(i, name)| (name, self.vector(i).unwrap_or(0))))
            .collect()
    }

    pub(crate) fn cpu(&self, pc: Option<u64>) -> Cpu {
        let regs = general(self.x64).iter();
        Cpu {
            pc: pc.unwrap_or_else(|| program_counter(&self.uc)),
            regs: regs
                .map(|reg| self.uc.reg_read(*reg).unwrap_or(0))
                .collect(),
        }
    }

    /// Runs a function and returns its result. `client` answers the functions that it replaced, and can call
    /// this again.
    pub fn call(&mut self, call: &Call, client: &mut Client) -> Result<Returned> {
        if !self.waiting.is_empty() {
            return self.call_inside(call, client);
        }
        self.clean_stack()?;
        let budget = Budget {
            instructions: call.instructions,
            time: duration(call.seconds),
            outer_instructions: false,
            outer_time: false,
        };
        let run = self.uc.get_data();
        run.trace.replace(call.trace.then(|| (0, Listed::new())));
        let mut hook = None;
        if call.reads {
            run.reads.replace(Some((Vec::new(), Listed::new())));
            let added = self
                .uc
                .add_mem_hook(HookType::MEM_READ, 1, 0, |uc, _, at, size, _| {
                    uc.get_data().read(at, size);
                    true
                });
            hook = Some(
                added.map_err(|e| Error::Refused(format!("the reads can't be watched, {e:?}")))?,
            );
            self.forget_translations();
        }
        let result = self.call_with(call, &budget, self.stack().end - ABOVE, client);
        if let Some(hook) = hook {
            // It only fails for a hook that doesn't exist
            let _ = self.uc.remove_hook(hook);
            self.forget_translations();
        }
        let run = self.uc.get_data();
        let trace = run.trace.take().map(|(_, list)| list);
        let reads = run.reads.take().map(|(_, list)| list);
        let (value, instructions) = result?;
        Ok(Returned {
            value,
            instructions,
            trace,
            reads,
        })
    }

    /// Runs a function while another call waits for an answer. The stack of the new one goes below, the waiting
    /// one pays for the instructions and the time, and gets its registers back.
    fn call_inside(&mut self, call: &Call, client: &mut Client) -> Result<Returned> {
        if self.waiting.len() > MAX_DEPTH {
            return Err(Error::Refused(format!(
                "a call inside a call goes at most {MAX_DEPTH} levels deep"
            )));
        }
        if call.trace || call.reads {
            return Err(Error::Refused(
                "the trace and the reads belong to the outer call".into(),
            ));
        }
        let failed = |e| {
            Error::Refused(format!(
                "the registers of the outer call can't be saved, {e:?}"
            ))
        };
        let mut outer = self.uc.context_init().map_err(failed)?;
        self.uc.context_save(&mut outer).map_err(failed)?;
        let run = self.uc.get_data();
        let (left, time_left, time) = (run.left.get(), self.time_left, duration(call.seconds));
        let budget = Budget {
            instructions: call.instructions.min(left),
            time: time.min(time_left),
            outer_instructions: call.instructions >= left,
            outer_time: time >= time_left,
        };
        if let Some((before, _)) = run.trace.borrow_mut().as_mut() {
            // As if a block that ended at the return address had called it
            *before = self.return_address(call.ret.is_float());
        }
        let result = self.call_with(call, &budget, self.sp(), client);
        let run = self.uc.get_data();
        run.left.set(left - (budget.instructions - run.left.get()));
        let unused = run.deadline.get().saturating_duration_since(Instant::now());
        self.time_left = time_left.saturating_sub(budget.time.saturating_sub(unused));
        let over = self.instructions_left() == 0 || self.time_left.is_zero();
        self.spent_in = over.then_some(call.addr);
        self.uc.context_restore(&outer).map_err(failed)?;
        let (value, instructions) = result?;
        Ok(Returned {
            value,
            instructions,
            trace: None,
            reads: None,
        })
    }

    /// Runs a function with its stack below `top`. Returns its result and how many instructions ran.
    fn call_with(
        &mut self,
        call: &Call,
        budget: &Budget,
        top: u64,
        client: &mut Client,
    ) -> Result<(u64, u64)> {
        self.spent_in = None;
        let run = self.uc.get_data();
        run.left.set(budget.instructions);
        // Many short calls can run inside a long one
        run.look_at_clock();
        run.deadline.set(Instant::now() + budget.time);
        let (entry, pops) = self.enter(call, top)?;
        self.run(call, budget, client)?;
        self.check_return(call.addr, entry, pops)?;
        Ok((
            self.result(call)?,
            budget.instructions - self.instructions_left(),
        ))
    }

    /// Runs the code of the harness that prepares the processor.
    pub(crate) fn run_harness(&mut self, at: u64, until: u64) -> std::result::Result<(), uc_error> {
        let run = self.uc.get_data();
        run.left.set(1);
        run.deadline.set(Instant::now() + HARNESS_TIME);
        self.start(at, until)?;
        let stop = self.uc.get_data().stop.take();
        if stop.is_some() || program_counter(&self.uc) != until {
            return Err(uc_error::EXCEPTION);
        }
        Ok(())
    }

    /// Whether the time of the call is over.
    pub(crate) fn late(&self) -> bool {
        self.uc.get_data().late()
    }

    /// Stops the clock of the call, which waits for something that isn't the program.
    pub(crate) fn stop_clock(&mut self) {
        self.time_left = self
            .uc
            .get_data()
            .deadline
            .get()
            .saturating_duration_since(Instant::now());
    }

    pub(crate) fn start_clock(&mut self) {
        self.uc
            .get_data()
            .deadline
            .set(Instant::now() + self.time_left);
    }

    /// Drops everything that was translated, and the hooks that some of it needed. Code that was already translated
    /// doesn't call a hook that is added later.
    fn forget_translations(&mut self) {
        let run = self.uc.get_data();
        run.translated.set(0);
        run.watched.take();
        let hooks = run.hooks.take();
        for hook in hooks {
            // It only fails for a hook that doesn't exist
            let _ = self.uc.remove_hook(hook);
        }
        let _ = self.uc.ctl_flush_tb();
        self.uc.get_data().pages.start_again();
    }

    /// Puts a hook in front of an instruction that the emulator gets wrong or of a store that needs help, and of the
    /// others like them that come in the same row.
    fn watch_for(&mut self, at: u64) -> Result<()> {
        let code = decode(&self.uc, at, PAGE as usize);
        let end = code
            .iter()
            .position(|i| i.flow_control() != FlowControl::Next);
        let row = code.iter().take(end.map_or(code.len(), |end| end + 1));
        let places = row.filter(|i| fixes::is_wrong(i) || stored_to(i).is_some());
        let places: HashSet<u64> = places.map(Instruction::ip).chain([at]).collect();
        let last = places.iter().copied().max().unwrap_or(at);
        let failed = |e| Error::Refused(format!("{at:#x} can't be watched, {e:?}"));
        let hook = self.uc.add_code_hook(at, last, on_wrong).map_err(failed)?;
        let run = self.uc.get_data();
        run.hooks.borrow_mut().push(hook);
        run.watched.borrow_mut().extend(places);
        self.uc.ctl_remove_cache(at, at + 1).map_err(failed)
    }

    /// Where the run goes on after a stop, or why the program can't go on.
    fn resume(
        &mut self,
        stop: Trouble,
        client: &mut Client,
    ) -> Result<std::result::Result<u64, Trouble>> {
        Ok(Ok(match stop {
            Trouble::Thunk(at) => {
                if let Some(function) = self.given.get(&at) {
                    return Ok(Ok(*function));
                }
                self.answer(at, client)?;
                // The first byte is only the place to stop
                at + 1
            }
            Trouble::Full(at) => {
                self.forget_translations();
                at
            }
            Trouble::Again => program_counter(&self.uc),
            Trouble::Cut(at) => at,
            Trouble::Unwatched { block, at } => {
                self.watch_for(at)?;
                block
            }
            Trouble::Wrong(at) => {
                let code = decode(&self.uc, at, 1);
                let Some(i) = code.first() else {
                    return Ok(Err(stop));
                };
                return Ok(self.run_here(i)?.map(|()| i.next_ip()));
            }
            Trouble::Interrupt { number: 3, pc } => match self.short.get(&pc.wrapping_sub(1)) {
                Some(thunk) => *thunk,
                None => return Ok(Err(stop)),
            },
            _ => return Ok(Err(stop)),
        }))
    }

    /// Sets the registers and the stack of a call. Returns the stack pointer that the caller sees, and the bytes
    /// of arguments that the function may remove from there.
    fn enter(&mut self, call: &Call, top: u64) -> Result<(u64, u64)> {
        if call.args.len() > MAX_ARGS {
            return Err(Error::Refused(format!(
                "a call takes at most {MAX_ARGS} arguments"
            )));
        }
        if !self.x64 && call.addr > u32::MAX.into() {
            return Err(Error::Refused(format!(
                "{:#x} is not an address of a 32-bit program",
                call.addr
            )));
        }
        let failed = |e| Error::Refused(format!("the registers can't be set, {e:?}"));
        self.uc.context_restore(&self.start).map_err(failed)?;
        let this = call.this.map(Arg::Int);
        let args = this.iter().chain(call.args);
        let back = self.return_address(call.ret.is_float());
        let mut stack = Vec::with_capacity(8 * (call.args.len() + 5));
        let (entry, pops, sp) = if self.x64 {
            stack.extend(back.to_le_bytes());
            for (index, arg) in args.enumerate() {
                let (value, float) = match *arg {
                    Arg::Int(value) | Arg::I64(value) => (value, false),
                    Arg::F32(value) => (value.into(), true),
                    Arg::F64(value) => (value, true),
                };
                if let Some(reg) = INT_ARGS.get(index) {
                    self.uc.reg_write(*reg, value).map_err(failed)?;
                }
                if float && index < INT_ARGS.len() {
                    // A function with variable arguments reads the integer register, and the others this one
                    let mut wide = [0; 16];
                    wide[..8].copy_from_slice(&value.to_le_bytes());
                    self.uc
                        .reg_write_long(VECTORS[index], &wide)
                        .map_err(failed)?;
                }
                stack.extend(value.to_le_bytes());
            }
            // The function can use the place of the four first arguments even when it has fewer
            let size = (stack.len() as u64 - 8).max(32);
            (top.wrapping_sub(size) & !0xF, 0, Reg::RSP)
        } else {
            let conv = if call.this.is_some() {
                Conv::Thiscall
            } else {
                Conv::Cdecl
            };
            let conv = call.conv.unwrap_or(conv);
            let mut free = conv.registers().iter();
            let mut places: Vec<([u8; 8], usize)> = Vec::new();
            for arg in args {
                let (value, width) = match *arg {
                    Arg::Int(value) => {
                        if !(i32::MIN.into()..=u32::MAX.into()).contains(&(value as i64)) {
                            return Err(Error::Refused(format!(
                                "{value:#x} doesn't fit in 32 bits, pass it as i64"
                            )));
                        }
                        let value = value & 0xFFFF_FFFF;
                        if let Some(reg) = free.next() {
                            self.uc.reg_write(*reg, value).map_err(failed)?;
                            continue;
                        }
                        (value, 4)
                    }
                    Arg::F32(value) => (value.into(), 4),
                    Arg::I64(value) | Arg::F64(value) => (value, 8),
                };
                places.push((value.to_le_bytes(), width));
            }
            if conv == Conv::Borland {
                // Its arguments are pushed from left to right
                places.reverse();
            }
            stack.extend((back as u32).to_le_bytes());
            places
                .iter()
                .for_each(|(raw, width)| stack.extend(&raw[..*width]));
            let size = stack.len() as u64 - 4;
            (top.wrapping_sub(size) & !0xF, size, Reg::ESP)
        };
        let word = self.word() as u64;
        // The stack pointer of an outer call can be anywhere, and then this memory is not mapped
        self.poke(entry.wrapping_sub(word), &stack)?;
        self.uc
            .reg_write(sp, entry.wrapping_sub(word))
            .map_err(failed)?;
        Ok((entry, pops))
    }

    /// Runs until the function returns, answering the replaced ones on the way.
    fn run(&mut self, call: &Call, budget: &Budget, client: &mut Client) -> Result<()> {
        let until = self.end_address(call.ret.is_float());
        let (mut pc, mut regions) = (call.addr, usize::MAX);
        loop {
            if regions != self.region_count()
                && let Some((ranges, _)) = self.uc.get_data().reads.borrow_mut().as_mut()
            {
                regions = self.region_count();
                *ranges = self.named_ranges();
            }
            self.uc.get_data().stop.set(None);
            let result = self.start(pc, until);
            let mut stop = self.uc.get_data().stop.take();
            if stop.is_none() && result.is_ok() {
                let at = program_counter(&self.uc);
                if at == until {
                    return Ok(());
                }
                stop = self.uc.get_data().pages.why(at);
            }
            if let Some(why) = stop {
                let next = match why {
                    // The client called the address that an import had, for the function that was there
                    Trouble::Thunk(at) if at == call.addr && !self.uc.get_data().is_import(at) => {
                        self.answer(at, client).map(|()| Ok(at + 1))
                    }
                    why => self.resume(why, client),
                };
                stop = Some(match next.map_err(|e| self.blame(e, call.addr))? {
                    Ok(next) if Instant::now() < self.uc.get_data().deadline.get() => {
                        pc = next;
                        continue;
                    }
                    Ok(_) => Trouble::Seconds,
                    Err(why) => why,
                });
            }
            let fault = self.explain(call, budget, stop, result.err());
            if budget.outer_instructions && matches!(stop, Some(Trouble::Instructions)) {
                // The next block may be shorter than the one that didn't fit, and the limit is over
                self.uc.get_data().left.set(0);
            }
            return Err(fault);
        }
    }

    /// Runs the emulator until it gets to an address or to one of the ends that the pages have, or a hook stops it.
    fn start(&mut self, at: u64, until: u64) -> std::result::Result<(), uc_error> {
        let pages = &self.uc.get_data().pages;
        let (stale, mut ends) = (pages.take_stale(), pages.ends(at));
        if stale {
            self.uc.ctl_flush_tlb()?;
        }
        if ends.is_empty() {
            self.uc.ctl_exits_disable()?;
        } else {
            ends.push(until);
            self.uc.ctl_exits_enable()?;
            self.uc.ctl_set_exits(&ends)?;
        }
        self.uc.get_data().running.set(true);
        let result = self.uc.emu_start(at, until, 0, 0);
        self.uc.get_data().running.set(false);
        result
    }

    /// Adds the function that was called to the fault of a replaced one.
    fn blame(&self, e: Error, addr: u64) -> Error {
        match e {
            Error::Fault(text) => {
                Error::Fault(format!("{text}, running {}", self.place_name(addr)))
            }
            e => e,
        }
    }

    /// Runs what stands for a replaced function or import, and leaves the result for the code of the thunk.
    fn answer(&mut self, at: u64, client: &mut Client) -> Result<()> {
        let sp = self.sp();
        if let Some(import) = self.unanswered(at) {
            let (name, caller) = (import_name(import), self.caller(sp));
            let hint = if self.x64 || libc::pops(&import.dll, &import.name).is_some() {
                String::new()
            } else {
                format!(", as {name}@N when it removes N bytes of arguments")
            };
            return Err(Error::Fault(format!(
                "import {name} was called from {caller}, give it a value with --stub or a handler with emu.on{hint}"
            )));
        }
        let index = ((at - self.uc.get_data().thunks.start) / THUNK) as usize;
        let Some(thunk) = self.thunks.get(index).filter(|_| index != 0).cloned() else {
            return Err(Error::Fault(format!(
                "the code jumped to {at:#x}, inside the harness"
            )));
        };
        self.waiting.push(index);
        let value = match thunk.action {
            Action::Builtin(builtin) => self.run_builtin(builtin, &thunk.name, sp, client),
            Action::Client(handler) => {
                self.stop_clock();
                let value = client(self, handler, sp);
                self.start_clock();
                value.and_then(|value| match self.check_result(thunk.ret, value) {
                    Ok(()) => Ok(value),
                    Err(e) => Err(Error::Refused(format!(
                        "the handler of {} gave no result, {e}",
                        thunk.name
                    ))),
                })
            }
        };
        self.waiting.pop();
        self.set_result(index, thunk.ret, value?)
    }

    fn run_builtin(
        &mut self,
        builtin: Builtin,
        name: &str,
        sp: u64,
        client: &mut Client,
    ) -> Result<u64> {
        self.forget_why();
        let mut frame = Frame {
            emu: self,
            client,
            sp,
            error: None,
        };
        let stop = match builtin.run(&mut frame) {
            Ok(value) => return Ok(value_bits(&value)),
            Err(stop) => stop,
        };
        let error = frame.error;
        let caller = self.caller(sp);
        Err(Error::Fault(match (error, stop) {
            (Some(Error::Io(e)), _) => return Err(e.into()),
            (Some(e), _) => format!("{e}\n  called by {name}, called from {caller}"),
            (None, Refusal::BadPointer(p)) => match self.unanswered(p) {
                Some(import) => format!(
                    "{name} got the import {} as data, so write the address of a block with its value to {:#x}, called from {caller}",
                    import_name(import),
                    import.slot
                ),
                None => {
                    let why = self.why_not_brought().map(|why| format!("\n  {why}"));
                    let why = why.unwrap_or_default();
                    format!("{name} got a bad pointer, {p:#x}, from {caller}{why}")
                }
            },
            (None, Refusal::Refused(why)) => format!("{name} stopped, {why}, called from {caller}"),
        }))
    }

    /// Who called the function that has its return address there.
    fn caller(&self, sp: u64) -> String {
        match self.read_word(sp) {
            Ok(back) => self.place_name(back),
            Err(_) => "an unknown place".into(),
        }
    }

    /// The registers and the stack that the convention asks a function to give back.
    fn check_return(&self, addr: u64, entry: u64, pops: u64) -> Result<()> {
        let kept = preserved(self.x64).iter();
        let mut changed: Vec<_> = kept
            .filter(|(reg, value)| self.uc.reg_read(*reg) != Ok(*value))
            .map(|(reg, _)| format!("{reg:?}").to_lowercase())
            .collect();
        if self.x64 {
            let vectors = VECTORS.iter().enumerate().skip(KEPT_VECTORS);
            let vectors = vectors.filter(|(index, reg)| {
                let kept = vector_value(*index);
                self.uc
                    .reg_read_long(**reg)
                    .is_ok_and(|now| now[..] != kept)
            });
            changed.extend(vectors.map(|(index, _)| format!("xmm{index}")));
        }
        if !changed.is_empty() {
            return Err(Error::Fault(format!(
                "{} changed a register it must preserve ({})",
                self.place_name(addr),
                changed.join(", ")
            )));
        }
        let sp = self.sp();
        if sp != entry && sp != entry + pops {
            return Err(Error::Fault(format!(
                "{} left the stack {:+} bytes off, check the arguments and the convention",
                self.place_name(addr),
                sp.wrapping_sub(entry) as i64
            )));
        }
        Ok(())
    }

    /// The fault of a function that didn't put a float where its caller looks for it.
    pub(crate) fn no_float(&self, addr: u64) -> Error {
        let place = if self.x64 { "xmm0" } else { "st(0)" };
        Error::Fault(format!(
            "{} left no number in {place}, where a function returns a float, check --ret",
            self.place_name(addr)
        ))
    }

    fn result(&self, call: &Call) -> Result<u64> {
        let (low, ret) = (self.reg(Reg::RAX, Reg::EAX), call.ret);
        if self.x64
            && ret.is_float()
            && self
                .uc
                .reg_read_long(Reg::XMM0)
                .is_ok_and(|now| now[..] == vector_value(0))
        {
            return Err(self.no_float(call.addr));
        }
        Ok(match (self.x64, ret) {
            (false, _) if ret.is_wide() => self.reg(Reg::RDX, Reg::EDX) << 32 | low,
            (_, Ret::Int | Ret::Sized { .. }) => ret.cut(low),
            (false, _) => {
                let mut raw = [0; 8];
                self.peek(self.float_result(), &mut raw)?;
                u64::from_le_bytes(raw)
            }
            (true, _) => {
                let raw = self.vector(0).unwrap_or(0);
                if ret == Ret::F64 {
                    raw
                } else {
                    f64::from(f32::from_bits(raw as u32)).to_bits()
                }
            }
        })
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::emu::Options;
    use crate::image::Image;

    #[test]
    fn stores_wait_for_what_empties_their_register() {
        let early = |bits| (bits, None);
        let late = |at| (0, Some(at));
        for (code, expected) in [
            ("ddd9", early(0b10)),             // fstp st(1)
            ("d9d9", early(0b10)),             // the other form of it
            ("ddd8 ddd0", early(0)),           // the top is never empty
            ("ddd1 ddd2", early(0b110)),       // fst st(1) and st(2)
            ("d9e8 ddd1", early(1)),           // after a load, st(1) is the top of the start
            ("d9e8 d9e8 ddd1", early(0)),      // and after another one it is in use
            ("ddd8 ddd1", early(0b100)),       // after a register less
            ("ddd1 dec1 ddd1", early(0b110)),  // with one less between two stores
            ("ddd9 ddd7", (0b10, Some(2))),    // the register that the first one takes off
            ("dec1 ddd7", late(2)),            // the same after faddp
            ("ddd8 d9e8 ddd1", early(0b10)),   // a load to the place that was left
            ("ded9 ddd7 d9e8", late(2)),       // fcompp takes two off
            ("ded9 ddd6", late(2)),            // and this is the other one
            ("ddc1 ddd1", late(2)),            // ffree st(1)
            ("ddc1 ddd2", early(0b100)),       // and a store to another one
            ("dfc1 ddd0 ddd7", late(4)),       // ffreep takes one off
            ("dfc2 ddd1", late(2)),            // and empties st(2), which is then st(1)
            ("ddc1 ddd1 ddc2 ddd2", late(2)),  // the first one of two
            ("d9f7 ddd1", early(0b100)),       // fincstp
            ("d9f6 d9f6 ddd1", early(1 << 7)), // fdecstp doesn't fill the register that it gets to
            ("dbe3 d9e8 ddd1", late(4)),       // fninit
            ("dbe3 d9e8 d9e8 ddd1 ddd2", late(8)),
            ("0f77 d9e8 ddd1", late(4)),          // emms
            ("0f0e d9e8 ddd1", late(4)),          // femms
            ("ddd2 d9e5 ddd1", (0b100, Some(4))), // fxam reads the state of a register
            ("d930 ddd1", late(2)),               // fnstenv [eax]
            ("d920 ddd1", late(2)),               // fldenv
            ("dd30 ddd1", late(2)),               // fnsave
            ("dd20 ddd1", late(2)),               // frstor
            ("0fae00 ddd1", late(3)),             // fxsave
            ("0fae08 ddd1", late(3)),             // fxrstor
            ("dd10 dfe0 ddd1", early(0b10)),      // a store to memory and fnstsw
        ] {
            let raw: Vec<u8> = code.split(' ').flat_map(hex).collect();
            let code: Vec<_> = Decoder::new(32, &raw, DecoderOptions::NONE)
                .iter()
                .collect();
            let found = stores(&code);
            assert_eq!((found.early, found.late), expected, "{raw:x?}");
        }
    }

    #[test]
    fn what_is_translated_takes_room_once() {
        // The first function returns 7. The second one jumps to a row that is too long for a block, right where a run
        // has to end, which takes a block without instructions
        let functions = [
            hex("b807000000c3"),
            [
                &hex("e98900000090"),
                &hex("d9c9").repeat(668)[..],
                &hex("c3"),
            ]
            .concat(),
        ];
        let mut memory = vec![0xCC; 3 * PAGE as usize];
        for (page, code) in memory.chunks_mut(PAGE as usize).skip(1).zip(&functions) {
            page[..code.len()].copy_from_slice(code);
        }
        let base = 0x40_0000;
        let image = Image {
            x64: false,
            linker: 14,
            base,
            moved: 0,
            memory,
            sections: vec![base + PAGE],
            writable: Vec::new(),
            code: Vec::new(),
            exports: Vec::new(),
            imports: Vec::new(),
            tls: None,
        };
        let mut emu = Emu::new(image, Options::default()).expect("it opens");
        let mut taken = |page: u64| {
            let before = emu.uc.get_data().translated.get();
            let call = Call {
                addr: base + page * PAGE,
                this: None,
                args: &[],
                conv: None,
                ret: Ret::Int,
                instructions: 1000,
                seconds: 60.0,
                trace: false,
                reads: false,
            };
            emu.call(&call, &mut |_, _, _| Ok(0)).expect("it returns");
            emu.uc.get_data().translated.get() - before
        };
        let first = taken(1);
        assert!(first >= 2 * INSTRUCTION_COST + BLOCK_COST, "{first}");
        // The place where a run ends is translated again in the next one, and so is the block that got to it
        assert_eq!([taken(1), taken(1)], [BLOCK_COST; 2]);
        taken(2);
        let again = taken(2);
        assert_eq!(again, 601 * INSTRUCTION_COST + 12 * BLOCK_COST);
        assert_eq!([taken(2), taken(1)], [again, BLOCK_COST]);
    }

    pub(crate) fn hex(text: &str) -> Vec<u8> {
        let digits = (0..text.len()).step_by(2);
        digits
            .map(|at| u8::from_str_radix(&text[at..at + 2], 16).expect("two digits"))
            .collect()
    }
}
