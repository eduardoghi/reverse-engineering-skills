//! The fixed point against concrete executions.
//!
//! Random programs (blocks of instructions from a subset, random edges with
//! loops, exception edges and calls) run along random paths in a concrete
//! interpreter with a flat memory of bytes. The interpreter keeps, for each
//! register and each byte, whether its value is derived from the stack
//! pointer of the function (a frame address), with the same meaning the
//! domain gives to `Top` and `TopF`. Memory below the entry stack pointer
//! starts with any value, frame addresses included, and memory elsewhere
//! with values that are not. It also keeps every value that the load or the
//! call at each site gave, one of which an `Origin` of the site must be.
//!
//! A call runs an adversarial callee that does everything its summary and
//! the convention allow. It writes the destroyed registers, its own frame
//! below the stack pointer, the return address, the arguments it removes and
//! the memory at the addresses passed in EAX, ECX and EDX and at an address
//! of its own, with any value, a frame address only when it received one (in
//! a register, in its arguments or in memory where one escaped). It removes
//! any amount of stack when the summary does not know it, and may not return
//! when the summary says so.
//!
//! Within the contract every concrete value of a register and of a stack
//! position must belong to its abstract value before each instruction, and so
//! must the public answer of every register, part of one, stack position and
//! position of the frame. When
//! the callee also breaks some hypotheses (it changes a preserved register,
//! removes another amount of stack, returns a frame address it did not
//! receive, writes the frame of its caller above its arguments or the
//! incoming arguments of the caller), every value outside its abstract value
//! must list one of them.

mod definitions;
mod exposure;
mod frame;
mod locals;
mod notes;

pub(super) use frame::notes_of;

use std::cell::Cell;
use std::collections::{HashMap, HashSet};

use iced_x86::{Mnemonic, Register};

use super::super::audit_program;
use super::super::domain::{
    Arena, EAX, EBP, EBX, ECX, EDX, ESP, GPRS, Gpr, Kind, OriginKind, Part, Sets, Value,
};
use super::super::effects::{CallFlow, CallSummary, Preservation, StackDelta};
use super::super::hypotheses::{Hypothesis, HypothesisSet};
use super::super::left::{LEFT_PLACES, Left, Put, Received, Write};
use super::super::points::{self, Position, Read};
use super::super::solve::{
    self, Block, Fixpoint, Program, Succ, Unmetered, VisitOrder, state_height, xorshift,
};
use super::super::state::State;
use super::super::transfer::{self, Cx};
use crate::Va;
use crate::semantics::ops::gpr;
use crate::values::{
    self, Evidence, Resolve, Symbol, SymbolKind, TopCause, Value as Public, ValueAnswer,
};
use crate::x86::{GprMask, Instruction, OperandKind, decode_bytes};

const ESP_E: u8 = 4;

/// An image for the presentation of the answers, which takes the numbers of
/// four ranges of 4 KiB for addresses and EAX for the result of every call.
struct Image;

impl Resolve for Image {
    fn base(&self) -> u64 {
        0
    }

    fn symbol_work(&self) -> u64 {
        1
    }

    fn result_work(&self) -> u64 {
        1
    }

    fn symbol(&self, value: u32) -> Option<Symbol> {
        let kind = match value >> 12 {
            1 => SymbolKind::Code,
            2 => SymbolKind::Data,
            3 => SymbolKind::Import,
            4 => SymbolKind::Export,
            _ => return None,
        };
        Some(Symbol {
            va: Va(u64::from(value)),
            kind,
        })
    }

    fn result(&self, _site: u32) -> Option<Gpr> {
        Some(EAX)
    }
}

/// Public answers checked, by kind, for the counts of the report.
#[derive(Clone, Copy, Debug, Default)]
struct Checked {
    /// One value, a number, an address of the image, an entry value, an
    /// argument or an address of the frame.
    exact: u64,
    /// Some of the bits, or one of a few values.
    partial: u64,
    /// The provenance of the value or none, which nothing local proves.
    weak: u64,
    /// Positions of the frame read, and those where EBP is no frame.
    frame: u64,
    no_frame: u64,
    /// Answers outside the concrete value, each with a broken hypothesis.
    falsified: u64,
}

thread_local! {
    static CHECKED: Cell<Checked> = Cell::new(Checked::default());
}

fn checked(update: impl FnOnce(&mut Checked)) {
    CHECKED.with(|cell| {
        let mut count = cell.get();
        update(&mut count);
        cell.set(count);
    });
}

pub(in crate::dataflow) struct Random(pub(in crate::dataflow) u64);

impl Random {
    fn next(&mut self) -> u64 {
        xorshift(&mut self.0)
    }

    pub(in crate::dataflow) fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    pub(super) fn coin(&mut self, one_in: u64) -> bool {
        self.below(one_in) == 0
    }

    /// An encoded register, ESP rarely.
    fn reg(&mut self) -> u8 {
        if self.coin(12) {
            ESP_E
        } else {
            [0u8, 1, 2, 3, 5, 6, 7][self.below(7) as usize]
        }
    }

    fn reg8(&mut self) -> u8 {
        self.below(8) as u8
    }

    fn imm32(&mut self) -> u32 {
        match self.below(4) {
            0 => self.below(16) as u32,
            1 => (self.below(16) as u32) << 8,
            2 => 0xffff_fff0 | self.below(16) as u32,
            _ => self.next() as u32,
        }
    }
}

fn memory(reg: u8, base: u8, disp: i8) -> Vec<u8> {
    let mut bytes = vec![0x40 | (reg << 3) | base];
    if base == ESP_E {
        bytes.push(0x24);
    }
    bytes.push(disp as u8);
    bytes
}

/// The encoding of the register with the bit offset of a bit instruction on memory.
fn bit_offset(bytes: &[u8]) -> Option<u8> {
    match bytes.strip_prefix(&[0x66]).unwrap_or(bytes) {
        [0x0f, 0xa3 | 0xab | 0xb3 | 0xbb, modrm, ..] => Some(modrm >> 3 & 7),
        _ => None,
    }
}

/// One random instruction of the subset that the interpreter runs.
fn instruction(random: &mut Random) -> Vec<u8> {
    let (d, s) = (random.reg(), random.reg());
    let disp = (4 * random.below(8) as i32 - 16) as i8;
    let mut bytes = match random.below(51) {
        0 => {
            let mut bytes = vec![0xb8 + d];
            bytes.extend_from_slice(&random.imm32().to_le_bytes());
            bytes
        }
        1 => vec![0x89, 0xc0 | (s << 3) | d],
        2 => vec![
            [0x01, 0x29, 0x21, 0x09, 0x31][random.below(5) as usize],
            0xc0 | (s << 3) | d,
        ],
        3 => vec![
            0x83,
            0xc0 | ([0, 1, 4, 5, 6][random.below(5) as usize] << 3) | d,
            random.next() as u8,
        ],
        4 => vec![if random.coin(2) { 0x40 } else { 0x48 } + d],
        5 => vec![0xf7, if random.coin(2) { 0xd8 } else { 0xd0 } | d],
        6 => vec![
            0xc1,
            0xc0 | ([4, 5, 7][random.below(3) as usize] << 3) | d,
            random.below(34) as u8,
        ],
        7 => vec![0xd3, 0xc0 | ([4, 5, 7][random.below(3) as usize] << 3) | d],
        8 => [vec![0x8d], memory(d, s, disp)].concat(),
        9 => {
            let index = loop {
                let index = random.reg();
                if index != ESP_E {
                    break index;
                }
            };
            vec![
                0x8d,
                0x44 | (d << 3),
                ((random.below(4) as u8) << 6) | (index << 3) | s,
                disp as u8,
            ]
        }
        10 if random.coin(2) => vec![0x50 + s],
        10 => vec![0x6a, random.next() as u8],
        11 => vec![0x58 + d],
        12 => vec![0xc9],
        13 => vec![
            0x0f,
            if random.coin(2) { 0xb6 } else { 0xbe },
            0xc0 | (d << 3) | random.reg8(),
        ],
        14 => vec![
            0x0f,
            if random.coin(2) { 0x44 } else { 0x45 },
            0xc0 | (d << 3) | s,
        ],
        15 => vec![0x0f, 0x94, 0xc0 | random.reg8()],
        16 => vec![0x87, 0xc0 | (d << 3) | s],
        17 => vec![0x99],
        18 => vec![0x0f, 0xaf, 0xc0 | (d << 3) | s],
        19 => match random.below(3) {
            0 => vec![0xb0 + random.reg8(), random.next() as u8],
            1 => vec![0x66, 0xb8 + d, random.next() as u8, random.next() as u8],
            _ => vec![0x88, 0xc0 | (random.reg8() << 3) | random.reg8()],
        },
        20 => vec![0xf6, 0xe0 | random.reg8()],
        21 => [vec![0x8b], memory(d, s, disp)].concat(),
        22 => [vec![0x89], memory(d, s, disp)].concat(),
        23 => vec![0xe8, 0, 0, 0, 0],
        24 => vec![0xf3, 0xab],
        25 => vec![0x83, 0xe4, 0xf0],
        26 => vec![0x29, 0xc0 | (s << 3) | ESP_E],
        27 => vec![
            0x83,
            if random.coin(2) { 0xc4 } else { 0xec },
            4 * random.below(8) as u8,
        ],
        28 => match random.below(4) {
            0 => vec![0x86, 0xe0],
            1 => vec![0x80, 0xc0 | random.reg8(), random.next() as u8],
            2 => vec![0x80, 0xe8 | random.reg8(), random.next() as u8],
            _ => vec![0x30, 0xc0 | (random.reg8() << 3) | random.reg8()],
        },
        29 => vec![0x0f, 0xb7, 0xc0 | (d << 3) | s],
        30 => vec![0xc0, 0xf8 | random.reg8(), random.below(10) as u8],
        31 => vec![0x11, 0xc0 | (s << 3) | d],
        33 => vec![0xf3, 0xa5],
        34 => vec![if random.coin(2) { 0x60 } else { 0x61 }],
        35 => vec![0xc8, 4 * random.below(8) as u8, 0, 0],
        36 if random.coin(2) => vec![0x66, 0x0f, 0x6e, 0xc0 | s],
        36 => vec![0x66, 0x0f, 0x7e, 0xc0 | d],
        37 => match random.below(5) {
            0 => vec![0xfe, 0xc0 | random.reg8()],
            1 => vec![0xfe, 0xc8 | random.reg8()],
            2 => vec![0xf6, 0xd8 | random.reg8()],
            3 => vec![0xf6, 0xd0 | random.reg8()],
            _ => vec![0x66, 0x0f, 0x44, 0xc0 | (d << 3) | s],
        },
        38 => [vec![0x88], memory(random.reg8(), s, disp)].concat(),
        39 => [vec![0x87], memory(d, s, disp)].concat(),
        40 => [vec![0x01], memory(d, s, disp)].concat(),
        41 => [vec![0x0f, 0x44], memory(d, s, disp)].concat(),
        42 => [vec![0xff], memory(6, s, disp)].concat(),
        43 => [vec![0x8f], memory(0, s, disp)].concat(),
        44 => [
            vec![0xc7],
            memory(0, s, disp),
            random.imm32().to_le_bytes().to_vec(),
        ]
        .concat(),
        // The block of the thread, at a fixed offset or from a register, and `gs:`.
        45 | 46 => {
            let store = random.coin(2);
            let (opcode, reg) = if store { (0x89, s) } else { (0x8b, d) };
            let offset = [0u8, 0, 4, 8, 0x18, 0x2c, 0x2c, 0x30][random.below(8) as usize];
            match random.below(4) {
                0 => [vec![0x65, opcode], memory(reg, random.reg(), disp)].concat(),
                1 => [vec![0x64, opcode], memory(reg, random.reg(), offset as i8)].concat(),
                // Past the block, where the stack of the machine is.
                2 if random.coin(8) => {
                    let to = (0x5a3c_0000 + 4 * random.below(1024) as u32).wrapping_sub(THREAD);
                    [&[0x64, opcode, 0x05 | (reg << 3)], &to.to_le_bytes()[..]].concat()
                }
                _ => vec![0x64, opcode, 0x05 | (reg << 3), offset, 0, 0, 0],
            }
        }
        // The frame and its locals, the forms most code has.
        47 => match random.below(4) {
            0 => vec![0x89, 0x45 | (s << 3), (disp - 8) as u8],
            1 => vec![0x8b, 0x45 | (d << 3), (disp - 8) as u8],
            2 => vec![0x55],
            _ => vec![0x89, 0xe5],
        },
        // bt, bts, btr and btc on memory with the offset in a register.
        48 | 49 => {
            let size: &[u8] = if random.coin(3) { &[0x66] } else { &[] };
            let opcode = [0xa3, 0xab, 0xb3, 0xbb][random.below(4) as usize];
            [size, &[0x0f, opcode], &memory(d, s, disp)].concat()
        }
        // push and pop of a segment register.
        50 => [
            vec![0x06],
            vec![0x0e],
            vec![0x16],
            vec![0x1e],
            vec![0x0f, 0xa0],
            vec![0x0f, 0xa8],
            vec![0x07],
            vec![0x0f, 0xa1],
        ][random.below(8) as usize]
            .clone(),
        _ => vec![0xc1, 0xc0 | d, random.below(32) as u8],
    };
    // The idioms on one register.
    if random.coin(20) {
        let r = random.reg();
        bytes = vec![
            [0x31, 0x29, 0x09, 0x21][random.below(4) as usize],
            0xc0 | (r << 3) | r,
        ];
    }
    bytes
}

fn summary(random: &mut Random) -> CallSummary {
    let preservations = [
        Preservation::Measured,
        Preservation::BodyProven,
        Preservation::BodyProvenUnderAbi,
        Preservation::Assumed,
    ];
    let mut preserved = [(1u8, Preservation::Assumed); 4];
    for (at, slot) in preserved.iter_mut().enumerate() {
        let reg = if random.coin(4) {
            random.below(8) as u8
        } else {
            [1u8, 4, 5, 7][at]
        };
        *slot = (reg, preservations[random.below(4) as usize]);
    }
    CallSummary {
        clobbers: GprMask(if random.coin(3) {
            0b1101
        } else {
            random.next() as u16 & 0xff
        }),
        result: GprMask(if random.coin(2) { 1 } else { 0 }),
        preserved,
        stack: match random.below(12) {
            0..=2 => StackDelta::Unknown,
            3 => StackDelta::LinksFrame,
            _ => StackDelta::CalleePops(4 * random.below(4) as u16),
        },
        flow: [
            CallFlow::Returns,
            CallFlow::MayNotReturn,
            CallFlow::NoReturn,
        ][random.below(3) as usize],
        stack_hypotheses: if random.coin(2) {
            HypothesisSet::EMPTY
        } else {
            HypothesisSet::of(Hypothesis::RtlMeasured)
        },
        caller_frame: random.coin(4),
        proof: match preserved[0].1 {
            Preservation::BodyProven => HypothesisSet::of(Hypothesis::PrivateFrame),
            _ => HypothesisSet::EMPTY,
        },
        left: Left::NOTHING,
        may: crate::dataflow::MayLeave::NOTHING,
        writes_nothing: false,
        moves_stack: false,
        // Apart, so that the other draws do not depend on it.
        gives_eax: match Random(random.0 ^ 0x5be0_cd19_137e_2179).coin(6) {
            true => crate::dataflow::GivesBack::Received,
            false => crate::dataflow::GivesBack::Unknown,
        },
        uses: GprMask(0),
    }
}

/// A program with its decoded instructions per block.
pub(super) struct Sample {
    pub program: Program,
    code: Vec<Vec<Instruction>>,
}

/// Builds a program from the bytes of each block and its successors
/// (target and whether the edge is an exception edge). Calls take the
/// summaries in order.
pub(super) fn build(
    blocks: &[Vec<Vec<u8>>],
    succs: &[Vec<(u32, bool)>],
    summaries: Vec<CallSummary>,
) -> Sample {
    let mut program = Program {
        summaries,
        ..Program::default()
    };
    let mut code = Vec::new();
    let mut address = 0x40_1000u64;
    let mut calls = 0u32;
    for (at, block) in blocks.iter().enumerate() {
        let first_op = program.ops.len() as u32;
        let mut instructions = Vec::new();
        for bytes in block {
            let instruction = decode_bytes(bytes, Va(address)).expect("valid instruction");
            assert_eq!(usize::from(instruction.len), bytes.len(), "{bytes:02x?}");
            address += bytes.len() as u64;
            let op = transfer::lower(&instruction, || {
                calls += 1;
                calls - 1
            });
            program.first_dwords.note(
                program.ops.len() as u32,
                &op,
                &program.summaries,
                &program.writes,
            );
            program.ops.push(op);
            program
                .sites
                .push((address - bytes.len() as u64 - 0x40_0000) as u32);
            instructions.push(instruction);
        }
        let first_succ = program.succs.len() as u32;
        for &(target, exceptional) in &succs[at] {
            program.succs.push(Succ {
                target,
                exceptional,
            });
        }
        program.blocks.push(Block {
            first_op,
            ops: program.ops.len() as u32 - first_op,
            first_succ,
            succs: program.succs.len() as u32 - first_succ,
            return_pop: None,
            jumps_out: false,
            is_finally_end: false,
            saves_ebp: None,
        });
        code.push(instructions);
    }
    Sample { program, code }
}

pub(super) fn random_sample(random: &mut Random) -> Sample {
    let (blocks, succs, summaries) = random_blocks(random);
    build(&blocks, &succs, summaries)
}

/// A random program whose entry opens a frame, `push ebp; mov ebp, esp`, so
/// that its positions are also read through EBP.
fn framed_sample(random: &mut Random) -> Sample {
    let (mut blocks, succs, summaries) = random_blocks(random);
    blocks[0].splice(0..0, [vec![0x55], vec![0x89, 0xe5]]);
    build(&blocks, &succs, summaries)
}

/// The blocks, edges and call summaries of a random program.
#[allow(clippy::type_complexity)]
fn random_blocks(
    random: &mut Random,
) -> (Vec<Vec<Vec<u8>>>, Vec<Vec<(u32, bool)>>, Vec<CallSummary>) {
    let count = 1 + random.below(7) as usize;
    let mut blocks = Vec::new();
    let mut succs = Vec::new();
    let mut summaries = Vec::new();
    for _ in 0..count {
        let mut block = Vec::new();
        for _ in 0..1 + random.below(6) {
            let bytes = instruction(random);
            if bytes[0] == 0xe8 {
                summaries.push(summary(random));
                // Often only the stack gives the callee a frame address.
                if random.coin(2) {
                    block.extend([vec![0x31, 0xc0], vec![0x31, 0xc9], vec![0x31, 0xd2]]);
                }
            }
            // Often the bit offset reaches only the positions near the address.
            if let Some(reg) = bit_offset(&bytes)
                && random.coin(2)
            {
                let offset = random.below(512) as i32 - 256;
                block.push([&[0xb8 + reg], &offset.to_le_bytes()[..]].concat());
            }
            block.push(bytes);
        }
        blocks.push(block);
        let mut targets = Vec::new();
        for _ in 0..random.below(3) {
            targets.push((random.below(count as u64) as u32, random.coin(8)));
        }
        succs.push(targets);
    }
    (blocks, succs, summaries)
}

/// Bytes above the entry stack pointer that hold the return address and the
/// incoming arguments, which start without frame addresses.
const ARGS: u32 = 64;
/// Bytes below the entry stack pointer that the stack of the function may
/// use, which start with any value.
const STACK: u32 = 0x4000;

/// A byte of memory, its value, whether the value is a frame address,
/// whether it was written at a frame address and whether the function wrote
/// it (not a callee, nor the memory it started with).
#[derive(Clone, Copy)]
struct Byte {
    value: u8,
    frame: bool,
    in_frame: bool,
    own: bool,
}

/// The address of the block of the thread.
const THREAD: u32 = 0x7ffd_e000;

/// A read or a write of memory by an instruction of the function, and not by a callee.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Access {
    write: bool,
    address: u32,
    size: u32,
    value: u32,
    /// Whether the value is a frame address.
    frame: bool,
    /// Whether a write was at a frame address.
    in_frame: bool,
}

/// A concrete machine. `frame[r]` tells whether register `r` holds a value
/// derived from the stack pointer of the function. Each byte of memory has
/// the same mark for its value, and another for whether the address it was
/// written at was derived from the stack pointer. `xmm` is XMM0 and its mark, and `crossed` whether the
/// path crossed a call that may not return.
struct Machine {
    regs: [u32; GPRS],
    frame: [bool; GPRS],
    entry: [u32; GPRS],
    memory: HashMap<u32, Byte>,
    /// The first value of every byte that memory gave.
    initial: HashMap<u32, u8>,
    xmm: (u32, bool),
    crossed: bool,
    /// Whether a callee writes, so the bytes it writes are not the
    /// function's own.
    in_callee: bool,
    /// The site of the instruction that runs.
    site: u32,
    /// Every value that a load or a call of each site gave on the path, which
    /// an `Origin` of the site names one of.
    produced: HashSet<(u32, OriginKind, u32)>,
    /// The direction flag, set when the string instructions go down.
    down: bool,
    /// The byte that every read gives, so that no value depends on where it was read.
    uniform: Option<u8>,
    /// What the instruction that runs read and wrote.
    accesses: Vec<Access>,
    /// The stack and the block of the thread have only the frame addresses that are written there.
    clean: bool,
}

/// Field of a register as iced names it, `(index, mask, shift)`.
fn field(register: Register) -> (usize, u32, u32) {
    let reg = usize::from(gpr(register).expect("general register"));
    match register.size() {
        4 => (reg, u32::MAX, 0),
        2 => (reg, 0xffff, 0),
        _ if matches!(
            register,
            Register::AH | Register::BH | Register::CH | Register::DH
        ) =>
        {
            (reg, 0xff, 8)
        }
        _ => (reg, 0xff, 0),
    }
}

impl Machine {
    fn new(random: &mut Random) -> Self {
        let mut regs = [0u32; GPRS];
        for value in &mut regs {
            *value = random.imm32();
        }
        // Far from the small values that arithmetic on constants gives, so that
        // only frame addresses reach the stack.
        let esp = 0x5a3c_0000 + 4 * random.below(1024) as u32;
        regs[usize::from(ESP)] = esp;
        let mut frame = [false; GPRS];
        frame[usize::from(ESP)] = true;
        let mut memory = HashMap::new();
        let mut initial = HashMap::new();
        for at in 0..ARGS / 4 {
            let value = random.imm32();
            for (byte, part) in value.to_le_bytes().into_iter().enumerate() {
                memory.insert(
                    esp + 4 * at + byte as u32,
                    Byte {
                        value: part,
                        frame: false,
                        in_frame: true,
                        own: false,
                    },
                );
                initial.insert(esp + 4 * at + byte as u32, part);
            }
        }
        Machine {
            regs,
            frame,
            entry: regs,
            memory,
            initial,
            xmm: (random.imm32(), random.coin(2)),
            crossed: false,
            in_callee: false,
            site: 0,
            produced: HashSet::new(),
            down: false,
            uniform: None,
            accesses: Vec::new(),
            clean: false,
        }
    }

    fn entry_esp(&self) -> u32 {
        self.entry[usize::from(ESP)]
    }

    /// Whether `address` is below the entry stack pointer, in the frame of
    /// the function.
    fn below(&self, address: u32) -> bool {
        (address.wrapping_sub(self.entry_esp()) as i32) < 0
    }

    fn get(&self, register: Register) -> (u32, bool) {
        let (reg, mask, shift) = field(register);
        ((self.regs[reg] >> shift) & mask, self.frame[reg])
    }

    /// A full write replaces the frame mark, a partial one adds to it.
    fn set(&mut self, register: Register, value: u32, frame: bool) {
        let (reg, mask, shift) = field(register);
        if mask == u32::MAX {
            self.regs[reg] = value;
            self.frame[reg] = frame;
        } else {
            self.regs[reg] = (self.regs[reg] & !(mask << shift)) | ((value & mask) << shift);
            self.frame[reg] |= frame;
        }
    }

    fn byte(&mut self, address: u32, random: &mut Random) -> (u8, bool) {
        if let Some(byte) = self.uniform {
            return (byte, false);
        }
        if let Some(byte) = self.memory.get(&address) {
            return (byte.value, byte.frame);
        }
        // The stack below the entry may hold anything. A random address
        // outside it is taken as memory that no frame address reached.
        let stack = self.below(address) && self.entry_esp().wrapping_sub(address) <= STACK;
        let byte = Byte {
            value: random.next() as u8,
            frame: stack && !self.clean && random.coin(3),
            in_frame: stack,
            own: false,
        };
        self.memory.insert(address, byte);
        self.initial.insert(address, byte.value);
        (byte.value, byte.frame)
    }

    /// Reads memory for a load of the running instruction, which produces the value.
    fn load(&mut self, address: u32, size: u32, random: &mut Random) -> (u32, bool) {
        let (value, frame) = self.read(address, size, random);
        self.produced.insert((self.site, OriginKind::Load, value));
        (value, frame)
    }

    fn read(&mut self, address: u32, size: u32, random: &mut Random) -> (u32, bool) {
        let mut value = 0u32;
        let mut frame = false;
        for at in 0..size {
            let (byte, mark) = self.byte(address.wrapping_add(at), random);
            value |= u32::from(byte) << (8 * at);
            frame |= mark;
        }
        self.note(false, address, size, value, frame, false);
        (value, frame)
    }

    fn note(
        &mut self,
        write: bool,
        address: u32,
        size: u32,
        value: u32,
        frame: bool,
        in_frame: bool,
    ) {
        if !self.in_callee {
            self.accesses.push(Access {
                write,
                address,
                size,
                value,
                frame,
                in_frame,
            });
        }
    }

    /// Writes `value`, whose frame mark is `frame`, at `address`, which is a
    /// frame address when `in_frame`.
    fn write(&mut self, address: u32, size: u32, value: u32, frame: bool, in_frame: bool) {
        self.note(true, address, size, value, frame, in_frame);
        for at in 0..size {
            self.memory.insert(
                address.wrapping_add(at),
                Byte {
                    value: (value >> (8 * at)) as u8,
                    frame,
                    in_frame,
                    own: !self.in_callee,
                },
            );
        }
    }

    fn mem_operand(instruction: &Instruction) -> crate::x86::MemoryOperand {
        instruction
            .operands()
            .iter()
            .find_map(|operand| match operand.kind {
                OperandKind::Memory(memory) => Some(memory),
                _ => None,
            })
            .expect("memory operand")
    }

    fn address(&self, instruction: &Instruction) -> u32 {
        let memory = Self::mem_operand(instruction);
        let start = if memory.segment == Register::FS {
            THREAD
        } else {
            0
        };
        let part = |register: Register| match register {
            Register::None => 0,
            register => self.get(register).0,
        };
        let address = part(memory.base)
            .wrapping_add(part(memory.index).wrapping_mul(u32::from(memory.scale)))
            .wrapping_add(memory.displacement);
        match memory.address_size {
            crate::x86::CodeSize::Code16 => start.wrapping_add(address & 0xffff),
            _ => start.wrapping_add(address),
        }
    }

    fn address_frame(&self, instruction: &Instruction) -> bool {
        let memory = Self::mem_operand(instruction);
        [memory.base, memory.index]
            .into_iter()
            .any(|register| register != Register::None && self.get(register).1)
    }

    fn size(instruction: &Instruction) -> u32 {
        Self::mem_operand(instruction).size.size() as u32
    }

    fn operand(
        &mut self,
        instruction: &Instruction,
        at: usize,
        random: &mut Random,
    ) -> (u32, bool) {
        match instruction.operands()[at].kind {
            OperandKind::Register(register) => self.get(register),
            OperandKind::Immediate { value, .. } => (value, false),
            OperandKind::Memory(_) => {
                let address = self.address(instruction);
                let size = Self::size(instruction);
                let (value, frame) = self.load(address, size, random);
                // The block of the thread has addresses of the stack.
                let thread = Self::mem_operand(instruction).segment == Register::FS;
                let variables = address.wrapping_sub(THREAD + 0x2c) < 4;
                (
                    value,
                    frame || (thread && !variables && !self.clean && random.coin(2)),
                )
            }
            kind => panic!("operand {kind:?}"),
        }
    }

    /// Writes the destination operand, a register or memory.
    fn put(&mut self, instruction: &Instruction, at: usize, value: u32, frame: bool) {
        match instruction.operands()[at].kind {
            OperandKind::Register(register) => self.set(register, value, frame),
            OperandKind::Memory(_) => {
                let address = self.address(instruction);
                let size = Self::size(instruction);
                let in_frame = self.address_frame(instruction);
                self.write(address, size, value, frame, in_frame);
            }
            kind => panic!("destination {kind:?}"),
        }
    }

    fn dst(instruction: &Instruction) -> Register {
        match instruction.operands()[0].kind {
            OperandKind::Register(register) => register,
            kind => panic!("destination {kind:?}"),
        }
    }

    fn segment(instruction: &Instruction) -> bool {
        matches!(
            instruction.operands()[0].kind,
            OperandKind::Register(register) if register.is_segment_register()
        )
    }

    fn push(&mut self, value: u32, frame: bool) {
        let esp = self.regs[usize::from(ESP)].wrapping_sub(4);
        self.regs[usize::from(ESP)] = esp;
        let in_frame = self.frame[usize::from(ESP)];
        self.write(esp, 4, value, frame, in_frame);
    }

    fn pop(&mut self, random: &mut Random) -> (u32, bool) {
        let esp = self.regs[usize::from(ESP)];
        let value = self.load(esp, 4, random);
        self.regs[usize::from(ESP)] = esp.wrapping_add(4);
        value
    }

    /// Whether a frame address is in memory a callee may reach, written at
    /// an address that is not a frame address or in the incoming arguments.
    fn escaped(&self) -> bool {
        self.memory
            .iter()
            .any(|(&address, byte)| byte.frame && (!byte.in_frame || !self.below(address)))
    }

    /// Runs `instruction`. `false` when the path ends there, a call that
    /// does not return.
    fn step(
        &mut self,
        instruction: &Instruction,
        summaries: &[CallSummary],
        call: &mut usize,
        broken: HypothesisSet,
        random: &mut Random,
    ) -> bool {
        use Mnemonic as M;
        self.accesses.clear();
        let size_mask = |register: Register| match register.size() {
            1 => 0xffu32,
            2 => 0xffff,
            _ => u32::MAX,
        };
        let operands = instruction.operands();
        match instruction.mnemonic {
            M::Mov | M::Movzx => {
                let (value, frame) = self.operand(instruction, 1, random);
                self.put(instruction, 0, value, frame);
            }
            M::Movsx => {
                let (value, frame) = self.operand(instruction, 1, random);
                let value = match operands[1].kind {
                    OperandKind::Register(source) if source.size() == 1 => {
                        value as u8 as i8 as i32 as u32
                    }
                    _ => value as u16 as i16 as i32 as u32,
                };
                self.set(Self::dst(instruction), value, frame);
            }
            M::Add | M::Sub | M::And | M::Or | M::Xor | M::Adc | M::Sbb => {
                let same = operands[0].kind == operands[1].kind;
                let (a, fa) = self.operand(instruction, 0, random);
                let (b, fb) = self.operand(instruction, 1, random);
                let (value, frame) = match instruction.mnemonic {
                    M::Sub | M::Xor if same => (0, false),
                    M::And | M::Or if same => (a, fa),
                    M::Add => (a.wrapping_add(b), fa || fb),
                    M::Adc => (
                        a.wrapping_add(b).wrapping_add(random.below(2) as u32),
                        fa || fb,
                    ),
                    M::Sbb => (
                        a.wrapping_sub(b).wrapping_sub(random.below(2) as u32),
                        fa || fb,
                    ),
                    M::Sub => (a.wrapping_sub(b), fa != fb),
                    M::And => (a & b, fa || fb),
                    M::Or => (a | b, fa || fb),
                    _ => (a ^ b, fa || fb),
                };
                match operands[0].kind {
                    // A partial idiom keeps the mark of the bits it does not write.
                    OperandKind::Register(dst) => self.set(dst, value & size_mask(dst), frame),
                    _ => self.put(instruction, 0, value, frame),
                }
            }
            M::Inc | M::Dec | M::Neg | M::Not => {
                let dst = Self::dst(instruction);
                let (a, frame) = self.get(dst);
                let value = match instruction.mnemonic {
                    M::Inc => a.wrapping_add(1),
                    M::Dec => a.wrapping_sub(1),
                    M::Neg => a.wrapping_neg(),
                    _ => !a,
                };
                self.set(dst, value, frame);
            }
            M::Shl | M::Shr | M::Sar | M::Rol => {
                let dst = Self::dst(instruction);
                let (a, fa) = self.get(dst);
                let (count, fc) = self.operand(instruction, 1, random);
                let count = count & 31;
                if count != 0 {
                    let bits = 8 * dst.size() as u32;
                    let value = match instruction.mnemonic {
                        M::Shl => a.wrapping_shl(count),
                        M::Shr => a.wrapping_shr(count),
                        M::Sar => {
                            let signed = ((a << (32 - bits)) as i32) >> (32 - bits);
                            (signed >> count) as u32
                        }
                        _ => a.rotate_left(count),
                    };
                    self.set(dst, value, fa || fc);
                }
            }
            M::Lea => {
                let value = self.address(instruction);
                let frame = self.address_frame(instruction);
                self.set(Self::dst(instruction), value, frame);
            }
            // The slot keeps its high half.
            M::Push if Self::segment(instruction) => {
                let esp = self.regs[usize::from(ESP)].wrapping_sub(4);
                self.regs[usize::from(ESP)] = esp;
                let in_frame = self.frame[usize::from(ESP)];
                self.write(esp, 2, random.next() as u32 & 0xffff, false, in_frame);
            }
            M::Pop if Self::segment(instruction) => {
                self.pop(random);
            }
            M::Push => {
                let (value, frame) = self.operand(instruction, 0, random);
                self.push(value, frame);
            }
            M::Pop => {
                let (value, frame) = self.pop(random);
                // The address of a pop into memory uses ESP after the pop.
                self.put(instruction, 0, value, frame);
            }
            M::Leave => {
                self.regs[usize::from(ESP)] = self.regs[7];
                self.frame[usize::from(ESP)] = self.frame[7];
                let (value, frame) = self.pop(random);
                self.regs[7] = value;
                self.frame[7] = frame;
            }
            M::Cmove | M::Cmovne => {
                // The source is read whatever the condition.
                let (value, frame) = self.operand(instruction, 1, random);
                if random.coin(2) {
                    self.set(Self::dst(instruction), value, frame);
                }
            }
            M::Sete => {
                let bit = random.below(2) as u32;
                self.set(Self::dst(instruction), bit, false);
            }
            M::Xchg => match (operands[0].kind, operands[1].kind) {
                (OperandKind::Register(a), OperandKind::Register(b)) => {
                    let (va, fa) = self.get(a);
                    let (vb, fb) = self.get(b);
                    if field(a).0 == field(b).0 && a != b {
                        // Two views of one register keep its mark.
                        self.set(a, vb, false);
                        self.set(b, va, false);
                    } else {
                        self.set(a, vb, fb);
                        self.set(b, va, fa);
                    }
                }
                (memory, OperandKind::Register(reg)) | (OperandKind::Register(reg), memory) => {
                    assert!(matches!(memory, OperandKind::Memory(_)));
                    let address = self.address(instruction);
                    let size = Self::size(instruction);
                    let (loaded, fl) = self.load(address, size, random);
                    let (old, fo) = self.get(reg);
                    let in_frame = self.address_frame(instruction);
                    self.write(address, size, old, fo, in_frame);
                    self.set(reg, loaded, fl);
                }
                kinds => panic!("xchg {kinds:?}"),
            },
            M::Bt | M::Bts | M::Btr | M::Btc => {
                let (offset, fo) = self.operand(instruction, 1, random);
                let size = Self::size(instruction);
                let bits = 8 * size as i32;
                let offset = (offset << (32 - bits)) as i32 >> (32 - bits);
                let bit = 1 << offset.rem_euclid(bits);
                let address = self
                    .address(instruction)
                    .wrapping_add_signed(offset.div_euclid(bits) * size as i32);
                let in_frame = self.address_frame(instruction) || fo;
                let (value, frame) = self.load(address, size, random);
                let value = match instruction.mnemonic {
                    M::Bt => return true,
                    M::Bts => value | bit,
                    M::Btr => value & !bit,
                    _ => value ^ bit,
                };
                self.write(address, size, value, frame || fo, in_frame);
            }
            M::Cdq => {
                let (eax, frame) = self.get(Register::EAX);
                self.set(Register::EDX, ((eax as i32) >> 31) as u32, frame);
            }
            M::Imul if operands.len() == 1 => {
                let (a, fa) = self.get(Register::EAX);
                let (b, fb) = self.operand(instruction, 0, random);
                let product = i64::from(a as i32) * i64::from(b as i32);
                self.set(Register::EAX, product as u32, fa || fb);
                self.set(Register::EDX, (product >> 32) as u32, fa || fb);
            }
            M::Imul if operands.len() == 3 => {
                let (a, fa) = self.operand(instruction, 1, random);
                let (b, _) = self.operand(instruction, 2, random);
                self.set(Self::dst(instruction), a.wrapping_mul(b), fa);
            }
            M::Imul => {
                let dst = Self::dst(instruction);
                let (a, fa) = self.get(dst);
                let (b, fb) = self.operand(instruction, 1, random);
                self.set(dst, a.wrapping_mul(b), fa || fb);
            }
            M::Mul if instruction.access.write_gpr.contains(Register::EDX) => {
                let (a, fa) = self.get(Register::EAX);
                let (b, fb) = self.operand(instruction, 0, random);
                let product = u64::from(a) * u64::from(b);
                self.set(Register::EAX, product as u32, fa || fb);
                self.set(Register::EDX, (product >> 32) as u32, fa || fb);
            }
            M::Mulx => {
                let (a, fa) = self.get(Register::EDX);
                let (b, fb) = self.operand(instruction, 2, random);
                let product = u64::from(a) * u64::from(b);
                for (at, half) in [(1, product as u32), (0, (product >> 32) as u32)] {
                    self.put(instruction, at, half, fa || fb);
                }
            }
            M::Shld => {
                let (a, fa) = self.operand(instruction, 0, random);
                let (b, fb) = self.operand(instruction, 1, random);
                let (count, fc) = self.operand(instruction, 2, random);
                let count = count & 31;
                if count != 0 {
                    let value = a << count | b >> (32 - count);
                    self.put(instruction, 0, value, fa || fb || fc);
                }
            }
            M::Bswap => {
                let dst = Self::dst(instruction);
                let (value, frame) = self.get(dst);
                self.set(dst, value.swap_bytes(), frame);
            }
            M::Cwde => {
                let (value, frame) = self.get(Register::AX);
                self.set(Register::EAX, value as u16 as i16 as u32, frame);
            }
            M::Xlatb => {
                let (al, fa) = self.get(Register::AL);
                let (ebx, _) = self.get(Register::EBX);
                let (value, frame) = self.load(ebx.wrapping_add(al), 1, random);
                self.set(Register::AL, value, frame || fa);
            }
            M::Cmpxchg8b => {
                let address = self.address(instruction);
                let in_frame = self.address_frame(instruction);
                let old = [0, 4].map(|at| self.load(address.wrapping_add(at), 4, random));
                let new = if random.coin(2) {
                    [Register::EBX, Register::ECX].map(|register| self.get(register))
                } else {
                    old
                };
                for (at, (value, frame)) in new.into_iter().enumerate() {
                    let address = address.wrapping_add(4 * at as u32);
                    self.write(address, 4, value, frame, in_frame);
                }
                if new == old {
                    self.set(Register::EAX, old[0].0, old[0].1);
                    self.set(Register::EDX, old[1].0, old[1].1);
                }
            }
            M::Mul => {
                let (al, fa) = self.get(Register::AL);
                let (b, fb) = self.operand(instruction, 0, random);
                self.set(Register::AX, al.wrapping_mul(b) & 0xffff, fa || fb);
            }
            M::Movsb
            | M::Movsw
            | M::Movsd
            | M::Stosb
            | M::Stosw
            | M::Stosd
            | M::Lodsb
            | M::Lodsw
            | M::Lodsd
            | M::Scasb
            | M::Scasw
            | M::Scasd
            | M::Cmpsb
            | M::Cmpsw
            | M::Cmpsd => self.string(instruction, random),
            M::Std => self.down = true,
            M::Cld => self.down = false,
            M::Pushad => {
                let esp = self.get(Register::ESP);
                for register in [Register::EAX, Register::ECX, Register::EDX, Register::EBX] {
                    let (value, frame) = self.get(register);
                    self.push(value, frame);
                }
                self.push(esp.0, esp.1);
                for register in [Register::EBP, Register::ESI, Register::EDI] {
                    let (value, frame) = self.get(register);
                    self.push(value, frame);
                }
            }
            M::Popad => {
                for register in [Register::EDI, Register::ESI, Register::EBP] {
                    let (value, frame) = self.pop(random);
                    self.set(register, value, frame);
                }
                self.pop(random);
                for register in [Register::EBX, Register::EDX, Register::ECX, Register::EAX] {
                    let (value, frame) = self.pop(random);
                    self.set(register, value, frame);
                }
            }
            M::Enter => {
                let (size, _) = self.operand(instruction, 0, random);
                let (ebp, frame) = self.get(Register::EBP);
                self.push(ebp, frame);
                let (esp, frame) = self.get(Register::ESP);
                self.set(Register::EBP, esp, frame);
                self.set(Register::ESP, esp.wrapping_sub(size), frame);
            }
            M::Movd => match operands[0].kind {
                OperandKind::Register(register) if gpr(register).is_some() => {
                    let (value, frame) = self.xmm;
                    self.set(register, value, frame);
                }
                _ => self.xmm = self.operand(instruction, 1, random),
            },
            M::Xadd => {
                let (old, fo) = self.operand(instruction, 0, random);
                let (add, fa) = self.operand(instruction, 1, random);
                let sum = old.wrapping_add(add);
                // The address of the memory is that from before the register changes. In two
                // registers that are the same one, the sum stays.
                if let OperandKind::Memory(_) = operands[0].kind {
                    self.put(instruction, 0, sum, fo || fa);
                    self.put(instruction, 1, old, fo);
                } else {
                    self.put(instruction, 1, old, fo);
                    self.put(instruction, 0, sum, fo || fa);
                }
            }
            M::Cmpxchg => {
                let (old, fo) = self.operand(instruction, 0, random);
                let (new, fn_) = self.operand(instruction, 1, random);
                // The processor writes the memory in both cases.
                if random.coin(2) {
                    self.put(instruction, 0, new, fn_);
                } else {
                    self.put(instruction, 0, old, fo);
                    self.set(Register::EAX, old, fo);
                }
            }
            M::Call => {
                let summary = summaries[*call];
                *call += 1;
                return self.call(&summary, broken, random);
            }
            mnemonic => panic!("the interpreter has no rule for {mnemonic:?}"),
        }
        true
    }

    /// A string instruction, with a repeat prefix or without one, at addresses of 32 or 16 bits.
    fn string(&mut self, instruction: &Instruction, random: &mut Random) {
        use Mnemonic as M;
        use Register as R;
        let size = instruction.memory_size.size() as u32;
        let short = instruction.operands().iter().any(|operand| {
            matches!(operand.kind, OperandKind::Memory(memory)
                if memory.address_size == crate::x86::CodeSize::Code16)
        });
        let [source, target, counter, value] = match (short, size) {
            (true, 1) => [R::SI, R::DI, R::CX, R::AL],
            (true, 2) => [R::SI, R::DI, R::CX, R::AX],
            (true, _) => [R::SI, R::DI, R::CX, R::EAX],
            (false, 1) => [R::ESI, R::EDI, R::ECX, R::AL],
            (false, 2) => [R::ESI, R::EDI, R::ECX, R::AX],
            (false, _) => [R::ESI, R::EDI, R::ECX, R::EAX],
        };
        let repeated = instruction.prefixes.0 & !crate::x86::Prefixes::SEGMENT != 0;
        let (count, fc) = if repeated {
            self.get(counter)
        } else {
            (1, false)
        };
        let step = if self.down { size.wrapping_neg() } else { size };
        let (esi, fs) = self.get(source);
        let (edi, fd) = self.get(target);
        let (from, to) = match instruction.mnemonic {
            M::Movsb | M::Movsw | M::Movsd | M::Cmpsb | M::Cmpsw | M::Cmpsd => (true, true),
            M::Lodsb | M::Lodsw | M::Lodsd => (true, false),
            _ => (false, true),
        };
        for at in 0..count.min(64) {
            let (here, there) = (
                esi.wrapping_add(step.wrapping_mul(at)),
                edi.wrapping_add(step.wrapping_mul(at)),
            );
            match instruction.mnemonic {
                M::Movsb | M::Movsw | M::Movsd => {
                    let (value, frame) = self.read(here, size, random);
                    self.write(there, size, value, frame, fd);
                }
                M::Stosb | M::Stosw | M::Stosd => {
                    let (value, frame) = self.get(value);
                    self.write(there, size, value, frame, fd);
                }
                M::Lodsb | M::Lodsw | M::Lodsd => {
                    let (loaded, frame) = self.load(here, size, random);
                    self.set(value, loaded, frame);
                }
                M::Cmpsb | M::Cmpsw | M::Cmpsd => {
                    self.read(here, size, random);
                    self.read(there, size, random);
                }
                _ => {
                    self.read(there, size, random);
                }
            }
        }
        let bytes = count.wrapping_mul(step);
        if from {
            self.set(source, esi.wrapping_add(bytes), fs || fc);
        }
        if to {
            self.set(target, edi.wrapping_add(bytes), fd || fc);
        }
        if repeated {
            self.set(counter, 0, false);
        }
    }

    /// An adversarial callee within `summary` and the convention, which also
    /// breaks the hypotheses of `broken`.
    fn call(&mut self, summary: &CallSummary, broken: HypothesisSet, random: &mut Random) -> bool {
        let breaks = |set: HypothesisSet| set.iter().any(|hypothesis| broken.contains(hypothesis));
        let abi = broken.contains(Hypothesis::AbiAssumed);
        let esp = self.regs[usize::from(ESP)];
        // A frame stack pointer gives the callee frame addresses of its own.
        let stack = self.frame[usize::from(ESP)];
        // A callee that removes an unknown amount takes the pushed arguments
        // up to the entry stack pointer, or all incoming arguments above it.
        // One whose count is false takes more than the count says, and reads
        // them as its own.
        let extra = if breaks(summary.stack_hypotheses) && random.coin(2) {
            4 * (1 + random.below(3) as u32)
        } else {
            0
        };
        let left = self.left(summary, random);
        let pops = match summary.stack {
            StackDelta::CalleePops(bytes) => u32::from(bytes) + extra,
            _ if self.below(esp) => self.entry_esp().wrapping_sub(esp),
            _ => 4 * random.below(u64::from(ARGS / 4) + 1) as u32,
        }
        .min(ARGS + STACK);
        // What the callee receives.
        let mut given = self.escaped()
            || summary.caller_frame
            || [EAX, ECX, EDX]
                .iter()
                .any(|&reg| self.frame[usize::from(reg)]);
        self.in_callee = true;
        for at in 0..pops {
            given |= self.read(esp.wrapping_add(at), 1, random).1;
        }
        // A callee that removes no bytes, or an unknown amount, has no
        // bound by the convention on what it reads above ESP. Under it, it
        // reads what the function wrote there and the incoming arguments.
        if !matches!(summary.stack, StackDelta::CalleePops(_)) || pops == 0 {
            let start = esp.wrapping_add(pops);
            let end = self.entry_esp().wrapping_add(ARGS);
            let span = end.wrapping_sub(start);
            if span <= STACK + ARGS {
                given |= self.memory.iter().any(|(&at, byte)| {
                    at.wrapping_sub(start) < span && byte.frame && (byte.own || !self.below(at))
                });
            }
        }
        let leak = |random: &mut Random| (given || abi) && random.coin(2);
        // The return address, the frame of the callee below it and its
        // arguments.
        self.write(esp.wrapping_sub(4), 4, 0x40_1234, false, stack);
        for offset in 2..10u32 {
            let value = random.imm32();
            let mark = (stack && random.coin(2)) || leak(random);
            self.write(esp.wrapping_sub(4 * offset), 4, value, mark, stack);
        }
        for at in (0..pops).step_by(4) {
            let value = random.imm32();
            let mark = (stack && random.coin(2)) || leak(random);
            self.write(esp.wrapping_add(at), 4, value, mark, stack);
        }
        // The memory that the argument registers point to, and memory of its
        // own.
        for reg in [EAX, ECX, EDX] {
            let (address, frame) = (self.regs[usize::from(reg)], self.frame[usize::from(reg)]);
            let value = random.imm32();
            let mark = (frame && random.coin(2)) || leak(random);
            self.write(address, 4, value, mark, frame);
        }
        let own = 0x0060_0000 + 4 * random.below(16) as u32;
        let value = random.imm32();
        let mark = leak(random);
        self.write(own, 4, value, mark, false);
        // An exception frame where ESP was, with the EBP of the caller, whose
        // address the callee keeps whatever it received.
        if summary.stack == StackDelta::LinksFrame {
            let ebp = usize::from(EBP);
            for at in 0..4 {
                let (value, mark) = match at {
                    2 => (self.regs[ebp], self.frame[ebp]),
                    _ => (random.imm32(), false),
                };
                self.write(esp.wrapping_add(4 * at), 4, value, mark, stack);
            }
            self.write(own, 4, esp, stack, false);
        }
        // A callee that works in the frame of its caller writes by EBP, or
        // where an address kept before leads it.
        if summary.caller_frame {
            for _ in 0..2 {
                let value = random.imm32();
                let mark = random.coin(2);
                let (base, frame) = if random.coin(2) {
                    let ebp = usize::from(EBP);
                    (self.regs[ebp].wrapping_sub(16), self.frame[ebp])
                } else {
                    (esp.wrapping_add(pops), true)
                };
                let at = base.wrapping_add(4 * random.below(8) as u32);
                self.write(at, 4, value, mark, frame);
            }
        }
        // Out of the convention, the frame of the caller above the
        // arguments, and the incoming arguments of the caller.
        if abi && random.coin(2) {
            let at = esp
                .wrapping_add(pops)
                .wrapping_add(4 * random.below(4) as u32);
            let value = random.imm32();
            self.write(at, 4, value, random.coin(2), stack);
        }
        if broken.contains(Hypothesis::NoAlias) && random.coin(2) {
            let at = self
                .entry_esp()
                .wrapping_add(4 * random.below(u64::from(ARGS / 4)) as u32);
            let value = random.imm32();
            self.write(at, 4, value, false, true);
        }
        for (at, size, value, [frame, own]) in left {
            for from in (0..size).step_by(4) {
                let (at, size) = (at.wrapping_add(from), (size - from).min(4));
                self.write(at, size, value, frame, own);
            }
        }
        self.in_callee = false;
        if summary.flow != CallFlow::Returns {
            if random.coin(8) {
                return false;
            }
            self.crossed = true;
        }
        let destroyed = (summary.clobbers.0 | summary.result.0) as u8;
        for reg in (0..GPRS as u8).filter(|&reg| reg != ESP) {
            let kept = summary
                .preserved
                .iter()
                .filter(|(preserved, _)| *preserved == reg)
                .fold(None, |set: Option<HypothesisSet>, (_, preservation)| {
                    Some(set.unwrap_or_default().union(preservation.hypotheses()))
                });
            // A callee may write a register that it destroys on some paths only.
            let write = match kept {
                Some(set) if destroyed & (1 << reg) == 0 => breaks(set) && random.coin(2),
                _ => (summary.result.0 as u8) & (1 << reg) != 0 || !random.coin(4),
            };
            if write {
                // A register that the callee should have kept may come back
                // a few bytes away from its value.
                let near = destroyed & (1 << reg) == 0 && kept.is_some() && random.coin(2);
                let value = if near {
                    let delta = (4 * random.below(9) as u32).wrapping_sub(16);
                    self.regs[usize::from(reg)].wrapping_add(delta)
                } else {
                    self.frame[usize::from(reg)] = leak(random);
                    random.imm32()
                };
                self.regs[usize::from(reg)] = value;
                self.produced
                    .insert((self.site, OriginKind::CallResult, value));
            }
        }
        match summary.stack {
            StackDelta::CalleePops(bytes) => {
                self.regs[usize::from(ESP)] = esp.wrapping_add(u32::from(bytes) + extra);
            }
            StackDelta::Unknown | StackDelta::LinksFrame => {
                self.regs[usize::from(ESP)] = esp.wrapping_add(4 * random.below(5) as u32);
                self.frame[usize::from(ESP)] = random.coin(2);
            }
        }
        true
    }

    /// Where the callee leaves the values of `summary`, with their bytes, and whether each value and
    /// each place is by an address of the frame.
    fn left(
        &mut self,
        summary: &CallSummary,
        random: &mut Random,
    ) -> Vec<(u32, u32, u32, [bool; 2])> {
        let esp = usize::from(ESP);
        let entry = self.regs[esp].wrapping_sub(4);
        let mut received = |from: Received, random: &mut Random| {
            self.in_callee = true;
            let (value, frame) = match from {
                Received::Register(ESP) => (entry, self.frame[esp]),
                Received::Register(reg) => {
                    let reg = usize::from(reg);
                    (self.regs[reg], self.frame[reg])
                }
                Received::Argument(at) => self.read(entry.wrapping_add(at as u32), 4, random),
                Received::Record => (0, false),
            };
            self.in_callee = false;
            (value, frame)
        };
        let (base, own) = received(summary.left.base(), random);
        let mut leave = |write: &Write, random: &mut Random| {
            let at = base.wrapping_add(write.disp as u32);
            let (value, frame) = match write.value {
                _ if write.or_other && random.coin(2) => (random.imm32(), false),
                Some(Put::Number(number)) => (number, false),
                Some(Put::Received(from, more)) => {
                    let (value, frame) = received(from, random);
                    (value.wrapping_add(more as u32), frame)
                }
                None => (random.imm32(), false),
            };
            (at, u32::from(write.size), value, [frame, own])
        };
        let parts = summary.left.parts(&mut |_| Ok(())).expect("no quota");
        // One of the paths leaves each value.
        let mut out = Vec::new();
        for writes in parts.places() {
            let write = writes[random.below(writes.len() as u64) as usize];
            out.push(leave(&write, random));
        }
        if summary.left.cut().is_some() && !out.is_empty() {
            let disp = 4 * random.below(12) as i32 - 24;
            let any = Write {
                disp,
                size: 4,
                ..Write::default()
            };
            out.insert(0, leave(&any, random));
        }
        out
    }

    /// Whether every register and position belongs to its abstract value,
    /// or, when it does not, its value lists a hypothesis of `broken`.
    fn check(
        &mut self,
        state: &State,
        keys: &[i32],
        sets: &Sets,
        broken: HypothesisSet,
        random: &mut Random,
    ) -> Result<(), String> {
        if !state.reached() {
            return Err("a concrete path reaches an unreached state".into());
        }
        if state.needs_return() && !self.crossed {
            return Err(
                "a point marked as reached only through a call that may not \
                        return is reached without one"
                    .into(),
            );
        }
        let lists = |value: Value| {
            value
                .hypotheses()
                .iter()
                .any(|hypothesis| broken.contains(hypothesis))
        };
        for reg in 0..GPRS as u8 {
            let value = state.reg(reg);
            let (concrete, frame) = (self.regs[usize::from(reg)], self.frame[usize::from(reg)]);
            if self.contains(value, concrete, frame, sets) || lists(value) {
                continue;
            }
            return Err(format!(
                "register {reg} is {concrete:#x} (frame {frame}) outside {value:?}, broken {broken:?}"
            ));
        }
        for (index, &key) in keys.iter().enumerate() {
            let value = state.slot(index, keys);
            let address = self.entry_esp().wrapping_add(key as u32);
            let (concrete, frame) = self.read(address, 4, random);
            if self.contains(value, concrete, frame, sets) || lists(value) {
                continue;
            }
            return Err(format!(
                "position {key} is {concrete:#x} (frame {frame}) outside {value:?}, broken {broken:?}"
            ));
        }
        self.check_public(state, keys, sets, broken, random)
    }

    /// Whether the public answer of every register, part of one, stack
    /// position at a key, next to one or far from them, and position of the
    /// frame belongs to the concrete value, or lists a hypothesis of
    /// `broken`. A position of the frame is read at the concrete EBP, and
    /// none is read where EBP is not an address of the frame.
    fn check_public(
        &mut self,
        state: &State,
        keys: &[i32],
        sets: &Sets,
        broken: HypothesisSet,
        random: &mut Random,
    ) -> Result<(), String> {
        let ebp = state.reg(EBP);
        let none = HypothesisSet::EMPTY;
        for reg in 0..GPRS as Gpr {
            let (concrete, frame) = (self.regs[usize::from(reg)], self.frame[usize::from(reg)]);
            let what = format!("register {reg}");
            self.public(
                &what,
                state.reg(reg),
                ebp,
                none,
                sets,
                concrete,
                frame,
                broken,
            )?;
            for part in [Part::Low16, Part::Low8, Part::High8] {
                if part != Part::Low16 && reg > EDX {
                    continue;
                }
                let (field, shift) = part.field();
                let value = super::super::read_part(state.reg(reg), part, sets);
                let concrete = (concrete & field) >> shift;
                let what = format!("part {part:?} of register {reg}");
                self.public(&what, value, ebp, none, sets, concrete, frame, broken)?;
            }
        }
        let mut offsets: Vec<i32> = keys.iter().flat_map(|&key| [key, key + 2]).collect();
        offsets.extend([-(STACK as i32) / 2, ARGS as i32 + 8]);
        let at = |read: Read| match read {
            Read::Slot { value, .. } => Ok(value),
            other => Err(format!("a read of a reached state gives {other:?}")),
        };
        for &offset in &offsets {
            let value = at(read(state, Position::Stack(offset), keys, sets))?;
            let address = self.entry_esp().wrapping_add(offset as u32);
            let (concrete, frame) = self.read(address, 4, random);
            let what = format!("stack position {offset}");
            self.public(&what, value, ebp, none, sets, concrete, frame, broken)?;
        }
        let Kind::Entry { reg: ESP, delta } = ebp.kind() else {
            for &offset in &offsets {
                let read = read(state, Position::Frame(offset), keys, sets);
                if read != Read::NoFrame {
                    return Err(format!("EBP {ebp:?} reads the frame at {offset}, {read:?}"));
                }
                checked(|count| count.no_frame += 1);
            }
            return Ok(());
        };
        for &offset in &offsets {
            let frame_offset = offset.wrapping_sub(delta);
            let value = at(read(state, Position::Frame(frame_offset), keys, sets))?;
            let address = self.regs[usize::from(EBP)].wrapping_add(frame_offset as u32);
            let (concrete, frame) = self.read(address, 4, random);
            let what = format!("frame position {frame_offset}");
            let extra = ebp.hypotheses();
            self.public(&what, value, ebp, extra, sets, concrete, frame, broken)?;
            checked(|count| count.frame += 1);
        }
        Ok(())
    }

    /// Whether the public answer of `value`, with `extra`, at a point where
    /// EBP is `ebp`, holds `concrete`, or lists a hypothesis of `broken`.
    #[allow(clippy::too_many_arguments)]
    fn public(
        &self,
        what: &str,
        value: Value,
        ebp: Value,
        extra: HypothesisSet,
        sets: &Sets,
        concrete: u32,
        frame: bool,
        broken: HypothesisSet,
    ) -> Result<(), String> {
        let atoms = points::atoms_of(value, sets);
        let count = atoms.iter().take_while(|atom| !atom.is_bot()).count();
        let Some((public, hypotheses)) =
            values::present(value, &atoms[..count], ebp, extra, &Image)
        else {
            return Err(format!("{what} has no answer for {value:?}"));
        };
        let answer = ValueAnswer::proven(public, hypotheses, HypothesisSet::EMPTY);
        let Evidence::Proven { hypotheses, .. } = answer.evidence() else {
            unreachable!("a value is proven")
        };
        if let Public::FrameAddr { entry, .. } = public {
            assert_eq!(
                value.kind(),
                Kind::Entry {
                    reg: ESP,
                    delta: entry
                }
            );
            assert!(ebp.hypotheses().is_subset(hypotheses));
        }
        checked(|count| match public {
            Public::Const(_)
            | Public::Symbol(_)
            | Public::Entry { .. }
            | Public::Arg { .. }
            | Public::FrameAddr { .. } => count.exact += 1,
            Public::Set(_) | Public::Bits { .. } => count.partial += 1,
            _ => count.weak += 1,
        });
        if self.holds(public, concrete, frame) {
            return Ok(());
        }
        if hypotheses
            .iter()
            .any(|hypothesis| broken.contains(hypothesis))
        {
            checked(|count| count.falsified += 1);
            return Ok(());
        }
        Err(format!(
            "{what} is {concrete:#x} (frame {frame}) outside {public:?} of {value:?}, broken {broken:?}"
        ))
    }

    /// Whether the load or the call at `site` gave `concrete` on the path.
    fn gave(&self, site: Va, kind: OriginKind, concrete: u32) -> bool {
        let site = (site.0 - Image.base()) as u32;
        self.produced.contains(&(site, kind, concrete))
    }

    /// Whether a concrete value belongs to a public one. An address of the
    /// frame is the entry stack pointer plus its entry offset and EBP plus
    /// its frame offset.
    fn holds(&self, public: Public, concrete: u32, frame: bool) -> bool {
        let entry = |reg: Gpr, delta: i32| self.entry[usize::from(reg)].wrapping_add(delta as u32);
        let atom = |atom: values::Atom| match atom {
            values::Atom::Const(c) => self.holds(Public::Const(c), concrete, frame),
            values::Atom::Symbol { va, kind } => {
                self.holds(Public::Symbol(Symbol { va, kind }), concrete, frame)
            }
            values::Atom::Entry { reg, delta } => {
                self.holds(Public::Entry { reg, delta }, concrete, frame)
            }
            values::Atom::Arg { offset, delta } => {
                self.holds(Public::Arg { offset, delta }, concrete, frame)
            }
            values::Atom::LoadOf { site } => self.holds(Public::LoadOf { site }, concrete, frame),
            values::Atom::CallResult { site, reg } => {
                self.holds(Public::CallResult { site, reg }, concrete, frame)
            }
        };
        match public {
            Public::Const(c) => concrete == c && !frame,
            Public::Symbol(symbol) => u64::from(concrete) == symbol.va.0 && !frame,
            Public::Entry { reg, delta } => concrete == entry(reg, delta) && (reg == ESP || !frame),
            Public::Arg { offset, delta } => self.contains(
                Value::new(Kind::Arg { offset, delta }, HypothesisSet::EMPTY),
                concrete,
                frame,
                &Sets::default(),
            ),
            Public::FrameAddr {
                frame: from_ebp,
                entry: from_entry,
            } => {
                concrete == entry(ESP, from_entry)
                    && concrete == self.regs[usize::from(EBP)].wrapping_add(from_ebp as u32)
            }
            Public::Set(atoms) => atoms.as_slice().iter().any(|&one| atom(one)),
            Public::LoadOf { site } => !frame && self.gave(site, OriginKind::Load, concrete),
            Public::CallResult { site, .. } => {
                !frame && self.gave(site, OriginKind::CallResult, concrete)
            }
            Public::Bits { mask, value } => concrete & mask == value && !frame,
            Public::Top(TopCause::NotFrame) => !frame,
            Public::Top(TopCause::Any) => true,
            Public::Top(TopCause::Load { site, frame: may }) => {
                (may || !frame) && self.gave(site, OriginKind::Load, concrete)
            }
            Public::Top(TopCause::CallResult { site, frame: may }) => {
                (may || !frame) && self.gave(site, OriginKind::CallResult, concrete)
            }
        }
    }

    /// Whether a concrete value belongs to an abstract one.
    fn contains(&self, value: Value, concrete: u32, frame: bool, sets: &Sets) -> bool {
        match value.kind() {
            Kind::Bot => false,
            Kind::Const(c) => concrete == c && !frame,
            Kind::Entry { reg, delta } => {
                concrete == self.entry[usize::from(reg)].wrapping_add(delta as u32)
                    && (reg == ESP || !frame)
            }
            Kind::Arg { offset, delta } => {
                let start = self.entry_esp().wrapping_add(offset as u32);
                let bytes: Option<Vec<u8>> = (0..4)
                    .map(|at| self.initial.get(&start.wrapping_add(at)).copied())
                    .collect();
                !frame
                    && bytes.is_some_and(|bytes| {
                        let arg = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
                        concrete == arg.wrapping_add(delta as u32)
                    })
            }
            Kind::Origin {
                site,
                kind,
                frame: may,
            } => (may || !frame) && self.produced.contains(&(site, kind, concrete)),
            Kind::Set(id) => sets
                .atoms(id)
                .iter()
                .any(|&atom| self.contains(atom, concrete, frame, sets)),
            Kind::Bits { mask, value } => concrete & mask == value && !frame,
            Kind::Byte => concrete < 1 << 8,
            Kind::Top => !frame,
            Kind::TopF => true,
        }
    }
}

/// The read of `position`, with no quota.
fn read(state: &State, position: Position, keys: &[i32], sets: &Sets) -> Read {
    points::read(state, position, keys, sets, &mut |_| Ok::<(), ()>(())).expect("no quota")
}

/// Runs `paths` random paths of `sample` against its fixed point.
fn check_paths(
    sample: &Sample,
    paths: u32,
    broken: HypothesisSet,
    random: &mut Random,
) -> Result<u64, String> {
    let program = &sample.program;
    let mut sets = Sets::default();
    let fixpoint = solve::solve(
        program,
        VisitOrder::ReversePostorder,
        &mut Unmetered,
        &mut sets,
    )
    .expect("unmetered");
    check_fixpoint(sample, &fixpoint, &sets, paths, broken, random)
}

fn check_fixpoint(
    sample: &Sample,
    fixpoint: &Fixpoint,
    sets: &Sets,
    paths: u32,
    broken: HypothesisSet,
    random: &mut Random,
) -> Result<u64, String> {
    let program = &sample.program;
    let keys = &fixpoint.keys;
    let mut checked = 0;
    for _ in 0..paths {
        let mut machine = Machine::new(random);
        let mut at = program.entry as usize;
        for _ in 0..40 {
            let block = &program.blocks[at];
            let mut state = fixpoint.entry[at].clone();
            // Calls of earlier blocks take the summaries before this one.
            let mut call = program.ops[..block.first_op as usize]
                .iter()
                .filter(|op| matches!(op, transfer::Op::Call { .. }))
                .count();
            let mut alive = true;
            for ((op, &site), instruction) in program
                .ops(block)
                .iter()
                .zip(program.sites(block))
                .zip(&sample.code[at])
            {
                machine.check(&state, keys, sets, broken, random)?;
                checked += 1;
                machine.site = site;
                let mut summaries = program.summaries.clone();
                if let transfer::Op::Call { summary } = *op
                    && let Some(summary) = summaries.get_mut(summary as usize)
                {
                    *summary = summary.supposed_in(&state, keys);
                }
                if !machine.step(instruction, &summaries, &mut call, broken, random) {
                    alive = false;
                    break;
                }
                let mut cx = Cx {
                    summaries: &program.summaries,
                    writes: &program.writes,
                    changed: 0,
                    changes: &program.changes,
                    keys,
                    arena: Arena::Reading(sets),
                    pay: &mut |_| Ok(()),
                    ranks: None,
                };
                transfer::apply(&mut state, op, site, &mut cx).expect("no quota");
            }
            if !alive {
                break;
            }
            machine.check(&state, keys, sets, broken, random)?;
            let succs = program.succs(block);
            if succs.is_empty() {
                break;
            }
            let succ = succs[random.below(succs.len() as u64) as usize];
            if succ.exceptional {
                // The RTL gives the handler any register.
                for reg in 0..GPRS {
                    machine.regs[reg] = random.imm32();
                    machine.frame[reg] = random.coin(2);
                }
            }
            at = succ.target as usize;
        }
    }
    Ok(checked)
}

/// Every concrete value of every path belongs to the fixed point, when the
/// callee keeps its contract.
#[test]
fn concrete_values_belong_to_the_fixed_point() {
    let mut random = Random(0x5851_f42d_4c95_7f2d);
    let mut checked = 0;
    for program in 0..1_500 {
        let sample = random_sample(&mut random);
        match check_paths(&sample, 24, HypothesisSet::EMPTY, &mut random) {
            Ok(count) => checked += count,
            Err(error) => panic!("program {program}: {error}\n{:?}", sample.code),
        }
    }
    assert!(checked > 100_000, "{checked}");
    let public = CHECKED.with(Cell::get);
    eprintln!("public answers within the contract: {public:?}");
    assert_eq!(public.falsified, 0);
    assert!(public.exact > 0 && public.partial > 0 && public.weak > 0);
    assert!(public.frame > 0 && public.no_frame > 0);
}

/// A callee that breaks a hypothesis only falsifies values that list it.
#[test]
fn every_falsified_value_lists_a_broken_hypothesis() {
    let mut random = Random(0x2545_f491_4f6c_dd1d);
    let sets = [
        HypothesisSet::of(Hypothesis::AbiAssumed),
        HypothesisSet::of(Hypothesis::AbiBodyUnderAbi),
        HypothesisSet::of(Hypothesis::RtlMeasured),
        HypothesisSet::of(Hypothesis::NoAlias),
        HypothesisSet::ALL,
    ];
    for program in 0..1_500 {
        let sample = random_sample(&mut random);
        for broken in sets {
            if let Err(error) = check_paths(&sample, 12, broken, &mut random) {
                panic!("program {program}: {error}\n{:?}", sample.code);
            }
        }
    }
    let public = CHECKED.with(Cell::get);
    eprintln!("public answers under broken hypotheses: {public:?}");
    assert!(public.falsified > 0 && public.frame > 0);
    // A direct case. EBX kept under the convention, then changed by the
    // callee, is outside its value, which lists `AbiAssumed`.
    let call = vec![0xe8, 0, 0, 0, 0];
    let summary = CallSummary {
        clobbers: GprMask(0b1101),
        result: GprMask(1),
        preserved: [
            (1, Preservation::Assumed),
            (4, Preservation::Measured),
            (5, Preservation::BodyProvenUnderAbi),
            (7, Preservation::BodyProven),
        ],
        stack: StackDelta::CalleePops(0),
        flow: CallFlow::Returns,
        stack_hypotheses: HypothesisSet::EMPTY,
        caller_frame: false,
        proof: HypothesisSet::EMPTY,
        left: Left::NOTHING,
        may: crate::dataflow::MayLeave::NOTHING,
        writes_nothing: false,
        moves_stack: false,
        gives_eax: crate::dataflow::GivesBack::Unknown,
        uses: GprMask(0),
    };
    let sample = build(&[vec![call, vec![0x89, 0xd8]]], &[vec![]], vec![summary]);
    let mut sets = Sets::default();
    let fixpoint = solve::solve(
        &sample.program,
        VisitOrder::ReversePostorder,
        &mut Unmetered,
        &mut sets,
    )
    .unwrap();
    let mut state = fixpoint.entry[0].clone();
    for op in &sample.program.ops[..2] {
        transfer::apply_test(&mut state, op, 0x1000, &sample.program.summaries, &[]);
    }
    // mov eax, ebx copies the value and its hypothesis.
    assert_eq!(
        state.reg(0).hypotheses(),
        HypothesisSet::of(Hypothesis::AbiAssumed)
    );
    assert_eq!(state.reg(0).kind(), Kind::Entry { reg: 1, delta: 0 });
    assert_eq!(
        state.reg(5).hypotheses(),
        HypothesisSet::of(Hypothesis::AbiBodyUnderAbi)
    );
    assert_eq!(
        state.reg(4).hypotheses(),
        HypothesisSet::of(Hypothesis::RtlMeasured)
    );
    assert!(state.reg(7).hypotheses().is_empty());
}

/// What the callee leaves in the frame is in the positions that it falls in, on top of anything
/// else that it writes. An address that is not exact is out of the convention.
#[test]
fn what_a_callee_leaves_belongs_to_the_fixed_point() {
    let mut random = Random(0x1f83_d9ab_fb41_bd6b);
    let mut exact = 0;
    for program in 0..3_000 {
        let (mut blocks, succs, mut summaries) = random_blocks(&mut random);
        blocks[0].splice(0..0, [vec![0x55], vec![0x89, 0xe5]]);
        for summary in &mut summaries {
            summary.left = left(&mut random);
        }
        let sample = build(&blocks, &succs, summaries);
        let broken = HypothesisSet::of(Hypothesis::AbiAssumed);
        if let Err(error) = check_paths(&sample, 12, broken, &mut random) {
            panic!("program {program}: {error}\n{:?}", sample.code);
        }
        exact += LEFT_PLACES.take();
    }
    assert!(exact > 1_000, "{exact}");
}

/// Numbers at places told by one register or argument.
fn left(random: &mut Random) -> Left {
    let base = match random.below(3) {
        0 => Received::Register(random.below(8) as u8),
        1 => Received::Register(ESP),
        _ => Received::Argument(4 + 4 * random.below(2) as i32),
    };
    let first = if base == Received::Register(ESP) {
        4
    } else {
        -16
    };
    let first = first + if random.coin(4) { 2 } else { 0 };
    let mut writes: Vec<Write> = Vec::new();
    for _ in 0..random.below(5) {
        let disp = first + 4 * random.below(6) as i32;
        let (size, value) = match random.below(8) {
            0 => (4, None),
            1 => (1, None),
            2 => (8, None),
            3 | 4 => {
                let from = match random.coin(2) {
                    true => Received::Register(random.below(8) as u8),
                    false => Received::Argument(4 + 4 * random.below(2) as i32),
                };
                let more = 4 * random.below(3) as i32 - 4;
                (4, Some(Put::Received(from, more)))
            }
            _ => (4, Some(Put::Number(random.imm32()))),
        };
        if writes.iter().all(|other| other.disp != disp) {
            let received = matches!(value, Some(Put::Received(..)));
            let or_other = received && disp & 8 != 0;
            let mut push = |value| {
                writes.push(Write {
                    disp,
                    size,
                    value,
                    or_other,
                });
            };
            push(value);
            if or_other && disp & 4 != 0 {
                push(Some(Put::Received(Received::Register(EBX), 0)));
            }
        }
    }
    Left::of(base, &writes, random.coin(6))
}

/// In programs that open a frame, the public answers of the positions of the
/// frame hold the concrete values, and those that a broken hypothesis
/// falsifies list it, the hypotheses of EBP included.
#[test]
fn the_public_answers_of_a_frame_hold_on_concrete_executions() {
    let mut random = Random(0x4c2f_7a3e_9b1d_0c55);
    for program in 0..1_500 {
        let sample = framed_sample(&mut random);
        for broken in [
            HypothesisSet::EMPTY,
            HypothesisSet::of(Hypothesis::AbiAssumed),
            HypothesisSet::ALL,
        ] {
            if let Err(error) = check_paths(&sample, 8, broken, &mut random) {
                panic!("program {program}: {error}\n{:?}", sample.code);
            }
        }
    }
    let public = CHECKED.with(Cell::get);
    eprintln!("public answers of framed programs: {public:?}");
    assert!(public.frame > 100_000 && public.falsified > 0, "{public:?}");
}

/// A `bts` through the value of a load, with a bit offset that may be a frame
/// address, reached before and after the frame escapes. The fixed point must
/// be the same in every order, hypotheses included.
#[test]
fn a_bit_offset_keeps_the_fixed_point_apart_from_the_order() {
    let blocks = [
        vec![
            vec![0x83, 0xec, 16],                           // sub esp, 16
            vec![0x8b, 0x7c, 0x24, 20],                     // mov edi, [esp+20]
            vec![0xc7, 0x05, 0, 0x40, 0x40, 0, 1, 0, 0, 0], // mov dword [0x404000], 1
            vec![0xc7, 0x04, 0x24, 7, 0, 0, 0],             // mov dword [esp], 7
            vec![0x8b, 0x4c, 0x24, 8],                      // mov ecx, [esp+8]
        ],
        vec![
            vec![0x8d, 0x54, 0x24, 12],         // lea edx, [esp+12]
            vec![0x89, 0x15, 0, 0x40, 0x40, 0], // mov [0x404000], edx
        ],
        vec![
            vec![0xa1, 4, 0x40, 0x40, 0], // mov eax, [0x404004]
            vec![0x0f, 0xab, 0x08],       // bts [eax], ecx
        ],
        vec![vec![0x8b, 0x34, 0x24]], // mov esi, [esp]
    ];
    let edges = [
        vec![(1, false), (2, false)],
        vec![(2, false)],
        vec![(3, false)],
        vec![],
    ];
    let sample = build(&blocks, &edges, Vec::new());
    for seed in 1..40 {
        let audit = audit_program(&sample.program, seed, &mut Unmetered).expect("unmetered");
        assert_eq!(audit.order_divergences, 0, "{seed}");
        assert_eq!(audit.monotone_violations, 0, "{seed}");
        assert!(audit.idempotent, "{seed}");
    }
}

/// The same fixed point in four visit orders, idempotent, and no block
/// visited more than the height of its state plus one.
#[test]
fn the_fixed_point_does_not_depend_on_the_order() {
    let mut random = Random(0x9e37_79b9_7f4a_7c15);
    let mut most = 0;
    for program in 0..3_000 {
        let sample = random_sample(&mut random);
        let audit =
            audit_program(&sample.program, random.next(), &mut Unmetered).expect("unmetered");
        assert_eq!(
            audit.order_divergences, 0,
            "program {program}: {:?}",
            sample.code
        );
        assert!(audit.idempotent, "program {program}");
        assert_eq!(audit.monotone_violations, 0, "program {program}");
        for order in [
            VisitOrder::ReversePostorder,
            VisitOrder::Postorder,
            VisitOrder::Shuffled(random.next()),
        ] {
            let mut sets = Sets::default();
            let fixpoint = solve::solve(&sample.program, order, &mut Unmetered, &mut sets).unwrap();
            for (counts, keys) in [
                (fixpoint.counts, fixpoint.keys.len()),
                (fixpoint.phases.first, 0),
            ] {
                let height = state_height(keys);
                assert!(counts.max_block_visits <= height + 1);
                assert!(
                    counts.block_visits
                        <= sample.program.blocks.len() as u64 * u64::from(height + 1)
                );
                most = most.max(counts.max_block_visits);
            }
        }
    }
    assert!(most >= 3, "{most}");
}

/// A loop that loses one known bit per iteration would visit its head once
/// per rise of the value. `alpha` takes `Bits` to `Top` at the head, so the
/// head is visited a few times, and the value after the loop is `Top`.
#[test]
fn alpha_bounds_a_loop_that_rises_one_bit_at_a_time() {
    // mov eax, 1; then a loop of shl eax, 1.
    let blocks = vec![
        vec![vec![0xb8, 1, 0, 0, 0]],
        vec![vec![0xc1, 0xe0, 0x01]],
        vec![vec![0x90]],
    ];
    let succs = vec![vec![(1, false)], vec![(1, false), (2, false)], vec![]];
    let sample = build(&blocks, &succs, vec![]);
    for order in [
        VisitOrder::ReversePostorder,
        VisitOrder::Postorder,
        VisitOrder::Shuffled(5),
    ] {
        let mut sets = Sets::default();
        let fixpoint = solve::solve(&sample.program, order, &mut Unmetered, &mut sets).unwrap();
        let visits = fixpoint.counts.max_block_visits;
        assert!((1..=3).contains(&visits), "{order:?} {visits}");
        assert_eq!(fixpoint.entry[1].reg(0).kind(), Kind::Top);
    }
    // Eight registers that rise together still visit the head once per rise
    // of the slowest, not once per register.
    let mut body = Vec::new();
    let mut init = Vec::new();
    for reg in 0..8u8 {
        if reg == ESP_E {
            continue;
        }
        init.push(vec![0xb8 + reg, 1, 0, 0, 0]);
        body.push(vec![0xc1, 0xe0 | reg, 0x01]);
    }
    let sample = build(&[init, body, vec![vec![0x90]]], &succs, vec![]);
    let mut sets = Sets::default();
    let fixpoint = solve::solve(
        &sample.program,
        VisitOrder::ReversePostorder,
        &mut Unmetered,
        &mut sets,
    )
    .unwrap();
    assert!((1..=3).contains(&fixpoint.counts.max_block_visits));
}

/// The concrete interpreter itself, on fixed sequences.
#[test]
fn the_interpreter_follows_the_instructions() {
    let mut random = Random(3);
    let mut machine = Machine::new(&mut random);
    let entry_esp = machine.regs[usize::from(ESP)];
    let run = |machine: &mut Machine, bytes: &[u8], random: &mut Random| {
        let instruction = decode_bytes(bytes, Va(0x40_1000)).unwrap();
        machine.step(&instruction, &[], &mut 0, HypothesisSet::EMPTY, random);
    };
    run(&mut machine, &[0x55], &mut random); // push ebp
    run(&mut machine, &[0x89, 0xe5], &mut random); // mov ebp, esp
    run(&mut machine, &[0x8d, 0x45, 0xf8], &mut random); // lea eax, [ebp-8]
    assert_eq!(machine.regs[0], entry_esp - 12);
    assert!(machine.frame[0]);
    run(&mut machine, &[0x50], &mut random); // push eax
    run(&mut machine, &[0x5a], &mut random); // pop edx
    assert_eq!((machine.regs[3], machine.frame[3]), (entry_esp - 12, true));
    run(&mut machine, &[0x29, 0xd0], &mut random); // sub eax, edx
    assert_eq!((machine.regs[0], machine.frame[0]), (0, false));
    run(&mut machine, &[0xc9], &mut random); // leave
    assert_eq!(machine.regs[usize::from(ESP)], entry_esp);
}

/// Differential by operand. One random instruction runs concretely from a
/// machine state and abstractly from the same values as constants (ESP as
/// its entry delta). Then one register is changed in the machine while the
/// abstract state keeps the old constant, marked by a hypothesis that the
/// change breaks. Every register whose concrete result falls outside its
/// abstract value must list that hypothesis. The forms are those of the
/// generator, partial registers, `xchg`, `cmov`, `lea` with index and scale,
/// `cdq`, `setcc`, `movzx` and `movsx`, shifts by `cl`, `imul`, `mul`, string,
/// bit and stack instructions included.
#[test]
fn a_changed_operand_only_falsifies_values_that_list_it() {
    let mut random = Random(0x6a09_e667_f3bc_c908);
    let mark = HypothesisSet::of(Hypothesis::AbiAssumed);
    let mut compared = 0u64;
    let mut falsified = 0u64;
    for _ in 0..40_000 {
        let bytes = loop {
            let bytes = instruction(&mut random);
            if bytes[0] != 0xe8 {
                break bytes;
            }
        };
        let instruction = decode_bytes(&bytes, Va(0x40_1000)).expect("valid instruction");
        let op = transfer::lower(&instruction, || transfer::NO_SUMMARY);
        let machine = Machine::new(&mut random);
        let reg = random.below(GPRS as u64) as u8;
        let mut abstract_state = State::entry();
        for at in 0..GPRS as u8 {
            let concrete = machine.regs[usize::from(at)];
            let value = if at == ESP {
                Value::entry(
                    ESP,
                    concrete.wrapping_sub(machine.entry[usize::from(ESP)]) as i32,
                )
            } else {
                Value::constant(concrete)
            };
            abstract_state.regs[usize::from(at)] = if at == reg {
                value.assuming(mark)
            } else {
                value
            };
        }
        let mut changed = machine;
        let slot = &mut changed.regs[usize::from(reg)];
        *slot = if reg == ESP {
            slot.wrapping_add(4 * (1 + random.below(8) as u32))
        } else {
            slot.wrapping_add(1 + random.below(0x1000) as u32)
        };
        transfer::apply_test(&mut abstract_state, &op, 0x1000, &[], &[]);
        changed.site = 0x1000;
        changed.step(&instruction, &[], &mut 0, HypothesisSet::EMPTY, &mut random);
        for out in 0..GPRS as u8 {
            let value = abstract_state.reg(out);
            let (concrete, frame) = (
                changed.regs[usize::from(out)],
                changed.frame[usize::from(out)],
            );
            compared += 1;
            let found = domain_contains(&changed, value, concrete, frame);
            if found {
                continue;
            }
            falsified += 1;
            assert!(
                value.hypotheses().contains(Hypothesis::AbiAssumed),
                "{bytes:02x?}: register {out} is {concrete:#x} outside {value:?} after a change of \
                 register {reg}"
            );
        }
    }
    assert!(
        compared > 300_000 && falsified > 10_000,
        "{compared} {falsified}"
    );
}

fn domain_contains(machine: &Machine, value: Value, concrete: u32, frame: bool) -> bool {
    super::super::domain::with_test_sets(|sets| machine.contains(value, concrete, frame, sets))
}
