//! The fixed point against concrete executions.
//!
//! Random programs (blocks of instructions from a subset, random edges with
//! loops, exception edges and calls) run along random paths in a concrete
//! interpreter. The interpreter keeps, for each register, whether its value
//! is derived from the stack pointer of the function (a frame address), with
//! the same meaning the domain gives to `Top` and `TopF`. A call runs an
//! adversarial callee that writes everything its summary allows (destroyed
//! registers with any value, frame addresses included, the memory below the
//! stack pointer and at the addresses passed in EAX, ECX and EDX, any stack
//! delta when it is unknown) and may not return when the summary says so.
//!
//! Within the contract every concrete value must belong to the abstract
//! value before each instruction. When the callee also breaks some
//! hypotheses (it changes a preserved register, or removes another amount of
//! stack), every value outside its abstract value must list one of them.

use std::collections::HashMap;

use iced_x86::{Mnemonic, Register};

use super::super::domain::{ESP, GPRS, Kind, Value};
use super::super::effects::{CallFlow, CallSummary, Preservation, StackDelta};
use super::super::hypotheses::{Hypothesis, HypothesisSet};
use super::super::solve::{
    self, Block, Program, STATE_HEIGHT, Succ, Unmetered, VisitOrder, xorshift,
};
use super::super::state::State;
use super::super::transfer::{self, gpr};
use super::super::{VALUE_HEIGHT, audit_program};
use crate::Va;
use crate::x86::{GprMask, Instruction, OperandKind, decode_bytes};

const ESP_E: u8 = 4;

struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        xorshift(&mut self.0)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    fn coin(&mut self, one_in: u64) -> bool {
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

/// One random instruction of the subset that the interpreter runs.
fn instruction(random: &mut Random) -> Vec<u8> {
    let (d, s) = (random.reg(), random.reg());
    let disp = (4 * random.below(8) as i32 - 16) as i8;
    let mut bytes = match random.below(38) {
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
        stack: if random.coin(3) {
            StackDelta::Unknown
        } else {
            StackDelta::CalleePops(4 * random.below(4) as u16)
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
            program.ops.push(transfer::lower(&instruction, || {
                calls += 1;
                calls - 1
            }));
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
        });
        code.push(instructions);
    }
    Sample { program, code }
}

fn random_sample(random: &mut Random) -> Sample {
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
    build(&blocks, &succs, summaries)
}

/// A concrete machine. `frame[r]` tells whether register `r` holds a value
/// derived from the stack pointer of the function, `xmm` is XMM0 and its
/// mark, and `crossed` whether the path crossed a call that may not return.
struct Machine {
    regs: [u32; GPRS],
    frame: [bool; GPRS],
    entry: [u32; GPRS],
    memory: HashMap<u32, (u32, bool)>,
    xmm: (u32, bool),
    crossed: bool,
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
        regs[usize::from(ESP)] = 0x0010_0000 + 4 * random.below(1024) as u32;
        let mut frame = [false; GPRS];
        frame[usize::from(ESP)] = true;
        Machine {
            regs,
            frame,
            entry: regs,
            memory: HashMap::new(),
            xmm: (random.imm32(), random.coin(2)),
            crossed: false,
        }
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

    fn address(&self, instruction: &Instruction) -> u32 {
        let memory = instruction
            .operands()
            .iter()
            .find_map(|operand| match operand.kind {
                OperandKind::Memory(memory) => Some(memory),
                _ => None,
            })
            .expect("memory operand");
        let part = |register: Register| match register {
            Register::None => 0,
            register => self.get(register).0,
        };
        part(memory.base)
            .wrapping_add(part(memory.index).wrapping_mul(u32::from(memory.scale)))
            .wrapping_add(memory.displacement)
    }

    fn address_frame(&self, instruction: &Instruction) -> bool {
        instruction
            .operands()
            .iter()
            .any(|operand| match operand.kind {
                OperandKind::Memory(memory) => [memory.base, memory.index]
                    .into_iter()
                    .any(|register| register != Register::None && self.get(register).1),
                _ => false,
            })
    }

    fn load(&mut self, address: u32, random: &mut Random) -> (u32, bool) {
        *self
            .memory
            .entry(address)
            .or_insert_with(|| (random.imm32(), random.coin(3)))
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
                self.load(address, random)
            }
            kind => panic!("operand {kind:?}"),
        }
    }

    fn dst(instruction: &Instruction) -> Register {
        match instruction.operands()[0].kind {
            OperandKind::Register(register) => register,
            kind => panic!("destination {kind:?}"),
        }
    }

    fn push(&mut self, value: u32, frame: bool) {
        let esp = self.regs[usize::from(ESP)].wrapping_sub(4);
        self.regs[usize::from(ESP)] = esp;
        self.memory.insert(esp, (value, frame));
    }

    fn pop(&mut self, random: &mut Random) -> (u32, bool) {
        let esp = self.regs[usize::from(ESP)];
        let value = self.load(esp, random);
        self.regs[usize::from(ESP)] = esp.wrapping_add(4);
        value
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
        let size_mask = |register: Register| match register.size() {
            1 => 0xffu32,
            2 => 0xffff,
            _ => u32::MAX,
        };
        match instruction.mnemonic {
            M::Mov | M::Movzx => {
                let (value, frame) = self.operand(instruction, 1, random);
                if let OperandKind::Memory(_) = instruction.operands()[0].kind {
                    let address = self.address(instruction);
                    self.memory.insert(address, (value, frame));
                } else {
                    self.set(Self::dst(instruction), value, frame);
                }
            }
            M::Movsx => {
                let (value, frame) = self.operand(instruction, 1, random);
                let value = match instruction.operands()[1].kind {
                    OperandKind::Register(source) if source.size() == 1 => {
                        value as u8 as i8 as i32 as u32
                    }
                    _ => value as u16 as i16 as i32 as u32,
                };
                self.set(Self::dst(instruction), value, frame);
            }
            M::Add | M::Sub | M::And | M::Or | M::Xor | M::Adc => {
                let dst = Self::dst(instruction);
                let same = instruction.operands()[1].kind == OperandKind::Register(dst);
                let (a, fa) = self.get(dst);
                let (b, fb) = self.operand(instruction, 1, random);
                let (value, frame) = match instruction.mnemonic {
                    M::Sub | M::Xor if same => (0, false),
                    M::And | M::Or if same => (a, fa),
                    M::Add => (a.wrapping_add(b), fa || fb),
                    M::Adc => (
                        a.wrapping_add(b).wrapping_add(random.below(2) as u32),
                        fa || fb,
                    ),
                    M::Sub => (a.wrapping_sub(b), fa != fb),
                    M::And => (a & b, fa || fb),
                    M::Or => (a | b, fa || fb),
                    _ => (a ^ b, fa || fb),
                };
                // A partial idiom keeps the mark of the bits it does not write.
                self.set(dst, value & size_mask(dst), frame);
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
            M::Push => {
                let (value, frame) = self.operand(instruction, 0, random);
                self.push(value, frame);
            }
            M::Pop => {
                let (value, frame) = self.pop(random);
                self.set(Self::dst(instruction), value, frame);
            }
            M::Leave => {
                self.regs[usize::from(ESP)] = self.regs[7];
                self.frame[usize::from(ESP)] = self.frame[7];
                let (value, frame) = self.pop(random);
                self.regs[7] = value;
                self.frame[7] = frame;
            }
            M::Cmove | M::Cmovne => {
                if random.coin(2) {
                    let (value, frame) = self.operand(instruction, 1, random);
                    self.set(Self::dst(instruction), value, frame);
                }
            }
            M::Sete => {
                let bit = random.below(2) as u32;
                self.set(Self::dst(instruction), bit, false);
            }
            M::Xchg => {
                let (a, b) = (
                    Self::dst(instruction),
                    match instruction.operands()[1].kind {
                        OperandKind::Register(register) => register,
                        kind => panic!("xchg {kind:?}"),
                    },
                );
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
            M::Cdq => {
                let (eax, frame) = self.get(Register::EAX);
                self.set(Register::EDX, ((eax as i32) >> 31) as u32, frame);
            }
            M::Imul => {
                let dst = Self::dst(instruction);
                let (a, fa) = self.get(dst);
                let (b, fb) = self.operand(instruction, 1, random);
                self.set(dst, a.wrapping_mul(b), fa || fb);
            }
            M::Mul => {
                let (al, fa) = self.get(Register::AL);
                let (b, fb) = self.operand(instruction, 0, random);
                self.set(Register::AX, al.wrapping_mul(b) & 0xffff, fa || fb);
            }
            M::Stosd => {
                let (count, fc) = self.get(Register::ECX);
                let (edi, fd) = self.get(Register::EDI);
                let (eax, fa) = self.get(Register::EAX);
                for at in 0..count.min(64) {
                    self.memory.insert(edi.wrapping_add(4 * at), (eax, fa));
                }
                self.set(
                    Register::EDI,
                    edi.wrapping_add(count.wrapping_mul(4)),
                    fd || fc,
                );
                self.set(Register::ECX, 0, false);
            }
            M::Movsd => {
                let (count, fc) = self.get(Register::ECX);
                let (esi, fs) = self.get(Register::ESI);
                let (edi, fd) = self.get(Register::EDI);
                for at in 0..count.min(64) {
                    let value = self.load(esi.wrapping_add(4 * at), random);
                    self.memory.insert(edi.wrapping_add(4 * at), value);
                }
                let bytes = count.wrapping_mul(4);
                self.set(Register::ESI, esi.wrapping_add(bytes), fs || fc);
                self.set(Register::EDI, edi.wrapping_add(bytes), fd || fc);
                self.set(Register::ECX, 0, false);
            }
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
            M::Movd => match instruction.operands()[0].kind {
                OperandKind::Register(register) if gpr(register).is_some() => {
                    let (value, frame) = self.xmm;
                    self.set(register, value, frame);
                }
                _ => self.xmm = self.operand(instruction, 1, random),
            },
            M::Call => {
                let summary = summaries[*call];
                *call += 1;
                return self.call(&summary, broken, random);
            }
            mnemonic => panic!("the interpreter has no rule for {mnemonic:?}"),
        }
        true
    }

    /// An adversarial callee within `summary`, which also breaks the
    /// hypotheses of `broken`.
    fn call(&mut self, summary: &CallSummary, broken: HypothesisSet, random: &mut Random) -> bool {
        let breaks = |set: HypothesisSet| set.iter().any(|hypothesis| broken.contains(hypothesis));
        let esp = self.regs[usize::from(ESP)];
        // The return address, the frame of the callee below it, and the
        // memory that the argument registers may point to.
        self.memory.insert(esp.wrapping_sub(4), (0x40_1234, false));
        for offset in 2..10u32 {
            self.memory.insert(
                esp.wrapping_sub(4 * offset),
                (random.imm32(), random.coin(2)),
            );
        }
        for reg in [0usize, 2, 3] {
            self.memory
                .insert(self.regs[reg], (random.imm32(), random.coin(2)));
        }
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
            let write = match kept {
                Some(set) if destroyed & (1 << reg) == 0 => breaks(set) && random.coin(2),
                _ => true,
            };
            if write {
                self.regs[usize::from(reg)] = random.imm32();
                self.frame[usize::from(reg)] = random.coin(3);
            }
        }
        match summary.stack {
            StackDelta::CalleePops(bytes) => {
                let extra = if breaks(summary.stack_hypotheses) && random.coin(2) {
                    4 * (1 + random.below(3) as u32)
                } else {
                    0
                };
                self.regs[usize::from(ESP)] = esp.wrapping_add(u32::from(bytes) + extra);
            }
            StackDelta::Unknown => {
                self.regs[usize::from(ESP)] = esp.wrapping_add(4 * random.below(5) as u32);
                self.frame[usize::from(ESP)] = random.coin(2);
            }
        }
        true
    }

    /// Whether every register belongs to its abstract value, or, when it
    /// does not, its value lists a hypothesis of `broken`.
    fn check(&self, state: &State, broken: HypothesisSet) -> Result<(), String> {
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
        for reg in 0..GPRS as u8 {
            let value = state.reg(reg);
            let (concrete, frame) = (self.regs[usize::from(reg)], self.frame[usize::from(reg)]);
            if contains(value, concrete, frame, &self.entry) {
                continue;
            }
            if value
                .hypotheses()
                .iter()
                .any(|hypothesis| broken.contains(hypothesis))
            {
                continue;
            }
            return Err(format!(
                "register {reg} is {concrete:#x} (frame {frame}) outside {value:?}, broken {broken:?}"
            ));
        }
        Ok(())
    }
}

/// Whether a concrete value belongs to an abstract one.
fn contains(value: Value, concrete: u32, frame: bool, entry: &[u32; GPRS]) -> bool {
    match value.kind() {
        Kind::Bot => false,
        Kind::Const(c) => concrete == c && !frame,
        Kind::Entry { reg, delta } => {
            concrete == entry[usize::from(reg)].wrapping_add(delta as u32) && (reg == ESP || !frame)
        }
        Kind::Bits { mask, value } => concrete & mask == value && !frame,
        Kind::Top => !frame,
        Kind::TopF => true,
    }
}

/// Runs `paths` random paths of `sample` against its fixed point.
fn check_paths(
    sample: &Sample,
    paths: u32,
    broken: HypothesisSet,
    random: &mut Random,
) -> Result<u64, String> {
    let program = &sample.program;
    let fixpoint =
        solve::solve(program, VisitOrder::ReversePostorder, &mut Unmetered).expect("unmetered");
    let mut checked = 0;
    for _ in 0..paths {
        let mut machine = Machine::new(random);
        let mut at = program.entry as usize;
        for _ in 0..40 {
            let block = &program.blocks[at];
            let mut state = fixpoint.entry[at];
            // Calls of earlier blocks take the summaries before this one.
            let mut call = program.ops[..block.first_op as usize]
                .iter()
                .filter(|op| matches!(op, transfer::Op::Call { .. }))
                .count();
            let mut alive = true;
            for (op, instruction) in program.ops(block).iter().zip(&sample.code[at]) {
                machine.check(&state, broken)?;
                checked += 1;
                if !machine.step(instruction, &program.summaries, &mut call, broken, random) {
                    alive = false;
                    break;
                }
                transfer::apply(&mut state, op, &program.summaries);
            }
            if !alive {
                break;
            }
            machine.check(&state, broken)?;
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
}

/// A callee that breaks a hypothesis only falsifies values that list it.
#[test]
fn every_falsified_value_lists_a_broken_hypothesis() {
    let mut random = Random(0x2545_f491_4f6c_dd1d);
    let sets = [
        HypothesisSet::of(Hypothesis::AbiAssumed),
        HypothesisSet::of(Hypothesis::AbiBodyUnderAbi),
        HypothesisSet::of(Hypothesis::RtlMeasured),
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
    };
    let sample = build(&[vec![call, vec![0x89, 0xd8]]], &[vec![]], vec![summary]);
    let fixpoint = solve::solve(
        &sample.program,
        VisitOrder::ReversePostorder,
        &mut Unmetered,
    )
    .unwrap();
    let mut state = fixpoint.entry[0];
    transfer::apply(
        &mut state,
        &sample.program.ops[0],
        &sample.program.summaries,
    );
    transfer::apply(
        &mut state,
        &sample.program.ops[1],
        &sample.program.summaries,
    );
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
            let fixpoint = solve::solve(&sample.program, order, &mut Unmetered).unwrap();
            let counts = fixpoint.counts;
            assert!(counts.max_block_visits <= STATE_HEIGHT + 1);
            assert!(
                counts.block_visits
                    <= sample.program.blocks.len() as u64 * u64::from(STATE_HEIGHT + 1)
            );
            most = most.max(counts.max_block_visits);
        }
    }
    assert!(most >= 3, "{most}");
}

/// A loop that loses one known bit per iteration visits its head once per
/// rise of the value, close to the height of one register.
#[test]
fn a_loop_that_rises_one_bit_at_a_time_nears_the_height() {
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
        let fixpoint = solve::solve(&sample.program, order, &mut Unmetered).unwrap();
        let visits = fixpoint.counts.max_block_visits;
        assert!(
            (32..=VALUE_HEIGHT + 1).contains(&visits),
            "{order:?} {visits}"
        );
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
    let fixpoint = solve::solve(
        &sample.program,
        VisitOrder::ReversePostorder,
        &mut Unmetered,
    )
    .unwrap();
    assert!((32..=VALUE_HEIGHT + 1).contains(&fixpoint.counts.max_block_visits));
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
/// `cdq`, `setcc`, `movzx` and `movsx`, shifts by `cl`, `imul`, `mul`, string
/// and stack instructions included.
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
        transfer::apply(&mut abstract_state, &op, &[]);
        changed.step(&instruction, &[], &mut 0, HypothesisSet::EMPTY, &mut random);
        for out in 0..GPRS as u8 {
            let value = abstract_state.reg(out);
            let (concrete, frame) = (
                changed.regs[usize::from(out)],
                changed.frame[usize::from(out)],
            );
            compared += 1;
            if contains(value, concrete, frame, &changed.entry) {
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
