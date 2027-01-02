//! What a call goes through when the code put it in memory just before.
//!
//! The dataflow knows a place of the frame by EBP, which is only supposed to be the same after a
//! call. Between two calls of a block it is the same, whatever it is, and so is what the code put
//! at a place and takes back from there. Here each value of a block is a register at some point of
//! it, with a number added, and the dataflow says what the register had there.

use std::collections::BTreeMap;

use super::Stop;
use crate::cfg::{BasicBlock, CfgBudget, Flow, RedecodeKind, Visit, search_work};
use crate::semantics::ops::{BinOp, EBP, ESP, Gpr, Mem, NO_REG, Op, Part, Segment, Src, View};
use crate::semantics::ops::{gpr, lower, mem_operand};
use crate::x86::{FlowControl, OperandKind};
use crate::{Budget, PeView};

/// Bytes charged for one place, as for the entries of the effects.
const PLACE_ENTRY: u64 = 2 * size_of::<(u32, Kept)>() as u64;

/// What `reg` had before the instruction at `at`, with `added`. `NO_REG` has nothing, so then
/// `added` is the value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Kept {
    pub at: u32,
    pub reg: Gpr,
    pub added: u32,
}

impl Kept {
    fn plus(self, more: u32) -> Self {
        let added = self.added.wrapping_add(more);
        Self { added, ..self }
    }

    fn number(added: u32) -> Self {
        let (at, reg) = (0, NO_REG);
        Self { at, reg, added }
    }
}

/// A value and whether it was in memory.
type Known = (Kept, bool);

/// What the blocks of a function are read in.
#[derive(Default)]
pub(super) struct Room {
    /// The address of each instruction, what it does and what it calls.
    read: Vec<(u32, Op, Option<OperandKind>)>,
    places: Places,
}

/// The dwords put in memory. A write from another register may change any of them, so all are from
/// one register at one point.
#[derive(Default)]
struct Places {
    from: (u32, Gpr),
    /// What each one has, by what its address adds to `from`.
    kept: BTreeMap<u32, Kept>,
    /// How many of them the budget has paid for.
    paid: usize,
}

struct Values<'r> {
    regs: [Known; 8],
    places: &'r mut Places,
}

/// Adds to `found` what each call of `block` through a value goes to, up to the one at `last`, when
/// that value was in memory since the call before it.
pub(super) fn called_from_memory<'a>(
    image: &'a PeView<'a>,
    flow: &Flow,
    (block, last): (&BasicBlock, u32),
    room: &mut Room,
    cfg: &mut CfgBudget<'_>,
    found: &mut Vec<Kept>,
) -> Result<(), Stop> {
    let Room { read, places } = room;
    read.clear();
    places.kept.clear();
    let base = image.image_base().0;
    // Decoding pays for each instruction.
    let count = usize::from(block.instruction_count);
    cfg.parent_mut().allocate(read, count)?;
    cfg.visit_block(image, flow, block, RedecodeKind::Semantic, |instruction| {
        let target = match instruction.flow {
            FlowControl::IndirectCall => Some(instruction.operands()[0].kind),
            _ => None,
        };
        let at = (instruction.address.0 - base) as u32;
        read.push((at, lower(instruction, || 0), target));
        if at < last {
            Visit::Continue
        } else {
            Visit::Stop
        }
    })?;
    let budget = cfg.parent_mut();
    let mut values = Values {
        regs: entry(block.start_rva),
        places,
    };
    for (index, (_, op, target)) in read.iter().enumerate() {
        // An instruction reads, takes away and puts one place at most. Each other one that it takes
        // away was paid for when it was put.
        let count = values.places.kept.len();
        budget.work(1 + (count as u64).min(4 * search_work(count)))?;
        let to = match target {
            Some(OperandKind::Register(register)) => gpr(*register)
                .filter(|_| register.size() == 4)
                .map(|reg| values.regs[usize::from(reg)]),
            Some(OperandKind::Memory(memory)) => values.load(&mem_operand(*memory, false)),
            _ => None,
        };
        if let Some((kept, true)) = to {
            budget.push(found, kept)?;
        }
        if let Some(&(next, ..)) = read.get(index + 1) {
            values.step(op, next, budget)?;
        }
    }
    Ok(())
}

fn entry(at: u32) -> [Known; 8] {
    std::array::from_fn(|reg| {
        let (reg, added) = (reg as Gpr, 0);
        (Kept { at, reg, added }, false)
    })
}

impl Values<'_> {
    fn address(&self, mem: &Mem) -> Option<Kept> {
        let is_plain = mem.index == NO_REG && mem.bit == NO_REG && mem.segment == Segment::Flat;
        match mem.base {
            _ if !is_plain => None,
            NO_REG => Some(Kept::number(mem.disp)),
            base => self
                .regs
                .get(usize::from(base))
                .map(|(kept, _)| kept.plus(mem.disp)),
        }
    }

    fn load(&self, mem: &Mem) -> Option<Known> {
        let address = self.address(mem).filter(|_| mem.size == 4)?;
        if self.places.from != (address.at, address.reg) {
            return None;
        }
        let kept = self.places.kept.get(&address.added);
        kept.map(|&kept| (kept, true))
    }

    /// Takes away what a write in `size` bytes at `address` may change. Two addresses are only
    /// apart when both are from one register at one point.
    fn erase(&mut self, address: Option<Kept>, size: u8) {
        let kept = &mut self.places.kept;
        let Some(address) =
            address.filter(|address| size != 0 && self.places.from == (address.at, address.reg))
        else {
            return kept.clear();
        };
        // A dword that starts in the three bytes before it has some of it too.
        let first = address.added.wrapping_sub(3);
        let last = address.added.wrapping_add(u32::from(size) - 1);
        let ranges = match first <= last {
            true => [Some(first..=last), None],
            false => [Some(first..=u32::MAX), Some(0..=last)],
        };
        for range in ranges.into_iter().flatten() {
            while let Some((&at, _)) = kept.range(range.clone()).next() {
                kept.remove(&at);
            }
        }
    }

    fn store(
        &mut self,
        address: Option<Kept>,
        size: u8,
        value: Option<Known>,
        budget: &mut Budget,
    ) -> Result<(), Stop> {
        self.erase(address, size);
        if let (Some(address), 4, Some((value, _))) = (address, size, value) {
            let places = &mut *self.places;
            if places.kept.len() == places.paid {
                budget.reserve(PLACE_ENTRY)?;
                places.paid += 1;
            }
            places.from = (address.at, address.reg);
            places.kept.insert(address.added, value);
        }
        Ok(())
    }

    fn value(&self, src: &Src) -> Option<Known> {
        match src {
            Src::Reg(from) if from.part == Part::Full => Some(self.regs[usize::from(from.reg)]),
            Src::Imm(number) => Some((Kept::number(*number), false)),
            Src::Load(mem) => self.load(mem),
            _ => None,
        }
    }

    /// What `op` does, with `next` as the instruction after it.
    fn step(&mut self, op: &Op, next: u32, budget: &mut Budget) -> Result<(), Stop> {
        let fresh = entry(next);
        let full = |view: &View| view.part == Part::Full;
        let (sp, bp) = (usize::from(ESP), usize::from(EBP));
        let moved = |(kept, by_memory): Known, more: u32| (kept.plus(more), by_memory);
        match op {
            Op::Move { dst, src } if full(dst) => {
                let to = usize::from(dst.reg);
                self.regs[to] = self.value(src).unwrap_or(fresh[to]);
            }
            Op::Lea {
                dst,
                base,
                index: NO_REG,
                disp,
                ..
            } if *base < 8 => {
                self.regs[usize::from(*dst)] = moved(self.regs[usize::from(*base)], *disp);
            }
            Op::Binary {
                op: op @ (BinOp::Add | BinOp::Sub),
                dst,
                src: Src::Imm(number),
            } if full(dst) => {
                let more = match op {
                    BinOp::Add => *number,
                    _ => number.wrapping_neg(),
                };
                let to = usize::from(dst.reg);
                self.regs[to] = moved(self.regs[to], more);
            }
            Op::Xchg { a, b } if full(a) && full(b) => {
                self.regs.swap(usize::from(a.reg), usize::from(b.reg));
            }
            Op::Store { mem, src } => {
                self.store(self.address(mem), mem.size, self.value(src), budget)?;
            }
            Op::Push { delta, src } => {
                let value = src.as_ref().and_then(|src| self.value(src));
                self.regs[sp] = moved(self.regs[sp], *delta as u32);
                let size = delta.unsigned_abs() as u8;
                self.store(Some(self.regs[sp].0), size, value, budget)?;
            }
            Op::Pop {
                dst: Some(dst),
                store: None,
                delta: 4,
            } if full(dst) => {
                let value = self.load(&Mem::stack(0, 4));
                self.regs[sp] = moved(self.regs[sp], 4);
                let to = usize::from(dst.reg);
                self.regs[to] = value.unwrap_or(fresh[to]);
            }
            Op::Leave => {
                self.regs[sp] = self.regs[bp];
                self.regs[bp] = self.load(&Mem::stack(0, 4)).unwrap_or(fresh[bp]);
                self.regs[sp] = moved(self.regs[sp], 4);
            }
            Op::Call { .. }
            | Op::Generic {
                incomplete: true, ..
            } => {
                self.regs = fresh;
                self.places.kept.clear();
            }
            _ => {
                match op {
                    Op::Generic {
                        store: Some(mem), ..
                    }
                    | Op::XchgMem { mem, .. } => self.erase(self.address(mem), mem.size),
                    Op::Pop { store: Some(_), .. } | Op::PushAll { .. } => self.places.kept.clear(),
                    _ => {}
                }
                let written = op.written();
                for (reg, fresh) in fresh.into_iter().enumerate() {
                    if written & 1 << reg != 0 {
                        self.regs[reg] = fresh;
                    }
                }
            }
        }
        Ok(())
    }
}
