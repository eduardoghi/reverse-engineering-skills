//! Where a function goes by the tables and the addresses that it has.
//!
//! The base of a table may come before its first cell, when the lowest value of its index is not
//! zero, and then no dword next to the cells tells of the table. So the functions with an address
//! at a cell, or before it as far as [`MOST_BEFORE`], are read forward from their start, each one
//! once in a session, with what the code of a run shows of its registers and of the top of the
//! stack, as an address, a cell of a table or the range of an index. A jump, a call or a return by
//! one of these goes to what the file has there. When nothing bounds the index, the table has all
//! the relocated dwords of the row that starts at its base.
//!
//! An address that the code computes is not followed.

use std::collections::btree_map::Entry;

use super::*;
use crate::x86::{CodeSize, MemoryOperand, Mnemonic, Operand, OperandKind, Register};

/// How far before a cell the base of its table is looked for.
const MOST_BEFORE: u64 = 4 * 1024;
/// The cells that are looked at when nothing bounds the index and the one at the base has no
/// address.
const MOST_LOOSE: u32 = 16;
/// The most cells of a table.
const MOST_CELLS: u32 = 1 << 16;
/// The instructions that a run reads again past one that was read, by which what it knows may tell
/// where a jump goes.
const MOST_AGAIN: u32 = 16;
/// Bytes charged for one function that was read, besides its addresses.
const AIMS_ENTRY: u64 = 4 * size_of::<(Va, Aims)>() as u64;

/// The registers whose value is followed, without ESP.
const GENERAL: [Register; 7] = [
    Register::EAX,
    Register::ECX,
    Register::EDX,
    Register::EBX,
    Register::EBP,
    Register::ESI,
    Register::EDI,
];

/// The lowest and the highest value, when the code bounds them.
type Bounds = (Option<u32>, Option<u32>);

#[derive(Clone, Copy)]
enum Known {
    Number(u32),
    /// What the dword at this address has, past as many dwords as an index in these bounds says.
    Cell(u32, Bounds),
}

/// What a run knows after each instruction, by the number of each register.
#[derive(Default)]
struct State {
    values: [Option<Known>; 8],
    bounds: [Bounds; 8],
    /// The register that each one was copied from, and what was added to it since.
    copies: [Option<(usize, u32)>; 8],
    /// What was pushed, the top last.
    stack: Vec<Option<Known>>,
    /// The register and the number of the last comparison.
    compared: Option<(usize, u32)>,
}

fn number_of(register: Register) -> Option<usize> {
    register.is_gpr32().then(|| register.number())
}

fn register_of(operand: Option<&Operand>) -> Option<usize> {
    match operand?.kind {
        OperandKind::Register(register) => number_of(register),
        _ => None,
    }
}

fn memory_of(operand: Option<&Operand>) -> Option<MemoryOperand> {
    match operand?.kind {
        OperandKind::Memory(memory) => Some(memory),
        _ => None,
    }
}

impl State {
    fn value(&self, operand: Option<&Operand>) -> Option<Known> {
        match operand?.kind {
            OperandKind::Immediate { value, .. } => Some(Known::Number(value)),
            OperandKind::Register(register) => self.values[number_of(register)?],
            OperandKind::Memory(memory) => self.cell(&memory),
            _ => None,
        }
    }

    fn cell(&self, memory: &MemoryOperand) -> Option<Known> {
        if memory.segment_prefix != Register::None || memory.address_size != CodeSize::Code32 {
            return None;
        }
        let base = match (memory.base, number_of(memory.base)) {
            (Register::None, _) => 0,
            (_, Some(base)) => match self.values[base]? {
                Known::Number(value) => value,
                Known::Cell(..) => return None,
            },
            _ => return None,
        };
        let bounds = match (memory.index, number_of(memory.index)) {
            (Register::None, _) => (Some(0), Some(0)),
            (_, Some(index)) if memory.scale == 4 => self.bounds[index],
            _ => return None,
        };
        Some(Known::Cell(base.wrapping_add(memory.displacement), bounds))
    }

    fn forget(&mut self, at: usize) {
        (self.values[at], self.bounds[at], self.copies[at]) = (None, (None, None), None);
        for copy in &mut self.copies {
            *copy = copy.filter(|&(of, _)| of != at);
        }
    }

    /// The register that `at` is a copy of, with `more` added.
    fn origin(&self, at: usize, more: u32) -> (usize, u32) {
        self.copies[at].map_or((at, more), |(of, added)| (of, added.wrapping_add(more)))
    }

    /// Bounds the register of the last comparison by the branch that was not taken.
    fn bound(&mut self, branch: Mnemonic) {
        use Mnemonic::{Ja, Jae, Jb, Jbe, Jg, Jge, Jl, Jle};
        let Some((at, value)) = self.compared else {
            return;
        };
        let bounds = &mut self.bounds[at];
        match branch {
            Ja | Jg => bounds.1 = Some(value),
            Jae | Jge => bounds.1 = value.checked_sub(1),
            Jb | Jl => bounds.0 = Some(value),
            Jbe | Jle => bounds.0 = value.checked_add(1),
            _ => return,
        }
        let (low, high) = *bounds;
        if let Some((of, added)) = self.copies[at] {
            let bounds = &mut self.bounds[of];
            bounds.0 = Some(low.unwrap_or(0).wrapping_sub(added)).or(bounds.0);
            bounds.1 = high.map(|high| high.wrapping_sub(added)).or(bounds.1);
        }
    }

    /// What is known after `one`, which goes on to the next one.
    fn step(&mut self, one: &Instruction, budget: &mut Budget) -> crate::Result<()> {
        use Mnemonic::{Add, And, Cmp, Dec, Inc, Lea, Mov, Pop, Push, Sub};
        let operands = one.operands();
        let first = register_of(operands.first());
        let second = operands.get(1);
        if one.flow == FlowControl::ConditionalBranch {
            self.bound(one.mnemonic);
            return Ok(());
        }
        self.compared = None;
        if matches!(one.flow, FlowControl::Call | FlowControl::IndirectCall) {
            for register in [Register::EAX, Register::ECX, Register::EDX] {
                self.forget(register.number());
            }
            self.stack.clear();
            return Ok(());
        }
        let number = match self.value(second) {
            Some(Known::Number(number)) => Some(number),
            _ => None,
        };
        match one.mnemonic {
            Push => {
                let value = self.value(operands.first());
                return budget.push(&mut self.stack, value);
            }
            Pop => {
                let value = self.stack.pop().flatten();
                if let Some(at) = first {
                    self.forget(at);
                    self.values[at] = value;
                }
                return Ok(());
            }
            Cmp => {
                self.compared = first.zip(number);
                return Ok(());
            }
            _ => {}
        }
        let top = memory_of(operands.first()).filter(|memory| memory.base == Register::ESP);
        if let Some(memory) = top {
            let is_top = memory.index == Register::None && memory.displacement == 0;
            let value = self.value(second).filter(|_| one.mnemonic == Mov && is_top);
            match self.stack.last_mut().filter(|_| is_top) {
                Some(last) => *last = value,
                None => self.stack.clear(),
            }
        }
        let from = register_of(second);
        let memory = memory_of(second);
        let copied = first.map(|at| self.origin(at, 0)).zip(number);
        let was = first.map(|at| self.copies[at]).unwrap_or_default();
        let known = match (one.mnemonic, first) {
            (Mov, Some(_)) => {
                let bounds = from.map_or((None, None), |from| self.bounds[from]);
                let copy = from.map(|from| self.origin(from, 0));
                Some((self.value(second), bounds, copy))
            }
            (Lea, Some(_)) => {
                memory
                    .filter(|memory| memory.index == Register::None)
                    .map(|memory| {
                        let added = memory.displacement;
                        let base = number_of(memory.base);
                        let value = match (memory.base, base.and_then(|base| self.values[base])) {
                            (Register::None, _) => Some(Known::Number(added)),
                            (_, value) => value.filter(|_| added == 0),
                        };
                        let copy = base.map(|base| self.origin(base, added));
                        (value, (None, None), copy)
                    })
            }
            (Add | Sub, Some(_)) => copied.map(|(_, number)| {
                let more = match one.mnemonic {
                    Add => number,
                    _ => number.wrapping_neg(),
                };
                let copy = was.map(|(of, added)| (of, added.wrapping_add(more)));
                (None, (None, None), copy)
            }),
            (Inc | Dec, Some(_)) => {
                let more = if one.mnemonic == Inc { 1 } else { u32::MAX };
                let copy = was.map(|(of, added)| (of, added.wrapping_add(more)));
                Some((None, (None, None), copy))
            }
            (And, Some(_)) => number.map(|most| (None, (None, Some(most)), None)),
            _ => None,
        };
        for register in GENERAL {
            if one.access.write_gpr.contains(register) {
                self.forget(register.number());
            }
        }
        if one.access.write_gpr.contains(Register::ESP) {
            self.stack.clear();
        }
        if let (Some(at), Some((value, bounds, copy))) = (first, known) {
            let copy = copy.filter(|&(of, _)| of != at);
            (self.values[at], self.bounds[at], self.copies[at]) = (value, bounds, copy);
        }
        Ok(())
    }
}

/// What a reading forward of one function keeps.
struct Reading {
    /// The code up to the start of the next function.
    within: Range<Va>,
    read: BTreeSet<Va>,
    open: Vec<Va>,
    aims: Aims,
}

/// What the code of one function goes to by a table or by an address that it has, and the jumps that
/// do it, both in order.
#[derive(Default)]
pub(super) struct Aims {
    to: Vec<Va>,
    by: Vec<Va>,
}

impl Reading {
    fn go(&mut self, to: Va, budget: &mut Budget) -> crate::Result<()> {
        match self.within.contains(&to) && !self.read.contains(&to) {
            true => budget.push(&mut self.open, to),
            false => Ok(()),
        }
    }
}

/// How an instruction has the address that ends at its last byte.
enum Form {
    /// As the base of a table, or as one that a register may take to be it.
    Base,
    /// As that of the only dword that it reads.
    Dword,
}

/// The form of the instruction whose operand is the dword at `at`.
fn form_of(image: &PeView<'_>, at: Va) -> Option<Form> {
    let head = bytes_between(image, before(at, 3)?, at)?;
    Some(match *head {
        [0xff, 0x14 | 0x24 | 0x34, sib] | [0x8b | 0x8d, _, sib] if sib & 0xc7 == 0x85 => Form::Base,
        [_, 0x8d, modrm] if modrm & 0xc7 == 5 => Form::Base,
        [_, _, 0xb8..=0xbf] => Form::Base,
        [_, 0xff, 0x15 | 0x25 | 0x35] | [_, _, 0xa1] => Form::Dword,
        [_, 0x8b, modrm] if modrm & 0xc7 == 5 => Form::Dword,
        _ => return None,
    })
}

impl Analysis<'_, '_> {
    /// Puts in the queue the starts of the functions that go to an address in the run by a table or
    /// by a relocated dword.
    pub(super) fn starts_that_have_an_address(
        &mut self,
        way: impl Fn(Va, WayKind, Option<Va>) -> WayIn,
        back: &mut Back,
    ) -> Result<(), Stop> {
        let image = self.image();
        let (low, high) = (back.run[back.run.len() - 1], Va(back.run[0].0 + 1));
        let mut cells: Vec<(Va, Va)> = Vec::new();
        let (references, budget) = self.references()?;
        let kept = references.relocated_between(low, high, budget)?;
        budget.work((kept.len() as u64).saturating_mul(search_work(back.run.len())))?;
        for &(to, at) in kept {
            if back.runs(to) && !back.shown.is_apart(to) {
                budget.push(&mut cells, (to, at))?;
            }
        }
        let mut sites: Vec<Va> = Vec::new();
        for &(to, cell) in &cells {
            sites.clear();
            let first = Va(cell.0.saturating_sub(MOST_BEFORE));
            let (references, budget) = self.references()?;
            let near = references.relocated_between(first, Va(cell.0 + 1), budget)?;
            budget.work(near.len() as u64)?;
            for &(base, at) in near {
                let reads = match form_of(image, at) {
                    Some(Form::Base) => true,
                    Some(Form::Dword) => base == cell,
                    None => false,
                };
                if reads {
                    budget.push(&mut sites, at)?;
                }
            }
            // The code with the address itself may go to it.
            let section = image.va_to_rva(cell).and_then(|rva| image.section_at(rva));
            if section.is_some_and(|section| section.executable) {
                budget.push(&mut sites, cell)?;
            }
            for &site in &sites {
                if let Some(start) = self.goes_from(site, to, back)? {
                    let item = Item {
                        at: start,
                        end: start,
                        branch: None,
                    };
                    let way = way(to, WayKind::Pointed, Some(cell));
                    self.budget()
                        .push(&mut back.shown.queue, (item, Some(way)))?;
                }
            }
        }
        Ok(())
    }

    /// The start of the function with the code at `site` when it goes to `to`.
    fn goes_from(&mut self, site: Va, to: Va, back: &mut Back) -> Result<Option<Va>, Stop> {
        let Some(start) = self.read_function(site, back)? else {
            return Ok(None);
        };
        let aims = &back.shown.aims[&start].to;
        self.budget().work(search_work(aims.len()))?;
        Ok(aims.binary_search(&to).is_ok().then_some(start))
    }

    /// Whether reading the function with the jump by a table at `site` told where it goes.
    pub(super) fn tells_where(&mut self, site: Va, back: &mut Back) -> Result<bool, Stop> {
        let Some(start) = self.read_function(site, back)? else {
            return Ok(false);
        };
        let by = &back.shown.aims[&start].by;
        self.budget().work(search_work(by.len()))?;
        Ok(by.binary_search(&site).is_ok())
    }

    /// Reads the function with the code at `site`, if no search did yet, and gives its start. What
    /// that takes is not of the work where the search stops, since it is read once.
    fn read_function(&mut self, site: Va, back: &mut Back) -> Result<Option<Va>, Stop> {
        let starts = self.code_index()?.starts();
        let search = search_work(starts.len());
        let next = starts.partition_point(|start| start.va <= site);
        let start = next.checked_sub(1).map(|at| starts[at].va);
        let end = starts.get(next).map_or(Va(u64::MAX), |start| start.va);
        self.budget().work(search)?;
        let Some(start) = start else {
            return Ok(None);
        };
        let before = self.budget().used().work;
        self.budget().work(search_work(back.shown.aims.len()))?;
        if let Entry::Vacant(empty) = back.shown.aims.entry(start) {
            let aims = self.read_aims(start..end)?;
            self.budget().reserve(AIMS_ENTRY)?;
            empty.insert(aims);
        }
        let read = self.budget().used().work - before;
        back.most = back.most.saturating_add(read);
        Ok(Some(start))
    }

    /// Where the function `within` goes by a table or by an address that it has, in order.
    fn read_aims(&mut self, within: Range<Va>) -> Result<Aims, Stop> {
        let mut reading = Reading {
            open: Vec::new(),
            read: BTreeSet::new(),
            aims: Aims::default(),
            within,
        };
        let first = reading.within.start;
        reading.go(first, self.budget())?;
        while let Some(start) = reading.open.pop() {
            self.read_run(start, &mut reading)?;
        }
        for all in [&mut reading.aims.to, &mut reading.aims.by] {
            self.budget().sort(all.len())?;
            sort_by_key(all, self.budget(), |&at| at)?;
            all.dedup();
        }
        Ok(reading.aims)
    }

    /// Reads the instructions from `start` on that go on one to the next.
    fn read_run(&mut self, start: Va, reading: &mut Reading) -> Result<(), Stop> {
        let mut state = State::default();
        let (mut at, mut again) = (start, 0);
        if reading.read.contains(&start) {
            return Ok(());
        }
        while reading.within.contains(&at) {
            let Some(one) = self.read_one(at)? else {
                return Ok(());
            };
            let budget = self.budget();
            budget.work(2 * search_work(reading.read.len()))?;
            budget.reserve(SEEN_ENTRY)?;
            if !reading.read.insert(at) {
                again += 1;
                if again > MOST_AGAIN {
                    return Ok(());
                }
            }
            let operand = one.operands().first();
            match operand.map(|operand| operand.kind) {
                Some(OperandKind::NearBranch { target: to, .. })
                | Some(OperandKind::FarBranch { offset: to, .. }) => {
                    reading.go(Va(u64::from(to)), budget)?;
                }
                _ => {}
            }
            let by = match one.flow {
                FlowControl::IndirectBranch | FlowControl::IndirectCall => state.value(operand),
                FlowControl::Return => state.stack.last().copied().flatten(),
                _ => None,
            };
            if let Some(known) = by {
                self.budget().push(&mut reading.aims.by, at)?;
                self.go_by(known, reading)?;
            }
            if one.mnemonic == Mnemonic::Push {
                self.read_frame(&one, &state, reading)?;
            }
            let is_call = matches!(one.flow, FlowControl::Call | FlowControl::IndirectCall);
            if !goes_on(one.flow) || is_call && self.is_the_end(&one)? {
                return Ok(());
            }
            state.step(&one, self.budget())?;
            at = Va(at.0 + u64::from(one.len));
        }
        Ok(())
    }

    /// Adds the addresses that `known` has.
    fn go_by(&mut self, known: Known, reading: &mut Reading) -> Result<(), Stop> {
        let image = self.image();
        let (references, budget) = self.references()?;
        let mut add = |to: Va, budget: &mut Budget| {
            budget.push(&mut reading.aims.to, to)?;
            reading.go(to, budget)
        };
        let (base, (low, high)) = match known {
            Known::Number(to) => return Ok(add(Va(u64::from(to)), budget)?),
            Known::Cell(base, bounds) => (base, bounds),
        };
        let high = high.filter(|&high| high < MOST_CELLS);
        let first = if high.is_some() { low.unwrap_or(0) } else { 0 };
        let mut in_a_row = high.is_none();
        for index in first..=high.unwrap_or(MOST_CELLS - 1) {
            budget.work(4)?;
            let cell = Va(u64::from(base.wrapping_add(index.wrapping_mul(4))));
            let to = read_u32_at(image, cell, budget)?.map(|to| Va(u64::from(to)));
            match to {
                Some(to) if references.has(to, cell, budget)? => add(to, budget)?,
                _ if in_a_row && index > 0 => break,
                _ => in_a_row = false,
            }
            if high.is_none() && !in_a_row && index + 1 >= MOST_LOOSE {
                break;
            }
        }
        Ok(())
    }

    /// Adds to what is left to read the code that the exception frame has which `push` opens, or
    /// the one that a `finally` goes on to by it.
    fn read_frame(
        &mut self,
        push: &Instruction,
        state: &State,
        reading: &mut Reading,
    ) -> Result<(), Stop> {
        let image = self.image();
        let operand = push.operands().first();
        let closes = |at: Va| {
            image
                .va_to_rva(at)
                .is_some_and(|rva| closes_a_frame(image, rva.0))
        };
        if let Some(OperandKind::Immediate { value, .. }) = operand.map(|operand| operand.kind) {
            if closes(push.address) {
                reading.go(Va(u64::from(value)), self.budget())?;
            }
            return Ok(());
        }
        let links = memory_of(operand).is_some_and(|memory| memory.segment == Register::FS);
        let Some(Some(Known::Number(handler))) = state.stack.last().filter(|_| links) else {
            return Ok(());
        };
        let handler = Va(u64::from(*handler));
        let (references, budget) = self.references()?;
        reading.go(handler, budget)?;
        let Some(after) = jump_len(image, handler).map(|len| Va(handler.0 + len)) else {
            return Ok(());
        };
        let pairs = count_pairs(image, references, after, budget)?;
        for pair in 0..pairs {
            let cell = Va(after.0 + 8 + 8 * u64::from(pair));
            if let Some(to) = read_u32_at(image, cell, budget)? {
                reading.go(Va(u64::from(to)), budget)?;
            }
        }
        if pairs == 0 {
            reading.go(after, budget)?;
        }
        Ok(())
    }
}
