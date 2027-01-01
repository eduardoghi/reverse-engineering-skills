//! Where a function goes by the tables and the addresses that it has.
//!
//! The base of a table may come before its first cell, when the lowest value of its index is not
//! zero, and then no dword next to the cells tells of the table. So the functions with an address
//! at a cell, or before it as far as [`MOST_BEFORE`], are read forward from their start, each one
//! once in a session, with what each path shows of its registers and of the top of the stack, as an
//! address, a cell of a table or the range of an index. A jump, a call or a return by one of these
//! goes to what the file has there. When nothing bounds the index, the table has all the relocated
//! dwords of the row that starts at its base.
//!
//! Code that more than one path gets to is read again by each one that knows something else there.
//! What a limit leaves out is told ([`Aims::cut`]).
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
/// The times that the code at one address is read, each one by what another path knows there.
const MOST_KNOWN: usize = 16;
/// After how many of them nothing bounds an index any more, and the code may go to all the addresses
/// that were pushed.
const MOST_BOUNDED: usize = 4;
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

/// Some values of a register in a row, which may go on from the highest number to zero.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Span {
    first: u32,
    /// How many come after the first one.
    more: u32,
}

impl Span {
    fn new(first: u32, last: u32) -> Self {
        let more = last.wrapping_sub(first);
        Self { first, more }
    }

    fn last(self) -> u32 {
        self.first.wrapping_add(self.more)
    }

    fn has(self, value: u32) -> bool {
        value.wrapping_sub(self.first) <= self.more
    }

    fn covers(self, other: Self) -> bool {
        let from = other.first.wrapping_sub(self.first);
        from <= self.more && other.more <= self.more - from
    }

    /// A row with all the values of both. `None` when there is no such value.
    fn and(self, other: Self) -> Option<Self> {
        let (starts, other_starts) = (other.has(self.first), self.has(other.first));
        match (starts, other_starts) {
            (true, true) => Some(if self.more <= other.more { self } else { other }),
            (true, false) if other.covers(self) => Some(self),
            (true, false) => Some(Self::new(self.first, other.last())),
            (false, true) if self.covers(other) => Some(other),
            (false, true) => Some(Self::new(other.first, self.last())),
            (false, false) => None,
        }
    }

    fn less(self, number: u32) -> Self {
        let first = self.first.wrapping_sub(number);
        Self { first, ..self }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Known {
    Number(u32),
    /// What the dword at this address has, past as many dwords as an index in this row says.
    Cell(u32, Option<Span>),
}

/// What a run knows after each instruction, by the number of each register.
#[derive(Clone, Default)]
struct State {
    values: [Option<Known>; 8],
    bounds: [Option<Span>; 8],
    /// The register that each one was copied from, and what was added to it since.
    copies: [Option<(usize, u32)>; 8],
    /// What was pushed, the top last.
    stack: Vec<Option<Known>>,
    /// The register and the number of the last comparison.
    compared: Option<(usize, u32)>,
    /// Whether the code is read only because a `ret` may go to it, from an address that was pushed.
    is_supposed: bool,
}

/// One thing that a [`State`] knows.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Fact {
    Value(usize, Known),
    Bound(usize, Span),
    Copy(usize, (usize, u32)),
    /// What was pushed, by how far it is from the top.
    Pushed(usize, Known),
}

/// Whether reading code by what `read` knows tells all that reading it by `new` does.
fn covers(read: &[Fact], new: &[Fact]) -> bool {
    let is_value = |fact: &&Fact| matches!(fact, Fact::Value(..) | Fact::Pushed(..));
    // A jump by a register goes where the value says, and is not told by one that is not known.
    read.iter().filter(is_value).eq(new.iter().filter(is_value))
        && read.iter().all(|fact| match *fact {
            Fact::Bound(at, span) => (new.iter()).any(
                |one| matches!(*one, Fact::Bound(of, other) if of == at && span.covers(other)),
            ),
            _ => new.contains(fact),
        })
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
            (Register::None, _) => Some(Span::new(0, 0)),
            (_, Some(index)) if memory.scale == 4 => match self.values[index] {
                Some(Known::Number(number)) => Some(Span::new(number, number)),
                _ => self.bounds[index],
            },
            _ => return None,
        };
        Some(Known::Cell(base.wrapping_add(memory.displacement), bounds))
    }

    fn forget(&mut self, at: usize) {
        (self.values[at], self.bounds[at], self.copies[at]) = (None, None, None);
        for copy in &mut self.copies {
            *copy = copy.filter(|&(of, _)| of != at);
        }
    }

    /// The register that `at` is a copy of, with `more` added.
    fn origin(&self, at: usize, more: u32) -> (usize, u32) {
        self.copies[at].map_or((at, more), |(of, added)| (of, added.wrapping_add(more)))
    }

    /// Leaves what tells where code that other paths get to goes. A number that is no address in
    /// `image` can only be an index.
    fn settle(&mut self, image: &PeView<'_>, is_wide: bool) {
        let is_address = |value: &Known| match *value {
            Known::Number(number) => image.va_to_rva(Va(u64::from(number))).is_some(),
            Known::Cell(..) => true,
        };
        for (value, bound) in self.values.iter_mut().zip(&mut self.bounds) {
            if let Some(Known::Number(number)) = *value {
                *bound = Some(Span::new(number, number));
            }
            *value = value.filter(is_address);
        }
        for value in &mut self.stack {
            *value = value.filter(is_address);
        }
        if is_wide {
            (self.bounds, self.copies) = Default::default();
            self.stack.clear();
        }
        self.compared = None;
    }

    /// What is known, without what was pushed below the last dword that is.
    fn facts(&self, budget: &mut Budget) -> crate::Result<Vec<Fact>> {
        let registers = (0..self.values.len()).flat_map(|at| {
            let value = self.values[at].map(|value| Fact::Value(at, value));
            let bound = self.bounds[at].map(|span| Fact::Bound(at, span));
            let copy = self.copies[at].map(|copy| Fact::Copy(at, copy));
            [value, bound, copy]
        });
        let pushed = (self.stack.iter().rev().enumerate())
            .map(|(depth, known)| known.map(|known| Fact::Pushed(depth, known)));
        let all = registers.chain(pushed);
        budget.work((3 * self.values.len() + self.stack.len()) as u64)?;
        let all = all.flatten();
        let mut facts = Vec::new();
        budget.allocate(&mut facts, all.clone().count())?;
        facts.extend(all);
        Ok(facts)
    }

    /// Takes what a `ret` with this operand takes from the stack, and gives where it goes.
    fn give_back(&mut self, more: Option<&Operand>) -> Option<Known> {
        let to = self.stack.pop().flatten();
        if let Some(OperandKind::Immediate { value, .. }) = more.map(|operand| operand.kind) {
            let left = match value % 4 {
                0 => self.stack.len().saturating_sub(value as usize / 4),
                _ => 0,
            };
            self.stack.truncate(left);
        }
        to
    }

    /// Bounds the register of the last comparison by whether `branch` was taken.
    fn bound(&mut self, branch: Mnemonic, is_taken: bool) {
        use Mnemonic::{Ja, Jae, Jb, Jbe, Jg, Jge, Jl, Jle};
        const LEAST: u32 = i32::MIN as u32;
        const MOST: u32 = i32::MAX as u32;
        let Some((at, value)) = self.compared else {
            return;
        };
        // The lowest and the highest number of the comparison, and whether the values are the ones
        // from `value` on, or the ones past it. The other ones are before.
        let (least, most, has_it) = match branch {
            Jae | Jb => (0, u32::MAX, true),
            Ja | Jbe => (0, u32::MAX, false),
            Jge | Jl => (LEAST, MOST, true),
            Jg | Jle => (LEAST, MOST, false),
            _ => return,
        };
        let is_above = is_taken == matches!(branch, Ja | Jae | Jg | Jge);
        let bound = match (is_above, has_it) {
            (true, true) => Some(Span::new(value, most)),
            (true, false) => (value != most).then(|| Span::new(value.wrapping_add(1), most)),
            (false, true) => (value != least).then(|| Span::new(least, value.wrapping_sub(1))),
            (false, false) => Some(Span::new(least, value)),
        };
        // No value of a path that the code seems to leave out is known.
        let and = |one: Option<Span>, other: Option<Span>| match (one, other) {
            (Some(one), Some(other)) => one.and(other),
            (one, other) => one.or(other),
        };
        let bound = bound.and_then(|bound| and(self.bounds[at], Some(bound)));
        self.bounds[at] = bound;
        if let (Some((of, added)), Some(bound)) = (self.copies[at], bound) {
            self.bounds[of] = and(self.bounds[of], Some(bound.less(added)));
        }
    }

    /// What is known after `one`, which goes on to the next one.
    fn step(&mut self, one: &Instruction, budget: &mut Budget) -> crate::Result<()> {
        use Mnemonic::{Add, And, Cmp, Dec, Inc, Lea, Mov, Pop, Push, Sub};
        let operands = one.operands();
        let first = register_of(operands.first());
        let second = operands.get(1);
        if one.flow == FlowControl::ConditionalBranch {
            self.bound(one.mnemonic, false);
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
                let bounds = from.and_then(|from| self.bounds[from]);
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
                        (value, None, copy)
                    })
            }
            (Add | Sub, Some(_)) => copied.map(|(_, number)| {
                let more = match one.mnemonic {
                    Add => number,
                    _ => number.wrapping_neg(),
                };
                let copy = was.map(|(of, added)| (of, added.wrapping_add(more)));
                (None, None, copy)
            }),
            (Inc | Dec, Some(_)) => {
                let more = if one.mnemonic == Inc { 1 } else { u32::MAX };
                let copy = was.map(|(of, added)| (of, added.wrapping_add(more)));
                Some((None, None, copy))
            }
            (And, Some(_)) => number.map(|most| (None, Some(Span::new(0, most)), None)),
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
    /// By the address of each instruction that was read.
    read: BTreeSet<Va>,
    /// What was known each time that the code from an address on was read, and the same of what is
    /// supposed. A table with a gap has more cells by a bound than with nothing known, so what a
    /// supposed reading tells is added to the others and does not stand for one.
    known: [BTreeMap<Va, Vec<Vec<Fact>>>; 2],
    open: Vec<(Va, State)>,
    aims: Aims,
}

/// What the code of one function goes to by a table or by an address that it has, and the jumps that
/// do it by what every path to them knows, both in order.
#[derive(Default)]
pub(super) struct Aims {
    to: Vec<Va>,
    by: Vec<Va>,
    /// The jumps that some path gets to without what tells where they go.
    untold: Vec<Va>,
    /// The first limit that left something out.
    cut: Option<CfgResource>,
}

impl Reading {
    /// Leaves the code at `to` to be read by what `state` knows.
    fn go(&mut self, to: Va, state: &State, budget: &mut Budget) -> crate::Result<()> {
        if !self.within.contains(&to) {
            return Ok(());
        }
        let mut stack = Vec::new();
        budget.allocate(&mut stack, state.stack.len())?;
        stack.extend_from_slice(&state.stack);
        let state = State {
            stack,
            values: state.values,
            bounds: state.bounds,
            copies: state.copies,
            compared: None,
            is_supposed: state.is_supposed,
        };
        budget.push(&mut self.open, (to, state))
    }

    /// Whether the code at `at` is still to be read by what `state` knows, which is left with what
    /// counts there.
    fn is_new(
        &mut self,
        at: Va,
        state: &mut State,
        image: &PeView<'_>,
        budget: &mut Budget,
    ) -> crate::Result<bool> {
        let known = &mut self.known[usize::from(state.is_supposed)];
        budget.work(2 * search_work(known.len()) + state.stack.len() as u64)?;
        budget.reserve(SEEN_ENTRY)?;
        let is_wide = known.entry(at).or_default().len() >= MOST_BOUNDED;
        if is_wide {
            // A return may go to any address that is not followed in the stack any more, and nothing
            // is known there.
            let supposed = State {
                is_supposed: true,
                ..State::default()
            };
            for value in state.stack.iter().flatten() {
                let to = match *value {
                    Known::Number(to) => Some(to),
                    Known::Cell(base, Some(Span { first, more: 0 })) => {
                        let cell = base.wrapping_add(first.wrapping_mul(4));
                        read_u32_at(image, Va(u64::from(cell)), budget)?
                    }
                    Known::Cell(..) => {
                        self.aims.cut.get_or_insert(CfgResource::BoundSearch);
                        None
                    }
                };
                if let Some(to) = to.map(|to| Va(u64::from(to))) {
                    budget.push(&mut self.aims.to, to)?;
                    self.go(to, &supposed, budget)?;
                }
            }
        }
        state.settle(image, is_wide);
        let facts = state.facts(budget)?;
        let known = self.known[usize::from(state.is_supposed)]
            .entry(at)
            .or_default();
        for one in known.iter() {
            budget.work(1 + (one.len() * facts.len()) as u64)?;
            if covers(one, &facts) {
                return Ok(false);
            }
        }
        if known.len() == MOST_KNOWN {
            self.aims.cut.get_or_insert(CfgResource::BoundSearch);
            return Ok(false);
        }
        budget.push(known, facts)?;
        Ok(true)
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
    pub(super) fn goes_from(
        &mut self,
        site: Va,
        to: Va,
        back: &mut Back,
    ) -> Result<Option<Va>, Stop> {
        let Some(start) = self.read_function(site, back)? else {
            return Ok(None);
        };
        let aims = &back.shown.aims[&start];
        self.budget().work(search_work(aims.to.len()))?;
        let goes = aims.to.binary_search(&to).is_ok();
        if let Some(limit) = aims.cut.filter(|_| !goes) {
            back.left.get_or_insert(Exhaustion::Cfg(limit));
        }
        Ok(goes.then_some(start))
    }

    /// Whether reading the function with the jump by a table at `site` told where it goes.
    pub(super) fn tells_where(&mut self, site: Va, back: &mut Back) -> Result<bool, Stop> {
        let Some(start) = self.read_function(site, back)? else {
            return Ok(false);
        };
        let aims = &back.shown.aims[&start];
        self.budget().work(search_work(aims.by.len()))?;
        Ok(aims.cut.is_none() && aims.by.binary_search(&site).is_ok())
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
            known: Default::default(),
            aims: Aims::default(),
            within,
        };
        let first = reading.within.start;
        reading.go(first, &State::default(), self.budget())?;
        while let Some((start, state)) = reading.open.pop() {
            self.read_run(start, state, &mut reading)?;
        }
        let mut aims = reading.aims;
        for all in [&mut aims.to, &mut aims.by, &mut aims.untold] {
            self.budget().sort(all.len())?;
            sort_by_key(all, self.budget(), |&at| at)?;
            all.dedup();
        }
        let look = search_work(aims.untold.len());
        self.budget().work(aims.by.len() as u64 * look)?;
        aims.by.retain(|at| aims.untold.binary_search(at).is_err());
        Ok(aims)
    }

    /// Reads the instructions from `start` on that go on one to the next, by what `state` knows.
    fn read_run(&mut self, start: Va, mut state: State, reading: &mut Reading) -> Result<(), Stop> {
        let image = self.image();
        let (mut at, mut is_again) = (start, false);
        while reading.within.contains(&at) {
            let budget = self.budget();
            let known = &reading.known[usize::from(state.is_supposed)];
            let search = 2 * search_work(reading.read.len()) + search_work(known.len());
            budget.work(search)?;
            let was_read = !reading.read.insert(at);
            // Where the code of another path begins, this one may have nothing new to tell.
            let is_start = at == start || was_read && !is_again || known.contains_key(&at);
            if is_start && !reading.is_new(at, &mut state, image, budget)? {
                return Ok(());
            }
            is_again = was_read;
            budget.reserve(if was_read { 0 } else { SEEN_ENTRY })?;
            let Some(one) = self.read_one(at)? else {
                return Ok(());
            };
            let budget = self.budget();
            let operand = one.operands().first();
            match operand.map(|operand| operand.kind) {
                Some(OperandKind::NearBranch { target: to, .. })
                | Some(OperandKind::FarBranch { offset: to, .. }) => {
                    let (to, bounds) = (Va(u64::from(to)), state.bounds);
                    if one.flow == FlowControl::ConditionalBranch {
                        state.bound(one.mnemonic, true);
                    }
                    reading.go(to, &state, budget)?;
                    state.bounds = bounds;
                }
                _ => {}
            }
            let by = match one.flow {
                FlowControl::IndirectBranch | FlowControl::IndirectCall => state.value(operand),
                FlowControl::Return => state.give_back(operand),
                _ => None,
            };
            let is_told = match by {
                Some(known) => self.go_by(known, &state, reading)?,
                None => false,
            };
            if is_told {
                self.budget().push(&mut reading.aims.by, at)?;
            } else if one.flow == FlowControl::IndirectBranch {
                self.budget().push(&mut reading.aims.untold, at)?;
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

    /// Adds the addresses that `known` has. Returns whether the code goes nowhere else.
    fn go_by(&mut self, known: Known, state: &State, reading: &mut Reading) -> Result<bool, Stop> {
        let image = self.image();
        let (references, budget) = self.references()?;
        let mut add = |to: Va, budget: &mut Budget| {
            budget.push(&mut reading.aims.to, to)?;
            reading.go(to, state, budget)
        };
        let (base, index) = match known {
            Known::Number(to) => {
                add(Va(u64::from(to)), budget)?;
                return Ok(true);
            }
            Known::Cell(base, index) => (base, index),
        };
        let bounded = |index: &Span| index.more < MOST_CELLS;
        // An index that may be below zero, with no lowest number, has more cells than the ones read.
        let is_told = index.is_none_or(|index| bounded(&index) || !index.has(u32::MAX));
        let natural = || index?.and(Span::new(0, i32::MAX as u32)).filter(bounded);
        let bound = index.filter(bounded).or_else(natural);
        // The last one is no highest number of the ones that a comparison has.
        let ends = |index: Span| ![i32::MAX as u32, u32::MAX].contains(&index.last());
        let is_long = bound.is_none() && index.is_some_and(ends);
        let mut is_whole = bound.is_some();
        let (first, last) = bound.map_or((0, MOST_CELLS - 1), |index| (index.first, index.more));
        let mut in_a_row = bound.is_none();
        for more in 0..=last {
            budget.work(4)?;
            let index = first.wrapping_add(more);
            let cell = Va(u64::from(base.wrapping_add(index.wrapping_mul(4))));
            let to = read_u32_at(image, cell, budget)?.map(|to| Va(u64::from(to)));
            match to {
                Some(to) if references.has(to, cell, budget)? => add(to, budget)?,
                _ if in_a_row && more > 0 => {
                    is_whole = true;
                    break;
                }
                _ => in_a_row = false,
            }
            if bound.is_none() && !in_a_row && more + 1 >= MOST_LOOSE {
                break;
            }
        }
        if is_long || !is_whole {
            reading.aims.cut.get_or_insert(CfgResource::TableEntries);
        }
        Ok(is_told)
    }

    /// Adds to what is left to read the code that the exception frame has which `push` opens, or
    /// the one that a `finally` goes on to by it.
    fn read_frame(
        &mut self,
        push: &Instruction,
        state: &State,
        reading: &mut Reading,
    ) -> Result<(), Stop> {
        // Nothing is known where an exception goes on.
        let image = self.image();
        let start = State {
            is_supposed: state.is_supposed,
            ..State::default()
        };
        let operand = push.operands().first();
        let closes = |at: Va| {
            image
                .va_to_rva(at)
                .is_some_and(|rva| closes_a_frame(image, rva.0))
        };
        if let Some(OperandKind::Immediate { value, .. }) = operand.map(|operand| operand.kind) {
            if closes(push.address) {
                reading.go(Va(u64::from(value)), &start, self.budget())?;
            }
            return Ok(());
        }
        let links = memory_of(operand).is_some_and(|memory| memory.segment == Register::FS);
        let Some(Some(Known::Number(handler))) = state.stack.last().filter(|_| links) else {
            return Ok(());
        };
        let handler = Va(u64::from(*handler));
        let (references, budget) = self.references()?;
        reading.go(handler, &start, budget)?;
        let Some(after) = jump_len(image, handler).map(|len| Va(handler.0 + len)) else {
            return Ok(());
        };
        let pairs = count_pairs(image, references, after, budget)?;
        for pair in 0..pairs {
            let cell = Va(after.0 + 8 + 8 * u64::from(pair));
            if let Some(to) = read_u32_at(image, cell, budget)? {
                reading.go(Va(u64::from(to)), &start, budget)?;
            }
        }
        if pairs == 0 {
            reading.go(after, &start, budget)?;
        }
        Ok(())
    }
}
