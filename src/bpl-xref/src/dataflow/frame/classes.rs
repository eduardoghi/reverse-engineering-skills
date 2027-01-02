//! Which registers and positions may hold an address of the frame that nobody else has.
//!
//! The dataflow says that a value may be an address of the frame for as long as it knows nothing
//! better. This pass follows only where such an address comes from, so it can tell a register
//! that holds one from a register that holds what a callee gave back. An address that already
//! left ([`EventKind::Exit`]) needs no mark in the places that others may have put it, since the
//! exposure counts it ([`super::exposure`]).
//!
//! # What holds
//!
//! After each operation of an execution, a value that was ESP or EBP of this activation, or that
//! was copied or calculated from one, is in a register whose class is not [`Class::Foreign`], or
//! in the saved EBP, in the link or in `fs:[0]` of a record that the flow knows or of the one of a
//! constructor, or it left. A callee derives addresses from its own ESP, which is not that value.
//!
//! # The fixed point
//!
//! A register has one class at the entry of each block. A stack position that the function reads
//! at a known offset has one class for the whole function, the greatest of what the function
//! writes there. What a push at an unknown place or a callee keeps in the stack is in no such
//! position ([`super::space`]). Every rule of an operation is monotone, so the least classes are
//! one, whatever the order of the visits. They are the classes that each constant reaches in a
//! graph with one node per register and block, per position and per union of two values.
//!
//! # Cost
//!
//! Two walks over the operations and the events, one to count the graph and one to build it, and
//! at most five visits of each edge. The first walk pays for each value before it joins it, and
//! what it paid, but for the edges, is the most of any later walk. An edge is paid when it is visited.

use std::ops::RangeInclusive;

use super::events::{Event, EventKind, Events, PUSHED, Solved, Spot};
use super::space::Space;
use crate::cfg::{search_work, sort_work};
use crate::dataflow::domain::{EAX, EBP, ECX, EDI, EDX, ESI, ESP, GPRS, Gpr, Part};
use crate::dataflow::effects::{StackDelta, UNKNOWN_CALL};
use crate::dataflow::shown::Known;
use crate::dataflow::solve::{Meter, Program};
use crate::dataflow::state::spend;
use crate::dataflow::transfer::{BinOp, NO_REG, Op, Src, UnOp, View, thread_variables};
use crate::locate::Exhaustion;
use crate::semantics::notes::Note;
use crate::sorting::sort_held;

/// What a register or a position holds, in the order of what may be done with it.
#[derive(Clone, Copy, Debug, Default, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum Class {
    /// No address of the frame, or one that comes from an address that already left.
    #[default]
    Foreign,
    /// The same, with something done to it that may take it below its block.
    Moved,
    /// The same as [`Class::Moved`], and by some path it is the address of the frame at this offset,
    /// which came back as `dataflow::shown` says. The offset counts what was added since.
    Near(i32),
    /// The same, at more than one offset or at one that the code does not tell.
    Astray,
    /// It may be an address of the frame that the function did not put there for anyone, as what
    /// the end of a record leaves in ECX and EDX. A callee that gets it does not use it.
    Leftover,
    /// It may come from ESP or EBP.
    Own,
}

/// What an operation makes of the class of a value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Map {
    Same,
    /// The function copies the value or calculates with it, which makes a leftover its own.
    Used,
    /// The value stays in a register that a call may change.
    Left,
    /// [`Map::Used`], with this number added.
    Add(i32),
    /// [`Map::Used`], with anything else done to it.
    Move,
}

impl Class {
    fn map(self, map: Map) -> Class {
        match (map, self) {
            (Map::Used | Map::Add(_) | Map::Move, Class::Leftover) => Class::Own,
            (Map::Left, Class::Own) => Class::Leftover,
            (Map::Add(..0) | Map::Move, Class::Foreign) => Class::Moved,
            (Map::Add(more), Class::Near(offset)) => Class::Near(offset.wrapping_add(more)),
            (Map::Move, Class::Near(_)) => Class::Astray,
            _ => self,
        }
    }

    /// The least class over both.
    pub(super) fn join(self, other: Class) -> Class {
        match (self, other) {
            (Class::Near(one), Class::Near(other)) if one != other => Class::Astray,
            _ => self.max(other),
        }
    }

    /// Whether it is no address of the frame but one that already left.
    pub(in crate::dataflow) fn foreign(self) -> bool {
        self < Class::Leftover
    }
}

/// The program with what the pass read of it.
#[derive(Clone, Copy)]
pub(crate) struct Code<'a> {
    pub program: &'a Program,
    pub solved: Solved<'a>,
    /// The note of each operation.
    pub notes: &'a [Note],
    pub events: &'a Events,
    /// The registers with an address of the frame that came back, by the operation.
    pub shown: &'a [Known],
}

impl Code<'_> {
    /// The blocks that some path from the entry reaches.
    pub(super) fn reached(&self) -> impl Iterator<Item = usize> {
        let states = self.solved.states.iter().enumerate();
        states.filter_map(|(block, state)| state.reached().then_some(block))
    }
}

/// The values that [`step`] calculates with, classes or nodes of the graph.
pub(crate) trait Values {
    type Of: Copy;
    /// Whether `units` of work are paid. The walk stops where they are not.
    fn pay(&mut self, units: u64) -> bool;
    fn class(&self, class: Class) -> Self::Of;
    fn map(&mut self, value: Self::Of, map: Map) -> Self::Of;
    fn join(&mut self, one: Self::Of, other: Self::Of) -> Self::Of;
    /// What the function may have written in `cells`.
    fn read(&mut self, cells: RangeInclusive<i32>) -> Self::Of;
    fn write(&mut self, cells: RangeInclusive<i32>, value: Self::Of);
}

/// The dwords of the stack, by their offset divided by four, of `size` bytes at `offset`.
fn cells(offset: i32, size: u8) -> RangeInclusive<i32> {
    let last = i64::from(offset) + i64::from(size) - 1;
    offset.div_euclid(4)..=last.div_euclid(4) as i32
}

/// The offsets of an access that has some.
pub(super) fn offsets(spot: Spot) -> impl Iterator<Item = i32> {
    let (first, second) = match spot {
        Spot::At(offset) => (Some(offset), None),
        Spot::Either(low, high) => (Some(low), Some(high)),
        Spot::Between(..)
        | Spot::Through { .. }
        | Spot::Thread(_)
        | Spot::OtherSegment
        | Spot::Unknown => (None, None),
    };
    first.into_iter().chain(second)
}

/// The class of `size` bytes read at `spot`. `shared` is [`Space::shared`].
fn load<V: Values>(
    values: &mut V,
    regs: &[V::Of; GPRS],
    shared: bool,
    spot: Spot,
    size: u8,
) -> V::Of {
    let mut all = values.class(Class::Foreign);
    match spot {
        Spot::At(_) | Spot::Either(..) => {
            for offset in offsets(spot) {
                let here = values.read(cells(offset, size));
                all = values.join(all, here);
            }
        }
        // The address of the block of the thread is in a register that is not foreign, and so is
        // the one of a record.
        Spot::Through { regs: address, .. } if shared => {
            for reg in (0..GPRS).filter(|&reg| address & 1 << reg != 0) {
                let used = values.map(regs[reg], Map::Used);
                all = values.join(all, used);
            }
        }
        Spot::Unknown if shared => return values.class(Class::Own),
        // Every other address in the memory left. Nothing reads between two offsets.
        Spot::Between(..) | Spot::Through { .. } | Spot::Unknown => {}
        // `gs:` may be the segment of all memory.
        Spot::OtherSegment => return values.class(Class::Own),
        Spot::Thread(at) => {
            if !thread_variables(at, size) {
                return values.class(Class::Own);
            }
        }
    }
    all
}

/// One operation of a walk, with what its registers hold before and after it.
pub(crate) struct Step<'a, Of> {
    pub op: u32,
    pub events: &'a [Event],
    pub before: [Of; GPRS],
    /// What the operation reads from the memory.
    pub loaded: Of,
    #[cfg_attr(not(test), expect(dead_code, reason = "only the tests compare it"))]
    pub after: [Of; GPRS],
}

/// Goes over the operations of `block` from `regs`, and gives what the registers hold after it.
pub(crate) fn walk<V: Values>(
    code: Code<'_>,
    shared: bool,
    block: usize,
    mut regs: [V::Of; GPRS],
    values: &mut V,
    mut see: impl FnMut(&Step<'_, V::Of>),
) -> [V::Of; GPRS] {
    let mut rest = code.events.of(block);
    let block = &code.program.blocks[block];
    let mut shown = code.shown;
    if !shown.is_empty() {
        if !values.pay(search_work(shown.len())) {
            return regs;
        }
        let first = shown.partition_point(|known| {
            spend(1);
            known.op < block.first_op
        });
        shown = &shown[first..];
    }
    for op in block.first_op..block.first_op + block.ops {
        let count = rest.iter().take_while(|event| event.op == op).count();
        let events = &rest[..count];
        if !values.pay(1 + count as u64) {
            break;
        }
        spend(1 + count as u64);
        let (mut after, loaded) = step(code, shared, op as usize, events, &regs, values);
        while let Some((known, others)) = shown.split_first()
            && known.op == op
        {
            after[usize::from(known.reg)] = values.class(Class::Near(known.at));
            shown = others;
        }
        see(&Step {
            op,
            events,
            before: regs,
            loaded,
            after,
        });
        regs = after;
        rest = &rest[count..];
    }
    regs
}

/// What the registers hold after the operation at `at`, and what it read from the memory.
fn step<V: Values>(
    code: Code<'_>,
    shared: bool,
    at: usize,
    events: &[Event],
    before: &[V::Of; GPRS],
    values: &mut V,
) -> ([V::Of; GPRS], V::Of) {
    let (op, note) = (&code.program.ops[at], code.notes[at]);
    let foreign = values.class(Class::Foreign);
    let own = values.class(Class::Own);
    let mut after = *before;
    let used = |values: &mut V, reg: Gpr| values.map(before[usize::from(reg)], Map::Used);
    // A partial write keeps a part of what was there.
    let set = |values: &mut V, after: &mut [V::Of; GPRS], reg: Gpr, whole: bool, value: V::Of| {
        let kept = after[usize::from(reg)];
        after[usize::from(reg)] = if whole {
            value
        } else {
            values.join(kept, value)
        };
    };
    let whole = |view: View| view.part == Part::Full;
    let mut reads = events.iter().filter_map(|event| match event.kind {
        EventKind::Read { spot, size } => Some((spot, size)),
        _ => None,
    });
    let mut loaded = foreign;
    if let Op::PopAll { delta } = *op {
        for (&reg, (spot, size)) in PUSHED.iter().rev().zip(reads) {
            let value = load(values, before, shared, spot, size);
            set(values, &mut after, reg, delta == 4 * GPRS as i32, value);
        }
    } else if let Some((spot, size)) = reads.next() {
        loaded = load(values, before, shared, spot, size);
        for (spot, size) in reads {
            let more = load(values, before, shared, spot, size);
            loaded = values.join(loaded, more);
        }
    }
    let value_of = |values: &mut V, src: Src| match src {
        Src::Reg(view) => used(values, view.reg),
        Src::Load(_) => loaded,
        // The word of a segment register is no address.
        Src::Imm(_) | Src::Unknown => foreign,
    };
    let bit = |regs: u8, reg: Gpr| regs & 1 << reg != 0;
    // What the operation writes in the memory, but for `pushad`.
    let mut stored = foreign;
    match *op {
        Op::Generic {
            incomplete: true, ..
        } => after = [own; GPRS],
        Op::Generic {
            writes,
            partial,
            conditional,
            ..
        } => {
            // A string instruction calculates ESI, EDI and ECX apart from what it copies.
            let apart = if note.string() {
                1 << ESI | 1 << EDI | 1 << ECX
            } else {
                0
            };
            stored = loaded;
            for reg in (0..GPRS as Gpr).filter(|&reg| bit(note.values & !apart, reg)) {
                let value = used(values, reg);
                stored = values.join(stored, value);
            }
            for reg in (0..GPRS as Gpr).filter(|&reg| bit(writes | partial, reg)) {
                let mut value = stored;
                if bit(apart, reg) {
                    value = used(values, reg);
                    // It writes ECX only when it repeats.
                    if bit(writes | partial, ECX) {
                        let count = used(values, ECX);
                        value = values.join(value, count);
                    }
                }
                let whole = !bit(partial | conditional, reg);
                set(values, &mut after, reg, whole, value);
            }
        }
        Op::Move { dst, src } | Op::Extend { dst, src, .. } => {
            let value = value_of(values, src);
            set(values, &mut after, dst.reg, whole(dst), value);
        }
        Op::CondMove { dst, src } => {
            let value = value_of(values, src);
            set(values, &mut after, dst.reg, false, value);
        }
        Op::Binary { op, dst, src } => match op {
            BinOp::Sub | BinOp::Xor if src == Src::Reg(dst) => {
                set(values, &mut after, dst.reg, whole(dst), foreign);
            }
            // `and r, r` and `or r, r` test `r` and keep it.
            BinOp::And | BinOp::Or if src == Src::Reg(dst) => {}
            BinOp::Add | BinOp::Sub | BinOp::And | BinOp::Or | BinOp::Xor => {
                let (one, other) = (used(values, dst.reg), value_of(values, src));
                let both = values.join(one, other);
                let map = match (op, src) {
                    (BinOp::Add, Src::Imm(number)) if whole(dst) => Map::Add(number as i32),
                    (BinOp::Sub, Src::Imm(number)) if whole(dst) => {
                        Map::Add(number.wrapping_neg() as i32)
                    }
                    _ => Map::Move,
                };
                after[usize::from(dst.reg)] = values.map(both, map);
            }
        },
        Op::Shift { dst, count, .. } => {
            let (one, other) = (used(values, dst.reg), value_of(values, count));
            let both = values.join(one, other);
            after[usize::from(dst.reg)] = values.map(both, Map::Move);
        }
        Op::Unary { op, dst } => {
            let map = match op {
                UnOp::Inc if whole(dst) => Map::Add(1),
                UnOp::Dec if whole(dst) => Map::Add(-1),
                _ => Map::Move,
            };
            let value = used(values, dst.reg);
            after[usize::from(dst.reg)] = values.map(value, map);
        }
        Op::Lea {
            dst,
            base,
            index,
            disp,
            ..
        } => {
            let mut value = foreign;
            for reg in [base, index].into_iter().filter(|&reg| reg != NO_REG) {
                let part = used(values, reg);
                value = values.join(value, part);
            }
            let map = if index == NO_REG {
                Map::Add(disp as i32)
            } else {
                Map::Move
            };
            after[usize::from(dst)] = values.map(value, map);
        }
        Op::SetCond { .. } | Op::Ret { .. } => {}
        Op::Xchg { a, b } => {
            let (one, other) = (used(values, a.reg), used(values, b.reg));
            set(values, &mut after, a.reg, whole(a), other);
            set(values, &mut after, b.reg, whole(b), one);
        }
        Op::XchgMem { reg, .. } => {
            stored = used(values, reg.reg);
            set(values, &mut after, reg.reg, whole(reg), loaded);
        }
        Op::Cdq => after[usize::from(EDX)] = used(values, EAX),
        Op::Store { src, .. } | Op::Push { src: Some(src), .. } => stored = value_of(values, src),
        Op::Push { src: None, .. } | Op::PushAll { .. } | Op::PopAll { .. } => {}
        Op::Pop { dst, .. } => {
            stored = loaded;
            if let Some(dst) = dst {
                set(values, &mut after, dst.reg, whole(dst), loaded);
            }
        }
        Op::Leave => after[usize::from(EBP)] = loaded,
        Op::Call { summary } => {
            let summaries = code.solved.summaries;
            let summary = summaries.get(summary as usize).unwrap_or(&UNKNOWN_CALL);
            let destroyed = (summary.clobbers.0 | summary.result.0) as u8;
            let kept = |reg| {
                let mut preserved = summary.preserved.iter();
                !bit(destroyed, reg) && preserved.any(|&(preserved, _)| preserved == reg)
            };
            // What is in EAX is the result. The callee may leave the others as they were, and one
            // that the callee does not get did not leave.
            if !kept(EAX) {
                after[usize::from(EAX)] = foreign;
            }
            for reg in [ECX, EDX].into_iter().filter(|&reg| !kept(reg)) {
                after[usize::from(reg)] = values.map(before[usize::from(reg)], Map::Left);
            }
            // The record that it links keeps the EBP of the function.
            if summary.stack == StackDelta::LinksFrame {
                stored = own;
            }
        }
    }
    let mut pushed = PUSHED.iter();
    for event in events {
        match event.kind {
            EventKind::Write { spot, size, .. } => {
                if let (Op::PushAll { .. }, Some(&reg)) = (op, pushed.next()) {
                    stored = used(values, reg);
                }
                for offset in offsets(spot) {
                    values.write(cells(offset, size), stored);
                }
            }
            // EDX has the link to the record before, and ECX the EBP that this one kept.
            EventKind::Close { .. } => {
                for reg in [ECX, EDX] {
                    after[usize::from(reg)] = values.class(Class::Leftover);
                }
            }
            _ => {}
        }
    }
    after[usize::from(ESP)] = own;
    (after, loaded)
}

/// What the reached blocks have.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Size {
    /// The work of a walk over all of them that builds the graph, but for its edges. No other
    /// walk does more.
    pub work: u64,
    /// The exits, and what closes a record.
    pub exits: u64,
    /// Dwords of the reads at a known offset, each as often as it is read.
    reads: usize,
}

fn measure(code: Code<'_>, meter: &mut dyn Meter) -> Result<Size, Exhaustion> {
    let mut size = Size::default();
    for block in code.reached() {
        let events = code.events.of(block);
        let block = &code.program.blocks[block];
        meter.charge(u64::from(block.ops) + 2 * events.len() as u64)?;
        spend(u64::from(block.ops) + 2 * events.len() as u64);
        for event in events {
            match event.kind {
                EventKind::Read { spot, size: bytes } => {
                    let all = offsets(spot).map(|offset| cells(offset, bytes));
                    size.reads += all
                        .map(|cells| (cells.end() - cells.start() + 1) as usize)
                        .sum::<usize>();
                }
                EventKind::Exit { .. } | EventKind::Close { .. } => size.exits += 1,
                _ => {}
            }
        }
    }
    Ok(size)
}

/// The classes of a program, where the functions of the pass start.
#[derive(Debug, Default)]
pub(crate) struct Classes {
    /// Of each register at the entry of each block.
    entry: Vec<[Class; GPRS]>,
    /// The dwords of the stack that the function reads, sorted, and their classes.
    cells: Vec<i32>,
    held: Vec<Class>,
    /// [`Space::shared`].
    shared: bool,
    size: Size,
}

impl Classes {
    #[cfg(test)]
    pub(crate) fn entry(&self, block: usize) -> &[Class; GPRS] {
        &self.entry[block]
    }

    pub(super) fn shared(&self) -> bool {
        self.shared
    }

    pub(crate) fn size(&self) -> Size {
        self.size
    }

    pub(crate) fn heap_bytes(&self) -> u64 {
        (self.entry.capacity() * size_of::<[Class; GPRS]>()
            + self.cells.capacity() * size_of::<i32>()
            + self.held.capacity() * size_of::<Class>()) as u64
    }

    /// Goes over the operations of `block` with the classes of its registers.
    pub(super) fn walk(
        &self,
        code: Code<'_>,
        block: usize,
        see: impl FnMut(&Step<'_, Class>),
    ) -> [Class; GPRS] {
        walk(
            code,
            self.shared,
            block,
            self.entry[block],
            &mut { self },
            see,
        )
    }
}

/// Most work of [`listed`].
fn listed_work(sorted: &[i32], cells: &RangeInclusive<i32>) -> u64 {
    search_work(sorted.len()) + (cells.end() - cells.start() + 1) as u64
}

/// The part of `sorted` in `cells`.
fn listed(sorted: &[i32], cells: &RangeInclusive<i32>) -> std::ops::Range<usize> {
    let start = sorted.partition_point(|cell| {
        spend(1);
        cell < cells.start()
    });
    let count = sorted[start..]
        .iter()
        .take_while(|&cell| cell <= cells.end())
        .count();
    spend(count as u64);
    start..start + count
}

impl Values for &Classes {
    type Of = Class;

    // Who walks paid for [`Size::work`].
    fn pay(&mut self, _units: u64) -> bool {
        true
    }

    fn class(&self, class: Class) -> Class {
        class
    }

    fn map(&mut self, value: Class, map: Map) -> Class {
        value.map(map)
    }

    fn join(&mut self, one: Class, other: Class) -> Class {
        spend(1);
        one.join(other)
    }

    fn read(&mut self, cells: RangeInclusive<i32>) -> Class {
        let held = &self.held[listed(&self.cells, &cells)];
        held.iter().fold(Class::Foreign, |all, &one| all.join(one))
    }

    fn write(&mut self, _cells: RangeInclusive<i32>, _value: Class) {}
}

/// A value of the graph, a node and what was done to it since.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Term {
    node: u32,
    map: Map,
}

impl Term {
    /// The first nodes are the classes themselves, but for [`Class::Near`], which is the node of
    /// [`Class::Near`] at 0 with its offset added.
    const fn class(class: Class) -> Term {
        let (node, map) = match class {
            Class::Foreign => (0, Map::Same),
            Class::Near(offset) => (NEAR, Map::Add(offset)),
            Class::Moved => (1, Map::Same),
            Class::Astray => (3, Map::Same),
            Class::Leftover => (4, Map::Same),
            Class::Own => (5, Map::Same),
        };
        Term { node, map }
    }
}

const NEAR: u32 = 2;
const CONSTANTS: [Class; 6] = [
    Class::Foreign,
    Class::Moved,
    Class::Near(0),
    Class::Astray,
    Class::Leftover,
    Class::Own,
];

struct Edge {
    to: u32,
    map: Map,
    /// The next edge of the same node, [`NONE`] after the last one.
    next: u32,
}

const NONE: u32 = u32::MAX;

/// How often a class may rise.
const RISES: usize = CONSTANTS.len() - 1;

/// The graph, or only its size while `first` is empty.
struct Graph<'a> {
    meter: &'a mut dyn Meter,
    /// The work of the walk, paid to `meter` until `stopped`, or before it when the graph has
    /// room for its edges.
    work: u64,
    stopped: Option<Exhaustion>,
    cells: &'a [i32],
    blocks: usize,
    nodes: usize,
    count: usize,
    /// The first edge of each node.
    first: Vec<u32>,
    edges: Vec<Edge>,
    /// The class of each node, and those whose edges are still to be visited since it rose.
    classes: Vec<Class>,
    raised: Vec<u32>,
}

impl<'a> Graph<'a> {
    fn new(blocks: usize, cells: &'a [i32], meter: &'a mut dyn Meter) -> Self {
        Graph {
            meter,
            work: 0,
            stopped: None,
            cells,
            blocks,
            nodes: CONSTANTS.len() + blocks * GPRS + cells.len(),
            count: 0,
            first: Vec::new(),
            edges: Vec::new(),
            classes: Vec::new(),
            raised: Vec::new(),
        }
    }

    fn raise(&mut self, node: u32, class: Class) {
        let old = &mut self.classes[node as usize];
        let new = old.join(class);
        if new != *old {
            *old = new;
            self.raised.push(node);
        }
    }

    fn register(block: usize, reg: usize) -> usize {
        CONSTANTS.len() + block * GPRS + reg
    }

    fn cell(&self, at: usize) -> usize {
        CONSTANTS.len() + self.blocks * GPRS + at
    }

    fn edge(&mut self, from: Term, to: usize) {
        if !self.pay(1) {
            return;
        }
        spend(1);
        self.count += 1;
        if let Some(first) = self.first.get_mut(from.node as usize) {
            debug_assert!(self.edges.len() < self.edges.capacity());
            self.edges.push(Edge {
                to: to as u32,
                map: from.map,
                next: std::mem::replace(first, self.edges.len() as u32),
            });
            // A node that never rises gives this.
            self.raise(to as u32, Class::Foreign.map(from.map));
        }
    }

    /// The edges of every reached block.
    fn build(&mut self, code: Code<'_>, shared: bool) {
        for block in code.reached() {
            let entry = std::array::from_fn(|reg| Term {
                node: Self::register(block, reg) as u32,
                map: Map::Same,
            });
            let mut entry: [Term; GPRS] = entry;
            entry[usize::from(ESP)] = Term::class(Class::Own);
            let exit = walk(code, shared, block, entry, self, |_| {});
            for succ in code.program.succs(&code.program.blocks[block]) {
                for (reg, &value) in exit.iter().enumerate() {
                    let value = if succ.exceptional {
                        Term::class(HANDLER[reg])
                    } else {
                        value
                    };
                    self.edge(value, Self::register(succ.target as usize, reg));
                }
            }
        }
    }
}

/// The classes when a handler starts. The RTL leaves addresses of its records in any register,
/// and EBP is that of the function.
const HANDLER: [Class; GPRS] = {
    let mut classes = [Class::Leftover; GPRS];
    classes[ESP as usize] = Class::Own;
    classes[EBP as usize] = Class::Own;
    classes
};

impl Values for Graph<'_> {
    type Of = Term;

    fn pay(&mut self, units: u64) -> bool {
        if self.first.is_empty() && self.stopped.is_none() {
            self.stopped = self.meter.charge(units).err();
        }
        self.work += units;
        self.stopped.is_none()
    }

    fn class(&self, class: Class) -> Term {
        Term::class(class)
    }

    fn map(&mut self, value: Term, map: Map) -> Term {
        if let Some(class) = CONSTANTS.get(value.node as usize) {
            return Term::class(class.map(value.map).map(map));
        }
        let map = match (value.map, map) {
            (_, Map::Same) => value.map,
            (Map::Add(_) | Map::Move, Map::Used) | (Map::Move, Map::Add(_)) => value.map,
            (Map::Add(one), Map::Add(other)) => Map::Add(one.wrapping_add(other)),
            // What the call leaves and what was added before it are apart.
            (Map::Add(_) | Map::Move, Map::Left) => {
                if !self.pay(1) {
                    return value;
                }
                spend(1);
                let node = self.nodes;
                self.nodes += 1;
                self.edge(value, node);
                return Term {
                    node: node as u32,
                    map,
                };
            }
            // Otherwise the last one alone tells, whatever came before it.
            _ => map,
        };
        Term { map, ..value }
    }

    fn join(&mut self, one: Term, other: Term) -> Term {
        if !self.pay(1) {
            return one;
        }
        spend(1);
        let (none, all) = (Term::class(Class::Foreign), Term::class(Class::Own));
        if one == other || other == none || one == all {
            return one;
        }
        if one == none || other == all {
            return other;
        }
        let node = self.nodes;
        self.nodes += 1;
        self.edge(one, node);
        self.edge(other, node);
        Term {
            node: node as u32,
            map: Map::Same,
        }
    }

    fn read(&mut self, cells: RangeInclusive<i32>) -> Term {
        let mut all = Term::class(Class::Foreign);
        if !self.pay(listed_work(self.cells, &cells)) {
            return all;
        }
        for at in listed(self.cells, &cells) {
            let cell = Term {
                node: self.cell(at) as u32,
                map: Map::Same,
            };
            all = self.join(all, cell);
        }
        all
    }

    fn write(&mut self, cells: RangeInclusive<i32>, value: Term) {
        if value != Term::class(Class::Foreign) && self.pay(listed_work(self.cells, &cells)) {
            for at in listed(self.cells, &cells) {
                self.edge(value, self.cell(at));
            }
        }
    }
}

/// The least classes of `code`. Its work and its bytes, with those of the events and `space`, are
/// charged to `meter` before they are used.
pub(crate) fn classes(
    code: Code<'_>,
    space: &Space,
    meter: &mut dyn Meter,
) -> Result<Classes, Exhaustion> {
    let blocks = code.program.blocks.len();
    let mut size = measure(code, meter)?;
    meter.charge(size.reads as u64 + sort_work(size.reads))?;
    let held = code.events.heap_bytes()
        + space.heap_bytes()
        + ((size.reads + size.reads / 2) * size_of::<i32>()) as u64;
    meter.hold(held)?;
    let mut read = Vec::with_capacity(size.reads);
    for block in code.reached() {
        for event in code.events.of(block) {
            if let EventKind::Read { spot, size } = event.kind {
                read.extend(offsets(spot).flat_map(|offset| cells(offset, size)));
            }
        }
    }
    sort_held(&mut read);
    read.dedup();
    // The list and its copy.
    meter.hold(held + (read.len() * size_of::<i32>()) as u64)?;
    read.shrink_to_fit();
    let shared = space.shared();
    // One walk counts the graph, and the other builds it.
    let mut graph = Graph::new(blocks, &read, &mut *meter);
    graph.build(code, shared);
    if let Some(exhaustion) = graph.stopped {
        return Err(exhaustion);
    }
    let (nodes, count, work) = (graph.nodes, graph.count, graph.work);
    size.work = work - count as u64;
    meter.charge(work)?;
    let bytes = nodes * (size_of::<u32>() + size_of::<Class>() + RISES * size_of::<u32>())
        + count * size_of::<Edge>()
        + blocks * size_of::<[Class; GPRS]>()
        + read.len() * size_of::<Class>();
    meter.hold(held + bytes as u64)?;
    let mut graph = Graph::new(blocks, &read, &mut *meter);
    graph.first = vec![NONE; nodes];
    graph.edges = Vec::with_capacity(count);
    // A node rises at most five times, and each time its edges are visited.
    graph.classes = vec![Class::Foreign; nodes];
    graph.raised = Vec::with_capacity(RISES * nodes);
    for (node, class) in (0..).zip(CONSTANTS) {
        graph.raise(node, class);
    }
    graph.build(code, shared);
    debug_assert_eq!((graph.nodes, graph.count), (nodes, count));
    debug_assert_eq!(graph.work, work);
    while let Some(node) = graph.raised.pop() {
        graph.meter.charge(1)?;
        spend(1);
        let (class, mut next) = (graph.classes[node as usize], graph.first[node as usize]);
        while let Some(&Edge {
            to,
            map,
            next: after,
        }) = graph.edges.get(next as usize)
        {
            graph.meter.charge(1)?;
            spend(1);
            graph.raise(to, class.map(map));
            next = after;
        }
    }
    let classes = &graph.classes;
    let entry = |block| {
        let mut entry: [Class; GPRS] =
            std::array::from_fn(|reg| classes[Graph::register(block, reg)]);
        entry[usize::from(ESP)] = Class::Own;
        entry
    };
    Ok(Classes {
        entry: (0..blocks).map(entry).collect(),
        held: classes[graph.cell(0)..graph.cell(read.len())].to_vec(),
        cells: read,
        shared,
        size,
    })
}
