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
//! writes there and, where a record that opens at an unknown place may be, of what that keeps.
//! Every rule of an operation is monotone, so the least classes are one, whatever the order of
//! the visits. They are the classes that each constant reaches in a graph with one node per
//! register and block, per position and per union of two values.
//!
//! # Cost
//!
//! Two walks over the operations and the events, one to count the graph and one to build it, and
//! at most two visits of each edge.

use std::ops::RangeInclusive;

use super::events::{Event, EventKind, Events, PUSHED, Solved, Spot};
use super::space::Space;
use crate::cfg::{search_work, sort_work};
use crate::dataflow::domain::{EAX, EBP, ECX, EDI, EDX, ESI, ESP, GPRS, Gpr, Part};
use crate::dataflow::effects::{StackDelta, UNKNOWN_CALL};
use crate::dataflow::solve::{Meter, Program};
use crate::dataflow::state::spend;
use crate::dataflow::transfer::{BinOp, NO_REG, Op, Src, View, thread_variables};
use crate::locate::Exhaustion;
use crate::semantics::notes::Note;

/// What a register or a position holds, in the order of what may be done with it.
#[derive(Clone, Copy, Debug, Default, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum Class {
    /// No address of the frame, or one that comes from an address that already left.
    #[default]
    Foreign,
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
}

impl Class {
    fn map(self, map: Map) -> Class {
        match (map, self) {
            (Map::Used, Class::Leftover) => Class::Own,
            (Map::Left, Class::Own) => Class::Leftover,
            _ => self,
        }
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
    fn class(&self, class: Class) -> Self::Of;
    fn map(&self, value: Self::Of, map: Map) -> Self::Of;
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
        Spot::Through { .. } | Spot::Thread(_) | Spot::OtherSegment | Spot::Unknown => (None, None),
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
        // Every other address in the memory left.
        Spot::Through { .. } | Spot::Unknown => {}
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
    /// The events of the operation, and those of the block from the first of them on.
    pub events: &'a [Event],
    pub rest: &'a [Event],
    pub before: [Of; GPRS],
    /// What the operation reads from the memory.
    pub loaded: Of,
    pub after: [Of; GPRS],
}

/// Goes over the operations of `block` from `regs`, and gives what the registers hold after it.
/// At most what [`Size`] says of the block.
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
    for op in block.first_op..block.first_op + block.ops {
        let count = rest.iter().take_while(|event| event.op == op).count();
        let events = &rest[..count];
        spend(1 + count as u64);
        let (after, loaded) = step(code, shared, op as usize, events, &regs, values);
        see(&Step {
            op,
            events,
            rest,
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
    let used = |values: &V, reg: Gpr| values.map(before[usize::from(reg)], Map::Used);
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
    let value_of = |values: &V, src: Src| match src {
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
                after[usize::from(dst.reg)] = values.join(one, other);
            }
        },
        Op::Shift { dst, count, .. } => {
            let (one, other) = (used(values, dst.reg), value_of(values, count));
            after[usize::from(dst.reg)] = values.join(one, other);
        }
        Op::Unary { dst, .. } => after[usize::from(dst.reg)] = used(values, dst.reg),
        Op::Lea {
            dst, base, index, ..
        } => {
            let mut value = foreign;
            for reg in [base, index].into_iter().filter(|&reg| reg != NO_REG) {
                let part = used(values, reg);
                value = values.join(value, part);
            }
            after[usize::from(dst)] = value;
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

/// Joins of [`step`], and one unit more.
fn step_work(op: &Op) -> u64 {
    match *op {
        // Each of the two loads has at most three registers in its address.
        Op::Generic {
            reads,
            writes,
            partial,
            ..
        } => 9 + u64::from(reads.count_ones()) + 2 * u64::from((writes | partial).count_ones()),
        // Each load is through ESP.
        Op::PopAll { .. } => 17,
        Op::Lea { .. } => 3,
        // The address, the load and the value.
        _ => 6,
    }
}

/// What the reached blocks have.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Size {
    /// Most work of a walk over all of them.
    pub work: u64,
    pub exits: u64,
    /// Moves of ESP.
    pub moves: u64,
    /// Dwords of the reads at a known offset, each as often as it is read.
    reads: usize,
}

fn measure(code: Code<'_>, meter: &mut dyn Meter) -> Result<Size, Exhaustion> {
    let mut size = Size::default();
    let mut lookups = 0;
    for block in code.reached() {
        let events = code.events.of(block);
        let block = &code.program.blocks[block];
        meter.charge(u64::from(block.ops) + events.len() as u64)?;
        spend(u64::from(block.ops) + events.len() as u64);
        size.work += 2 * events.len() as u64;
        size.work += code.program.ops(block).iter().map(step_work).sum::<u64>();
        for event in events {
            match event.kind {
                EventKind::Read { spot, size: bytes }
                | EventKind::Write {
                    spot, size: bytes, ..
                } => {
                    for offset in offsets(spot) {
                        let cells = cells(offset, bytes);
                        let count = (cells.end() - cells.start() + 1) as usize;
                        // Each dword found may be joined.
                        size.work += 2 * count as u64;
                        lookups += 1;
                        if matches!(event.kind, EventKind::Read { .. }) {
                            size.reads += count;
                        }
                    }
                }
                EventKind::Exit { .. } => size.exits += 1,
                EventKind::Stack { .. } => size.moves += 1,
                _ => {}
            }
        }
    }
    size.work += lookups * search_work(size.reads);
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
    pub(crate) fn entry(&self, block: usize) -> &[Class; GPRS] {
        &self.entry[block]
    }

    pub(super) fn shared(&self) -> bool {
        self.shared
    }

    pub(super) fn size(&self) -> Size {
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

    fn class(&self, class: Class) -> Class {
        class
    }

    fn map(&self, value: Class, map: Map) -> Class {
        value.map(map)
    }

    fn join(&mut self, one: Class, other: Class) -> Class {
        spend(1);
        one.max(other)
    }

    fn read(&mut self, cells: RangeInclusive<i32>) -> Class {
        let held = &self.held[listed(&self.cells, &cells)];
        held.iter().copied().max().unwrap_or_default()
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
    /// The first three nodes are the classes themselves.
    const fn class(class: Class) -> Term {
        Term {
            node: class as u32,
            map: Map::Same,
        }
    }
}

const CONSTANTS: [Class; 3] = [Class::Foreign, Class::Leftover, Class::Own];

struct Edge {
    to: u32,
    map: Map,
    /// The next edge of the same node, [`NONE`] after the last one.
    next: u32,
}

const NONE: u32 = u32::MAX;

/// The graph, or only its size while `first` is empty.
struct Graph<'a> {
    cells: &'a [i32],
    blocks: usize,
    nodes: usize,
    count: usize,
    /// The first edge of each node.
    first: Vec<u32>,
    edges: Vec<Edge>,
}

impl<'a> Graph<'a> {
    fn new(blocks: usize, cells: &'a [i32]) -> Self {
        Graph {
            cells,
            blocks,
            nodes: CONSTANTS.len() + blocks * GPRS + cells.len(),
            count: 0,
            first: Vec::new(),
            edges: Vec::new(),
        }
    }

    fn register(block: usize, reg: usize) -> usize {
        CONSTANTS.len() + block * GPRS + reg
    }

    fn cell(&self, at: usize) -> usize {
        CONSTANTS.len() + self.blocks * GPRS + at
    }

    fn edge(&mut self, from: Term, to: usize) {
        spend(1);
        self.count += 1;
        if let Some(first) = self.first.get_mut(from.node as usize) {
            debug_assert!(self.edges.len() < self.edges.capacity());
            self.edges.push(Edge {
                to: to as u32,
                map: from.map,
                next: std::mem::replace(first, self.edges.len() as u32),
            });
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

    fn class(&self, class: Class) -> Term {
        Term::class(class)
    }

    fn map(&self, value: Term, map: Map) -> Term {
        match (CONSTANTS.get(value.node as usize), map) {
            (Some(class), _) => Term::class(class.map(map)),
            (None, Map::Same) => value,
            // The last one alone tells, whatever came before it.
            (None, Map::Used | Map::Left) => Term { map, ..value },
        }
    }

    fn join(&mut self, one: Term, other: Term) -> Term {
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
        if value != Term::class(Class::Foreign) {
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
    let size = measure(code, meter)?;
    meter.charge(size.reads as u64 + sort_work(size.reads))?;
    let held =
        code.events.heap_bytes() + space.heap_bytes() + (size.reads * size_of::<i32>()) as u64;
    meter.hold(held)?;
    let mut read = Vec::with_capacity(size.reads);
    for block in code.reached() {
        for event in code.events.of(block) {
            if let EventKind::Read { spot, size } = event.kind {
                read.extend(offsets(spot).flat_map(|offset| cells(offset, size)));
            }
        }
    }
    read.sort_unstable();
    read.dedup();
    read.shrink_to_fit();
    let edges = code.program.succs.len() * GPRS;
    // One walk counts the graph, and the other builds it.
    meter.charge(2 * (3 * size.work + edges as u64))?;
    let shared = space.shared();
    let mut graph = Graph::new(blocks, &read);
    graph.build(code, shared);
    let (nodes, count) = (graph.nodes, graph.count);
    let bytes = nodes * (size_of::<u32>() + size_of::<Class>() + 2 * size_of::<u32>())
        + count * size_of::<Edge>()
        + blocks * size_of::<[Class; GPRS]>()
        + read.len() * size_of::<Class>();
    meter.hold(held + bytes as u64)?;
    let mut graph = Graph::new(blocks, &read);
    graph.first = vec![NONE; nodes];
    graph.edges = Vec::with_capacity(count);
    graph.build(code, shared);
    debug_assert_eq!((graph.nodes, graph.count), (nodes, count));
    // A node rises at most twice, and each time its edges are visited.
    meter.charge(search_work(read.len()) + (2 * (nodes + count) + read.len()) as u64)?;
    let mut classes = vec![Class::Foreign; nodes];
    let mut raised = Vec::with_capacity(2 * nodes);
    // A record that opens at an unknown place may be wherever the function gave space back.
    let lost = space.lost().map_or(0, |given| {
        read.partition_point(|&cell| {
            spend(1);
            4 * i64::from(cell) < given
        })
    });
    for cell in 0..lost {
        spend(1);
        classes[graph.cell(cell)] = Class::Own;
        raised.push(graph.cell(cell) as u32);
    }
    for (node, class) in CONSTANTS.into_iter().enumerate() {
        classes[node] = class;
        raised.push(node as u32);
    }
    while let Some(node) = raised.pop() {
        spend(1);
        let (class, mut next) = (classes[node as usize], graph.first[node as usize]);
        while let Some(edge) = graph.edges.get(next as usize) {
            spend(1);
            let new = class.map(edge.map);
            let old = &mut classes[edge.to as usize];
            if new > *old {
                *old = new;
                raised.push(edge.to);
            }
            next = edge.next;
        }
    }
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
