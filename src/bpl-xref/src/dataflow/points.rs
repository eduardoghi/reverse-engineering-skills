//! Registers before and after given instructions of an analysed flow.
//!
//! The value queries ask for a few addresses of a flow at a time. Their
//! states come from the entry state of the block that holds each address,
//! replayed over the operations of the block up to it. Right after the
//! analysis the operations are those of the program it decoded
//! ([`replay`]), so the addresses cost no decoding. With a solution kept from
//! an earlier analysis, only the blocks that hold an address are decoded
//! again ([`Solution::states_at`]).
//!
//! The addresses are sorted and the instructions of a flow come in address
//! order, since its blocks are sorted and do not overlap. Locating them is
//! one merge, charged one unit per instruction and per address. Each
//! replayed operation is a transfer step, charged before it runs to the
//! dataflow work of the session.
//!
//! A query of a stack position reads it at its point during the replay
//! ([`Wanted`]), since the states of the points keep only the registers.
//! Each read pays first for its searches of the keys and of the positions
//! the state lists ([`read_work`]).

use super::domain::{Arena, EBP, ESP, GPRS, Gpr, Kind, SET_ATOMS, Sets, Value};
use super::hypotheses::HypothesisSet;
use super::solve::{self, Program, STEP_WORK};
use super::state::{Keys, State, search_work, spend};
use super::transfer::{self, Cx, Op};
use super::{Solution, site_of, summary_index};
use crate::cfg::{CfgBudget, CfgError, Flow, RedecodeKind, Visit, WorkKind};
use crate::locate::Exhaustion;
use crate::x86::{FlowControl, Instruction};
use crate::{PeView, Va};

/// Work of placing one instruction or one address in the merge.
pub(crate) const LOCATE_WORK: u64 = 1;

/// Where a queried address lies in a flow.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Located {
    /// An instruction starts there, the `op`-th of the block at `block` of
    /// `Flow::blocks`.
    Start {
        block: u32,
        op: u32,
        control: FlowControl,
    },
    /// The address lies inside an instruction of the flow.
    Inside,
    /// No instruction of the flow covers the address.
    Absent,
}

/// A stack position that a query reads, by its offset from the entry stack
/// pointer or from EBP.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Position {
    Stack(i32),
    Frame(i32),
}

/// A position read at a located address, before its instruction or after
/// it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Wanted {
    pub(crate) after: bool,
    pub(crate) position: Position,
}

/// What a read of a position found.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Read {
    /// Not read, since no execution reaches the point or no instruction
    /// starts at its address.
    Absent,
    /// EBP holds no known address of the frame at the point.
    NoFrame,
    /// The value of the position, with the atoms of its set.
    Slot {
        value: Value,
        atoms: [Value; SET_ATOMS],
    },
}

/// Work of one [`read`] of a state that lists `listed` positions among
/// `keys` keys. One unit for the frame pointer and the copy, a search of the
/// keys and one of the listed positions, whose window [`State::slot`]
/// searches is never longer than the list. That unit pays for no comparison,
/// so the count of the comparisons in the tests cannot require it.
pub(crate) fn read_work(keys: usize, listed: usize) -> u64 {
    1 + search_work(keys) + search_work(listed)
}

/// The atoms of `value` when it holds a set, `Bot` after the last one.
pub(crate) fn atoms_of(value: Value, sets: &Sets) -> [Value; SET_ATOMS] {
    let mut atoms = [Value::BOT; SET_ATOMS];
    if let Kind::Set(id) = value.kind() {
        for (slot, &atom) in atoms.iter_mut().zip(sets.atoms(id)) {
            *slot = atom;
        }
    }
    atoms
}

/// The value of `position` in `state`, as a load of a dword there would
/// give it, without the hypotheses of an address, paid first. A frame
/// position needs EBP to be `Entry(ESP, c)`, and then is the stack position
/// at `c` plus its offset. A position that is not a key of the flow holds
/// any value.
pub(crate) fn read<E>(
    state: &State,
    position: Position,
    keys: &Keys,
    sets: &Sets,
    pay: &mut impl FnMut(u64) -> Result<(), E>,
) -> Result<Read, E> {
    if !state.reached() {
        return Ok(Read::Absent);
    }
    pay(read_work(keys.len(), state.listed()))?;
    let offset = match position {
        Position::Stack(offset) => offset,
        Position::Frame(offset) => match state.reg(EBP).kind() {
            Kind::Entry { reg: ESP, delta } => delta.wrapping_add(offset),
            _ => return Ok(Read::NoFrame),
        },
    };
    let index = keys.partition_point(|&key| {
        spend(1);
        key < offset
    });
    let value = match keys.get(index) {
        Some(&key) if key == offset => state.slot(index, keys),
        _ => Value::top_f(HypothesisSet::EMPTY),
    };
    Ok(Read::Slot {
        value,
        atoms: atoms_of(value, sets),
    })
}

/// The registers of a state and its reach mark, what a query of a
/// register reads, with the atoms of each register that holds a set.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Registers {
    regs: [Value; GPRS],
    atoms: [[Value; SET_ATOMS]; GPRS],
    needs_return: bool,
}

impl Registers {
    pub(crate) fn of(state: &State, sets: &Sets) -> Self {
        let atoms = std::array::from_fn(|reg| atoms_of(state.regs[reg], sets));
        Self {
            regs: state.regs,
            atoms,
            needs_return: state.needs_return,
        }
    }

    /// The atoms of a register that holds a set, empty otherwise.
    pub(crate) fn atoms(&self, reg: Gpr) -> &[Value] {
        let atoms = &self.atoms[usize::from(reg)];
        let len = atoms.iter().take_while(|atom| !atom.is_bot()).count();
        &atoms[..len]
    }

    pub(crate) fn reached(&self) -> bool {
        !self.regs[0].is_bot()
    }

    pub(crate) fn reg(&self, reg: Gpr) -> Value {
        self.regs[usize::from(reg)]
    }

    pub(crate) fn reach_hypotheses(&self) -> HypothesisSet {
        State {
            needs_return: self.needs_return,
            ..State::entry()
        }
        .reach_hypotheses()
    }
}

/// The registers before and after the instruction at a located address.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct PointStates {
    pub before: Registers,
    pub after: Registers,
    pub control: FlowControl,
}

/// The addresses of one query of a flow with their places and states, and
/// indexes for the replay, all as long as the addresses. The positions read
/// at the address at `vas[i]` are `wanted[first[i]..first[i + 1]]`, those
/// before it first, and `reads` holds what each found.
#[derive(Default)]
pub(crate) struct Buffers {
    pub(crate) vas: Vec<Va>,
    pub(crate) located: Vec<Located>,
    pub(crate) states: Vec<Option<PointStates>>,
    pub(crate) scratch: Vec<usize>,
    pub(crate) wanted: Vec<Wanted>,
    pub(crate) first: Vec<u32>,
    pub(crate) reads: Vec<Read>,
}

/// The positions to read at the addresses, and where the reads go.
pub(crate) struct Reads<'b> {
    pub(crate) wanted: &'b [Wanted],
    pub(crate) first: &'b [u32],
    pub(crate) reads: &'b mut [Read],
}

impl Reads<'_> {
    /// Reads the positions wanted at the address at `index`, on the side
    /// `after`, from `state`.
    fn at(
        &mut self,
        index: usize,
        after: bool,
        state: &State,
        cx: &mut Cx<'_>,
    ) -> Result<(), Exhaustion> {
        let (Some(&start), Some(&end)) = (self.first.get(index), self.first.get(index + 1)) else {
            return Ok(());
        };
        let sets = cx.arena.sets();
        for at in start as usize..end as usize {
            let wanted = self.wanted[at];
            if wanted.after == after {
                self.reads[at] = read(state, wanted.position, cx.keys, sets, &mut cx.pay)?;
            }
        }
        Ok(())
    }
}

/// Places sorted addresses among the instructions of a flow, given in
/// address order with the index of their block.
pub(crate) struct Finder<'v> {
    vas: &'v [Va],
    located: &'v mut [Located],
    next: usize,
    block: usize,
    op: u32,
    /// Instructions seen, which the merge charges with the addresses.
    pub(crate) instructions: u64,
}

impl<'v> Finder<'v> {
    /// `vas` sorted and distinct, `located` as long, every entry `Absent`.
    pub(crate) fn new(vas: &'v [Va], located: &'v mut [Located]) -> Self {
        debug_assert_eq!(vas.len(), located.len());
        Self {
            vas,
            located,
            next: 0,
            block: usize::MAX,
            op: 0,
            instructions: 0,
        }
    }

    pub(crate) fn located(&self) -> &[Located] {
        self.located
    }

    pub(crate) fn instruction(&mut self, block: usize, instruction: &Instruction) {
        if block != self.block {
            self.block = block;
            self.op = 0;
        }
        self.instructions += 1;
        let start = instruction.address;
        let end = Va(start.0 + u64::from(instruction.len));
        while let Some(&va) = self.vas.get(self.next) {
            if va >= end {
                break;
            }
            if va == start {
                self.located[self.next] = Located::Start {
                    block: block as u32,
                    op: self.op,
                    control: instruction.flow,
                };
            } else if va > start {
                self.located[self.next] = Located::Inside;
            }
            self.next += 1;
        }
        self.op += 1;
    }
}

/// The work of locating `vas` among `instructions` instructions.
pub(crate) fn locate_work(instructions: u64, vas: usize) -> u64 {
    LOCATE_WORK.saturating_mul(instructions.saturating_add(vas as u64))
}

/// The states at the located addresses of one block, from its entry state
/// over `ops`, into `out` at the positions of `located`, with the positions
/// that `reads` wants there. Every operation up to the last located one is
/// charged first, nothing when the block is not reached, and every read
/// before it runs.
#[allow(clippy::too_many_arguments)]
fn replay_block(
    budget: &mut CfgBudget<'_>,
    entry: &State,
    ops: &[Op],
    sites: &[u32],
    solution: &Solution,
    located: &[Located],
    at: &[usize],
    out: &mut [Option<PointStates>],
    reads: &mut Reads<'_>,
) -> Result<(), Exhaustion> {
    let last = at
        .iter()
        .filter_map(|&index| match located[index] {
            Located::Start { op, .. } => Some(op),
            _ => None,
        })
        .max();
    let Some(last) = last else {
        return Ok(());
    };
    if entry.reached() {
        budget
            .charge_work(u64::from(last + 1) * STEP_WORK, WorkKind::Dataflow)
            .map_err(|stop| Exhaustion::Cfg(stop.resource()))?;
    }
    let mut pay = |units| solve::charge_replay(budget, units);
    let mut cx = Cx {
        summaries: &solution.summaries,
        writes: &solution.writes,
        changed: 0,
        keys: &solution.keys,
        changes: &solution.changes,
        arena: Arena::Reading(&solution.sets),
        pay: &mut pay,
        ranks: None,
    };
    let mut state = transfer::start(entry, &mut cx)?;
    let mut cursor = 0usize;
    for (position, (op, site)) in ops.iter().zip(sites).enumerate().take(last as usize + 1) {
        // The located address of this operation, if any. The addresses of
        // a block come in the order of its operations.
        while at.get(cursor).is_some_and(|&index| {
            !matches!(located[index], Located::Start { op, .. } if op as usize >= position)
        }) {
            cursor += 1;
        }
        let here = at.get(cursor).copied().filter(
            |&index| matches!(located[index], Located::Start { op, .. } if op as usize == position),
        );
        let before = Registers::of(&state, &solution.sets);
        if let Some(index) = here {
            reads.at(index, false, &state, &mut cx)?;
        }
        if state.reached() {
            transfer::apply(&mut state, op, *site, &mut cx)?;
        }
        if let Some(index) = here {
            reads.at(index, true, &state, &mut cx)?;
            let Located::Start { control, .. } = located[index] else {
                unreachable!("a located address starts an instruction")
            };
            out[index] = Some(PointStates {
                before,
                after: Registers::of(&state, &solution.sets),
                control,
            });
            cursor += 1;
        }
    }
    Ok(())
}

/// Groups the indexes of `located` by block, in order. `visit` gets the
/// block and the indexes of its addresses.
fn by_block(
    located: &[Located],
    mut visit: impl FnMut(u32, &[usize]) -> Result<(), Exhaustion>,
    scratch: &mut Vec<usize>,
) -> Result<(), Exhaustion> {
    let mut current: Option<u32> = None;
    scratch.clear();
    for (index, place) in located.iter().enumerate() {
        let Located::Start { block, .. } = *place else {
            continue;
        };
        if current != Some(block) {
            if let Some(previous) = current {
                visit(previous, scratch)?;
            }
            scratch.clear();
            current = Some(block);
        }
        scratch.push(index);
    }
    if let Some(previous) = current {
        visit(previous, scratch)?;
    }
    Ok(())
}

/// The states at the located addresses, replayed over the program that the
/// analysis of `solution` decoded. `scratch` holds as many indexes as
/// `located`.
pub(crate) fn replay(
    budget: &mut CfgBudget<'_>,
    program: &Program,
    solution: &Solution,
    located: &[Located],
    out: &mut [Option<PointStates>],
    scratch: &mut Vec<usize>,
    reads: &mut Reads<'_>,
) -> Result<(), Exhaustion> {
    by_block(
        located,
        |block, at| {
            let index = block as usize;
            let block = &program.blocks[index];
            replay_block(
                budget,
                &solution.states[index],
                program.ops(block),
                program.sites(block),
                solution,
                located,
                at,
                out,
                reads,
            )
        },
        scratch,
    )
}

impl Solution {
    /// Locates the sorted distinct addresses of `points` in `flow` and
    /// computes the states at those that start an instruction, decoding
    /// again only the blocks that hold one of them. The decoding is charged
    /// as a semantic re-decode, the merge as query work and the steps as
    /// dataflow work, each before it runs.
    pub(crate) fn states_at(
        &self,
        budget: &mut CfgBudget<'_>,
        image: &PeView<'_>,
        flow: &Flow,
        points: &mut Buffers,
    ) -> Result<Result<(), Exhaustion>, CfgError> {
        let Buffers {
            vas,
            located,
            states: out,
            scratch,
            wanted,
            first,
            reads,
        } = points;
        let mut reads = Reads {
            wanted: wanted.as_slice(),
            first: first.as_slice(),
            reads: reads.as_mut_slice(),
        };
        let vas: &[Va] = vas;
        if flow.key != self.key || flow.blocks.len() != self.states.len() {
            return Err(CfgError::Internal("a solution of another flow"));
        }
        let base = image.image_base().0;
        let starts = flow.block_starts();
        // The block that holds `va`, if any.
        let block_of = |va: Va| -> Option<usize> {
            let rva = u32::try_from(va.0.checked_sub(base)?).ok()?;
            let at = starts
                .partition_point(|&start| start <= rva)
                .checked_sub(1)?;
            let block = &flow.blocks[at];
            (rva < block.start_rva + u32::from(block.len)).then_some(at)
        };
        // The addresses are sorted, so the blocks that hold them come in
        // order and each block once.
        let mut instructions = 0u64;
        let mut largest = 0u64;
        let mut previous = None;
        for &va in vas {
            let Some(at) = block_of(va) else { continue };
            if previous != Some(at) {
                previous = Some(at);
                let count = u64::from(flow.blocks[at].instruction_count);
                instructions += count;
                largest = largest.max(count);
            }
        }
        let quota = |stop: crate::cfg::CfgStop| Exhaustion::Cfg(stop.resource());
        // One search to find each block and one more to place each address.
        let search = 2 * crate::cfg::search_work(flow.blocks.len()) * vas.len() as u64;
        if let Err(stop) = budget.charge_work(
            search + locate_work(instructions, vas.len()),
            WorkKind::Query,
        ) {
            return Ok(Err(quota(stop)));
        }
        let bytes = largest * (size_of::<Op>() + size_of::<u32>()) as u64
            + (self.keys.len() * size_of::<(u8, Value)>()) as u64;
        if let Err(stop) = budget.reserve_temp(bytes) {
            return Ok(Err(quota(stop)));
        }
        let mut ops: Vec<Op> = Vec::with_capacity(largest as usize);
        let mut sites: Vec<u32> = Vec::with_capacity(largest as usize);
        let mut finder = Finder::new(vas, located);
        let mut result = Ok(Ok(()));
        let mut first = 0usize;
        while first < vas.len() {
            let Some(at) = block_of(vas[first]) else {
                first += 1;
                continue;
            };
            let block = flow.blocks[at];
            let end = Va(base + u64::from(block.start_rva) + u64::from(block.len));
            let last = first + vas[first..].partition_point(|&va| va < end);
            ops.clear();
            sites.clear();
            let walk =
                budget.visit_block(image, flow, &block, RedecodeKind::Semantic, |instruction| {
                    finder.instruction(at, instruction);
                    ops.push(transfer::lower(instruction, || {
                        summary_index(flow, base, instruction.address)
                    }));
                    sites.push(site_of(base, instruction.address));
                    Visit::Continue
                });
            match walk {
                Ok(_) => {}
                Err(CfgError::Exhausted(resource)) => {
                    result = Ok(Err(Exhaustion::Cfg(resource)));
                    break;
                }
                Err(error) => {
                    result = Err(error);
                    break;
                }
            }
            scratch.clear();
            scratch.extend(
                (first..last)
                    .filter(|&index| matches!(finder.located[index], Located::Start { .. })),
            );
            if let Err(exhaustion) = replay_block(
                budget,
                &self.states[at],
                &ops,
                &sites,
                self,
                finder.located,
                scratch,
                out,
                &mut reads,
            ) {
                result = Ok(Err(exhaustion));
                break;
            }
            first = last;
        }
        drop((ops, sites));
        budget.release_temp(bytes, crate::cfg::FaultSite::DataflowTemp);
        result
    }
}
