//! The list of the definitions that the answers of a function lead to.
//!
//! It starts at the definitions of the answers and goes on through what their instructions
//! read. A block is read again once, when the first of its definitions is needed, and what each
//! of its loads and calls reads is kept, so a chain of any length reads no block twice and the
//! work grows with the code and not with its square. It decodes nothing.
//!
//! What a load of the frame finds is not among the definitions, which are of registers. The states
//! that the analysis solved say it, so a block with such a load is replayed from its state up to
//! its last one, also once.

use super::{
    DefSite, Defined, Definitions, Effect, FUNCTION, Gpr, Held, Id, PLACES, Solved, handler,
    operation, step_work,
};
use crate::abi::{Target, target_of};
use crate::cfg::{CallRef, CfgError, RelocationIndex, search_work};
use crate::dataflow::domain::{Arena, EAX, EBP, EDX, ESP, Kind, Part};
use crate::dataflow::hypotheses::HypothesisSet;
use crate::dataflow::solve::{Meter, Program, STEP_WORK};
use crate::dataflow::state::{State, spend};
use crate::dataflow::transfer::{self, BinOp, Cx, Mem, NO_REG, Op, Segment, Src};
use crate::dataflow::{FaultSite, FlowMeter, Solution, Stop, Value};
use crate::locate::Exhaustion;
use crate::{Budget, Va};

/// The definitions of a register where an instruction reads it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Reaching {
    pub from: Definitions,
    /// The hypotheses of the calls that kept the register since then.
    pub values: HypothesisSet,
}

impl Reaching {
    /// The definitions, none when they are not known.
    pub fn sites(&self) -> &[DefSite] {
        self.from.sites()
    }
}

/// The registers of a call as it starts.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Arguments {
    pub eax: Reaching,
    pub edx: Reaching,
}

/// What a definition put in its register.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Origin {
    /// What the register had on an entry, of the function or of a handler.
    Entry,
    /// A constant in one part of the register. The rest keeps what it had.
    Constant {
        value: u32,
        part: Part,
        /// Whether the constant follows the image when it is loaded at another base, by a
        /// relocation or because the image cannot be. Any other one is only a number.
        address: bool,
    },
    /// The dword at a fixed address, with `address` as in [`Origin::Constant`].
    Cell { at: Va, address: bool },
    /// The dword at `disp` from what `base` has.
    Load { base: Reaching, disp: i32 },
    /// The dword of a place of the frame that holds what a register had on the entry of the
    /// function.
    Held {
        /// That entry, with the hypotheses of the place and of what it holds.
        entry: Reaching,
        /// The hypotheses of the load being reached.
        reach: HypothesisSet,
    },
    /// EAX after a call, which may not have written it.
    Call {
        target: Target,
        /// `None` for a call that who asked for the list did not want.
        arguments: Option<Arguments>,
    },
    /// The list does not say what it is.
    Unfollowed(Unfollowed),
}

/// Why the list stops at a definition.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Unfollowed {
    /// It came from the stack, or it is an address of it.
    Frame,
    /// It was loaded through an index, a segment or an address of another size, or it is not a
    /// whole dword.
    Address,
    /// It was calculated.
    Calculated,
    /// A call left it in a register that is not the one of the result.
    Clobbered,
}

/// What an instruction reads that may lead to another definition.
#[derive(Clone, Copy, Debug)]
struct Recorded {
    op: u32,
    /// The base of a load, twice, or EAX and EDX at a call.
    regs: [Held; 2],
}

/// The entry that a load of the frame reads.
#[derive(Clone, Copy, Debug)]
struct Framed {
    op: u32,
    reg: Gpr,
    values: HypothesisSet,
    reach: HypothesisSet,
}

/// The buffers of the list, kept from one function to the next.
#[derive(Debug, Default)]
pub(crate) struct Closing {
    /// The definitions, in the order in which they were needed.
    pub(crate) origins: Vec<(DefSite, Origin)>,
    /// The number of each one.
    ids: Vec<Id>,
    /// One bit for each number, set when it is in the list.
    seen: Vec<u64>,
    /// What the blocks read so far have, each block in order.
    recorded: Vec<Recorded>,
    /// The part of each block there, `UNREAD` before it is read.
    parts: Vec<(u32, u32)>,
    /// The loads of the frame of the blocks replayed so far that read an entry, and the part of
    /// each block there.
    framed: Vec<Framed>,
    replayed: Vec<(u32, u32)>,
}

const UNREAD: (u32, u32) = (u32::MAX, 0);

/// Says which calls the list follows. Called once for each call that the list needs.
pub(crate) type Wants<'c> = dyn FnMut(Target, &mut Budget) -> crate::Result<bool> + 'c;

/// The program of a flow whose definitions were solved.
pub(super) struct Read<'c> {
    pub(super) program: &'c Program,
    pub(super) calls: &'c [CallRef],
    pub(super) relocations: &'c RelocationIndex,
    pub(super) base: u64,
    pub(super) solved: &'c Solved,
    pub(super) solution: &'c Solution,
    /// The address after the last instruction of each block.
    pub(super) ends: &'c dyn Fn(usize) -> u32,
}

impl Closing {
    fn start(&mut self, program: &Program, budget: &mut Budget) -> crate::Result<()> {
        let ids = (2 + program.blocks.len() + program.ops.len()) * PLACES as usize;
        let words = ids.div_ceil(64);
        budget.work((words + 2 * program.blocks.len()) as u64)?;
        self.origins.clear();
        self.ids.clear();
        self.recorded.clear();
        self.seen.clear();
        self.parts.clear();
        self.framed.clear();
        self.replayed.clear();
        budget.allocate(&mut self.seen, words)?;
        budget.allocate(&mut self.parts, program.blocks.len())?;
        budget.allocate(&mut self.replayed, program.blocks.len())?;
        self.seen.resize(words, 0);
        self.parts.resize(program.blocks.len(), UNREAD);
        self.replayed.resize(program.blocks.len(), UNREAD);
        Ok(())
    }

    /// Puts `id` in the list, with its origin still to be found.
    fn need(&mut self, id: Id, site: DefSite, budget: &mut Budget) -> crate::Result<()> {
        budget.work(1)?;
        spend(1);
        let (word, bit) = (id as usize / 64, 1 << (id % 64));
        if self.seen[word] & bit == 0 {
            self.seen[word] |= bit;
            budget.push(&mut self.ids, id)?;
            let origin = Origin::Unfollowed(Unfollowed::Calculated);
            budget.push(&mut self.origins, (site, origin))?;
        }
        Ok(())
    }
}

/// Fills `closing` with the definitions of `found` and all that they lead to.
pub(super) fn close(
    read: &Read<'_>,
    found: &[Option<Defined>],
    closing: &mut Closing,
    wants: &mut Wants<'_>,
    meter: &mut FlowMeter<'_, '_>,
) -> Result<(), Stop> {
    closing.start(read.program, meter.budget.parent_mut())?;
    for found in found.iter().flatten() {
        for &site in found.definitions.sites() {
            let id = read.id_of(site, meter)?;
            closing.need(id, site, meter.budget.parent_mut())?;
        }
    }
    let blocks = read.program.blocks.len();
    let mut at = 0;
    while let Some(&id) = closing.ids.get(at) {
        let reg = (id % PLACES) as Gpr;
        let origin = match ((id / PLACES) as usize).checked_sub(2 + blocks) {
            None => Origin::Entry,
            Some(op) => read.origin(op, reg, closing, wants, meter)?,
        };
        closing.origins[at].1 = origin;
        at += 1;
    }
    Ok(())
}

impl Read<'_> {
    /// The number of a definition of this program.
    fn id_of(&self, site: DefSite, meter: &mut FlowMeter<'_, '_>) -> Result<Id, Stop> {
        let (Va(va), reg) = match site {
            DefSite::Entry(reg) => return Ok(FUNCTION + Id::from(reg)),
            DefSite::HandlerEntry(va, reg) | DefSite::Operation(va, reg) => (va, reg),
        };
        meter.charge(search_work(self.program.sites.len()))?;
        let rva = (va - self.base) as u32;
        let op = self.program.sites.partition_point(|&site| {
            spend(1);
            site < rva
        });
        let first = match site {
            DefSite::HandlerEntry(..) => handler(self.block_of(op, meter)?),
            _ => operation(self.program.blocks.len(), op),
        };
        Ok(first + Id::from(reg))
    }

    fn block_of(&self, op: usize, meter: &mut FlowMeter<'_, '_>) -> Result<usize, Stop> {
        meter.charge(search_work(self.program.blocks.len()))?;
        let after = self.program.blocks.partition_point(|block| {
            spend(1);
            block.first_op as usize <= op
        });
        Ok(after - 1)
    }

    /// What `op` left in `reg`, which it defines, with the definitions that it read added to
    /// the list.
    fn origin(
        &self,
        op: usize,
        reg: Gpr,
        closing: &mut Closing,
        wants: &mut Wants<'_>,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Origin, Stop> {
        meter.charge(1)?;
        let unfollowed = |why| Ok(Origin::Unfollowed(why));
        if reg == ESP {
            return unfollowed(Unfollowed::Frame);
        }
        if of_frame(&self.program.ops[op]).is_some()
            && let Some(held) = self.held(op, closing, meter)?
        {
            return Ok(held);
        }
        match self.program.ops[op] {
            Op::Move { dst, src } => match src {
                Src::Imm(value) => Ok(Origin::Constant {
                    value,
                    part: dst.part,
                    address: dst.part == Part::Full && self.is_address(op, meter)?,
                }),
                Src::Load(mem) => match address(&mem) {
                    Address::Fixed(at) => Ok(Origin::Cell {
                        at: Va(u64::from(at)),
                        address: self.is_address(op, meter)?,
                    }),
                    Address::Register(_, disp) => {
                        let [base, _] = self.reads(op, closing, meter)?;
                        Ok(Origin::Load { base, disp })
                    }
                    Address::Stack => unfollowed(Unfollowed::Frame),
                    Address::Other => unfollowed(Unfollowed::Address),
                },
                Src::Reg(_) | Src::Unknown => unfollowed(Unfollowed::Calculated),
            },
            // The two that compilers use for zero.
            Op::Binary {
                op: BinOp::Xor | BinOp::Sub,
                dst,
                src: Src::Reg(src),
            } if src == dst => Ok(Origin::Constant {
                value: 0,
                part: dst.part,
                address: false,
            }),
            Op::Call { summary } => {
                if reg != EAX {
                    return unfollowed(Unfollowed::Clobbered);
                }
                let Some(call) = self.calls.get(summary as usize) else {
                    return unfollowed(Unfollowed::Clobbered);
                };
                let target = target_of(call);
                let arguments = if wants(target, meter.budget.parent_mut())? {
                    let [eax, edx] = self.reads(op, closing, meter)?;
                    Some(Arguments { eax, edx })
                } else {
                    None
                };
                Ok(Origin::Call { target, arguments })
            }
            Op::Pop { .. } | Op::PopAll { .. } | Op::Leave => unfollowed(Unfollowed::Frame),
            Op::XchgMem { .. } => unfollowed(Unfollowed::Address),
            Op::Generic { .. }
            | Op::Store { .. }
            | Op::Binary { .. }
            | Op::Unary { .. }
            | Op::Shift { .. }
            | Op::Lea { .. }
            | Op::Extend { .. }
            | Op::CondMove { .. }
            | Op::SetCond { .. }
            | Op::Xchg { .. }
            | Op::Cdq
            | Op::Push { .. }
            | Op::PushAll { .. }
            | Op::Ret { .. } => unfollowed(Unfollowed::Calculated),
        }
    }

    /// What the load of the frame `op` reads, when it is an entry, which is then in the list.
    fn held(
        &self,
        op: usize,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Option<Origin>, Stop> {
        let at = self.block_of(op, meter)?;
        if closing.replayed[at] == UNREAD {
            self.replay(at, closing, meter)?;
        }
        let (first, last) = closing.replayed[at];
        let framed = &closing.framed[first as usize..last as usize];
        meter.charge(search_work(framed.len()))?;
        let found = framed.binary_search_by(|framed| {
            spend(1);
            framed.op.cmp(&(op as u32))
        });
        let Ok(place) = found else {
            return Ok(None);
        };
        let Framed {
            reg, values, reach, ..
        } = framed[place];
        let site = DefSite::Entry(reg);
        closing.need(FUNCTION + Id::from(reg), site, meter.budget.parent_mut())?;
        let entry = Reaching {
            from: Definitions::One(site),
            values,
        };
        Ok(Some(Origin::Held { entry, reach }))
    }

    /// Replays the block at `at` and keeps the entries that its loads of the frame read, each in
    /// the state right before the load. The steps are paid before they run.
    fn replay(
        &self,
        at: usize,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        let block = &self.program.blocks[at];
        let ops = self.program.ops(block);
        meter.charge(ops.len() as u64)?;
        let (mut loads, mut steps) = (0, 0);
        for (index, op) in ops.iter().enumerate() {
            spend(1);
            if of_frame(op).is_some() {
                (loads, steps) = (loads + 1, index + 1);
            }
        }
        let first = closing.framed.len() as u32;
        closing.replayed[at] = (first, first);
        let entry = &self.solution.states[at];
        if !entry.reached() {
            return Ok(());
        }
        // The loads of this block join those of the ones before it.
        let needed = closing.framed.len() + loads;
        let held = closing.framed.capacity();
        if needed > held {
            let budget = meter.budget.parent_mut();
            budget.allocate(&mut closing.framed, needed.max(2 * held))?;
        }
        meter.charge(steps as u64 * STEP_WORK)?;
        let bytes = (self.solution.keys.len() * size_of::<(u8, Value)>()) as u64;
        meter
            .budget
            .reserve_temp(bytes)
            .map_err(|stop| Stop::Exhausted(Exhaustion::Cfg(stop.resource())))?;
        let run = self.states(entry, block.first_op as usize, steps, closing, meter);
        meter.budget.release_temp(bytes, FaultSite::DataflowTemp);
        closing.replayed[at] = (first, closing.framed.len() as u32);
        Ok(run?)
    }

    /// Applies the `steps` operations from `first` on to a copy of `entry`.
    fn states(
        &self,
        entry: &State,
        first: usize,
        steps: usize,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Exhaustion> {
        let mut pay = |units| meter.charge(units);
        let mut cx = Cx {
            summaries: &self.program.summaries,
            keys: &self.solution.keys,
            arena: Arena::Reading(&self.solution.sets),
            pay: &mut pay,
            ranks: None,
        };
        let mut state = transfer::start(entry, &mut cx)?;
        for index in first..first + steps {
            if !state.reached() {
                break;
            }
            let (op, site) = (&self.program.ops[index], self.program.sites[index]);
            if let Some(mem) = of_frame(op) {
                let value = transfer::load(&state, mem, site, &mut cx)?;
                // An address of the frame is an entry of ESP, and is nothing that was passed.
                if let Kind::Entry { reg, delta: 0 } = value.kind()
                    && reg != ESP
                {
                    closing.framed.push(Framed {
                        op: index as u32,
                        reg,
                        values: value.hypotheses(),
                        reach: state.reach_hypotheses(),
                    });
                }
            }
            transfer::apply(&mut state, op, site, &mut cx)?;
        }
        Ok(())
    }

    /// The definitions of what `op` reads, right before it, now in the list.
    fn reads(
        &self,
        op: usize,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<[Reaching; 2], Stop> {
        let at = self.block_of(op, meter)?;
        if closing.parts[at] == UNREAD {
            self.record(at, closing, meter)?;
        }
        let (first, last) = closing.parts[at];
        let recorded = &closing.recorded[first as usize..last as usize];
        meter.charge(search_work(recorded.len()))?;
        let place = recorded.partition_point(|recorded| {
            spend(1);
            recorded.op < op as u32
        });
        let regs = recorded[place].regs;
        let mut out = [None; 2];
        for (index, held) in regs.into_iter().enumerate() {
            meter.charge(1)?;
            let cell = self.solved.entry[at].resolve(held);
            let found = self.solved.entry[at].defined(self.program, self.base, held, false);
            for (&id, &site) in cell.ids().iter().zip(found.definitions.sites()) {
                closing.need(id, site, meter.budget.parent_mut())?;
            }
            out[index] = Some(Reaching {
                from: found.definitions,
                values: found.values,
            });
        }
        let [Some(one), Some(two)] = out else {
            unreachable!("both were read")
        };
        Ok([one, two])
    }

    /// Reads the block at `at` and keeps what its loads and its calls read.
    fn record(
        &self,
        at: usize,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        let (blocks, block) = (self.program.blocks.len(), &self.program.blocks[at]);
        let first = closing.recorded.len() as u32;
        let mut effect = Effect::NONE;
        for (op, id) in self.program.ops(block).iter().zip(block.first_op..) {
            let regs = match *op {
                Op::Move {
                    src: Src::Load(mem),
                    ..
                } => match address(&mem) {
                    Address::Register(base, _) => Some([base, base]),
                    _ => None,
                },
                Op::Call { .. } => Some([EAX, EDX]),
                _ => None,
            };
            meter.charge(step_work(op) + u64::from(regs.is_some()))?;
            spend(1);
            if let Some(regs) = regs {
                let regs = regs.map(|reg| effect.regs[usize::from(reg)]);
                let recorded = Recorded { op: id, regs };
                meter
                    .budget
                    .parent_mut()
                    .push(&mut closing.recorded, recorded)?;
            }
            effect.step(op, operation(blocks, id as usize), &self.program.summaries);
        }
        closing.parts[at] = (first, closing.recorded.len() as u32);
        Ok(())
    }

    /// Whether the last dword of the instruction `op`, where the encoding has its constant or
    /// its address, follows the image.
    fn is_address(&self, op: usize, meter: &mut FlowMeter<'_, '_>) -> Result<bool, Stop> {
        Ok(match self.relocations.required() {
            Some(false) => true,
            None => false,
            Some(true) => {
                let at = self.block_of(op, meter)?;
                let block = &self.program.blocks[at];
                let last = op + 1 == (block.first_op + block.ops) as usize;
                let end = if last {
                    (self.ends)(at)
                } else {
                    self.program.sites[op + 1]
                };
                meter.charge(search_work(self.relocations.len()))?;
                self.relocations.relocated(end.wrapping_sub(4))
            }
        })
    }
}

/// What `op` reads when it loads a whole dword through a register that can have an address of the
/// frame.
fn of_frame(op: &Op) -> Option<Mem> {
    let Op::Move {
        src: Src::Load(mem),
        ..
    } = *op
    else {
        return None;
    };
    let frame = matches!(address(&mem), Address::Stack | Address::Register(EBP, _));
    frame.then_some(mem)
}

/// Where a load reads.
enum Address {
    Fixed(u32),
    /// A register and a displacement.
    Register(Gpr, i32),
    Stack,
    Other,
}

/// Where a `mov` from `mem` reads a whole dword.
fn address(mem: &Mem) -> Address {
    let Mem {
        base,
        index: NO_REG,
        size: 4,
        bit: NO_REG,
        segment: Segment::Flat,
        disp,
        ..
    } = *mem
    else {
        return Address::Other;
    };
    // The frame pointer is read as any other register, since a function without a frame can have
    // an object in it. Where it is one, it leads to the definition of ESP.
    match base {
        NO_REG => Address::Fixed(disp),
        ESP => Address::Stack,
        _ if u32::from(base) < PLACES => Address::Register(base, disp as i32),
        _ => Address::Other,
    }
}

impl From<crate::Error> for Stop {
    fn from(error: crate::Error) -> Self {
        match crate::sites::parent_exhaustion(&error) {
            Some(exhaustion) => Stop::Exhausted(exhaustion),
            None => Stop::Error(CfgError::Internal("a list could not be made")),
        }
    }
}
