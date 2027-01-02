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
//!
//! Where the states know the position and not what it has, the list ends ([`Unfollowed::Lost`])
//! unless who asked for it lets it go on by the pass over the frame ([`crate::dataflow::frame`]).
//! That pass costs much more than the rest, so a function gets it twice at most in a session
//! ([`Positions`]), and twice more when somebody asks with what the function clears after somebody
//! who does not accept that. The first one answers the loads that the list came to. When what it
//! finds leads to another one, the second one answers all the others that the function has,
//! however long the chain is.

use super::changers::Followed;
use super::{
    DEFINITIONS, DefSite, Defined, Definitions, Effect, FUNCTION, Gpr, Held, Id, PLACES, Solved,
    handler, operation, step_work,
};
use crate::abi::{EffectCache, Target, target_of};
use crate::cfg::{CallRef, CfgError, Flow, RelocationIndex, search_work};
use crate::dataflow::domain::{Arena, EAX, EBP, EDX, ESP, Kind, Part};
use crate::dataflow::frame::cleanup::{Managed, ManagedType, Managing, TypeAt};
use crate::dataflow::frame::{Decoded, Few, Leaf, LocalRead, LocalSite, LocalStats, StoredFrom};
use crate::dataflow::hypotheses::{Hypothesis, HypothesisSet};
use crate::dataflow::solve::{Meter, Pointed, Program, STEP_WORK};
use crate::dataflow::state::{State, spend};
use crate::dataflow::transfer::{self, BinOp, Cx, Mem, NO_REG, Op, Place, Segment, Src};
use crate::dataflow::{
    FaultSite, FlowMeter, GivesBack, SET_ATOMS, Solution, StackDelta, Stop, Value,
};
use crate::locate::Exhaustion;
use crate::program::{ProgramSet, Supposition};
use crate::semantics::notes::Note;
use crate::sorting::{sort_held, sort_held_by_key, sort_room};
use crate::{Budget, PeView, Va};

mod reached;
mod writes;

use reached::Reaches;
#[cfg(test)]
pub(crate) use reached::WORK as REACHED_WORK;
pub use reached::{Reached, ReachedValue};
pub(crate) use writes::FirstDwords;
use writes::{Changed, Counts, Room, Touch};
pub use writes::{Reader, TableSource, Written, WrittenValue};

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
    /// What the callee gives back in EAX, by its body.
    pub gives_eax: GivesBack,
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
    /// The dword of a place of the frame that the dataflow lost, by what was stored there.
    Stored {
        /// What was in the registers that were stored, with the hypotheses of the place.
        value: Reaching,
        /// The instructions that last stored a register there, each with that register.
        stores: Definitions,
        /// Whether some of it was in another place of the frame before.
        moved: bool,
        /// Whether zero was stored there too.
        nil: bool,
        /// The hypotheses of the load being reached.
        reach: HypothesisSet,
        /// What it supposes about the program, never nothing.
        program: ProgramSet,
    },
    /// The object of the class constructor that the function is, as `ClassCreate` gives it back. A
    /// value that can also be the EAX that the constructor received is that object either way,
    /// since that EAX gets past the call only when it already has the object.
    Created,
    /// EAX after any other call, which may not have written it.
    Call {
        target: Target,
        /// `None` for a call that who asked for the list did not want.
        arguments: Option<Arguments>,
    },
    /// The list does not say what it is.
    Unfollowed(Unfollowed),
}

#[cfg(test)]
thread_local! {
    /// Whether tests take a load from a place that the dataflow lost for one from any address.
    pub(crate) static LOST_AS_LOADS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Why the list stops at a definition.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Unfollowed {
    /// It came from the stack, or it is an address of it.
    Frame,
    /// It came from a place of the frame whose value the dataflow does not know, as after an
    /// address of the frame left the function.
    Lost,
    /// The same, and the quota ended the search for what was stored there.
    Unread(Exhaustion),
    /// It came from a place of the frame where the callee of the call at the address left another
    /// value.
    /// Without them it may have left one there, since nobody can tell where it writes in the frame.
    Left(Va, Option<HypothesisSet>),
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
    /// The base of a load or of an addition, twice, the base of a write and the register that it
    /// writes, or EAX and EDX at a call.
    regs: [Held; 2],
}

/// A load of the frame.
#[derive(Clone, Copy, Debug)]
struct Framed {
    op: u32,
    finds: Finds,
}

#[derive(Clone, Copy, Debug)]
enum Finds {
    /// What a register had on the entry of the function.
    Entry {
        reg: Gpr,
        values: HypothesisSet,
        reach: HypothesisSet,
    },
    /// Something that has no definition here, with all that the dataflow says of it. A number too,
    /// when a callee may have left it there.
    Lost(Value),
}

/// What the pass over the frame found of the lost loads of one function.
#[derive(Debug, Default)]
pub(crate) struct Positions {
    /// How many times it ran for `found`, and the work of every time, which has one ceiling.
    runs: u8,
    spent: u64,
    /// The calls of the function that clear or change managed values, listed the first time that
    /// it runs with them.
    managed: Option<Vec<(u32, Managed)>>,
    /// In the order of the operations.
    found: Vec<(u32, Position)>,
}

/// The stores as displacement, operation and register, and the first and the last operation of loops.
type Slots = (Vec<(i32, u32, Gpr)>, Vec<(u32, u32)>);

/// What one load finds.
#[derive(Clone, Copy, Debug)]
enum Position {
    /// Only these definitions of registers, and zero.
    Stored {
        from: Definitions,
        stores: Definitions,
        moved: bool,
        nil: bool,
        values: HypothesisSet,
        reach: HypothesisSet,
        program: ProgramSet,
    },
    /// What [`Unfollowed::Left`] tells.
    Left(Va, Option<HypothesisSet>),
    /// Something else too, or nothing says what.
    Other,
    Stopped(Exhaustion),
}

/// Lets a list go on through the lost loads.
pub(crate) struct Past<'p> {
    /// What the answers may rest on.
    pub(crate) values: HypothesisSet,
    pub(crate) program: ProgramSet,
    pub(crate) positions: &'p mut Positions,
    pub(crate) stats: &'p mut LocalStats,
    /// The effects of the calls of the function, and the types that they name.
    pub(crate) effects: &'p EffectCache,
    pub(crate) types: &'p dyn Fn(TypeAt) -> Option<ManagedType>,
}

impl Past<'_> {
    /// Lists the calls that clear, unless the answers may not rest on what they tell. The pass is
    /// then the one without them, in its answers and in its work.
    fn list_managed(&mut self, flow: &Flow, meter: &mut FlowMeter<'_, '_>) -> Result<(), Stop> {
        let wanted = self.program.contains(Supposition::CleanupBounds);
        if !wanted || self.positions.managed.is_some() {
            return Ok(());
        }
        let count = self.effects.count_managed(flow, meter.budget);
        let count = count.map_err(|stop| Stop::Exhausted(Exhaustion::Cfg(stop.resource())))?;
        let mut calls = Vec::new();
        meter.budget.parent_mut().allocate(&mut calls, count)?;
        calls.extend(self.effects.managed_calls(flow));
        self.positions.managed = Some(calls);
        Ok(())
    }

    /// Forgets what the pass found without the calls that clear, when these answers may rest on
    /// them and there are some. What it found with them serves who does not accept that too, since
    /// each place says what it rests on. The ceiling is one for every time, so a question may stop
    /// there after another one and not by itself.
    fn renew(&mut self, flow: &Flow, meter: &mut FlowMeter<'_, '_>) -> Result<(), Stop> {
        if self.positions.runs == 0 || self.positions.managed.is_some() {
            return Ok(());
        }
        self.list_managed(flow, meter)?;
        let calls = self.positions.managed.as_ref();
        if calls.is_some_and(|calls| !calls.is_empty()) {
            self.positions.runs = 0;
            self.positions.found.clear();
        }
        Ok(())
    }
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
    /// The places in the list of the lost loads still to be asked, with their operations.
    lost: Vec<(u32, u32)>,
    /// What may write in an object of the list, in the order of the operations.
    touches: Vec<Touch>,
    /// Where the steps of ESP that were followed leave it, in the order of the operations.
    steps: Vec<(u32, writes::Place)>,
    /// What gives the objects that the function puts in fields that the list reads, in order.
    puts: Vec<DefSite>,
    /// What gives the indexes of the writes that add something not known to them.
    indexes: Vec<DefSite>,
    /// Whether some write is not followed and can be in any object.
    is_lost: bool,
    /// The numbers written over what the places of the frame have.
    tables: Vec<u32>,
    counts: Counts,
    room: Room,
    changed: Changed,
    /// The last writes of what the list reads.
    pub(crate) written: Vec<Written>,
    /// Where a value written there that is not known can come from.
    pub(crate) sources: Vec<TableSource>,
    /// The loads of the list that rest on `NoAlias` and that a caller can change, with the
    /// addresses of the arguments that do it.
    pub(crate) changers: Vec<(DefSite, Pointed)>,
    pub(super) followed: Followed,
    reaches: Reaches,
    /// The stores of a whole register in the frame by EBP, by the displacement and the operation,
    /// and the loops of the function, once a name asks for them.
    slots: Option<Slots>,
    /// What the calls of a block give for the writes of their routines, the base and what is loaded
    /// from there.
    words: Vec<[reached::Word; 2]>,
    /// What some path may leave in the places that the list reads.
    pub(crate) reached: Vec<Reached>,
    /// The tables that the function writes at fixed addresses, by the address, when it may put one
    /// of those in a field.
    pub(crate) objects: Vec<(u32, u32)>,
}

const UNREAD: (u32, u32) = (u32::MAX, 0);

/// Says which calls the list follows. Called once for each call that the list needs.
pub(crate) type Wants<'c> = dyn FnMut(Target, &mut Budget) -> crate::Result<bool> + 'c;

/// The program of a flow whose definitions were solved.
pub(super) struct Read<'c> {
    pub(super) flow: &'c Flow,
    pub(super) program: &'c Program,
    /// The note of each operation, none when the list has no [`Past`].
    pub(super) notes: &'c [Note],
    pub(super) calls: &'c [CallRef],
    pub(super) relocations: &'c RelocationIndex,
    pub(super) base: u64,
    pub(super) image: &'c PeView<'c>,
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
        self.lost.clear();
        self.touches.clear();
        self.steps.clear();
        self.puts.clear();
        self.indexes.clear();
        self.is_lost = false;
        self.tables.clear();
        self.written.clear();
        self.sources.clear();
        self.reached.clear();
        self.objects.clear();
        self.slots = None;
        self.words.clear();
        self.counts.forget();
        budget.allocate(&mut self.seen, words)?;
        budget.allocate(&mut self.parts, program.blocks.len())?;
        budget.allocate(&mut self.replayed, program.blocks.len())?;
        self.seen.resize(words, 0);
        self.parts.resize(program.blocks.len(), UNREAD);
        self.replayed.resize(program.blocks.len(), UNREAD);
        Ok(())
    }

    fn has(&self, id: Id) -> bool {
        self.seen[id as usize / 64] & 1 << (id % 64) != 0
    }

    /// The number of the definition at `at` of the list.
    pub(super) fn id(&self, at: usize) -> Id {
        self.ids[at]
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

/// Fills `closing` with the definitions of `found` and all that they lead to, and then with what
/// the function writes in the objects there. `asked` has the address of each question, as an RVA,
/// and its register when that is asked before the instruction there.
pub(super) fn close(
    read: &Read<'_>,
    found: &[Option<Defined>],
    asked: impl Fn(usize) -> (u32, Option<Gpr>),
    closing: &mut Closing,
    wants: &mut Wants<'_>,
    past: Option<&mut Past<'_>>,
    meter: &mut FlowMeter<'_, '_>,
) -> Result<(), Stop> {
    closing.start(read.program, meter.budget.parent_mut())?;
    for found in found.iter().flatten() {
        for &site in found.definitions.sites() {
            let id = read.id_of(site, meter)?;
            closing.need(id, site, meter.budget.parent_mut())?;
        }
    }
    let mut past = past;
    let mut at = 0;
    loop {
        read.follow(&mut at, past.is_some(), closing, wants, meter)?;
        match &mut past {
            Some(past) if !closing.lost.is_empty() => read.go_past(past, closing, meter)?,
            _ => break,
        }
    }
    // What the writes add only says what they are, so nothing goes past a lost place for it.
    read.find_writes(found, &asked, closing, meter)?;
    if !closing.touches.is_empty() {
        read.follow(&mut at, false, closing, wants, meter)?;
        read.list_written(&mut at, found, &asked, closing, wants, meter)?;
    }
    read.list_reached(&mut at, found, &asked, closing, wants, meter)?;
    read.find_changers(closing, meter)
}

impl Read<'_> {
    /// Fills `closing` with the last writes of what the answers and the list read, from what
    /// [`Read::find_writes`] found.
    fn list_written(
        &self,
        at: &mut usize,
        found: &[Option<Defined>],
        asked: &dyn Fn(usize) -> (u32, Option<Gpr>),
        closing: &mut Closing,
        wants: &mut Wants<'_>,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        let mut questions = Vec::new();
        meter
            .budget
            .parent_mut()
            .allocate(&mut questions, found.len())?;
        questions.extend(found.iter().enumerate().map(|(at, found)| {
            let read = found.as_ref().map(|found| Reaching {
                from: found.definitions,
                values: found.values,
            });
            (asked(at).0, read)
        }));
        let mut asked = &questions[..];
        let mut from = 0;
        loop {
            let known = closing.origins.len();
            self.match_writes(from, asked, closing, meter)?;
            self.follow(at, false, closing, wants, meter)?;
            // What a write leaves can have been read from an object too.
            meter.charge((closing.origins.len() - known) as u64)?;
            let mut added = closing.origins[known..].iter();
            if !added.any(|(_, origin)| matches!(origin, Origin::Load { .. })) {
                break;
            }
            (asked, from) = (&[], known);
        }
        self.list_sources(closing, meter)
    }

    /// Finds the origins of the definitions of the list from `at` on, those that this adds
    /// included. With `past` it notes the lost loads.
    fn follow(
        &self,
        at: &mut usize,
        past: bool,
        closing: &mut Closing,
        wants: &mut Wants<'_>,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        let blocks = self.program.blocks.len();
        while let Some(&id) = closing.ids.get(*at) {
            let reg = (id % PLACES) as Gpr;
            let op = ((id / PLACES) as usize).checked_sub(2 + blocks);
            let origin = match op {
                None => Origin::Entry,
                Some(op) => self.origin(op, reg, closing, wants, meter)?,
            };
            closing.origins[*at].1 = origin;
            if past && let (Origin::Unfollowed(Unfollowed::Lost), Some(op)) = (origin, op) {
                let one = (*at as u32, op as u32);
                meter.budget.parent_mut().push(&mut closing.lost, one)?;
            }
            *at += 1;
        }
        Ok(())
    }

    /// The operation that makes a definition, `None` for an entry.
    fn op_of(&self, site: DefSite, meter: &mut FlowMeter<'_, '_>) -> Result<Option<usize>, Stop> {
        match site {
            DefSite::Operation(Va(va), _) => self.op_at((va - self.base) as u32, meter).map(Some),
            DefSite::Entry(_) | DefSite::HandlerEntry(..) => Ok(None),
        }
    }

    /// The first operation at `rva` or after it.
    fn op_at(&self, rva: u32, meter: &mut FlowMeter<'_, '_>) -> Result<usize, Stop> {
        meter.charge(search_work(self.program.sites.len()))?;
        Ok(self.program.sites.partition_point(|&site| {
            spend(1);
            site < rva
        }))
    }

    /// The number of a definition of this program.
    fn id_of(&self, site: DefSite, meter: &mut FlowMeter<'_, '_>) -> Result<Id, Stop> {
        let (Va(va), reg) = match site {
            DefSite::Entry(reg) => return Ok(FUNCTION + Id::from(reg)),
            DefSite::HandlerEntry(va, reg) | DefSite::Operation(va, reg) => (va, reg),
        };
        let op = self.op_at((va - self.base) as u32, meter)?;
        let first = match site {
            DefSite::HandlerEntry(..) => handler(self.block_of(op, meter)?),
            _ => operation(self.program.blocks.len(), op),
        };
        Ok(first + Id::from(reg))
    }

    pub(super) fn block_of(&self, op: usize, meter: &mut FlowMeter<'_, '_>) -> Result<usize, Stop> {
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
        // Only what is loaded through a register can be an object, where a `push` then writes.
        let is_loaded = matches!(
            self.program.ops[op],
            Op::Move { src: Src::Load(mem), .. } if matches!(address(&mem), Address::Register(..))
        );
        if reg == ESP && !is_loaded {
            return unfollowed(Unfollowed::Frame);
        }
        if of_frame(&self.program.ops[op]).is_some() {
            match self.finds(op, closing, meter)? {
                Some(Finds::Entry { reg, values, reach }) => {
                    let site = DefSite::Entry(reg);
                    let id = FUNCTION + Id::from(reg);
                    closing.need(id, site, meter.budget.parent_mut())?;
                    let from = Definitions::One(site);
                    let entry = Reaching { from, values };
                    return Ok(Origin::Held { entry, reach });
                }
                #[cfg(test)]
                Some(Finds::Lost(_)) if LOST_AS_LOADS.get() => {}
                Some(Finds::Lost(_)) => return unfollowed(Unfollowed::Lost),
                None => {}
            }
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
                let call = self.solution.summary(summary as usize);
                if reg != EAX {
                    return unfollowed(Unfollowed::Clobbered);
                }
                let gives_eax = call.map_or(GivesBack::Unknown, |call| call.gives_eax);
                let links = call.is_some_and(|call| call.stack == StackDelta::LinksFrame);
                if links && self.solution.makes_self {
                    return Ok(Origin::Created);
                }
                let Some(call) = self.calls.get(summary as usize) else {
                    return unfollowed(Unfollowed::Clobbered);
                };
                let target = target_of(call);
                let arguments = if wants(target, meter.budget.parent_mut())? {
                    let [eax, edx] = self.reads(op, closing, meter)?;
                    Some(Arguments {
                        eax,
                        edx,
                        gives_eax,
                    })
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

    /// What the load of the frame `op` reads, when it is an entry or was lost.
    fn finds(
        &self,
        op: usize,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Option<Finds>, Stop> {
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
        Ok(found.ok().map(|place| framed[place].finds))
    }

    /// Gives the lost loads that the list came to the origins that the pass over the frame finds
    /// for them, with what was stored there now in the list.
    fn go_past(
        &self,
        past: &mut Past<'_>,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        past.renew(self.flow, meter)?;
        let mut lost = std::mem::take(&mut closing.lost);
        for &(_, op) in &lost {
            if past.positions.find(op, meter)?.is_none() {
                self.ask(&lost, past, closing, meter)?;
                break;
            }
        }
        for &(at, op) in &lost {
            let origin = match past.positions.find(op, meter)? {
                Some(Position::Stopped(cause)) => Origin::Unfollowed(Unfollowed::Unread(cause)),
                Some(Position::Left(at, rests)) => Origin::Unfollowed(Unfollowed::Left(at, rests)),
                Some(Position::Stored {
                    from,
                    stores,
                    moved,
                    nil,
                    values,
                    reach,
                    program,
                }) if values.is_subset(past.values) && program.is_subset(past.program) => {
                    let Some(Finds::Lost(value)) = self.finds(op as usize, closing, meter)? else {
                        continue;
                    };
                    meter.charge((SET_ATOMS * from.sites().len()) as u64)?;
                    let alone = [value];
                    let atoms = match value.kind() {
                        Kind::Set(set) => self.solution.sets.atoms(set),
                        _ => &alone[..],
                    };
                    let agrees = agrees(atoms, self.base, from, nil);
                    past.stats.named += u64::from(agrees.is_some());
                    if agrees == Some(false) {
                        past.stats.disagree += 1;
                        continue;
                    }
                    for &site in from.sites() {
                        let id = self.id_of(site, meter)?;
                        closing.need(id, site, meter.budget.parent_mut())?;
                    }
                    let value = Reaching { from, values };
                    Origin::Stored {
                        value,
                        stores,
                        moved,
                        nil,
                        reach,
                        program,
                    }
                }
                _ => continue,
            };
            closing.origins[at as usize].1 = origin;
        }
        lost.clear();
        closing.lost = lost;
        Ok(())
    }

    /// Runs the pass over the frame, the first time for the loads of `lost` that have no answer
    /// and the second one for all of those that the function has.
    fn ask(
        &self,
        lost: &[(u32, u32)],
        past: &mut Past<'_>,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        let first = past.positions.runs == 0;
        if !first {
            for at in 0..self.program.blocks.len() {
                if closing.replayed[at] == UNREAD {
                    self.replay(at, closing, meter)?;
                }
            }
        }
        let most = if first {
            lost.len()
        } else {
            closing.framed.len()
        };
        let one = size_of::<u32>() + size_of::<LocalRead>();
        // The operations are sorted in the room of what is found for them, and all the positions
        // once both are gone.
        const { assert!(size_of::<u32>() <= 2 * size_of::<LocalRead>()) };
        let sort = sort_room::<(u32, Position)>(past.positions.found.len() + most);
        let bytes = sort.max((most * one) as u64);
        meter.charge(2 * most as u64)?;
        meter
            .budget
            .reserve_temp(bytes)
            .map_err(|stop| Stop::Exhausted(Exhaustion::Cfg(stop.resource())))?;
        let run = self.answer(lost, first, most, past, closing, meter);
        meter.budget.release_temp(bytes, FaultSite::DataflowTemp);
        run
    }

    fn answer(
        &self,
        lost: &[(u32, u32)],
        first: bool,
        most: usize,
        past: &mut Past<'_>,
        closing: &Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        let mut asked: Vec<u32> = Vec::with_capacity(most);
        if first {
            asked.extend(lost.iter().map(|&(_, op)| op));
        } else {
            let all = closing.framed.iter();
            let all = all.filter(|framed| matches!(framed.finds, Finds::Lost(_)));
            for framed in all {
                if past.positions.find(framed.op, meter)?.is_none() {
                    asked.push(framed.op);
                }
            }
        }
        meter.budget.parent_mut().sort(asked.len())?;
        sort_held(&mut asked);
        past.list_managed(self.flow, meter)?;
        past.positions.runs += 1;
        past.stats.runs += 1;
        let decoded = Decoded {
            flow: self.flow,
            program: self.program,
            notes: self.notes,
            managing: Managing {
                calls: past.positions.managed.as_deref().unwrap_or_default(),
                types: past.types,
            },
            base: self.base,
        };
        let mut found = vec![LocalRead::Unreached; asked.len()];
        let spent = &mut past.positions.spent;
        let run = self
            .solution
            .locals_in(
                meter.budget,
                &decoded,
                &asked,
                &mut found,
                spent,
                past.stats,
            )
            .map_err(Stop::Error)?;
        let budget = meter.budget.parent_mut();
        budget.work(asked.len() as u64)?;
        for (op, found) in asked.into_iter().zip(found) {
            let position = match run {
                Ok(_) => Position::of(&found),
                Err(cause) => Position::Stopped(cause),
            };
            budget.push(&mut past.positions.found, (op, position))?;
        }
        budget.sort(past.positions.found.len())?;
        sort_held_by_key(&mut past.positions.found, |&(op, _)| op);
        Ok(())
    }

    /// Replays the block at `at` and keeps what its loads of the frame find, each in the state
    /// right before the load. The steps are paid before they run.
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
        let framed = &mut closing.framed;
        self.each_state(at, steps, meter, |index, state, cx| {
            let Some(mem) = of_frame(&self.program.ops[index]) else {
                return Ok(());
            };
            let value = transfer::load(state, mem, self.program.sites[index], cx)?;
            let finds = match value.kind() {
                // An address of the frame is an entry of ESP, and is nothing that was passed.
                Kind::Entry { reg, delta: 0 } if reg != ESP => Some(Finds::Entry {
                    reg,
                    values: value.hypotheses(),
                    reach: state.reach_hypotheses(),
                }),
                Kind::Origin { .. } | Kind::Set(_) | Kind::Top | Kind::TopF => {
                    let (place, _) = transfer::place(state, mem, &self.solution.sets);
                    matches!(place, Place::Frame(_)).then_some(Finds::Lost(value))
                }
                Kind::Const(_) if self.solution.leaves => Some(Finds::Lost(value)),
                _ => None,
            };
            if let Some(finds) = finds {
                let op = index as u32;
                framed.push(Framed { op, finds });
            }
            Ok(())
        })?;
        closing.replayed[at] = (first, closing.framed.len() as u32);
        Ok(())
    }

    /// Calls `each` with the state before each of the first `steps` operations of the block at
    /// `at`, by their positions in the program, as long as one gets there. The steps are paid
    /// before they run.
    fn each_state(
        &self,
        at: usize,
        steps: usize,
        meter: &mut FlowMeter<'_, '_>,
        each: impl FnMut(usize, &State, &mut Cx<'_>) -> Result<(), Exhaustion>,
    ) -> Result<(), Stop> {
        let entry = &self.solution.states[at];
        if !entry.reached() {
            return Ok(());
        }
        meter.charge(steps as u64 * STEP_WORK)?;
        let bytes = (self.solution.keys.len() * size_of::<(u8, Value)>()) as u64;
        meter
            .budget
            .reserve_temp(bytes)
            .map_err(|stop| Stop::Exhausted(Exhaustion::Cfg(stop.resource())))?;
        let first = self.program.blocks[at].first_op as usize;
        let run = self.run(entry, first..first + steps, meter, each);
        meter.budget.release_temp(bytes, FaultSite::DataflowTemp);
        Ok(run?)
    }

    fn run(
        &self,
        entry: &State,
        ops: std::ops::Range<usize>,
        meter: &mut FlowMeter<'_, '_>,
        mut each: impl FnMut(usize, &State, &mut Cx<'_>) -> Result<(), Exhaustion>,
    ) -> Result<(), Exhaustion> {
        let mut pay = |units| meter.charge(units);
        let mut cx = Cx {
            summaries: &self.program.summaries,
            writes: &self.program.writes,
            changed: 0,
            keys: &self.solution.keys,
            changes: &self.solution.changes,
            arena: Arena::Reading(&self.solution.sets),
            pay: &mut pay,
            ranks: None,
        };
        let mut state = transfer::start(entry, &mut cx)?;
        for index in ops {
            if !state.reached() {
                break;
            }
            each(index, &state, &mut cx)?;
            let (op, site) = (&self.program.ops[index], self.program.sites[index]);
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
        let (at, regs) = self.held(op, false, closing, meter)?;
        for held in regs {
            meter.charge(1)?;
            let cell = self.solved.entry[at].resolve(held);
            let found = self.solved.entry[at].defined(self.program, self.base, held, false);
            for (&id, &site) in cell.ids().iter().zip(found.definitions.sites()) {
                closing.need(id, site, meter.budget.parent_mut())?;
            }
        }
        Ok(regs.map(|held| self.reaching(at, held)))
    }

    /// The same without the list.
    fn look(
        &self,
        op: usize,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<[Reaching; 2], Stop> {
        self.look_by(op, false, closing, meter)
    }

    /// The same with the index of a write as the register of its address when `by_index`.
    fn look_by(
        &self,
        op: usize,
        by_index: bool,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<[Reaching; 2], Stop> {
        let (at, regs) = self.held(op, by_index, closing, meter)?;
        meter.charge(2)?;
        Ok(regs.map(|held| self.reaching(at, held)))
    }

    fn reaching(&self, at: usize, held: Held) -> Reaching {
        let found = self.solved.entry[at].defined(self.program, self.base, held, false);
        Reaching {
            from: found.definitions,
            values: found.values,
        }
    }

    /// The block of `op` and what the registers that it reads hold there.
    fn held(
        &self,
        op: usize,
        by_index: bool,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(usize, [Held; 2]), Stop> {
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
        Ok((at, recorded[place + usize::from(by_index)].regs))
    }

    /// Reads the block at `at` and keeps what its loads, its writes and its calls read.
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
            let read = self.regs_of(op);
            meter.charge(step_work(op) + read.iter().flatten().count() as u64)?;
            spend(1);
            for regs in read.into_iter().flatten() {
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

/// The registers that the list needs of `op`, the one of an address first.
fn reads_of(op: &Op) -> Option<[Gpr; 2]> {
    match *op {
        Op::Move {
            src: Src::Load(mem),
            ..
        } => match address(&mem) {
            Address::Register(base, _) => Some([base, base]),
            _ => None,
        },
        Op::Call { .. } => Some([EAX, EDX]),
        _ if let Some((base, _)) = writes::addition(op) => Some([base; 2]),
        _ => match writes::write_of(op) {
            Some((mem, src)) => match (writes::base_of(&mem), src) {
                (Some(base), Some(Src::Reg(from))) => Some([base, from.reg]),
                (Some(base), _) => Some([base; 2]),
                // What a load of the same address can get.
                (None, Some(Src::Reg(from))) if mem.base == NO_REG => Some([from.reg; 2]),
                _ => None,
            },
            None => None,
        },
    }
}

/// Whether what was stored can be a value that is one of `atoms`, all that the dataflow says of it.
/// `None` when one of them names no instruction. Those named are the only ones that can have given
/// what was stored. The addresses of the atoms are from `base`.
pub(in crate::dataflow) fn agrees(
    atoms: &[Value],
    base: u64,
    from: Definitions,
    nil: bool,
) -> Option<bool> {
    let mut named = [Va(0); SET_ATOMS];
    for (atom, named) in atoms.iter().zip(&mut named) {
        let Kind::Origin { site, .. } = atom.kind() else {
            return None;
        };
        *named = Va(base + u64::from(site));
    }
    let named = &named[..atoms.len()];
    let own = |site: &DefSite| matches!(site, DefSite::Operation(va, _) if named.contains(va));
    Some(!nil && from.sites().iter().all(own))
}

impl Positions {
    /// Whether nothing was asked.
    pub(crate) fn is_empty(&self) -> bool {
        self.runs == 0 && self.spent == 0
    }

    fn find(&self, op: u32, meter: &mut FlowMeter<'_, '_>) -> Result<Option<Position>, Stop> {
        meter.charge(search_work(self.found.len()))?;
        let at = self.found.binary_search_by(|(other, _)| {
            spend(1);
            other.cmp(&op)
        });
        Ok(at.ok().map(|at| self.found[at].1))
    }
}

impl Position {
    fn of(read: &LocalRead) -> Self {
        let (written, leaves): (&Few<LocalSite>, &Few<Leaf>) = match read {
            LocalRead::Stopped(cause) => return Position::Stopped(*cause),
            LocalRead::Found(local) => match &local.leaves {
                Ok(leaves) if !leaves.is_unknown() => (&local.sites, leaves),
                Ok(_) => return Position::Other,
                Err(cause) => return Position::Stopped(*cause),
            },
            LocalRead::Unplaced | LocalRead::Unreached | LocalRead::Segments => {
                return Position::Other;
            }
        };
        let mut sites = [DefSite::Entry(0); DEFINITIONS];
        let (mut count, mut nil) = (0, false);
        for leaf in leaves.iter() {
            match leaf {
                Leaf::Register(site) => {
                    sites[count] = site;
                    count += 1;
                }
                Leaf::Local(LocalSite::Stored(_, StoredFrom::Constant(0))) => nil = true,
                Leaf::Local(LocalSite::Left(at, rests)) => {
                    let at = Va(u64::from(at));
                    return Position::Left(at, Some(HypothesisSet::from_bits(rests)));
                }
                Leaf::Local(LocalSite::Lost(at)) => {
                    return Position::Left(Va(u64::from(at)), None);
                }
                Leaf::Local(LocalSite::Cut(_, limit)) => {
                    return Position::Stopped(Exhaustion::Cfg(limit));
                }
                Leaf::Local(_) => return Position::Other,
            }
        }
        if count == 0 {
            return Position::Other;
        }
        let mut stores = [DefSite::Entry(0); DEFINITIONS];
        let mut last = 0;
        for site in written.iter() {
            if let LocalSite::Stored(at, StoredFrom::Register(reg)) = site {
                stores[last] = DefSite::Operation(at, reg);
                last += 1;
            }
        }
        // The dataflow lost the place because something else may write it, so what is found
        // there supposes at least that nothing did.
        let least = ProgramSet::of(Supposition::PrivateLocals);
        Position::Stored {
            from: Definitions::of(&sites[..count]),
            stores: Definitions::of(&stores[..last]),
            moved: leaves.rest.moved,
            nil,
            values: leaves.rest.hypotheses,
            reach: match leaves.rest.needs_return {
                true => HypothesisSet::of(Hypothesis::Returns),
                false => HypothesisSet::EMPTY,
            },
            program: leaves.rest.program.union(least),
        }
    }
}

/// What `op` reads when it loads a whole dword through a register that can have an address of the
/// frame.
pub(super) fn of_frame(op: &Op) -> Option<Mem> {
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
