//! What a function does with the addresses of its own stack, and with the one that it returns to,
//! that the values do not follow.
//!
//! The dataflow knows an address of the frame while the function gets it from ESP by sums. A write
//! through one that the function makes by any other calculation, or takes back from a variable where
//! it put one, may reach any place of the stack, and the values say nothing of it. The same goes for
//! a return address that the function writes over, or that it keeps where other code finds it, and
//! for a routine that it calls by an address that it put in a register, which nobody read. So the
//! dataflow states nothing of a function that does one of those, in place of a value that the code
//! denies. For such a call it only tells so ([`super::Whole::calls_known`]).
//!
//! Whether some execution does it is not asked. A function that takes the bits of an address of its
//! frame only to mix them is refused too. What a calculation takes from memory is not looked at.
//!
//! # Cost
//!
//! [`Strays::note`] looks at the registers of one operation, which the weight of its step pays for.
//! The variables are looked for only in a function that puts an address in one and writes through a
//! pointer that it loaded, and its blocks are paid for again.

use super::domain::{ESP, GPRS, Gpr, Kind, OriginKind, Sets, Value};
use super::shown::{self, Code};
use super::solve::Meter;
use super::state::State;
use super::transfer::{self, BinOp, Mem, NO_REG, Op, Place, Segment, Src, UnOp};
use crate::cfg::{search_work, sort_work};
use crate::locate::Exhaustion;

/// What the function received at ESP.
const RETURN: Kind = Kind::Arg {
    offset: 0,
    delta: 0,
};

/// What a block, or a function by the union of its blocks, does of the above.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct Strays(u8);

impl Strays {
    /// It writes another value over its return address.
    const WRITES_RETURN: Self = Self(1);
    /// It returns by an address that is not known to be the one that it received.
    const LOSES_RETURN: Self = Self(1 << 1);
    /// It puts its return address out of its stack.
    const KEEPS_RETURN: Self = Self(1 << 2);
    /// It makes a number of an address of its frame by a calculation other than a sum, or takes one
    /// back from a variable to write through it.
    const CALCULATES: Self = Self(1 << 3);
    /// It puts what may be an address of its frame in a variable.
    const PUTS_ADDRESS: Self = Self(1 << 4);
    /// It writes through a pointer that it loaded.
    const WRITES_LOADED: Self = Self(1 << 5);
    /// It calls by a register that has a known address.
    const CALLS_KNOWN: Self = Self(1 << 6);

    pub(crate) fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    fn has(self, all: Self) -> bool {
        self.0 & all.0 == all.0
    }

    fn add(&mut self, what: Self, when: bool) {
        if when {
            *self = self.union(what);
        }
    }

    /// Whether a return may leave by an address that the function wrote.
    pub(crate) fn changes_return(self) -> bool {
        self.has(Self::WRITES_RETURN.union(Self::LOSES_RETURN))
    }

    pub(crate) fn keeps_return(self) -> bool {
        self.has(Self::KEEPS_RETURN)
    }

    /// Whether an address of the frame may be where the values do not say.
    pub(crate) fn loses_frame(self) -> bool {
        self.has(Self::CALCULATES)
    }

    pub(crate) fn calls_known(self) -> bool {
        self.has(Self::CALLS_KNOWN)
    }

    /// Whether [`with_variables`] may find a variable.
    pub(crate) fn may_take_back(self) -> bool {
        self.has(Self::PUTS_ADDRESS.union(Self::WRITES_LOADED))
    }

    /// Notes the `ret` that finds `address` in `state`.
    pub(crate) fn returns(&mut self, state: &State, address: Value) {
        let known = matches!(state.reg(ESP).kind(), Kind::Entry { reg: ESP, delta: 0 });
        self.add(Self::LOSES_RETURN, known && address.kind() != RETURN);
    }

    /// Notes a call by `reg`, [`NO_REG`] for any other call.
    pub(crate) fn calls(&mut self, state: &State, reg: Gpr, sets: &Sets) {
        let Some(value) = state.regs.get(usize::from(reg)) else {
            return;
        };
        let known = match value.kind() {
            Kind::Const(_) => true,
            Kind::Set(set) => {
                let mut atoms = sets.atoms(set).iter();
                atoms.any(|atom| matches!(atom.kind(), Kind::Const(_)))
            }
            _ => false,
        };
        self.add(Self::CALLS_KNOWN, known);
    }

    /// Notes `op`, which runs in `state`.
    pub(crate) fn note(&mut self, state: &State, op: &Op, sets: &Sets) {
        shown::writes(op, |mem, src| {
            let whole = mem.size == 4 && gives_return(state, op, src);
            match transfer::place(state, mem, sets).0 {
                Place::Frame(at) => {
                    let end = i64::from(at) + i64::from(mem.size.max(1));
                    let over = at < 4 && end > 0;
                    self.add(Self::WRITES_RETURN, over && !(whole && at == 0));
                }
                Place::Other => {
                    self.add(Self::KEEPS_RETURN, whole);
                    self.add(Self::PUTS_ADDRESS, puts_address(state, mem, src, sets));
                    self.add(Self::WRITES_LOADED, loaded(state, mem).is_some());
                }
                Place::Thread(_) => self.add(Self::KEEPS_RETURN, whole),
                // What it loads after an address of the frame left it may be one.
                Place::AnyFrame => self.add(Self::WRITES_LOADED, loaded(state, mem).is_some()),
            }
        });
        self.add(Self::CALCULATES, calculates(state, op));
    }
}

/// Whether the dword that `op` writes from `src`, or takes from the top of the stack, is the return
/// address.
fn gives_return(state: &State, op: &Op, src: Option<Src>) -> bool {
    match (src, op) {
        (Some(Src::Reg(view)), _) => state.reg(view.reg).kind() == RETURN,
        // A `pop` takes it from where it is while nothing wrote there.
        (None, Op::Pop { .. }) => {
            matches!(state.reg(ESP).kind(), Kind::Entry { reg: ESP, delta: 0 })
        }
        _ => false,
    }
}

/// Whether `value` may be an address of the frame that the function made. One that rests on a
/// hypothesis is what a routine may have left.
fn may_be_own(value: Value) -> bool {
    match value.kind() {
        Kind::Entry { reg: ESP, .. } => true,
        Kind::Byte | Kind::TopF => value.hypotheses().is_empty(),
        _ => false,
    }
}

/// The variable of the program that `mem` is by its text.
fn variable(mem: Mem) -> Option<u32> {
    let fixed = mem.base == NO_REG
        && mem.index == NO_REG
        && mem.bit == NO_REG
        && mem.segment == Segment::Flat;
    fixed.then_some(mem.disp)
}

/// Where a write to `mem` is, when it is a known place of the memory of the program.
pub(crate) fn fixed(state: &State, mem: Mem, sets: &Sets) -> Option<u32> {
    match transfer::address(state, mem, sets)?.0 {
        Kind::Const(at) => Some(at),
        _ => None,
    }
}

/// Whether `mem`, out of the frame, is a variable that `src` puts an address of the frame in.
fn puts_address(state: &State, mem: Mem, src: Option<Src>, sets: &Sets) -> bool {
    let puts = matches!(src, Some(Src::Reg(view)) if may_be_own(state.reg(view.reg)));
    puts && fixed(state, mem, sets).is_some()
}

/// The load that gave a register of the address of `mem`.
fn loaded(state: &State, mem: Mem) -> Option<u32> {
    [mem.base, mem.index].into_iter().find_map(|reg| {
        match state.regs.get(usize::from(reg))?.kind() {
            Kind::Origin {
                site,
                kind: OriginKind::Load,
                ..
            } => Some(site),
            _ => None,
        }
    })
}

/// Whether `op` calculates with an address of the frame in a way that is not a sum.
///
/// The shifts and the doublings count for what only may be an address too, since a loop that builds
/// one from its bits leaves nothing better. ESP itself is not looked at, as a function that aligns
/// its stack keeps no other copy of the result.
fn calculates(state: &State, op: &Op) -> bool {
    let of = |reg: Gpr| match reg {
        ESP => None,
        _ => state.regs.get(usize::from(reg)).copied(),
    };
    let frame =
        |reg| of(reg).is_some_and(|value| matches!(value.kind(), Kind::Entry { reg: ESP, .. }));
    let maybe = |reg| of(reg).is_some_and(may_be_own);
    match *op {
        Op::Binary { op, dst, src } => {
            let from = match src {
                Src::Reg(view) => view.reg,
                _ => NO_REG,
            };
            match op {
                BinOp::Add if from == dst.reg => maybe(from),
                // They give zero or leave it as it is.
                _ if from == dst.reg => false,
                BinOp::Add => frame(from) && frame(dst.reg),
                // The distance between two addresses is no address.
                BinOp::Sub => frame(from) && dst.reg != ESP && !frame(dst.reg),
                BinOp::And | BinOp::Or | BinOp::Xor => frame(from) || frame(dst.reg),
            }
        }
        Op::Shift { dst, .. } => maybe(dst.reg),
        Op::Unary {
            op: UnOp::Neg | UnOp::Not,
            dst,
        } => frame(dst.reg),
        Op::Lea {
            base, index, scale, ..
        } => frame(index) && (scale > 1 || frame(base)),
        // A comparison counts, since the flags may build an address bit by bit.
        Op::Generic {
            reads, load, store, ..
        } => {
            let names = |mem: Option<Mem>, reg| {
                mem.is_some_and(|mem: Mem| mem.base == reg || mem.index == reg)
            };
            (0..GPRS as Gpr).any(|reg| {
                reads >> reg & 1 != 0 && frame(reg) && !names(load, reg) && !names(store, reg)
            })
        }
        _ => false,
    }
}

/// `strays`, which `code` has, with whether it writes through what it loaded from a variable where it
/// puts an address of its frame.
pub(super) fn with_variables(
    code: Code<'_>,
    mut strays: Strays,
    meter: &mut dyn Meter,
) -> Result<Strays, Exhaustion> {
    let program = code.program;
    meter.charge(program.blocks.len() as u64)?;
    let notes = &code.fixpoint.notes;
    let does = |&at: &usize| {
        // A block that is not reached has no note.
        let own = notes[at].strays;
        own.has(Strays::PUTS_ADDRESS) || own.has(Strays::WRITES_LOADED)
    };
    let blocks = (0..program.blocks.len()).filter(does);
    let most: usize = blocks
        .clone()
        .map(|at| program.blocks[at].ops as usize)
        .sum();
    let states = code
        .fixpoint
        .entry
        .iter()
        .map(State::heap_bytes)
        .sum::<u64>();
    meter.hold(states + code.sets.bytes() + (2 * most * size_of::<u32>()) as u64)?;
    let mut put: Vec<u32> = Vec::with_capacity(most);
    let mut through: Vec<u32> = Vec::with_capacity(most);
    let search = search_work(program.sites.len());
    for at in blocks {
        shown::walk(code, at, meter, |index, _, state, pay| {
            let op = &program.ops[index as usize];
            let mut from = None;
            shown::writes(op, |mem, src| {
                let place = transfer::place(state, mem, code.sets).0;
                if !matches!(place, Place::Other | Place::AnyFrame) {
                    return;
                }
                if puts_address(state, mem, src, code.sets) {
                    put.extend(fixed(state, mem, code.sets));
                }
                from = loaded(state, mem);
            });
            let Some(site) = from else {
                return Ok(());
            };
            pay(search)?;
            let load = program.sites.partition_point(|&other| other < site);
            if let Some(Op::Move {
                src: Src::Load(mem),
                ..
            }) = program.ops.get(load)
            {
                through.extend(variable(*mem));
            }
            Ok(())
        })?;
    }
    meter.charge(sort_work(put.len()) + through.len() as u64 * search_work(put.len()))?;
    put.sort_unstable();
    let back = through.iter().any(|at| put.binary_search(at).is_ok());
    strays.add(Strays::CALCULATES, back);
    Ok(strays)
}
