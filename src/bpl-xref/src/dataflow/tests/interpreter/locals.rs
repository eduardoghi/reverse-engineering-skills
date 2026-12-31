//! The definitions of the stack positions against concrete executions.
//!
//! The executions are those of [`super::exposure`]. At each load that the pass answers, one of
//! the definitions ran after every change of the four bytes, and the last of them left what is
//! there. The executions follow where each register got its value from, through the stack, and that
//! is one of the leaves. Two registers that hold loads of one position with the same only
//! definition are equal.

use super::super::exposure::Solution;
use super::super::locals::locals_in;
use super::exposure::{Lapse, OFFSETS, Run, Writer};
use super::*;
use crate::Va;
use crate::dataflow::defs::{self, Asked, DefSite};
use crate::dataflow::frame::solve::{Leaf, Local, LocalSite, Rest, StoredFrom};
use crate::dataflow::points::Located;
use crate::dataflow::transfer::{BinOp, Op, Src, View};
use crate::program::Supposition;
use crate::x86::FlowControl;
use std::collections::HashMap;

/// What was seen, to know that the test tests something.
#[derive(Debug, Default)]
pub(super) struct Seen {
    pub loads: u64,
    /// Loads whose value a definition tells, and those with more than one definition.
    pub stored: u64,
    pub few: u64,
    pub leaves: u64,
    /// Leaves that are a position, and those of a position that is not the one of the load.
    pub places: u64,
    pub moved: u64,
    pub pairs: u64,
    /// Loads that rest on each name.
    pub names: [u64; 4],
}

/// What the passes say of a program.
pub(super) struct Known {
    locals: Vec<Option<Local>>,
    /// The only definition of each register before each operation, with what it rests on.
    regs: Vec<[Option<(DefSite, HypothesisSet)>; GPRS]>,
    /// Whether each operation is a load of a whole register.
    whole: Vec<bool>,
    /// The operation at each address.
    sites: HashMap<Va, usize>,
}

impl Known {
    pub(super) fn of(solution: &Solution<'_>) -> Self {
        let program = &solution.sample.program;
        let (mut located, mut asked) = (Vec::new(), Vec::new());
        for (block, one) in (0..).zip(&program.blocks) {
            for op in 0..one.ops {
                asked.extend((0..GPRS as Gpr).map(|reg| Asked {
                    point: located.len() as u32,
                    after: false,
                    reg,
                }));
                located.push(Located::Start {
                    block,
                    op,
                    control: FlowControl::Next,
                });
            }
        }
        let mut found = vec![None; asked.len()];
        defs::solve_definitions(
            program,
            &program.summaries,
            0,
            VisitOrder::ReversePostorder,
            &located,
            &asked,
            &mut found,
            &mut Unmetered,
        )
        .expect("unmetered");
        let single = |found: &Option<defs::Defined>| {
            let found = found.as_ref()?;
            Some((found.definitions.single()?, found.values))
        };
        let regs = found.chunks(GPRS);
        let every: Vec<u32> = (0..program.ops.len() as u32).collect();
        let sites = program.sites.iter().enumerate();
        Known {
            locals: locals_in(solution, &every, &mut Unmetered)
                .into_iter()
                .map(|local| local.map(Result::unwrap))
                .collect(),
            regs: regs
                .map(|regs| std::array::from_fn(|reg| single(&regs[reg])))
                .collect(),
            whole: program.ops.iter().map(whole).collect(),
            sites: sites.map(|(op, &site)| (Va(site.into()), op)).collect(),
        }
    }
}

fn whole(op: &Op) -> bool {
    matches!(op, Op::Move { dst, src: Src::Load(_) } if dst.part == Part::Full)
}

/// Where a value was before it went through the stack.
#[derive(Clone, Copy, Debug)]
struct Came {
    leaf: Leaf,
    /// What was there, none until the first load of a byte that nobody wrote.
    value: Option<u32>,
    /// How many loads it went through.
    loads: u32,
}

/// Where what each register has came from, none when a load of it has no answer.
type Held = [Option<Came>; GPRS];

/// What ran in an execution. The moments are those of [`Run`].
pub(super) struct Track {
    /// The last time of each operation, with the registers before it.
    ran: HashMap<usize, (u32, [u32; GPRS], Held)>,
    /// The last start of each handler.
    handlers: HashMap<Va, u32>,
    held: Held,
    /// What the next operation loads, none unless it is a load of a position.
    loaded: Option<Option<Came>>,
}

impl Track {
    pub(super) fn new(run: &Run) -> Self {
        Track {
            ran: HashMap::new(),
            handlers: HashMap::new(),
            held: Self::defined(run, DefSite::Entry),
            loaded: None,
        }
    }

    /// Each register with what it got at `site`.
    fn defined(run: &Run, site: impl Fn(Gpr) -> DefSite) -> Held {
        std::array::from_fn(|reg| {
            Some(Came {
                leaf: Leaf::Register(site(reg as Gpr)),
                value: Some(run.machine.regs[reg]),
                loads: 0,
            })
        })
    }

    pub(super) fn starts(&mut self, op: usize, run: &Run) {
        self.ran.insert(op, (run.now, run.machine.regs, self.held));
    }

    pub(super) fn ends(&mut self, program: &Program, op: usize, run: &Run) {
        let site = Va(program.sites[op].into());
        let new = Self::defined(run, |reg| DefSite::Operation(site, reg));
        let old = self.held;
        let written = match program.ops[op] {
            Op::Call { summary } => {
                let summary = &program.summaries[summary as usize];
                let preserved = summary.preserved.iter();
                let kept = preserved.fold(0, |kept, (reg, _)| kept | 1 << reg);
                (summary.clobbers.0 | summary.result.0) as u8 | 1 << ESP | !kept
            }
            // These test the register.
            Op::Binary {
                op: BinOp::And | BinOp::Or,
                dst,
                src,
            } if src == Src::Reg(dst) => 0,
            ref op => op.written(),
        };
        for reg in (0..GPRS).filter(|reg| written & 1 << reg != 0) {
            self.held[reg] = new[reg];
        }
        let full = |view: View| view.part == Part::Full;
        let at = |view: View| usize::from(view.reg);
        match program.ops[op] {
            Op::Move {
                dst,
                src: Src::Reg(src),
            } if full(dst) && full(src) => self.held[at(dst)] = old[at(src)],
            Op::Xchg { a, b } if full(a) && full(b) => {
                self.held[at(a)] = old[at(b)];
                self.held[at(b)] = old[at(a)];
            }
            Op::Move {
                dst,
                src: Src::Load(_),
            }
            | Op::Pop { dst: Some(dst), .. }
                if full(dst) && dst.reg != ESP =>
            {
                if let Some(loaded) = self.loaded {
                    self.held[at(dst)] = loaded.map(|came| Came {
                        value: came.value.or(Some(run.machine.regs[at(dst)])),
                        ..came
                    });
                }
            }
            _ => {}
        }
    }

    pub(super) fn handler(&mut self, site: Va, run: &Run) {
        self.handlers.insert(site, run.now);
        self.held = Self::defined(run, |reg| DefSite::HandlerEntry(site, reg));
    }

    /// Whether `op`, the next operation, finds what `known` says. `Some(None)` when a hypothesis
    /// among `broken` is false, and otherwise what was.
    pub(super) fn check(
        &mut self,
        known: &Known,
        op: usize,
        run: &Run,
        broken: HypothesisSet,
        seen: &mut Seen,
    ) -> Result<Option<Option<Lapse>>, String> {
        self.pairs(known, op, run, broken, seen)?;
        self.loaded = known.locals[op].map(|_| None);
        let Some(local) = known.locals[op].filter(|local| !local.sites.is_unknown()) else {
            return Ok(None);
        };
        let first = i64::from(local.position) - OFFSETS.start;
        let Some(changes) = usize::try_from(first)
            .ok()
            .and_then(|first| run.changes.get(first..first + 4))
        else {
            return Ok(None);
        };
        let excused = |rest: &Rest| rest.hypotheses.iter().any(|one| broken.contains(one));
        let rest = &local.sites.rest;
        let (last, by) = *changes.iter().max_by_key(|(at, _)| *at).unwrap();
        let time = |site: LocalSite| match site {
            LocalSite::Initial => run.taken[first as usize..][..4].iter().copied().max(),
            LocalSite::Argument => Some(0),
            LocalSite::HandlerEntry(va) => self.handlers.get(&va).copied(),
            LocalSite::Stored(va, _) | LocalSite::Touched(va) => {
                self.ran.get(&known.sites[&va]).map(|&(at, ..)| at)
            }
            LocalSite::Left(va, _) | LocalSite::Cut(va, _) | LocalSite::Lost(va) => {
                let site = known.sites[&Va(va.into())];
                self.ran.get(&site).map(|&(at, ..)| at)
            }
        };
        let sites = local
            .sites
            .iter()
            .filter_map(|site| Some((time(site)?, site)));
        let newest = sites.max_by_key(|&(at, _)| at);
        let Some((_, site)) = newest.filter(|&(at, _)| at >= last) else {
            if excused(rest) {
                return Ok(Some(None));
            }
            let needed = match by {
                Some(
                    Writer::Push
                    | Writer::Callee { placed: false }
                    | Writer::Record { placed: false },
                ) => Some((Supposition::StackBelowLocals, Lapse::Below)),
                Some(Writer::Beyond) => Some((Supposition::CleanupBounds, Lapse::Cleared)),
                Some(Writer::Moved) => Some((Supposition::UpwardBlocks, Lapse::Block)),
                _ => None,
            };
            if let Some((_, lapse)) = needed.filter(|&(name, _)| rest.program.contains(name)) {
                return Ok(Some(Some(lapse)));
            }
            return Err(format!(
                "{by:?} changed {} at {last}, {local:?}",
                local.position
            ));
        };
        seen.loads += 1;
        seen.few += u64::from(local.sites.single().is_none());
        for (count, name) in seen.names.iter_mut().zip([
            Supposition::PrivateLocals,
            Supposition::UpwardBlocks,
            Supposition::StackBelowLocals,
            Supposition::CleanupBounds,
        ]) {
            *count += u64::from(rest.program.contains(name));
        }
        let address = run.machine.entry_esp().wrapping_add_signed(local.position);
        let bytes = (0..4).map(|byte| run.machine.memory.get(&address.wrapping_add(byte)));
        let value = bytes.collect::<Option<Vec<_>>>().map(|bytes| {
            let bytes = bytes.iter().rev();
            bytes.fold(0, |value, byte| value << 8 | u32::from(byte.value))
        });
        let mut came = Some(Came {
            leaf: Leaf::Local(site),
            value,
            loads: 0,
        });
        if let LocalSite::Stored(va, from) = site {
            let (_, regs, held) = self.ran[&known.sites[&va]];
            let stored = match from {
                StoredFrom::Register(reg) => {
                    came = held[usize::from(reg)];
                    Some(regs[usize::from(reg)])
                }
                StoredFrom::Constant(value) => Some(value),
                StoredFrom::Memory => None,
            };
            if stored.is_some_and(|stored| Some(stored) != value) {
                // The store itself was elsewhere.
                if excused(rest) {
                    return Ok(Some(None));
                }
                return Err(format!("{value:x?} is not {stored:x?}, {local:?}"));
            }
            seen.stored += 1;
        }
        let came = came.map(|came| Came {
            loads: came.loads + 1,
            ..came
        });
        self.loaded = Some(came);
        let leaves = local.leaves.unwrap();
        if leaves.is_unknown() {
            return Ok(None);
        }
        let Some(came) = came else {
            return Err(format!("nothing followed the value of {local:?}"));
        };
        if came.loads > 1 && !leaves.rest.moved {
            return Err(format!("{came:x?} is of another place, {local:?}"));
        }
        if came.value == value && leaves.iter().any(|leaf| leaf == came.leaf) {
            seen.leaves += 1;
            seen.moved += u64::from(came.loads > 1);
            seen.places += u64::from(came.loads > 1 && matches!(came.leaf, Leaf::Local(_)));
            return Ok(None);
        }
        if excused(&leaves.rest) {
            return Ok(Some(None));
        }
        Err(format!("{value:x?} is of {came:x?}, {local:?}"))
    }

    /// Two loads of one position with the same only definition give the same value.
    fn pairs(
        &self,
        known: &Known,
        op: usize,
        run: &Run,
        broken: HypothesisSet,
        seen: &mut Seen,
    ) -> Result<(), String> {
        let load = |reg: usize| {
            let (site, values) = known.regs[op][reg]?;
            let DefSite::Operation(va, _) = site else {
                return None;
            };
            let at = known.sites[&va];
            let local = known.locals[at].as_ref()?;
            let rests = local.sites.rest.hypotheses.union(values);
            let holds = !rests.iter().any(|one| broken.contains(one));
            let single = local.sites.single().filter(|_| holds && known.whole[at])?;
            Some((local.position, single, at))
        };
        let loads: [_; GPRS] = std::array::from_fn(load);
        for one in 0..GPRS {
            for other in 0..one {
                let (Some(a), Some(b)) = (loads[one], loads[other]) else {
                    continue;
                };
                if (a.0, a.1) != (b.0, b.1) || a.2 == b.2 {
                    continue;
                }
                seen.pairs += 1;
                let [one, other] = [one, other].map(|reg| run.machine.regs[reg]);
                if one != other {
                    return Err(format!("{one:#x} and {other:#x} from {a:?} and {b:?}"));
                }
            }
        }
        Ok(())
    }
}
