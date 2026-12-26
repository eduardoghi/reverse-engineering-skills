//! The variables that the function clears before it returns.
//!
//! The compiler puts around a function whose variables have strings, interfaces and the like a
//! `finally` of its own, whose body clears them and goes on to the epilogue. One of the program
//! that goes on to the epilogue looks the same and counts too. Each call there takes whole
//! variables, from the address in EAX up to the end of what it clears. So a block given away below
//! one of them does not go past where it starts, and one given away inside does not go past its
//! end. That is [`crate::program::Supposition::CleanupBounds`], since code there that clears a part
//! of a variable, as a field of a record, would show the same too.
//!
//! | The routine | What it clears |
//! |---|---|
//! | [`Extent::Bytes`] | one value of a known size |
//! | [`Extent::Dwords`] | a group of values of four bytes, whose number EDX has |
//! | [`Extent::Type`] | one value of the type whose record EDX has |
//! | [`Extent::Types`] | a group of them, whose number ECX has |
//!
//! A group may be an array or variables side by side, so it is one area, and nothing tells where
//! something starts inside it. A number or a type that is not read leaves only the start.
//!
//! What contradicts the supposition leaves no area at all. It is an area that is over another, or
//! over the block of a record that a routine of the function changes by its type, unless it covers
//! the whole block and takes its type too.

use super::classes::Code;
use super::events::Operand;
use crate::cfg::{ExceptionFrame, FRAME_CONT_UNREACHED, FrameKind, search_work, sort_work};
use crate::dataflow::domain::{EAX, ECX, EDX, Gpr};
use crate::dataflow::hypotheses::HypothesisSet;
use crate::dataflow::solve::{Block, Meter, Program};
use crate::dataflow::state::spend;
use crate::dataflow::transfer::{NO_REG, Op, Segment, Src};
use crate::locate::Exhaustion;
use crate::sorting::{sort_held, sort_room};

/// What a routine of the RTL does to the values at the address in EAX.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Managed {
    Clear(Extent),
    /// It initializes them or adds a reference to each.
    Change(Extent),
    /// It copies to them those at the address in EDX. ECX has the record of the type.
    Copy(Extent),
}

/// How much a [`Managed`] routine takes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Extent {
    Bytes(u8),
    Dwords,
    Type,
    Types,
}

/// The place of the record of a type.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TypeAt {
    /// The dword at this address has the address of the record.
    Cell(u32),
    Record(u32),
}

/// What the record of a type tells.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ManagedType {
    pub size: u32,
    /// A record, or an array, which may be of records.
    pub record: bool,
}

/// The calls of a flow to the [`Managed`] routines, and how to read the types that they take.
#[derive(Clone, Copy)]
pub(crate) struct Managing<'a> {
    /// The address and the routine of each call, sorted.
    pub calls: &'a [(u32, Managed)],
    /// `None` when the image does not tell the type. It searches the sections and the imports of
    /// the image a few times, which [`TYPE_WORK`] pays.
    pub types: &'a dyn Fn(TypeAt) -> Option<ManagedType>,
}

#[cfg(test)]
impl Managing<'_> {
    pub(crate) const NOTHING: Managing<'static> = Managing {
        calls: &[],
        types: &|_| None,
    };
}

/// Work of reading a type.
pub(in crate::dataflow) const TYPE_WORK: u64 = 256;

/// Most operations of an epilogue.
const EPILOGUE: u32 = 8;

/// One call to a [`Managed`] routine, with what the dataflow knows of its registers.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ManagedCall {
    pub op: u32,
    pub routine: Managed,
    /// EAX, ECX and EDX.
    pub regs: [(Operand, HypothesisSet); 3],
}

impl ManagedCall {
    fn reg(&self, reg: Gpr) -> (Operand, HypothesisSet) {
        self.regs[match reg {
            EAX => 0,
            ECX => 1,
            _ => 2,
        }]
    }
}

/// Bytes that the function clears or changes at once.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Area {
    base: i64,
    end: Option<i64>,
    /// The routine clears single values and not a record.
    direct: bool,
}

impl Area {
    /// The end, or that of the first byte when it is not known.
    fn least(&self) -> i64 {
        self.end.unwrap_or(self.base + 1)
    }

    /// Whether what is known of `other` fits in this one.
    fn covers(&self, other: &Area) -> bool {
        match self.end {
            Some(end) => self.base <= other.base && other.least() <= end,
            None => self.base == other.base,
        }
    }
}

/// The areas that the function clears, sorted and apart.
#[derive(Debug, Default)]
pub(crate) struct Cleanup {
    areas: Vec<Area>,
    /// What the places and the sizes of the areas rest on.
    pub hypotheses: HypothesisSet,
}

impl Cleanup {
    /// Reads the calls of `code` in the bodies of `frames` that go on to an epilogue. Charges its
    /// work and its bytes to `meter`, with the `held` ones, before it uses them.
    pub(crate) fn of(
        code: Code<'_>,
        frames: &[ExceptionFrame],
        types: &dyn Fn(TypeAt) -> Option<ManagedType>,
        held: u64,
        meter: &mut dyn Meter,
    ) -> Result<Cleanup, Exhaustion> {
        let calls = code.events.managed();
        let clears = |call: &&ManagedCall| matches!(call.routine, Managed::Clear(_));
        meter.charge(calls.len() as u64)?;
        spend(calls.len() as u64);
        let count = calls.iter().filter(clears).count();
        if count == 0 {
            return Ok(Cleanup::default());
        }
        let program = code.program;
        let bytes = frames.len() * size_of::<(u32, u32)>()
            + program.blocks.len() * size_of::<bool>()
            + count * size_of::<Area>();
        // The bodies and the areas are sorted at different times.
        let sorts = sort_room::<(u32, u32)>(frames.len()).max(sort_room::<Area>(count));
        meter.hold(held + bytes as u64 + sorts)?;
        let finals = finals(program, frames, meter)?;
        let mut cleanup = Cleanup {
            areas: Vec::with_capacity(count),
            hypotheses: HypothesisSet::EMPTY,
        };
        // The calls that do not clear are skipped, and no call is in two bodies.
        meter.charge(finals.len() as u64 * 2 * search_work(calls.len()) + calls.len() as u64)?;
        for (first, last) in finals {
            let before = |op: u32| {
                calls.partition_point(|call| {
                    spend(1);
                    call.op < op
                })
            };
            for call in &calls[before(first)..before(last)] {
                spend(1);
                let Managed::Clear(extent) = call.routine else {
                    continue;
                };
                meter.charge(TYPE_WORK + type_search(program))?;
                if let Some(found) = taken(program, types, call, EAX, extent) {
                    cleanup.areas.push(found.area);
                    cleanup.hypotheses = cleanup.hypotheses.union(found.hypotheses);
                }
            }
        }
        meter.charge(sort_work(cleanup.areas.len()) + cleanup.areas.len() as u64)?;
        if !cleanup.settle() || cleanup.areas.is_empty() {
            return Ok(Cleanup::default());
        }
        meter.charge(calls.len() as u64 * 2 * (TYPE_WORK + type_search(program)))?;
        meter.charge(calls.len() as u64 * 2 * (2 + search_work(cleanup.areas.len())))?;
        for call in calls {
            let (extent, places) = match call.routine {
                Managed::Clear(extent) | Managed::Change(extent) => (extent, &[EAX][..]),
                Managed::Copy(extent) => (extent, &[EAX, EDX][..]),
            };
            for &place in places {
                if let Some(found) = taken(program, types, call, place, extent)
                    && found.record
                    && cleanup.contradicts(&found.area)
                {
                    return Ok(Cleanup::default());
                }
            }
        }
        Ok(cleanup)
    }

    /// Sorts the areas and makes one of those that are the same. `false` when two others are one
    /// over the other.
    fn settle(&mut self) -> bool {
        sort_held(&mut self.areas);
        let mut apart = true;
        self.areas.dedup_by(|next, area| {
            spend(1);
            if next.base == area.base && (area.end.is_none() || next.end == area.end) {
                area.end = next.end;
                area.direct |= next.direct;
                return true;
            }
            apart &= next.base >= area.least();
            false
        });
        apart
    }

    /// Whether some area is over the `block` of a record and is not all of it.
    fn contradicts(&self, block: &Area) -> bool {
        let first = self.areas.partition_point(|area| {
            spend(1);
            area.least() <= block.base
        });
        // The second one that is over the block starts after it, so the search ends there.
        let mut over = self.areas[first..].iter().take_while(|area| {
            spend(1);
            area.base < block.least()
        });
        over.any(|area| area.direct || !area.covers(block))
    }

    /// Where a block that starts at `offset` ends, as far as what the function clears tells.
    pub(super) fn end(&self, offset: i32) -> Option<i64> {
        let offset = i64::from(offset);
        let next = self.areas.partition_point(|area| {
            spend(1);
            area.base <= offset
        });
        let inside = next.checked_sub(1).and_then(|at| self.areas[at].end);
        inside
            .filter(|&end| offset < end)
            .or_else(|| Some(self.areas.get(next)?.base))
    }

    pub(in crate::dataflow) fn len(&self) -> usize {
        self.areas.len()
    }

    pub(in crate::dataflow) fn heap_bytes(&self) -> u64 {
        (self.areas.capacity() * size_of::<Area>()) as u64
    }

    /// Areas that a test chooses, sorted and apart.
    #[cfg(test)]
    pub(crate) fn chosen(areas: &[(i32, i32)], hypotheses: HypothesisSet) -> Cleanup {
        let area = |&(base, end): &(i32, i32)| Area {
            base: base.into(),
            end: Some(end.into()),
            direct: true,
        };
        Cleanup {
            areas: areas.iter().map(area).collect(),
            hypotheses,
        }
    }
}

/// The first and the last operation of each `finally` that goes on to an epilogue in a straight
/// line. Each block is in one of them at most.
fn finals(
    program: &Program,
    frames: &[ExceptionFrame],
    meter: &mut dyn Meter,
) -> Result<Vec<(u32, u32)>, Exhaustion> {
    let start_of = |rva: u32| {
        let start = |block: &Block| program.sites.get(block.first_op as usize);
        let at = program.blocks.partition_point(|block| {
            spend(1);
            start(block).is_some_and(|&start| start < rva)
        });
        (start(program.blocks.get(at)?) == Some(&rva)).then_some(at)
    };
    let search = search_work(program.blocks.len());
    meter.charge(frames.len() as u64 * (1 + search + u64::from(EPILOGUE)))?;
    let mut bodies: Vec<(u32, u32)> = Vec::with_capacity(frames.len());
    for frame in frames {
        spend(1);
        if frame.kind == FrameKind::Finally
            && frame.flags & FRAME_CONT_UNREACHED == 0
            && start_of(frame.cont_rva).is_some_and(|at| epilogue(program, at))
        {
            bodies.push((frame.body_rva, frame.terminal_rva));
        }
    }
    meter.charge(sort_work(bodies.len()) + bodies.len() as u64 * (1 + search))?;
    sort_held(&mut bodies);
    meter.charge(program.blocks.len() as u64)?;
    spend(program.blocks.len() as u64);
    let mut seen = vec![false; program.blocks.len()];
    let mut finals = 0;
    // A line goes only to higher blocks, so what an earlier body meets already has its answer.
    for at in (0..bodies.len()).rev() {
        let (body, terminal) = bodies[at];
        if let Some(line) = start_of(body)
            .map(|first| line(program, first, terminal, &mut seen, meter))
            .transpose()?
            .flatten()
        {
            finals += 1;
            let to = bodies.len() - finals;
            bodies[to] = line;
        }
    }
    bodies.drain(..bodies.len() - finals);
    Ok(bodies)
}

/// Whether the block only brings back registers, takes the result and returns.
fn epilogue(program: &Program, block: usize) -> bool {
    let block = &program.blocks[block];
    let ops = program.ops(block);
    let Some((last, rest)) = ops.split_last().filter(|_| block.ops <= EPILOGUE) else {
        return false;
    };
    spend(u64::from(block.ops));
    let restores = |op: &Op| {
        matches!(
            op,
            Op::Pop { store: None, .. } | Op::Move { .. } | Op::Extend { .. } | Op::Leave
        )
    };
    matches!(last, Op::Ret { .. }) && rest.iter().all(restores)
}

/// The operations from the block `first` to the one that ends at `terminal`, when each block goes
/// only to the next one. `None` too when a block was `seen` before.
fn line(
    program: &Program,
    first: usize,
    terminal: u32,
    seen: &mut [bool],
    meter: &mut dyn Meter,
) -> Result<Option<(u32, u32)>, Exhaustion> {
    let start = program.blocks[first].first_op;
    for (at, block) in program.blocks.iter().enumerate().skip(first) {
        meter.charge(1)?;
        spend(1);
        if std::mem::replace(&mut seen[at], true) {
            break;
        }
        let Some(last) = (block.first_op + block.ops).checked_sub(1) else {
            break;
        };
        if program.sites[last as usize] == terminal {
            return Ok(Some((start, last)));
        }
        let next = [(at as u32 + 1, false)];
        let succs = program.succs(block).iter();
        if !succs.map(|succ| (succ.target, succ.exceptional)).eq(next) {
            break;
        }
    }
    Ok(None)
}

/// Work of the search of [`type_of`].
fn type_search(program: &Program) -> u64 {
    search_work(program.sites.len())
}

/// The record of the type that `operand` is.
fn type_of(
    program: &Program,
    types: &dyn Fn(TypeAt) -> Option<ManagedType>,
    operand: Operand,
) -> Option<ManagedType> {
    match operand {
        Operand::Number(address) => types(TypeAt::Record(address)),
        Operand::Loaded(site) => {
            let op = program.sites.binary_search_by(|one| {
                spend(1);
                one.cmp(&site)
            });
            let Op::Move {
                src: Src::Load(mem),
                ..
            } = program.ops[op.ok()?]
            else {
                return None;
            };
            let fixed = (mem.base, mem.index, mem.bit) == (NO_REG, NO_REG, NO_REG)
                && mem.segment == Segment::Flat;
            fixed.then(|| types(TypeAt::Cell(mem.disp)))?
        }
        Operand::Frame(_) | Operand::Unknown => None,
    }
}

/// The bytes that a call takes at one address.
struct Taken {
    area: Area,
    /// They are of a record, or of a group of them.
    record: bool,
    hypotheses: HypothesisSet,
}

/// What `call` takes at the address that it has in `place`. `None` when the address is not known
/// or the call takes nothing.
fn taken(
    program: &Program,
    types: &dyn Fn(TypeAt) -> Option<ManagedType>,
    call: &ManagedCall,
    place: Gpr,
    extent: Extent,
) -> Option<Taken> {
    let (Operand::Frame(base), mut hypotheses) = call.reg(place) else {
        return None;
    };
    let mut number = |reg: Gpr| {
        let (operand, on) = call.reg(reg);
        hypotheses = hypotheses.union(on);
        operand
    };
    let count = |operand: Operand| match operand {
        Operand::Number(number) => Some(i64::from(number)),
        _ => None,
    };
    let (size, direct, record) = match extent {
        Extent::Bytes(bytes) => (Some(i64::from(bytes)), true, false),
        Extent::Dwords => (count(number(EDX)).map(|count| 4 * count), true, false),
        Extent::Type | Extent::Types => {
            let copies = matches!(call.routine, Managed::Copy(_));
            let found = type_of(program, types, number(if copies { ECX } else { EDX }));
            // The number of a copy is in the stack, and is one at least.
            let count = match extent == Extent::Type || copies {
                true => Some(1),
                false => count(number(ECX)),
            };
            let size = found.zip(count);
            let size = size.and_then(|(found, count)| i64::from(found.size).checked_mul(count));
            // A group of a type that is not read may be of strings.
            let record = found.map_or(extent == Extent::Type, |found| found.record);
            (size, found.is_some() && !record, record)
        }
    };
    if size == Some(0) {
        return None;
    }
    let base = i64::from(base);
    let end = size.and_then(|size| base.checked_add(size));
    Some(Taken {
        area: Area { base, end, direct },
        record,
        hypotheses,
    })
}
