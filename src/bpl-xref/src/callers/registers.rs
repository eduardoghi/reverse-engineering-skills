//! The calls through a register that enter a function.
//!
//! No relocation shows an address that the code computes, and a closed list supposes that none
//! enters the function. The code that was read to close the list can deny that, when one of its
//! calls goes through a register, or through a place of its frame, that has the start of the
//! function or an address past it, there or in a caller. A value that was in memory for a while
//! before the call is followed back to the register that had it ([`super::kept`]). A session reads
//! each function once, for every list that it is in.

use std::ops::Range;

use super::kept::{Room, called_from_memory};
use super::{CallerSession, Inside, OpenCause, Stop, exact, parent_exhaustion};
use crate::analysis::{Analysis, AnalysisError, FlowRefusal};
use crate::cfg::{CfgResource, QuotaKind, search_work};
use crate::claim::FlowDoubt;
use crate::dataflow::DegradeCause;
use crate::locate::Exhaustion;
use crate::semantics::ops::{EAX, EBP, EBX, ECX, EDI, EDX, ESI, ESP, Gpr, NO_REG};
use crate::sorting::sort_held;
use crate::values::{Evidence, Location, Point, Value, ValueQuery};
use crate::{Budget, PeView, Result, Rva, Va};

/// The instructions of the functions whose registers are read for one list. When a function is left
/// out by them and no other opens the list, the list is refused.
pub(super) const READ_INSTRUCTIONS: u32 = 4096;

/// The registers in the order of their numbers in an instruction.
const NUMBERED: [Gpr; 8] = [EAX, ECX, EDX, EBX, ESP, EBP, ESI, EDI];

/// The base of an address by ESP in its last byte.
const ESP_BASE: u8 = 4;

/// Bytes charged for one function that was read, as for a kept answer.
const REGISTERS_ENTRY: u64 = 2 * size_of::<(Va, Registers)>() as u64;

/// The calls through a register of one function.
#[derive(Clone, Copy, Default)]
pub(super) struct Registers {
    /// The part of the addresses known that is of this function, in order.
    first: u32,
    last: u32,
    /// The instructions of the function, 0 when it has no such call.
    size: u32,
    /// From the first to past the last of the bytes of its flow, when that is exact.
    from: u32,
    to: u32,
    /// Whether one of its calls is taken for one to any address. That is one through the stack by
    /// ESP, since what is there often rests on what a routine called before gives back, and one
    /// of a function whose values are not stated for what it does with its stack.
    to_any: bool,
    /// What left some of them unread.
    cut: Option<Exhaustion>,
}

/// The calls through a register that may enter some functions, which are given by their places.
#[derive(Default)]
pub(crate) struct Near {
    /// The function that each address is of, or a caller of it, in order.
    pub into: Vec<(u32, Va)>,
    /// The functions whose lists have a call to each of the same addresses, in order.
    pub from: Vec<(Va, u32)>,
}

/// The quota that ended a search apart from the errors that end the run.
fn told<T>(
    found: std::result::Result<T, Stop>,
) -> std::result::Result<std::result::Result<T, Exhaustion>, AnalysisError> {
    match found {
        Ok(found) => Ok(Ok(found)),
        Err(Stop::Quota(cause)) => Ok(Err(cause)),
        Err(Stop::Failed(error)) => Err(error),
    }
}

impl Analysis<'_, '_> {
    /// Whether `function`, or one of its callers from `first` on, has a call through a register that
    /// enters it, or that enters a caller past its start and goes on to the branch, on every way
    /// and by the code alone. A value that a routine called before gives back only under a
    /// hypothesis does not count, but for one in the stack by ESP, which is not read. A quota that
    /// leaves some of them unread stops the search, unless another one calls it.
    pub(super) fn calls_by_register(
        &mut self,
        session: &mut CallerSession,
        function: Va,
        first: usize,
    ) -> std::result::Result<bool, Stop> {
        let count = session.callers.len() - first;
        let budget = self.budget();
        let mut starts: Vec<Va> = Vec::new();
        budget.allocate(&mut starts, count + 1)?;
        budget.sort(count + 1)?;
        starts.push(function);
        starts.extend(
            session.callers[first..]
                .iter()
                .map(|caller| caller.function),
        );
        crate::sorting::sort_by_key(&mut starts, budget, |&start| start)?;
        starts.dedup();
        let mut left = READ_INSTRUCTIONS;
        let mut cut = None;
        let mut ways: Vec<Inside> = Vec::new();
        let mut bodies: Vec<(Va, Registers)> = Vec::new();
        budget.allocate(&mut bodies, starts.len())?;
        for start in starts {
            let read = self.registers_of(session, start, start == function)?;
            // Whether it was read for another list changes nothing here.
            match left.checked_sub(read.size) {
                Some(rest) => left = rest,
                None => {
                    cut = Some(Exhaustion::Cfg(CfgResource::Instructions));
                    continue;
                }
            }
            let aims = &session.aims[read.first as usize..read.last as usize];
            let budget = self.budget();
            budget.work(search_work(aims.len()) + aims.len() as u64)?;
            if read.to_any || aims.binary_search(&function).is_ok() {
                return Ok(true);
            }
            let cause = OpenCause::CalledByRegister;
            for &at in aims {
                let way = Inside {
                    cause,
                    at,
                    into: at,
                    from: None,
                    cut: None,
                };
                budget.push(&mut ways, way)?;
            }
            bodies.push((start, read));
            cut = cut.or(read.cut);
        }
        for (start, read) in bodies {
            let last = session.callers.len();
            if self.is_entered_past(session, (function, first..last), (start, read), &ways)? {
                return Ok(true);
            }
        }
        cut.map_or(Ok(false), |cause| Err(Stop::Quota(cause)))
    }

    /// The calls through a register that may enter one of `functions`, among those of the functions
    /// that were read for the list of any of them. Each has a closed list, so all of those were.
    pub(crate) fn calls_near(
        &mut self,
        functions: &[Va],
    ) -> std::result::Result<std::result::Result<Near, Exhaustion>, AnalysisError> {
        let mut session = std::mem::take(&mut self.callers);
        let found = self.find_near(&mut session, functions);
        self.callers = session;
        told(found)
    }

    fn find_near(
        &mut self,
        session: &mut CallerSession,
        functions: &[Va],
    ) -> std::result::Result<Near, Stop> {
        let mut near = Near::default();
        if session.aims.is_empty() {
            return Ok(near);
        }
        let budget = self.budget();
        let mut aims: Vec<Va> = Vec::new();
        budget.allocate(&mut aims, session.aims.len())?;
        aims.extend_from_slice(&session.aims);
        budget.sort(aims.len())?;
        sort_held(&mut aims);
        aims.dedup();
        let base = self.image().image_base().0;
        let mut starts: Vec<Va> = Vec::new();
        for (at, &function) in functions.iter().enumerate() {
            self.readers(session, function, &mut starts)?;
            for &start in &starts {
                let read = self.registers_of(session, start, start == function)?;
                let body = Va(base + u64::from(read.from))..Va(base + u64::from(read.to));
                let budget = self.budget();
                budget.work(2 * search_work(aims.len()))?;
                if start == function && aims.binary_search(&function).is_ok() {
                    budget.push(&mut near.into, (at as u32, function))?;
                }
                let first = aims.partition_point(|&aim| aim < body.start);
                for &aim in aims[first..].iter().take_while(|&&aim| aim < body.end) {
                    budget.work(1)?;
                    if aim != start {
                        budget.push(&mut near.into, (at as u32, aim))?;
                    }
                }
            }
        }
        if near.into.is_empty() {
            return Ok(near);
        }
        let budget = self.budget();
        budget.sort(near.into.len())?;
        sort_held(&mut near.into);
        near.into.dedup();
        aims.clear();
        aims.extend(near.into.iter().map(|&(_, aim)| aim));
        budget.sort(aims.len())?;
        sort_held(&mut aims);
        aims.dedup();
        for (at, &function) in functions.iter().enumerate() {
            self.readers(session, function, &mut starts)?;
            for &start in &starts {
                let read = self.registers_of(session, start, start == function)?;
                let own = &session.aims[read.first as usize..read.last as usize];
                let budget = self.budget();
                budget.work(own.len() as u64 * search_work(aims.len()))?;
                for &aim in own.iter().filter(|aim| aims.binary_search(aim).is_ok()) {
                    budget.push(&mut near.from, (aim, at as u32))?;
                }
            }
        }
        let budget = self.budget();
        budget.sort(near.from.len())?;
        sort_held(&mut near.from);
        near.from.dedup();
        Ok(near)
    }

    /// Whether a call to `aim` enters `function`, as in [`Analysis::calls_by_register`].
    pub(crate) fn is_entered_at(
        &mut self,
        function: Va,
        aim: Va,
    ) -> std::result::Result<std::result::Result<bool, Exhaustion>, AnalysisError> {
        let mut session = std::mem::take(&mut self.callers);
        let found = self.enters(&mut session, function, aim);
        self.callers = session;
        told(found)
    }

    fn enters(
        &mut self,
        session: &mut CallerSession,
        function: Va,
        aim: Va,
    ) -> std::result::Result<bool, Stop> {
        if aim == function {
            return Ok(true);
        }
        let way = Inside {
            cause: OpenCause::CalledByRegister,
            at: aim,
            into: aim,
            from: None,
            cut: None,
        };
        let mut starts: Vec<Va> = Vec::new();
        self.readers(session, function, &mut starts)?;
        for &start in &starts {
            let read = self.registers_of(session, start, start == function)?;
            let set = self.callers_in(session, function)?;
            let list = (function, set.first..set.first + set.len);
            if self.is_entered_past(session, list, (start, read), &[way])? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Puts in `starts` the functions that were read for the list of `function`, itself and its
    /// callers.
    fn readers(
        &mut self,
        session: &mut CallerSession,
        function: Va,
        starts: &mut Vec<Va>,
    ) -> std::result::Result<(), Stop> {
        let set = self.callers_in(session, function)?;
        let budget = self.budget();
        starts.clear();
        budget.allocate(starts, set.len + 1)?;
        budget.sort(set.len + 1)?;
        starts.push(function);
        let callers = &session.callers[set.first..set.first + set.len];
        starts.extend(callers.iter().map(|caller| caller.function));
        sort_held(starts);
        starts.dedup();
        Ok(())
    }

    /// Whether one of `ways` enters the function at `start` past it, which is `function`, or goes
    /// on there to a branch to it.
    fn is_entered_past(
        &mut self,
        session: &CallerSession,
        (function, callers): (Va, Range<usize>),
        (start, read): (Va, Registers),
        ways: &[Inside],
    ) -> std::result::Result<bool, Stop> {
        let base = self.image().image_base().0;
        let body = Va(base + u64::from(read.from))..Va(base + u64::from(read.to));
        self.budget().work(ways.len() as u64)?;
        let is_near = |way: &&Inside| way.at != start && body.contains(&way.at);
        if !ways.iter().any(|way| is_near(&way)) {
            return Ok(false);
        }
        let mut inside: Vec<Inside> = Vec::new();
        self.with_exact_flow(start, |_, flow, cfg| {
            let flow = exact(flow)?;
            let budget = cfg.parent_mut();
            let starts = flow.block_starts();
            for way in ways.iter().filter(is_near) {
                budget.work(search_work(starts.len()))?;
                let at = (way.at.0 - base) as u32;
                let block = starts.partition_point(|&one| one <= at).checked_sub(1);
                let holds = block.is_some_and(|block| {
                    let block = &flow.blocks[block];
                    at - block.start_rva < u32::from(block.len)
                });
                if holds {
                    budget.push(&mut inside, *way)?;
                }
            }
            Ok::<_, Stop>(())
        })??;
        if start == function {
            return Ok(!inside.is_empty());
        }
        let callers = &session.callers[callers];
        self.budget().work(callers.len() as u64)?;
        for caller in callers.iter().filter(|caller| caller.function == start) {
            if self.leads_to(&inside, start, caller.site, &[])?.is_some() {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// What the calls through a register of the function at `start` go to, which is read the first
    /// time. One that is too long for any list is not. Only a function of a list itself, and no
    /// caller, `may_be_weak`.
    fn registers_of(
        &mut self,
        session: &mut CallerSession,
        start: Va,
        may_be_weak: bool,
    ) -> std::result::Result<Registers, Stop> {
        self.budget().work(search_work(session.registers.len()))?;
        if let Some(&read) = session.registers.get(&start) {
            return Ok(read);
        }
        let mut read = Registers::default();
        let mut queries: Vec<ValueQuery> = Vec::new();
        // What each answer has added to it.
        let mut added: Vec<u32> = Vec::new();
        let image = self.image();
        let first = session.aims.len();
        self.with_exact_flow(start, |_, flow, cfg| {
            let flow = match flow {
                // What such a flow lacks is in no list, but a quota that weakened it is told.
                Err(FlowRefusal::Doubt(FlowDoubt::Weak(weakness))) if may_be_weak => {
                    read.cut = weakness.limit();
                    return Ok(());
                }
                flow => exact(flow)?,
            };
            let budget = cfg.parent_mut();
            budget.work(flow.calls.len() as u64)?;
            if let (Some(first), Some(last)) = (flow.blocks.first(), flow.blocks.last()) {
                (read.from, read.to) = (first.start_rva, last.start_rva + u32::from(last.len));
            }
            let query = |at: u32, location| ValueQuery {
                function: start,
                point: Point::Before(Va(image.image_base().0 + u64::from(at))),
                location,
            };
            let (mut kept, mut room) = (Vec::new(), Room::default());
            let mut calls = flow
                .calls
                .iter()
                .filter(|call| !call.target_known)
                .peekable();
            while let Some(call) = calls.next() {
                cfg.parent_mut().work(search_work(flow.blocks.len()))?;
                let starts = flow.block_starts();
                let next = starts.partition_point(|&start| start <= call.site_rva);
                let end = starts.get(next).map_or(u32::MAX, |&start| start);
                let mut last = call.site_rva;
                while let Some(call) = calls.next_if(|call| call.site_rva < end) {
                    cfg.parent_mut().work(1)?;
                    last = call.site_rva;
                }
                // Nothing of a block is before a call that starts it.
                if let Some(at) = next.checked_sub(1)
                    && last != starts.get(at).copied().unwrap_or(last)
                {
                    let block = (&flow.blocks[at], last);
                    called_from_memory(image, flow, block, &mut room, cfg, &mut kept)?;
                }
            }
            let budget = cfg.parent_mut();
            for one in kept {
                if one.reg == NO_REG {
                    budget.push(&mut session.aims, Va(u64::from(one.added)))?;
                    continue;
                }
                budget.push(&mut queries, query(one.at, Location::Reg(one.reg)))?;
                budget.push(&mut added, one.added)?;
                read.size = flow.metrics.instructions;
            }
            for call in flow.calls.iter().filter(|call| !call.target_known) {
                let site = Rva(call.site_rva);
                let location = match called_through(image, site, budget)? {
                    Some(Through::Known(location)) => location,
                    Some(Through::Stack) => {
                        read.to_any = true;
                        continue;
                    }
                    None => continue,
                };
                budget.push(&mut queries, query(site.0, location))?;
                read.size = flow.metrics.instructions;
            }
            Ok::<_, Stop>(())
        })??;
        if read.size > READ_INSTRUCTIONS {
            queries.clear();
        }
        let values = self.values(&queries)?;
        let budget = self.budget();
        budget.work(queries.len() as u64)?;
        // Those that were in memory come first.
        let added = added.into_iter().chain(std::iter::repeat(0));
        for (answer, added) in values.answers.iter().zip(added) {
            match answer.evidence() {
                Evidence::Proven { hypotheses, .. } if hypotheses.is_empty() => {}
                Evidence::Incomplete(cause) => {
                    read.cut.get_or_insert(cause);
                    continue;
                }
                Evidence::Degraded(DegradeCause::Flow(weakness)) => {
                    read.cut = read.cut.or(weakness.limit());
                    continue;
                }
                Evidence::Degraded(
                    DegradeCause::ReturnsElsewhere
                    | DegradeCause::ReturnKept
                    | DegradeCause::FrameLost,
                ) => {
                    read.to_any = true;
                    continue;
                }
                // The code itself leaves the others without a value, and no quota.
                _ => continue,
            }
            let aim = match answer.assert() {
                Some(Value::Const(value)) => Va(u64::from(*value)),
                Some(Value::Symbol(symbol)) => symbol.va,
                _ => continue,
            };
            let aim = Va(u64::from((aim.0 as u32).wrapping_add(added)));
            budget.push(&mut session.aims, aim)?;
        }
        budget.sort(session.aims.len() - first)?;
        sort_held(&mut session.aims[first..]);
        (read.first, read.last) = (first as u32, session.aims.len() as u32);
        // Another quota than those of one flow may not end the next reading.
        let stands = read
            .cut
            .is_none_or(|cause| cause.kind() == QuotaKind::PerOperation);
        if stands && budget.reserve(REGISTERS_ENTRY).is_ok() {
            session.registers.insert(start, read);
        }
        Ok(read)
    }
}

/// What a call goes through.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Through {
    /// A register, or a place of the frame by EBP.
    Known(Location),
    /// A place of the stack by ESP.
    Stack,
}

/// What the call at `site` goes through, `None` when it is another call.
fn called_through(image: &PeView<'_>, site: Rva, budget: &mut Budget) -> Result<Option<Through>> {
    // The end of a section can cut what is not such a call. A quota is told.
    let mut read = |at: Rva, size: u32| match image.read(at, size, budget) {
        Err(error) if parent_exhaustion(&error).is_some() => Err(error),
        read => Ok(read.ok()),
    };
    let mut at = site;
    loop {
        let size = match read(at, 2)? {
            // The prefix of a segment, which such a call does not use, and the one of a call that
            // keeps its bounds.
            Some([0x26 | 0x2e | 0x36 | 0x3e | 0x64 | 0x65 | 0xf2, _]) => {
                at.0 += 1;
                continue;
            }
            Some(&[0xff, modrm @ 0xd0..=0xd7]) => {
                let reg = NUMBERED[usize::from(modrm & 7)];
                return Ok(Some(Through::Known(Location::Reg(reg))));
            }
            // `call [esp+disp]`, with an index or not.
            Some([0xff, 0x14 | 0x54 | 0x94]) => {
                let by_stack =
                    matches!(read(Rva(at.0 + 2), 1)?, Some(&[sib]) if sib & 7 == ESP_BASE);
                return Ok(by_stack.then_some(Through::Stack));
            }
            // `call [ebp+disp]`.
            Some([0xff, 0x55]) if at == site => 1,
            Some([0xff, 0x95]) if at == site => 4,
            _ => return Ok(None),
        };
        let disp = match read(Rva(at.0 + 2), size)? {
            Some(&[one]) => i32::from(one as i8),
            Some(&[one, two, three, four]) => i32::from_le_bytes([one, two, three, four]),
            _ => return Ok(None),
        };
        return Ok(Some(Through::Known(Location::Frame(disp))));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Limits;
    use crate::class_images::{BASE, Package};

    /// The place of a call is read with a quota, whose end is no call of another kind.
    #[test]
    fn a_quota_that_ends_in_a_call_is_told() {
        let reg = |reg| Some(Through::Known(Location::Reg(reg)));
        let frame = |disp| Some(Through::Known(Location::Frame(disp)));
        let calls: [(&[u8], Option<Through>); 11] = [
            (&[0xff, 0xd1], reg(ECX)),
            (&[0xf2, 0x3e, 0xff, 0xd3], reg(EBX)),
            (&[0xff, 0x55, 0xfc], frame(-4)),
            (&[0xff, 0x95, 0, 0xff, 0xff, 0xff], frame(-256)),
            (&[0xff, 0x14, 0x24], Some(Through::Stack)),
            (&[0x3e, 0xff, 0x54, 0x24, 4], Some(Through::Stack)),
            (&[0xff, 0x94, 0x24, 0, 1, 0, 0], Some(Through::Stack)),
            // call [esp+eax*4]
            (&[0xff, 0x14, 0x84], Some(Through::Stack)),
            // Through what a register has, with an index or not.
            (&[0xff, 0x11], None),
            (&[0xff, 0x14, 0x83], None),
            (&[0xff, 0x54, 0x83, 4], None),
        ];
        for (bytes, expected) in calls {
            let mut package = Package::new("app.bpl");
            let site = Rva(package.put(bytes) - BASE);
            let file = package.build();
            let image = PeView::parse(&file, &mut Budget::default()).unwrap();
            let read = |work| {
                let mut budget = Budget::new(Limits {
                    work,
                    ..Limits::default()
                });
                called_through(&image, site, &mut budget)
            };
            assert_eq!(read(1000).unwrap(), expected, "{bytes:x?}");
            let mut cut = 0;
            for work in 0..1000 {
                match read(work) {
                    Ok(found) => assert_eq!(found, expected, "{bytes:x?} {work}"),
                    Err(error) => {
                        assert!(parent_exhaustion(&error).is_some());
                        cut += 1;
                    }
                }
            }
            assert!(cut > 0 && cut < 1000, "{bytes:x?} {cut}");
        }
    }
}
