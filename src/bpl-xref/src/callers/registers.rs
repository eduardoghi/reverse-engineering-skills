//! The calls through a register that enter a function.
//!
//! No relocation shows an address that the code computes, and a closed list supposes that none
//! enters the function. The code that was read to close the list can deny that, when one of its
//! calls goes through a register, or through a place of its frame, that has the start of the
//! function. A session reads each function once, for every list that it is in.

use super::{CallerSession, Stop, exact, parent_exhaustion};
use crate::analysis::{Analysis, FlowRefusal};
use crate::cfg::{CfgResource, QuotaKind, search_work};
use crate::claim::FlowDoubt;
use crate::dataflow::DegradeCause;
use crate::locate::Exhaustion;
use crate::semantics::ops::{EAX, EBP, EBX, ECX, EDI, EDX, ESI, ESP, Gpr};
use crate::values::{Evidence, Location, Point, Value, ValueQuery};
use crate::{Budget, PeView, Result, Rva, Va};

/// The instructions of the functions whose registers are read for one list. When a function is left
/// out by them and no other opens the list, the list is refused.
pub(super) const READ_INSTRUCTIONS: u32 = 4096;

/// The registers in the order of their numbers in an instruction.
const NUMBERED: [Gpr; 8] = [EAX, ECX, EDX, EBX, ESP, EBP, ESI, EDI];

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
    /// What left some of them unread.
    cut: Option<Exhaustion>,
}

impl Analysis<'_, '_> {
    /// Whether `function`, or one of its callers from `first` on, calls it through a register that
    /// has its start on every way, by the code alone. A value that a routine called before gives
    /// back only under a hypothesis does not count. A quota that leaves some of them unread stops
    /// the search, unless another one calls it.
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
            self.budget().work(search_work(aims.len()))?;
            if aims.binary_search(&function).is_ok() {
                return Ok(true);
            }
            cut = cut.or(read.cut);
        }
        cut.map_or(Ok(false), |cause| Err(Stop::Quota(cause)))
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
        self.with_exact_flow(start, |tables, flow, cfg| {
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
            for call in flow.calls.iter().filter(|call| !call.target_known) {
                let site = Rva(call.site_rva);
                let Some(location) = called_through(tables.image, site, budget)? else {
                    continue;
                };
                let query = ValueQuery {
                    function: start,
                    point: Point::Before(Va(tables.image.image_base().0 + u64::from(site.0))),
                    location,
                };
                budget.push(&mut queries, query)?;
                read.size = flow.metrics.instructions;
            }
            Ok::<_, Stop>(())
        })??;
        if read.size > READ_INSTRUCTIONS {
            queries.clear();
        }
        let first = session.aims.len();
        let values = self.values(&queries)?;
        let budget = self.budget();
        budget.work(queries.len() as u64)?;
        for answer in &values.answers {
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
                // The code itself leaves the others without a value, and no quota.
                _ => continue,
            }
            let aim = match answer.assert() {
                Some(Value::Const(value)) => Va(u64::from(*value)),
                Some(Value::Symbol(symbol)) => symbol.va,
                _ => continue,
            };
            budget.push(&mut session.aims, aim)?;
        }
        budget.sort(session.aims.len() - first)?;
        crate::sorting::sort_held(&mut session.aims[first..]);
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

/// The register, or the place of the frame, that the call at `site` goes through, `None` when it is
/// another call.
fn called_through(image: &PeView<'_>, site: Rva, budget: &mut Budget) -> Result<Option<Location>> {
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
                return Ok(Some(Location::Reg(NUMBERED[usize::from(modrm & 7)])));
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
        return Ok(Some(Location::Frame(disp)));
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
        let calls: [(&[u8], Option<Location>); 6] = [
            (&[0xff, 0xd1], Some(Location::Reg(ECX))),
            (&[0xf2, 0x3e, 0xff, 0xd3], Some(Location::Reg(EBX))),
            (&[0xff, 0x55, 0xfc], Some(Location::Frame(-4))),
            (
                &[0xff, 0x95, 0, 0xff, 0xff, 0xff],
                Some(Location::Frame(-256)),
            ),
            // Through what a register has, and through the stack.
            (&[0xff, 0x11], None),
            (&[0xff, 0x54, 0x24, 4], None),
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
