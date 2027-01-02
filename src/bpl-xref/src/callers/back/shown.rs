//! The ways into a function that the files show, for the branches and the parts that no exact flow
//! settles.
//!
//! [`Analysis::look_back`] takes for certain only what holds whatever a call does. Here every call
//! returns, but the ones to the routines of the RTL that never do, and a table has the cells that
//! its base and the range of its index give ([`super::tables`]). So a way found here is one that
//! code of the files takes by the exits of its instructions, however far it is and whatever else
//! its flow has. Two questions are asked of what [`Analysis::ways_into`] looked at, whether
//! something that runs gets to one of the branches that it left open, and whether something that
//! runs gets to the bytes before a part and from there runs into it.
//!
//! The code does not go on past an instruction of the function itself, whose flow says where it
//! goes. So what comes after a call of it that does not return is not followed.
//!
//! A search keeps nothing for the next ones but what was read of other functions, whose price is
//! not of the work where it stops. Then what it says does not depend on what was asked before.

use std::collections::btree_map::Entry;

use super::*;
use crate::x86::OperandKind;

/// Bytes charged for a block that was read, besides its instructions.
const BLOCK_ENTRY: u64 = 4 * size_of::<((usize, usize), Vec<Va>)>() as u64;

impl Analysis<'_, '_> {
    /// Makes certain the branches of `ways` from `first` on that something which runs gets to, and
    /// adds the ways of who runs into one of `parts` from before it. They were looked at with the
    /// flows of `own`, which is what may go there without being a way in. A limit that ends a
    /// search is told by the ways that it left open.
    pub(in crate::callers) fn add_shown(
        &mut self,
        session: &mut CallerSession,
        own: &[FlowPlaces],
        parts: &[Range<Va>],
        ways: &mut Vec<WayIn>,
        first: usize,
    ) -> Result<(), Stop> {
        let mut back = std::mem::take(&mut session.back);
        back.shown.on = true;
        // The flow of a function is the same one for each of its parts.
        self.budget().work(own.len() as u64)?;
        let same = back
            .shown
            .of
            .iter()
            .copied()
            .eq(own.iter().map(FlowPlaces::sizes));
        if !same {
            back.shown.blocks.clear();
            back.shown.of.clear();
            for places in own {
                self.budget().push(&mut back.shown.of, places.sizes())?;
            }
        }
        let asked = self.ask_branches(session, own, ways, first, &mut back);
        let asked = asked.and_then(|()| {
            parts
                .iter()
                .try_for_each(|part| self.ask_part(session, own, part, ways, &mut back))
        });
        back.shown.on = false;
        back.shown.apart = None;
        session.back = back;
        asked
    }

    /// Asks about the branches together, which most of the time settles all of them, and then
    /// about each one.
    fn ask_branches(
        &mut self,
        session: &mut CallerSession,
        own: &[FlowPlaces],
        ways: &mut [WayIn],
        first: usize,
        back: &mut Back,
    ) -> Result<(), Stop> {
        let mut asked: Vec<usize> = Vec::new();
        let mut items: Vec<Item> = Vec::new();
        self.budget().work((ways.len() - first) as u64)?;
        for (at, way) in ways.iter().enumerate().skip(first) {
            let is_branch = matches!(way.kind, WayKind::Called | WayKind::Jumped);
            let settled = way.confirmed || way.cut.is_some() || way.doubt == Some(Doubt::Before);
            if settled || !is_branch {
                continue;
            }
            let Some(site) = self.branch_of(way)? else {
                continue;
            };
            self.budget().push(&mut asked, at)?;
            self.budget().push(&mut items, Item::of(site))?;
        }
        if items.is_empty() {
            return Ok(());
        }
        let all = self.look_for_shown(session, own, &items, back)?;
        for (&at, item) in asked.iter().zip(&items) {
            let known = match all {
                Ok(Some(_)) if items.len() > 1 => {
                    self.look_for_shown(session, own, std::slice::from_ref(item), back)?
                }
                all => all,
            };
            match known {
                Ok(Some(_)) => (ways[at].confirmed, ways[at].doubt) = (true, None),
                Ok(None) => {}
                Err(cause) => ways[at].cut = Some(cause),
            }
        }
        Ok(())
    }

    /// The branch whose bytes gave `way`.
    fn branch_of(&mut self, way: &WayIn) -> Result<Option<EntrySite>, Stop> {
        let (image, end) = (self.image(), Va(way.at.0 + 1));
        let is_it = |site: &&EntrySite| Some(site.site()) == way.from;
        let (branches, budget) = self.branches_and_budget()?;
        budget.work(2 * search_work(branches.sites().len()))?;
        let long = branches.between(way.at, end).map_err(Stop::Quota)?;
        budget.work(long.len() as u64)?;
        if let Some(site) = long.iter().find(is_it) {
            return Ok(Some(*site));
        }
        let mut short = Vec::new();
        short_branches(image, way.at, end, &mut short, budget)?;
        budget.work(short.len() as u64)?;
        Ok(short.iter().find(is_it).copied())
    }

    /// Adds the way of who runs into `part` from before it, to its first byte or to another one
    /// of an instruction that takes in the bytes before.
    fn ask_part(
        &mut self,
        session: &mut CallerSession,
        own: &[FlowPlaces],
        part: &Range<Va>,
        ways: &mut Vec<WayIn>,
        back: &mut Back,
    ) -> Result<(), Stop> {
        let window = part.start.0..part.end.0.min(part.start.0 + MAX_INSTRUCTION);
        let Some(last) = window.end.checked_sub(1).filter(|at| window.contains(at)) else {
            return Ok(());
        };
        let item = |at: u64| Item {
            at: Va(at),
            end: Va(at),
            branch: None,
        };
        back.shown.apart = Some(part.clone());
        // Most of the time nothing gets to any of these bytes, which one run says of all of them.
        back.shown.along = Some(window.start..last);
        let found = self.look_for_shown(session, own, &[item(last)], back)?;
        let mut way = match found {
            Ok(None) => return Ok(()),
            Ok(Some(_)) => None,
            Err(cause) => Some(WayIn {
                cut: Some(cause),
                ..WayIn::to(part.start, WayKind::Started, None)
            }),
        };
        // Only the ones that get to the part count. The last one is the first here, since the ones
        // before it go on to these.
        let mut leads: Vec<u64> = Vec::new();
        for at in window.clone().rev().filter(|_| way.is_none()) {
            if at == window.start || self.leads_to_own(own, at, window.end, &leads, back)? {
                self.budget().push(&mut leads, at)?;
            }
        }
        for &at in leads.iter().rev() {
            match self.look_for_shown(session, own, &[item(at)], back)? {
                Ok(None) => {}
                Ok(found) => {
                    way = found;
                    break;
                }
                Err(cause) => {
                    way = Some(WayIn {
                        cut: Some(cause),
                        ..WayIn::to(Va(at), WayKind::Started, None)
                    });
                }
            }
        }
        match way {
            Some(way) => Ok(self.budget().push(ways, way)?),
            None => Ok(()),
        }
    }

    /// Whether the code at `at` is an instruction of the flows of `own` or gets to one of them by
    /// the next few. `leads` has the addresses past `at` up to `end` that do.
    fn leads_to_own(
        &mut self,
        own: &[FlowPlaces],
        at: u64,
        end: u64,
        leads: &[u64],
        back: &mut Back,
    ) -> Result<bool, Stop> {
        let mut here = Va(at);
        for _ in 0..=MAX_INSTRUCTION {
            if (at + 1..end).contains(&here.0) {
                self.budget().work(leads.len() as u64)?;
                return Ok(leads.contains(&here.0));
            }
            if self.is_of(own, here, back)? {
                return Ok(true);
            }
            let Some(one) = self.read_one(here)? else {
                return Ok(false);
            };
            let to = match one.operands().first().map(|operand| operand.kind) {
                Some(OperandKind::NearBranch { target, .. }) => Some(Va(u64::from(target))),
                _ => None,
            };
            if let Some(to) = to
                && self.is_of(own, to, back)?
            {
                return Ok(true);
            }
            here = match (goes_on(one.flow), to) {
                (true, _) => Va(here.0 + u64::from(one.len)),
                (false, Some(to)) => to,
                (false, None) => return Ok(false),
            };
        }
        Ok(false)
    }

    /// Whether an instruction of one of the flows of `own` starts at `at`. Each block is read once
    /// for all that is asked of the same flows, up to the last of these addresses.
    pub(super) fn is_of(
        &mut self,
        own: &[FlowPlaces],
        at: Va,
        back: &mut Back,
    ) -> Result<bool, Stop> {
        let base = self.image().image_base().0;
        let Some(rva) =
            at.0.checked_sub(base)
                .and_then(|rva| u32::try_from(rva).ok())
        else {
            return Ok(false);
        };
        for (which, places) in own.iter().enumerate() {
            let searches = search_work(places.spans.len()) + search_work(places.starts.len());
            self.budget().work(searches)?;
            let next = places.starts.partition_point(|&start| start <= rva);
            let Some(block) = next.checked_sub(1).filter(|_| places.has(rva)) else {
                continue;
            };
            // What was asked before of the same function changes nothing of where a search stops.
            let before = self.budget().used().work;
            self.budget().work(search_work(back.shown.blocks.len()))?;
            let all = match back.shown.blocks.entry((which, block)) {
                Entry::Occupied(kept) => kept.into_mut(),
                Entry::Vacant(empty) => {
                    let mut all = Vec::new();
                    let first = Va(base + u64::from(places.starts[block]));
                    self.budget().push(&mut all, first)?;
                    self.budget().reserve(BLOCK_ENTRY)?;
                    empty.insert(all)
                }
            };
            while let Some(&here) = all.last().filter(|&&here| here < at) {
                let one = self.read_one(here)?;
                let next = one.map_or(Va(u64::MAX), |one| Va(here.0 + u64::from(one.len)));
                self.budget().push(all, next)?;
            }
            self.budget().work(search_work(all.len()))?;
            let is_one = all.binary_search(&at).is_ok();
            let kept = self.budget().used().work - before;
            back.most = back.most.saturating_add(kept);
            if is_one {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The way of something that runs and gets to one of `first`, `None` when there is none, or
    /// the limit that left it open. It takes at most the work of one flow, without the ones that
    /// it reads.
    fn look_for_shown(
        &mut self,
        session: &mut CallerSession,
        own: &[FlowPlaces],
        first: &[Item],
        back: &mut Back,
    ) -> Result<std::result::Result<Option<WayIn>, Exhaustion>, Stop> {
        back.seen.clear();
        back.cells.clear();
        back.handlers.clear();
        back.shown.queue.clear();
        back.recalls = false;
        (back.cut, back.left) = (None, None);
        for &item in first {
            self.budget().push(&mut back.shown.queue, (item, None))?;
        }
        let most = self.with_session(|cfg| cfg.limits.flow_work);
        back.most = self.budget().used().work.saturating_add(most);
        while let Some((item, by)) = back.shown.queue.pop() {
            let is_new = self.run_to(item, 0, own, back)?;
            if self.budget().used().work > back.most {
                return Ok(Err(Exhaustion::Cfg(CfgResource::FlowWork)));
            }
            if !is_new {
                continue;
            }
            // The part is told where the first one that is not in the run of it goes.
            let way = |at: Va, kind: WayKind, from: Option<Va>| {
                by.unwrap_or(WayIn {
                    into: item.at,
                    confirmed: true,
                    ..WayIn::to(at, kind, from)
                })
            };
            if let Some(start) = self.starts_in_run(session, back)? {
                return Ok(Ok(Some(way(start, WayKind::Started, None))));
            }
            for next in 0..back.starts.len() {
                let start = back.starts[next];
                match self.ask_start(start, back)? {
                    Verdict::Certain => {
                        return Ok(Ok(Some(way(start, WayKind::Started, None))));
                    }
                    other => _ = back.adds(other),
                }
            }
            // Without the relocations nothing tells which numbers are addresses.
            if self.pointers_are_known()? {
                self.starts_that_have_an_address(way, back)?;
                self.senders_to_shown(own, way, back)?;
            }
            if let Some(way) = self.branches_to_shown(own, way, back)? {
                return Ok(Ok(Some(way)));
            }
        }
        Ok(back.left.map_or(Ok(None), Err))
    }

    /// [`Analysis::senders_to_run`], by the ones that are of no flow of `own`.
    fn senders_to_shown(
        &mut self,
        own: &[FlowPlaces],
        way: impl Fn(Va, WayKind, Option<Va>) -> WayIn,
        back: &mut Back,
    ) -> Result<(), Stop> {
        let image = self.image();
        back.senders.clear();
        back.shown.given.clear();
        let (references, budget) = self.references()?;
        find_senders(image, references, back, budget)?;
        for next in 0..back.senders.len() {
            let (at, (to, cell)) = (back.senders[next], back.shown.given[next]);
            if self.is_of(own, at, back)? {
                continue;
            }
            let Some(one) = self.read_one(at)? else {
                continue;
            };
            // Any cell of the row counts for a jump whose index nothing tells about, and only the
            // ones that it reads for another one.
            let is_jump = one.flow == FlowControl::IndirectBranch;
            if is_jump && self.tells_where(at, back)? && self.goes_from(at, to, back)?.is_none() {
                continue;
            }
            let item = Item {
                at,
                end: Va(at.0 + u64::from(one.len)),
                branch: None,
            };
            let way = way(to, WayKind::Pointed, Some(cell));
            self.budget()
                .push(&mut back.shown.queue, (item, Some(way)))?;
        }
        Ok(())
    }

    /// Puts in the queue the branches to the run that were not looked at yet. One of `own` runs,
    /// and is given unless its flow follows it.
    fn branches_to_shown(
        &mut self,
        own: &[FlowPlaces],
        way: impl Fn(Va, WayKind, Option<Va>) -> WayIn,
        back: &mut Back,
    ) -> Result<Option<WayIn>, Stop> {
        let image = self.image();
        let base = image.image_base().0;
        let (low, high) = (back.run[back.run.len() - 1], Va(back.run[0].0 + 1));
        let one = search_work(back.run.len());
        back.short.clear();
        back.found.clear();
        let mut short = std::mem::take(&mut back.short);
        let (branches, budget) = self.branches_and_budget()?;
        budget.work(2 * search_work(branches.sites().len()))?;
        let long = branches.between(low, high).map_err(Stop::Quota)?;
        short_branches(image, low, high, &mut short, budget)?;
        back.look_up((long.len() + short.len()) as u64, one, budget)?;
        for of in long.iter().chain(&short) {
            let to = of.target();
            if back.runs(to) && !back.shown.is_apart(to) && !back.was_seen(of.site(), 0) {
                budget.push(&mut back.found, *of)?;
            }
        }
        back.short = short;
        for next in 0..back.found.len() {
            let of = back.found[next];
            let kind = WayIn::by(&of).kind;
            let way = way(of.target(), kind, Some(of.site()));
            if self.is_of(own, of.site(), back)? {
                let end = (of.site().0 - base) as u32 + u32::from(of.size());
                let to = (of.target().0 - base) as u32;
                let edges = own.iter().map(|places| search_work(places.jumps.len()));
                let edges = edges.sum();
                self.budget().work(edges)?;
                if kind == WayKind::Called || !own.iter().any(|places| places.jumps(end, to)) {
                    return Ok(Some(way));
                }
                continue;
            }
            self.budget()
                .push(&mut back.shown.queue, (Item::of(of), Some(way)))?;
        }
        Ok(None)
    }
}
