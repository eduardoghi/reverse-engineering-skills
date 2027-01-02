//! Whether something that runs for certain gets to a branch, looked for from the branch back.
//!
//! The code gets to a branch from the last address that something went to, past instructions that
//! go on to the next one. [`Analysis::look_back`] finds all the addresses from which the bytes run
//! so to the branch, its run, and then all the branches, the tables and the exception frames that
//! may send the code to one of them, and does the same with each of these. It ends when a function
//! that runs starts in one of the runs or when there is nothing else to look at.
//!
//! A call may not give the control back, and then what comes after it may be no code. So the
//! branch is first looked for past no call, where a function that the image tells of runs whatever
//! else its flow does, and so does what the function that asks goes to. Past a call only an exact
//! flow is taken, and only the ways that a flow follows are looked at, so it has the call and what
//! comes after it. One that lacks only what is out of it is as good, since the jump that leaves it
//! runs like the rest of it. A routine that is exact so and that the index does not have runs when
//! some call to it does, which is looked for past no call again. When a limit cuts the flow of the
//! routine short, one that runs leaves only the limit to tell.
//!
//! The bytes alone say all of it, so nothing is too far to be seen. A flow is read only for a start
//! of the index in a run or for such a routine, and only to know whether it is exact. Every way of a
//! flow is followed back, so a flow that has the branch starts in one of the runs. The addresses
//! that led to nothing are kept for the next searches, since who asks changes only what its own
//! branches, tables and frames lead to. A function with an instruction at one of them looks at all
//! of it again. The ones that a function which runs gets to past no call are kept too, so many
//! branches of one function read its bytes once. A search that tells the limits of all the ways
//! neither takes nor leaves these, since they say nothing of the other ways to an address.

use std::collections::{BTreeMap, BTreeSet};

use super::*;
use crate::cfg::{
    CfgResource, FlowStatus, PartialReason, UnresolvedEdge, UnresolvedReason, closes_a_frame,
    goes_on, never_returns, opening_handler,
};
use crate::claim::{left_by_a_limit, opens};
use crate::sites::is_prefix;
use crate::xref::ReferenceIndex;

mod shown;
mod tables;

/// Bytes charged for an entry of a tree. The nodes may be less than half full and have links.
const SEEN_ENTRY: u64 = 4 * size_of::<Va>() as u64;
const KNOWN_ENTRY: u64 = 4 * size_of::<(Va, Verdict)>() as u64;
/// How the code gets from an address to the branch, past a call and by a routine whose flow a limit
/// cut short, as bits.
const PAST: usize = 1;
const CUT: usize = 2;
/// The ways that find nothing else at an address where each one was, as bits.
const COVERS: [u8; 4] = [0b1111, 0b1010, 0b1100, 0b1000];
/// An address and the ways that find nothing else there.
type Points = BTreeMap<Va, u8>;

/// An instruction that a search looks at, until its end. A prefix may come before it.
#[derive(Clone, Copy)]
struct Item {
    at: Va,
    end: Va,
    /// The branch that it is, when it is one.
    branch: Option<EntrySite>,
}

impl Item {
    fn of(site: EntrySite) -> Self {
        let at = site.site();
        Self {
            at,
            end: Va(at.0 + u64::from(site.size())),
            branch: Some(site),
        }
    }

    /// Whether the instruction from `here` up to `end` is this one, with a prefix before it.
    fn is_with_a_prefix(&self, image: &PeView<'_>, here: Va, end: Va) -> bool {
        let before = || bytes_between(image, here, self.at);
        end == self.end
            && before().is_some_and(|before| match self.branch {
                Some(site) => site.is(before, (end.0 - here.0) as u8),
                None => before.iter().all(|&byte| is_prefix(byte)),
            })
    }
}

/// A jump through a table and the row of relocated dwords that has the address in the jump.
#[derive(Clone, Copy)]
struct Table {
    first: Va,
    last: Va,
    jump: Va,
}

/// The jumps through a table of the image. The lowest value of the selector may be any, so one may
/// read all of the row that has its address, and any relocated dword when no row has it. A row may
/// be of more than one table, so a jump may be taken for one that leads where it does not, which
/// opens a list of callers and never closes one.
#[derive(Default)]
struct Tables {
    /// In the order of the rows, for each remainder of the address of a cell by 4.
    rows: [Vec<Table>; 4],
    loose: Vec<Va>,
}

/// What one search keeps, and what the ones before it leave for it.
#[derive(Default)]
pub(super) struct Back {
    /// The addresses from which the code gets to something that this search looked at.
    seen: Points,
    /// The ones of the searches before that found nothing and that nothing cut.
    dead: Points,
    /// The addresses that something which runs gets to past no call, for the searches that do not
    /// tell the limits.
    live: BTreeSet<Va>,
    /// Whether this search takes these as known.
    recalls: bool,
    /// What is left to look at by each way.
    queues: [Vec<Item>; 4],
    /// The limit that cut the first one of those routines short.
    cut: Option<Exhaustion>,
    /// Whether a search goes on past what is certain, for the limits of the other ways.
    pub(super) tells: bool,
    /// The first limit that left a way of this search open.
    pub(super) left: Option<Exhaustion>,
    /// The run of the one that is looked at, the last address first.
    run: Vec<Va>,
    /// The address after each one of the run, which is in it too, and the last one itself.
    nexts: Vec<Va>,
    short: Vec<EntrySite>,
    /// The branches to the run that were not looked at yet.
    found: Vec<EntrySite>,
    starts: Vec<Va>,
    /// The ones that the image tells of.
    told: Vec<Va>,
    /// What the flows of the starts that a search got to say.
    known: BTreeMap<Va, Verdict>,
    /// The instructions that send the code to the run by an address.
    senders: Vec<Va>,
    /// The jumps through a table, once a search needed them.
    tables: Option<Tables>,
    /// The first cell of the tables and the handlers of an `on` that were looked at.
    cells: BTreeSet<Va>,
    handlers: BTreeSet<Va>,
    /// The work of the session where this search stops.
    most: u64,
    /// What a search for any way that the files show has besides.
    shown: Shown,
}

/// What a search in which every call returns ([`Analysis::add_shown`]) has besides the rest.
#[derive(Default)]
struct Shown {
    /// Whether this search is one.
    on: bool,
    /// The addresses that are asked about apart, so who goes right to them is not looked for.
    apart: Option<Range<Va>>,
    /// The addresses right before the one that is asked about that are asked about with it.
    along: Option<Range<u64>>,
    /// The flows of the function, by [`FlowPlaces::sizes`].
    of: Vec<(u32, [usize; 3])>,
    /// Where the instructions start of each block of those flows that was read, by the flow.
    blocks: BTreeMap<(usize, usize), Vec<Va>>,
    /// What is left to look at, with the way into the part that it is on.
    queue: Vec<(Item, Option<WayIn>)>,
    /// The address in the run that each of the senders gives, and the dword that has it.
    given: Vec<(Va, Va)>,
    /// Where each function that was read goes by a table or by an address that it has.
    aims: BTreeMap<Va, tables::Aims>,
}

impl Shown {
    fn is_apart(&self, at: Va) -> bool {
        self.apart.as_ref().is_some_and(|apart| apart.contains(&at))
    }
}

impl Back {
    /// Whether `at` is in the run.
    fn runs(&self, at: Va) -> bool {
        self.run.binary_search_by(|one| at.cmp(one)).is_ok()
    }

    /// Whether an earlier search found that something which runs gets to `at` past no call.
    fn lives(&self, at: Va) -> bool {
        !self.tells && !self.shown.on && self.live.contains(&at)
    }

    /// Keeps that the code gets from `start`, in the run, to its end.
    fn keep(&mut self, start: Va, budget: &mut Budget) -> crate::Result<()> {
        if self.tells {
            return Ok(());
        }
        let mut at = start;
        loop {
            budget.work(search_work(self.live.len()) + search_work(self.run.len()))?;
            budget.reserve(SEEN_ENTRY)?;
            let place = self.run.binary_search_by(|one| at.cmp(one));
            let next = place.map_or(at, |place| self.nexts[place]);
            if !self.live.insert(at) && at != start || next == at {
                return Ok(());
            }
            at = next;
        }
    }

    /// Whether there is nothing else to find from `at` by `way`.
    fn was_seen(&self, at: Va, way: usize) -> bool {
        let has = |points: &Points| points.get(&at).is_some_and(|&ways| ways >> way & 1 != 0);
        has(&self.seen) || self.recalls && has(&self.dead)
    }

    fn see(&mut self, at: Va, way: usize, budget: &mut Budget) -> crate::Result<()> {
        budget.reserve(SEEN_ENTRY)?;
        *self.seen.entry(at).or_default() |= COVERS[way];
        Ok(())
    }

    /// What is known of the branch when something that runs gets to it by `way`.
    fn reached(&self, way: usize) -> Verdict {
        let cut = self.cut.filter(|_| way & CUT != 0);
        cut.map_or(Verdict::Certain, Verdict::Stopped)
    }

    /// Whether `known`, of one of the ways, is certain. Its limit is kept.
    fn adds(&mut self, known: Verdict) -> bool {
        if let Verdict::Stopped(cause) = known {
            self.left.get_or_insert(cause);
        }
        known == Verdict::Certain
    }

    /// Pays for looking `count` addresses up in what this search and the ones before it keep, with
    /// `more` work for each one. The part of the others is paid for and is not of the work where
    /// this search stops, which would depend on what was asked before. Each address also takes some
    /// of that work, so the part of the others is at most as many times larger as its price for one.
    fn look_up(&mut self, count: u64, more: u64, budget: &mut Budget) -> crate::Result<()> {
        let kept = match self.shown.on {
            true => 0,
            false => search_work(self.dead.len()) + search_work(self.live.len()),
        };
        let one = search_work(self.seen.len()) + more;
        budget.work(count.saturating_mul(one + kept))?;
        self.most = self.most.saturating_add(count.saturating_mul(kept));
        Ok(())
    }
}

impl Analysis<'_, '_> {
    /// Whether something that runs gets to `site`, but by the tables and the frames of the function
    /// that `places` was read from. It takes at most the work of one flow, without the ones that it
    /// reads, what stays for the next searches and what it pays for what the ones before it left.
    pub(super) fn look_back(
        &mut self,
        session: &mut CallerSession,
        places: &FlowPlaces,
        site: &EntrySite,
        back: &mut Back,
    ) -> Result<Verdict, Stop> {
        back.seen.clear();
        back.queues.iter_mut().for_each(Vec::clear);
        back.cells.clear();
        back.handlers.clear();
        self.budget().push(&mut back.queues[0], Item::of(*site))?;
        (back.cut, back.left) = (None, None);
        back.recalls = !self.is_among_the_dead(places, back)?;
        let most = self.with_session(|cfg| cfg.limits.flow_work);
        back.most = self.budget().used().work.saturating_add(most);
        let (mut certain, mut last, mut own) = (false, 0, false);
        while let Some(way) = back.queues.iter().position(|queue| !queue.is_empty()) {
            let Some(item) = back.queues[way].pop() else {
                break;
            };
            // The tables that were looked at by another way count again.
            if std::mem::replace(&mut last, way) != way {
                back.cells.clear();
                back.handlers.clear();
            }
            let is_new = self.run_to(item, way, &[], back)?;
            // The run may have ended here before all that comes to it.
            if self.budget().used().work > back.most {
                let cause = Exhaustion::Cfg(CfgResource::FlowWork);
                back.left.get_or_insert(cause);
                return Ok(match certain {
                    true => Verdict::Certain,
                    false => Verdict::Stopped(cause),
                });
            }
            if !is_new {
                continue;
            }
            let start = self.starts_in_run(session, back)?;
            if let Some(start) = start.filter(|_| way & PAST == 0) {
                back.keep(start, self.budget())?;
                let reached = back.reached(way);
                if !back.tells {
                    return Ok(reached);
                }
                certain |= back.adds(reached);
            }
            for next in 0..back.starts.len() {
                match self.ask_start(back.starts[next], back)? {
                    Verdict::Certain => {
                        if way & PAST == 0 {
                            back.keep(back.starts[next], self.budget())?;
                        }
                        let reached = back.reached(way);
                        if !back.tells {
                            return Ok(reached);
                        }
                        certain |= back.adds(reached);
                    }
                    other => _ = back.adds(other),
                }
            }
            own |= self.senders_to_run(places, way, back)?;
            certain |= self.branches_to_run(places, way, back)?;
            if certain && !back.tells {
                return Ok(Verdict::Certain);
            }
        }
        if certain {
            return Ok(Verdict::Certain);
        }
        if back.left.is_none() && !own {
            let Back { seen, dead, .. } = &mut *back;
            let (count, search) = (seen.len() as u64, search_work(seen.len() + dead.len()));
            let budget = self.budget();
            budget.reserve(count.saturating_mul(SEEN_ENTRY))?;
            budget.work(count.saturating_mul(2 * search + 1))?;
            for (&at, &ways) in seen.iter() {
                *dead.entry(at).or_default() |= ways;
            }
        }
        Ok(back.left.map_or(Verdict::Unknown, Verdict::Stopped))
    }

    /// Whether an instruction of the function that `places` was read from is one of the addresses
    /// that led to nothing. What it leads to runs for this function, and for the ones before it did
    /// not.
    fn is_among_the_dead(&mut self, places: &FlowPlaces, back: &Back) -> Result<bool, Stop> {
        let base = self.image().image_base().0;
        let search = search_work(back.dead.len());
        let mut asked = Vec::new();
        let budget = self.budget();
        budget.work((places.spans.len() as u64).saturating_mul(2 * search + 1))?;
        for &(from, to) in &places.spans {
            let span = Va(base + u64::from(from))..Va(base + u64::from(to));
            for (&at, _) in back.dead.range(span) {
                budget.work(1)?;
                budget.push(&mut asked, (at, 0))?;
            }
        }
        let mut starts = false;
        self.find_starts(places, &asked, |_| starts = true)?;
        Ok(starts)
    }

    /// Leaves in `back.run` the addresses from which the code gets to the instruction at `at`,
    /// without the ones that were seen before, and in `back.queues` the calls that it does not go
    /// past. `false` when it was seen itself. The code does not go on from an instruction of the
    /// flows of `own`, which say where that is.
    fn run_to(
        &mut self,
        item: Item,
        way: usize,
        own: &[FlowPlaces],
        back: &mut Back,
    ) -> Result<bool, Stop> {
        let (image, at) = (self.image(), item.at);
        back.look_up(1, 0, self.budget())?;
        if back.was_seen(at, way) {
            return Ok(false);
        }
        back.see(at, way, self.budget())?;
        back.run.clear();
        back.nexts.clear();
        self.budget().push(&mut back.run, at)?;
        self.budget().push(&mut back.nexts, at)?;
        let mut here = at.0;
        let along = back.shown.along.take().unwrap_or(0..0);
        // An instruction that comes right before one of these starts at most this far.
        while here > 0 && back.run[back.run.len() - 1].0 - here < MAX_INSTRUCTION {
            // Nothing before an address that something gets to tells more.
            let live = way & PAST == 0 && back.lives(back.run[back.run.len() - 1]);
            if live || self.budget().used().work > back.most {
                break;
            }
            here -= 1;
            back.look_up(1, search_work(back.run.len()), self.budget())?;
            if back.was_seen(Va(here), way) {
                continue;
            }
            if along.contains(&here) {
                back.see(Va(here), way, self.budget())?;
                self.budget().push(&mut back.run, Va(here))?;
                self.budget().push(&mut back.nexts, Va(here))?;
                continue;
            }
            // Who goes to these is asked about apart.
            if back.shown.is_apart(Va(here)) {
                continue;
            }
            let Some(one) = self.read_one(Va(here))? else {
                continue;
            };
            let next = Va(here + u64::from(one.len));
            let into = goes_on(one.flow) && back.runs(next);
            let same = !into && item.is_with_a_prefix(image, Va(here), next);
            if !into && !same || self.is_of(own, Va(here), back)? {
                continue;
            }
            if into && matches!(one.flow, FlowControl::Call | FlowControl::IndirectCall) {
                if self.is_the_end(&one)? {
                    continue;
                }
                if way & PAST == 0 && !back.shown.on {
                    let call = Item {
                        at: Va(here),
                        end: next,
                        branch: None,
                    };
                    self.budget().push(&mut back.queues[way | PAST], call)?;
                    continue;
                }
            }
            back.see(Va(here), way, self.budget())?;
            self.budget().push(&mut back.run, Va(here))?;
            let next = if into { next } else { at };
            self.budget().push(&mut back.nexts, next)?;
        }
        Ok(true)
    }

    /// Whether `call` goes to a routine of the RTL that does not return.
    fn is_the_end(&mut self, call: &Instruction) -> Result<bool, Stop> {
        let search = search_work(self.code_index()?.starts().len());
        self.budget().work(search + 16)?;
        Ok(self.with_flows(|flows, _, _| {
            never_returns(flows.image, flows.index, flows.imports, call)
        })?)
    }

    /// Leaves in `back.starts` the starts of the index in the run, and in `back.told` the ones that
    /// the image tells of. Gives one that runs, which is one of these, one of the loader or an
    /// address that something else gets to.
    fn starts_in_run(
        &mut self,
        session: &mut CallerSession,
        back: &mut Back,
    ) -> Result<Option<Va>, Stop> {
        self.read_loader(session)?;
        back.starts.clear();
        back.told.clear();
        let (low, high) = (back.run[back.run.len() - 1], back.run[0]);
        let entries = session.loader.as_ref().map_or(&[][..], |of| &of.entries);
        let starts = self.code_index()?.starts();
        let search = search_work(starts.len());
        let first = starts.partition_point(|one| one.va < low);
        let last = starts.partition_point(|one| one.va <= high);
        let one = search_work(back.run.len());
        let asked = one * entries.len() as u64 + (search + one) * (last - first) as u64;
        self.budget().work(2 * search + asked)?;
        for next in first..last {
            let index = self.code_index()?;
            let at = index.starts()[next].va;
            if !back.runs(at) || back.shown.is_apart(at) {
                continue;
            }
            if starts_a_function(index, at) {
                self.budget().push(&mut back.told, at)?;
            }
            self.budget().push(&mut back.starts, at)?;
        }
        let live = Some(low).filter(|&low| back.lives(low));
        let told = live.or(back.told.first().copied());
        let enters = |&at: &Va| back.runs(at) && !back.shown.is_apart(at);
        Ok(told.or_else(|| entries.iter().copied().find(enters)))
    }

    /// Whether the function at `start` runs for all that its flow says, which it does when the flow
    /// is exact or lacks only what is out of it.
    fn ask_start(&mut self, start: Va, back: &mut Back) -> Result<Verdict, Stop> {
        let before = self.budget().used().work;
        let search = search_work(back.known.len());
        self.budget().work(search)?;
        if let Some(&known) = back.known.get(&start) {
            back.most = back.most.saturating_add(search);
            return Ok(known);
        }
        let read = self.with_flows(|flows, cache, cfg| {
            let flow = flows.get(cache, cfg, start)?;
            if let Err(error) = cfg.parent_mut().work(flow.unresolved.len() as u64) {
                return Ok::<_, CfgError>(Err(error));
            }
            let (mut leaves, mut open, mut lacks) = (false, false, false);
            for edge in &flow.unresolved {
                let out = leads_out(edge);
                leaves |= out;
                let opens = !out && opens(edge.reason);
                open |= opens && !left_by_a_limit(edge);
                lacks |= opens || edge.reason == UnresolvedReason::InvalidInstruction;
            }
            let first = flow.first_limit();
            // A flow with a path that is open for another reason is not exact without the limit.
            // More rounds may settle any of its paths.
            let besides = open && first != Some(CfgResource::RecoveryRounds);
            let limit = first.filter(|_| !besides).map(Exhaustion::Cfg);
            let cut = budget_cause(flow.status, flow.overlap_resolution).or(limit);
            // The status names the span also for what is before the start.
            let status = matches!(
                flow.status,
                FlowStatus::Partial(
                    PartialReason::UnresolvedTarget | PartialReason::Resource(CfgResource::Span)
                )
            );
            let whole = leaves && status && !lacks && cut.is_none();
            Ok(Ok((flow_doubt(flow).filter(|_| !whole), cut)))
        })?;
        let read = match read {
            Ok(read) => read.map_err(Stop::from),
            Err(error) => Err(Stop::from(error)),
        };
        let known = match read {
            Ok((None, _)) => Verdict::Certain,
            Ok((Some(FlowDoubt::Budget(cause)), _)) => Verdict::Stopped(Exhaustion::Cfg(cause)),
            Ok((Some(_), Some(cause))) | Err(Stop::Quota(cause)) => Verdict::Stopped(cause),
            Ok((Some(_), None)) => Verdict::Unknown,
            Err(error) => return Err(error),
        };
        // A quota that others share says nothing of the flow itself.
        let stays = match known {
            Verdict::Stopped(cause) => cause.kind() == QuotaKind::PerOperation,
            _ => true,
        };
        if stays {
            self.budget().reserve(KNOWN_ENTRY)?;
            back.known.insert(start, known);
        }
        let read = self.budget().used().work - before;
        back.most = back.most.saturating_add(read);
        Ok(known)
    }

    /// Puts in the queues the branches to the run that were not looked at yet. One that the function
    /// of `places` has leads out of its flow, and so it runs. Past a call a flow follows no other
    /// call and no jump to a function that the image tells of, but a call to a routine that is exact
    /// leads to all of it. Whether one of them is certain.
    fn branches_to_run(
        &mut self,
        places: &FlowPlaces,
        way: usize,
        back: &mut Back,
    ) -> Result<bool, Stop> {
        let image = self.image();
        let (low, high) = (back.run[back.run.len() - 1], Va(back.run[0].0 + 1));
        let one = search_work(back.run.len()) + search_work(back.told.len());
        back.short.clear();
        back.found.clear();
        let mut short = std::mem::take(&mut back.short);
        let (branches, budget) = self.branches_and_budget()?;
        budget.work(2 * search_work(branches.sites().len()))?;
        let long = branches.between(low, high).map_err(Stop::Quota)?;
        short_branches(image, low, high, &mut short, budget)?;
        back.look_up((long.len() + short.len()) as u64, one, budget)?;
        for of in long.iter().chain(&short) {
            let (to, calls) = (of.target(), of.form == BranchForm::Call);
            let past = way & PAST != 0;
            let ends = past && !calls && back.told.binary_search(&to).is_ok();
            let by = if calls { way & CUT } else { way };
            if back.runs(to) && !ends && !back.was_seen(of.site(), by) {
                budget.push(&mut back.found, *of)?;
            }
        }
        back.short = short;
        let mut certain = false;
        for next in 0..back.found.len() {
            let of = back.found[next];
            let mut way = way;
            if way & PAST != 0 && of.form == BranchForm::Call {
                way = match self.ask_start(of.target(), back)? {
                    Verdict::Certain => way & CUT,
                    Verdict::Stopped(cause) => {
                        back.cut.get_or_insert(cause);
                        CUT
                    }
                    _ => continue,
                };
            }
            if way & PAST == 0 && self.find_start(places, of.site())? {
                certain |= back.adds(back.reached(way));
                if certain && !back.tells {
                    break;
                }
                continue;
            }
            self.budget().push(&mut back.queues[way], Item::of(of))?;
        }
        Ok(certain)
    }

    /// Puts in the queue the instructions that give the code to the run by an address, the jump of
    /// a table, the opening of an exception frame and the `push` of what comes after a `finally`.
    /// The ones of the function that `places` was read from are left out, since its flow has where
    /// they lead to. Whether there is one.
    fn senders_to_run(
        &mut self,
        places: &FlowPlaces,
        way: usize,
        back: &mut Back,
    ) -> Result<bool, Stop> {
        if !self.pointers_are_known()? {
            return Ok(false);
        }
        let image = self.image();
        back.senders.clear();
        let (references, budget) = self.references()?;
        find_senders(image, references, back, budget)?;
        let mut own = false;
        for next in 0..back.senders.len() {
            let at = back.senders[next];
            if self.find_start(places, at)? {
                own = true;
                continue;
            }
            let Some(one) = self.read_one(at)? else {
                continue;
            };
            let item = Item {
                at,
                end: Va(at.0 + u64::from(one.len)),
                branch: None,
            };
            self.budget().push(&mut back.queues[way], item)?;
        }
        Ok(own)
    }
}

/// Whether the code goes on from `edge` to an address that is known and out of the flow, as by a
/// jump to before its start. What comes after the last instruction of a section is no such address.
fn leads_out(edge: &UnresolvedEdge) -> bool {
    let after = 1..=MAX_INSTRUCTION as u32;
    let goes = |to: u32| !after.contains(&to.wrapping_sub(edge.site_rva));
    edge.reason == UnresolvedReason::OutsideSpan && edge.target().is_some_and(goes)
}

/// Leaves in `back.senders` the instructions that give the code to the run by an address, which is
/// that of a relocated dword.
fn find_senders(
    image: &PeView<'_>,
    references: &ReferenceIndex,
    back: &mut Back,
    budget: &mut Budget,
) -> crate::Result<()> {
    let (low, high) = (back.run[back.run.len() - 1], Va(back.run[0].0 + 1));
    let search = search_work(back.run.len());
    // The handler of a frame is a jump to the RTL, which gives the code to what is after it, but
    // for a table of handlers.
    let kept = references.relocated_between(Va(low.0.saturating_sub(5)), high, budget)?;
    for &(to, at) in kept {
        budget.work(2 * search + 4)?;
        if back.shown.is_apart(to) {
            continue;
        }
        add_senders(image, references, (to, at), back, budget)?;
        if back.shown.on {
            let more = back.senders.len() - back.shown.given.len();
            budget.work(more as u64)?;
            for _ in 0..more {
                budget.push(&mut back.shown.given, (to, at))?;
            }
        }
    }
    Ok(())
}

/// Adds the instructions that give the code to `to` by the dword at `at`.
fn add_senders(
    image: &PeView<'_>,
    references: &ReferenceIndex,
    (to, at): (Va, Va),
    back: &mut Back,
    budget: &mut Budget,
) -> crate::Result<()> {
    let runs = back.runs(to);
    if !runs {
        let after = jump_len(image, to).map(|len| Va(to.0 + len));
        let Some(after) = after.filter(|&after| back.runs(after)) else {
            return Ok(());
        };
        if count_pairs(image, references, after, budget)? > 0 {
            return Ok(());
        }
    }
    if add_opening(image, (to, at), back, budget)? || !runs {
        return Ok(());
    }
    let push = before(at, 1).filter(|&push| {
        let closes = |rva: Rva| closes_a_frame(image, rva.0);
        byte_at(image, push) == Some(PUSH) && image.va_to_rva(push).is_some_and(closes)
    });
    if let Some(push) = push {
        return budget.push(&mut back.senders, push);
    }
    add_tables(image, references, at, back, budget)?;
    add_pairs(image, references, at, back, budget)
}

/// Adds the opening of an exception frame whose handler is `to`, which the dword at `at` gives.
fn add_opening(
    image: &PeView<'_>,
    (to, at): (Va, Va),
    back: &mut Back,
    budget: &mut Budget,
) -> crate::Result<bool> {
    let handler = image.va_to_rva(to).map(|to| to.0);
    // `push ebp; push handler; push dword fs:[r]; mov fs:[r], esp`, in one of its two sizes.
    let opens = |start: u32| {
        [9, 13]
            .into_iter()
            .any(|link| opening_handler(image, start + link) == handler)
    };
    let is_one = |&open: &Va| image.va_to_rva(open).is_some_and(|start| opens(start.0));
    let open = before(at, 2).filter(|open| handler.is_some() && is_one(open));
    if let Some(open) = open {
        budget.push(&mut back.senders, open)?;
    }
    Ok(open.is_some())
}

/// Adds the jumps through a table that may read the cell at `at`.
fn add_tables(
    image: &PeView<'_>,
    references: &ReferenceIndex,
    at: Va,
    back: &mut Back,
    budget: &mut Budget,
) -> crate::Result<()> {
    const LOOSE: Va = Va(u64::MAX);
    // The operand of a jump comes right before its table and is no cell of it.
    if back.shown.on && before(at, 3).is_some_and(|jump| jumps_by_a_table(image, jump, at)) {
        return Ok(());
    }
    let tables = match &mut back.tables {
        Some(tables) => tables,
        none => {
            let before = budget.used().work;
            let read = read_tables(image, references, budget)?;
            back.most = back.most.saturating_add(budget.used().work - before);
            none.insert(read)
        }
    };
    let rows = &tables.rows[(at.0 % 4) as usize];
    budget.work(search_work(rows.len()) + 2 * search_work(back.cells.len()) + 1)?;
    budget.reserve(2 * SEEN_ENTRY)?;
    if !back.shown.on && !tables.loose.is_empty() && back.cells.insert(LOOSE) {
        for &jump in &tables.loose {
            budget.push(&mut back.senders, jump)?;
        }
    }
    let before = &rows[..rows.partition_point(|row| row.first <= at)];
    let Some(row) = before.last().filter(|row| at <= row.last) else {
        return Ok(());
    };
    if back.cells.insert(row.first) {
        for one in before.iter().rev().take_while(|one| one.first == row.first) {
            budget.push(&mut back.senders, one.jump)?;
        }
    }
    Ok(())
}

fn read_tables(
    image: &PeView<'_>,
    references: &ReferenceIndex,
    budget: &mut Budget,
) -> crate::Result<Tables> {
    let mut tables = Tables::default();
    // In the order of the addresses, so the jumps by one row come together.
    for &(base, operand) in references.relocated_between(Va(0), Va(u64::MAX), budget)? {
        budget.work(4)?;
        let jumps = |&jump: &Va| jumps_by_a_table(image, jump, operand);
        let Some(jump) = before(operand, 3).filter(jumps) else {
            continue;
        };
        let rows = &mut tables.rows[(base.0 % 4) as usize];
        let row = match rows.last() {
            Some(&row) if base <= row.last => Table { jump, ..row },
            _ if is_relocated_at(image, references, base, budget)? => Table {
                first: end_of_row(image, references, base, u64::checked_sub, budget)?,
                last: end_of_row(image, references, base, u64::checked_add, budget)?,
                jump,
            },
            _ => {
                budget.push(&mut tables.loose, jump)?;
                continue;
            }
        };
        budget.push(rows, row)?;
    }
    Ok(tables)
}

/// Whether the bytes from `jump` up to its `operand` are those of `jmp [index*4+table]`, without
/// the ESP that is no index.
fn jumps_by_a_table(image: &PeView<'_>, jump: Va, operand: Va) -> bool {
    bytes_between(image, jump, operand).is_some_and(
        |bytes| matches!(*bytes, [0xff, 0x24, sib] if sib & 0xc7 == 0x85 && sib != 0xa5),
    )
}

/// The last one of the relocated dwords in a row from `cell` on, by `step`.
fn end_of_row(
    image: &PeView<'_>,
    references: &ReferenceIndex,
    mut cell: Va,
    step: fn(u64, u64) -> Option<u64>,
    budget: &mut Budget,
) -> crate::Result<Va> {
    while let Some(next) = step(cell.0, 4).map(Va)
        && is_relocated_at(image, references, next, budget)?
    {
        cell = next;
    }
    Ok(cell)
}

/// Adds the openings of the frames whose `on` table has the handler at `at`. The table comes after
/// the jump to the RTL and has the count of its pairs, a class or zero and a handler.
fn add_pairs(
    image: &PeView<'_>,
    references: &ReferenceIndex,
    at: Va,
    back: &mut Back,
    budget: &mut Budget,
) -> crate::Result<()> {
    const FIRST: u64 = 5 + 4 + 4;
    let mut pair = 0;
    let mut cell = at;
    loop {
        budget.work(search_work(back.handlers.len()) + 4)?;
        budget.reserve(SEEN_ENTRY)?;
        if !back.handlers.insert(cell) {
            return Ok(());
        }
        if let Some(stub) = before(cell, FIRST)
            && byte_at(image, stub) == Some(0xe9)
            && count_pairs(image, references, Va(stub.0 + 5), budget)? > pair
        {
            for &(to, at) in references.relocated_between(stub, Va(stub.0 + 1), budget)? {
                add_opening(image, (to, at), back, budget)?;
            }
        }
        pair += 1;
        match before(cell, 8) {
            Some(last) if is_relocated_at(image, references, last, budget)? => cell = last,
            _ => return Ok(()),
        }
    }
}

/// The pairs of the `on` table at `table`, 0 when the bytes are not one. A finally stub with the
/// end of its function and an address after it has all but this many handlers.
fn count_pairs(
    image: &PeView<'_>,
    references: &ReferenceIndex,
    table: Va,
    budget: &mut Budget,
) -> crate::Result<u32> {
    let count = read_u32_at(image, table, budget)?.unwrap_or(0);
    for pair in 0..count {
        let class = Va(table.0 + 4 + 8 * u64::from(pair));
        budget.work(4)?;
        // The `else` comes last and has no class.
        let is_else = pair + 1 == count && read_u32_at(image, class, budget)? == Some(0);
        let holds = (is_else || is_relocated_at(image, references, class, budget)?)
            && is_relocated_at(image, references, Va(class.0 + 4), budget)?;
        if !holds {
            return Ok(0);
        }
    }
    Ok(count)
}

/// The address `len` bytes before `at`.
fn before(at: Va, len: u64) -> Option<Va> {
    at.0.checked_sub(len).map(Va)
}

fn byte_at(image: &PeView<'_>, at: Va) -> Option<u8> {
    image.loaded_byte(image.va_to_rva(at)?)
}

fn is_relocated_at(
    image: &PeView<'_>,
    references: &ReferenceIndex,
    at: Va,
    budget: &mut Budget,
) -> crate::Result<bool> {
    match read_u32_at(image, at, budget)? {
        Some(to) => references.has(Va(u64::from(to)), at, budget),
        None => Ok(false),
    }
}

/// The bytes of the direct jump at `at`.
fn jump_len(image: &PeView<'_>, at: Va) -> Option<u64> {
    match image.tail(image.va_to_rva(at)?).ok()?.first()? {
        0xe9 => Some(5),
        0xeb => Some(2),
        _ => None,
    }
}
