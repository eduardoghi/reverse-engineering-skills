//! How the register that a call reads its target through got its value.
//!
//! The flow of the function gives the definitions of the register and what
//! each of them comes from ([`Analysis::traces`]). They give the [`Form`] of
//! the call, and the class of the object when something declares it
//! ([`crate::types`]).
//!
//! Each function is asked once, with all of its sites
//! ([`VcallOptions::lot`]). When it does not declare what it received and a
//! site needs that, it is asked again for those sites, after all the others
//! have their answers ([`second`]).

use std::ops::Range;

use super::flows::{FlowReader, Flows, Left, Open, Register as Held, Rests, Typed};
use super::lists::Tables;
use super::write::last_name;
use super::{Assumptions, Lacks, Missing, VcallOptions, analysis_quota, unless_spent};
use crate::analysis::{Analysis, AnalysisError};
use crate::callers::Param;
use crate::case::{degrade_text, weakness_text};
use crate::cfg::{CfgResource, search_work};
use crate::claim::{AddressClaim, Gap, OwnerClaim, SiteClaim, SiteDoubt};
use crate::classes::{ClassId, ClassWorld};
use crate::dataflow::{
    DEFINITIONS, DefSite, Definitions, EAX, GivesBack, Gpr, HypothesisSet, Reaching,
};
use crate::denial::Denial;
use crate::images::ImageVa;
use crate::locate::{Coverage, Exhaustion};
use crate::program::{ProgramSet, Supposition};
use crate::sorting::sort_by_key;
use crate::strings::safe_budgeted;
use crate::symbols::ImportTarget;
use crate::types::{
    Alt, Class, Declaration, ObjectReader, Passed, Source, Sources, Through, Type, Uses, Variable,
    may_reach_through_nil,
};
use crate::values::{DefEvidence, DefinitionQuery, NotAnalyzed, Point};
use crate::x86::{
    BranchKind, DecodeError, Decoder, Instruction, Mnemonic, OperandKind, Register,
    format_instruction,
};
use crate::{Budget, CodeClass, Error, PeView, Va};

pub(super) mod gained;
pub(super) mod second;

/// What the register of a call holds.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Form {
    /// What an object has at offset 0, the table of its class or of an
    /// interface.
    Object,
    /// The address of the VMT of a known class.
    ClassTable,
    /// What the call hands over in EAX too, as a class reference that calls a
    /// virtual class method. A pointer to a record that has the code and gets
    /// itself as the argument looks the same.
    ClassReference,
    /// A place with a method pointer, whose object the code loads into EAX.
    MethodPointer,
    /// Something that no object was read for.
    Pointer,
    /// Not the same by every path.
    Mixed,
    Unknown,
}

impl Form {
    pub fn as_str(self) -> &'static str {
        match self {
            Form::Object => "object",
            Form::ClassTable => "class-table",
            Form::ClassReference => "class-reference",
            Form::MethodPointer => "method-pointer",
            Form::Pointer => "pointer",
            Form::Mixed => "mixed",
            Form::Unknown => "unknown",
        }
    }

    /// Whether the register may hold a table of the images, so that they say
    /// where the call may go.
    pub fn reads_table(self) -> bool {
        matches!(self, Form::Object | Form::ClassTable | Form::ClassReference)
    }
}

/// What the type of the object says of the table that a call reads.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) enum Typing {
    #[default]
    Unknown,
    /// It may be wrong, since something is missing to prove it.
    Maybe,
    Proven,
}

/// One way in which the register got its value.
#[derive(Clone, Copy, Debug)]
pub(super) struct Alternative {
    pub form: Form,
    /// What the table is of. With a [`Typing`], `None` for a way that no
    /// execution gets to the call by.
    pub tables: Option<Tables>,
    /// What the definitions of the register with the object suppose.
    pub origin: Assumptions,
    /// Positions in [`Trace::steps`].
    pub steps: (u32, u32),
}

/// The function whose flow has a call.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Function {
    pub start: Va,
    /// Why another function may have the call too, `None` when no other does.
    pub gap: Option<Gap>,
}

/// What the flow says of one call.
#[derive(Clone, Copy, Debug)]
pub(super) struct Facts {
    pub offset: i32,
    pub form: Form,
    /// Positions in [`Trace::alternatives`].
    pub alternatives: (u32, u32),
    /// The start whose flow answers. It speaks only of the executions that
    /// come from there.
    pub function: Option<Function>,
    pub typing: Typing,
    /// What the form of the call and the type suppose, all of it accepted.
    pub assumed: Assumptions,
    /// `Returns` when the call, or what the frame gave to it, is reached only
    /// past a call that may not return. It is no supposition of an answer about
    /// the executions that reach the call.
    pub reach: HypothesisSet,
    pub lacks: Lacks,
    /// Steps of the call itself, before those of its alternatives.
    pub steps: (u32, u32),
    /// The quota that ended the work for the call.
    pub stopped: Option<Exhaustion>,
    /// The limit that cut the flow that holds the call.
    pub limit: Option<Exhaustion>,
    /// What may still say the class of the object, when the options let it.
    pub open: Option<Open>,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Traced {
    /// The instruction, or why there is no answer when `facts` is an error, in
    /// [`Trace::text`].
    pub text: (u32, u32),
    /// The error is the limit that cut a flow that could hold the call.
    pub facts: Result<Facts, Option<Exhaustion>>,
}

/// The answers for the distinct sites, in ascending order.
#[derive(Default)]
pub(super) struct Trace {
    /// [`Trace::put`] gives each one its answer.
    pub sites: Vec<(Va, Traced)>,
    /// What the answers are open for, each one in its place.
    open: [Option<Open>; Open::COUNT],
    alternatives: Vec<Alternative>,
    /// Pieces of `text`.
    steps: Vec<(u32, u32)>,
    text: String,
    /// Functions asked, counted again when asked again.
    pub functions: u64,
    /// The sites in the order in which they were asked.
    turns: Vec<Turn>,
    /// What the code shows against the answers, by the positions of the sites
    /// ([`super::denied`]).
    pub denied: Vec<(usize, Denial)>,
    /// The quota that ended the questions.
    pub stop: Option<Exhaustion>,
}

pub(super) fn span(range: (u32, u32)) -> Range<usize> {
    range.0 as usize..range.1 as usize
}

impl Trace {
    /// Notes what the code shows against the answer of `one`.
    fn deny(&mut self, one: &Asked, denial: Denial, budget: &mut Budget) -> Result<(), Error> {
        let called = match one.again {
            true => CALLED.program,
            false => ProgramSet::EMPTY,
        };
        // A way that gives `nil` may read a slot that is so far.
        let is_certain = !may_reach_through_nil(one.call.offset);
        let denial = denial.under(called).only_if(is_certain);
        budget.push(&mut self.denied, (one.at, denial))
    }

    /// Gives the site at `at` its answer, the only one that it gets.
    fn put(&mut self, at: usize, answer: Traced) {
        if let Some(open) = answer.facts.as_ref().ok().and_then(|facts| facts.open) {
            self.open[open as usize] = Some(open);
        }
        self.sites[at].1 = answer;
    }

    pub fn alternatives(&self, facts: &Facts) -> &[Alternative] {
        &self.alternatives[span(facts.alternatives)]
    }

    pub fn steps(&self, steps: (u32, u32)) -> impl Iterator<Item = &str> {
        self.steps[span(steps)].iter().map(|&step| self.text(step))
    }

    /// Whether no code of the first examination covers the site at `at`.
    pub fn is_unowned(&self, at: usize) -> bool {
        let traced = &self.sites[at].1;
        traced.facts.is_err() && self.text(traced.text).starts_with(UNOWNED)
    }

    pub fn text(&self, piece: (u32, u32)) -> &str {
        &self.text[span(piece)]
    }

    fn push_text(&mut self, text: &str, budget: &mut Budget) -> Result<(u32, u32), Error> {
        let start = self.text.len();
        let needed = start + text.len();
        if needed > self.text.capacity() {
            let capacity = needed.max(2 * self.text.capacity()).max(256);
            budget.reserve(capacity as u64)?;
            self.text
                .try_reserve_exact(capacity - start)
                .map_err(|_| Error::Allocation)?;
        }
        budget.work(text.len() as u64 / 16 + 1)?;
        self.text.push_str(text);
        Ok((position(start)?, position(needed)?))
    }

    fn push_step(&mut self, text: &str, budget: &mut Budget) -> Result<(), Error> {
        let step = self.push_text(text, budget)?;
        budget.push(&mut self.steps, step)
    }
}

fn position(at: usize) -> Result<u32, Error> {
    u32::try_from(at).map_err(|_| Error::Limit("memory"))
}

const NAMES: [&str; 8] = ["eax", "ebx", "ecx", "edx", "esi", "edi", "esp", "ebp"];

pub(super) fn name(reg: Gpr) -> &'static str {
    NAMES[usize::from(reg)]
}

/// The position of a register of 32 bits, but for ESP and EBP.
fn general(register: Register) -> Option<Gpr> {
    const REGISTERS: [Register; 6] = [
        Register::EAX,
        Register::EBX,
        Register::ECX,
        Register::EDX,
        Register::ESI,
        Register::EDI,
    ];
    let at = REGISTERS.iter().position(|&known| known == register)?;
    Gpr::try_from(at).ok()
}

/// `[base+n]` of 32 bits, in the segment of the data.
fn field(operand: OperandKind) -> Option<(Gpr, i32)> {
    match operand {
        OperandKind::Memory(memory)
            if memory.index == Register::None
                && memory.size.size() == 4
                && !matches!(memory.segment, Register::FS | Register::GS) =>
        {
            Some((general(memory.base)?, memory.displacement as i32))
        }
        _ => None,
    }
}

/// The answer of an address that no code can have.
const NOT_CODE: &str = "not in the code of the file";

/// How the answer starts of an address that the first examination gives no
/// owner.
const UNOWNED: &str = "no owner was found for this address";

/// What the answer adds when [`CALLED`] is refused and there is such a start
/// before the address.
const LEFT_OUT: &str = ", and a start that only a call or a jump gives was left out (called-start)";

/// What an answer that rests on the second examination of an address supposes.
const CALLED: Assumptions = Assumptions {
    values: HypothesisSet::EMPTY,
    program: ProgramSet::of(Supposition::CalledStart),
};

/// A call through a register.
#[derive(Clone, Copy)]
struct Call {
    base: Gpr,
    offset: i32,
}

impl Call {
    fn of(ins: &Instruction) -> Option<Self> {
        match ins.operands() {
            [from] if ins.mnemonic == Mnemonic::Call => {
                let (base, offset) = field(from.kind)?;
                Some(Self { base, offset })
            }
            _ => None,
        }
    }
}

/// A site whose flow is asked.
#[derive(Clone, Copy)]
struct Asked {
    at: usize,
    site: Va,
    text: (u32, u32),
    call: Call,
    function: Va,
    gap: Option<Gap>,
    /// Whether only the second examination gave it the function.
    again: bool,
}

/// The classes whose VMTs a register may hold, each with a definition that loads
/// its address.
type KnownTables = Vec<(ClassId, DefSite)>;

struct Tracer<'t, 'w, 's, 'a> {
    trace: Trace,
    classes: &'w ClassWorld<'s, 'a>,
    /// `None` when a quota ended before the lots.
    objects: Option<&'t mut ObjectReader<'w, 's, 'a>>,
    options: &'t VcallOptions,
    decoder: Decoder<'a>,
}

/// Traces `sites`, distinct, in ascending order and of the first image of
/// `classes`. With `stop`, a quota that ended before them, none is asked.
pub(super) fn trace<'w, 's, 'a>(
    analysis: &mut Analysis<'a, '_>,
    classes: &'w ClassWorld<'s, 'a>,
    objects: Option<&mut ObjectReader<'w, 's, 'a>>,
    sites: &[Va],
    options: &VcallOptions,
    mut stop: Option<Exhaustion>,
) -> Result<Trace, AnalysisError> {
    // Saying that the quota ended takes work and memory of its own.
    let mut own = Budget::default();
    let decoder = match unless_spent(&mut stop, decoder(analysis.image(), analysis.budget()))? {
        Some(decoder) => decoder,
        None => decoder(analysis.image(), &mut own)?,
    };
    let mut tracer = Tracer {
        trace: Trace::default(),
        classes,
        objects,
        options,
        decoder,
    };
    let answers = &mut tracer.trace.sites;
    let room = analysis.budget().allocate(answers, sites.len());
    if unless_spent(&mut stop, room)?.is_none() {
        own.allocate(answers, sites.len())?;
    }
    let unanswered = Traced {
        text: (0, 0),
        facts: Err(None),
    };
    answers.extend(sites.iter().map(|&site| (site, unanswered)));
    if stop.is_none() {
        unless_spent(&mut stop, analysis.prepare_locator())?;
    }
    let located = stop.is_none();
    let turns = match stop {
        None => turns(analysis, sites),
        Some(_) => Ok(Vec::new()),
    };
    let turns = unless_spent(&mut stop, turns)?.unwrap_or_default();
    let mut rest = &turns[..];
    while !rest.is_empty() {
        let functions = rest.chunk_by(|one, next| one.start == next.start);
        let sites = functions.take(options.lot.max(1)).map(<[Turn]>::len).sum();
        let (lot, others) = rest.split_at(sites);
        tracer.lot(analysis, lot, None, &mut stop)?;
        rest = others;
    }
    // Without turns no site has an answer yet.
    if let Some(cause) = stop.filter(|_| turns.is_empty()) {
        for (at, &site) in sites.iter().enumerate() {
            let answer = tracer.unasked(analysis, site, cause, located);
            tracer.trace.put(at, answer);
        }
    }
    tracer.trace.turns = turns;
    tracer.trace.stop = stop;
    Ok(tracer.trace)
}

fn decoder<'a>(image: &'a PeView<'a>, budget: &mut Budget) -> Result<Decoder<'a>, Error> {
    Decoder::new(image, budget).map_err(|error| match error {
        DecodeError::Budget(error) => error,
        _ => Error::Malformed("vcall requires 32-bit x86 code"),
    })
}

/// A site with the function that it probably belongs to, that of the nearest
/// start before it. In the order in which the sites are asked.
#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
struct Turn {
    /// Bytes from that start to the next one for each site between the two, a
    /// guess of what an answer costs that needs no flow. The largest value
    /// when one of the starts is unknown.
    cost: u64,
    /// The position of the start after the one of the function.
    start: usize,
    /// The position of the site.
    at: usize,
}

/// The turns of `sites`, distinct and in ascending order, those of the functions
/// that look cheaper for each site first, so that a large one with few sites
/// spends the quotas after the others have their answers.
fn turns(analysis: &mut Analysis<'_, '_>, sites: &[Va]) -> Result<Vec<Turn>, Error> {
    let index = analysis.code_index()?;
    let starts = index.starts().len();
    // The ones that only a call or a jump gives are searched to pass them. The
    // walks to the start before and to the one after take two searches each,
    // and the rank one.
    let passed = match starts - index.bounded_len() {
        0 => 0,
        callers => 5 * search_work(callers),
    };
    let budget = analysis.budget();
    let each = search_work(starts) + passed + 2;
    budget.work((sites.len() as u64).saturating_mul(each))?;
    budget.sort(sites.len())?;
    let mut turns: Vec<Turn> = Vec::new();
    budget.allocate(&mut turns, sites.len())?;
    let index = analysis.code_index()?;
    let starts = index.starts();
    turns.extend(sites.iter().enumerate().map(|(at, &site)| {
        let end = starts.partition_point(|start| start.va <= site);
        let own = index.bounded_before(end).next();
        let span = own
            .zip(index.bounded_from(end))
            .map_or(u64::MAX, |(own, next)| starts[next].va.0 - starts[own].va.0);
        let start = index.bounded_rank(end);
        Turn {
            cost: span,
            start,
            at,
        }
    }));
    for turns in turns.chunk_by_mut(|one, next| one.start == next.start) {
        let sites = turns.len() as u64;
        for turn in turns {
            turn.cost /= sites;
        }
    }
    sort_by_key(&mut turns, analysis.budget(), |&turn| turn)?;
    Ok(turns)
}

/// [`turns`] for a test of what it pays.
#[cfg(test)]
pub(super) fn order_sites(analysis: &mut Analysis<'_, '_>, sites: &[Va]) -> Result<(), Error> {
    turns(analysis, sites).map(drop)
}

impl<'t, 'w, 's, 'a> Tracer<'t, 'w, 's, 'a> {
    /// To ask more questions for `trace`.
    fn new(
        analysis: &mut Analysis<'a, '_>,
        trace: Trace,
        classes: &'w ClassWorld<'s, 'a>,
        objects: Option<&'t mut ObjectReader<'w, 's, 'a>>,
        options: &'t VcallOptions,
    ) -> Result<Self, Error> {
        Ok(Self {
            trace,
            classes,
            objects,
            options,
            decoder: decoder(analysis.image(), analysis.budget())?,
        })
    }

    /// Answers the sites of `lot`, or leaves them incomplete once `stop` has a
    /// quota that stands for the rest of the session. `claims` has those of the
    /// second examination of every site, and without it the first one is made.
    fn lot(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        lot: &[Turn],
        claims: Option<&[AddressClaim]>,
        stop: &mut Option<Exhaustion>,
    ) -> Result<(), AnalysisError> {
        if stop.is_none() {
            match self.ask(analysis, lot, claims) {
                Ok(found) => *stop = found,
                Err(error) => *stop = Some(analysis_quota(error)?),
            }
        }
        // What the lot did not get to. An empty text marks it.
        for &Turn { at, .. } in lot {
            let (site, traced) = self.trace.sites[at];
            if traced.text != (0, 0) {
                continue;
            }
            let cause = stop.unwrap_or(Exhaustion::BatchFlows);
            let answer = self.unasked(analysis, site, cause, true);
            self.trace.put(at, answer);
        }
        Ok(())
    }

    /// The answer of a site that a quota left out, `located` when the tables
    /// that place an address are ready. The instruction is read with work of
    /// its own, since the budget may have none.
    fn unasked(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        site: Va,
        cause: Exhaustion,
        located: bool,
    ) -> Traced {
        let code = match located {
            true => analysis
                .place(site)
                .is_ok_and(|place| place.is_backed_code()),
            false => analysis.image().code_class(site) == CodeClass::Code,
        };
        let mut own = Budget::default();
        let read = if code {
            self.read(site, &mut own)
        } else {
            Ok(Err(NOT_CODE.to_owned()))
        };
        // A refusal of the work above cannot be, and says nothing of the site.
        let (text, facts) = match read {
            Ok(Ok((text, call))) => (text, Ok(Facts::stopped(call.offset, cause))),
            Ok(Err(text)) => (text, Err(None)),
            Err(_) => ("not analyzed".to_owned(), Ok(Facts::stopped(0, cause))),
        };
        let text = self.trace.push_text(&text, &mut own).unwrap_or((0, 0));
        Traced { text, facts }
    }

    /// The call at `site` with its text, or why its bytes are none. A quota
    /// changes neither.
    fn read(
        &mut self,
        site: Va,
        budget: &mut Budget,
    ) -> Result<Result<(String, Call), String>, Error> {
        let Some(ins) = self.decode(site, budget)? else {
            return Ok(Err("no instruction decodes here".to_owned()));
        };
        let text = format_instruction(&ins);
        Ok(match Call::of(&ins) {
            Some(call) => Ok((text, call)),
            None => Err(format!("not an indirect call through a register: {text}")),
        })
    }

    fn error(&mut self, at: usize, text: &str, budget: &mut Budget) -> Result<(), AnalysisError> {
        let text = self.trace.push_text(text, budget)?;
        let facts = Err(None);
        self.trace.put(at, Traced { text, facts });
        Ok(())
    }

    /// The instruction at `va`, `None` when none decodes there.
    fn decode(&mut self, va: Va, budget: &mut Budget) -> Result<Option<Instruction>, Error> {
        match self.decoder.decode(va, budget) {
            Ok(ins) => Ok(Some(ins)),
            Err(DecodeError::Budget(error)) => Err(error),
            Err(_) => Ok(None),
        }
    }

    fn ask(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        lot: &[Turn],
        again: Option<&[AddressClaim]>,
    ) -> Result<Option<Exhaustion>, AnalysisError> {
        if let Some(claims) = again {
            let mut asked: Vec<Asked> = Vec::new();
            analysis.budget().allocate(&mut asked, lot.len())?;
            for turn in lot {
                let site = self.trace.sites[turn.at].0;
                if let Some(one) = self.prepare(analysis, turn.at, site, &claims[turn.at], true)? {
                    asked.push(one);
                }
            }
            return self.answer(analysis, &mut asked);
        }
        let mut sites: Vec<Va> = Vec::new();
        analysis.budget().allocate(&mut sites, lot.len())?;
        sites.extend(lot.iter().map(|turn| self.trace.sites[turn.at].0));
        // Only the first examination, since the second one would spend what
        // the lists of these answers still have to pay.
        let claims = analysis.first_claims(&sites)?;
        let stop = claims
            .attribution
            .first_refusal
            .map(|refusal| refusal.cause)
            .filter(|cause| cause.spent());
        let mut asked: Vec<Asked> = Vec::new();
        analysis.budget().allocate(&mut asked, sites.len())?;
        for ((turn, &site), claim) in lot.iter().zip(&sites).zip(&claims.claims) {
            if let Some(one) = self.prepare(analysis, turn.at, site, claim, false)? {
                asked.push(one);
            }
        }
        let found = self.answer(analysis, &mut asked)?;
        Ok(stop.or(found))
    }

    /// Answers `asked` by the flows of their functions and gives the first
    /// quota that stands for the rest of the session.
    fn answer(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        asked: &mut [Asked],
    ) -> Result<Option<Exhaustion>, AnalysisError> {
        analysis.budget().sort(asked.len())?;
        sort_by_key(asked, analysis.budget(), |one| (one.function, one.site))?;
        analysis.budget().work(asked.len() as u64)?;
        self.trace.functions += asked
            .chunk_by(|one, next| one.function == next.function)
            .count() as u64;
        // The register of the call and EAX, which tells a class reference and a
        // method pointer from the rest.
        let mut queries: Vec<DefinitionQuery> = Vec::new();
        analysis.budget().allocate(&mut queries, 2 * asked.len())?;
        queries.extend(asked.iter().flat_map(|one| {
            [one.call.base, EAX].map(|reg| DefinitionQuery {
                function: one.function,
                point: Point::Before(one.site),
                reg,
            })
        }));
        let Some(objects) = self.objects.as_deref_mut() else {
            return Err(Error::Malformed("a lot after the quota ended").into());
        };
        let mut reader = FlowReader::new(objects, queries.len(), analysis.budget())?;
        analysis.traces(&queries, &mut reader)?;
        let mut flows = reader.flows;
        let mut stop = super::passed::deny(analysis, objects, &mut flows)?;
        let mut kept = None;
        for (one, asked) in asked.iter().zip(queries.as_chunks::<2>().0) {
            analysis.budget().work(1)?;
            let base = flows.register(&asked[0], analysis.budget())?;
            let eax = flows.register(&asked[1], analysis.budget())?;
            let mut facts = self.form(analysis, one, (base, eax), &flows)?;
            if facts.stopped.is_none() && facts.form.reads_table() {
                self.over_table(analysis, one.function, &flows, &mut facts)?;
            }
            if one.again && facts.stopped.is_none() {
                facts.assumed = facts.assumed.union(CALLED);
            }
            if let Some(cause) = facts.stopped.filter(|cause| cause.spent()) {
                stop.get_or_insert(cause);
            }
            if let Held::Defined {
                denial: Some(denial),
                ..
            } = base
                && facts.is_of_object()
            {
                self.trace.deny(one, denial, analysis.budget())?;
            }
            if facts.may_have_targets() && kept != Some(one.function) {
                super::entered::keep(analysis, one.function)?;
                kept = Some(one.function);
            }
            let (text, facts) = (one.text, Ok(facts));
            self.trace.put(one.at, Traced { text, facts });
        }
        Ok(stop)
    }

    /// Takes the slot from `facts` when `function` writes inside the table of a class, since what the
    /// file has there may not be what the call finds.
    fn over_table(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        function: Va,
        flows: &Flows<'a>,
        facts: &mut Facts,
    ) -> Result<(), AnalysisError> {
        let Some(rva) = flows.over_table(function, analysis.budget())? else {
            return Ok(());
        };
        facts.lacks = facts.lacks.with(Missing::Slot);
        let at = analysis.image().image_base().0 + u64::from(rva);
        let step = format!("the function writes in the table of a class at 0x{at:08x}");
        facts.steps = self.steps(&[step], analysis.budget())?;
        Ok(())
    }

    /// The answer of a site that its claim and its bytes give, or what to ask
    /// of the flow. `again` tells that the claim is of the second examination.
    fn prepare(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        at: usize,
        site: Va,
        claim: &AddressClaim,
        again: bool,
    ) -> Result<Option<Asked>, AnalysisError> {
        let budget = analysis.budget();
        if let OwnerClaim::NotCode(_) = claim.owner {
            self.error(at, NOT_CODE, budget)?;
            return Ok(None);
        }
        let (text, call) = match self.read(site, budget)? {
            Ok(read) => read,
            Err(text) => {
                self.error(at, &text, budget)?;
                return Ok(None);
            }
        };
        let refusal = claim.refusal.or(claim.weakened);
        let inside = match claim.site {
            SiteClaim::InsideInstruction { start, by, .. } => Some((by, start, false)),
            SiteClaim::InsideData { start, by, .. } => Some((by, start, true)),
            SiteClaim::Unverified(SiteDoubt::ProbablyInside { by, within, .. }) => match within {
                Coverage::Inside { start, .. } => Some((by, start, false)),
                Coverage::Data { start, .. } => Some((by, start, true)),
                Coverage::Start { .. } => None,
            },
            _ => None,
        };
        if let (None, Some((by, start, data))) = (refusal, inside) {
            let what = if data {
                "table data"
            } else {
                "the instruction"
            };
            let text = format!(
                "no instruction starts here, it lies inside {what} at 0x{:08x} of the flow of 0x{:08x}",
                start.0, by.0
            );
            self.error(at, &text, budget)?;
            return Ok(None);
        }
        let mut facts = Facts::unknown(call.offset);
        let step = match claim.owner {
            _ if refusal.is_some() => None,
            OwnerClaim::Exclusive { start, .. } | OwnerClaim::Reached { start, .. } => {
                let gap = match claim.owner {
                    OwnerClaim::Reached { gap, .. } => Some(gap),
                    _ => None,
                };
                let text = self.trace.push_text(&text, budget)?;
                return Ok(Some(Asked {
                    at,
                    site,
                    text,
                    call,
                    function: start,
                    gap,
                    again,
                }));
            }
            OwnerClaim::Conflict { first, second, .. } => {
                facts.lacks = facts.lacks.with(Missing::BaseDefinition);
                Some(format!(
                    "owners disagree (0x{:08x} or 0x{:08x})",
                    first.0, second.0
                ))
            }
            OwnerClaim::Probable {
                start, weakness, ..
            } => {
                facts.lacks = facts.lacks.with(Missing::ExactFlow);
                facts.limit = weakness.limit().or(claim.cut);
                Some(format!(
                    "the flow of 0x{:08x} is partial ({})",
                    start.0,
                    weakness_text(weakness)
                ))
            }
            OwnerClaim::NotRecovered {
                nearest,
                limit,
                examined,
                ..
            } => {
                let mut text = UNOWNED.to_owned();
                if let Some(nearest) = nearest {
                    text.push_str(&format!(" (nearest start 0x{:08x})", nearest.0));
                }
                // Whoever accepts it gets the second examination.
                if !CALLED.is_subset(self.options.accepted)
                    && analysis.leaves_a_called_start(site)?
                {
                    text.push_str(LEFT_OUT);
                }
                self.error(at, &text, analysis.budget())?;
                // A flow that no limit cut could hold the call, as `case` says of a jump.
                let limit = match limit.or(claim.cut).or(claim.limit) {
                    None if examined == 0 && analysis.past_every_span(site)? => {
                        Some(Exhaustion::Cfg(CfgResource::Span))
                    }
                    limit => limit,
                };
                self.trace.sites[at].1.facts = Err(limit);
                return Ok(None);
            }
            OwnerClaim::NotCode(_) | OwnerClaim::NotAnalyzed { .. } => None,
        };
        let cause = refusal.or(match claim.owner {
            OwnerClaim::NotAnalyzed { cause, .. } => Some(cause),
            _ => None,
        });
        if let Some(cause) = cause {
            facts = Facts::stopped(call.offset, cause);
        } else if again {
            facts.assumed = CALLED;
        }
        let text = self.trace.push_text(&text, budget)?;
        if let Some(step) = step {
            facts.steps.0 = position(self.trace.steps.len())?;
            self.trace.push_step(&step, budget)?;
            facts.steps.1 = position(self.trace.steps.len())?;
        }
        let facts = Ok(facts);
        self.trace.put(at, Traced { text, facts });
        Ok(None)
    }

    /// The form of the call `one`, from what the flow says of the register that
    /// it reads through and of EAX.
    fn form(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        one: &Asked,
        (base, eax): (Held, Held),
        flows: &Flows<'a>,
    ) -> Result<Facts, AnalysisError> {
        let mut facts = Facts {
            function: Some(Function {
                start: one.function,
                gap: one.gap,
            }),
            ..Facts::unknown(one.call.offset)
        };
        let reg = one.call.base;
        let (found, rests, typed, stopped, left, open) = match base {
            Held::Stopped(cause) => return Ok(facts.stop(cause)),
            Held::Defined {
                definitions,
                rests,
                typed,
                stopped,
                left,
                open,
                ..
            } => (definitions, rests, typed, stopped, flows.left(left), open),
            Held::Unproven(evidence) => {
                facts.lacks = facts.lacks.with(Missing::ExactFlow);
                if let Some(step) = unproven(one.function, evidence) {
                    facts.steps = self.steps(&[step], analysis.budget())?;
                }
                return Ok(facts);
            }
        };
        let known = match self.known_tables(analysis, found.sites())? {
            Ok(known) => known,
            Err(cause) => return Ok(facts.stop(cause)),
        };
        if let Some(known) = known {
            if self.accept(&mut facts, rests) {
                facts.form = Form::ClassTable;
                for known in known.chunk_by(|one, next| one.0 == next.0) {
                    let mut texts = Vec::with_capacity(known.len());
                    for &(_, definition) in known {
                        texts.push(self.definition(analysis, reg, definition)?);
                    }
                    let class = known[0].0;
                    let steps = self.steps(&texts, analysis.budget())?;
                    let one = Alternative {
                        form: Form::ClassTable,
                        tables: Some(Tables::Vmt(class)),
                        origin: Assumptions::NONE,
                        steps,
                    };
                    self.alternative(&mut facts, one, analysis.budget())?;
                }
            }
            return Ok(facts);
        }
        let (eax, eax_rests, eax_left) = match eax {
            Held::Stopped(cause) => return Ok(facts.stop(cause)),
            Held::Defined {
                definitions,
                rests,
                left,
                ..
            } => (definitions, rests, flows.left(left)),
            Held::Unproven(_) => (Definitions::Unknown, Rests::default(), &[][..]),
        };
        // EAX with the same single definition has the value of the register.
        let handed = reg == EAX || (found.single().is_some() && found.single() == eax.single());

        if let Some(more) = method_pointer(one, &found, eax_left) {
            if self.accept(&mut facts, rests.union(eax_rests).union(more)) {
                facts.form = Form::MethodPointer;
                facts.lacks = facts.lacks.with(Missing::PointerValue);
                let step = format!(
                    "the call goes to the code at [{0}{1}], with the object at [{0}{2}], as an event does",
                    name(reg),
                    signed(one.call.offset),
                    signed(one.call.offset.wrapping_add(4)),
                );
                let steps = self.steps(&[step], analysis.budget())?;
                let one = Alternative {
                    form: Form::MethodPointer,
                    tables: None,
                    origin: Assumptions::NONE,
                    steps,
                };
                self.alternative(&mut facts, one, analysis.budget())?;
            }
            return Ok(facts);
        }

        let rests = if handed {
            rests.union(eax_rests)
        } else {
            rests
        };
        if !self.accept(&mut facts, rests) {
            return Ok(facts);
        }
        if found == Definitions::Unknown {
            facts.lacks = facts.lacks.with(Missing::BaseDefinition);
            let step = format!(
                "{} has more than {DEFINITIONS} definitions at the call",
                name(reg)
            );
            facts.steps = self.steps(&[step], analysis.budget())?;
            return Ok(facts);
        }
        let mut ways = Vec::with_capacity(left.len());
        for (&definition, left) in found.sites().iter().zip(left) {
            let object = self.object(analysis, definition, left)?;
            let form = match definition {
                _ if object.is_some() => Form::Object,
                DefSite::HandlerEntry(..) => Form::Unknown,
                _ if handed => Form::ClassReference,
                _ => Form::Pointer,
            };
            ways.push(Way {
                form,
                definition,
                object,
                typed: left.typed.as_ref(),
                gives_eax: left.gives_eax,
            });
        }
        facts.form = match &ways[..] {
            [] => Form::Unknown,
            [first, others @ ..] if others.iter().all(|way| way.form == first.form) => first.form,
            _ => Form::Mixed,
        };
        let of_object = facts.is_of_object();
        if let Some(cause) = stopped.filter(|_| of_object) {
            return Ok(facts.stop(cause));
        }
        facts.open = open.filter(|&open| of_object && second::may_read(open, self.options));
        match typed.filter(|typed| self.accept_type(&mut facts, typed, &ways)) {
            Some(Typed { missing: None, .. }) => facts.typing = Typing::Proven,
            Some(Typed {
                missing: Some(missing),
                ..
            }) => {
                facts.typing = Typing::Maybe;
                facts.lacks = facts.lacks.with_type(missing);
            }
            None => {
                facts.lacks = facts.lacks.with(match facts.form {
                    Form::Object => Missing::ObjectType,
                    Form::ClassReference => Missing::ClassValue,
                    Form::Pointer => Missing::PointerValue,
                    _ => Missing::BaseDefinition,
                });
            }
        }
        let said = Said {
            declaration: flows.declaration(one.function),
            passed: flows.passed(one.function),
        };
        for way in &ways {
            if let Err(cause) = self.define(analysis, reg, way, &said, &mut facts)? {
                return Ok(facts.stop(cause));
            }
        }
        Ok(facts)
    }

    /// Notes in `facts` what the type of the register rests on, when every
    /// alternative of it is a table that the call can read and all of that is
    /// accepted. A type is used whole or not at all.
    fn accept_type(&self, facts: &mut Facts, typed: &Typed, ways: &[Way<'_>]) -> bool {
        if !facts.is_of_object() {
            return false;
        }
        let table = |way: &Way<'_>| {
            way.typed.is_some_and(|(found, _)| {
                let tables = found.alts().iter().all(|alt| tables(alt).is_some());
                tables && !(found.nil() && may_reach_through_nil(facts.offset))
            })
        };
        if !ways.iter().all(table) {
            return false;
        }
        // Nothing tells the rows of an interface from those of another list.
        let found = ways.iter().filter_map(|way| way.typed);
        let all = found.flat_map(|(found, _)| found.alts()).filter_map(tables);
        let mut interfaces = all
            .clone()
            .filter(|one| matches!(one, Tables::Interface(_)));
        if let Some(one) = interfaces.next()
            && all.clone().any(|other| other != one)
        {
            return false;
        }
        let refused = typed.rests.refused(self.options.accepted);
        if refused.is_empty() {
            facts.assumed = facts.assumed.union(typed.rests.assumed);
            facts.reach = facts.reach.union(typed.rests.reach);
        } else {
            facts.lacks = facts.lacks.refusing(refused);
        }
        refused.is_empty()
    }

    /// The register of the object whose table `definition` loads, with what
    /// the flow says of it there.
    fn object(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        definition: DefSite,
        left: &Left,
    ) -> Result<Option<Object>, AnalysisError> {
        let (DefSite::Operation(site, _), Some((read, 0))) = (definition, left.load) else {
            return Ok(None);
        };
        let Some(ins) = self.decode(site, analysis.budget())? else {
            return Ok(None);
        };
        // An address through ESP or EBP is of the frame.
        let from = ins.operands().iter().find_map(|from| field(from.kind));
        Ok(from.map(|(reg, _)| Object { reg, site, read }))
    }

    /// Notes in `facts` what the answer rests on, when all of it is accepted.
    /// Without that the flow says nothing of the register, and what was
    /// refused is missing.
    fn accept(&self, facts: &mut Facts, rests: Rests) -> bool {
        let refused = rests.refused(self.options.accepted);
        if refused.is_empty() {
            facts.assumed = rests.assumed;
            facts.reach = rests.reach;
        } else {
            facts.lacks = facts.lacks.refusing(refused);
        }
        refused.is_empty()
    }

    fn steps(&mut self, texts: &[String], budget: &mut Budget) -> Result<(u32, u32), Error> {
        let start = position(self.trace.steps.len())?;
        for text in texts {
            self.trace.push_step(text, budget)?;
        }
        Ok((start, position(self.trace.steps.len())?))
    }

    fn alternative(
        &mut self,
        facts: &mut Facts,
        one: Alternative,
        budget: &mut Budget,
    ) -> Result<(), Error> {
        if facts.alternatives == (0, 0) {
            let at = position(self.trace.alternatives.len())?;
            facts.alternatives = (at, at);
        }
        budget.push(&mut self.trace.alternatives, one)?;
        facts.alternatives.1 += 1;
        Ok(())
    }

    /// Adds the alternatives of `way`, by which `reg` got its value. All of
    /// them have the same steps.
    fn define(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        reg: Gpr,
        way: &Way<'_>,
        said: &Said<'_>,
        facts: &mut Facts,
    ) -> Result<Result<(), Exhaustion>, AnalysisError> {
        let typed = way.typed.filter(|_| facts.typing != Typing::Unknown);
        let sources = typed.map(|(_, sources)| sources);
        let origins = Origins {
            sources,
            gives_eax: way.gives_eax,
            said,
            others: sources.map_or(Others::No, |sources| said.others(sources)),
        };
        let mut texts = Vec::with_capacity(4);
        let mut origin = Assumptions::NONE;
        let told = match &way.object {
            None => {
                let text = self.definition(analysis, reg, way.definition)?;
                let source = self.source(analysis, &origins, way.definition)?;
                texts.push(text + &source);
                std::slice::from_ref(&way.definition)
            }
            Some(object) => {
                texts.push(format!(
                    "{} is loaded from [{}] at 0x{:08x}",
                    name(reg),
                    name(object.reg),
                    object.site.0
                ));
                let rests = Rests {
                    assumed: Assumptions {
                        values: object.read.values,
                        ..Assumptions::NONE
                    },
                    ..Rests::default()
                };
                let refused = rests.refused(self.options.accepted);
                if refused.is_empty() {
                    origin = rests.assumed;
                    self.describe(analysis, object, origin, &origins, &mut texts)?;
                } else {
                    texts.push(format!(
                        "what {} holds there rests on {}, which was refused",
                        name(object.reg),
                        joined(refused.names())
                    ));
                }
                object.read.sites()
            }
        };
        for &(load, stores, moved) in origins.sources.map_or(&[][..], |sources| &sources.stored) {
            self.stores(load, stores, moved, &mut texts, analysis.budget())?;
        }
        for &(site, source) in origins.sources.map_or(&[][..], |sources| &sources.found) {
            let (DefSite::Entry(reg) | DefSite::HandlerEntry(_, reg) | DefSite::Operation(_, reg)) =
                site;
            if !told.contains(&site) {
                let text = self.definition(analysis, reg, site)?;
                texts.push(text + &self.source(analysis, &origins, site)?);
            }
            let budget = analysis.budget();
            match (source, said.passed(site).and_then(|passed| passed.through)) {
                (Source::Variable(cell), _) => {
                    texts.extend(self.uses(cell, false, origins.others, budget)?);
                }
                (Source::Received, Some(Through { cell, others })) => {
                    texts.extend(self.uses(cell, true, origins.others, budget)?);
                    if others {
                        texts.push("other variables of other modules give it a class too".into());
                    }
                }
                _ => {}
            }
        }
        if origins.sources.is_some_and(|sources| sources.more) {
            let mut text = "the type comes from other places too".to_owned();
            // One of them may be the callers.
            let every = crate::types::Missing::EveryCaller;
            if origins.others == Others::No && facts.lacks.types.contains(every) {
                text.push_str(ANOTHER_CALLER);
            }
            texts.push(text);
        }
        let steps = self.steps(&texts, analysis.budget())?;
        let mut one = Alternative {
            form: way.form,
            tables: None,
            origin,
            steps,
        };
        let found = typed.map(|(found, _)| found.reduced(self.classes));
        let alts = found.as_ref().map_or(&[][..], Type::alts);
        for alt in alts {
            one.tables = tables(alt);
            self.alternative(facts, one, analysis.budget())?;
        }
        if alts.is_empty() {
            self.alternative(facts, one, analysis.budget())?;
        }
        Ok(Ok(()))
    }

    /// How `site` says of what class its value is, to be put after the words for
    /// it. Empty when it does not.
    fn source(
        &self,
        analysis: &mut Analysis<'a, '_>,
        origins: &Origins<'_>,
        site: DefSite,
    ) -> Result<String, AnalysisError> {
        let found = origins.sources.and_then(|sources| {
            let mut found = sources.found.iter();
            found.find(|&&(source, _)| source == site)
        });
        Ok(match found {
            None => {
                match origins.gives_eax.filter(|&(call, _)| call == site) {
                    Some((_, GivesBack::Received)) => {
                        ", a constructor that gives back what it received in eax".to_owned()
                    }
                    Some((_, given)) if given != GivesBack::Unknown => {
                        let is_class = match given {
                            GivesBack::Number(number) | GivesBack::NumberOrReceived(number) => {
                                let va = Va(u64::from(number));
                                let cell = ImageVa { image: 0, va };
                                self.classes.find(cell, analysis.budget())?.is_some()
                            }
                            _ => false,
                        };
                        match is_class {
                        true => ", a constructor that gives back a class",
                        false => ", a constructor whose body does not show that it gives back its object",
                    }
                    .to_owned()
                    }
                    _ => String::new(),
                }
            }
            Some((site, Source::Received)) => {
                let said = origins.said;
                let text = said.declaration.map(|one| {
                    let class = |class| &self.classes.entry(class).name[..];
                    let record = one.record.map(|(of, method)| (class(of), method));
                    declared(record, one.name, one.others, analysis.budget())
                });
                let mut text = text.transpose()?.unwrap_or_default();
                if let Some(passed) = said.passed(*site)
                    && let Some(first) = passed.first
                {
                    let others = match passed.is_open() {
                        true => origins.others,
                        false => Others::No,
                    };
                    let budget = analysis.budget();
                    text.push_str(&by_callers(passed.branches, first, others, budget)?);
                }
                text
            }
            Some((_, Source::Reference)) => ", the reference of a class".to_owned(),
            Some((_, Source::Field)) => ", a published field".to_owned(),
            Some((_, Source::Constructor)) => ", a constructor".to_owned(),
            Some((_, Source::Created)) => ", the object of this constructor".to_owned(),
            Some((_, Source::Cast)) => ", the cast of as".to_owned(),
            Some(&(_, Source::Variable(cell))) => {
                let text = self.variable(cell, analysis.budget())?;
                format!(", the address of {text}, whose type no file gives")
            }
        })
    }

    /// The variable whose address is in `cell`.
    fn variable(&self, cell: ImageVa, budget: &mut Budget) -> Result<String, Error> {
        let tables = &self.classes.set().images()[cell.image];
        budget.work(tables.cell_work())?;
        let slot = tables.view().va_to_rva(cell.va);
        let import = slot.and_then(|slot| tables.imports().by_slot(slot));
        let Some((module, import)) = import else {
            return Ok("a variable".to_owned());
        };
        variable(import.target, module, budget)
    }

    /// The calls that say of what class the variable of `cell` is, with its
    /// name when `names`, and what `others` leaves open.
    fn uses(
        &self,
        cell: ImageVa,
        names: bool,
        others: Others,
        budget: &mut Budget,
    ) -> Result<Option<String>, Error> {
        let Some(objects) = &self.objects else {
            return Ok(None);
        };
        let owner = |uses: &Uses, budget: &mut Budget| {
            let name = match uses.class {
                Class::Known(class) => safe_budgeted(&self.classes.entry(class).name, budget)?,
                Class::External(class) => {
                    let symbol = objects.entries().symbols().get(class).symbol;
                    budget.work(symbol.len() as u64)?;
                    if uses.is_class {
                        safe_budgeted(last_name(symbol), budget)?
                    } else {
                        safe_budgeted(symbol, budget)?
                    }
                }
            };
            Ok::<_, Error>(match uses.is_class {
                true => format!("methods of {name}"),
                false => format!("routines whose names start with {name}"),
            })
        };
        // The words between the names take fewer than 256 bytes.
        budget.work(256)?;
        let text = match objects.found_variable(cell, budget)? {
            Variable::Unknown => return Ok(None),
            Variable::Of(uses) => {
                let (calls, give, them) = match uses.calls {
                    1 => (1, "call in this file gives", ", at"),
                    calls => (calls, "calls in this file give", ", the first at"),
                };
                let value = match names {
                    true => format!("the value of {}", self.variable(cell, budget)?),
                    false => "its value".to_owned(),
                };
                let caller = match others {
                    Others::No => "",
                    Others::Callers | Others::WithVariable => ", or another caller passes one,",
                };
                format!(
                    "{calls} {give} {value} to {}{them} 0x{:08x}, and if the variable is of \
                     another class{caller} the target may not be in the list",
                    owner(&uses, budget)?,
                    uses.first.0
                )
            }
            Variable::Several(one, other) => format!(
                "the calls in this file give the value of {} to {} at 0x{:08x} and to {} at \
                 0x{:08x}, which leaves it without a type",
                self.variable(cell, budget)?,
                owner(&one, budget)?,
                one.first.0,
                owner(&other, budget)?,
                other.first.0
            ),
        };
        Ok(Some(text))
    }

    /// The classes whose VMTs the instructions of `definitions` load, in the
    /// order of the classes, `None` when one of them does not load the address
    /// of a VMT. A number that does not follow the image is no address.
    fn known_tables(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        definitions: &[DefSite],
    ) -> Result<Result<Option<KnownTables>, Exhaustion>, Error> {
        let mut known = Vec::with_capacity(definitions.len());
        for &definition in definitions {
            let DefSite::Operation(va, _) = definition else {
                return Ok(Ok(None));
            };
            let Some(ins) = self.decode(va, analysis.budget())? else {
                return Ok(Ok(None));
            };
            let table = match ins.operands() {
                [_, from] if ins.mnemonic == Mnemonic::Mov => match from.kind {
                    OperandKind::Immediate { value, size: 4, .. } => Va(value.into()),
                    _ => return Ok(Ok(None)),
                },
                _ => return Ok(Ok(None)),
            };
            let table = ImageVa {
                image: 0,
                va: table,
            };
            let Some(class) = self.classes.find(table, analysis.budget())? else {
                return Ok(Ok(None));
            };
            let at = Va(va.0 + u64::from(ins.fields.immediate.offset));
            match analysis.follows_image(at)? {
                Ok(true) => known.push((class, definition)),
                Ok(false) => return Ok(Ok(None)),
                Err(cause) => return Ok(Err(cause)),
            }
        }
        analysis.budget().sort(known.len())?;
        sort_by_key(&mut known, analysis.budget(), |&item| item)?;
        Ok(Ok((!known.is_empty()).then_some(known)))
    }

    /// Adds what defines the register of `object` to `texts`.
    fn describe(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        object: &Object,
        assumed: Assumptions,
        origins: &Origins<'_>,
        texts: &mut Vec<String>,
    ) -> Result<(), AnalysisError> {
        let reg = object.reg;
        let sites = object.read.sites();
        let first = texts.len();
        for &site in sites {
            let text = self.definition(analysis, reg, site)?;
            let text = text + &self.source(analysis, origins, site)?;
            texts.push(if sites.len() == 1 {
                text
            } else {
                format!("by one path, {text}")
            });
        }
        if sites.is_empty() {
            texts.push(format!("{} has too many definitions there", name(reg)));
        }
        if !assumed.is_empty() {
            for text in &mut texts[first..] {
                text.push_str(&format!(" (assumes {})", joined(assumed.names())));
            }
        }
        Ok(())
    }

    /// Which instructions stored what `load` reads from a place of the frame.
    fn stores(
        &mut self,
        load: DefSite,
        stores: Definitions,
        moved: bool,
        texts: &mut Vec<String>,
        budget: &mut Budget,
    ) -> Result<(), Error> {
        let mut text = |site, budget: &mut Budget| {
            let DefSite::Operation(at, reg) = site else {
                return Ok(None);
            };
            let ins = self.decode(at, budget)?;
            Ok::<_, Error>(ins.map(|ins| (at, reg, format_instruction(&ins))))
        };
        let Some((at, _, load)) = text(load, budget)? else {
            return Ok(());
        };
        let before = match moved {
            true => ", some of it by way of another place of the frame",
            false => "",
        };
        for &store in stores.sites() {
            if let Some((from, reg, store)) = text(store, budget)? {
                texts.push(format!(
                    "{load} at 0x{:08x} reads the {} that {store} at 0x{:08x} stored{before}",
                    at.0,
                    name(reg),
                    from.0
                ));
            }
        }
        Ok(())
    }

    /// `reg` and the instruction that gave it its value.
    fn definition(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        reg: Gpr,
        definition: DefSite,
    ) -> Result<String, AnalysisError> {
        let reg = name(reg);
        Ok(match definition {
            DefSite::Entry(from) => {
                format!("{reg} is the {} that the function received", name(from))
            }
            DefSite::HandlerEntry(handler, from) => format!(
                "{reg} is the {} of the handler at 0x{:08x}, which is not followed",
                name(from),
                handler.0
            ),
            DefSite::Operation(va, from) => {
                let Some(ins) = self.decode(va, analysis.budget())? else {
                    return Ok(format!("{reg} is set at 0x{:08x}", va.0));
                };
                let text = format_instruction(&ins);
                if ins.mnemonic != Mnemonic::Call {
                    // A copy keeps the definition of the register that it read.
                    match name(from) {
                        from if from == reg => {
                            format!("{reg} is set at 0x{:08x} by {text}", va.0)
                        }
                        from => format!("{reg} is the {from} that {text} at 0x{:08x} left", va.0),
                    }
                } else if from != EAX {
                    format!(
                        "{reg} is what the call at 0x{:08x} left in {}",
                        va.0,
                        name(from)
                    )
                } else {
                    let callee = callee(analysis, &ins)?;
                    let callee = callee.map(|name| format!(" {name}")).unwrap_or_default();
                    format!("{reg} is the result of {text}{callee} at 0x{:08x}", va.0)
                }
            }
        })
    }
}

/// Where the class of what a function receives is declared, by a class and its
/// method in the RTTI, by the name of the function and `others` more, or by both.
pub(super) fn declared(
    record: Option<(&[u8], &[u8])>,
    name: Option<&[u8]>,
    others: usize,
    budget: &mut Budget,
) -> Result<String, Error> {
    // The words between the names take 64 bytes at most.
    budget.work(64)?;
    let mut text = String::new();
    if let Some((class, method)) = record {
        let class = safe_budgeted(class, budget)?;
        let method = safe_budgeted(method, budget)?;
        text = format!(", by the RTTI of {class}.{method}");
    }
    if let Some(name) = name {
        let before = if record.is_some() { " or" } else { "," };
        let name = safe_budgeted(name, budget)?;
        text.push_str(&format!("{before} by the name {name}"));
        if others > 0 {
            text.push_str(&format!(" and {others} more"));
        }
    }
    Ok(text)
}

/// What follows from a list of callers that may lack one.
const ANOTHER_CALLER: &str =
    ", and if another caller passes another class the target may not be in the list";

/// How many branches say what a function receives, and the first of them, with
/// what the callers not found, `others`, leave open.
pub(super) fn by_callers(
    branches: u32,
    first: Va,
    others: Others,
    budget: &mut Budget,
) -> Result<String, Error> {
    // The text takes 96 bytes at most, and what follows it 80.
    budget.work(if others == Others::Callers { 176 } else { 96 })?;
    let first = first.0;
    let mut text = match (branches, others) {
        (1, Others::No) => format!(", by the only branch to it that was found, at 0x{first:08x}"),
        (count, Others::No) => {
            format!(", by the {count} branches to it that were found, the first at 0x{first:08x}")
        }
        // `calls` may show others, marked `?`.
        (1, _) => format!(", by the only confirmed branch to it, at 0x{first:08x}"),
        (count, _) => {
            format!(", by the {count} confirmed branches to it, the first at 0x{first:08x}")
        }
    };
    if others == Others::Callers {
        text.push_str(ANOTHER_CALLER);
    }
    Ok(text)
}

/// The variable that `module` has as `target`.
pub(super) fn variable(
    target: ImportTarget<'_>,
    module: &[u8],
    budget: &mut Budget,
) -> Result<String, Error> {
    // The words between the names, and an ordinal, take fewer than 64 bytes.
    budget.work(64)?;
    let name = match target {
        ImportTarget::Name { name, .. } => safe_budgeted(name, budget)?,
        ImportTarget::Ordinal(ordinal) => format!("#{ordinal}"),
    };
    let module = safe_budgeted(module, budget)?;
    Ok(format!("the variable {name} of {module}"))
}

/// The name of the function that `call` goes to.
fn callee(
    analysis: &mut Analysis<'_, '_>,
    call: &Instruction,
) -> Result<Option<String>, AnalysisError> {
    let target = match call.operands() {
        [to] => match to.kind {
            OperandKind::NearBranch {
                target,
                kind: BranchKind::Near32,
            } => Va(u64::from(target)),
            _ => return Ok(None),
        },
        _ => return Ok(None),
    };
    Ok(analysis.call_target_text(target)?)
}

/// Whether every definition of EAX, which leaves `eax`, loads the dword after
/// the one that `one` calls, through a register whose single definition there
/// is that of the register of the call, `base`. Then both registers held the
/// same address ([`crate::dataflow::Definitions`]). Gives what that rests on
/// besides what the two registers do.
fn method_pointer(one: &Asked, base: &Definitions, eax: &[Left]) -> Option<Rests> {
    let next = one.call.offset.wrapping_add(4);
    base.single()?;
    let mut rests = Rests::default();
    for left in eax {
        let (read, _) = left.load.filter(|&(_, disp)| disp == next)?;
        if read.from.single() != base.single() {
            return None;
        }
        rests.assumed.values = rests.assumed.values.union(read.values);
    }
    (!eax.is_empty()).then_some(rests)
}

/// An object that a call read its table from.
struct Object {
    reg: Gpr,
    /// The load.
    site: Va,
    /// The definitions of the register right before it.
    read: Reaching,
}

/// How the register of a call got its value from one definition.
struct Way<'f> {
    form: Form,
    definition: DefSite,
    object: Option<Object>,
    /// The type of what it left, with what says so.
    typed: Option<&'f (Type, Sources)>,
    /// [`Left::gives_eax`].
    gives_eax: Option<(DefSite, GivesBack)>,
}

/// What gives the type of what a definition left.
struct Origins<'f> {
    /// `None` without a type.
    sources: Option<&'f Sources>,
    /// [`Left::gives_eax`].
    gives_eax: Option<(DefSite, GivesBack)>,
    said: &'f Said<'f>,
    others: Others,
}

/// Whether callers that were not found may pass another class, and which line
/// says that the target may then be missing from the list.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Others {
    No,
    /// That of the callers found.
    Callers,
    /// That of a variable, which says the same of its own class.
    WithVariable,
}

/// What says the class of what a function receives.
struct Said<'f> {
    /// What the function declares.
    declaration: Option<&'f Declaration<'f>>,
    /// What its callers pass when it declares nothing.
    passed: &'f [((Va, Param), Passed)],
}

impl<'f> Said<'f> {
    /// What the callers pass in the register of `site`, an entry.
    fn passed(&self, site: DefSite) -> Option<&'f Passed> {
        let of = |param: Param| site == DefSite::Entry(param.reg());
        let found = self.passed.iter().find(|((_, param), _)| of(*param));
        found.map(|(_, passed)| passed)
    }

    /// What the callers not found leave open in a type that `sources` give.
    fn others(&self, sources: &Sources) -> Others {
        let mut open = false;
        let mut variable = false;
        for &(site, source) in &sources.found {
            let passed = self.passed(site).filter(|_| source == Source::Received);
            open |= passed.is_some_and(Passed::is_open);
            variable |= matches!(source, Source::Variable(_))
                || passed.is_some_and(|passed| passed.through.is_some());
        }
        match (open, variable) {
            (false, _) => Others::No,
            (true, false) => Others::Callers,
            (true, true) => Others::WithVariable,
        }
    }
}

/// The tables of what `alt` is a reference of, `None` when it is of no class.
fn tables(alt: &Alt) -> Option<Tables> {
    match *alt {
        Alt::Meta { class, exact } => Some(match (class, exact) {
            (Class::Known(class), true) => Tables::Vmt(class),
            (Class::Known(class), false) => Tables::Below(class),
            (Class::External(class), true) => Tables::Import(class),
            (Class::External(class), false) => Tables::BelowImport(class),
        }),
        Alt::Table(kind) => Some(Tables::Interface(kind)),
        Alt::Instance { .. } | Alt::Interface(_) | Alt::Variable(_) => None,
    }
}

impl Facts {
    /// Whether the class of an object or of a reference says which tables the call reads.
    fn is_of_object(&self) -> bool {
        matches!(self.form, Form::Object | Form::ClassReference)
    }

    /// Whether the answer names where the call goes, unless the lists take that
    /// from it.
    fn may_have_targets(&self) -> bool {
        let known = match self.form {
            Form::ClassTable => true,
            Form::Object | Form::ClassReference => self.typing != Typing::Unknown,
            _ => false,
        };
        known && self.stopped.is_none() && self.lacks == Lacks::default()
    }

    fn unknown(offset: i32) -> Self {
        Self {
            offset,
            form: Form::Unknown,
            alternatives: (0, 0),
            function: None,
            typing: Typing::Unknown,
            assumed: Assumptions::NONE,
            reach: HypothesisSet::EMPTY,
            lacks: Lacks::default(),
            steps: (0, 0),
            stopped: None,
            limit: None,
            open: None,
        }
    }

    fn stopped(offset: i32, cause: Exhaustion) -> Self {
        Self::unknown(offset).stop(cause)
    }

    /// The same without an answer, since the quota `cause` ran out.
    fn stop(self, cause: Exhaustion) -> Self {
        Self {
            steps: self.steps,
            function: self.function,
            stopped: Some(cause),
            ..Self::unknown(self.offset)
        }
    }
}

/// Why the flow of `function` proves no register at a call.
fn unproven(function: Va, evidence: DefEvidence) -> Option<String> {
    let why = match evidence {
        DefEvidence::Degraded(cause) => degrade_text(cause),
        DefEvidence::NotAnalyzed(NotAnalyzed::Unreached) => {
            "no path that it follows gets to the call".to_owned()
        }
        _ => return None,
    };
    Some(format!(
        "the flow of 0x{:08x} does not say what the register holds ({why})",
        function.0
    ))
}

fn joined(names: impl Iterator<Item = &'static str>) -> String {
    names.collect::<Vec<_>>().join(", ")
}

/// `offset` as the operand of an address, empty for 0.
fn signed(offset: i32) -> String {
    match offset {
        0 => String::new(),
        _ if offset < 0 => format!(" - {:#x}", offset.unsigned_abs()),
        _ => format!(" + {offset:#x}"),
    }
}
