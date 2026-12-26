//! How the register that a call reads its target through got its value.
//!
//! The flow of the function gives the definitions of the register and, for
//! each one that loads it, those of the register that it is loaded through
//! ([`Analysis::definitions_and_loads`]). They give the [`Form`] of the call.
//!
//! Each function is asked once, with all of its sites
//! ([`VcallOptions::lot`]).

use std::ops::Range;

use super::{Assumptions, Lacks, Missing, VcallOptions, analysis_quota, unless_spent};
use crate::analysis::{Analysis, AnalysisError, Loads};
use crate::case::{degrade_text, weakness_text};
use crate::cfg::search_work;
use crate::claim::{AddressClaim, Gap, OwnerClaim, SiteClaim, SiteDoubt};
use crate::classes::{ClassId, ClassWorld};
use crate::dataflow::{DEFINITIONS, DefSite, Definitions, EAX, Gpr, HypothesisSet};
use crate::images::ImageVa;
use crate::locate::{Coverage, Exhaustion, Symbol};
use crate::strings::safe_bytes;
use crate::symbols::ImportTarget;
use crate::values::{DefEvidence, DefinitionAnswer, DefinitionQuery, Load, NotAnalyzed, Point};
use crate::x86::{
    BranchKind, DecodeError, Decoder, Instruction, Mnemonic, OperandKind, Register,
    format_instruction,
};
use crate::{Budget, CodeClass, Error, Va};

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

/// One way in which the register got its value.
#[derive(Clone, Copy, Debug)]
pub(super) struct Alternative {
    pub form: Form,
    /// For [`Form::ClassTable`].
    pub class: Option<ClassId>,
    /// Whether the address in the slot of that class stays right wherever the
    /// image is loaded, `true` without a class.
    pub slot_follows: bool,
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
    /// What the form of the call supposes, all of it accepted.
    pub assumed: Assumptions,
    /// `Returns` when some of the answer is reached only past a call that may
    /// not return. It is no supposition of an answer about the executions that
    /// reach the call.
    pub reach: HypothesisSet,
    pub lacks: Lacks,
    /// Steps of the call itself, before those of its alternatives.
    pub steps: (u32, u32),
    /// The quota that ended the work for the call.
    pub stopped: Option<Exhaustion>,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Traced {
    /// The instruction, or why there is no answer when `facts` is `None`, in
    /// [`Trace::text`].
    pub text: (u32, u32),
    pub facts: Option<Facts>,
}

/// The answers for the distinct sites, in ascending order.
#[derive(Default)]
pub(super) struct Trace {
    pub sites: Vec<(Va, Traced)>,
    alternatives: Vec<Alternative>,
    /// Pieces of `text`.
    steps: Vec<(u32, u32)>,
    text: String,
    /// Functions asked, counted again when asked again.
    pub functions: u64,
}

fn span(range: (u32, u32)) -> Range<usize> {
    range.0 as usize..range.1 as usize
}

impl Trace {
    pub fn alternatives(&self, facts: &Facts) -> &[Alternative] {
        &self.alternatives[span(facts.alternatives)]
    }

    pub fn steps(&self, steps: (u32, u32)) -> impl Iterator<Item = &str> {
        self.steps[span(steps)].iter().map(|&step| self.text(step))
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

/// What an answer of the flow is worth to the call.
enum Reading<T> {
    Proven(T, Rests),
    Stopped(Exhaustion),
    /// The flow does not prove it, for what the evidence says.
    Unproven(DefEvidence),
}

/// What a fact of the flow rests on.
#[derive(Clone, Copy, Default)]
struct Rests {
    assumed: Assumptions,
    reach: HypothesisSet,
}

impl Rests {
    fn union(self, other: Self) -> Self {
        Self {
            assumed: self.assumed.union(other.assumed),
            reach: self.reach.union(other.reach),
        }
    }

    /// What of it `accepted` does not have.
    fn refused(self, accepted: Assumptions) -> Assumptions {
        let reach = Assumptions {
            values: self.reach,
            ..Assumptions::NONE
        };
        self.assumed.union(reach).without(accepted)
    }
}

fn definitions(answer: &DefinitionAnswer) -> Reading<Definitions> {
    match answer.evidence() {
        DefEvidence::Proven {
            values,
            reach,
            program,
        } => {
            let rests = Rests {
                assumed: Assumptions { values, program },
                reach,
            };
            match answer.assert_under(values, program) {
                Some(&found) => Reading::Proven(found, rests),
                None => Reading::Unproven(answer.evidence()),
            }
        }
        DefEvidence::Incomplete(cause) => Reading::Stopped(cause),
        evidence @ (DefEvidence::Degraded(_) | DefEvidence::NotAnalyzed(_)) => {
            Reading::Unproven(evidence)
        }
    }
}

fn sites_of(found: &Definitions) -> &[DefSite] {
    match found {
        Definitions::One(site) => std::slice::from_ref(site),
        Definitions::Few(sites) => sites.as_slice(),
        Definitions::Unknown => &[],
    }
}

/// A site whose flow is asked.
struct Asked {
    at: usize,
    site: Va,
    text: (u32, u32),
    call: Call,
    function: Va,
    gap: Option<Gap>,
}

/// The classes whose VMTs a register may hold, each with a definition that loads
/// its address.
type KnownTables = Vec<(ClassId, DefSite)>;

struct Tracer<'t, 'a> {
    trace: Trace,
    classes: &'t ClassWorld<'t, 'a>,
    options: &'t VcallOptions,
    decoder: Decoder<'a>,
}

/// Traces `sites`, distinct, in ascending order and of the first image of
/// `classes`. With `stop`, a quota that ended before them, none is asked.
pub(super) fn trace<'a>(
    analysis: &mut Analysis<'a, '_>,
    classes: &ClassWorld<'_, 'a>,
    sites: &[Va],
    options: &VcallOptions,
    mut stop: Option<Exhaustion>,
) -> Result<Trace, AnalysisError> {
    // Saying that the quota ended takes work and memory of its own.
    let mut own = Budget::default();
    let decoder = match Decoder::new(analysis.image(), analysis.budget()) {
        Err(DecodeError::Budget(error)) => {
            unless_spent(&mut stop, Err::<(), _>(error))?;
            Decoder::new(analysis.image(), &mut own)
        }
        made => made,
    };
    let mut tracer = Tracer {
        trace: Trace::default(),
        classes,
        options,
        decoder: decoder.map_err(|_| Error::Malformed("vcall requires 32-bit x86 code"))?,
    };
    let answers = &mut tracer.trace.sites;
    let room = analysis.budget().allocate(answers, sites.len());
    if unless_spent(&mut stop, room)?.is_none() {
        own.allocate(answers, sites.len())?;
    }
    let unanswered = Traced {
        text: (0, 0),
        facts: None,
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
        tracer.lot(analysis, lot, &mut stop)?;
        rest = others;
    }
    // Without turns no site has an answer yet.
    if let Some(cause) = stop.filter(|_| turns.is_empty()) {
        for (at, &site) in sites.iter().enumerate() {
            tracer.trace.sites[at].1 = tracer.unasked(analysis, site, cause, located);
        }
    }
    Ok(tracer.trace)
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
    let starts = analysis.code_index()?.starts().len();
    let budget = analysis.budget();
    budget.work((sites.len() as u64).saturating_mul(search_work(starts) + 2))?;
    budget.sort(sites.len())?;
    let mut turns: Vec<Turn> = Vec::new();
    budget.allocate(&mut turns, sites.len())?;
    let starts = analysis.code_index()?.starts();
    turns.extend(sites.iter().enumerate().map(|(at, &site)| {
        let start = starts.partition_point(|start| start.va <= site);
        let first = start.checked_sub(1).and_then(|own| starts.get(own));
        let span = first
            .zip(starts.get(start))
            .map_or(u64::MAX, |(own, next)| next.va.0 - own.va.0);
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
    turns.sort_unstable();
    Ok(turns)
}

impl<'a> Tracer<'_, 'a> {
    /// Answers the sites of `lot`, or leaves them incomplete once `stop` has a
    /// quota that stands for the rest of the session.
    fn lot(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        lot: &[Turn],
        stop: &mut Option<Exhaustion>,
    ) -> Result<(), AnalysisError> {
        if stop.is_none() {
            match self.ask(analysis, lot) {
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
            self.trace.sites[at].1 = self.unasked(analysis, site, cause, true);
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
            Ok(Ok((text, call))) => (text, Some(Facts::stopped(call.offset, cause))),
            Ok(Err(text)) => (text, None),
            Err(_) => ("not analyzed".to_owned(), Some(Facts::stopped(0, cause))),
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
        self.trace.sites[at].1 = Traced { text, facts: None };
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
    ) -> Result<Option<Exhaustion>, AnalysisError> {
        let mut sites: Vec<Va> = Vec::new();
        analysis.budget().allocate(&mut sites, lot.len())?;
        sites.extend(lot.iter().map(|turn| self.trace.sites[turn.at].0));
        let claims = analysis.claims(&sites)?;
        let mut stop = claims
            .attribution
            .first_refusal
            .map(|refusal| refusal.cause)
            .filter(|cause| cause.spent());
        let mut asked: Vec<Asked> = Vec::new();
        analysis.budget().allocate(&mut asked, sites.len())?;
        for ((turn, &site), claim) in lot.iter().zip(&sites).zip(&claims.claims) {
            if let Some(one) = self.prepare(analysis.budget(), turn.at, site, claim)? {
                asked.push(one);
            }
        }
        analysis.budget().sort(asked.len())?;
        asked.sort_unstable_by_key(|one| (one.function, one.site));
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
        let (registers, loads) = analysis.definitions_and_loads(&queries)?;
        let refusal = registers.first_refusal.map(|(_, cause)| cause);
        stop = stop.or(refusal.filter(|cause| cause.spent()));
        for (one, answers) in asked.iter().zip(registers.answers.as_chunks::<2>().0) {
            // Each definition of the two registers is looked for among the
            // loads twice.
            let looks = 4 * DEFINITIONS as u64 * search_work(loads.as_slice().len());
            analysis.budget().work(looks + 1)?;
            let evidence = Evidenced {
                base: &answers[0],
                eax: &answers[1],
                loads: &loads,
            };
            let facts = self.form(analysis, one, &evidence)?;
            if let Some(cause) = facts.stopped.filter(|cause| cause.spent()) {
                stop.get_or_insert(cause);
            }
            self.trace.sites[one.at].1 = Traced {
                text: one.text,
                facts: Some(facts),
            };
        }
        Ok(stop)
    }

    /// The answer of a site that its claim and its bytes give, or what to ask
    /// of the flow.
    fn prepare(
        &mut self,
        budget: &mut Budget,
        at: usize,
        site: Va,
        claim: &AddressClaim,
    ) -> Result<Option<Asked>, AnalysisError> {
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
                Some(format!(
                    "the flow of 0x{:08x} is partial ({})",
                    start.0,
                    weakness_text(weakness)
                ))
            }
            OwnerClaim::NotRecovered { nearest, .. } => {
                let text = match nearest {
                    Some(nearest) => format!(
                        "no recovered code covers this address (nearest start 0x{:08x})",
                        nearest.0
                    ),
                    None => "no recovered code covers this address".to_owned(),
                };
                self.error(at, &text, budget)?;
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
        }
        let text = self.trace.push_text(&text, budget)?;
        if let Some(step) = step {
            facts.steps.0 = position(self.trace.steps.len())?;
            self.trace.push_step(&step, budget)?;
            facts.steps.1 = position(self.trace.steps.len())?;
        }
        self.trace.sites[at].1 = Traced {
            text,
            facts: Some(facts),
        };
        Ok(None)
    }

    /// The form of the call `one`, from what the flow says of its registers.
    fn form(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        one: &Asked,
        evidence: &Evidenced<'_>,
    ) -> Result<Facts, AnalysisError> {
        let mut facts = Facts {
            function: Some(Function {
                start: one.function,
                gap: one.gap,
            }),
            ..Facts::unknown(one.call.offset)
        };
        let base = one.call.base;
        let (found, rests) = match definitions(evidence.base) {
            Reading::Stopped(cause) => return Ok(facts.stop(cause)),
            Reading::Proven(found, rests) => (found, rests),
            Reading::Unproven(evidence) => {
                facts.lacks = facts.lacks.with(Missing::ExactFlow);
                if let Some(step) = unproven(one.function, evidence) {
                    facts.steps = self.steps(&[step], analysis.budget())?;
                }
                return Ok(facts);
            }
        };
        let known = match self.known_tables(analysis, sites_of(&found))? {
            Ok(known) => known,
            Err(cause) => return Ok(facts.stop(cause)),
        };
        if let Some(known) = known {
            if self.accept(&mut facts, rests) {
                facts.form = Form::ClassTable;
                for known in known.chunk_by(|one, next| one.0 == next.0) {
                    let mut texts = Vec::with_capacity(known.len());
                    for &(_, definition) in known {
                        texts.push(self.definition(analysis, base, definition)?);
                    }
                    let class = known[0].0;
                    let slot = self.classes.vmt(class).va.0;
                    let slot = Va(slot.wrapping_add_signed(one.call.offset.into()));
                    let slot_follows = match analysis.follows_image(slot)? {
                        Ok(follows) => follows,
                        Err(cause) => return Ok(facts.stop(cause)),
                    };
                    let one = Alternative {
                        form: Form::ClassTable,
                        class: Some(class),
                        slot_follows,
                        origin: Assumptions::NONE,
                        steps: self.steps(&texts, analysis.budget())?,
                    };
                    self.alternative(&mut facts, one, analysis.budget())?;
                }
            }
            return Ok(facts);
        }
        let (eax, eax_rests) = match definitions(evidence.eax) {
            Reading::Stopped(cause) => return Ok(facts.stop(cause)),
            Reading::Proven(eax, rests) => (eax, rests),
            Reading::Unproven(_) => (Definitions::Unknown, Rests::default()),
        };
        // EAX with the same single definition has the value of the register.
        let handed = base == EAX || (found.single().is_some() && found.single() == eax.single());

        if let Some(more) = method_pointer(one, &found, &eax, evidence.loads) {
            if self.accept(&mut facts, rests.union(eax_rests).union(more)) {
                facts.form = Form::MethodPointer;
                facts.lacks = facts.lacks.with(Missing::PointerValue);
                let step = format!(
                    "the call goes to the code at [{0}{1}], with the object at [{0}{2}], as an event does",
                    name(base),
                    signed(one.call.offset),
                    signed(one.call.offset.wrapping_add(4)),
                );
                self.add(&mut facts, Form::MethodPointer, &[step], analysis)?;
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
                name(base)
            );
            facts.steps = self.steps(&[step], analysis.budget())?;
            return Ok(facts);
        }
        let mut form = None;
        for &definition in sites_of(&found) {
            let of = match self.define(
                analysis,
                one,
                definition,
                handed,
                evidence.loads,
                &mut facts,
            )? {
                Ok(of) => of,
                Err(cause) => return Ok(facts.stop(cause)),
            };
            form = Some(match form {
                None => of,
                Some(form) if form == of => form,
                Some(_) => Form::Mixed,
            });
        }
        facts.form = form.unwrap_or(Form::Unknown);
        facts.lacks = facts.lacks.with(match facts.form {
            Form::Object => Missing::ObjectType,
            Form::ClassReference => Missing::ClassValue,
            Form::Pointer => Missing::PointerValue,
            _ => Missing::BaseDefinition,
        });
        Ok(facts)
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

    /// Adds an alternative of `form`, which `texts` describe.
    fn add(
        &mut self,
        facts: &mut Facts,
        form: Form,
        texts: &[String],
        analysis: &mut Analysis<'a, '_>,
    ) -> Result<(), Error> {
        let steps = self.steps(texts, analysis.budget())?;
        self.alternative(
            facts,
            Alternative {
                form,
                class: None,
                slot_follows: true,
                origin: Assumptions::NONE,
                steps,
            },
            analysis.budget(),
        )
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

    /// Adds what `definition` gives to the register of the call `one`, and
    /// returns its form. `handed` says that the call hands the same value over
    /// in EAX.
    fn define(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        one: &Asked,
        definition: DefSite,
        handed: bool,
        loads: &Loads,
        facts: &mut Facts,
    ) -> Result<Result<Form, Exhaustion>, AnalysisError> {
        let base = one.call.base;
        if let Some(load) = loaded(one, definition, loads).filter(|load| load.offset == 0) {
            let object = load.base;
            let mut texts = Vec::with_capacity(4);
            texts.push(format!(
                "{} is loaded from [{}] at 0x{:08x}",
                name(base),
                name(object),
                load.site.0
            ));
            let mut origin = Assumptions::NONE;
            match definitions(&load.answer) {
                Reading::Stopped(cause) => return Ok(Err(cause)),
                Reading::Proven(found, rests) => {
                    let refused = rests.refused(self.options.accepted);
                    if refused.is_empty() {
                        origin = rests.assumed;
                        facts.reach = facts.reach.union(rests.reach);
                        self.describe(analysis, object, &found, origin, &mut texts)?;
                    } else {
                        texts.push(format!(
                            "what {} holds there rests on {}, which was refused",
                            name(object),
                            joined(refused.names())
                        ));
                    }
                }
                Reading::Unproven(_) => {}
            }
            let steps = self.steps(&texts, analysis.budget())?;
            let one = Alternative {
                form: Form::Object,
                class: None,
                slot_follows: true,
                origin,
                steps,
            };
            self.alternative(facts, one, analysis.budget())?;
            return Ok(Ok(Form::Object));
        }
        let text = self.definition(analysis, base, definition)?;
        let form = match definition {
            DefSite::HandlerEntry(..) => Form::Unknown,
            _ if handed => Form::ClassReference,
            _ => Form::Pointer,
        };
        self.add(facts, form, &[text], analysis)?;
        Ok(Ok(form))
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
        known.sort_unstable();
        Ok(Ok((!known.is_empty()).then_some(known)))
    }

    /// Adds what defines `reg` to `texts`.
    fn describe(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        reg: Gpr,
        found: &Definitions,
        assumed: Assumptions,
        texts: &mut Vec<String>,
    ) -> Result<(), AnalysisError> {
        let sites = sites_of(found);
        let first = texts.len();
        for &site in sites {
            let text = self.definition(analysis, reg, site)?;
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
    let name = match analysis.call_target_name(target)? {
        Some(Symbol::Export(export)) => export.name,
        Some(Symbol::ImportThunk {
            target: ImportTarget::Name { name, .. },
            ..
        }) => name,
        _ => return Ok(None),
    };
    let text = safe_bytes(name);
    analysis.budget().work(text.len() as u64)?;
    Ok(Some(text))
}

/// The load of the register of the call `one` that `definition` is.
fn loaded<'l>(one: &Asked, definition: DefSite, loads: &'l Loads) -> Option<&'l Load> {
    match definition {
        DefSite::Operation(site, _) => loads.at(one.function, site),
        _ => None,
    }
}

/// Whether every definition of EAX, `eax`, loads the dword after the one that
/// `one` calls, through a register whose single definition there is that of
/// the register of the call, `base`. Then both registers held the same address
/// ([`crate::dataflow::Definitions`]). Gives what that rests on besides the
/// two answers.
fn method_pointer(
    one: &Asked,
    base: &Definitions,
    eax: &Definitions,
    loads: &Loads,
) -> Option<Rests> {
    let next = one.call.offset.wrapping_add(4);
    base.single()?;
    let mut rests = Rests::default();
    for &definition in sites_of(eax) {
        let load = loaded(one, definition, loads).filter(|load| load.offset == next)?;
        match definitions(&load.answer) {
            Reading::Proven(found, more) if found.single() == base.single() => {
                rests = rests.union(more);
            }
            _ => return None,
        }
    }
    (!sites_of(eax).is_empty()).then_some(rests)
}

/// What the flow says of the registers of one call.
struct Evidenced<'e> {
    base: &'e DefinitionAnswer,
    eax: &'e DefinitionAnswer,
    loads: &'e Loads,
}

impl Facts {
    fn unknown(offset: i32) -> Self {
        Self {
            offset,
            form: Form::Unknown,
            alternatives: (0, 0),
            function: None,
            assumed: Assumptions::NONE,
            reach: HypothesisSet::EMPTY,
            lacks: Lacks::default(),
            steps: (0, 0),
            stopped: None,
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
