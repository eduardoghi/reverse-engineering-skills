//! Of what class the objects of a function are.
//!
//! The type of a definition is that of what any execution of it leaves in its
//! register, so it is the join over the definitions that its instruction
//! reads. Those of a loop read each other, and the types are the smallest that
//! agree with all of them, from no value up. Each alternative of a type is
//! followed apart from the others and the results are joined, so a larger type
//! never gives a smaller one and the answer does not depend on the order.
//!
//! What an alternative stops at gives a definition a reason to have no type,
//! and all that is reached through it. The reasons are looked for once the
//! types are settled, and the one given does not depend on what else was
//! asked.

use super::fields::{Fields, NIL_REACH};
use super::{Alt, Basis, Declaration, EntryReader, Type, TypeAnswer, TypeEvidence, Unknown};
use crate::abi::Target;
use crate::classes::ClassWorld;
use crate::dataflow::{DefSite, EAX, ECX, EDX, Gpr, Part};
use crate::dataflow::{HypothesisSet, Origin, Reaching, Reader, Unfollowed};
use crate::denial::Denial;
use crate::images::ImageVa;
use crate::interfaces::{InterfaceKey, Interfaces};
use crate::methods::MethodWorld;
use crate::program::{ProgramSet, Supposing};
use crate::sorting::sort_by_key;
use crate::values::{AskedValue, Trace, doubt};
use crate::{Budget, Result, Rva, Va};
use iced_x86::Register;

mod allocators;
mod answers;
mod calls;
mod kept;
mod reasons;
mod sources;
#[cfg(test)]
mod tests;
mod variables;
mod writes;

use allocators::Allocators;
use answers::{Answers, Id};
pub(super) use calls::Role;
pub use kept::Passed;
use kept::Routines;
use reasons::Reasons;
pub use sources::{Handed, Source, Sources};
use variables::Variables;
pub use variables::{Through, Uses, Variable};

/// Work of joining two answers, with the search of the result among those
/// that are kept.
const JOIN_WORK: u64 = 4;

/// Reads the lists of the functions of a set of images. It keeps its buffers
/// from one to the next, and pays for them only when they grow.
pub struct ObjectReader<'w, 's, 'a> {
    entries: EntryReader<'w, 's, 'a>,
    fields: Fields,
    routines: Routines,
    allocators: Allocators,
    variables: Variables<'a>,
    past: Option<(HypothesisSet, ProgramSet)>,
    answers: Answers,
    nodes: Vec<Node>,
    /// The definitions that read each one, as pairs in order.
    users: Vec<(u32, u32)>,
    /// Those to look at again, or where a reason goes on from.
    pending: Vec<u32>,
    reasons: Reasons,
    /// Those of the look that leaves out what only a limit says.
    past_limits: Reasons,
    /// What the loads rest on by a write that is only supposed, by the definition.
    supposed: Vec<(u32, HypothesisSet)>,
    asked: Vec<Id>,
    /// The same against the questions themselves, by their places, in order.
    denied_asked: Vec<(usize, Denial)>,
    /// Whether what only a limit of the search for the writes says is left out.
    is_past_limits: bool,
    /// The questions whose value has a class when it is, by their places, in order.
    held: Vec<usize>,
    wants_created: bool,
    /// That of the [`Origin::Created`] of the list, when it is wanted.
    created: Option<DefSite>,
}

/// What is known of a definition of the list being read.
#[derive(Clone, Copy)]
struct Node {
    role: Role,
    /// Its type so far.
    found: Id,
    pending: bool,
    /// Whether what it leaves can come from the [`Origin::Created`] of the list.
    created: bool,
}

/// The answers to the questions of one list, until the next one is read.
pub struct Objects<'r> {
    image: usize,
    variables: &'r Variables<'r>,
    routines: &'r Routines,
    answers: &'r Answers,
    asked: &'r [Id],
    nodes: &'r [Node],
    /// What the flow of the list supposes about the program.
    program: ProgramSet,
    reasons: &'r Reasons,
    denied_asked: &'r [(usize, Denial)],
    held: &'r [usize],
    created: Option<DefSite>,
}

impl Objects<'_> {
    pub fn len(&self) -> usize {
        self.asked.len()
    }

    pub fn is_empty(&self) -> bool {
        self.asked.is_empty()
    }

    /// The type of the value of `asked`, a place in [`Trace::asked`].
    pub fn get(&self, asked: usize) -> &TypeAnswer {
        self.answers.get(self.asked[asked])
    }

    /// The type of what `site`, a definition of `trace`, leaves, `None` when
    /// it has none. The reasons are only in the answers to the questions.
    pub fn left(
        &self,
        trace: &Trace,
        site: DefSite,
        budget: &mut Budget,
    ) -> Result<Option<TypeAnswer>> {
        let at = trace.position(site, budget)?;
        let found = self.answers.get(self.nodes[at].found);
        let typed = self.reasons.of[at].is_none();
        Ok(typed.then(|| found.under(Basis::on(self.program))))
    }
}

/// What one instruction makes of what it reads.
struct Step {
    /// The part with a type.
    found: TypeAnswer,
    /// Why the rest has none.
    stop: Option<TypeAnswer>,
}

/// The evidence of what a routine receives when nothing says it.
const UNDECLARED: TypeEvidence = TypeEvidence::Unknown(Unknown::NoSignature);

/// No value so far.
const NOTHING: TypeAnswer = TypeAnswer::nothing();

impl Step {
    fn new() -> Self {
        Self {
            found: NOTHING,
            stop: None,
        }
    }

    /// One more thing that the value can be.
    fn add(&mut self, answer: TypeAnswer) {
        match answer.evidence() {
            TypeEvidence::Proven(_) | TypeEvidence::Candidate { .. } | TypeEvidence::TooMany => {
                self.found = self.found.join(answer);
            }
            _ => {
                self.stop = Some(match self.stop {
                    Some(stop) if stop.distance() >= answer.distance() => stop,
                    _ => answer,
                });
            }
        }
    }

    fn stop(&mut self, why: Unknown) {
        self.add(TypeAnswer::unknown(why));
    }

    fn proven(&mut self, found: Type, program: ProgramSet) {
        self.add(TypeAnswer::proven(found, Basis::on(program)));
    }
}

impl<'w, 's, 'a> ObjectReader<'w, 's, 'a> {
    pub fn new(
        classes: &'w ClassWorld<'s, 'a>,
        methods: &'w MethodWorld<'a>,
        budget: &mut Budget,
    ) -> Result<Self> {
        Ok(Self {
            entries: EntryReader::new(classes, methods, budget)?,
            fields: Fields::new(classes, budget)?,
            routines: Routines::default(),
            allocators: Allocators::default(),
            variables: Variables::default(),
            past: None,
            answers: Answers::default(),
            nodes: Vec::new(),
            users: Vec::new(),
            pending: Vec::new(),
            reasons: Reasons::default(),
            past_limits: Reasons::default(),
            supposed: Vec::new(),
            asked: Vec::new(),
            denied_asked: Vec::new(),
            is_past_limits: false,
            held: Vec::new(),
            wants_created: true,
            created: None,
        })
    }

    /// Whether it also reads the calls that use the variables of other modules,
    /// which give their class only as a candidate ([`Variable`]).
    pub fn with_variables(mut self, wanted: bool) -> Self {
        self.variables.wanted = wanted;
        self
    }

    /// Under what the lists go on through the places of the frame that the
    /// dataflow lost, for who reads them for it
    /// ([`crate::values::TraceReader::past`]).
    pub fn with_places(mut self, past: Option<(HypothesisSet, ProgramSet)>) -> Self {
        self.past = past;
        self
    }

    pub fn past(&self) -> Option<(HypothesisSet, ProgramSet)> {
        self.past
    }

    /// Whether it also gives the interface that the name of a routine says that
    /// it receives, by the types of `interfaces`.
    pub(crate) fn with_interfaces(mut self, interfaces: Option<&'w Interfaces<'a>>) -> Self {
        self.entries.interfaces = interfaces;
        self
    }

    /// Whether it also says of what class the object of a constructor is past
    /// the call that gives it ([`Origin::Created`]), as a new reader does.
    pub fn with_created(mut self, wanted: bool) -> Self {
        self.wants_created = wanted;
        self
    }

    pub fn entries(&self) -> &EntryReader<'w, 's, 'a> {
        &self.entries
    }

    /// What the calls say of the variable of a [`Source::Variable`], among
    /// those that were read.
    pub fn found_variable(&self, cell: ImageVa, budget: &mut Budget) -> Result<Variable> {
        let found = self.variables.get(cell, budget)?;
        Ok(found.unwrap_or(Variable::Unknown))
    }

    /// What the routine at `code` declares of what it receives, for a
    /// [`Source::Received`] of its list.
    pub fn declaration(&mut self, code: ImageVa, budget: &mut Budget) -> Result<Declaration<'a>> {
        self.entries.declaration(code, budget)
    }

    /// Whether the arguments of a call to `target`, in the image at `image`,
    /// say what it gives back, so that a list needs them.
    pub fn wants(&mut self, image: usize, target: Target, budget: &mut Budget) -> Result<bool> {
        Ok(self.role(image, target, budget)? != Role::Other)
    }

    /// Answers the questions of `trace`, of a function of the image at
    /// `image`. A budget that ends leaves no answer.
    pub fn read(
        &mut self,
        image: usize,
        trace: &Trace,
        budget: &mut Budget,
    ) -> Result<Objects<'_>> {
        self.start(image, trace, budget)?;
        self.settle(image, trace, budget)?;
        self.suppose(image, trace, budget)?;
        self.explain(image, trace, budget)?;
        self.asked.clear();
        self.denied_asked.clear();
        budget.allocate(&mut self.asked, trace.asked().len())?;
        let mut program = ProgramSet::EMPTY;
        for (at, asked) in trace.asked().iter().enumerate() {
            let answer = match asked {
                Ok(asked) => {
                    program = program.union(asked.program);
                    let (answer, denial) = self.ask(image, trace, (at, asked), budget)?;
                    match denial {
                        Some(denial) => {
                            budget.push(&mut self.denied_asked, (at, denial))?;
                            TypeAnswer::unknown(Unknown::Overwritten)
                        }
                        None if trace.is_cut()
                            && answer.hint().is_some()
                            && !self.has_past_limits(at, budget)? =>
                        {
                            debug_assert!(false, "a limit gives a class that is denied without it");
                            TypeAnswer::unknown(Unknown::Overwritten)
                        }
                        None => {
                            let to = Reader::Asked(at as u32);
                            answer.under(Basis {
                                values: self.supposed(image, trace, to, &answer, budget)?,
                                ..Basis::FILES
                            })
                        }
                    }
                }
                Err(why) => TypeAnswer::refused(*why),
            };
            let id = self.answers.keep(answer, budget)?;
            self.asked.push(id);
        }
        Ok(Objects {
            image,
            variables: &self.variables,
            routines: &self.routines,
            answers: &self.answers,
            asked: &self.asked,
            nodes: &self.nodes,
            program,
            reasons: &self.reasons,
            denied_asked: &self.denied_asked,
            held: &self.held,
            created: self.created,
        })
    }

    /// Whether the question at `at` has a class when no limit of the search for the writes denies
    /// it. What a limit says only takes classes, so one that has none then has none at all.
    fn has_past_limits(&self, at: usize, budget: &mut Budget) -> Result<bool> {
        budget.work(crate::cfg::search_work(self.held.len()))?;
        Ok(self.held.binary_search(&at).is_ok())
    }

    /// The type of the value of `asked`, at `at` in [`Trace::asked`], and what denies it there.
    fn ask(
        &self,
        image: usize,
        trace: &Trace,
        (at, asked): (usize, &AskedValue),
        budget: &mut Budget,
    ) -> Result<(TypeAnswer, Option<Denial>)> {
        let answer = self.answer(trace, asked, budget)?;
        let to = Reader::Asked(at as u32);
        let denial = match self.overwritten(image, trace, to, &answer, budget)? {
            None => self.denied(image, trace, to, &answer, &answer, budget)?,
            denial => denial,
        };
        Ok((answer, denial))
    }

    /// Puts no value in every definition and finds which one reads which.
    fn start(&mut self, image: usize, trace: &Trace, budget: &mut Budget) -> Result<()> {
        let origins = trace.origins();
        self.answers.clear(budget)?;
        let nothing = self.answers.keep(NOTHING, budget)?;
        self.nodes.clear();
        self.users.clear();
        self.is_past_limits = false;
        self.held.clear();
        self.supposed.clear();
        self.pending.clear();
        self.created = None;
        budget.work(origins.len() as u64)?;
        self.reasons.start(origins.len(), budget)?;
        budget.allocate(&mut self.nodes, origins.len())?;
        budget.allocate(&mut self.pending, origins.len())?;
        for (at, (site, origin)) in origins.iter().enumerate() {
            let created = self.wants_created && matches!(origin, Origin::Created);
            if created {
                self.created = Some(*site);
                self.pending.push(at as u32);
            }
            let role = match *origin {
                Origin::Call { target, .. } => self.role(image, target, budget)?,
                _ => Role::Other,
            };
            self.nodes.push(Node {
                role,
                found: nothing,
                pending: true,
                created,
            });
            if let Some(read) = needed(origin, role) {
                for &site in read.sites() {
                    let from = trace.position(site, budget)?;
                    budget.push(&mut self.users, (from as u32, at as u32))?;
                }
            }
        }
        budget.sort(self.users.len())?;
        sort_by_key(&mut self.users, budget, |&item| item)?;
        // Marks each definition that the object of the constructor gets to, once.
        while let Some(at) = self.pending.pop() {
            self.visit_users(at, budget, |reader, user| {
                if !std::mem::replace(&mut reader.nodes[user as usize].created, true) {
                    reader.pending.push(user);
                }
            })?;
        }
        // The last one is looked at first.
        self.pending.extend((0..origins.len() as u32).rev());
        Ok(())
    }

    fn settle(&mut self, image: usize, trace: &Trace, budget: &mut Budget) -> Result<()> {
        while let Some(at) = self.pending.pop() {
            self.nodes[at as usize].pending = false;
            let step = self.step(image, trace, at as usize, budget)?;
            budget.work(JOIN_WORK)?;
            let found = step.found.under(Basis {
                values: self.supposed_at(at, budget)?,
                ..Basis::FILES
            });
            let before = *self.answers.get(self.nodes[at as usize].found);
            let found = self.answers.keep(before.join(found), budget)?;
            if found == self.nodes[at as usize].found {
                continue;
            }
            self.nodes[at as usize].found = found;
            self.visit_users(at, budget, |reader, user| {
                let node = &mut reader.nodes[user as usize];
                if !std::mem::replace(&mut node.pending, true) {
                    reader.pending.push(user);
                }
            })?;
        }
        Ok(())
    }

    /// What the definition at `at` rests on by a write of a routine that is only supposed.
    fn supposed_at(&self, at: u32, budget: &mut Budget) -> Result<HypothesisSet> {
        if self.supposed.is_empty() {
            return Ok(HypothesisSet::EMPTY);
        }
        budget.work(crate::cfg::search_work(self.supposed.len()))?;
        let found = self.supposed.binary_search_by(|&(own, _)| {
            crate::look();
            own.cmp(&at)
        });
        Ok(found.map_or(HypothesisSet::EMPTY, |found| self.supposed[found].1))
    }

    /// Gives a reason to each definition that needs one that has no type.
    fn explain(&mut self, image: usize, trace: &Trace, budget: &mut Budget) -> Result<()> {
        for at in 0..self.nodes.len() {
            let step = self.step(image, trace, at, budget)?;
            let found = *self.answers.get(self.nodes[at].found);
            let stop = step.stop.or(found.hint().is_none().then_some(found));
            if let Some(stop) = stop {
                let id = self.answers.keep(stop, budget)?;
                budget.push(&mut self.reasons.stopped, (id, at as u32))?;
            }
        }
        budget.sort(self.reasons.stopped.len())?;
        let answers = &self.answers;
        sort_by_key(&mut self.reasons.stopped, budget, |&(id, at)| {
            (std::cmp::Reverse(answers.get(id).distance()), at)
        })?;
        for reason in 0..self.reasons.stopped.len() {
            self.spread(reason, budget)?;
        }
        // Only now does each object have every type that it can have. A table that was read from an
        // object can be what is written in another one, so each denial is followed by a new look.
        // What holds on every path comes first, since what one path may do would hide it.
        if trace.writes_any() {
            self.look(image, trace, false, budget)?;
        }
        if trace.is_cut() {
            self.look_past_limits(image, trace, budget)?;
        }
        if trace.reaches_any() {
            self.look(image, trace, true, budget)?;
        }
        Ok(())
    }

    /// Notes which questions have a class when no limit of the search for the writes denies it. The
    /// reasons that it finds are its own.
    fn look_past_limits(&mut self, image: usize, trace: &Trace, budget: &mut Budget) -> Result<()> {
        self.past_limits.copy(&self.reasons, budget)?;
        std::mem::swap(&mut self.reasons, &mut self.past_limits);
        self.is_past_limits = true;
        self.look(image, trace, true, budget)?;
        for (at, asked) in trace.asked().iter().enumerate() {
            if let Ok(asked) = asked
                && let (answer, None) = self.ask(image, trace, (at, asked), budget)?
                && answer.hint().is_some()
            {
                budget.push(&mut self.held, at)?;
            }
        }
        self.is_past_limits = false;
        std::mem::swap(&mut self.reasons, &mut self.past_limits);
        Ok(())
    }

    /// Takes the type from each definition that what the function writes denies, by what some path
    /// may leave too when `by_path`.
    fn look(
        &mut self,
        image: usize,
        trace: &Trace,
        by_path: bool,
        budget: &mut Budget,
    ) -> Result<()> {
        let mut looks = true;
        while std::mem::take(&mut looks) {
            for (at, &(site, origin)) in trace.origins().iter().enumerate() {
                budget.work(1)?;
                let Origin::Load { base, .. } = origin else {
                    continue;
                };
                if self.reasons.of[at].is_some() {
                    continue;
                }
                let object = self.found(trace, &base, budget)?;
                let to = Reader::Load(site);
                let mut denial = self.overwritten(image, trace, to, &object, budget)?;
                if denial.is_none() {
                    denial = self.changed_field(image, trace, at, budget)?;
                }
                if by_path && denial.is_none() {
                    denial = self.denied(image, trace, to, &object, &object, budget)?;
                }
                if by_path && denial.is_none() {
                    let field = *self.answers.get(self.nodes[at].found);
                    let to = Reader::Field(site);
                    denial = self.denied(image, trace, to, &field, &object, budget)?;
                }
                if let Some(denial) = denial {
                    budget.push(&mut self.reasons.denied, denial)?;
                    let stop = TypeAnswer::unknown(Unknown::Overwritten);
                    let id = self.answers.keep(stop, budget)?;
                    budget.push(&mut self.reasons.stopped, (id, at as u32))?;
                    self.spread(self.reasons.stopped.len() - 1, budget)?;
                    looks = true;
                }
            }
        }
        Ok(())
    }

    /// Gives a reason to its definition and to those that need it. The first one to get to a
    /// definition is the one that it has.
    fn spread(&mut self, reason: usize, budget: &mut Budget) -> Result<()> {
        budget.work(1)?;
        let first = self.reasons.stopped[reason].1;
        let reason = reason as u32;
        if self.reasons.of[first as usize].is_some() {
            return Ok(());
        }
        self.reasons.of[first as usize] = Some(reason);
        budget.push(&mut self.pending, first)?;
        while let Some(at) = self.pending.pop() {
            self.visit_users(at, budget, |reader, user| {
                let own = &mut reader.reasons.of[user as usize];
                if own.is_none() {
                    *own = Some(reason);
                    reader.pending.push(user);
                }
            })?;
        }
        Ok(())
    }

    fn visit_users(
        &mut self,
        at: u32,
        budget: &mut Budget,
        mut visit: impl FnMut(&mut Self, u32),
    ) -> Result<()> {
        budget.work(crate::cfg::search_work(self.users.len()) + 1)?;
        let first = self.users.partition_point(|&(from, _)| {
            crate::look();
            from < at
        });
        for index in first..self.users.len() {
            budget.work(1)?;
            crate::look();
            let (from, user) = self.users[index];
            if from != at {
                break;
            }
            visit(self, user);
        }
        Ok(())
    }

    /// The types so far of the definitions of `read`.
    fn found(&self, trace: &Trace, read: &Reaching, budget: &mut Budget) -> Result<TypeAnswer> {
        let mut found = NOTHING;
        for &site in typing(self.created, read, budget)? {
            budget.work(JOIN_WORK)?;
            let node = &self.nodes[trace.position(site, budget)?];
            found = found.join(*self.answers.get(node.found));
        }
        Ok(found.under(Basis {
            values: read.values,
            ..Basis::FILES
        }))
    }

    fn answer(&self, trace: &Trace, asked: &AskedValue, budget: &mut Budget) -> Result<TypeAnswer> {
        let read = &asked.read;
        if read.sites().is_empty() {
            return Ok(TypeAnswer::unknown(Unknown::ManyDefinitions));
        }
        let mut reason = None;
        for &site in read.sites() {
            let own = self.reasons.of[trace.position(site, budget)?];
            reason = match (reason, own) {
                (Some(one), Some(two)) => Some(u32::min(one, two)),
                (one, two) => one.or(two),
            };
        }
        if let Some(reason) = reason {
            let stop = self.answers.get(self.reasons.stopped[reason as usize].0);
            // Each side of a conflict rests on the flow of the list too.
            return Ok(stop.under(Basis::on(asked.program)));
        }
        let found = self.found(trace, read, budget)?;
        if found.hint().is_some_and(|(found, _)| *found == Type::NONE) {
            return Ok(match doubt(asked.program) {
                Some(cause) => TypeAnswer::degraded(cause),
                None => TypeAnswer::unknown(Unknown::NoValue),
            });
        }
        // Its address is no object.
        let address = |alt: &Alt| matches!(alt, Alt::Variable(_));
        if found
            .hint()
            .is_some_and(|(found, _)| found.alts().iter().any(address))
        {
            return Ok(TypeAnswer::unknown(Unknown::Variable));
        }
        Ok(found.under(Basis {
            reach: asked.reach,
            program: asked.program,
            ..Basis::FILES
        }))
    }

    /// What the definition at `at` leaves in its register, by the types so far
    /// of what it reads.
    fn step(
        &mut self,
        image: usize,
        trace: &Trace,
        at: usize,
        budget: &mut Budget,
    ) -> Result<Step> {
        budget.work(1)?;
        let (site, origin) = trace.origins()[at];
        let mut step = Step::new();
        match origin {
            Origin::Entry => {
                let code = ImageVa {
                    image,
                    va: trace.function(),
                };
                step.add(match site {
                    DefSite::Entry(reg) => self.entry(code, reg, budget)?,
                    _ => TypeAnswer::unknown(Unknown::HandlerEntry),
                });
            }
            Origin::Created if self.created.is_none() => step.stop(Unknown::Created),
            Origin::Created => step = self.created(image, trace.function(), budget)?,
            Origin::Constant {
                value: 0,
                part: Part::Full,
                ..
            } => step.proven(Type::NIL, ProgramSet::EMPTY),
            Origin::Constant {
                value,
                part: Part::Full,
                address: true,
            } => {
                let va = Va(u64::from(value));
                let vmt = ImageVa { image, va };
                match self.classes().find(vmt, budget)? {
                    Some(class) => step.proven(
                        Type::of(Alt::Meta {
                            class: super::Class::Known(class),
                            exact: true,
                        }),
                        ProgramSet::EMPTY,
                    ),
                    None => step.stop(Unknown::NotAnObject),
                }
            }
            Origin::Constant { .. } => step.stop(Unknown::NotAnObject),
            Origin::Cell { at, address } => {
                let cell = ImageVa { image, va: at };
                let class = if address {
                    self.entries.class_in(cell, budget)?
                } else {
                    Err(Unknown::Address)
                };
                match class {
                    Ok((class, program)) => {
                        step.proven(Type::of(Alt::Meta { class, exact: true }), program);
                    }
                    Err(Unknown::ImportedVariable) => match self.variable(cell, budget)? {
                        Variable::Of(uses) => {
                            let held = Type::of(Alt::Variable(uses.class));
                            let held = TypeAnswer::proven(held, Basis::on(uses.program()));
                            step.add(held.lacking(super::Missing::VariableType));
                        }
                        _ => step.stop(Unknown::ImportedVariable),
                    },
                    Err(why) => step.stop(why),
                }
            }
            Origin::Load { ref base, disp } => {
                if base.sites().is_empty() {
                    step.stop(Unknown::ManyDefinitions);
                }
                let object = self.found(trace, base, budget)?;
                self.load(&object, disp, &mut step, budget)?;
            }
            Origin::Held { ref entry, reach } => {
                let held = self.found(trace, entry, budget)?;
                step.add(held.under(Basis {
                    reach,
                    changers: trace.changers(site, budget)?,
                    ..Basis::FILES
                }));
            }
            Origin::Stored {
                ref value,
                nil,
                reach,
                program,
                ..
            } => {
                let mut held = self.found(trace, value, budget)?;
                if nil {
                    held = held.join(TypeAnswer::proven(Type::NIL, Basis::FILES));
                }
                step.add(held.under(Basis {
                    reach,
                    program,
                    changers: trace.changers(site, budget)?,
                    ..Basis::FILES
                }));
            }
            Origin::Call { ref arguments, .. } => match arguments {
                Some(arguments) => {
                    let role = self.nodes[at].role;
                    self.call(trace, role, arguments, &mut step, budget)?;
                }
                None => step.stop(Unknown::NoResult),
            },
            Origin::Unfollowed(Unfollowed::Unread(cause)) => {
                step.add(TypeAnswer::incomplete(cause));
            }
            Origin::Unfollowed(why) => step.stop(why.into()),
        }
        Ok(step)
    }

    fn classes(&self) -> &'w ClassWorld<'s, 'a> {
        self.entries.classes()
    }

    /// What `reg` has as the routine at `code` starts, by what the routine
    /// declares. When it declares nothing, by its callers once they were read.
    fn entry(&mut self, code: ImageVa, reg: Gpr, budget: &mut Budget) -> Result<TypeAnswer> {
        let declared = match self.routines.entry((code, reg), budget)? {
            Some(answer) => answer,
            None => {
                let answer = self.read_entry(code, reg, budget)?;
                self.routines.keep_entry((code, reg), answer, budget)?;
                answer
            }
        };
        if declared.evidence() == UNDECLARED
            && let Some(passed) = self.routines.passed((code, reg), budget)?
        {
            return Ok(passed.answer);
        }
        Ok(declared)
    }

    /// What the callers of the routine at `code` pass in `reg`, `None` when
    /// nobody read them.
    pub fn passed(&self, code: ImageVa, reg: Gpr, budget: &mut Budget) -> Result<Option<Passed>> {
        Ok(self.routines.passed((code, reg), budget)?.copied())
    }

    /// Keeps what the callers of a routine pass, once for each register, for
    /// the lists that are read from here on. It counts only when the routine
    /// declares nothing of the register ([`Objects::handed`]).
    pub fn keep_passed(
        &mut self,
        code: ImageVa,
        reg: Gpr,
        passed: Passed,
        budget: &mut Budget,
    ) -> Result<()> {
        self.routines.keep_passed((code, reg), passed, budget)
    }

    fn read_entry(&mut self, code: ImageVa, reg: Gpr, budget: &mut Budget) -> Result<TypeAnswer> {
        let register = match reg {
            EAX => {
                let own = self.entries.at(code, None, budget)?.eax;
                if own.evidence() != TypeEvidence::Unknown(Unknown::NoSelf) {
                    return Ok(own);
                }
                Register::EAX
            }
            EDX => Register::EDX,
            ECX => Register::ECX,
            _ => return Ok(TypeAnswer::unknown(Unknown::NotInRegister)),
        };
        self.entries.parameter(code, register, budget)
    }

    /// The dword at `disp` of each thing that `object` can be.
    fn load(
        &mut self,
        object: &TypeAnswer,
        disp: i32,
        step: &mut Step,
        budget: &mut Budget,
    ) -> Result<()> {
        let mut read = Step::new();
        let Some((found, _)) = object.hint() else {
            step.add(*object);
            return Ok(());
        };
        // The load fails on `nil`, so nothing goes on with it.
        if found.nil() && !(0..NIL_REACH).contains(&disp) {
            read.stop(Unknown::NoField);
        }
        for alt in found.alts() {
            match (*alt, u32::try_from(disp)) {
                (Alt::Instance { class, exact }, Ok(0)) => {
                    read.proven(Type::of(Alt::Meta { class, exact }), ProgramSet::EMPTY);
                }
                (Alt::Instance { class, exact }, Ok(disp)) => {
                    let entries = &mut self.entries;
                    read.add(self.fields.at(entries, (class, exact), disp, budget)?);
                }
                (Alt::Interface(Some(InterfaceKey::Type(kind))), Ok(0)) => {
                    read.proven(Type::of(Alt::Table(kind)), ProgramSet::EMPTY);
                }
                (Alt::Variable(class), Ok(0)) => {
                    let exact = false;
                    read.proven(Type::of(Alt::Instance { class, exact }), ProgramSet::EMPTY);
                    read.proven(Type::NIL, ProgramSet::EMPTY);
                }
                (Alt::Variable(_), _) => read.stop(Unknown::Variable),
                _ => read.stop(Unknown::NoField),
            }
        }
        step.through(object, read);
        Ok(())
    }
}

impl Step {
    /// `read`, which was found by what `from` is.
    fn through(&mut self, from: &TypeAnswer, read: Step) {
        let mut found = read.found.under(from.basis());
        if let Some(missing) = from.missing() {
            found = found.lacking_all(missing);
        }
        self.add(found);
        if let Some(stop) = read.stop {
            self.add(stop.under(from.basis()));
        }
    }
}

/// The definitions of `read` that give its type. A value that can be the object of `created` is
/// past the call that gave it, where the EAX that the constructor received is an object of the
/// same type. The type of that EAX has the class too, which a constructor only has before the call.
fn typing<'t>(
    created: Option<DefSite>,
    read: &'t Reaching,
    budget: &mut Budget,
) -> Result<&'t [DefSite]> {
    // The sites are in order.
    if let (Some(created), [DefSite::Entry(EAX), others @ ..]) = (created, read.sites()) {
        budget.work(others.len() as u64)?;
        if others.contains(&created) {
            return Ok(others);
        }
    }
    Ok(read.sites())
}

/// The register whose type gives that of `origin`.
fn needed(origin: &Origin, role: Role) -> Option<&Reaching> {
    match (origin, role) {
        (
            Origin::Load { base, .. }
            | Origin::Held { entry: base, .. }
            | Origin::Stored { value: base, .. },
            _,
        ) => Some(base),
        (
            Origin::Call {
                arguments: Some(arguments),
                ..
            },
            Role::Constructor(_),
        ) => Some(&arguments.eax),
        (
            Origin::Call {
                arguments: Some(arguments),
                ..
            },
            Role::AsClass(_),
        ) => Some(&arguments.edx),
        _ => None,
    }
}

/// The code or the cell that a call reaches.
fn place(classes: &ClassWorld<'_, '_>, image: usize, rva: u32) -> Option<ImageVa> {
    let va = classes.set().images()[image].view().rva_to_va(Rva(rva))?;
    Some(ImageVa { image, va })
}

/// A fact about the routine that a call reaches.
type Known<T> = Supposing<T>;
