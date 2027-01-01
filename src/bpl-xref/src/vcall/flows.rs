//! What the flows of the functions say of the registers of their calls.
//!
//! The list of a function is only lent ([`Analysis::traces`]), so what the
//! answers need of it is copied here, with the types that it gives.
//!
//! [`Analysis::traces`]: crate::analysis::Analysis::traces

use super::Assumptions;
use super::trace::span;
use crate::abi::Target;
use crate::callers::Param;
use crate::cfg::search_work;
use crate::dataflow::{
    DefSite, Definitions, EAX, GivesBack, HypothesisSet, Origin, Pointed, Reaching,
};
use crate::denial::Denial;
use crate::images::ImageVa;
use crate::locate::Exhaustion;
use crate::program::{ProgramSet, Supposition};
use crate::types::{
    Declaration, MissingSet, ObjectReader, Passed, Source, Sources, Type, TypeAnswer, TypeEvidence,
    Unknown,
};
use crate::values::{AskedValue, DefEvidence, DefinitionQuery, Refusal, TraceReader, Traced};
use crate::{Budget, Error, Result, Va};

/// What all that a flow says of a register rests on, since that is for who
/// enters at the start of the function and goes through it by its instructions.
const ENTERED: ProgramSet = ProgramSet::of(Supposition::KnownAddresses);

/// What a fact of the flow rests on.
#[derive(Clone, Copy, Default)]
pub(super) struct Rests {
    pub assumed: Assumptions,
    pub reach: HypothesisSet,
}

impl Rests {
    pub fn union(self, other: Self) -> Self {
        Self {
            assumed: self.assumed.union(other.assumed),
            reach: self.reach.union(other.reach),
        }
    }

    /// What of it `accepted` does not have.
    pub fn refused(self, accepted: Assumptions) -> Assumptions {
        let reach = Assumptions {
            values: self.reach,
            ..Assumptions::NONE
        };
        self.assumed.union(reach).without(accepted)
    }
}

/// What the flow says of a register right before its call.
#[derive(Clone, Copy)]
pub(super) enum Register {
    Defined {
        definitions: Definitions,
        rests: Rests,
        /// `None` without a type.
        typed: Option<Typed>,
        /// The quota that ended the search for it.
        stopped: Option<Exhaustion>,
        /// Positions in [`Flows::left`], one for each definition.
        left: (u32, u32),
        /// What may still give it a type, when it has none.
        open: Option<Open>,
        /// What took its type away.
        denial: Option<Denial>,
    },
    Stopped(Exhaustion),
    /// The flow does not prove it, for what the evidence says.
    Unproven(DefEvidence),
}

/// What may say the class of an object that the flow of its function does not.
/// They only narrow an answer, so none is read before every call has one.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Open {
    /// The callers of the function, which declares nothing of what it received.
    Callers,
    /// The calls that use a variable of another module. When the value may also
    /// be one that the function received undeclared, its callers too.
    Variable,
    /// The type info of the interface that the name of the function gives.
    Interface,
    /// What was stored in a place of the frame that the dataflow lost. That can
    /// be a value of any of the others, and the value may also be one of them.
    Place,
    /// The object of a constructor, which can be the function or a caller of it.
    /// Only the first trace and the last pass read it. The value may also be one
    /// of any of the others.
    Created,
}

impl Open {
    /// How many there are.
    pub const COUNT: usize = Open::Created as usize + 1;

    fn of(answer: &TypeAnswer) -> Option<Self> {
        match answer.evidence() {
            TypeEvidence::Unknown(Unknown::NoSignature) => Some(Open::Callers),
            TypeEvidence::Unknown(Unknown::ImportedVariable) => Some(Open::Variable),
            TypeEvidence::Unknown(Unknown::Interface) => Some(Open::Interface),
            TypeEvidence::Unknown(Unknown::LostPlace) => Some(Open::Place),
            _ => None,
        }
    }
}

/// What the type of a register is worth. What the type is comes with each
/// definition.
#[derive(Clone, Copy)]
pub(super) struct Typed {
    pub rests: Rests,
    /// What it lacks to be a proof, `None` when it is one.
    pub missing: Option<MissingSet>,
}

/// What a definition of a register leaves in it.
pub(super) struct Left {
    /// The register that it loads through, with the offset.
    pub load: Option<(Reaching, i32)>,
    /// With what says so. Only a register that has a type has them.
    pub typed: Option<(Type, Sources)>,
    /// Without a type, the constructor that shows what it gave back in EAX.
    pub gives_eax: Option<(DefSite, GivesBack)>,
}

/// A register whose type a caller of its function can deny.
pub(super) struct Doubt {
    pub function: Va,
    /// Its place among the registers.
    pub at: usize,
    /// [`TypeAnswer::changers`].
    pub changers: Pointed,
}

#[derive(Default)]
pub(super) struct Flows<'a> {
    /// In the order of the queries.
    registers: Vec<(DefinitionQuery, Register)>,
    left: Vec<Left>,
    /// What each function with a source in what it receives declares of it, by
    /// address.
    declarations: Vec<(Va, Declaration<'a>)>,
    /// What the callers of each function that declares nothing pass, by address
    /// and register, for those with a source in it.
    passed: Vec<((Va, Param), Passed)>,
    /// The functions that write inside the table of a class, by address, each with the RVA of an
    /// instruction that does.
    over_tables: Vec<(Va, u32)>,
    /// Those that no caller was asked about yet, in the order of the queries.
    pub doubted: Vec<Doubt>,
}

impl<'a> Flows<'a> {
    /// What was read for `query`, one of those asked.
    pub fn register(&self, query: &DefinitionQuery, budget: &mut Budget) -> Result<Register> {
        budget.work(search_work(self.registers.len()))?;
        let at = self
            .registers
            .binary_search_by_key(query, |&(asked, _)| asked);
        let at = at.map_err(|_| Error::Malformed("a register without an answer"))?;
        Ok(self.registers[at].1)
    }

    /// Takes the type from the register at `at`.
    pub fn untype(&mut self, at: usize) {
        if let Register::Defined { typed, left, .. } = &mut self.registers[at].1 {
            *typed = None;
            for left in &mut self.left[span(*left)] {
                left.typed = None;
            }
        }
    }

    /// Leaves the register at `at` without an answer for `cause`.
    pub fn stop(&mut self, at: usize, cause: Exhaustion) {
        self.registers[at].1 = Register::Stopped(cause);
    }

    pub fn left(&self, left: (u32, u32)) -> &[Left] {
        &self.left[span(left)]
    }

    pub fn declaration(&self, function: Va) -> Option<&Declaration<'a>> {
        let at = self
            .declarations
            .binary_search_by_key(&function, |&(start, _)| start);
        at.ok().map(|at| &self.declarations[at].1)
    }

    /// The RVA of an instruction of `function` that writes inside the table of a class.
    pub fn over_table(&self, function: Va, budget: &mut Budget) -> Result<Option<u32>> {
        budget.work(search_work(self.over_tables.len()))?;
        let at = self
            .over_tables
            .binary_search_by_key(&function, |&(start, _)| start);
        Ok(at.ok().map(|at| self.over_tables[at].1))
    }

    /// Those of `function`.
    pub fn passed(&self, function: Va) -> &[((Va, Param), Passed)] {
        let first = self.passed.partition_point(|&((of, _), _)| of < function);
        let rest = &self.passed[first..];
        let own = rest.partition_point(|&((of, _), _)| of == function);
        &rest[..own]
    }
}

pub(super) struct FlowReader<'r, 'w, 's, 'a> {
    objects: &'r mut ObjectReader<'w, 's, 'a>,
    pub flows: Flows<'a>,
}

impl<'r, 'w, 's, 'a> FlowReader<'r, 'w, 's, 'a> {
    /// For `queries`, whose answers it makes room for.
    pub fn new(
        objects: &'r mut ObjectReader<'w, 's, 'a>,
        queries: usize,
        budget: &mut Budget,
    ) -> Result<Self> {
        let mut flows = Flows::default();
        budget.allocate(&mut flows.registers, queries)?;
        Ok(Self { objects, flows })
    }
}

impl TraceReader for FlowReader<'_, '_, '_, '_> {
    fn wants(&mut self, target: Target, budget: &mut Budget) -> Result<bool> {
        self.objects.wants(0, target, budget)
    }

    fn past(&self) -> Option<(HypothesisSet, ProgramSet)> {
        self.objects.past()
    }

    fn read(&mut self, traced: Traced<'_>, budget: &mut Budget) -> Result<()> {
        let Traced {
            function, queries, ..
        } = traced;
        budget.work(queries.len() as u64)?;
        let trace = match traced.list {
            Ok(trace) => trace,
            Err(refusal) => {
                let register = refused(refusal);
                let each = queries.iter().map(|&query| (query, register));
                self.flows.registers.extend(each);
                return Ok(());
            }
        };
        if let Some(at) = trace.whole().over_table {
            budget.push(&mut self.flows.over_tables, (function, at))?;
        }
        let objects = self.objects.read(0, trace, budget)?;
        let mut received = false;
        for (at, (query, asked)) in queries.iter().zip(trace.asked()).enumerate() {
            let register = match asked {
                Err(refusal) => refused(*refusal),
                Ok(asked) => {
                    // Of the two registers of a call, only the one that it
                    // reads through needs a type. EAX is that one when it is
                    // alone.
                    let other = |at: usize| queries.get(at).map(|other| other.point);
                    let alone = other(at + 1) != Some(query.point)
                        && at.checked_sub(1).and_then(other) != Some(query.point);
                    let (mut open, mut stopped, mut denial) = (None, None, None);
                    let typed = if query.reg != EAX || alone {
                        let answer = objects.get(at);
                        open = Open::of(answer);
                        denial = objects.denial(trace, at, budget)?;
                        if let TypeEvidence::Incomplete(cause) = answer.evidence() {
                            stopped = Some(cause);
                        }
                        let changers = answer.changers();
                        if changers != Pointed::NONE {
                            let at = self.flows.registers.len();
                            let doubt = Doubt {
                                function,
                                at,
                                changers,
                            };
                            budget.push(&mut self.flows.doubted, doubt)?;
                        }
                        typed(answer)
                    } else {
                        None
                    };
                    let left = &mut self.flows.left;
                    let first = left.len() as u32;
                    for &site in asked.read.sites() {
                        let place = trace.position(site, budget)?;
                        // The passes before the last one do not have that object, so they would
                        // not say what else it is.
                        if open.is_some() && objects.has_created(place) {
                            open = Some(Open::Created);
                        }
                        let load = match trace.origins()[place].1 {
                            Origin::Load { base, disp } => Some((base, disp)),
                            _ => None,
                        };
                        let found = match typed {
                            Some(_) => objects.left(trace, site, budget)?.and_then(|left| {
                                let (found, _) = left.hint()?;
                                Some(*found)
                            }),
                            None => None,
                        };
                        let typed = match found {
                            Some(found) => Some((found, objects.sources(trace, site, budget)?)),
                            None => None,
                        };
                        if let Some((_, sources)) = &typed {
                            let from_caller = |&(_, source)| source == Source::Received;
                            received |= sources.found.iter().any(from_caller);
                        }
                        let from = match load {
                            Some((base, _)) => base.from.single(),
                            None => Some(site),
                        };
                        let gives_eax = match from.filter(|_| typed.is_none()) {
                            Some(from) => Some((from, objects.gives_eax(trace, from, budget)?)),
                            None => None,
                        };
                        budget.push(
                            left,
                            Left {
                                load,
                                typed,
                                gives_eax,
                            },
                        )?;
                    }
                    defined(
                        asked,
                        (typed, stopped),
                        (first, left.len() as u32),
                        (open, denial),
                    )
                }
            };
            self.flows.registers.push((*query, register));
        }
        if received {
            let code = ImageVa {
                image: 0,
                va: function,
            };
            let declared = self.objects.declaration(code, budget)?;
            budget.push(&mut self.flows.declarations, (function, declared))?;
            if declared == Declaration::default() {
                for param in Param::ALL {
                    if let Some(passed) = self.objects.passed(code, param.reg(), budget)? {
                        budget.push(&mut self.flows.passed, ((function, param), passed))?;
                    }
                }
            }
        }
        Ok(())
    }
}

/// What is said of a register without definitions.
fn refused(refusal: Refusal) -> Register {
    match refusal {
        Refusal::Degraded(cause) => Register::Unproven(DefEvidence::Degraded(cause)),
        Refusal::NotAnalyzed(why) => Register::Unproven(DefEvidence::NotAnalyzed(why)),
        Refusal::Incomplete(cause) => Register::Stopped(cause),
    }
}

fn defined(
    asked: &AskedValue,
    (typed, stopped): (Option<Typed>, Option<Exhaustion>),
    left: (u32, u32),
    (open, denial): (Option<Open>, Option<Denial>),
) -> Register {
    Register::Defined {
        definitions: asked.read.from,
        rests: Rests {
            assumed: Assumptions {
                values: asked.read.values,
                program: asked.program.union(ENTERED),
            },
            reach: asked.reach,
        },
        typed,
        stopped,
        left,
        open,
        denial,
    }
}

/// What the type of `answer` is worth, `None` when it has none.
fn typed(answer: &TypeAnswer) -> Option<Typed> {
    let (basis, missing) = match answer.evidence() {
        TypeEvidence::Proven(basis) => (basis, None),
        TypeEvidence::Candidate { missing, basis } => (basis, Some(missing)),
        _ => return None,
    };
    Some(Typed {
        rests: Rests {
            assumed: Assumptions {
                values: basis.values,
                program: basis.program.union(ENTERED),
            },
            reach: basis.reach,
        },
        missing,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dataflow::Hypothesis;
    use crate::program::{ProgramSet, Supposition};

    /// What the definitions suppose of the program is of the register, with or
    /// without a type.
    #[test]
    fn a_register_rests_on_all_that_its_definitions_do() {
        let values = HypothesisSet::of(Hypothesis::AbiAssumed);
        let reach = HypothesisSet::of(Hypothesis::Returns);
        let program = ProgramSet::of(Supposition::GivenModules);
        let asked = AskedValue {
            read: Reaching {
                from: Definitions::Unknown,
                values,
            },
            reach,
            program,
        };
        let Register::Defined { rests, .. } = defined(&asked, (None, None), (0, 0), (None, None))
        else {
            panic!()
        };
        let entered = program.union(ENTERED);
        let all = Assumptions {
            values,
            program: entered,
        };
        assert_eq!(rests.assumed, all);
        assert_eq!(rests.reach, reach);
        let refused = rests.refused(Assumptions::NONE);
        assert_eq!(refused.values, values.union(reach));
        assert_eq!(refused.program, entered);
        assert!(rests.refused(Assumptions::ALL).is_empty());
        for both in [rests.union(Rests::default()), Rests::default().union(rests)] {
            assert_eq!((both.assumed, both.reach), (rests.assumed, reach));
        }
    }
}
