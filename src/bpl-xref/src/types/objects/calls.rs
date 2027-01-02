//! What the calls that give back an object give.

use super::kept::Routine;
use super::{Alt, Basis, JOIN_WORK, Known, ObjectReader, Step, Target, Unknown, place};
use crate::classes::ClassId;
use crate::dataflow::Part;
use crate::dataflow::{Arguments, EAX, GivesBack, Origin, Reaching};
use crate::images::{CellTarget, ImageVa};
use crate::program::{ProgramSet, Supposition};
use crate::symbols::ImportTarget;
use crate::types::{Class, Type};
use crate::values::Trace;
use crate::{Budget, Result, Va};

/// What a routine is to the type of what it gives back, with what is supposed
/// to say so and to get to it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::types) enum Role {
    Constructor(ProgramSet),
    /// The cast of `as`.
    AsClass(ProgramSet),
    Other,
}

/// Where the slot of `NewInstance` is, in every layout.
const NEW_INSTANCE: i64 = -0xC;

const PLAIN: [&[u8]; 2] = [
    b"@System@TObject@NewInstance$qqrv",
    b"@System@TInterfacedObject@NewInstance$qqrv",
];

/// What the flag in DL tells a constructor.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Flag {
    /// To create an object of the class in EAX.
    Create,
    /// To use the object in EAX.
    Keep,
}

impl ObjectReader<'_, '_, '_> {
    pub(super) fn role(
        &mut self,
        image: usize,
        target: Target,
        budget: &mut Budget,
    ) -> Result<Role> {
        let classes = self.classes();
        let (by, target) = match target {
            Target::Local(rva) => {
                let Some(code) = place(classes, image, rva) else {
                    return Ok(Role::Other);
                };
                let itself = CellTarget::Address(Known {
                    fact: code,
                    program: ProgramSet::EMPTY,
                });
                let target = classes.set().import_jump(code, budget)?;
                (Routine::Jump(code), target.unwrap_or(itself))
            }
            Target::Import(at) => {
                let Some(cell) = place(classes, image, at) else {
                    return Ok(Role::Other);
                };
                let target = classes.set().follow(image, cell.va, budget)?;
                (Routine::Slot(cell), target)
            }
            Target::Unresolved(_) | Target::AmbiguousImport(_) => return Ok(Role::Other),
        };
        let (asked, program) = match target {
            CellTarget::Address(at) => (Routine::Code(at.fact), at.program),
            _ => (by, ProgramSet::EMPTY),
        };
        let role = match self.routines.role(asked, budget)? {
            Some(role) => role,
            None => {
                let role = self.entries.role(target, budget)?;
                self.routines.keep_role(asked, role, budget)?;
                role
            }
        };
        Ok(role.under(program))
    }

    /// What `ClassCreate` gives back to the function at `va`. A constructor gets a new object of
    /// the class that it received, or the object that it received. It also runs for the classes
    /// below its own, so the object is never of exactly one class.
    pub(super) fn created(&mut self, image: usize, va: Va, budget: &mut Budget) -> Result<Step> {
        let mut step = Step::new();
        let view = self.classes().set().images()[image].view();
        let own = view.va_to_rva(va).map(|at| Target::Local(at.0));
        let role = own.map_or(Ok(Role::Other), |own| self.role(image, own, budget))?;
        let Role::Constructor(program) = role else {
            step.stop(Unknown::NoResult);
            return Ok(step);
        };
        let given = self.entry(ImageVa { image, va }, EAX, budget)?;
        let Some((found, _)) = given.hint() else {
            step.add(given);
            return Ok(step);
        };
        budget.work(JOIN_WORK * found.alts().len() as u64)?;
        let mut made = Step::new();
        for alt in found.alts() {
            match *alt {
                Alt::Meta { class, .. } => {
                    let exact = false;
                    let supposed = self.new_instance(class, exact, budget)?;
                    made.proven(Type::of(Alt::Instance { class, exact }), supposed);
                }
                Alt::Instance { .. } => made.proven(Type::of(*alt), ProgramSet::EMPTY),
                _ => made.stop(Unknown::NotAnObject),
            }
        }
        if found.nil() {
            made.proven(Type::NIL, ProgramSet::EMPTY);
        }
        made.found = made.found.under(Basis::on(program));
        step.through(&given, made);
        Ok(step)
    }

    pub(super) fn call(
        &mut self,
        (image, trace): (usize, &Trace),
        role: Role,
        arguments: &Arguments,
        step: &mut Step,
        budget: &mut Budget,
    ) -> Result<()> {
        let mut made = Step::new();
        let (from, program) = match role {
            Role::Other => {
                step.stop(Unknown::NoResult);
                return Ok(());
            }
            Role::AsClass(program) => {
                let from = &arguments.edx;
                // The cast of `nil` is `nil`.
                made.proven(Type::NIL, ProgramSet::EMPTY);
                (from, program)
            }
            Role::Constructor(program) => (&arguments.eax, program),
        };
        if from.sites().is_empty() {
            step.stop(Unknown::ManyDefinitions);
        }
        let given = self.found(trace, from, budget)?;
        let Some((found, _)) = given.hint() else {
            step.add(given);
            return Ok(());
        };
        let flag = match role {
            Role::Constructor(_) => flag(trace, &arguments.edx, budget)?,
            _ => None,
        };
        let gives = match role {
            Role::Constructor(_) => arguments.gives_eax,
            _ => GivesBack::Unknown,
        };
        // Whether the number that it gives back is a class, and otherwise the table of the object of
        // the module there.
        let (is_class, table) = match gives {
            GivesBack::Number(number) | GivesBack::NumberOrReceived(number) => {
                let va = Va(u64::from(number));
                let class = self.classes().find(ImageVa { image, va }, budget)?;
                (class.is_some(), self.dword_at(image, number, budget)?)
            }
            GivesBack::Object(table) | GivesBack::ObjectOrReceived(table) => (false, Some(table)),
            GivesBack::Received | GivesBack::Unknown => (false, None),
        };
        for alt in found.alts() {
            // On every way a class comes back, or an object of another one.
            let is_other = match *alt {
                _ if is_class => true,
                Alt::Meta { class, exact } | Alt::Instance { class, exact } => {
                    let object = Alt::Instance { class, exact };
                    self.is_another(image, table, &[object], budget)?
                }
                _ => false,
            };
            let is_received = matches!(alt, Alt::Meta { .. });
            let makes_none = match gives {
                GivesBack::Unknown => false,
                GivesBack::Received => is_received,
                GivesBack::Number(_) | GivesBack::Object(_) => is_other,
                GivesBack::NumberOrReceived(_) | GivesBack::ObjectOrReceived(_) => {
                    is_other && is_received
                }
            };
            if makes_none {
                made.stop(Unknown::NoResult);
                continue;
            }
            match (role, *alt, flag) {
                (Role::AsClass(_), Alt::Meta { class, .. }, _) => {
                    let exact = false;
                    made.proven(Type::of(Alt::Instance { class, exact }), ProgramSet::EMPTY);
                }
                (Role::Constructor(_), Alt::Meta { class, exact }, Some(Flag::Create)) => {
                    let object = Type::of(Alt::Instance { class, exact });
                    made.proven(object, self.new_instance(class, exact, budget)?);
                }
                (Role::Constructor(_), Alt::Instance { .. }, Some(Flag::Keep)) => {
                    made.proven(Type::of(*alt), ProgramSet::EMPTY);
                }
                (Role::Constructor(_), _, None) => made.stop(Unknown::ConstructorFlag),
                (_, Alt::Variable(_), _) => made.stop(Unknown::Variable),
                _ => made.stop(Unknown::NotAnObject),
            }
        }
        let only_a_class = is_class && matches!(gives, GivesBack::Number(_));
        if found.nil() && flag == Some(Flag::Keep) && !only_a_class {
            made.proven(Type::NIL, ProgramSet::EMPTY);
        }
        let mut basis = crate::types::Basis::on(program);
        if let Role::Constructor(_) = role {
            basis.values = arguments.edx.values;
        }
        made.found = made.found.under(basis);
        step.through(&given, made);
        Ok(())
    }

    /// What it supposes that a new object of `class` is of that class.
    fn new_instance(&self, class: Class, exact: bool, budget: &mut Budget) -> Result<ProgramSet> {
        let supposed = ProgramSet::of(Supposition::PlainNewInstance);
        let (Class::Known(class), true) = (class, exact) else {
            return Ok(supposed);
        };
        let classes = self.classes();
        let Some(own) = self.allocator(class, budget)? else {
            return Ok(supposed);
        };
        let at = match own {
            CellTarget::Address(at) => at,
            CellTarget::External(external) => {
                let plain = matches!(external.symbol,
                    ImportTarget::Name { name, .. } if PLAIN.contains(&name));
                return Ok(if plain { ProgramSet::EMPTY } else { supposed });
            }
            CellTarget::Unreadable => return Ok(supposed),
        };
        for name in PLAIN {
            if classes.set().exports_as(at.fact, name, budget)? {
                return Ok(at.program);
            }
        }
        // Without symbols, the one of the class without a parent.
        let top = classes.top(class);
        if classes.parent(top.fact).is_none()
            && let Some(CellTarget::Address(root)) = self.allocator(top.fact, budget)?
            && root.fact == at.fact
        {
            return Ok(at.program.union(root.program).union(top.program));
        }
        Ok(supposed)
    }

    /// The routine of the slot of `NewInstance` of `class`.
    fn allocator(&self, class: ClassId, budget: &mut Budget) -> Result<Option<CellTarget<'_>>> {
        let set = self.classes().set();
        let ImageVa { image, va } = self.classes().vmt(class);
        let Some(slot) = va.0.checked_add_signed(NEW_INSTANCE) else {
            return Ok(None);
        };
        let target = set.follow(image, Va(slot), budget)?;
        let CellTarget::Address(code) = target else {
            return Ok(Some(target));
        };
        Ok(Some(match set.import_jump(code.fact, budget)? {
            Some(CellTarget::Address(at)) => CellTarget::Address(Known {
                program: at.program.union(code.program),
                ..at
            }),
            Some(other) => other,
            None => target,
        }))
    }
}

/// What every definition of EDX has in DL.
fn flag(trace: &Trace, edx: &Reaching, budget: &mut Budget) -> Result<Option<Flag>> {
    let mut found = None;
    for &site in edx.sites() {
        let (_, origin) = trace.origins()[trace.position(site, budget)?];
        let Origin::Constant {
            value,
            part: Part::Full | Part::Low16 | Part::Low8,
            ..
        } = origin
        else {
            return Ok(None);
        };
        let flag = match value as u8 {
            0 => Flag::Keep,
            1..=0x7F => Flag::Create,
            // It creates nothing, and what it does next is not known.
            0x80.. => return Ok(None),
        };
        if found.is_some_and(|found| found != flag) {
            return Ok(None);
        }
        found = Some(flag);
    }
    Ok(found)
}
