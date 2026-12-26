//! What a routine declares besides `Self`, and the classes that cells name.

use super::*;
use crate::abi::{Loc, SigCompleteness};
use crate::classes::ClassLink;
use crate::symbols::ImportSlot;
use crate::types::objects::Role;

/// The cast of `as`, whose signature changed from one compiler to another.
const AS_CLASS: &[u8] = b"@System@@AsClass$";

const DECLARED: ProgramSet = ProgramSet::of(Supposition::Declared);

type ClassOf = std::result::Result<(Class, ProgramSet), Unknown>;

impl<'w, 's, 'a> EntryReader<'w, 's, 'a> {
    pub(in crate::types) fn classes(&self) -> &'w ClassWorld<'s, 'a> {
        self.classes
    }

    /// What the routine at `target` is to what it gives back, without what is
    /// supposed to get to it.
    pub(in crate::types) fn role(
        &mut self,
        target: CellTarget<'a>,
        budget: &mut Budget,
    ) -> Result<Role> {
        let at = match target {
            CellTarget::Address(at) => at,
            CellTarget::External(external) => {
                let ImportTarget::Name { name, .. } = external.symbol else {
                    return Ok(Role::Other);
                };
                return role_by_name(name, budget);
            }
            CellTarget::Unreadable => return Ok(Role::Other),
        };
        let (names, recorded) = self.recorded(at.fact, budget)?;
        let settled = recorded.as_ref().is_some_and(|recorded| recorded.settled);
        let mut found = recorded.map(|recorded| recorded.role());
        if !settled {
            for name in &names {
                let role = role_by_name(name.name, budget)?;
                found = Some(found.map_or(role, |before| before.join(role)));
            }
        }
        self.read = names;
        Ok(found.unwrap_or(Role::Other))
    }

    /// The class of the parameter that the routine at `code` takes in
    /// `register`. An object that is passed can be `nil`.
    pub(in crate::types) fn parameter(
        &mut self,
        code: ImageVa,
        register: Register,
        budget: &mut Budget,
    ) -> Result<TypeAnswer> {
        let (names, recorded) = self.recorded(code, budget)?;
        let settled = recorded.as_ref().is_some_and(|recorded| recorded.settled);
        let mut found = match recorded {
            Some(recorded) => {
                Some(self.recorded_parameter(code.image, recorded, register, budget)?)
            }
            None => None,
        };
        if !settled {
            for name in &names {
                let answer = self.named_parameter(code.image, name, register, budget)?;
                found = Some(found.map_or(answer, |before| before.join(answer)));
            }
        }
        let found = found.unwrap_or(TypeAnswer::unknown(Unknown::NoSignature));
        self.read = names;
        Ok(found)
    }

    fn recorded_parameter(
        &self,
        image: usize,
        recorded: Recorded<'a>,
        register: Register,
        budget: &mut Budget,
    ) -> Result<TypeAnswer> {
        let (Some(record), eax) = (recorded.record, recorded.entry.eax) else {
            return Ok(TypeAnswer::unknown(Unknown::NotOneMethod));
        };
        if let TypeEvidence::Unknown(
            why @ (Unknown::NotOneMethod | Unknown::NotInRegister | Unknown::MethodKind),
        ) = eax.evidence()
        {
            return Ok(TypeAnswer::unknown(why));
        }
        let found = self.described_parameter(image, record.entry, register, budget)?;
        Ok(found.under(Basis::on(recorded.program)))
    }

    fn described_parameter(
        &self,
        image: usize,
        entry: MethodEntry<'a>,
        register: Register,
        budget: &mut Budget,
    ) -> Result<TypeAnswer> {
        /// `var`, an open array, a reference, `out` and the result.
        const NOT_BY_VALUE: u8 = 0x01 | 0x04 | 0x10 | 0x20 | 0x40;
        let Some(signature) = entry.signature else {
            return Ok(TypeAnswer::unknown(Unknown::NotInRegister));
        };
        let mut param = None;
        for one in signature.params() {
            budget.work(1)?;
            crate::look();
            if one.place == Place::Reg(register) {
                param = Some(one);
                break;
            }
        }
        let Some(param) = param.filter(|param| param.name != b"Self") else {
            return Ok(TypeAnswer::unknown(Unknown::NoSignature));
        };
        if param.flags & NOT_BY_VALUE != 0 {
            return Ok(TypeAnswer::unknown(Unknown::NotAnObject));
        }
        Ok(match self.typed(image, param, budget)? {
            Typed::Class(class, program) => passed(object(Class::Known(class)), program),
            Typed::Other(why) => TypeAnswer::unknown(why),
            Typed::No => TypeAnswer::unknown(Unknown::NoSignature),
        })
    }

    fn named_parameter(
        &mut self,
        image: usize,
        exported: &Exported<'a>,
        register: Register,
        budget: &mut Budget,
    ) -> Result<TypeAnswer> {
        let unknown = |why| Ok(TypeAnswer::unknown(why));
        let name = exported.name;
        let signature = match abi::signature(name, budget) {
            Ok(signature) => signature,
            Err(Stop::Budget(error)) => return Err(error),
            Err(Stop::Bound) => return unknown(Unknown::NoSignature),
        };
        if signature.completeness() != SigCompleteness::Complete {
            return unknown(Unknown::NoSignature);
        }
        let method = match exported.signature {
            Ok(named) => Some(self.place(image, named, budget)?),
            // Its parameters start where a method has `Self`.
            Err(entry) if entry.first.is_some() => None,
            Err(entry) => return Ok(entry.eax),
        };
        budget.work((name.len() + signature.params().len()) as u64)?;
        let param = if signature.marker() == Marker::Constructor {
            match method {
                Some(Ok(first)) => {
                    abi::after_flag(&signature, name).filter(|_| first.register == register)
                }
                Some(Err(why)) => return unknown(why),
                None => None,
            }
        } else {
            let mut params = signature.params().iter();
            params.find(|param| param.loc() == Loc::Reg(register))
        };
        let Some(param) = param else {
            return unknown(Unknown::NoSignature);
        };
        let found = if let Some(interface) = abi::interface(param, name) {
            self.interface_named(image, interface, budget)?
        } else if let Some(class) = param.named(name).filter(|_| param.mods().is_pointer()) {
            budget.work(2 * class.len() as u64)?;
            budget.reserve(class.len() as u64 + 2)?;
            let symbol = [b"@", class, b"@"].concat();
            let found = self.class_named(image, &symbol, budget)?;
            found.map(|(class, program)| (object(class), program))
        } else {
            Err(Unknown::NotAnObject)
        };
        let answer = match found {
            Ok((found, program)) => passed(found, program),
            Err(why) => return unknown(why),
        };
        Ok(match method {
            None => answer,
            Some(Ok(first)) => {
                let answer = answer.under(first.basis);
                match first.missing {
                    Some(missing) => answer.lacking_all(missing),
                    None => answer,
                }
            }
            Some(Err(_)) => answer.lacking(Missing::InstanceMethod),
        })
    }

    /// The interface that `text`, what a parameter has after the template of
    /// one, names by its unit and its name. The type info has both too. One of
    /// another image is that of the module that a program loads only when that
    /// image is.
    fn interface_named(
        &self,
        image: usize,
        text: &[u8],
        budget: &mut Budget,
    ) -> Result<std::result::Result<(Alt, ProgramSet), Unknown>> {
        let Some(interfaces) = self.interfaces else {
            return Ok(Err(Unknown::Interface));
        };
        budget.work(2 * text.len() as u64)?;
        // `t`, the length and the name, then the end of the template.
        let named = text.strip_prefix(b"t").and_then(|text| {
            let digits = text.iter().take_while(|byte| byte.is_ascii_digit()).count();
            let named = text[digits..].strip_suffix(b"%")?;
            let unit = named.iter().rposition(|&byte| byte == b'@')?;
            Some((&named[..unit], &named[unit + 1..]))
        });
        // The name of a unit that a mangled name leaves out could be any one.
        let Some(named) = named else {
            return Ok(Err(Unknown::InterfaceNotGiven));
        };
        let world = interfaces.get(self.classes, budget)?;
        Ok(match interfaces.named(self.classes, named, budget)? {
            Interface::One(found) => {
                let own = world.info(found).image == image;
                let program = if own {
                    ProgramSet::EMPTY
                } else {
                    ProgramSet::of(Supposition::GivenModules)
                };
                Ok((Alt::Interface(Some(InterfaceKey::Type(found))), program))
            }
            Interface::None => Err(Unknown::InterfaceNotGiven),
            Interface::Several => Err(Unknown::SeveralInterfaces),
        })
    }

    /// Where the first parameter of a method goes by its name alone, or why
    /// that is not known. The name of a record and that of a unit with a dot
    /// can be in the place of the class.
    fn place(
        &mut self,
        image: usize,
        named: Named<'a>,
        budget: &mut Budget,
    ) -> Result<std::result::Result<FirstParameter, Unknown>> {
        let (class, program) = match self.class_named(image, named.class, budget)? {
            Ok(owner) => owner,
            Err(_) => return Ok(Err(Unknown::NotAClass)),
        };
        let helper = match class {
            Class::Known(class) => self.helpers.of(class),
            Class::External(class) => self.imported_helper(image, class, budget)?,
        };
        let classes = self.classes.set().images()[image].classes();
        let known = named.says_kind(classes.settled_layout());
        let first = named.first(known, helper);
        Ok(first
            .map(|first| first.under(Basis::on(program)))
            .ok_or(if known {
                Unknown::Helper
            } else {
                Unknown::MethodKind
            }))
    }

    /// The class that `symbol` is for the image at `image`, which it exports
    /// or imports. A class of the same name in another file may be another
    /// one.
    fn class_named(&mut self, image: usize, symbol: &[u8], budget: &mut Budget) -> Result<ClassOf> {
        if let Some(class) = self.exported_class(image, symbol, budget)? {
            return Ok(Ok((Class::Known(class), ProgramSet::EMPTY)));
        }
        let imported = &self.imported[image];
        let length = symbol.len() as u64;
        budget.work(2 * search_work(imported.len()) * (length + 1))?;
        let first = imported.partition_point(|&(name, _)| {
            crate::look();
            name < symbol
        });
        let slots = &imported[first..];
        let count = slots.partition_point(|&(name, _)| {
            crate::look();
            name == symbol
        });
        let &[(_, slot)] = &slots[..count] else {
            return Ok(Err(if count == 0 {
                Unknown::ClassNotNamed
            } else {
                Unknown::ClassNotRead
            }));
        };
        budget.work(section_work(self.classes.set().images()[image].view()))?;
        let Some(va) = self.classes.set().images()[image].view().rva_to_va(slot) else {
            return Ok(Err(Unknown::ClassNotRead));
        };
        self.class_at(ImageVa { image, va }, budget)
    }

    /// The class of a cell that a record of the RTTI or an import says to be
    /// that of a class.
    pub(in crate::types) fn class_at(
        &mut self,
        cell: ImageVa,
        budget: &mut Budget,
    ) -> Result<ClassOf> {
        Ok(match self.classes.follow(cell, budget)? {
            ClassLink::Known(class) => Ok((Class::Known(class.fact), class.program)),
            ClassLink::External(external) => match external.symbol {
                ImportTarget::Name { name, .. } if is_class_symbol(name) => {
                    let symbol = ClassSymbol {
                        module: external.module,
                        symbol: name,
                    };
                    let id = self.symbols.number(symbol, budget)?;
                    Ok((Class::External(id), ProgramSet::EMPTY))
                }
                _ => Err(Unknown::ClassNotRead),
            },
            ClassLink::Invalid(_) => Err(Unknown::ClassNotRead),
        })
    }

    /// The class that code reads from `cell`. Only the loader writes the slot
    /// of an import, and nothing does the pointer that a VMT has to itself.
    /// Any other cell can be a variable, whatever it has in the file.
    pub(in crate::types) fn class_in(
        &mut self,
        cell: ImageVa,
        budget: &mut Budget,
    ) -> Result<ClassOf> {
        let tables = &self.classes.set().images()[cell.image];
        budget
            .work(section_work(tables.view()) + 2 * search_work(tables.imports().slot_records()))?;
        let Some(rva) = tables.view().va_to_rva(cell.va) else {
            return Ok(Err(Unknown::Variable));
        };
        let imported = tables.imports().slot_at(rva) != ImportSlot::NotImport;
        let own = cell
            .va
            .0
            .checked_add_signed(-i64::from(tables.classes().self_offset()));
        let class = match self.class_at(cell, budget)? {
            // A name says that the import is of a class.
            Ok((class @ Class::External(_), program)) => Ok((class, program.union(DECLARED))),
            Ok((class @ Class::Known(id), program)) => {
                if imported || own == Some(self.classes.vmt(id).va.0) {
                    Ok((class, program))
                } else {
                    Err(Unknown::Variable)
                }
            }
            Err(_) if imported => Err(Unknown::ImportedVariable),
            Err(_) => Err(Unknown::Variable),
        };
        Ok(class)
    }
}

impl Recorded<'_> {
    /// The object of a constructor that may be of the helper of a record is
    /// not known, and neither is where its first parameter goes.
    fn role(&self) -> Role {
        let kind = self.record.and_then(|record| record.kind);
        match (kind, self.entry.first.map(|first| first.hint())) {
            (Some(MethodKind::Constructor), Some((_, None, basis))) => {
                Role::Constructor(basis.program)
            }
            _ => Role::Other,
        }
    }
}

impl Role {
    /// That of a routine that is one of the two.
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Role::Constructor(one), Role::Constructor(two)) => Role::Constructor(one.union(two)),
            (Role::AsClass(one), Role::AsClass(two)) => Role::AsClass(one.union(two)),
            _ => Role::Other,
        }
    }

    pub(in crate::types) fn under(self, more: ProgramSet) -> Self {
        match self {
            Role::Constructor(program) => Role::Constructor(program.union(more)),
            Role::AsClass(program) => Role::AsClass(program.union(more)),
            Role::Other => Role::Other,
        }
    }
}

fn role_by_name(name: &[u8], budget: &mut Budget) -> Result<Role> {
    budget.work(AS_CLASS.len() as u64)?;
    if name.starts_with(AS_CLASS) {
        return Ok(Role::AsClass(DECLARED));
    }
    match abi::signature(name, budget) {
        Ok(signature) if signature.returns_object_in_eax() => Ok(Role::Constructor(DECLARED)),
        Ok(_) | Err(Stop::Bound) => Ok(Role::Other),
        Err(Stop::Budget(error)) => Err(error),
    }
}

/// Whether `symbol` is that of the VMT of a class.
pub(super) fn is_class_symbol(symbol: &[u8]) -> bool {
    matches!(symbol, [b'@', .., b'@'])
}

fn object(class: Class) -> Alt {
    Alt::Instance {
        class,
        exact: false,
    }
}

fn passed(object: Alt, program: ProgramSet) -> TypeAnswer {
    let object = Type::of(object);
    let found = object.join(&Type::NIL).unwrap_or(object);
    TypeAnswer::proven(found, Basis::on(program.union(DECLARED)))
}
