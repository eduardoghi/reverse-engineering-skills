//! What a routine receives in EAX.
//!
//! The decorated name tells it only in the compilers that mark the class
//! methods, up to Delphi 2007. From Delphi 2010 on the name of a class method
//! or of a static one is that of an instance method, and the record of the
//! extended RTTI ([`crate::methods`]) tells them apart. A name is never the
//! identity of a class. It gives a symbol, which leads to a VMT of its own
//! module or stays a symbol of a module that was not given.
//!
//! A method whose first parameter is a class has two readings by its name.
//! The body can tell them apart by what it takes from the stack, which
//! [`crate::abi::CallEffect::self_kind`] already says.

use iced_x86::Register;

use super::helpers::{Helper, Helpers};
use super::{
    Alt, Basis, Class, ClassSymbol, Missing, MissingSet, SymbolId, Symbols, Type, TypeAnswer,
    TypeEvidence, Unknown,
};
use crate::abi::{self, CallConv, EffectEvidence, Marker, SelfKind, Sourced, Stop};
use crate::cfg::search_work;
use crate::classes::{ClassId, ClassWorld};
use crate::dataflow::HypothesisSet;
use crate::images::{CellTarget, External, ImageTables, ImageVa};
use crate::interfaces::{InterfaceKey, Interfaces, Named as Interface};
use crate::methods::{
    Described, MethodEntry, MethodKind, MethodParam, MethodWorld, Place, bytes_at,
};
use crate::program::{ProgramSet, Supposition};
use crate::rtti::{VmtLayout, section_work};
use crate::sorting::sort_by_key;
use crate::symbols::{ExportTarget, ImportTarget};
use crate::{Budget, Result, Rva, Va};

mod routine;

/// How the names of the class methods that receive nothing start, the ones
/// that run with the unit of the class and the operators.
const WITHOUT_SELF: [&[u8]; 3] = [b"$bcctr$", b"$bcdtr$", b"_op_"];

/// What a routine receives.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Entry {
    /// What EAX has.
    pub eax: TypeAnswer,
    /// Where the first declared parameter is, `None` when that is not known.
    pub first: Option<FirstParameter>,
}

/// The register for the first declared parameter when it takes one, with what
/// that rests on.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FirstParameter {
    register: Register,
    /// What it lacks to be a proof, `None` when it is one.
    missing: Option<MissingSet>,
    basis: Basis,
}

impl FirstParameter {
    /// The register, only when nothing is missing and under no more than the
    /// hypotheses `values` and the suppositions `program`.
    pub fn assert_under(&self, values: HypothesisSet, program: ProgramSet) -> Option<Register> {
        let proven = self.missing.is_none() && self.basis.accepted(values, program);
        proven.then_some(self.register)
    }

    /// The register, for a consumer that reports what it lacks to be a proof
    /// and what it rests on.
    pub fn hint(&self) -> (Register, Option<MissingSet>, Basis) {
        (self.register, self.missing, self.basis)
    }

    /// `register` as a record or a name of the routine declares it.
    fn declared(register: Register) -> Self {
        Self {
            register,
            missing: None,
            basis: Basis::on(ProgramSet::of(Supposition::Declared)),
        }
    }

    fn lacking(self, more: Option<MissingSet>) -> Self {
        let missing = self.missing.into_iter().chain(more);
        Self {
            missing: missing.reduce(MissingSet::union),
            ..self
        }
    }

    fn under(self, basis: Basis) -> Self {
        Self {
            basis: self.basis.union(basis),
            ..self
        }
    }
}

impl Entry {
    fn unknown(why: Unknown, first: Option<Register>) -> Self {
        Self {
            eax: TypeAnswer::unknown(why),
            first: first.map(FirstParameter::declared),
        }
    }

    fn under(self, program: ProgramSet) -> Self {
        let basis = Basis::on(program);
        Self {
            eax: self.eax.under(basis),
            first: self.first.map(|first| first.under(basis)),
        }
    }

    /// That of a routine that is one of the two.
    fn join(self, other: Self) -> Self {
        Self {
            eax: self.eax.join(other.eax),
            first: match (self.first, other.first) {
                (Some(one), Some(two)) if one.register == two.register => {
                    Some(one.lacking(two.missing).under(two.basis))
                }
                _ => None,
            },
        }
    }
}

/// What tells the method of a record from another one. Two classes can have a
/// record for one method, as when one publishes a property of the other.
#[derive(Clone, Copy, Eq, PartialEq)]
struct Record<'a> {
    kind: Option<MethodKind>,
    entry: MethodEntry<'a>,
    /// That of its `Self`, or the one with the record when it has no type.
    /// `None` when the type is of no class or cannot be read.
    class: Option<ClassId>,
}

impl Record<'_> {
    /// What its method receives. `own` says whether the signature has `Self`
    /// in EAX, `class` is that of `Self` and `agree` whether every name of the
    /// routine is of this method, `None` without a name.
    fn says(self, own: bool, class: ClassOfSelf, agree: Option<bool>) -> Entry {
        let Some(kind) = self.kind else {
            return Entry::unknown(Unknown::MethodKind, None);
        };
        match self.entry.signature {
            Some(signature) if signature.convention != 0 => {
                return Entry::unknown(Unknown::NotInRegister, None);
            }
            Some(_) if agree == Some(false) => {
                return Entry::unknown(Unknown::NotOneMethod, None);
            }
            // Without the signature, only the names say that it takes registers.
            None if !self.entry.bare || agree != Some(true) => {
                return Entry::unknown(Unknown::NotInRegister, None);
            }
            _ => {}
        }
        if kind == MethodKind::Static {
            return Entry::unknown(Unknown::NoSelf, Some(Register::EAX));
        }
        if self.entry.signature.is_some() && !own {
            return Entry::unknown(Unknown::NoSelf, None);
        }
        let first = after_self(kind, class.ok().map(|(_, helper)| helper));
        let (class, helper) = match class {
            Ok(found) => found,
            Err(why) => {
                let eax = TypeAnswer::unknown(why);
                return Entry { eax, first };
            }
        };
        let found = TypeAnswer::proven(received(kind, Class::Known(class)), Basis::FILES);
        Entry {
            eax: of_class(found, helper),
            first,
        }
    }
}

/// Where what a routine receives is declared.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Declaration<'a> {
    /// The class of its `Self` and the name that the RTTI gives the method.
    pub record: Option<(ClassId, &'a [u8])>,
    /// One of the names that its image exports it by, when they count. With a
    /// record too, the routine is what either of the two says.
    pub name: Option<&'a [u8]>,
    /// How many more names it has, which all have to agree.
    pub others: usize,
}

/// The class that has a record.
#[derive(Clone, Copy)]
struct Owner {
    class: ClassId,
    helper: Helper,
}

/// What the records of a routine say.
struct Recorded<'a> {
    /// `None` when those that count are not all of one method.
    record: Option<Record<'a>>,
    entry: Entry,
    /// What it takes for the record to count.
    program: ProgramSet,
    /// Whether that is settled. When not, the routine is what the record says
    /// or what the names do.
    settled: bool,
}

type ClassOfSelf = std::result::Result<(ClassId, Helper), Unknown>;

/// A name that the image of a routine exports for it.
struct Exported<'a> {
    name: &'a [u8],
    /// What it says of `Self`, or the answer when it says no class.
    signature: std::result::Result<Named<'a>, Entry>,
    /// The length of the symbol of its class and the class of the images. Only
    /// a routine with a record needs them.
    class: Option<(usize, Option<ClassId>)>,
}

impl Exported<'_> {
    /// Whether it is that of the method of `record`, with `Self` in a register.
    /// The name of the method of a helper has the class of the helper, and
    /// `Self` is of the class that is helped.
    fn is_of(&self, record: &Record<'_>, owner: Owner) -> bool {
        let registers = match &self.signature {
            Ok(_) => true,
            // The record has it when the name cannot be read further.
            Err(entry) => {
                record.entry.signature.is_some()
                    && entry.eax.evidence() == TypeEvidence::Unknown(Unknown::NoSignature)
            }
        };
        let (Some((length, class)), Some(kind)) = (self.class, record.kind) else {
            return false;
        };
        registers
            // `Self` of a helper of a record is of no class.
            && (record.class.is_none()
                || class == record.class
                || class == Some(owner.class) && !matches!(owner.helper, Helper::No(_)))
            && is_member(&self.name[length..], kind, record.entry.name)
    }
}

/// Answers what the routines of a set of images receive.
pub struct EntryReader<'w, 's, 'a> {
    classes: &'w ClassWorld<'s, 'a>,
    methods: &'w MethodWorld<'a>,
    /// For each image, the positions of its export names by ordinal.
    names: Vec<Vec<u32>>,
    /// The first ones are those that some image imports as a class.
    symbols: Symbols<'a>,
    helpers: Helpers,
    /// For each image, the classes that it imports and their slots, by name.
    imported: Vec<Vec<(&'a [u8], Rva)>>,
    /// The names of the routine asked, kept for its memory.
    read: Vec<Exported<'a>>,
    /// Those that give the interface of a parameter, when somebody asks for it.
    pub(super) interfaces: Option<&'w Interfaces<'a>>,
}

impl<'w, 's, 'a> EntryReader<'w, 's, 'a> {
    pub fn new(
        classes: &'w ClassWorld<'s, 'a>,
        methods: &'w MethodWorld<'a>,
        budget: &mut Budget,
    ) -> Result<Self> {
        let images = classes.set().images();
        let mut names = Vec::new();
        budget.allocate(&mut names, images.len())?;
        let mut symbols = Vec::new();
        let mut imported = Vec::new();
        budget.allocate(&mut imported, images.len())?;
        for tables in images {
            let exports = tables.exports().names();
            let mut order = Vec::new();
            budget.allocate(&mut order, exports.len())?;
            budget.sort(exports.len())?;
            order.extend(0..exports.len() as u32);
            sort_by_key(&mut order, budget, |&at| (exports[at as usize].ordinal, at))?;
            names.push(order);
            let mut own = Vec::new();
            let mut bytes = 0;
            for (module, import) in tables.imports().entries() {
                budget.work(2)?;
                if let ImportTarget::Name { name, .. } = import.target
                    && routine::is_class_symbol(name)
                {
                    let symbol = ClassSymbol {
                        module,
                        symbol: name,
                    };
                    budget.push(&mut symbols, symbol)?;
                    budget.push(&mut own, (name, import.slot))?;
                    bytes += name.len() as u64;
                }
            }
            budget.sort(own.len())?;
            budget.work(2 * search_work(own.len()) * bytes)?;
            sort_by_key(&mut own, budget, |&item| item)?;
            imported.push(own);
        }
        let symbols = Symbols::build(symbols, budget)?;
        Ok(Self {
            helpers: Helpers::build(classes, &symbols, budget)?,
            classes,
            methods,
            names,
            symbols,
            imported,
            read: Vec::new(),
            interfaces: None,
        })
    }

    /// The classes of the modules that were not given, for the numbers in the
    /// answers.
    pub fn symbols(&self) -> &Symbols<'a> {
        &self.symbols
    }

    /// The routine that a call of the image at `from` reaches by a cell, with
    /// `body` as in [`EntryReader::at`].
    pub fn called(
        &mut self,
        from: usize,
        target: CellTarget<'a>,
        body: Option<Sourced<SelfKind>>,
        budget: &mut Budget,
    ) -> Result<Entry> {
        match target {
            CellTarget::Address(at) => Ok(self.at(at.fact, body, budget)?.under(at.program)),
            CellTarget::External(external) => self.external(from, external, budget),
            CellTarget::Unreadable => Ok(Entry::unknown(Unknown::NoSignature, None)),
        }
    }

    /// The routine that starts at `code`. `body` is the role of EAX in the
    /// effect of a call to it, `None` when nobody prepared one. Only what its
    /// body proves is used, since the rest comes from the same names.
    pub fn at(
        &mut self,
        code: ImageVa,
        body: Option<Sourced<SelfKind>>,
        budget: &mut Budget,
    ) -> Result<Entry> {
        let (names, recorded) = self.recorded(code, budget)?;
        let entry = match recorded {
            Some(found) if found.settled => found.entry,
            Some(found) => {
                let named = self.named(code.image, &names, body, budget)?;
                found.entry.join(named)
            }
            None => self.named(code.image, &names, body, budget)?,
        };
        self.read = names;
        Ok(entry)
    }

    /// What the answers about the routine at `code` were read from.
    pub fn declaration(&mut self, code: ImageVa, budget: &mut Budget) -> Result<Declaration<'a>> {
        let (names, recorded) = self.recorded(code, budget)?;
        let settled = recorded.as_ref().is_some_and(|recorded| recorded.settled);
        let record = recorded.and_then(|recorded| recorded.record);
        let said = if settled { &[][..] } else { &names[..] };
        let declaration = Declaration {
            record: record.and_then(|record| Some((record.class?, record.entry.name))),
            name: said.first().map(|name| name.name),
            others: said.len().saturating_sub(1),
        };
        self.read = names;
        Ok(declaration)
    }

    /// The names of the routine at `code`, to be put back in `read`, and what
    /// its records say, as in [`EntryReader::by_records`].
    fn recorded(
        &mut self,
        code: ImageVa,
        budget: &mut Budget,
    ) -> Result<(Vec<Exported<'a>>, Option<Recorded<'a>>)> {
        let mut names = std::mem::take(&mut self.read);
        names.clear();
        self.visit_names(code, budget, |reader, name, budget| {
            let name = Exported {
                name,
                signature: reader.signature(name, budget)?,
                class: None,
            };
            budget.push(&mut names, name)
        })?;
        let recorded = self.by_records(code, &mut names, budget)?;
        Ok((names, recorded))
    }

    /// What the names of a routine of the image at `image` say.
    fn named(
        &self,
        image: usize,
        names: &[Exported<'a>],
        body: Option<Sourced<SelfKind>>,
        budget: &mut Budget,
    ) -> Result<Entry> {
        let body = body
            .filter(|body| body.source == EffectEvidence::BodyProven)
            .map(|body| body.value);
        let mut found: Option<Entry> = None;
        for name in names {
            budget.work(1)?;
            crate::look();
            let entry = match name.signature {
                Ok(signature) => self.exported(image, signature, body, budget)?,
                Err(entry) => entry,
            };
            found = Some(found.map_or(entry, |before| before.join(entry)));
        }
        Ok(found.unwrap_or(Entry::unknown(Unknown::NoSignature, None)))
    }

    /// What the records of the routine at `code` say, `None` when that is left
    /// to its `names`. The record of a generic method can have the address of
    /// another routine, so one that is of none of the names does not count.
    /// The record is there when all that count are of one method.
    fn by_records(
        &self,
        code: ImageVa,
        names: &mut [Exported<'a>],
        budget: &mut Budget,
    ) -> Result<Option<Recorded<'a>>> {
        let methods = self.methods.at(code, budget)?;
        if methods.is_empty() {
            return Ok(None);
        }
        for name in names.iter_mut() {
            budget.work(1 + name.name.len() as u64)?;
            crate::look();
            if let Some(symbol) = class_symbol(name.name) {
                let class = self.exported_class(code.image, symbol, budget)?;
                name.class = Some((symbol.len(), class));
            }
        }
        let mut found: Option<(Record<'a>, bool, ClassOfSelf)> = None;
        let (mut differ, mut agreed, mut settled) = (false, true, true);
        let mut supposed = ProgramSet::EMPTY;
        let mut other_kind: Option<Entry> = None;
        // All of them are read, so their order does not matter.
        for method in methods {
            crate::look();
            let (record, own, class, owner) = self.described(method, budget)?;
            // To compare it, since the entry pays only for its parameters.
            let length = 1 + record.entry.name.len() as u64;
            budget.work((1 + names.len() as u64).saturating_mul(length))?;
            let mut of = 0;
            for name in names.iter() {
                crate::look();
                if !name.is_of(&record, owner) {
                    continue;
                }
                of += 1;
                let itself = name.class.and_then(|(_, class)| class) == record.class;
                // A type that is read and is of no class is that of a record.
                if itself || class.err() == Some(Unknown::NotAClass) {
                    continue;
                }
                // The record counts because its class is a helper.
                match owner.helper {
                    Helper::Yes(program) => supposed = supposed.union(program),
                    Helper::No(_) => {}
                    // A module can still show that it is a common one.
                    Helper::Unsettled => settled = false,
                }
            }
            if of == 0 && !names.is_empty() {
                continue;
            }
            agreed &= of == names.len();
            match &found {
                None => found = Some((record, own, class)),
                Some((first, ..)) if *first == record => {}
                Some((first, ..)) => {
                    differ = true;
                    if first.kind != record.kind {
                        other_kind.get_or_insert(record.says(own, class, None));
                    }
                }
            }
        }
        let Some((record, own, class)) = found else {
            return Ok(None);
        };
        let agree = (!names.is_empty()).then_some(agreed);
        let entry = record.says(own, class, agree);
        let differing = |entry| Recorded {
            record: None,
            entry,
            program: ProgramSet::EMPTY,
            settled: true,
        };
        Ok(match other_kind {
            _ if !differ => Some(Recorded {
                record: Some(record),
                entry: entry.under(supposed),
                program: supposed,
                settled,
            }),
            // Two methods that every name can be of, such as the overloads of
            // one, have in common what the names say.
            _ if agree == Some(true) => None,
            Some(other) if names.is_empty() => {
                let eax = TypeAnswer::conflict(entry.eax.side(), other.eax.side());
                Some(differing(Entry { eax, first: None }))
            }
            _ => Some(differing(Entry::unknown(Unknown::NotOneMethod, None))),
        })
    }

    fn visit_names(
        &mut self,
        code: ImageVa,
        budget: &mut Budget,
        mut visit: impl FnMut(&mut Self, &'a [u8], &mut Budget) -> Result<()>,
    ) -> Result<()> {
        let tables = &self.classes.set().images()[code.image];
        let exports = tables.exports();
        budget.work(2 * search_work(exports.address_records()) + 1)?;
        let Some(rva) = tables.view().va_to_rva(code.va) else {
            return Ok(());
        };
        let names = exports.names();
        for ordinal in exports.ordinals_at(rva) {
            budget.work(1 + search_work(names.len()))?;
            let order = &self.names[code.image];
            let first = order.partition_point(|&at| {
                crate::look();
                names[at as usize].ordinal < ordinal
            });
            for at in first..names.len() {
                budget.work(1)?;
                crate::look();
                let name = names[self.names[code.image][at] as usize];
                if name.ordinal != ordinal {
                    break;
                }
                visit(self, name.name, budget)?;
            }
        }
        Ok(())
    }

    /// A method by its record, with whether its signature has `Self` in EAX,
    /// the class of it and the class with the record.
    fn described(
        &self,
        method: &Described,
        budget: &mut Budget,
    ) -> Result<(Record<'a>, bool, ClassOfSelf, Owner)> {
        let entry = self.methods.entry(method, budget)?;
        let first = entry.signature.and_then(|found| found.params().next());
        let own = first.filter(|own| own.name == b"Self" && own.place == Place::Reg(Register::EAX));
        let typed = match own {
            Some(own) => self.typed(method.code().image, own, budget)?,
            None => Typed::No,
        };
        let owner = Owner {
            class: method.class(),
            helper: self.helpers.of(method.class()),
        };
        let class = match typed {
            Typed::Class(class, program) => Ok((class, Helper::No(program))),
            Typed::No => Ok((owner.class, owner.helper)),
            Typed::Other(why) => Err(why),
        };
        let record = Record {
            kind: method.kind(),
            entry,
            class: class.ok().map(|(class, _)| class),
        };
        Ok((record, own.is_some(), class, owner))
    }

    /// The class of the type of `param`, a parameter of a method of the image
    /// at `image`.
    fn typed(&self, image: usize, param: MethodParam<'_>, budget: &mut Budget) -> Result<Typed> {
        if param.kind == Va(0) {
            return Ok(Typed::No);
        }
        let set = self.classes.set();
        let CellTarget::Address(info) = set.follow(image, param.kind, budget)? else {
            return Ok(Typed::Other(Unknown::ClassNotRead));
        };
        let tables = &set.images()[info.fact.image];
        let vmt = match class_of_type(tables, info.fact.va, budget)? {
            Ok(vmt) => vmt,
            Err(why) => return Ok(Typed::Other(why)),
        };
        let vmt = ImageVa {
            va: vmt,
            ..info.fact
        };
        Ok(match self.classes.find(vmt, budget)? {
            Some(class) => Typed::Class(class, info.program),
            None => Typed::Other(Unknown::ClassNotRead),
        })
    }

    /// A routine by a name that its image exports.
    fn exported(
        &self,
        image: usize,
        mut signature: Named<'a>,
        body: Option<SelfKind>,
        budget: &mut Budget,
    ) -> Result<Entry> {
        let layout = self.classes.set().images()[image]
            .classes()
            .settled_layout();
        if let (Some(body), [_, _]) = (body, signature.kinds) {
            match (body, layout) {
                (SelfKind::Instance, Some(VmtLayout::Delphi2To2007)) => {
                    signature.kinds = &[MethodKind::Instance];
                }
                (SelfKind::MetaclassFirstParam, Some(VmtLayout::Delphi2To2007)) => {
                    signature.kinds = &[MethodKind::Class];
                }
                // The later names do not list the class that a class method
                // receives, so this one receives only its parameters.
                (SelfKind::MetaclassFirstParam, Some(VmtLayout::Delphi2009OrLater)) => {
                    return Ok(Entry::unknown(Unknown::NoSelf, Some(Register::EAX)));
                }
                _ => {}
            }
        }
        let Some(class) = self.exported_class(image, signature.class, budget)? else {
            return Ok(Entry::unknown(Unknown::NotAClass, None));
        };
        let known = signature.says_kind(layout);
        Ok(signature.entry(Class::Known(class), known, self.helpers.of(class)))
    }

    /// The class whose VMT the image at `image` exports as `symbol`, `None`
    /// also when the name is of more than one address.
    fn exported_class(
        &self,
        image: usize,
        symbol: &[u8],
        budget: &mut Budget,
    ) -> Result<Option<ClassId>> {
        let tables = &self.classes.set().images()[image];
        let exports = tables.exports();
        budget.work(search_work(exports.names().len()))?;
        let mut found = None;
        let mut agree = true;
        exports.visit_name(symbol, budget, |export, budget| {
            budget.work(exports.ordinal_work())?;
            crate::look();
            let target = exports.by_ordinal(export.ordinal);
            agree &= found.is_none_or(|found| found == target);
            found = Some(target);
            Ok(agree)
        })?;
        let Some(Some(ExportTarget::Address(rva))) = found.filter(|_| agree) else {
            return Ok(None);
        };
        budget.work(section_work(tables.view()))?;
        match tables.view().rva_to_va(rva) {
            Some(va) => self.classes.find(ImageVa { image, va }, budget),
            None => Ok(None),
        }
    }

    /// A routine of a module that the image at `from` imports and that was not
    /// given.
    fn external(
        &mut self,
        from: usize,
        external: External<'a>,
        budget: &mut Budget,
    ) -> Result<Entry> {
        let ImportTarget::Name { name, .. } = external.symbol else {
            return Ok(Entry::unknown(Unknown::NoSignature, None));
        };
        let signature = match self.signature(name, budget)? {
            Ok(signature) => signature,
            Err(entry) => return Ok(entry),
        };
        let symbol = ClassSymbol {
            module: external.module,
            symbol: signature.class,
        };
        let class = self.symbols.number(symbol, budget)?;
        // The methods of a record have the same names as those of a class, and
        // only a class has a VMT to import.
        let is_class = self.symbols.is_first(class);
        let layout = self.classes.set().images()[from].classes().settled_layout();
        let known = is_class && signature.says_kind(layout);
        let helper = self.imported_helper(from, class, budget)?;
        Ok(signature.entry(Class::External(class), known, helper))
    }

    /// What a class that the image at `from` imports may be.
    fn imported_helper(&self, from: usize, class: SymbolId, budget: &mut Budget) -> Result<Helper> {
        if Helpers::is_base(self.symbols.get(class).symbol) {
            return Ok(Helper::Yes(ProgramSet::EMPTY));
        }
        self.helpers.import(class, from as u32, budget)
    }

    /// What `name` says of `Self`, or the answer when it leaves no class to
    /// look for.
    fn signature(
        &self,
        name: &'a [u8],
        budget: &mut Budget,
    ) -> Result<std::result::Result<Named<'a>, Entry>> {
        let unknown = |why, first| Ok(Err(Entry::unknown(why, first)));
        let signature = match abi::signature(name, budget) {
            Ok(signature) => signature,
            Err(Stop::Budget(error)) => return Err(error),
            Err(Stop::Bound) => return unknown(Unknown::NoSignature, None),
        };
        if signature.helper() {
            return unknown(Unknown::NoSignature, None);
        }
        match signature.conv() {
            Some(CallConv::Register) => {}
            Some(_) => return unknown(Unknown::NotInRegister, None),
            None => return unknown(Unknown::NoSignature, None),
        }
        let kinds: &'static [MethodKind] = match (signature.marker(), signature.self_kind()) {
            (_, SelfKind::None) => return unknown(Unknown::NoSelf, Some(Register::EAX)),
            (Marker::Constructor, _) => &[MethodKind::Constructor],
            (Marker::Destructor, _) => &[MethodKind::Destructor],
            (_, SelfKind::Instance) => &[MethodKind::Instance],
            // The first parameter is a class. It is that of a class method, or
            // the parameter of an instance method.
            _ => &[MethodKind::Instance, MethodKind::Class],
        };
        budget.work(name.len() as u64)?;
        let Some(class) = class_symbol(name) else {
            return unknown(Unknown::NoSignature, None);
        };
        if is_without_self(&name[class.len()..]) {
            return unknown(Unknown::NoSelf, None);
        }
        Ok(Ok(Named { class, kinds }))
    }
}

/// Whether `member`, a name after that of its class, is of a class method that
/// receives nothing for `Self`.
fn is_without_self(member: &[u8]) -> bool {
    WITHOUT_SELF.iter().any(|start| member.starts_with(start))
}

enum Typed {
    Class(ClassId, ProgramSet),
    Other(Unknown),
    /// The parameter has no type.
    No,
}

/// The VMT that the type info at `info` names, when it is that of a class.
fn class_of_type(
    tables: &ImageTables<'_>,
    info: Va,
    budget: &mut Budget,
) -> Result<std::result::Result<Va, Unknown>> {
    const CLASS: u8 = 7;
    budget.work(section_work(tables.view()) + 2)?;
    let head = u32::try_from(info.0)
        .ok()
        .and_then(|info| bytes_at(tables.view(), info));
    let Some(&[kind, name, ..]) = head else {
        return Ok(Err(Unknown::ClassNotRead));
    };
    if kind != CLASS {
        return Ok(Err(Unknown::NotAClass));
    }
    let vmt = tables.field(Va(info.0 + 2 + u64::from(name)), budget)?;
    Ok(vmt
        .map(|vmt| Va(u64::from(vmt)))
        .ok_or(Unknown::ClassNotRead))
}

/// What a decorated name says of `Self`.
#[derive(Clone, Copy)]
struct Named<'a> {
    /// The symbol of its class.
    class: &'a [u8],
    /// The kinds that the method can be of.
    kinds: &'static [MethodKind],
}

impl Named<'_> {
    /// Whether the name of a method of a class tells its kind. The compilers
    /// of the old layout mark the class methods, and all of them mark the
    /// constructors and the destructors. The layout of an image whose classes
    /// do not settle it says nothing.
    fn says_kind(&self, layout: Option<VmtLayout>) -> bool {
        layout == Some(VmtLayout::Delphi2To2007)
            || matches!(
                self.kinds,
                [MethodKind::Constructor] | [MethodKind::Destructor]
            )
    }

    /// The answer for a method of `class`, a candidate unless it is `known`
    /// that there is such a class and that the name tells the kind.
    fn entry(&self, class: Class, known: bool, helper: Helper) -> Entry {
        let mut found = TypeAnswer::proven(Type::NONE, Basis::FILES);
        for &kind in self.kinds {
            found = found.join(TypeAnswer::proven(received(kind, class), Basis::FILES));
        }
        let mut eax = of_class(found, helper);
        if !known {
            eax = eax.lacking(Missing::InstanceMethod);
        }
        Entry {
            eax,
            first: self.first(known, helper),
        }
    }

    /// The register of the first parameter, which depends on the kind.
    fn first(&self, known: bool, helper: Helper) -> Option<FirstParameter> {
        match self.kinds {
            &[kind] if known => after_self(kind, Some(helper)),
            _ => None,
        }
    }
}

/// `found` for a method of a class that is what `helper` says.
fn of_class(found: TypeAnswer, helper: Helper) -> TypeAnswer {
    let found = found.under(Basis::on(ProgramSet::of(Supposition::Declared)));
    match helper {
        Helper::Yes(_) => TypeAnswer::unknown(Unknown::Helper),
        Helper::No(program) => found.under(Basis::on(program)),
        Helper::Unsettled => found.lacking(Missing::NotHelper),
    }
}

/// What a method of `class` has in EAX, which may be `nil`.
fn received(kind: MethodKind, class: Class) -> Type {
    let instance = Type::of(Alt::Instance {
        class,
        exact: false,
    });
    let meta = Type::of(Alt::Meta {
        class,
        exact: false,
    });
    let parts: &[Type] = match kind {
        MethodKind::Static => return Type::NONE,
        MethodKind::Instance | MethodKind::Destructor => &[instance],
        MethodKind::Class => &[meta],
        // Another constructor calls it with the object.
        MethodKind::Constructor => &[instance, meta],
    };
    let join = |found: Type, part: &Type| found.join(part).unwrap_or(found);
    parts.iter().fold(Type::NIL, join)
}

/// The register after `Self` and the flag of a constructor or destructor.
/// `helper` is what the class of `Self` may be, `None` when it is of no class
/// or cannot be read. The constructor of a helper of a record has no flag, as
/// those of the record, so without the type of `Self` only that of a common
/// class is known to have one.
fn after_self(kind: MethodKind, helper: Option<Helper>) -> Option<FirstParameter> {
    let register = match kind {
        MethodKind::Static => Register::EAX,
        MethodKind::Instance | MethodKind::Class => Register::EDX,
        MethodKind::Destructor => Register::ECX,
        MethodKind::Constructor => {
            let first = FirstParameter::declared(Register::ECX);
            return match helper? {
                Helper::Yes(_) => None,
                Helper::No(program) => Some(first.under(Basis::on(program))),
                Helper::Unsettled => Some(first.lacking(Some(MissingSet::of(Missing::NotHelper)))),
            };
        }
    };
    Some(FirstParameter::declared(register))
}

/// Whether `member`, what a decorated name has after its class, can be of a
/// method of this kind and name. The names of the compilers that write the
/// records mark neither the class methods nor the static ones. The names of
/// the constructors and destructors do not have the one in the record.
fn is_member(member: &[u8], kind: MethodKind, name: &[u8]) -> bool {
    match kind {
        MethodKind::Constructor => member.starts_with(b"$bctr$"),
        MethodKind::Destructor => member.starts_with(b"$bdtr$"),
        MethodKind::Static | MethodKind::Instance | MethodKind::Class => {
            let rest = member.strip_prefix(name);
            !name.is_empty() && rest.is_some_and(|rest| rest.starts_with(b"$"))
        }
    }
}

/// The symbol of the class of a method, which is its name up to the last `@`
/// before the signature.
fn class_symbol(name: &[u8]) -> Option<&[u8]> {
    let head = abi::head(name).filter(|head| head.components > 1)?;
    Some(&name[..=head.separators.1])
}
