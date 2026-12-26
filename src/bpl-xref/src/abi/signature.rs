//! Places the declared parameters by the convention of the name.
//!
//! Register convention. Self, then the constructor or destructor flag, then the declared
//! parameters that fit in a dword take EAX, EDX and ECX in order. The others are pushed in
//! declaration order, so the last one is on top, and the callee removes them. A hidden result
//! pointer, which the name never shows, takes the next free register, or goes on the stack when
//! the three are taken. Then the callee may remove one dword more and the place of the other
//! stack parameters is not known.
//!
//! The constructor of a record has the name form of the one of a class and takes no flag, so its
//! parameters start at EDX. The name does not tell them apart, so a constructor has only what
//! both readings give, and `Signature::class_stack` keeps the stack of the one of a class for a
//! caller that knows the owner is one.
//!
//! Stdcall and cdecl push everything. Where a hidden result goes among the pushed parameters was
//! not measured, so their locations stay unknown. The stdcall callee removes them and a cdecl
//! callee removes nothing.

use super::demangle::{Grammar, MAX_PARAMS, TRUNCATION_FLOOR, decode};
use super::{
    CallConv, Loc, Marker, Mods, Param, SelfKind, SigCompleteness, Signature, StackKnowledge, Stop,
    Ty,
};
use crate::Budget;
use crate::x86::Register;

const ORDER: [Register; 3] = [Register::EAX, Register::EDX, Register::ECX];

/// Named types passed as one pointer by value, measured against `ret N` in Delphi 5 packages.
const POINTER_NAMED: [&[u8]; 5] = [
    b"System@AnsiString",
    b"System@WideString",
    b"System@UnicodeString",
    b"System@Variant",
    b"System@OleVariant",
];
const INTERFACE_TEMPLATE: &[u8] = b"System@%DelphiInterface$";

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Class {
    /// One dword that may go in a register.
    Word,
    /// Dwords that always go on the stack.
    Stack(u8),
    /// Size or passing not known from the name.
    Unknown,
}

/// Decodes `name` and lays out its parameters. Work is at most `4 * name.len() + 64` units.
pub fn signature(name: &[u8], budget: &mut Budget) -> Result<Signature, Stop> {
    let decoded = decode(name, budget)?;
    let long = name.len() >= TRUNCATION_FLOOR;
    let completeness = match decoded.grammar {
        Grammar::Full if long => SigCompleteness::Truncated,
        Grammar::Full => SigCompleteness::Complete,
        // the linker also alters the last bytes of long names, so an invalid byte there is
        // no proof that the compiler wrote a malformed name
        Grammar::EndOfName | Grammar::NoMarker | Grammar::Invalid if long => {
            SigCompleteness::Truncated
        }
        Grammar::EndOfName | Grammar::Invalid | Grammar::Undecorated => SigCompleteness::Malformed,
        Grammar::NoMarker | Grammar::Rtti => SigCompleteness::NotFunction,
    };
    let mut signature = Signature {
        conv: None,
        marker: decoded.marker,
        self_kind: match completeness {
            SigCompleteness::NotFunction => SelfKind::None,
            _ => SelfKind::Ambiguous,
        },
        hidden_flag_dl: false,
        const_method: decoded.const_method,
        helper: decoded.helper,
        components: decoded.components,
        params: Vec::new(),
        stack: StackKnowledge::Unknown,
        class_stack: None,
        completeness,
        grammar: decoded.grammar,
    };
    let usable = matches!(
        completeness,
        SigCompleteness::Complete | SigCompleteness::Truncated
    ) && decoded.grammar != Grammar::NoMarker;
    if !usable {
        return Ok(signature);
    }
    signature.conv = decoded.conv;
    signature.params = decoded.params;
    let complete = completeness == SigCompleteness::Complete;
    let register = signature.conv == Some(CallConv::Register);
    let structor = matches!(decoded.marker, Marker::Constructor | Marker::Destructor);
    let member = decoded.components >= 3;
    // leading registers before the declared parameters, one entry per reading of Self
    let (self_kind, readings): (SelfKind, &[u16]) = if decoded.helper {
        (SelfKind::None, &[0])
    } else if decoded.marker == Marker::Constructor {
        (SelfKind::Ambiguous, &[2, 1])
    } else if decoded.marker == Marker::Destructor {
        (SelfKind::Instance, &[2])
    } else if !member {
        (SelfKind::None, &[0])
    } else {
        match signature.params.first() {
            Some(first) if is_metaclass(first, name) => (SelfKind::Ambiguous, &[1, 0]),
            Some(_) => (SelfKind::Instance, &[1]),
            None if complete => (SelfKind::Instance, &[1]),
            // a cut before the first parameter hides whether it is a metaclass
            None => (SelfKind::Ambiguous, &[1, 0]),
        }
    };
    signature.self_kind = self_kind;
    signature.hidden_flag_dl = structor && register;
    if decoded.helper || signature.conv.is_none() || (structor && !register) {
        return Ok(signature);
    }
    let count = signature.params.len();
    // one unit per parameter and reading, the first reading also paying the classes
    budget.work(count as u64 * readings.len() as u64)?;
    let mut classes = [Class::Unknown; MAX_PARAMS];
    for (class, param) in classes.iter_mut().zip(&signature.params) {
        *class = class_of(param, name);
    }
    let classes = &classes[..count];
    let mut first = None;
    let mut merged: Option<([Loc; MAX_PARAMS], StackKnowledge)> = None;
    for &lead in readings {
        let reading = match signature.conv {
            Some(CallConv::Register) => register_layout(classes, lead, !structor, complete),
            Some(CallConv::Stdcall) => (
                [Loc::Unknown; MAX_PARAMS],
                stdcall_stack(classes, lead, complete),
            ),
            Some(CallConv::Cdecl) if complete => {
                ([Loc::Unknown; MAX_PARAMS], StackKnowledge::Exact(0))
            }
            _ => ([Loc::Unknown; MAX_PARAMS], StackKnowledge::Unknown),
        };
        first.get_or_insert(reading.1);
        merged = Some(match merged {
            None => reading,
            Some((mut locs, stack)) => {
                for (loc, other) in locs.iter_mut().zip(reading.0) {
                    if *loc != other {
                        *loc = Loc::Unknown;
                    }
                }
                (locs, stack.join(reading.1))
            }
        });
    }
    if let Some((locs, stack)) = merged {
        for (param, loc) in signature.params.iter_mut().zip(locs) {
            param.loc = loc;
        }
        signature.stack = stack;
        if decoded.marker == Marker::Constructor {
            signature.class_stack = first.filter(|&class| class != stack);
        }
    }
    Ok(signature)
}

/// The name of the VMT of the class of a constructor, `@Unit@TClass@` for
/// `@Unit@TClass@$bctr$qqr...`. Work is one unit per byte.
pub(super) fn constructed_class<'n>(
    name: &'n [u8],
    budget: &mut Budget,
) -> crate::Result<Option<&'n [u8]>> {
    const MARKER: &[u8] = b"@$bctr$";
    budget.work(name.len() as u64)?;
    let found = name.windows(MARKER.len()).position(|part| part == MARKER);
    Ok(found.map(|at| &name[..=at]))
}

/// The reading of Self that the stack the body of the routine removes settles, for a member whose
/// first parameter is a metaclass, the one case `signature` leaves `Ambiguous` by its two
/// readings. `pops` is in bytes, as a `ret N` gives it. The answer is `Instance` (EAX is Self and
/// the metaclass is a declared parameter) or `MetaclassFirstParam` (a class method, EAX is the
/// metaclass) when the count fits one reading only, and the kind of the signature otherwise.
/// `signature` must come from `name`. Work is one unit per parameter and reading.
pub fn settle_self(
    signature: &Signature,
    name: &[u8],
    pops: u16,
    budget: &mut Budget,
) -> Result<SelfKind, Stop> {
    let kind = signature.self_kind;
    let first_is_metaclass = signature
        .params
        .first()
        .is_some_and(|first| is_metaclass(first, name));
    if kind != SelfKind::Ambiguous
        || signature.marker != Marker::Function
        || signature.helper
        || signature.components < 3
        || signature.completeness != SigCompleteness::Complete
        || !first_is_metaclass
        || !pops.is_multiple_of(4)
    {
        return Ok(kind);
    }
    let count = signature.params.len();
    budget.work(2 * count as u64)?;
    let mut classes = [Class::Unknown; MAX_PARAMS];
    for (class, param) in classes.iter_mut().zip(&signature.params) {
        *class = class_of(param, name);
    }
    let classes = &classes[..count];
    let stack = |lead: u16| match signature.conv {
        Some(CallConv::Register) => register_layout(classes, lead, true, true).1,
        Some(CallConv::Stdcall) => stdcall_stack(classes, lead, true),
        _ => StackKnowledge::Unknown,
    };
    let dwords = StackKnowledge::Exact(pops / 4);
    let instance = dwords.le(stack(1));
    let class = dwords.le(stack(0));
    Ok(match (instance, class) {
        (true, false) => SelfKind::Instance,
        (false, true) => SelfKind::MetaclassFirstParam,
        _ => kind,
    })
}

fn is_metaclass(param: &Param, name: &[u8]) -> bool {
    param
        .named(name)
        .is_some_and(|text| text.ends_with(b"TMetaClass"))
}

/// What `param` of `name` has after the template of an interface when it is one, given by value or
/// as `const`. One by reference is the address of a variable.
pub(crate) fn interface<'a>(param: &Param, name: &'a [u8]) -> Option<&'a [u8]> {
    let mods = param.mods();
    let other = [Mods::POINTER, Mods::REFERENCE, Mods::CLOSURE];
    if other.into_iter().any(|other| mods.has(other)) {
        return None;
    }
    param.named(name)?.strip_prefix(INTERFACE_TEMPLATE)
}

/// The parameter of `name`, a constructor of a class, that goes in the register after its object
/// and the flag. Work is one unit per parameter, which the caller pays.
pub(crate) fn after_flag<'p>(signature: &'p Signature, name: &[u8]) -> Option<&'p Param> {
    let on_stack = |param: &&Param| matches!(class_of(param, name), Class::Stack(_));
    let first = signature.params().iter().find(|param| !on_stack(param))?;
    (class_of(first, name) == Class::Word).then_some(first)
}

fn class_of(param: &Param, name: &[u8]) -> Class {
    let mods = param.mods();
    // A method pointer passed by value is written `ynp` before its procedural type, and the
    // callee removes its two dwords. Only `r` makes it one pointer.
    if mods.has(Mods::CLOSURE) && !mods.has(Mods::REFERENCE) {
        return match param.ty() {
            Ty::Proc { .. } => Class::Stack(2),
            _ => Class::Unknown,
        };
    }
    if mods.has(Mods::POINTER) || mods.has(Mods::REFERENCE) {
        return Class::Word;
    }
    match param.ty() {
        Ty::Prim(b'c' | b's' | b'i' | b'l' | b'o' | b'b') => Class::Word,
        Ty::Prim(b'j' | b'd') => Class::Stack(2),
        Ty::Prim(b'f') => Class::Stack(1),
        Ty::Prim(b'g') => Class::Stack(3),
        Ty::Named { .. } => match param.named(name) {
            Some(text) if POINTER_NAMED.contains(&text) || text.starts_with(INTERFACE_TEMPLATE) => {
                Class::Word
            }
            _ => Class::Unknown,
        },
        _ => Class::Unknown,
    }
}

/// Layout under the register convention with `lead` registers taken before the declared
/// parameters. `hidden` says a hidden result may follow them, and `complete` that no parameter
/// is missing.
fn register_layout(
    classes: &[Class],
    lead: u16,
    hidden: bool,
    complete: bool,
) -> ([Loc; MAX_PARAMS], StackKnowledge) {
    let mut locs = [Loc::Unknown; MAX_PARAMS];
    if !complete {
        // a name of the length of a cut may have altered parameters, not only lost some
        return (locs, StackKnowledge::Unknown);
    }
    let mut sizes = [0u8; MAX_PARAMS];
    let mut registers = usize::from(lead);
    for (index, class) in classes.iter().enumerate() {
        match *class {
            Class::Word if registers < ORDER.len() => {
                locs[index] = Loc::Reg(ORDER[registers]);
                registers += 1;
            }
            Class::Word => sizes[index] = 1,
            Class::Stack(dwords) => sizes[index] = dwords,
            // whether it takes a register is not known, so neither is anything after it
            Class::Unknown => return (locs, StackKnowledge::Unknown),
        }
    }
    let total: u16 = sizes[..classes.len()].iter().map(|&n| u16::from(n)).sum();
    if hidden && registers == ORDER.len() {
        return (
            locs,
            StackKnowledge::Range {
                min: total,
                max: total + 1,
            },
        );
    }
    let mut above = 0u16;
    for index in (0..classes.len()).rev() {
        if sizes[index] > 0 {
            locs[index] = Loc::Stack {
                dword: above,
                dwords: sizes[index],
            };
            above += u16::from(sizes[index]);
        }
    }
    (locs, StackKnowledge::Exact(total))
}

fn stdcall_stack(classes: &[Class], lead: u16, complete: bool) -> StackKnowledge {
    if !complete {
        return StackKnowledge::Unknown;
    }
    let mut total = lead;
    for class in classes {
        total += match *class {
            Class::Word => 1,
            Class::Stack(dwords) => u16::from(dwords),
            Class::Unknown => return StackKnowledge::Unknown,
        };
    }
    StackKnowledge::Range {
        min: total,
        max: total + 1,
    }
}
