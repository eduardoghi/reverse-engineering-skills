//! Abstract values of the 32-bit registers and of the stack positions.
//!
//! A value is one element of a lattice of finite height, paired with the set
//! of hypotheses it depends on. The order is the product of both, and a
//! larger set of hypotheses is a weaker fact.
//!
//! - `Bot`, no execution reaches the point.
//! - Atoms, which denote one value each.
//!   - `Const(c)`, the value is `c`.
//!   - `Entry(r, d)`, the value of register `r` at the function entry plus
//!     `d`. `Entry(ESP, d)` is an address of the frame of the function.
//!   - `Arg(e, d)`, the dword at `Entry(ESP, e)` at the function entry plus
//!     `d`, for a position at or above the entry stack pointer (the return
//!     address and the incoming arguments).
//!   - `Origin(site, kind, frame)`, some value that the instruction at RVA
//!     `site` produced, a load or the result of a call. It is provenance only.
//!     Two values with the same origin may come from different iterations of a
//!     loop, so they are never equal for that. `frame` tells whether the value
//!     may be an address of the frame.
//! - `Set(s)`, two to four atoms, kept in a [`Sets`] arena by the analysis.
//!   A set never holds a possible frame address.
//! - `Bits(m, v)`, the bits of mask `m` are those of `v`, the others are
//!   unknown. It never holds a frame address.
//! - `Byte`, any number below 2^8, which may be a part of a frame address but
//!   not one.
//! - `Top`, any value that is not derived from a frame address.
//! - `TopF`, any value, the top of the lattice.
//!
//! A frame address is any value derived from the stack pointer of the
//! function, and only `Entry(ESP, _)`, `Origin` with its flag, `Byte` and
//! `TopF` may hold one or a part of one. Every operation that the domain does
//! not model exactly gives `TopF` when an operand may be a frame address, so
//! `Top`, `Bits` and the sets stay free of them and the rules that depend on
//! that (escape, aliasing) stay monotone.
//!
//! Join. Two atomic values join into the union of their atoms, with at most
//! one `Origin` per site and kind whose flag is the OR of the flags. A union
//! of more than one atom that holds a possible frame address gives `TopF`, a
//! union above four atoms gives `Bits` when all are numbers and `Top`
//! otherwise. Any other pair joins by the bits, `TopF` when a side may be a
//! frame address and the result is not that side.
//!
//! Hypotheses. A value lists the hypotheses its claim rests on, and the
//! order compares them as sets, `TopF` included, so that every rule that
//! gathers hypotheses from its operands stays monotone. A rule that forgets
//! a value (an erased position, an unknown load) keeps the hypotheses of
//! what it forgets.
//!
//! Height. The longest chain of kinds is `Bot`, one atom, sets of two, three
//! and four numbers, `Bits` from the 29 bits that five distinct numbers can
//! share down to one, `Top` and `TopF`, 35 rises. `Byte` is above `Bits` of 24
//! or more bits and not below `Top`, so no chain with it is longer. With the
//! seven hypotheses a location changes at most [`VALUE_HEIGHT`] times. At a
//! loop head [`alpha`] takes sets and `Bits` to `Top` and `Byte` to `TopF`, so
//! a head rises at most a few times per location.

use std::collections::HashMap;

use super::hypotheses::{Hypothesis, HypothesisSet};
use crate::hash_bytes::table_bytes;
pub use crate::semantics::ops::{EAX, EBP, EBX, ECX, EDI, EDX, ESI, ESP, GPRS, Gpr, Part, ShiftOp};

/// Largest number of atoms of a set.
pub const SET_ATOMS: usize = 4;

/// Strict rises of one location value, kind and hypotheses together.
pub const VALUE_HEIGHT: u32 = 35 + HYPOTHESES;

/// How many hypotheses a value may list.
pub(super) const HYPOTHESES: u32 = Hypothesis::ALL.len() as u32;

/// What produced the value of an `Origin` atom.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum OriginKind {
    /// A load that the analysis follows to no stack position. With the flag
    /// it may read one, through an address that may be in the frame.
    Load,
    /// A register that a call destroys or gives as its result.
    CallResult,
}

/// Index of a set in its [`Sets`] arena.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct SetId(pub(crate) u32);

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Kind {
    Bot,
    Const(u32),
    Entry {
        reg: Gpr,
        delta: i32,
    },
    /// The dword at `Entry(ESP, offset)` at the entry plus `delta`, for an
    /// offset of zero or more.
    Arg {
        offset: i32,
        delta: i32,
    },
    Origin {
        site: u32,
        kind: OriginKind,
        frame: bool,
    },
    /// Two to four atoms, none of them a possible frame address.
    Set(SetId),
    /// Known bits. The mask is neither empty nor complete, and the value has
    /// no bit outside the mask.
    Bits {
        mask: u32,
        value: u32,
    },
    /// A number below 2^8 that may be a part of a frame address. Its parts
    /// may be put together again, so it counts as a possible frame address
    /// but for where a number of its size leads.
    Byte,
    Top,
    TopF,
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[repr(u8)]
enum Tag {
    Bot,
    Const,
    Entry,
    Arg,
    Origin,
    Set,
    Bits,
    Byte,
    Top,
    TopF,
}

/// One abstract value with its hypotheses, 12 bytes. The fields are kept
/// canonical, so equality is the equality of the denoted element within one
/// arena of sets.
#[derive(Clone, Copy, Eq, Hash, PartialEq)]
pub struct Value {
    tag: Tag,
    hypotheses: u8,
    reg: u8,
    a: u32,
    b: u32,
}

impl std::fmt::Debug for Value {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.hypotheses == 0 {
            write!(f, "{:?}", self.kind())
        } else {
            write!(f, "{:?} {:?}", self.kind(), self.hypotheses())
        }
    }
}

const ORIGIN_CALL: u8 = 1;
const ORIGIN_FRAME: u8 = 2;

impl Value {
    pub const BOT: Value = Value {
        tag: Tag::Bot,
        hypotheses: 0,
        reg: 0,
        a: 0,
        b: 0,
    };

    fn raw(tag: Tag, hypotheses: HypothesisSet, reg: u8, a: u32, b: u32) -> Value {
        Value {
            tag,
            hypotheses: hypotheses.bits(),
            reg,
            a,
            b,
        }
    }

    /// The canonical value of `kind`. `Bot` never carries hypotheses, and
    /// `Bits` is normalized to `Const` or `Top` when its mask is complete or
    /// empty.
    pub fn new(kind: Kind, hypotheses: HypothesisSet) -> Value {
        match kind {
            Kind::Bot => Value::BOT,
            Kind::Const(c) => Value::raw(Tag::Const, hypotheses, 0, c, 0),
            Kind::Entry { reg, delta } => {
                Value::raw(Tag::Entry, hypotheses, reg & 7, delta as u32, 0)
            }
            Kind::Arg { offset, delta } => {
                Value::raw(Tag::Arg, hypotheses, 0, offset as u32, delta as u32)
            }
            Kind::Origin { site, kind, frame } => {
                let flags = match kind {
                    OriginKind::Load => 0,
                    OriginKind::CallResult => ORIGIN_CALL,
                } | if frame { ORIGIN_FRAME } else { 0 };
                Value::raw(Tag::Origin, hypotheses, flags, site, 0)
            }
            Kind::Set(SetId(id)) => Value::raw(Tag::Set, hypotheses, 0, id, 0),
            Kind::Bits { mask, value } => match bits(mask, value) {
                Kind::Bits { mask, value } => Value::raw(Tag::Bits, hypotheses, 0, mask, value),
                normal => Value::new(normal, hypotheses),
            },
            Kind::Byte => Value::raw(Tag::Byte, hypotheses, 0, 0, 0),
            Kind::Top => Value::raw(Tag::Top, hypotheses, 0, 0, 0),
            Kind::TopF => Value::raw(Tag::TopF, hypotheses, 0, 0, 0),
        }
    }

    pub fn constant(c: u32) -> Value {
        Value::new(Kind::Const(c), HypothesisSet::EMPTY)
    }

    pub fn entry(reg: Gpr, delta: i32) -> Value {
        Value::new(Kind::Entry { reg, delta }, HypothesisSet::EMPTY)
    }

    pub fn top(hypotheses: HypothesisSet) -> Value {
        Value::new(Kind::Top, hypotheses)
    }

    pub fn top_f(hypotheses: HypothesisSet) -> Value {
        Value::new(Kind::TopF, hypotheses)
    }

    /// `Top`, or `TopF` when the value may be a frame address.
    pub fn any(frame: bool, hypotheses: HypothesisSet) -> Value {
        if frame {
            Value::top_f(hypotheses)
        } else {
            Value::top(hypotheses)
        }
    }

    pub fn kind(self) -> Kind {
        match self.tag {
            Tag::Bot => Kind::Bot,
            Tag::Const => Kind::Const(self.a),
            Tag::Entry => Kind::Entry {
                reg: self.reg,
                delta: self.a as i32,
            },
            Tag::Arg => Kind::Arg {
                offset: self.a as i32,
                delta: self.b as i32,
            },
            Tag::Origin => Kind::Origin {
                site: self.a,
                kind: if self.reg & ORIGIN_CALL != 0 {
                    OriginKind::CallResult
                } else {
                    OriginKind::Load
                },
                frame: self.reg & ORIGIN_FRAME != 0,
            },
            Tag::Set => Kind::Set(SetId(self.a)),
            Tag::Bits => Kind::Bits {
                mask: self.a,
                value: self.b,
            },
            Tag::Byte => Kind::Byte,
            Tag::Top => Kind::Top,
            Tag::TopF => Kind::TopF,
        }
    }

    pub fn hypotheses(self) -> HypothesisSet {
        HypothesisSet::from_bits(self.hypotheses)
    }

    pub fn is_bot(self) -> bool {
        self.tag == Tag::Bot
    }

    /// Whether the value may be an address of the frame.
    pub fn may_be_frame(self) -> bool {
        is_frame(self.kind())
    }

    /// The same element with more hypotheses. `Bot` stays without any.
    pub fn assuming(self, hypotheses: HypothesisSet) -> Value {
        if self.is_bot() {
            return self;
        }
        Value {
            hypotheses: self.hypotheses | hypotheses.bits(),
            ..self
        }
    }

    /// The same element with exactly `hypotheses`.
    fn with(self, hypotheses: HypothesisSet) -> Value {
        if self.is_bot() {
            return self;
        }
        Value {
            hypotheses: hypotheses.bits(),
            ..self
        }
    }

    /// Whether the value is one fixed number or one entry value plus a
    /// delta, which two points can compare. An `Origin` is not, since two
    /// points may see two executions of its site.
    pub fn is_atom(self) -> bool {
        matches!(self.tag, Tag::Const | Tag::Entry | Tag::Arg)
    }

    /// Whether the value is one atom, an `Origin` included.
    fn is_single(self) -> bool {
        matches!(self.tag, Tag::Const | Tag::Entry | Tag::Arg | Tag::Origin)
    }

    /// The element without hypotheses, for comparing atoms.
    fn bare(self) -> Value {
        Value {
            hypotheses: 0,
            ..self
        }
    }

    fn order_key(self) -> (Tag, u8, u32, u32) {
        let reg = if self.tag == Tag::Origin {
            self.reg & ORIGIN_CALL
        } else {
            self.reg
        };
        (self.tag, reg, self.a, self.b)
    }
}

/// The sets of one analysis, each kept once with its atoms in a canonical
/// order, so a set is equal to another exactly when their indexes are.
#[derive(Debug, Default)]
pub struct Sets {
    list: Vec<[Value; SET_ATOMS]>,
    index: HashMap<[Value; SET_ATOMS], u32>,
}

impl Sets {
    /// The atoms of `id`, without hypotheses.
    pub fn atoms(&self, id: SetId) -> &[Value] {
        let atoms = &self.list[id.0 as usize];
        let len = atoms.iter().take_while(|atom| !atom.is_bot()).count();
        &atoms[..len]
    }

    /// Whether `value` of these sets is `other` of `others`, whatever the
    /// numbers of their sets.
    pub(crate) fn same(&self, value: Value, other: Value, others: &Sets) -> bool {
        match (value.tag, other.tag) {
            (Tag::Set, Tag::Set) => {
                Value {
                    a: other.a,
                    ..value
                } == other
                    && self.atoms(SetId(value.a)) == others.atoms(SetId(other.a))
            }
            _ => value == other,
        }
    }

    pub fn len(&self) -> usize {
        self.list.len()
    }

    pub fn is_empty(&self) -> bool {
        self.list.is_empty()
    }

    /// Bytes of the arena, from the capacities of its vector and its index,
    /// with the table that the last growth of the index left behind, which
    /// lives while the entries move. The buffer that a growth of the vector
    /// leaves is never larger than that table, and the two grow one after
    /// the other, so it is covered by the same term.
    pub fn bytes(&self) -> u64 {
        let index = self.index.capacity();
        // A table starts with a capacity of 3 and about doubles.
        let before = if index > 3 { index / 2 } else { 0 };
        self.list.capacity() as u64 * size_of::<[Value; SET_ATOMS]>() as u64
            + table_bytes::<([Value; SET_ATOMS], u32)>(index)
            + table_bytes::<([Value; SET_ATOMS], u32)>(before)
    }

    fn find(&self, atoms: &[Value; SET_ATOMS]) -> Option<SetId> {
        self.index.get(atoms).map(|&id| SetId(id))
    }

    fn intern(&mut self, atoms: [Value; SET_ATOMS]) -> SetId {
        if let Some(id) = self.find(&atoms) {
            return id;
        }
        let id = self.list.len() as u32;
        self.list.push(atoms);
        self.index.insert(atoms, id);
        SetId(id)
    }
}

/// Access to the arena of sets. An analysis builds it, and a replay of a
/// block from its final entry state only reads it, since the fixed point
/// already applied the same operations to the same state and built every
/// set they make. A set that a reading arena lacks becomes `Top`, which is
/// above it.
pub(crate) enum Arena<'a> {
    Building(&'a mut Sets),
    Reading(&'a Sets),
}

impl Arena<'_> {
    pub(crate) fn sets(&self) -> &Sets {
        match self {
            Arena::Building(sets) => sets,
            Arena::Reading(sets) => sets,
        }
    }

    fn intern(&mut self, atoms: [Value; SET_ATOMS]) -> Option<SetId> {
        match self {
            Arena::Building(sets) => Some(sets.intern(atoms)),
            Arena::Reading(sets) => sets.find(&atoms),
        }
    }
}

#[cfg(test)]
thread_local! {
    static TEST_SETS: std::cell::RefCell<Sets> = std::cell::RefCell::new(Sets::default());
}

/// Runs `f` with the arena of sets that the tests of this thread share.
#[cfg(test)]
pub(crate) fn with_test_sets<R>(f: impl FnOnce(&mut Sets) -> R) -> R {
    TEST_SETS.with(|sets| f(&mut sets.borrow_mut()))
}

#[cfg(test)]
impl Value {
    /// [`join`] in the arena of the tests.
    pub(crate) fn join(self, other: Value) -> Value {
        with_test_sets(|sets| join(self, other, &mut Arena::Building(sets)))
    }

    /// [`leq`] in the arena of the tests.
    pub(crate) fn leq(self, other: Value) -> bool {
        with_test_sets(|sets| leq(self, other, sets))
    }
}

/// The atoms of an atomic value (one atom or a set), without hypotheses.
fn atoms_of(value: Value, sets: &Sets) -> Option<Vec<Value>> {
    match value.tag {
        Tag::Set => Some(sets.atoms(SetId(value.a)).to_vec()),
        _ if value.is_single() => Some(vec![value.bare()]),
        _ => None,
    }
}

/// Whether atom `a` is covered by atom `b`. An `Origin` is covered by the
/// one of the same site and kind whose flag is at least its own.
fn atom_leq(a: Value, b: Value) -> bool {
    if a.tag == Tag::Origin && b.tag == Tag::Origin {
        a.a == b.a
            && (a.reg & ORIGIN_CALL) == (b.reg & ORIGIN_CALL)
            && (a.reg & ORIGIN_FRAME) <= (b.reg & ORIGIN_FRAME)
    } else {
        a == b
    }
}

/// The union of two lists of atoms, sorted, with one `Origin` per site and
/// kind whose flag is the OR of the flags.
///
/// Each list has at most [`SET_ATOMS`], so the sort of the eight takes at most
/// 28 comparisons, a constant of the unit that the join of two values costs.
fn merge(a: &[Value], b: &[Value]) -> Vec<Value> {
    let mut all: Vec<Value> = a.iter().chain(b).copied().collect();
    all.sort_by_key(|atom| atom.order_key());
    let mut out: Vec<Value> = Vec::with_capacity(all.len());
    for atom in all {
        match out.last_mut() {
            Some(last) if last.order_key() == atom.order_key() => {
                if atom.tag == Tag::Origin {
                    last.reg |= atom.reg & ORIGIN_FRAME;
                }
            }
            _ => out.push(atom),
        }
    }
    out
}

/// Common known bits of a list of values, `None` when one of them is not a
/// number.
fn common_bits(values: &[Value]) -> Option<(u32, u32)> {
    let mut known: Option<(u32, u32)> = None;
    for value in values {
        let (m, v) = match value.kind() {
            Kind::Const(c) => (u32::MAX, c),
            Kind::Bits { mask, value } => (mask, value),
            _ => return None,
        };
        known = Some(match known {
            None => (m, v),
            Some((km, kv)) => (km & m & !(kv ^ v), kv),
        });
    }
    known
}

/// The numbers a value may be, as known bits. `None` when it is not made of
/// numbers only.
fn numeric(value: Value, sets: &Sets) -> Option<(u32, u32)> {
    match value.tag {
        Tag::Const | Tag::Bits => common_bits(&[value]),
        Tag::Set => common_bits(sets.atoms(SetId(value.a))),
        _ => None,
    }
}

/// The kind of `value` that the arithmetic reads. A set becomes the bits its
/// numbers share, or `Top` when one atom is not a number. No set is a frame
/// address, so this is above every atom of the set.
pub(crate) fn flat(value: Value, sets: &Sets) -> Kind {
    match value.kind() {
        Kind::Set(id) => match common_bits(sets.atoms(id)) {
            Some((mask, value)) => bits(mask, value),
            None => Kind::Top,
        },
        kind => kind,
    }
}

/// Least upper bound.
pub(crate) fn join(a: Value, b: Value, arena: &mut Arena<'_>) -> Value {
    if a.is_bot() {
        return b;
    }
    if b.is_bot() {
        return a;
    }
    let hypotheses = a.hypotheses().union(b.hypotheses());
    if a.bare() == b.bare() {
        return a.with(hypotheses);
    }
    let sets = arena.sets();
    let kind = match (atoms_of(a, sets), atoms_of(b, sets)) {
        (Some(left), Some(right)) => {
            let atoms = merge(&left, &right);
            if atoms.len() == 1 {
                return atoms[0].with(hypotheses);
            }
            if atoms.iter().any(|atom| atom.may_be_frame()) {
                Kind::TopF
            } else if atoms.len() <= SET_ATOMS {
                let mut array = [Value::BOT; SET_ATOMS];
                array[..atoms.len()].copy_from_slice(&atoms);
                match arena.intern(array) {
                    Some(id) => Kind::Set(id),
                    None => Kind::Top,
                }
            } else {
                match common_bits(&atoms) {
                    Some((mask, value)) => bits(mask, value),
                    None => Kind::Top,
                }
            }
        }
        _ => {
            if leq_kind(a, b, sets) {
                return b.with(hypotheses);
            }
            if leq_kind(b, a, sets) {
                return a.with(hypotheses);
            }
            if a.may_be_frame() || b.may_be_frame() {
                Kind::TopF
            } else {
                match (numeric(a, sets), numeric(b, sets)) {
                    (Some((ma, va)), Some((mb, vb))) => bits(ma & mb & !(va ^ vb), va),
                    _ => Kind::Top,
                }
            }
        }
    };
    Value::new(kind, hypotheses)
}

/// Whether `a` is at least as precise as `b`.
pub(crate) fn leq(a: Value, b: Value, sets: &Sets) -> bool {
    if a.is_bot() {
        return true;
    }
    if b.is_bot() {
        return false;
    }
    a.hypotheses().is_subset(b.hypotheses()) && leq_kind(a, b, sets)
}

/// The order of the kinds, hypotheses aside.
fn leq_kind(a: Value, b: Value, sets: &Sets) -> bool {
    if a.bare() == b.bare() || a.is_bot() || b.tag == Tag::TopF {
        return true;
    }
    match b.tag {
        Tag::Top => !a.may_be_frame(),
        Tag::Byte => numeric(a, sets).is_some_and(is_byte),
        Tag::Bits => match numeric(a, sets) {
            Some((ma, va)) => b.a & !ma == 0 && va & b.a == b.b,
            None => false,
        },
        Tag::Set | Tag::Const | Tag::Entry | Tag::Arg | Tag::Origin => {
            match (atoms_of(a, sets), atoms_of(b, sets)) {
                (Some(left), Some(right)) => left
                    .iter()
                    .all(|&atom| right.iter().any(|&other| atom_leq(atom, other))),
                _ => false,
            }
        }
        Tag::Bot | Tag::TopF => false,
    }
}

/// The abstraction at the loop heads. A set and `Bits` become `Top`, `Byte`
/// becomes `TopF`, any other value stays, with its hypotheses. It is monotone,
/// extensive and idempotent.
pub(crate) fn alpha(value: Value) -> Value {
    match value.tag {
        Tag::Set | Tag::Bits => Value::top(value.hypotheses()),
        Tag::Byte => Value::top_f(value.hypotheses()),
        _ => value,
    }
}

pub(crate) fn is_frame(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::Entry { reg: ESP, .. } | Kind::Byte | Kind::TopF | Kind::Origin { frame: true, .. }
    )
}

/// Known bits of a value without a frame address, `None` for a frame
/// address. A value with no known bit (an entry value, an origin, `Top`)
/// gives an empty mask. A set reaches the arithmetic through [`flat`].
pub(crate) fn known_bits(kind: Kind) -> Option<(u32, u32)> {
    match kind {
        Kind::Const(c) => Some((u32::MAX, c)),
        Kind::Bits { mask, value } => Some((mask, value)),
        _ if is_frame(kind) => None,
        Kind::Entry { .. }
        | Kind::Arg { .. }
        | Kind::Origin { .. }
        | Kind::Set(_)
        | Kind::Top
        | Kind::Bot => Some((0, 0)),
        Kind::Byte | Kind::TopF => None,
    }
}

/// Whether the known bits of a number, its mask and their value, put it below 2^8.
fn is_byte((mask, value): (u32, u32)) -> bool {
    (mask & !value) >> 8 == 0xff_ffff
}

/// A number whose bits are not known and that is at most `kind` when that is a byte.
fn bounded(kind: Kind) -> Kind {
    match kind == Kind::Byte || known_bits(kind).is_some_and(is_byte) {
        true => Kind::Byte,
        false => Kind::TopF,
    }
}

/// `Bits` normalized, `Const` with a complete mask and `Top` with an empty
/// one.
pub(crate) fn bits(mask: u32, value: u32) -> Kind {
    match mask {
        0 => Kind::Top,
        u32::MAX => Kind::Const(value),
        _ => Kind::Bits {
            mask,
            value: value & mask,
        },
    }
}

/// A result the domain does not model, `TopF` when an operand may be a
/// frame address.
pub(crate) fn unknown(operands: &[Kind]) -> Kind {
    if operands.contains(&Kind::Bot) {
        Kind::Bot
    } else if operands.iter().any(|&kind| is_frame(kind)) {
        Kind::TopF
    } else {
        Kind::Top
    }
}

pub(crate) fn add(a: Kind, b: Kind) -> Kind {
    match (a, b) {
        (Kind::Const(x), Kind::Const(y)) => Kind::Const(x.wrapping_add(y)),
        (Kind::Entry { reg, delta }, Kind::Const(k))
        | (Kind::Const(k), Kind::Entry { reg, delta }) => Kind::Entry {
            reg,
            delta: delta.wrapping_add(k as i32),
        },
        (Kind::Arg { offset, delta }, Kind::Const(k))
        | (Kind::Const(k), Kind::Arg { offset, delta }) => Kind::Arg {
            offset,
            delta: delta.wrapping_add(k as i32),
        },
        _ => unknown(&[a, b]),
    }
}

pub(crate) fn sub(a: Kind, b: Kind) -> Kind {
    match (a, b) {
        (Kind::Const(x), Kind::Const(y)) => Kind::Const(x.wrapping_sub(y)),
        (Kind::Entry { reg, delta }, Kind::Const(k)) => Kind::Entry {
            reg,
            delta: delta.wrapping_sub(k as i32),
        },
        (Kind::Arg { offset, delta }, Kind::Const(k)) => Kind::Arg {
            offset,
            delta: delta.wrapping_sub(k as i32),
        },
        // The difference of two values of the same base is a number.
        (Kind::Entry { reg: ra, delta: da }, Kind::Entry { reg: rb, delta: db }) if ra == rb => {
            Kind::Const(da.wrapping_sub(db) as u32)
        }
        (
            Kind::Arg {
                offset: oa,
                delta: da,
            },
            Kind::Arg {
                offset: ob,
                delta: db,
            },
        ) if oa == ob => Kind::Const(da.wrapping_sub(db) as u32),
        _ => unknown(&[a, b]),
    }
}

pub(crate) fn and(a: Kind, b: Kind) -> Kind {
    match (known_bits(a), known_bits(b)) {
        _ if a == Kind::Bot || b == Kind::Bot => Kind::Bot,
        (Some((ma, va)), Some((mb, vb))) => {
            let ones = (ma & va) & (mb & vb);
            let zeros = (ma & !va) | (mb & !vb);
            bits(ones | zeros, ones)
        }
        _ if bounded(a) == Kind::Byte => Kind::Byte,
        _ => bounded(b),
    }
}

pub(crate) fn or(a: Kind, b: Kind) -> Kind {
    match (known_bits(a), known_bits(b)) {
        _ if a == Kind::Bot || b == Kind::Bot => Kind::Bot,
        (Some((ma, va)), Some((mb, vb))) => {
            let ones = (ma & va) | (mb & vb);
            let zeros = (ma & !va) & (mb & !vb);
            bits(ones | zeros, ones)
        }
        _ => Kind::TopF,
    }
}

pub(crate) fn xor(a: Kind, b: Kind) -> Kind {
    match (known_bits(a), known_bits(b)) {
        _ if a == Kind::Bot || b == Kind::Bot => Kind::Bot,
        (Some((ma, va)), Some((mb, vb))) => bits(ma & mb, va ^ vb),
        _ => Kind::TopF,
    }
}

pub(crate) fn not(a: Kind) -> Kind {
    match known_bits(a) {
        _ if a == Kind::Bot => Kind::Bot,
        Some((m, v)) => bits(m, !v),
        None => Kind::TopF,
    }
}

pub(crate) fn neg(a: Kind) -> Kind {
    match a {
        Kind::Const(c) => Kind::Const(c.wrapping_neg()),
        _ => unknown(&[a]),
    }
}

/// Shift by a count already reduced to `0..32`. A zero count leaves the
/// operand as it is.
pub(crate) fn shift(op: ShiftOp, a: Kind, count: u32) -> Kind {
    if count == 0 || a == Kind::Bot {
        return a;
    }
    let Some((m, v)) = known_bits(a) else {
        return Kind::TopF;
    };
    match op {
        ShiftOp::Shl => bits((m << count) | ((1u32 << count) - 1), v << count),
        ShiftOp::Shr => bits((m >> count) | !(u32::MAX >> count), v >> count),
        ShiftOp::Sar => bits(((m as i32) >> count) as u32, ((v as i32) >> count) as u32),
    }
}

/// The field of `kind` read as a zero-extended number. A frame address
/// gives `TopF`, or `Byte` for a field of eight bits, since part of it is
/// still derived from the frame.
pub(crate) fn read_part(kind: Kind, part: Part) -> Kind {
    if part == Part::Full || kind == Kind::Bot {
        return kind;
    }
    let (field, shift) = part.field();
    let low = field >> shift;
    match known_bits(kind) {
        Some((m, v)) => bits(((m & field) >> shift) | !low, (v & field) >> shift),
        None if part == Part::Low16 => Kind::TopF,
        None => Kind::Byte,
    }
}

/// `old` with the field of `part` replaced by the low bits of `new`. The
/// bits outside the field keep their knowledge. A frame address on either
/// side gives `TopF`, or `Byte` in the low byte of a number that is one.
pub(crate) fn write_part(old: Kind, part: Part, new: Kind) -> Kind {
    if part == Part::Full {
        return new;
    }
    if old == Kind::Bot || new == Kind::Bot {
        return Kind::Bot;
    }
    let (field, shift) = part.field();
    match (known_bits(old), known_bits(new)) {
        (Some((mo, vo)), Some((mn, vn))) => {
            let (nm, nv) = ((mn << shift) & field, (vn << shift) & field);
            bits((mo & !field) | nm, (vo & mo & !field) | (nv & nm))
        }
        _ if part == Part::Low8 => bounded(old),
        _ => Kind::TopF,
    }
}

/// Sign extension of the low `width` bits (8 or 16).
pub(crate) fn sign_extend(kind: Kind, width: u32) -> Kind {
    if kind == Kind::Bot {
        return kind;
    }
    let low = (1u32 << width) - 1;
    let sign = 1u32 << (width - 1);
    match known_bits(kind) {
        Some((m, v)) => {
            let (m, v) = (m & low, v & low);
            if m & sign != 0 {
                let high = if v & sign != 0 { !low } else { 0 };
                bits(m | !low, v | high)
            } else {
                bits(m, v)
            }
        }
        None => Kind::TopF,
    }
}

#[cfg(test)]
mod memory_tests {
    use super::{SET_ATOMS, Sets, Value};
    use crate::hash_bytes::assert_covers_every_size;
    use crate::test_alloc;

    /// A set of two constants of its own for each `n`.
    fn atoms(n: u32) -> [Value; SET_ATOMS] {
        [
            Value::constant(n),
            Value::constant(!n),
            Value::BOT,
            Value::BOT,
        ]
    }

    #[test]
    fn the_tables_of_the_index_are_covered_at_every_size() {
        assert_covers_every_size(|at| (atoms(at as u32), at as u32));
    }

    #[test]
    fn the_arena_is_charged_for_all_it_holds_while_it_grows() {
        const SIZES: u32 = 14_337;
        let mut charged = Vec::with_capacity(SIZES as usize);
        let mut sets = Sets::default();
        for n in 0..SIZES {
            sets.intern(atoms(n));
            charged.push(sets.bytes());
        }
        drop(sets);

        test_alloc::start();
        let mut sets = Sets::default();
        let mut before = 0;
        for (n, &bytes) in (0..).zip(&charged) {
            // Mirrored before the set is made, so every allocation of its
            // growth is compared with what the arena counts after it.
            test_alloc::charge((bytes - before) as i64);
            before = bytes;
            sets.intern(atoms(n));
        }
        let report = test_alloc::stop();
        assert_eq!(sets.len(), SIZES as usize);
        assert!(report.worst_excess <= 0, "{report:?}");
    }
}
