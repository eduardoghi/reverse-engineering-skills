//! Abstract values of the 32-bit registers.
//!
//! A value is one element of a lattice of finite height, paired with the set
//! of hypotheses it depends on. The order is the product of both, and a
//! larger set of hypotheses is a weaker fact.
//!
//! - `Bot`, no execution reaches the point.
//! - `Const(c)`, the value is `c`.
//! - `Entry(r, d)`, the value of register `r` at the function entry plus
//!   `d`. `Entry(ESP, d)` is an address of the frame of the function.
//! - `Bits(m, v)`, the bits of mask `m` are those of `v`, the others are
//!   unknown. It never holds a frame address.
//! - `Top`, any value that is not derived from a frame address.
//! - `TopF`, any value, the top of the lattice.
//!
//! A frame address is any value derived from the stack pointer of the
//! function (`Entry(ESP, _)`), and only `Entry(ESP, _)` and `TopF` may hold
//! one. Every operation that the domain does not model exactly gives `TopF`
//! when an operand may be a frame address, so `Top` and `Bits` stay free of
//! them and the rules that depend on that (escape, aliasing) stay monotone.
//!
//! Height. A value rises at most 34 times (`Bot`, `Const`, `Bits` from 31
//! known bits to one, `Top`, `TopF`) and its hypothesis set at most four
//! times, so a register changes at most [`VALUE_HEIGHT`] times.

use super::hypotheses::HypothesisSet;

/// Register indexes, in the order of `crate::x86::GprMask`.
pub type Gpr = u8;
pub const EAX: Gpr = 0;
pub const EBX: Gpr = 1;
pub const ECX: Gpr = 2;
pub const EDX: Gpr = 3;
pub const ESI: Gpr = 4;
pub const EDI: Gpr = 5;
pub const ESP: Gpr = 6;
pub const EBP: Gpr = 7;
pub const GPRS: usize = 8;

/// Strict rises of one register value, kind and hypotheses together.
pub const VALUE_HEIGHT: u32 = 34 + 4;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Kind {
    Bot,
    Const(u32),
    Entry {
        reg: Gpr,
        delta: i32,
    },
    /// Known bits. The mask is neither empty nor complete, and the value has
    /// no bit outside the mask.
    Bits {
        mask: u32,
        value: u32,
    },
    Top,
    TopF,
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
#[repr(u8)]
enum Tag {
    Bot,
    Const,
    Entry,
    Bits,
    Top,
    TopF,
}

/// One abstract register value with its hypotheses, 12 bytes. The fields
/// are kept canonical, so equality is the equality of the denoted element.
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
            Kind::Bits { mask, value } => match bits(mask, value) {
                Kind::Bits { mask, value } => Value::raw(Tag::Bits, hypotheses, 0, mask, value),
                normal => Value::new(normal, hypotheses),
            },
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

    pub fn top_f(hypotheses: HypothesisSet) -> Value {
        Value::new(Kind::TopF, hypotheses)
    }

    pub fn kind(self) -> Kind {
        match self.tag {
            Tag::Bot => Kind::Bot,
            Tag::Const => Kind::Const(self.a),
            Tag::Entry => Kind::Entry {
                reg: self.reg,
                delta: self.a as i32,
            },
            Tag::Bits => Kind::Bits {
                mask: self.a,
                value: self.b,
            },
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

    /// Least upper bound.
    pub fn join(self, other: Value) -> Value {
        if self.is_bot() {
            return other;
        }
        if other.is_bot() {
            return self;
        }
        let hypotheses = self.hypotheses().union(other.hypotheses());
        Value::new(join_kind(self.kind(), other.kind()), hypotheses)
    }

    /// Whether `self` is at least as precise as `other`.
    pub fn leq(self, other: Value) -> bool {
        if self.is_bot() {
            return true;
        }
        if other.is_bot() {
            return false;
        }
        self.hypotheses().is_subset(other.hypotheses()) && leq_kind(self.kind(), other.kind())
    }

    /// Whether the value is one fixed number or one entry value plus a
    /// delta, which two points can compare.
    pub fn is_atom(self) -> bool {
        matches!(self.tag, Tag::Const | Tag::Entry)
    }
}

pub(crate) fn is_frame(kind: Kind) -> bool {
    matches!(kind, Kind::Entry { reg: ESP, .. } | Kind::TopF)
}

/// Known bits of a value without a frame address, `None` for a frame
/// address. A value with no known bit (an entry value, `Top`) gives an empty
/// mask.
pub(crate) fn known_bits(kind: Kind) -> Option<(u32, u32)> {
    match kind {
        Kind::Const(c) => Some((u32::MAX, c)),
        Kind::Bits { mask, value } => Some((mask, value)),
        Kind::Entry { reg: ESP, .. } | Kind::TopF => None,
        Kind::Entry { .. } | Kind::Top | Kind::Bot => Some((0, 0)),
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

pub(crate) fn join_kind(a: Kind, b: Kind) -> Kind {
    if a == b {
        return a;
    }
    match (a, b) {
        (Kind::Bot, other) | (other, Kind::Bot) => other,
        _ if is_frame(a) || is_frame(b) => Kind::TopF,
        (Kind::Const(_) | Kind::Bits { .. }, Kind::Const(_) | Kind::Bits { .. }) => {
            let (ma, va) = known_bits(a).unwrap_or((0, 0));
            let (mb, vb) = known_bits(b).unwrap_or((0, 0));
            bits(ma & mb & !(va ^ vb), va)
        }
        _ => Kind::Top,
    }
}

pub(crate) fn leq_kind(a: Kind, b: Kind) -> bool {
    if a == b || a == Kind::Bot || b == Kind::TopF {
        return true;
    }
    match b {
        Kind::Top => !is_frame(a),
        Kind::Bits { mask, value } => {
            matches!(a, Kind::Const(_) | Kind::Bits { .. }) && {
                let (ma, va) = known_bits(a).unwrap_or((0, 0));
                mask & !ma == 0 && va & mask == value
            }
        }
        _ => false,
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
        // The difference of two addresses of the same base is a number.
        (Kind::Entry { reg: ra, delta: da }, Kind::Entry { reg: rb, delta: db }) if ra == rb => {
            Kind::Const(da.wrapping_sub(db) as u32)
        }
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
        _ => Kind::TopF,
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

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ShiftOp {
    Shl,
    Shr,
    Sar,
}

/// The register view that an instruction reads or writes.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Part {
    Full,
    Low16,
    Low8,
    High8,
}

impl Part {
    /// Mask of the field in the 32-bit register and its shift.
    pub(crate) fn field(self) -> (u32, u32) {
        match self {
            Part::Full => (u32::MAX, 0),
            Part::Low16 => (0xffff, 0),
            Part::Low8 => (0xff, 0),
            Part::High8 => (0xff00, 8),
        }
    }
}

/// The field of `kind` read as a zero-extended number. A frame address
/// gives `TopF`, since part of it is still derived from the frame.
pub(crate) fn read_part(kind: Kind, part: Part) -> Kind {
    if part == Part::Full || kind == Kind::Bot {
        return kind;
    }
    let (field, shift) = part.field();
    let low = field >> shift;
    match known_bits(kind) {
        Some((m, v)) => bits(((m & field) >> shift) | !low, (v & field) >> shift),
        None => Kind::TopF,
    }
}

/// `old` with the field of `part` replaced by the low bits of `new`. The
/// bits outside the field keep their knowledge. A frame address on either
/// side gives `TopF`.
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
