//! The bound of the selector of a jump table, read back from the jump one
//! instruction at a time. The chain of a flow and the straight run of `case`
//! take the same steps and differ in what they know of the way between two of
//! them.

use iced_x86::{ConditionCode, FlowControl, Mnemonic};

use crate::semantics::flags::{FlagEffect, flag_effect};
use crate::semantics::ops::{
    BinOp, ESP, GPRS, Gpr, Mem, NO_REG, NO_SUMMARY, Op, Part, ShiftOp, Src, View, lower,
};
use crate::x86::{Instruction, Register};

/// What the walk holds of the selector between two instructions.
pub(super) struct Walk {
    /// Register that holds the selector, or the index of its index table.
    reg: Gpr,
    /// Part of `reg` that a zero extension widened into the selector.
    narrow: Option<View>,
    /// Index table address and the address of its displacement field.
    index: Option<(u32, u32)>,
    /// The index table is read into the low byte of the register that
    /// addresses it.
    low_byte: bool,
    phase: Phase,
}

#[derive(Clone, Copy)]
enum Phase {
    /// Between the jump and the conditional branch.
    BeforeBranch,
    /// Between the conditional branch and its comparison.
    AfterBranch { inclusive: bool, default: u32 },
}

pub(super) enum Step {
    /// The walk goes on with the instruction above.
    Above,
    /// The selector comes from something that the walk does not follow. The
    /// bound is ambiguous when what is left of the chain has evidence of one.
    Lost,
    /// Something bounds a value, and nothing proves that it is the selector.
    Ambiguous,
    /// `and` of the selector with `2^k-1`, the mask.
    Masked(u32),
    Compared(Compared),
}

/// A comparison that bounds the selector, or the index of its index table.
pub(super) struct Compared {
    /// Every value that reaches the jump is in `0..count`.
    pub count: u64,
    /// Target of the branch that the other values take.
    pub default: u32,
    pub index: Option<(u32, u32)>,
    /// Register compared, as written there.
    pub selector: Register,
}

impl Walk {
    pub fn new(index: Gpr) -> Self {
        Self {
            reg: index,
            narrow: None,
            index: None,
            low_byte: false,
            phase: Phase::BeforeBranch,
        }
    }

    pub fn reg(&self) -> Gpr {
        self.reg
    }

    /// The 32-bit register that holds the selector.
    pub fn selector(&self) -> Register {
        let part = Part::Full;
        View {
            reg: self.reg,
            part,
        }
        .register()
    }

    /// Whether the walk is still below the conditional branch.
    pub fn before_branch(&self) -> bool {
        matches!(self.phase, Phase::BeforeBranch)
    }

    /// Steps back over `instruction`, which ends at `end`. `target` is where it
    /// goes when it is a direct branch.
    pub fn step(&mut self, instruction: &Instruction, end: u32, target: Option<u32>) -> Step {
        match self.phase {
            Phase::BeforeBranch => self.step_below(instruction, end, target),
            Phase::AfterBranch { inclusive, default } => {
                self.step_above(instruction, inclusive, default)
            }
        }
    }

    /// Below the conditional branch.
    fn step_below(&mut self, instruction: &Instruction, end: u32, target: Option<u32>) -> Step {
        if instruction.flow == FlowControl::ConditionalBranch {
            let inclusive = match instruction.condition {
                ConditionCode::a => true,
                ConditionCode::ae => false,
                _ => return Step::Ambiguous,
            };
            let Some(default) = target else {
                return Step::Ambiguous;
            };
            self.phase = Phase::AfterBranch { inclusive, default };
            return Step::Above;
        }
        if instruction.flow != FlowControl::Next || instruction.hands_over() {
            return Step::Lost;
        }
        let op = lower(instruction, || NO_SUMMARY);
        if !self.written_by(&op) {
            return Step::Above;
        }
        match source(&op, self.reg) {
            Source::Copy(from) if self.narrow.is_none() => self.reg = from,
            // The walk follows one widening of one register.
            Source::Widen(from) if self.narrow.is_none() => {
                self.narrow = Some(from);
                self.reg = from.reg;
            }
            Source::Index { reg, table, low } => {
                let high = self.narrow.is_some_and(|narrow| narrow.part == Part::High8);
                if self.index.is_some() || high {
                    return Step::Lost;
                }
                // The displacement is the last field of the instruction.
                self.index = Some((table, end.saturating_sub(4)));
                self.low_byte = low;
                self.narrow = None;
                self.reg = reg;
            }
            Source::Mask(_) if self.index.is_some() || self.narrow.is_some() => {
                return Step::Ambiguous;
            }
            Source::Mask(mask) => return Step::Masked(mask),
            Source::Copy(_) | Source::Widen(_) | Source::Other => return Step::Lost,
        }
        Step::Above
    }

    /// Between the conditional branch and its comparison.
    fn step_above(&self, instruction: &Instruction, inclusive: bool, default: u32) -> Step {
        let op = lower(instruction, || NO_SUMMARY);
        let (left, right) = match flag_effect(instruction, &op) {
            FlagEffect::Compare { left, right } => (left, right),
            FlagEffect::Keeps => {
                let transparent = instruction.flow == FlowControl::Next
                    && !instruction.hands_over()
                    && !self.written_by(&op);
                return if transparent {
                    Step::Above
                } else {
                    Step::Ambiguous
                };
            }
            FlagEffect::Test { .. }
            | FlagEffect::Subtract { .. }
            | FlagEffect::Result { .. }
            | FlagEffect::Changes => return Step::Ambiguous,
        };
        let (Src::Reg(compared), Src::Imm(value)) = (left, right) else {
            return Step::Ambiguous;
        };
        // A comparison of part of the register bounds only that part, unless
        // the jump uses its zero extension.
        if compared.reg != self.reg
            || (compared.part != Part::Full && self.narrow != Some(compared))
        {
            return Step::Ambiguous;
        }
        let value = u64::from(value) & (values(compared.part) - 1);
        let count = value + u64::from(inclusive);
        if self.width_bounds(count, compared) || (self.low_byte && count > 256) {
            return Step::Ambiguous;
        }
        Step::Compared(Compared {
            count,
            default,
            index: self.index,
            selector: compared.register(),
        })
    }

    /// Whether `op` may change the selector. While the selector is the zero
    /// extension of an 8-bit register, a `mov` into the other 8-bit half of
    /// the same register leaves it intact.
    fn written_by(&self, op: &Op) -> bool {
        if op.written() & (1 << self.reg) == 0 {
            return false;
        }
        let byte = |view: View| matches!(view.part, Part::Low8 | Part::High8);
        match (*op, self.narrow) {
            (Op::Move { dst, .. }, Some(narrow)) if byte(dst) && byte(narrow) => dst == narrow,
            _ => true,
        }
    }

    /// Whether the zero extension that reads the selector keeps it from taking
    /// each of the `count` values that the comparison of `compared` admits, or
    /// is what limits it. The extension keeps the values of a 32-bit register
    /// only while they fit the low part that it reads, and never when it reads
    /// a high byte. A comparison of the part that it reads with its largest
    /// value excludes none.
    fn width_bounds(&self, count: u64, compared: View) -> bool {
        self.narrow.is_some_and(|narrow| {
            if compared == narrow {
                count == values(narrow.part)
            } else {
                count > values(narrow.part) || narrow.part == Part::High8
            }
        })
    }
}

/// How many values a part of a register holds.
fn values(part: Part) -> u64 {
    match part {
        Part::Full => 1 << 32,
        Part::Low16 => 1 << 16,
        Part::Low8 | Part::High8 => 1 << 8,
    }
}

/// How an operation that writes the selector derives it.
enum Source {
    /// `mov` from another 32-bit register.
    Copy(Gpr),
    /// `movzx` from an 8-bit or 16-bit register.
    Widen(View),
    /// A byte read from an index table at `table` that `reg` addresses, into
    /// the `low` byte of that register or extended with zeros.
    Index {
        reg: Gpr,
        table: u32,
        low: bool,
    },
    /// `and` with `2^k-1`.
    Mask(u32),
    Other,
}

fn source(op: &Op, selector: Gpr) -> Source {
    match *op {
        Op::Move { dst, src } if dst.reg == selector => match (dst.part, src) {
            (Part::Full, Src::Reg(from)) if from.part == Part::Full => Source::Copy(from.reg),
            // The upper bits of the register stay those of the selector, zero
            // when it fits a byte.
            (Part::Low8, Src::Load(mem)) => match index_table(mem) {
                Some((reg, table)) if reg == dst.reg => Source::Index {
                    reg,
                    table,
                    low: true,
                },
                _ => Source::Other,
            },
            _ => Source::Other,
        },
        Op::Extend {
            signed: false,
            width,
            dst,
            src,
        } if dst.reg == selector && dst.part == Part::Full => match src {
            Src::Reg(from) => Source::Widen(from),
            Src::Load(mem) if width == 8 => {
                index_table(mem).map_or(Source::Other, |(reg, table)| Source::Index {
                    reg,
                    table,
                    low: false,
                })
            }
            _ => Source::Other,
        },
        Op::Binary {
            op: BinOp::And,
            dst,
            src: Src::Imm(mask),
        } if dst.reg == selector
            && dst.part == Part::Full
            && mask != u32::MAX
            && mask & mask.wrapping_add(1) == 0 =>
        {
            Source::Mask(mask)
        }
        _ => Source::Other,
    }
}

/// Register and displacement of `[register + disp32]`, with scale 1 and no
/// segment prefix.
fn index_table(mem: Mem) -> Option<(Gpr, u32)> {
    let known = |reg: u8| usize::from(reg) < GPRS;
    let reg = match (mem.base, mem.index) {
        (base, NO_REG) if known(base) => base,
        (NO_REG, index) if known(index) && mem.scale == 1 => index,
        _ => return None,
    };
    (!mem.prefixed).then_some((reg, mem.disp))
}

/// Whether `instruction` is evidence of a bound for the 32-bit register `reg`,
/// which is a conditional branch, a `cmp` or `test` of it or an `and` of it
/// with an immediate.
pub(super) fn bounds_something(instruction: &Instruction, reg: Gpr) -> bool {
    if instruction.flow == FlowControl::ConditionalBranch {
        return true;
    }
    let of_reg = |src: Src| matches!(src, Src::Reg(view) if view.reg == reg);
    let op = lower(instruction, || NO_SUMMARY);
    match flag_effect(instruction, &op) {
        FlagEffect::Compare { left, .. } | FlagEffect::Test { left, .. } => of_reg(left),
        FlagEffect::Keeps
        | FlagEffect::Subtract { .. }
        | FlagEffect::Result { .. }
        | FlagEffect::Changes => matches!(
            op,
            Op::Binary { op: BinOp::And, dst, src: Src::Imm(_) } if dst.reg == reg
        ),
    }
}

/// The value that `and register, 2^k-1` cuts, followed back from the mask.
/// The mask bounds the selector, but its count is the size of a table only
/// when every value that it admits may reach it, which a test before the mask
/// or a value with less than `k` free bits prevents.
pub(super) struct Masked {
    /// Register that holds the value.
    reg: Gpr,
    /// How many of its low bits decide the masked value.
    bits: u32,
}

impl Masked {
    pub fn new(reg: Gpr, mask: u32) -> Self {
        Self {
            reg,
            bits: mask.count_ones(),
        }
    }

    /// Whether the mask cuts some bit of the values of the whole register.
    pub fn cuts_register(&self) -> bool {
        self.is_cut(Part::Full)
    }

    /// Whether the mask cuts some bit of a value of `part` in the register. A
    /// mask that keeps the whole value is a zero extension, and the width
    /// bounds it. The low bits of the stack pointer are not free.
    fn is_cut(&self, part: Part) -> bool {
        self.reg != ESP && 1u64 << self.bits.min(63) < values(part)
    }

    /// Steps back over `instruction`, which runs right before. False when it
    /// may leave out some pattern of the bits that count.
    pub fn step_above(&mut self, instruction: &Instruction) -> bool {
        // `bound` traps when a value is out of the limits in memory, and a
        // division when the quotient does not fit. The value may be a copy,
        // so the registers that they read do not matter.
        if instruction.flow != FlowControl::Next
            || matches!(
                instruction.mnemonic,
                Mnemonic::Bound | Mnemonic::Div | Mnemonic::Idiv
            )
        {
            return false;
        }
        let op = lower(instruction, || NO_SUMMARY);
        if op.written() & (1 << self.reg) == 0 {
            return true;
        }
        let whole = View {
            reg: self.reg,
            part: Part::Full,
        };
        match op {
            Op::Move {
                dst,
                src: Src::Reg(from),
            }
            | Op::Extend {
                dst,
                src: Src::Reg(from),
                ..
            } if dst == whole && from.part != Part::High8 && self.is_cut(from.part) => {
                self.reg = from.reg;
            }
            Op::Lea {
                dst,
                base,
                index: NO_REG,
                ..
            } if dst == self.reg && base != NO_REG => self.reg = base,
            Op::Shift {
                op: ShiftOp::Shr | ShiftOp::Sar,
                dst,
                count: Src::Imm(count),
            } if dst == whole => self.bits += count & 0x1f,
            Op::Binary {
                op: BinOp::Add | BinOp::Sub,
                dst,
                src: Src::Imm(_),
            }
            | Op::Unary { dst, .. }
                if dst == whole => {}
            _ => return false,
        }
        true
    }
}
