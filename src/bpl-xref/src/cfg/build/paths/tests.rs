//! The search over small programs with words of four bits, against every
//! execution of them, and its pieces against the flags and the values that
//! the processor computes.

use std::convert::Infallible;

use super::*;

/// The flags that a condition reads, as the processor sets them.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(in crate::cfg::build) struct Eflags {
    pub carry: bool,
    pub zero: bool,
    pub sign: bool,
    pub overflow: bool,
}

impl Eflags {
    /// `ZF` and `SF` of `result`, with the other two given.
    pub fn of(result: u64, bits: u32, carry: bool, overflow: bool) -> Self {
        Self {
            carry,
            zero: result == 0,
            sign: negative(result, bits),
            overflow,
        }
    }

    pub fn of_difference(a: u64, b: u64, bits: u32) -> Self {
        let result = a.wrapping_sub(b) & ((1 << bits) - 1);
        let overflow =
            negative(a, bits) != negative(b, bits) && negative(result, bits) != negative(a, bits);
        Self::of(result, bits, a < b, overflow)
    }

    pub fn of_sum(a: u64, b: u64, bits: u32) -> Self {
        let result = (a + b) & ((1 << bits) - 1);
        let overflow =
            negative(a, bits) == negative(b, bits) && negative(result, bits) != negative(a, bits);
        Self::of(result, bits, a + b != result, overflow)
    }

    pub fn takes(self, condition: Condition) -> bool {
        match condition {
            Condition::Equal => self.zero,
            Condition::NotEqual => !self.zero,
            Condition::Below => self.carry,
            Condition::AboveEqual => !self.carry,
            Condition::BelowEqual => self.carry || self.zero,
            Condition::Above => !self.carry && !self.zero,
            Condition::Less => self.sign != self.overflow,
            Condition::GreaterEqual => self.sign == self.overflow,
            Condition::LessEqual => self.zero || self.sign != self.overflow,
            Condition::Greater => !self.zero && self.sign == self.overflow,
            Condition::Negative => self.sign,
            Condition::NotNegative => !self.sign,
        }
    }
}

pub(in crate::cfg::build) fn negative(value: u64, bits: u32) -> bool {
    value >> (bits - 1) & 1 == 1
}

pub(in crate::cfg::build) const CONDITIONS: [Condition; 12] = [
    Condition::Equal,
    Condition::NotEqual,
    Condition::Below,
    Condition::AboveEqual,
    Condition::BelowEqual,
    Condition::Above,
    Condition::Less,
    Condition::GreaterEqual,
    Condition::LessEqual,
    Condition::Greater,
    Condition::Negative,
    Condition::NotNegative,
];

impl State {
    /// `register` when the registers held `start` at the cut node, with how
    /// many of its low bits are known.
    pub(in crate::cfg::build) fn reads(
        &self,
        register: u8,
        start: &[u64; REGISTERS],
    ) -> Option<(u64, u8)> {
        let (bits, value) = match self.registers[usize::from(register)] {
            Content::Unknown => return None,
            Content::Full(value) => (self.width.0 as u8, value),
            Content::Low(bits, value) => (bits, value),
        };
        let field = field(start[usize::from(value.register)], value.key);
        Some((self.width.wrap(field + value.add), bits))
    }

    /// Whether an execution with those values is one of the state.
    pub(in crate::cfg::build) fn admits(&self, start: &[u64; REGISTERS]) -> bool {
        self.facts.all().iter().all(|fact| {
            let value = field(start[usize::from(self.facts.register)], fact.key);
            on(Width(u32::from(fact.key.bits)), fact.arc, value)
        })
    }
}

fn field(value: u64, key: Key) -> u64 {
    value >> key.shift & ((1 << key.bits) - 1)
}

/// Whether `value` is on `arc`, which goes around a circle of `width` bits.
fn on(width: Width, arc: Arc, value: u64) -> bool {
    width.wrap(value.wrapping_sub(arc.low)) < arc.len
}

#[test]
fn the_arc_of_a_condition_has_the_values_whose_flags_meet_it() {
    let agrees = |width: Width, with: u64, value: u64| {
        let flags = Eflags::of_difference(value, with, width.0);
        for condition in CONDITIONS {
            let arc = width.holds(condition, with);
            assert_eq!(
                arc.is_some_and(|arc| on(width, arc, value)),
                flags.takes(condition),
                "{condition:?} of {value:#x} and {with:#x}, {width:?}"
            );
            assert_eq!(flags.takes(condition.negated()), !flags.takes(condition));
        }
    };
    for bits in 2..=6 {
        for with in 0..1 << bits {
            for value in 0..1 << bits {
                agrees(Width(bits), with, value);
            }
        }
    }
    for bits in [8, 16, 32] {
        let size = 1u64 << bits;
        let edges = [
            0,
            1,
            2,
            size / 2 - 1,
            size / 2,
            size / 2 + 1,
            size - 2,
            size - 1,
        ];
        for with in edges {
            for value in edges {
                agrees(Width(bits), with, value);
            }
        }
    }
}

/// Every arc of a circle of `width` bits.
fn arcs(width: Width) -> impl Iterator<Item = Arc> {
    (0..width.size()).flat_map(move |low| (1..=width.size()).map(move |len| Arc { low, len }))
}

fn values(width: Width, arcs: &[Arc]) -> u64 {
    (0..width.size())
        .filter(|&value| arcs.iter().any(|&arc| on(width, arc, value)))
        .fold(0, |set, value| set | 1 << value)
}

#[test]
fn two_arcs_meet_on_the_values_of_both() {
    let width = Width(4);
    for a in arcs(width) {
        // Turning both turns what they share.
        for b in arcs(width).filter(|_| a.low % 5 == 0) {
            let mut common = Vec::new();
            width.meet(a, b, &mut common);
            assert_eq!(
                values(width, &common),
                values(width, &[a]) & values(width, &[b]),
                "{a:?} {b:?}"
            );
            // Two pieces share no value.
            let count: u64 = common.iter().map(|arc| arc.len).sum();
            assert_eq!(count, u64::from(values(width, &common).count_ones()));
        }
        let runs = width.runs(&[a]);
        assert_eq!(runs.count(), a.len);
        let back = runs.one_arc(width).unwrap();
        assert_eq!(values(width, &[back]), values(width, &[a]));
        for value in 0..width.size() {
            assert_eq!(runs.holds(value), on(width, a, value));
        }
    }
}

#[test]
fn an_arc_covers_the_ones_whose_values_it_has() {
    let width = Width(4);
    for wide in arcs(width) {
        let all = values(width, &[wide]);
        for narrow in arcs(width) {
            let covers = width.covers(wide, narrow);
            let inside = values(width, &[narrow]) & !all == 0;
            assert_eq!(covers, inside, "{wide:?} {narrow:?}");
            // What the two share is then the whole narrow one.
            let mut common = Vec::new();
            width.meet(wide, narrow, &mut common);
            assert_eq!(covers, common == [narrow], "{wide:?} {narrow:?}");
        }
    }
}

#[test]
fn a_narrower_field_has_the_values_of_the_ones_left_in_the_wider() {
    let width = Width(5);
    for (shift, bits) in [(0, 5), (0, 4), (1, 4), (2, 3)] {
        let from = Key { shift, bits };
        let inner = (shift..shift + bits)
            .flat_map(|shift| (1..=bits).map(move |bits| Key { shift, bits }))
            .filter(|&key| from.covers(key));
        for to in inner {
            for arc in arcs(Width(u32::from(bits))) {
                let image = width.image(&width.of_field(arc, bits), from, to);
                let mut expected = 0u64;
                for value in 0..1u64 << bits {
                    if on(Width(u32::from(bits)), arc, value) {
                        expected |= 1 << (value >> (to.shift - shift) & ((1 << to.bits) - 1));
                    }
                }
                assert_eq!(values(width, &image), expected, "{from:?} {to:?} {arc:?}");
            }
        }
    }
}

impl Width {
    /// The values of `arc`, on a circle of `bits` bits, as arcs of this one.
    fn of_field(self, arc: Arc, bits: u8) -> Vec<Arc> {
        let runs = Width(u32::from(bits)).runs(&[arc]).0;
        runs.iter()
            .map(|&(first, last)| Arc {
                low: first,
                len: last - first + 1,
            })
            .collect()
    }
}

const WORD: Width = Width(4);
const LOW: u8 = 2;
/// The target of a jump that leaves by the last instruction.
const OUT: u32 = u32::MAX;

/// An instruction over the registers `a`, which selects the target, and `b`,
/// and over one word of memory, which the search does not follow.
#[derive(Clone, Copy, Debug)]
enum Op {
    /// `a` gets the word in memory, or its low bits alone.
    Load,
    LoadLow,
    Store,
    /// `a` keeps its low bits alone.
    Widen,
    /// `b = a`.
    Save,
    /// `a = b`.
    Restore,
    Set(u64),
    And(u64),
    /// Masks the low bits of `a`, and the others stay.
    AndPart(u64),
    Shift(u8),
    Add(u64),
    Compare(u64),
    /// Compares `b`.
    CompareSaved(u64),
    /// Compares the word in memory.
    CompareStored(u64),
    Branch(Condition, u32),
    Jump(u32),
    /// The indirect jump.
    Site,
    Stop,
}

/// A program whose nodes are the positions of its instructions. It is
/// entered at the first one.
#[derive(Clone, Debug)]
struct Small {
    ops: Vec<Op>,
    paid: usize,
    /// The payment that is refused.
    refuses: Option<usize>,
    /// The ceiling that ended the last search.
    ended: Option<Ceiling>,
    /// A node that something besides its edges may enter.
    unseen: Option<u32>,
}

/// What an execution holds before an instruction.
#[derive(Clone, Copy)]
struct Now {
    node: u32,
    a: u64,
    b: u64,
    memory: u64,
    flags: Eflags,
}

impl Now {
    /// A number of its own below `nodes << 16`.
    fn place(&self) -> usize {
        let Eflags {
            carry,
            zero,
            sign,
            overflow,
        } = self.flags;
        let words = self.a << 8 | self.b << 4 | self.memory;
        [carry, zero, sign, overflow].iter().fold(
            (self.node as usize) << 12 | words as usize,
            |place, &bit| place << 1 | usize::from(bit),
        )
    }
}

/// What an execution does with the branches.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Mode {
    /// What the processor does.
    Real,
    /// A branch goes both ways whatever the flags are.
    Untested,
}

impl Small {
    fn new(ops: &[Op]) -> Self {
        let mut ops = ops.to_vec();
        let last = ops.len() as u32 - 1;
        for op in &mut ops {
            if let Op::Branch(_, to @ OUT) | Op::Jump(to @ OUT) = op {
                *to = last;
            }
        }
        Self {
            ops,
            paid: 0,
            refuses: None,
            ended: None,
            unseen: None,
        }
    }

    fn site(&self) -> u32 {
        let site = self.ops.iter().position(|op| matches!(op, Op::Site));
        site.unwrap() as u32
    }

    fn successors(&self, node: u32) -> Vec<u32> {
        match self.ops[node as usize] {
            Op::Site | Op::Stop => Vec::new(),
            Op::Jump(to) => vec![to],
            Op::Branch(_, to) => vec![to, node + 1],
            _ => vec![node + 1],
        }
    }

    fn bound(&mut self, limits: Limits) -> Option<Bound> {
        let site = self.site();
        self.paid = 0;
        self.ended = None;
        let Ok(bound) = bound(self, site, 0, WORD, limits);
        bound
    }

    /// The values of `a` at the jump, one bit each, over every execution that
    /// begins at `from` with any registers, memory and flags.
    fn run(&self, from: u32, mode: Mode) -> u64 {
        // What no instruction reads is left at zero.
        let reads = |reads: fn(&Op) -> bool| if self.ops.iter().any(reads) { 15 } else { 0 };
        let of_b = reads(|op| matches!(op, Op::Restore | Op::CompareSaved(_)));
        let of_memory = reads(|op| matches!(op, Op::Load | Op::LoadLow | Op::CompareStored(_)));
        let mut arrived = 0;
        let mut seen = vec![false; self.ops.len() << 16];
        let mut stack = Vec::new();
        for start in 0..1u64 << 16 {
            let bit = |at: u32| start >> at & 1 == 1;
            let (a, b, memory) = (start & 15, start >> 4 & 15, start >> 8 & 15);
            if b & !of_b == 0 && memory & !of_memory == 0 {
                stack.push(Now {
                    node: from,
                    a,
                    b,
                    memory,
                    flags: Eflags {
                        carry: bit(12),
                        zero: bit(13),
                        sign: bit(14),
                        overflow: bit(15),
                    },
                });
            }
        }
        while let Some(now) = stack.pop() {
            if !std::mem::replace(&mut seen[now.place()], true) {
                self.after(now, mode, &mut arrived, &mut stack);
            }
        }
        arrived
    }

    fn after(&self, now: Now, mode: Mode, arrived: &mut u64, next: &mut Vec<Now>) {
        let Now {
            node, a, b, memory, ..
        } = now;
        let on = Now {
            node: node + 1,
            ..now
        };
        let gives = |a: u64, flags: Eflags| Now { a, flags, ..on };
        let low = |value: u64| value & ((1 << LOW) - 1);
        match self.ops[node as usize] {
            Op::Load => next.push(Now { a: memory, ..on }),
            Op::LoadLow => next.push(Now {
                a: low(memory),
                ..on
            }),
            Op::Store => next.push(Now { memory: a, ..on }),
            Op::Widen => next.push(Now { a: low(a), ..on }),
            Op::Save => next.push(Now { b: a, ..on }),
            Op::Restore => next.push(Now { a: b, ..on }),
            Op::Set(a) => next.push(Now { a, ..on }),
            Op::And(mask) => {
                next.push(gives(a & mask, Eflags::of(a & mask, WORD.0, false, false)));
            }
            Op::AndPart(mask) => {
                let part = low(a) & mask;
                let flags = Eflags::of(part, u32::from(LOW), false, false);
                next.push(gives(a - low(a) + part, flags));
            }
            Op::Shift(by) => {
                // The processor defines the carry, and the overflow of one
                // place only. The search reads neither.
                for other in 0..4 {
                    let flags = Eflags::of(a >> by, WORD.0, other & 1 == 1, other & 2 == 2);
                    next.push(gives(a >> by, flags));
                }
            }
            Op::Add(by) => {
                next.push(gives(WORD.wrap(a + by), Eflags::of_sum(a, by, WORD.0)));
            }
            Op::Compare(with) => next.push(gives(a, Eflags::of_difference(a, with, WORD.0))),
            Op::CompareSaved(with) => {
                next.push(gives(a, Eflags::of_difference(b, with, WORD.0)));
            }
            Op::CompareStored(with) => {
                next.push(gives(a, Eflags::of_difference(memory, with, WORD.0)));
            }
            Op::Branch(condition, to) => {
                let taken = now.flags.takes(condition);
                if taken || mode == Mode::Untested {
                    next.push(Now { node: to, ..now });
                }
                if !taken || mode == Mode::Untested {
                    next.push(on);
                }
            }
            Op::Jump(to) => next.push(Now { node: to, ..now }),
            Op::Site => *arrived |= 1 << a,
            Op::Stop => {}
        }
    }
}

impl Host for Small {
    type Stop = Infallible;

    fn ended(&mut self, ceiling: Ceiling) {
        self.ended = Some(ceiling);
    }

    fn entry(&mut self, node: u32) -> Result<Option<Entry>, Infallible> {
        Ok(Some(match node {
            0 => Entry::Unseen,
            _ if self.unseen == Some(node) => Entry::Unseen,
            _ => Entry::Edges,
        }))
    }

    fn predecessors(&mut self, node: u32, most: usize) -> Result<Option<Vec<u32>>, Infallible> {
        let before: Vec<u32> = (0..self.ops.len() as u32)
            .filter(|&from| self.successors(from).contains(&node))
            .collect();
        Ok((before.len() <= most).then_some(before))
    }

    fn step(
        &mut self,
        node: u32,
        state: &State,
        _region: &Region<'_>,
        _room: usize,
    ) -> Result<Step, Infallible> {
        let mut after = *state;
        let bits = WORD.0 as u8;
        match self.ops[node as usize] {
            Op::Load | Op::LoadLow => after.forget(0),
            Op::Store => {}
            Op::Widen => after.widen(0, 0, LOW),
            Op::Save => after.copy(1, 0),
            Op::Restore => after.copy(0, 1),
            Op::Set(value) => after.constant(0, value),
            Op::And(mask) => {
                after.and(0, mask, bits);
                after.compare(0, 0, bits, false);
            }
            Op::AndPart(mask) => {
                after.and(0, mask, LOW);
                after.compare(0, 0, LOW, false);
            }
            Op::Shift(by) => {
                after.shift_right(0, by);
                after.compare(0, 0, bits, true);
            }
            Op::Add(by) => {
                after.add(0, by);
                after.compare(0, 0, bits, true);
            }
            Op::Compare(with) => after.compare(0, with, bits, false),
            Op::CompareSaved(with) => after.compare(1, with, bits, false),
            Op::CompareStored(_) => after.forget_flags(),
            Op::Branch(condition, to) => {
                let mut edges = Vec::new();
                for (to, condition) in [(to, condition), (node + 1, condition.negated())] {
                    match state.when(condition) {
                        When::States(states) => {
                            edges.extend(states.into_iter().map(|state| (to, state)));
                        }
                        When::Above => return Ok(Step::Above),
                        When::Unknown => return Ok(Step::Unknown),
                        When::Full => return Ok(Step::Ended(Ceiling::Facts)),
                    }
                }
                return Ok(Step::Next(edges));
            }
            Op::Jump(to) => return Ok(Step::Next(vec![(to, after)])),
            Op::Site | Op::Stop => return Ok(Step::Next(Vec::new())),
        }
        Ok(Step::Next(vec![(node + 1, after)]))
    }

    fn pay(&mut self, _work: Work) -> Result<bool, Infallible> {
        self.paid += 1;
        Ok(self.refuses != Some(self.paid))
    }
}

const LIMITS: Limits = Limits {
    nodes: 32,
    steps: 1_024,
    states: 128,
    runs: 16,
    entries: 8,
};

/// The values of a bound, one bit each.
fn recorded(bound: &Bound) -> u64 {
    values(WORD, &[bound.values])
}

#[test]
fn neither_a_mask_nor_a_width_is_an_end() {
    let ends = |parts: &[&[Op]]| {
        let mut program = Small::new(&[parts.concat(), vec![Op::Site, Op::Stop]].concat());
        judged(&mut program).map(|judged| judged.values)
    };
    let above = |compare| [compare, Op::Branch(Condition::Above, OUT)];
    let mask: &[Op] = &[Op::And(7)];
    for width in [
        &[Op::Widen][..],
        &[Op::Widen, Op::Shift(1)],
        &[Op::Shift(2)],
        mask,
        &[Op::Shift(1), Op::And(3)],
    ] {
        assert_eq!(ends(&[width]), None, "{width:?}");
    }
    // The program tests the word before it loads it, or the value before it
    // stores it.
    let test = above(Op::Compare(5));
    let stored = above(Op::CompareStored(5));
    assert_eq!(ends(&[&stored, &[Op::Load], mask]), None);
    assert_eq!(ends(&[&test, &[Op::Store, Op::Load], mask]), None);
    // It tests the word that the value went to.
    assert_eq!(ends(&[&[Op::Store], &stored, mask]), None);
    // A test of the selector is an end, below the mask or above it.
    for origin in [Op::Load, Op::Add(0)] {
        assert_eq!(ends(&[&[origin], mask, &test]), Some(0b11_1111));
        assert_eq!(ends(&[&[origin], &test, mask]), Some(0b11_1111));
    }
    // It is one when it takes the last value, and not when it takes others.
    let without = |value| [Op::Compare(value), Op::Branch(Condition::Equal, OUT)];
    assert_eq!(ends(&[&[Op::Widen], &without(3)]), Some(0b111));
    assert_eq!(ends(&[&[Op::Widen], &without(0)]), None);
}

#[test]
fn a_node_that_something_unseen_enters_needs_a_test_below_it() {
    let above = Op::Branch(Condition::Above, 5);
    let bound = |ops: [Op; 6], unseen| {
        let mut program = Small::new(&ops);
        program.unseen = unseen;
        program.bound(LIMITS).map(|bound| recorded(&bound))
    };
    // The test is above the node that the mask is in.
    let guarded = [
        Op::Compare(2),
        above,
        Op::And(7),
        Op::Add(0),
        Op::Site,
        Op::Stop,
    ];
    assert_eq!(bound(guarded, None), Some(0b111));
    assert_eq!(bound(guarded, Some(2)), None);
    // A mask below another node gives the same end.
    assert_eq!(bound(guarded, Some(3)), None);
    assert_eq!(bound(guarded, Some(1)), None);
    assert_eq!(bound(guarded, Some(0)), Some(0b111));
    // The test and the constant are below it.
    let below = [
        Op::Add(0),
        Op::Compare(2),
        above,
        Op::And(3),
        Op::Site,
        Op::Stop,
    ];
    assert_eq!(bound(below, Some(1)), Some(0b111));
    let constant = [
        Op::Compare(2),
        above,
        Op::Set(3),
        Op::And(1),
        Op::Site,
        Op::Stop,
    ];
    assert_eq!(bound(constant, Some(2)), Some(0b10));
}

/// Six values that a test leaves, and two ways that meet between it and the
/// jump.
fn diamond() -> Small {
    Small::new(&[
        Op::Compare(5),
        Op::Branch(Condition::Above, 7),
        Op::Compare(2),
        Op::Branch(Condition::Above, 5),
        Op::Add(0),
        Op::Save,
        Op::Site,
        Op::Stop,
    ])
}

#[test]
fn a_ceiling_admits_what_it_says_and_one_less_refuses() {
    let whole = diamond().bound(LIMITS).unwrap();
    assert_eq!(recorded(&whole), 0b11_1111);
    assert_eq!(whole.nodes, (0..7).collect::<Vec<u32>>());
    let exact = Limits {
        nodes: whole.nodes.len(),
        steps: whole.steps,
        states: whole.states,
        entries: whole.values.len,
        ..LIMITS
    };
    assert_eq!(recorded(&diamond().bound(exact).unwrap()), 0b11_1111);
    let less = |change: fn(&mut Limits)| {
        let mut limits = exact;
        change(&mut limits);
        limits
    };
    for (ceiling, limits) in [
        (Ceiling::Nodes, less(|limits| limits.nodes -= 1)),
        (Ceiling::Steps, less(|limits| limits.steps -= 1)),
        (Ceiling::States, less(|limits| limits.states -= 1)),
        (Ceiling::Entries, less(|limits| limits.entries -= 1)),
    ] {
        let mut program = diamond();
        assert!(program.bound(limits).is_none(), "{limits:?}");
        assert_eq!(program.ended, Some(ceiling));
    }
    // The values 0 and 2 come before the 1 that joins them.
    let mut program = Small::new(&[
        Op::Branch(Condition::Below, 3),
        Op::Branch(Condition::Equal, 5),
        Op::Jump(7),
        Op::Set(0),
        Op::Jump(8),
        Op::Set(2),
        Op::Jump(8),
        Op::Set(1),
        Op::Site,
    ]);
    let runs = |runs| Limits { runs, ..LIMITS };
    assert_eq!(recorded(&program.bound(runs(2)).unwrap()), 0b111);
    assert_eq!(program.ended, None);
    assert!(program.bound(runs(1)).is_none());
    assert_eq!(program.ended, Some(Ceiling::Runs));
}

/// What refuses a bound for what the code does is no ceiling, and neither are the
/// values of a jump that no table of the address space could have.
#[test]
fn a_refusal_of_the_code_names_no_ceiling() {
    let limits = Limits {
        entries: 2,
        ..LIMITS
    };
    let refused = |ops: &[Op]| {
        let mut program = Small::new(ops);
        assert!(program.bound(limits).is_none());
        program.ended
    };
    let guarded = |last| {
        refused(&[
            Op::Compare(last),
            Op::Branch(Condition::Above, OUT),
            Op::Site,
            Op::Stop,
        ])
    };
    assert_eq!(guarded(limits.entries), Some(Ceiling::Entries));
    assert_eq!(guarded(WORD.size() / 4 - 1), Some(Ceiling::Entries));
    assert_eq!(guarded(WORD.size() / 4), None);
    // A load after the test, no test and a hole.
    let loaded = [
        Op::Compare(5),
        Op::Branch(Condition::Above, OUT),
        Op::Load,
        Op::Site,
        Op::Stop,
    ];
    assert_eq!(refused(&loaded), None);
    assert_eq!(refused(&[Op::Site]), None);
    let holed = [
        Op::Branch(Condition::Below, 3),
        Op::Set(0),
        Op::Jump(4),
        Op::Set(2),
        Op::Site,
    ];
    assert_eq!(refused(&holed), None);
}

#[test]
fn a_loop_is_followed_while_it_brings_something() {
    // The second turn has fewer values at the branch and another comparison
    // before it, and gives 3 and 4. The third one has nothing that the second
    // did not have.
    let mut program = Small::new(&[
        Op::Compare(9),
        Op::Branch(Condition::Above, OUT),
        Op::Compare(5),
        Op::Branch(Condition::Below, 5),
        Op::Site,
        Op::Compare(3),
        Op::Jump(3),
        Op::Stop,
    ]);
    let bound = program.bound(LIMITS).unwrap();
    assert_eq!(recorded(&bound), 0b11_1111_1000);
    assert_eq!((bound.steps, bound.states), (19, 10));
}

#[test]
fn a_payment_that_is_refused_refuses_the_bound() {
    let mut program = diamond();
    assert!(program.bound(LIMITS).is_some());
    for payment in 1..=program.paid {
        program.refuses = Some(payment);
        assert!(program.bound(LIMITS).is_none(), "{payment}");
        assert_eq!(program.paid, payment, "work after a refused payment");
    }
}

#[test]
fn a_path_remembers_so_many_fields_and_no_more() {
    let mut state = State::new(Width(32));
    for field in 0..=MAX_FACTS {
        state.and(0, (1 << (31 - field)) - 1, 32);
        state.compare(0, 1, 32, false);
        let next = state.when(Condition::NotEqual);
        if field == MAX_FACTS {
            assert!(matches!(next, When::Full));
        } else {
            let When::States(states) = next else {
                panic!("{field}");
            };
            state = states[0];
        }
    }
}

/// A state holds all of another one only when each of its tests has the values
/// that the same test has there.
#[test]
fn a_state_with_more_tests_does_not_hold_one_with_less() {
    let of = |register, facts: &[(Key, Arc)]| {
        let mut state = State::new(Width(4));
        for &(key, arc) in facts {
            assert!(state.facts.set(register, Fact { key, arc }));
        }
        state
    };
    let whole = (Key { shift: 0, bits: 4 }, Arc { low: 2, len: 9 });
    let low = (Key { shift: 0, bits: 2 }, Arc { low: 1, len: 2 });
    let (one, both) = (of(0, &[whole]), of(0, &[whole, low]));
    assert!(one.holds_all_of(&one) && one.holds_all_of(&both));
    assert!(!both.holds_all_of(&one));
    // The same tests of another register say nothing of this one.
    assert!(!one.holds_all_of(&of(1, &[whole])));
}

#[test]
fn a_path_tests_one_register_of_the_cut_node() {
    let tested = |state: &State, register| {
        let mut state = *state;
        state.compare(register, 5, 32, false);
        state.when(Condition::BelowEqual)
    };
    let one = |when| {
        let When::States(states) = when else {
            panic!("the value may be tested");
        };
        assert_eq!(states.len(), 1);
        states[0]
    };
    let mut start = State::new(Width(32));
    start.copy(1, 0);
    start.constant(2, 3);
    start.forget(3);
    let state = one(tested(&start, 0));
    // A copy has the same value, and a constant is no value to test.
    for register in 0..3 {
        one(tested(&state, register));
    }
    assert!(matches!(tested(&state, 3), When::Unknown));
    // The other one may be the same above the cut node.
    assert!(matches!(tested(&state, 4), When::Above));
    assert!(matches!(tested(&one(tested(&start, 4)), 1), When::Above));
}

#[test]
fn a_test_of_another_register_is_followed_up_to_where_the_two_are_one() {
    let bound = |ops: &[Op]| {
        let mut program = Small::new(ops);
        judged(&mut program).map(|judged| judged.values)
    };
    let below = |compare| [compare, Op::Branch(Condition::Above, OUT)];
    let saved = below(Op::CompareSaved(2));
    // `b` is a copy of `a`, whose test is the tighter one or the only one.
    let copied = |tests: &[&[Op]]| {
        bound(&[&[Op::Save], &tests.concat()[..], &[Op::Site, Op::Stop]].concat())
    };
    assert_eq!(copied(&[&saved]), Some(0b111));
    assert_eq!(copied(&[&below(Op::Compare(5)), &saved]), Some(0b111));
    // It is a constant.
    let counted = [&[Op::Set(1), Op::Save, Op::Load][..], &saved].concat();
    assert_eq!(bound(&[&counted[..], &[Op::Site, Op::Stop]].concat()), None);
    // Nothing says what it is.
    let alone = [&below(Op::Compare(5))[..], &saved, &[Op::Site, Op::Stop]].concat();
    assert_eq!(bound(&alone), None);
}

/// A number below `below`, from a sequence that `seed` fixes.
fn pick(seed: &mut u64, below: u64) -> u64 {
    crate::dataflow::xorshift(seed) % below
}

/// A program with a jump, made of guards and of single instructions.
fn random(seed: &mut u64) -> Small {
    let mut ops = Vec::new();
    let len = 5 + pick(seed, 6) as usize;
    while ops.len() < len {
        match pick(seed, 17) {
            0 => ops.push(Op::Load),
            1 => ops.push(Op::LoadLow),
            2 => ops.push(Op::Save),
            3 => ops.push(Op::Restore),
            4 => ops.push(Op::Set(pick(seed, 4))),
            5..=7 => ops.push(Op::And([1, 3, 3, 7][pick(seed, 4) as usize])),
            8 => ops.push(Op::Shift(1 + pick(seed, 2) as u8)),
            9 => ops.push(Op::Add([1, 2, 14, 15][pick(seed, 4) as usize])),
            10 => ops.push(Op::Store),
            _ => {
                let condition = CONDITIONS[pick(seed, 12) as usize];
                let with = pick(seed, 6);
                ops.push(match pick(seed, 8) {
                    0 => Op::CompareStored(with),
                    1 => Op::CompareSaved(with),
                    _ => Op::Compare(with),
                });
                let leaves = pick(seed, 3) != 0;
                let to = pick(seed, len as u64) as u32;
                ops.push(Op::Branch(condition, if leaves { OUT } else { to }));
            }
        }
    }
    ops.push(Op::Site);
    if pick(seed, 2) == 0 {
        ops.push(Op::Add(pick(seed, 2)));
        ops.push(Op::Jump(pick(seed, len as u64) as u32));
    }
    ops.push(Op::Stop);
    Small::new(&ops)
}

/// What a bound has besides the values of the executions from the entry.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct Judged {
    values: u64,
    wider: bool,
    /// The last value is not one of those executions.
    unseen: bool,
}

/// The bound of `program`, checked against every execution of it.
fn judged(program: &mut Small) -> Option<Judged> {
    let bound = program.bound(LIMITS)?;
    let all = recorded(&bound);
    let entered = program.run(0, Mode::Real);
    assert_eq!(entered & !all, 0, "{entered:#b} {bound:?} {program:?}");
    let last = 1 << WORD.wrap(bound.values.low + bound.values.len - 1);
    let judged = Judged {
        values: all,
        wider: entered != all,
        unseen: entered & last == 0,
    };
    // Each value arrives from some instruction, with every value that arrives
    // from there, or it is all that arrives whatever the branches do. After the
    // last one, a test takes the next.
    let next = 1 << WORD.wrap(bound.values.low + bound.values.len);
    let (mut brought, mut ends) = (entered, false);
    for from in (0..program.ops.len() as u32).rev() {
        if brought == all && ends {
            break;
        }
        let arrived = program.run(from, Mode::Real);
        if arrived & !all != 0 {
            continue;
        }
        brought |= arrived;
        let untested = program.run(from, Mode::Untested);
        if untested.is_power_of_two() {
            brought |= untested & all;
            ends |= untested == last;
        }
        ends |= arrived & last != 0 && untested & next != 0;
    }
    assert_eq!(brought, all, "{bound:?} {program:?}");
    assert!(ends, "{bound:?} {program:?}");
    Some(judged)
}

#[test]
fn a_path_tells_the_values_of_a_register_from_the_ones_it_had() {
    use Condition::{Above, AboveEqual, Below, Equal, NotEqual};
    use Op::{
        Add, And, AndPart, Branch, Compare, Jump, Load, Restore, Save, Set, Shift, Site, Stop,
        Widen,
    };
    let values = |ops: &[Op]| judged(&mut Small::new(ops)).map(|judged| judged.values);
    // Two ways meet with the same registers and flags, and only what they say
    // of the value differs.
    for condition in [Below, AboveEqual] {
        let ways = [
            Compare(4),
            Branch(AboveEqual, OUT),
            Compare(2),
            Branch(condition, 4),
            Save,
            Site,
            Stop,
        ];
        assert_eq!(values(&ways), Some(0b1111), "{condition:?}");
    }
    // The way by 8 needs the two low bits of 1 or 2 to be zero.
    let impossible = [
        Compare(3),
        Branch(AboveEqual, OUT),
        Compare(0),
        Branch(Equal, OUT),
        And(3),
        Save,
        Set(2),
        Branch(NotEqual, 10),
        Add(1),
        Jump(11),
        Restore,
        Site,
        Stop,
    ];
    assert_eq!(values(&impossible), Some(0b110));
    // One field of a value is zero and the selector is another, with some of
    // its bits and one more. The two are not joined.
    let crossed = |tested: &[Op], selector: &[Op]| {
        let mut ops = vec![Save];
        ops.extend_from_slice(tested);
        ops.extend([Compare(0), Branch(NotEqual, OUT), Restore]);
        ops.extend_from_slice(selector);
        ops.extend([Compare(0), Branch(Equal, OUT), Site, Stop]);
        values(&ops)
    };
    let middle = [Shift(1), And(3)];
    assert_eq!(crossed(&middle, &[And(7)]), None);
    assert_eq!(crossed(&middle, &[Shift(2)]), None);
    assert_eq!(crossed(&[Shift(2)], &middle), None);
    // Two constants reach the jump. The search looks for them above a test
    // that says too little, and not when a way tests other bits than the
    // selector's or loads it, even if no constant goes that way.
    let from_constants = |ops: &[Op]| {
        let above = [Branch(Below, 3), Set(1), Jump(4), Set(2)];
        values(&[&above[..], ops].concat())
    };
    assert_eq!(from_constants(&[And(3), Site, Stop]), Some(0b110));
    let other_field = [
        Save,
        Shift(2),
        Branch(NotEqual, OUT),
        Restore,
        And(3),
        Site,
        Stop,
    ];
    assert_eq!(from_constants(&other_field), None);
    let loaded = [Compare(5), Branch(Below, 7), Load, Site, Stop];
    assert_eq!(from_constants(&loaded), None);
    // A test of the lowest bit leaves the even values, which are no range.
    let other_bits = |mask| {
        values(&[
            Save,
            And(mask),
            Branch(Above, OUT),
            Restore,
            And(7),
            Site,
            Stop,
        ])
    };
    assert_eq!(other_bits(1), None);
    // The mask 2 gives no field of low bits.
    assert_eq!(other_bits(2), None);
    // The low bits of -1 to 1 are 3, 0 and 1.
    let after_a_sum = [
        Compare(3),
        Branch(AboveEqual, OUT),
        Add(15),
        Widen,
        Site,
        Stop,
    ];
    assert_eq!(values(&after_a_sum), None);
    // The bits above the masked ones are not known.
    let part = |keeps| {
        values(&[
            AndPart(1),
            keeps,
            Compare(1),
            Branch(Equal, OUT),
            Site,
            Stop,
        ])
    };
    assert_eq!(part(And(7)), None);
    assert_eq!(part(Widen), Some(0b1));
}

#[test]
fn the_bound_of_a_random_program_holds_its_executions() {
    let mut seed = 0x4d_4d4d;
    let (mut bounds, mut wider, mut unseen) = (0, 0, 0);
    for _ in 0..500 {
        if let Some(judged) = judged(&mut random(&mut seed)) {
            bounds += 1;
            wider += u32::from(judged.wider);
            unseen += u32::from(judged.unseen);
        }
    }
    // The sequence is fixed, so these say that the checks were made.
    assert!(
        bounds > 150 && wider > 75 && unseen > 75,
        "{bounds} {wider} {unseen}"
    );
}
