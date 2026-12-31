//! Bound of a table selector over the paths of a small region of the flow.
//!
//! The region grows upwards from the site. Its cut is the set of nodes where
//! a path begins with nothing known. From each cut node, every path to the
//! site is followed with exact symbolic states, so there is no junction and
//! no value is added or lost.
//!
//! A register holds nothing known or a function of `x`, which is what one
//! register held at the cut node. The function is
//! `((x >> shift) & (2^bits - 1)) + add`, modulo `2^W`. Comparisons with
//! constants restrict it to arcs of a circle of `2^W` values, where signed
//! and unsigned orders are both exact. What comes from memory is not known.
//!
//! The branches of a path test one `x`, which is the one of the selector. A
//! second register may hold a copy of it, and a test of one is then a test of
//! both. So what a path brings to the site depends on `x` alone, whatever the
//! other registers and the memory hold.
//!
//! A cut node is enough when every path from it gives few values, and the
//! greatest value of the function that gives them is not among them. That
//! value is there whenever only a mask or a width ends the function, and
//! then a test that the region does not show may end it sooner. So the last
//! value of a bound is always the work of a test of the selector. A cut node
//! that is not enough leaves the cut, and its predecessors join the region.
//!
//! The width of a word is a parameter, so the model of this algorithm runs
//! this same file with 5 and 6 bits, and the recognizer runs it with 32.

#[cfg(test)]
pub(super) mod tests;

pub const REGISTERS: usize = 8;
/// Bit fields of its value that one path may test. One more is refused, so a
/// state has a fixed size.
pub const MAX_FACTS: usize = 8;

/// `len` consecutive values from `low`, modulo the size of the circle. Never
/// empty.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Arc {
    pub low: u64,
    pub len: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Width(pub u32);

impl Width {
    pub fn size(self) -> u64 {
        1 << self.0
    }

    fn wrap(self, value: u64) -> u64 {
        value & (self.size() - 1)
    }

    fn turned(self, arc: Arc, by: u64) -> Arc {
        Arc {
            low: self.wrap(arc.low.wrapping_add(by)),
            len: arc.len,
        }
    }

    /// Appends the values on both arcs, at most two arcs.
    fn meet(self, a: Arc, b: Arc, out: &mut Vec<Arc>) {
        let size = self.size();
        if a.len == size {
            return out.push(b);
        }
        if b.len == size {
            return out.push(a);
        }
        // Seen from `a.low`, `a` is `0..a.len` and `b` is `start..end`.
        let start = self.wrap(b.low.wrapping_sub(a.low));
        let end = start + b.len;
        if start < a.len {
            out.push(Arc {
                low: b.low,
                len: end.min(a.len) - start,
            });
        }
        if end > size {
            out.push(Arc {
                low: a.low,
                len: (end - size).min(a.len),
            });
        }
    }

    /// Whether every value of `narrow` is one of `wide`.
    fn covers(self, wide: Arc, narrow: Arc) -> bool {
        // Seen from `wide.low`, `wide` is `0..wide.len`.
        let start = self.wrap(narrow.low.wrapping_sub(wide.low));
        wide.len == self.size() || start + narrow.len <= wide.len
    }

    fn runs(self, arcs: &[Arc]) -> Runs {
        let mut runs = Runs::default();
        for arc in arcs {
            let end = arc.low + arc.len;
            if end <= self.size() {
                runs.add(arc.low, end - 1);
            } else {
                runs.add(arc.low, self.size() - 1);
                runs.add(0, end - self.size() - 1);
            }
        }
        runs
    }

    /// Values of `to` for the values `arcs` of `from`, which covers it.
    fn image(self, arcs: &[Arc], from: Key, to: Key) -> Vec<Arc> {
        let by = to.shift - from.shift;
        let period = 1u64 << to.bits;
        let mut out = Vec::new();
        for (first, last) in self.runs(arcs).0 {
            let (first, last) = (first >> by, last >> by);
            if last - first + 1 >= period {
                return vec![Arc {
                    low: 0,
                    len: period,
                }];
            }
            let (low, high) = (first & (period - 1), last & (period - 1));
            if low <= high {
                out.push(Arc {
                    low,
                    len: high - low + 1,
                });
            } else {
                out.push(Arc {
                    low,
                    len: period - low,
                });
                out.push(Arc {
                    low: 0,
                    len: high + 1,
                });
            }
        }
        out
    }

    /// Values `v` for which comparing `v` with `with` gives `condition`.
    fn holds(self, condition: Condition, with: u64) -> Option<Arc> {
        let size = self.size();
        let half = size / 2;
        // How many values are below `with` in the signed order.
        let below = self.wrap(with + half);
        let (low, len) = match condition {
            Condition::Equal => (with, 1),
            Condition::NotEqual => (with + 1, size - 1),
            Condition::Below => (0, with),
            Condition::AboveEqual => (with, size - with),
            Condition::BelowEqual => (0, with + 1),
            Condition::Above => (with + 1, size - 1 - with),
            Condition::Less => (half, below),
            Condition::GreaterEqual => (with, size - below),
            Condition::LessEqual => (half, below + 1),
            Condition::Greater => (with + 1, size - 1 - below),
            Condition::Negative => (with + half, half),
            Condition::NotNegative => (with, half),
        };
        (len != 0).then(|| Arc {
            low: self.wrap(low),
            len,
        })
    }
}

/// Values in unsigned order, as runs `(first, last)` that do not touch.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
struct Runs(Vec<(u64, u64)>);

impl Runs {
    fn add(&mut self, first: u64, last: u64) {
        let from = self.0.partition_point(|run| run.1 + 1 < first);
        let to = self.0.partition_point(|run| run.0 <= last + 1);
        if from == to {
            return self.0.insert(from, (first, last));
        }
        self.0[from] = (first.min(self.0[from].0), last.max(self.0[to - 1].1));
        self.0.drain(from + 1..to);
    }

    fn holds(&self, value: u64) -> bool {
        let below = self.0.partition_point(|run| run.0 <= value);
        below > 0 && self.0[below - 1].1 >= value
    }

    fn count(&self) -> u64 {
        self.0.iter().map(|(first, last)| last - first + 1).sum()
    }

    /// The values as one arc, `None` when they have a hole.
    fn one_arc(&self, width: Width) -> Option<Arc> {
        match self.0[..] {
            [(first, last)] => Some(Arc {
                low: first,
                len: last - first + 1,
            }),
            [(0, end), (start, last)] if last == width.size() - 1 => Some(Arc {
                low: start,
                len: last - start + 1 + end + 1,
            }),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Condition {
    Equal,
    NotEqual,
    Below,
    AboveEqual,
    BelowEqual,
    Above,
    Less,
    GreaterEqual,
    LessEqual,
    Greater,
    Negative,
    NotNegative,
}

impl Condition {
    pub fn negated(self) -> Self {
        match self {
            Self::Equal => Self::NotEqual,
            Self::NotEqual => Self::Equal,
            Self::Below => Self::AboveEqual,
            Self::AboveEqual => Self::Below,
            Self::BelowEqual => Self::Above,
            Self::Above => Self::BelowEqual,
            Self::Less => Self::GreaterEqual,
            Self::GreaterEqual => Self::Less,
            Self::LessEqual => Self::Greater,
            Self::Greater => Self::LessEqual,
            Self::Negative => Self::NotNegative,
            Self::NotNegative => Self::Negative,
        }
    }

    /// Whether the condition reads only `ZF` or only `SF`.
    fn on_result(self) -> bool {
        matches!(
            self,
            Self::Equal | Self::NotEqual | Self::Negative | Self::NotNegative
        )
    }
}

/// The bits `shift..shift + bits` of a value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Key {
    shift: u8,
    bits: u8,
}

impl Key {
    fn covers(self, other: Self) -> bool {
        other.shift >= self.shift && other.shift + other.bits <= self.shift + self.bits
    }
}

/// `((x >> shift) & (2^bits - 1)) + add`, where `x` is what `register` held at
/// the cut node. A constant has no bits of `x`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Value {
    register: u8,
    key: Key,
    add: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Content {
    Unknown,
    Full(Value),
    /// Only the low bits are known, as after `and cl, 7`.
    Low(u8, Value),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Flags {
    /// Set before the cut node.
    Above,
    Unknown,
    Compared {
        value: Value,
        with: u64,
        bits: u8,
        /// Only `ZF` and `SF` are the ones of this comparison.
        partial: bool,
    },
}

/// What the branches of a path say of one bit field of the `x` they test.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Fact {
    key: Key,
    arc: Arc,
}

/// The facts of a path, sorted by [`Facts::place`]. They are all of what
/// `register` held at the cut node.
#[derive(Clone, Copy, Debug)]
struct Facts {
    register: u8,
    len: u8,
    all: [Fact; MAX_FACTS],
}

impl Facts {
    fn none() -> Self {
        let filler = Fact {
            key: Key { shift: 0, bits: 0 },
            arc: Arc { low: 0, len: 1 },
        };
        Self {
            register: 0,
            len: 0,
            all: [filler; MAX_FACTS],
        }
    }

    /// The register whose value at the cut node the branches tested.
    fn tested(&self) -> Option<u8> {
        (self.len != 0).then_some(self.register)
    }

    fn all(&self) -> &[Fact] {
        &self.all[..usize::from(self.len)]
    }

    /// The widest field first.
    fn place(key: Key) -> (u8, u8) {
        (u8::MAX - key.bits, key.shift)
    }

    fn position(&self, key: Key) -> Result<usize, usize> {
        self.all()
            .binary_search_by_key(&Self::place(key), |fact| Self::place(fact.key))
    }

    fn arc(&self, key: Key) -> Option<Arc> {
        let at = self.position(key).ok()?;
        Some(self.all[at].arc)
    }

    /// Whether there was room for the field of `fact`, which is of `register`.
    fn set(&mut self, register: u8, fact: Fact) -> bool {
        self.register = register;
        match self.position(fact.key) {
            Ok(at) => self.all[at] = fact,
            Err(_) if usize::from(self.len) == MAX_FACTS => return false,
            Err(at) => {
                self.all.copy_within(at..usize::from(self.len), at + 1);
                self.all[at] = fact;
                self.len += 1;
            }
        }
        true
    }
}

/// What one path left in the registers, exactly.
#[derive(Clone, Copy, Debug)]
pub struct State {
    registers: [Content; REGISTERS],
    flags: Flags,
    facts: Facts,
    width: Width,
}

/// The edges a branch takes from a state.
pub enum When {
    States(Vec<State>),
    /// Nothing below the cut node gives them. The flags were set above it, or
    /// they are of another register than the one that the branches tested.
    Above,
    Unknown,
    /// The state has no room for one more test ([`MAX_FACTS`]).
    Full,
}

impl State {
    /// What a path begins with, where nothing is known.
    pub fn new(width: Width) -> Self {
        let bits = width.0 as u8;
        let held = |register| {
            Content::Full(Value {
                register,
                key: Key { shift: 0, bits },
                add: 0,
            })
        };
        Self {
            registers: std::array::from_fn(|register| held(register as u8)),
            flags: Flags::Above,
            facts: Facts::none(),
            width,
        }
    }

    /// How many bit fields the branches of the path tested.
    pub fn facts(&self) -> usize {
        self.facts.all().len()
    }

    pub fn copy(&mut self, to: u8, from: u8) {
        self.registers[usize::from(to)] = self.registers[usize::from(from)];
    }

    pub fn forget(&mut self, to: u8) {
        self.registers[usize::from(to)] = Content::Unknown;
    }

    pub fn forget_flags(&mut self) {
        self.flags = Flags::Unknown;
    }

    pub fn constant(&mut self, to: u8, value: u64) {
        self.registers[usize::from(to)] = Content::Full(Value {
            register: 0,
            key: Key { shift: 0, bits: 0 },
            add: self.width.wrap(value),
        });
    }

    /// The low `bits` bits of a register.
    fn low(&self, register: u8, bits: u8) -> Option<Value> {
        let full = u32::from(bits) == self.width.0;
        match self.registers[usize::from(register)] {
            Content::Full(value) if full => Some(value),
            Content::Full(value) if value.key.bits == 0 => Some(Value {
                add: value.add & ((1 << bits) - 1),
                ..value
            }),
            Content::Low(known, value) if known == bits => Some(value),
            Content::Low(known, _) if known < bits => None,
            Content::Full(value) | Content::Low(_, value) if value.add == 0 => Some(Value {
                key: Key {
                    bits: value.key.bits.min(bits),
                    ..value.key
                },
                ..value
            }),
            _ => None,
        }
    }

    /// Zero extension of the low `bits` bits of `from`.
    pub fn widen(&mut self, to: u8, from: u8, bits: u8) {
        self.registers[usize::from(to)] =
            self.low(from, bits).map_or(Content::Unknown, Content::Full);
    }

    /// `and` of the low `bits` bits of `to`. The other bits stay.
    pub fn and(&mut self, to: u8, mask: u64, bits: u8) {
        let ones = (mask + 1).trailing_zeros() as u8;
        let masked = self.low(to, bits).and_then(|value| {
            if value.key.bits == 0 {
                return Some(Value {
                    add: value.add & mask,
                    ..value
                });
            }
            if !(mask + 1).is_power_of_two() || value.add != 0 {
                return None;
            }
            let key = Key {
                bits: value.key.bits.min(ones),
                ..value.key
            };
            Some(Value { key, ..value })
        });
        self.registers[usize::from(to)] = match masked {
            None => Content::Unknown,
            Some(value) if u32::from(bits) == self.width.0 => Content::Full(value),
            Some(value) => Content::Low(bits, value),
        };
    }

    pub fn shift_right(&mut self, to: u8, by: u8) {
        let Content::Full(value) = self.registers[usize::from(to)] else {
            return self.forget(to);
        };
        self.registers[usize::from(to)] = if value.key.bits == 0 {
            Content::Full(Value {
                add: value.add >> by,
                ..value
            })
        } else if value.add != 0 {
            Content::Unknown
        } else if value.key.bits <= by {
            return self.constant(to, 0);
        } else {
            Content::Full(Value {
                key: Key {
                    shift: value.key.shift + by,
                    bits: value.key.bits - by,
                },
                ..value
            })
        };
    }

    pub fn add(&mut self, to: u8, by: u64) {
        match &mut self.registers[usize::from(to)] {
            Content::Full(value) => value.add = self.width.wrap(value.add.wrapping_add(by)),
            content => *content = Content::Unknown,
        }
    }

    /// Flags of comparing the low `bits` bits of `register` with a constant.
    /// With `partial`, only `ZF` and `SF` are.
    pub fn compare(&mut self, register: u8, with: u64, bits: u8, partial: bool) {
        self.flags = match self.low(register, bits) {
            Some(value) => Flags::Compared {
                value,
                with: Width(u32::from(bits)).wrap(with),
                bits,
                partial,
            },
            None => Flags::Unknown,
        };
    }

    /// The states of the edge where `condition` holds.
    pub fn when(&self, condition: Condition) -> When {
        let (value, with, bits, partial) = match self.flags {
            Flags::Above => return When::Above,
            Flags::Unknown => return When::Unknown,
            Flags::Compared {
                value,
                with,
                bits,
                partial,
            } => (value, with, bits, partial),
        };
        if partial && !condition.on_result() {
            return When::Unknown;
        }
        let narrow = Width(u32::from(bits));
        let Some(arc) = narrow.holds(condition, with) else {
            return When::States(Vec::new());
        };
        // A narrow value has nothing added, so it is below the narrow size,
        // and an arc that goes around there is two of them here.
        let arcs: Vec<Arc> = if narrow == self.width {
            vec![arc]
        } else {
            narrow
                .runs(&[arc])
                .0
                .into_iter()
                .map(|(first, last)| Arc {
                    low: first,
                    len: last - first + 1,
                })
                .collect()
        };
        self.restricted(value, &arcs)
    }

    /// The states in which `register` holds one of the values `arcs`.
    pub fn within(&self, register: u8, arcs: &[Arc]) -> When {
        match self.registers[usize::from(register)] {
            Content::Full(value) => self.restricted(value, arcs),
            _ => When::Unknown,
        }
    }

    /// Whether the branches tested another register than the one of `value`.
    /// Above the cut node the two may have one value, or one may have a
    /// constant.
    fn tested_another(&self, value: Value) -> bool {
        let another = |register| register != value.register;
        value.key.bits != 0 && self.facts.tested().is_some_and(another)
    }

    /// One state for each piece of `arcs` that `value` can take. A state
    /// that no execution can have is left out. When that is not decided there
    /// are none, so a path that is followed is always possible.
    fn restricted(&self, value: Value, arcs: &[Arc]) -> When {
        if self.tested_another(value) {
            return When::Above;
        }
        let mut states = Vec::new();
        for &arc in arcs {
            let bits = self
                .width
                .turned(arc, self.width.size().wrapping_sub(value.add));
            let before = self.facts.arc(value.key).unwrap_or(Arc {
                low: 0,
                len: 1 << value.key.bits,
            });
            let mut pieces = Vec::new();
            self.width.meet(before, bits, &mut pieces);
            for arc in pieces {
                let mut state = *self;
                // A constant has one value, and the piece that is left says
                // only that the path is possible.
                if value.key.bits != 0 {
                    let key = value.key;
                    if !state.facts.set(value.register, Fact { key, arc }) {
                        return When::Full;
                    }
                    let Some((_, left)) = state.narrowed() else {
                        return When::Unknown;
                    };
                    if left.is_empty() {
                        continue;
                    }
                }
                states.push(state);
            }
        }
        When::States(states)
    }

    /// The narrowest bit field that the branches tested, with every value it
    /// can have. `None` when the fields are not nested.
    fn narrowed(&self) -> Option<(Key, Vec<Arc>)> {
        let mut from = Key {
            shift: 0,
            bits: self.width.0 as u8,
        };
        let mut arcs = vec![Arc {
            low: 0,
            len: self.width.size(),
        }];
        for fact in self.facts.all() {
            if !from.covers(fact.key) {
                return None;
            }
            let mut left = Vec::new();
            for arc in self.width.image(&arcs, from, fact.key) {
                self.width.meet(arc, fact.arc, &mut left);
            }
            arcs = left;
            from = fact.key;
        }
        Some((from, arcs))
    }

    /// Every value of `value`, no more and no less. It is a constant or a
    /// function of what the branches tested. `None` when the facts do not give
    /// it.
    fn values(&self, value: Value) -> Option<Runs> {
        if value.key.bits == 0 {
            return Some(Runs(vec![(value.add, value.add)]));
        }
        let (from, arcs) = self.narrowed()?;
        if !from.covers(value.key) {
            return None;
        }
        let mut out = self.width.image(&arcs, from, value.key);
        for arc in &mut out {
            *arc = self.width.turned(*arc, value.add);
        }
        Some(self.width.runs(&out))
    }

    /// Whether every execution of `other` is one of this state.
    fn holds_all_of(&self, other: &Self) -> bool {
        let mut others = other.facts.all().iter();
        self.registers == other.registers
            && self.flags == other.flags
            && self.facts.tested() == other.facts.tested()
            && self.facts.all().iter().all(|fact| {
                // Both lists have one order, so one pass goes over each.
                let same = others.find(|other| other.key == fact.key);
                same.is_some_and(|other| self.width.covers(fact.arc, other.arc))
            })
    }
}

/// Who enters a node.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Entry {
    /// Only the edges that [`Host::predecessors`] gives.
    Edges,
    /// Something that is no edge may enter too, as at the start of the flow,
    /// and nothing shows with which values. A region may start at the node
    /// and does not go past it.
    Unseen,
}

/// What the instruction of a node leaves on its edges.
pub enum Step {
    /// `(successor, state)`.
    Next(Vec<(u32, State)>),
    /// As [`When::Above`].
    Above,
    Unknown,
    /// A ceiling ended the step.
    Ended(Ceiling),
}

/// What a search may have too many of, or too much. A higher ceiling could give
/// the bound that this one refused.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Ceiling {
    /// [`Limits::nodes`], or as many ways into one node.
    Nodes,
    Steps,
    States,
    Runs,
    Entries,
    /// [`MAX_FACTS`].
    Facts,
    /// What the host pays ([`Host::pay`]).
    Work,
}

/// Work that the search pays before doing it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Work {
    /// One step of a path.
    Step,
    /// The comparison of a new state with as many known ones.
    Compare(usize),
    /// The values of the selector where a path reaches the site, with as many
    /// facts.
    Arrival(usize),
}

/// The flow and the machine, given by the caller.
pub trait Host {
    type Stop;
    /// The search ended without a bound at `ceiling`. The host calls it itself for
    /// what it refuses to pay or to list.
    fn ended(&mut self, ceiling: Ceiling);
    /// Who enters `node`, asked once, when it joins the region. `None` when
    /// the region may not do more.
    fn entry(&mut self, node: u32) -> Result<Option<Entry>, Self::Stop>;
    /// The nodes with an edge to `node`, each once. `None` when they are more
    /// than `most` or the region may not do more.
    fn predecessors(&mut self, node: u32, most: usize) -> Result<Option<Vec<u32>>, Self::Stop>;
    /// Runs one step already paid. The edges on which no path of `region`
    /// goes on may be left out, and more than `room` edges are
    /// [`Ceiling::States`].
    fn step(
        &mut self,
        node: u32,
        state: &State,
        region: &Region<'_>,
        room: usize,
    ) -> Result<Step, Self::Stop>;
    /// Pays `work`. False when the region may not do more.
    fn pay(&mut self, work: Work) -> Result<bool, Self::Stop>;
}

/// Ceilings of the search for one site. Reaching one refuses the bound, and the
/// host is told which ([`Host::ended`]).
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub nodes: usize,
    /// Steps of every look at every region of the site.
    pub steps: usize,
    /// States kept for one region.
    pub states: usize,
    /// Runs of values at the site with a hole between them.
    pub runs: usize,
    pub entries: u64,
}

/// A proven bound. Every value of the arc reaches the site by some path of
/// the region, and no other value does.
#[derive(Clone, Debug)]
pub struct Bound {
    pub values: Arc,
    /// Sorted.
    pub nodes: Vec<u32>,
    /// Those of the nodes where any value of the register gives these ones,
    /// sorted.
    pub cut: Vec<u32>,
    /// Steps of every look at every region of the site.
    pub steps: usize,
    /// Most states kept for one region.
    pub states: usize,
}

enum Look {
    Enough,
    /// The predecessors of the cut node are needed.
    More,
    /// They are needed because a path gives more values than a table may have.
    TooMany,
    /// By the ceiling, when there is one.
    Refuse(Option<Ceiling>),
}

/// What a search may still use.
struct Left {
    steps: usize,
    states: usize,
}

/// The values of `selector` at `site`, or `None`.
pub fn bound<H: Host>(
    host: &mut H,
    site: u32,
    selector: u8,
    width: Width,
    limits: Limits,
) -> Result<Option<Bound>, H::Stop> {
    let mut too_many = false;
    let bound = search(host, site, selector, width, limits, &mut too_many)?;
    if bound.is_none() && too_many {
        host.ended(Ceiling::Entries);
    }
    Ok(bound)
}

/// [`bound`]. `too_many` is set when some path gives more values than a table
/// may have.
fn search<H: Host>(
    host: &mut H,
    site: u32,
    selector: u8,
    width: Width,
    limits: Limits,
    too_many: &mut bool,
) -> Result<Option<Bound>, H::Stop> {
    let Some(entry) = host.entry(site)? else {
        return Ok(None);
    };
    let mut nodes = vec![(site, entry)];
    let mut cut = vec![site];
    let mut left = Left {
        steps: limits.steps,
        states: limits.states,
    };
    let mut most = 0;
    let mut seen = Vec::with_capacity(limits.states);
    loop {
        left.states = limits.states;
        let mut open = Vec::new();
        let mut found = Runs::default();
        let region = Region {
            nodes: &nodes,
            cut: &cut,
            site,
            selector,
            width,
            limits,
        };
        for &start in &cut {
            match region.look(host, start, &mut left, &mut seen, &mut found)? {
                Look::Enough => {}
                Look::More => open.push(start),
                Look::TooMany => {
                    *too_many = true;
                    open.push(start);
                }
                Look::Refuse(ceiling) => {
                    if let Some(ceiling) = ceiling {
                        host.ended(ceiling);
                    }
                    return Ok(None);
                }
            }
        }
        most = most.max(limits.states - left.states);
        if open.is_empty() {
            let Some(values) = found.one_arc(width) else {
                return Ok(None);
            };
            if values.len > limits.entries {
                *too_many = true;
                return Ok(None);
            }
            return Ok(Some(Bound {
                values,
                nodes: nodes.iter().map(|&(node, _)| node).collect(),
                cut,
                steps: limits.steps - left.steps,
                states: most,
            }));
        }
        for node in open {
            if entry_of(&nodes, node) != Some(Entry::Edges) {
                return Ok(None);
            }
            let Some(before) = host.predecessors(node, limits.nodes)? else {
                return Ok(None);
            };
            if before.is_empty() {
                return Ok(None);
            }
            cut.retain(|&other| other != node);
            for from in before {
                let Err(at) = nodes.binary_search_by_key(&from, |&(node, _)| node) else {
                    continue;
                };
                if nodes.len() == limits.nodes {
                    host.ended(Ceiling::Nodes);
                    return Ok(None);
                }
                let Some(entry) = host.entry(from)? else {
                    return Ok(None);
                };
                nodes.insert(at, (from, entry));
                let at = cut.partition_point(|&other| other < from);
                cut.insert(at, from);
            }
        }
    }
}

fn entry_of(nodes: &[(u32, Entry)], node: u32) -> Option<Entry> {
    let at = nodes.binary_search_by_key(&node, |&(node, _)| node).ok()?;
    Some(nodes[at].1)
}

/// Bytes that a search holds for each state that it may keep.
pub const STATE_BYTES: usize = size_of::<Seen>() + size_of::<usize>();

/// A state that a path left on entry to a node.
struct Seen {
    node: u32,
    state: State,
    /// The state seen before it on the same node.
    before: Option<usize>,
}

/// The nodes that the paths of one look may use.
pub struct Region<'a> {
    /// Sorted.
    nodes: &'a [(u32, Entry)],
    /// Sorted.
    cut: &'a [u32],
    site: u32,
    selector: u8,
    width: Width,
    limits: Limits,
}

impl Region<'_> {
    /// The nodes where a path goes on, sorted. At a cut node another path
    /// starts, with nothing known.
    pub fn inner(&self) -> impl Iterator<Item = u32> + '_ {
        self.nodes
            .iter()
            .map(|&(node, _)| node)
            .filter(|node| self.cut.binary_search(node).is_err())
    }

    pub fn goes_on(&self, node: u32) -> bool {
        entry_of(self.nodes, node).is_some() && self.cut.binary_search(&node).is_err()
    }

    /// Follows every path from the cut node `start` that stays in the region
    /// and passes by no cut node, and adds to `found` the values that the
    /// selector has where they reach the site.
    fn look<H: Host>(
        &self,
        host: &mut H,
        start: u32,
        left: &mut Left,
        seen: &mut Vec<Seen>,
        found: &mut Runs,
    ) -> Result<Look, H::Stop> {
        if left.states == 0 {
            return Ok(Look::Refuse(Some(Ceiling::States)));
        }
        left.states -= 1;
        seen.clear();
        seen.push(Seen {
            node: start,
            state: State::new(self.width),
            before: None,
        });
        // The last state seen on each node of the region, and how many.
        let mut known: Vec<(Option<usize>, usize)> = vec![(None, 0); self.nodes.len()];
        let mut stack = vec![0];
        while let Some(at) = stack.pop() {
            let node = seen[at].node;
            if node == self.site {
                if !host.pay(Work::Arrival(seen[at].state.facts()))? {
                    return Ok(Look::Refuse(None));
                }
                match self.arrive(&seen[at].state, found) {
                    Look::Enough => {}
                    other => return Ok(other),
                }
            }
            if left.steps == 0 {
                return Ok(Look::Refuse(Some(Ceiling::Steps)));
            }
            if !host.pay(Work::Step)? {
                return Ok(Look::Refuse(None));
            }
            left.steps -= 1;
            let next = match host.step(node, &seen[at].state, self, left.states)? {
                Step::Next(next) => next,
                Step::Above => return Ok(Look::More),
                Step::Unknown => return Ok(Look::Refuse(None)),
                Step::Ended(ceiling) => return Ok(Look::Refuse(Some(ceiling))),
            };
            for (to, state) in next {
                if !self.goes_on(to) {
                    continue;
                }
                let position = self.nodes.partition_point(|&(node, _)| node < to);
                let (last, count) = known[position];
                if !host.pay(Work::Compare(count))? {
                    return Ok(Look::Refuse(None));
                }
                let mut other = last;
                while let Some(at) = other
                    && !seen[at].state.holds_all_of(&state)
                {
                    other = seen[at].before;
                }
                if other.is_some() {
                    continue;
                }
                if left.states == 0 {
                    return Ok(Look::Refuse(Some(Ceiling::States)));
                }
                left.states -= 1;
                known[position] = (Some(seen.len()), count + 1);
                stack.push(seen.len());
                seen.push(Seen {
                    node: to,
                    state,
                    before: last,
                });
            }
        }
        Ok(Look::Enough)
    }

    /// Adds to `found` the values that the selector has in `state`, which a
    /// path left at the site.
    fn arrive(&self, state: &State, found: &mut Runs) -> Look {
        let Content::Full(value) = state.registers[usize::from(self.selector)] else {
            return Look::Refuse(None);
        };
        if state.tested_another(value) {
            return Look::More;
        }
        let Some(runs) = state.values(value) else {
            return Look::Refuse(None);
        };
        if self.reaches_top(value, &runs) {
            return Look::More;
        }
        let count = runs.count();
        if count > self.limits.entries {
            // The addresses of four bytes of more entries than this do not fit
            // in a word, so no table has them.
            return if count <= self.width.size() / 4 {
                Look::TooMany
            } else {
                Look::More
            };
        }
        for (first, last) in runs.0 {
            found.add(first, last);
        }
        if found.0.len() > self.limits.runs {
            return Look::Refuse(Some(Ceiling::Runs));
        }
        Look::Enough
    }

    /// Whether the greatest value of a function narrower than the word is
    /// among `runs`. A function of the whole word goes around the circle and
    /// has no end, so few values of it always come from a test.
    fn reaches_top(&self, value: Value, runs: &Runs) -> bool {
        let bits = value.key.bits;
        bits != 0
            && u32::from(bits) < self.width.0
            && runs.holds(self.width.wrap((1 << bits) - 1 + value.add))
    }
}
