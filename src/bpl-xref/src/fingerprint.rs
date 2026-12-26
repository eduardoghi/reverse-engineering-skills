//! Fingerprints of functions, version 2, for the `fingerprint` command.
//!
//! The digest is the SHA-256 of the line `bpl-xref fingerprint v2` and the
//! canonical lines of the instructions of the exact `FlowOptions::LOCATE`
//! flow of the function, plus the stubs of its exception frames, in address
//! order. A canonical line is the Capstone text with each value inside the
//! image replaced by the rules of the Python command. The domain line keeps
//! the hashed text of version 2 apart from that of the Python digest
//! (version 1) over the same lines. A flow that is not exact under
//! [`claim::flow_doubt`], or work that a quota refused, gives
//! [`Fingerprint::Partial`], never a digest. An address that only data names,
//! such as a resourcestring record or a VMT, and that no sign says is a
//! function gives [`Fingerprint::Data`]. The crate README describes the
//! contract and the differences from the Python command.
//!
//! With a depth, the value of a function depends on its depth `d` and on the
//! ancestors of the chain that lie in `R(f, d)`, the functions reachable from
//! it in at most `d` unnamed calls, at their positions in the chain, since a
//! call back into the chain is `function recursion K`. Results are kept under
//! the key `(f, d, chain ∩ R(f, d))`. Every query of one [`Fingerprinter`]
//! starts at the same depth `N`, so the chain of a function at depth `d` has
//! `N - d` ancestors and the key determines the value.

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::hash::Hash;
use std::io;

use crate::analysis::{Analysis, AnalysisError, FlowRefusal, FlowTables};
use crate::cfg::{
    CallKind, CallRef, CfgBudget, CfgError, CfgResource, DataRange, Flow, FlowFailure, FlowStatus,
    PartialReason, RedecodeKind, Visit, search_work,
};
use crate::claim::{FlowDoubt, Weakness};
use crate::code_index::CodeIndex;
use crate::hash_bytes::{charge_growth, table_bytes};
use crate::sha256::Sha256;
use crate::sorting::sort_by_key;
use crate::strings::{self, LiteralSpan, safe_budgeted};
use crate::symbols::{ExportKind, ImportTarget};
use crate::x86::{Instruction, Mnemonic, OperandKind};
use crate::{Budget, Error, FileTables, PeView, Rva, Va};

/// Version of the digest, printed before it.
pub const VERSION: &str = "v2";
/// First line of the hashed text.
pub const DOMAIN: &str = "bpl-xref fingerprint v2";

const PROLOGUE: &[u8] = &[0x55, 0x8b, 0xec];
/// Rendering one instruction and scanning its operands.
const LINE_WORK: u64 = 16;
/// Reading one call of a flow or one stub for the unnamed callees.
const CALL_WORK: u64 = 1;
/// Hashing, per this many bytes of text.
const HASH_BYTES_PER_WORK: u64 = 16;
/// Bytes of the table that `bytes HEX` shows.
const TABLE_BYTES: usize = 64;

/// Why a function has no digest.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Cause {
    /// The flow of the function is weak under the rule of every claim.
    Flow(Weakness),
    /// A quota shared with the session or the parent budget refused work.
    Budget(CfgResource),
    /// A limit of the parent budget other than work and memory, such as the
    /// length of one read, refused the analysis.
    Limit(&'static str),
}

impl fmt::Display for Cause {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Cause::Budget(resource) => write!(f, "not analyzed (work budget {resource:?})"),
            Cause::Limit(what) => write!(f, "not analyzed (limit {what})"),
            Cause::Flow(Weakness::Greedy) => f.write_str("greedy overlap resolution"),
            Cause::Flow(Weakness::OpenPath { edge: Some(edge) }) => {
                write!(f, "open path ({edge:?})")
            }
            Cause::Flow(Weakness::OpenPath { edge: None }) => f.write_str("open path"),
            Cause::Flow(Weakness::Unreliable { .. }) => {
                f.write_str("unreliable flow (a reference inside an instruction or overlapping)")
            }
            Cause::Flow(Weakness::Partial { status }) => match status {
                FlowStatus::Failed(FlowFailure::InvalidStart) => {
                    f.write_str("no instruction decodes at the start")
                }
                FlowStatus::Failed(failure) => write!(f, "flow failed ({failure:?})"),
                FlowStatus::Partial(PartialReason::Resource(resource)) => {
                    write!(f, "flow quota {resource:?}")
                }
                FlowStatus::Partial(PartialReason::InvalidInstruction) => {
                    f.write_str("invalid instruction")
                }
                FlowStatus::Partial(PartialReason::StructuralConflict) => {
                    f.write_str("structural conflict")
                }
                FlowStatus::Partial(PartialReason::UnresolvedTarget) => {
                    f.write_str("unresolved target")
                }
                FlowStatus::Partial(PartialReason::CacheThrash) => f.write_str("cache thrash"),
                FlowStatus::Complete => f.write_str("incomplete flow"),
            },
        }
    }
}

/// A function without a digest. `callee` is the function reached through
/// unnamed calls whose flow or work stopped the digest, `None` when it is
/// the function itself.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Partial {
    pub callee: Option<Va>,
    pub cause: Cause,
}

impl Partial {
    /// Whether a quota or a limit left the function without a digest, and
    /// not its code.
    pub fn limited(&self) -> bool {
        match self.cause {
            Cause::Flow(weakness) => weakness.limit().is_some(),
            Cause::Budget(_) | Cause::Limit(_) => true,
        }
    }
}

impl fmt::Display for Partial {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("partial: ")?;
        if let Some(callee) = self.callee {
            write!(f, "callee 0x{:08x} ", callee.0)?;
        }
        self.cause.fmt(f)
    }
}

/// Fingerprint of one queried address.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Fingerprint {
    /// Version 2 digest of an exact flow.
    Digest([u8; 32]),
    /// Not an export, not a start of the export table and no `push ebp;
    /// mov ebp, esp` at the address, the Python rule for a queried start.
    NotAStart,
    /// Every export at the address names data, no prologue is there and the
    /// index of code has no start there, so its bytes are not hashed.
    Data,
    Partial(Partial),
}

type Outcome = Result<[u8; 32], Partial>;
/// Receives each canonical line with the address of its instruction.
type LineVisitor<'v> = &'v mut dyn FnMut(Va, &str);

/// The canonical lines of the queried function, kept with a charge until
/// its result is decided.
#[derive(Default)]
struct Lines {
    text: String,
    /// The address of the instruction of each line and the end of the line
    /// in `text`.
    ends: Vec<(Va, usize)>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Token {
    Recursion(u32),
    Digest([u8; 32]),
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct Key {
    start: Va,
    depth: u32,
    /// Ancestors in `R(start, depth)`, with their positions in the chain.
    ancestors: Vec<(u32, Va)>,
}

/// What the first pass over a function at a depth above 0 learns, whatever
/// the chain.
#[derive(Clone, Debug)]
struct Summary {
    cause: Option<Cause>,
    /// Unnamed callees, each once, in the address order of their first call.
    callees: Vec<Va>,
}

/// Buffers reused by every pass, grown only with a charge.
#[derive(Default)]
struct Scratch {
    instructions: Vec<Instruction>,
    stubs: Vec<Instruction>,
    handlers: Vec<u32>,
    rendered: String,
    line: String,
    literal: String,
}

/// What the hashing pass does with the canonical lines.
struct Sink<'m, 'v> {
    /// The depth of the function is above 0, so unnamed calls and byte
    /// tables are replaced.
    substitute: bool,
    /// Tokens of the unnamed callees, by address.
    tokens: &'m [(Va, Token)],
    hasher: Sha256,
    /// Where the lines go when the queried function asked for them.
    lines: Option<&'v mut Lines>,
}

/// One frame of the evaluation at depth above 0. Its callees are those of
/// the summary of `key.start`.
struct Frame {
    key: Key,
    next: usize,
    tokens: Vec<(Va, Token)>,
}

/// One frame on the stack and its start in the chain. Each open frame
/// charges twice as much, which bounds the capacity of the two vectors,
/// since doubling never takes it above twice their longest length.
const FRAME_BYTES: u64 = (size_of::<Frame>() + size_of::<Va>()) as u64;

enum Opened {
    Done(Outcome),
    Frame(Frame),
}

/// Fingerprints of the functions of one image at one depth, with the memo of
/// every function it reached.
pub struct Fingerprinter<'a> {
    depth: u32,
    exports: Option<Vec<(Rva, usize, &'a [u8])>>,
    summaries: HashMap<Va, Summary>,
    reach: HashMap<(Va, u32), Vec<Va>>,
    memo: HashMap<Key, Outcome>,
    scratch: Scratch,
}

impl<'a> Fingerprinter<'a> {
    pub fn new(depth: u32) -> Self {
        Self {
            depth,
            exports: None,
            summaries: HashMap::new(),
            reach: HashMap::new(),
            memo: HashMap::new(),
            scratch: Scratch::default(),
        }
    }

    pub fn depth(&self) -> u32 {
        self.depth
    }

    /// Fingerprint of the function at `va`, which must be an export, a
    /// start of the export table or a `push ebp; mov ebp, esp`.
    pub fn fingerprint(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        va: Va,
    ) -> Result<Fingerprint, AnalysisError> {
        Ok(self.query(analysis, va, None)?.0)
    }

    /// Like [`Fingerprinter::fingerprint`], and gives `visit` every
    /// canonical line of the function that was hashed, after the version
    /// line, with the address of its instruction. The lines are given only
    /// with a digest, once it is complete, so a partial result or an error
    /// gives none.
    pub fn lines(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        va: Va,
        mut visit: impl FnMut(Va, &str),
    ) -> Result<Fingerprint, AnalysisError> {
        Ok(self.query(analysis, va, Some(&mut visit))?.0)
    }

    /// Name of the export at `va`, the label of the output line. The search
    /// is charged to the parent budget, whose refusal is the error.
    pub fn label(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        va: Va,
    ) -> Result<Option<&'a [u8]>, AnalysisError> {
        self.ensure_exports(analysis)?;
        self.search_name(analysis, va).map_err(AnalysisError::Index)
    }

    /// [`Fingerprinter::label`] once the names are read.
    fn search_name(
        &self,
        analysis: &mut Analysis<'a, '_>,
        va: Va,
    ) -> Result<Option<&'a [u8]>, Error> {
        let exports = self.exports.as_deref().unwrap_or_default();
        analysis.budget().work(search_work(exports.len()))?;
        let rva = analysis.image().va_to_rva(va);
        Ok(rva.and_then(|rva| export_at(exports, rva)))
    }

    /// The fingerprint of `va` and, when its name was searched, that name.
    fn query(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        va: Va,
        visit: Option<LineVisitor<'_>>,
    ) -> Result<(Fingerprint, Option<&'a [u8]>), AnalysisError> {
        let refused = |cause| {
            Fingerprint::Partial(Partial {
                callee: None,
                cause,
            })
        };
        self.ensure_exports(analysis)?;
        let label = match self.search_name(analysis, va) {
            Ok(label) => label,
            Err(error) => return Ok((refused(budget_cause(&error)?), None)),
        };
        let cost = prologue_work(analysis.image());
        if let Err(error) = analysis.budget().work(cost) {
            return Ok((refused(budget_cause(&error)?), label));
        }
        // A prologue is a sign of a function wherever it stands, also where
        // the scan of the index takes no start from it, so the bytes answer
        // whatever names the address.
        if !prologue(analysis.image(), va) {
            if label.is_none() {
                return Ok((Fingerprint::NotAStart, None));
            }
            match exported_as_data(analysis, va)? {
                Ok(false) => {}
                Ok(true) => return Ok((Fingerprint::Data, label)),
                Err(cause) => return Ok((refused(cause), label)),
            }
        }
        let mut lines = visit.is_some().then(Lines::default);
        let result = match self.evaluate(analysis, va, lines.as_mut())? {
            Ok(digest) => {
                if let (Some(visit), Some(lines)) = (visit, &lines) {
                    let mut from = 0;
                    for &(at, end) in &lines.ends {
                        visit(at, &lines.text[from..end]);
                        from = end;
                    }
                }
                Fingerprint::Digest(digest)
            }
            Err(partial) => Fingerprint::Partial(partial),
        };
        Ok((result, label))
    }

    fn ensure_exports(&mut self, analysis: &mut Analysis<'a, '_>) -> Result<(), AnalysisError> {
        if self.exports.is_none() {
            let built = analysis.with_tables(|tables, budget| {
                strings::export_names_by_rva(tables.exports, budget)
            })??;
            self.exports = Some(built);
        }
        Ok(())
    }

    /// The fingerprint of `root` at the depth of the fingerprinter, with an
    /// explicit stack, so a long chain of calls does not grow the native
    /// stack.
    fn evaluate(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        root: Va,
        mut lines: Option<&mut Lines>,
    ) -> Result<Outcome, AnalysisError> {
        self.ensure_exports(analysis)?;
        let forced = lines.is_some();
        if self.depth == 0 {
            let key = Key {
                start: root,
                depth: 0,
                ancestors: Vec::new(),
            };
            if !forced && let Some(&outcome) = self.memo.get(&key) {
                return Ok(outcome);
            }
            let outcome = self.final_pass(analysis, &key, &[], lines)?;
            self.remember(analysis, key, outcome)?;
            return Ok(outcome);
        }
        let mut chain: Vec<Va> = Vec::new();
        let mut stack: Vec<Frame> = Vec::new();
        match self.open(analysis, root, self.depth, &chain, forced)? {
            Opened::Done(outcome) => return Ok(outcome),
            Opened::Frame(frame) => {
                chain.push(root);
                stack.push(frame);
            }
        }
        let mut delivered: Option<(Va, Outcome)> = None;
        loop {
            let top = stack.last_mut().expect("a frame is open");
            let mut failed = None;
            if let Some((callee, outcome)) = delivered.take() {
                match outcome {
                    Ok(digest) => top.tokens.push((callee, Token::Digest(digest))),
                    Err(partial) => {
                        failed = Some(Partial {
                            callee: Some(partial.callee.unwrap_or(callee)),
                            cause: partial.cause,
                        });
                    }
                }
            }
            let callees = &self.summaries[&top.key.start].callees;
            if failed.is_none() && top.next < callees.len() {
                let callee = callees[top.next];
                top.next += 1;
                // The scan of the chain for a recursion.
                match analysis.budget().work(chain.len() as u64 + 1) {
                    Ok(()) => {
                        if let Some(position) = chain.iter().position(|&start| start == callee) {
                            top.tokens.push((callee, Token::Recursion(position as u32)));
                            continue;
                        }
                        let depth = top.key.depth - 1;
                        match self.open(analysis, callee, depth, &chain, false)? {
                            Opened::Done(outcome) => delivered = Some((callee, outcome)),
                            Opened::Frame(frame) => {
                                chain.push(callee);
                                stack.push(frame);
                            }
                        }
                        continue;
                    }
                    Err(error) => {
                        failed = Some(Partial {
                            callee: None,
                            cause: budget_cause(&error)?,
                        });
                    }
                }
            }
            let mut frame = stack.pop().expect("a frame is open");
            let start = chain.pop().expect("a frame is in the chain");
            if failed.is_none() {
                let budget = analysis.budget();
                let sorted = budget
                    .sort(frame.tokens.len())
                    .and_then(|()| sort_by_key(&mut frame.tokens, budget, |token| token.0));
                if let Err(error) = sorted {
                    failed = Some(Partial {
                        callee: None,
                        cause: budget_cause(&error)?,
                    });
                }
            }
            let outcome = match failed {
                Some(partial) => Err(partial),
                None => {
                    let lines = if stack.is_empty() { lines.take() } else { None };
                    self.final_pass(analysis, &frame.key, &frame.tokens, lines)?
                }
            };
            self.remember(analysis, frame.key, outcome)?;
            if stack.is_empty() {
                return Ok(outcome);
            }
            delivered = Some((start, outcome));
        }
    }

    /// Answers `start` at `depth` under `chain` from the memo or from its
    /// summary, or opens a frame that resolves its callees first.
    fn open(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        start: Va,
        depth: u32,
        chain: &[Va],
        forced: bool,
    ) -> Result<Opened, AnalysisError> {
        let refused = |cause| {
            Ok(Opened::Done(Err(Partial {
                callee: None,
                cause,
            })))
        };
        if depth == 0 {
            let key = Key {
                start,
                depth,
                ancestors: Vec::new(),
            };
            if let Some(&outcome) = self.memo.get(&key) {
                return Ok(Opened::Done(outcome));
            }
            let outcome = self.final_pass(analysis, &key, &[], None)?;
            self.remember(analysis, key, outcome)?;
            return Ok(Opened::Done(outcome));
        }
        if let Err(cause) = self.summary(analysis, start)? {
            return refused(cause);
        }
        let mut ancestors = Vec::new();
        if !chain.is_empty() {
            if let Err(cause) = self.reach(analysis, start, depth)? {
                return refused(cause);
            }
            let reach = &self.reach[&(start, depth)];
            // One search of the reach set per ancestor, and the vector.
            let charged = analysis
                .budget()
                .work((chain.len() as u64).saturating_mul(search_work(reach.len())))
                .and_then(|()| analysis.budget().allocate(&mut ancestors, chain.len()));
            if let Err(error) = charged {
                return refused(budget_cause(&error)?);
            }
            ancestors.extend(
                chain
                    .iter()
                    .enumerate()
                    .filter(|(_, ancestor)| reach.binary_search(ancestor).is_ok())
                    .map(|(position, &ancestor)| (position as u32, ancestor)),
            );
        }
        let key = Key {
            start,
            depth,
            ancestors,
        };
        if !forced && let Some(&outcome) = self.memo.get(&key) {
            return Ok(Opened::Done(outcome));
        }
        let mut tokens = Vec::new();
        let callees = self.summaries[&start].callees.len();
        let charged = analysis
            .budget()
            .reserve(2 * FRAME_BYTES)
            .and_then(|()| analysis.budget().allocate(&mut tokens, callees));
        if let Err(error) = charged {
            return refused(budget_cause(&error)?);
        }
        Ok(Opened::Frame(Frame {
            key,
            next: 0,
            tokens,
        }))
    }

    fn remember(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        key: Key,
        outcome: Outcome,
    ) -> Result<(), AnalysisError> {
        // Without memory for the entry the result is still right, only not
        // kept. The ancestors were charged with the key.
        if let Err(error) = keep(&mut self.memo, key, outcome, analysis.budget()) {
            budget_cause(&error)?;
        }
        Ok(())
    }

    /// Builds the summary of `start`, its unnamed callees, or tells why its
    /// flow gives none. The callees stay in `summaries`.
    fn summary(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        start: Va,
    ) -> Result<Result<(), Cause>, AnalysisError> {
        if let Some(summary) = self.summaries.get(&start) {
            return Ok(summary.cause.map_or(Ok(()), Err));
        }
        let mut callees = Vec::new();
        let exports = self.exports.as_deref().unwrap_or_default();
        let scratch = &mut self.scratch;
        let cause = analysis.with_exact_flow(start, |tables, verdict, cfg| match verdict {
            Ok(flow) => collect(tables, exports, flow, cfg, scratch, start, &mut callees),
            Err(refusal) => refusal_cause(refusal).map(Some),
        })??;
        let cause = match cause {
            Some(cause) => Some(cause),
            None => match keep_first(&mut callees, analysis.budget()) {
                Ok(()) => None,
                Err(error) => Some(budget_cause(&error)?),
            },
        };
        let summary = Summary {
            cause,
            callees: if cause.is_some() { Vec::new() } else { callees },
        };
        if let Err(error) = keep(&mut self.summaries, start, summary, analysis.budget()) {
            return Ok(Err(budget_cause(&error)?));
        }
        Ok(cause.map_or(Ok(()), Err))
    }

    /// Builds `R(start, depth)`, the functions reachable from `start` in at
    /// most `depth` unnamed calls, sorted and kept in `reach`. A function
    /// without an exact flow adds no callees, since no expansion examines
    /// its calls.
    fn reach(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        start: Va,
        depth: u32,
    ) -> Result<Result<(), Cause>, AnalysisError> {
        if self.reach.contains_key(&(start, depth)) {
            return Ok(Ok(()));
        }
        let mut reached = Reached::default();
        let mut level = Vec::new();
        if let Err(error) = analysis.budget().push(&mut level, start) {
            return Ok(Err(budget_cause(&error)?));
        }
        for _ in 0..depth {
            let mut next = Vec::new();
            for &function in &level {
                match self.summary(analysis, function)? {
                    Ok(()) => {}
                    Err(cause @ (Cause::Budget(_) | Cause::Limit(_))) => return Ok(Err(cause)),
                    Err(Cause::Flow(_)) => continue,
                }
                let callees = &self.summaries[&function].callees;
                if let Err(error) = analysis.budget().work(1 + callees.len() as u64) {
                    return Ok(Err(budget_cause(&error)?));
                }
                for &callee in callees {
                    if let Err(error) = reached.add(callee, &mut next, analysis.budget()) {
                        return Ok(Err(budget_cause(&error)?));
                    }
                }
            }
            if next.is_empty() {
                break;
            }
            level = next;
        }
        let mut found = reached.found;
        let budget = analysis.budget();
        let charged = budget.sort(found.len()).and_then(|()| {
            sort_by_key(&mut found, budget, |&item| item)?;
            keep(&mut self.reach, (start, depth), found, budget)
        });
        Ok(match charged {
            Ok(()) => Ok(()),
            Err(error) => Err(budget_cause(&error)?),
        })
    }

    /// The hashing pass of `key`, with the tokens of its callees.
    fn final_pass(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        key: &Key,
        tokens: &[(Va, Token)],
        lines: Option<&mut Lines>,
    ) -> Result<Outcome, AnalysisError> {
        let mut hasher = Sha256::new();
        hasher.update(DOMAIN.as_bytes());
        let sink = Sink {
            substitute: key.depth > 0,
            tokens,
            hasher,
            lines,
        };
        let (cause, hasher) = self.pass(analysis, key.start, sink)?;
        Ok(match cause {
            Some(cause) => Err(Partial {
                callee: None,
                cause,
            }),
            None => Ok(hasher.finish()),
        })
    }

    /// The hashing pass over the instructions of the function at `start`.
    fn pass(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        start: Va,
        mut sink: Sink<'_, '_>,
    ) -> Result<(Option<Cause>, Sha256), AnalysisError> {
        let exports = self.exports.as_deref().unwrap_or_default();
        let scratch = &mut self.scratch;
        let cause = analysis.with_exact_flow(start, |tables, verdict, cfg| match verdict {
            Ok(flow) => walk(tables, exports, flow, cfg, scratch, start, &mut sink),
            Err(refusal) => refusal_cause(refusal).map(Some),
        })??;
        Ok((cause, sink.hasher))
    }
}

/// Keeps `value` for `key`, whose table is charged before it grows.
fn keep<K: Eq + Hash, V>(
    map: &mut HashMap<K, V>,
    key: K,
    value: V,
    budget: &mut Budget,
) -> Result<(), Error> {
    if let Some(kept) = map.get_mut(&key) {
        *kept = value;
        return Ok(());
    }
    charge_growth::<(K, V)>(budget, map.len(), map.capacity())?;
    map.insert(key, value);
    Ok(())
}

/// Leaves each callee once, where its first call is.
fn keep_first(callees: &mut Vec<Va>, budget: &mut Budget) -> Result<(), Error> {
    budget.work(callees.len() as u64)?;
    budget.reserve(table_bytes::<Va>(callees.len()))?;
    let mut seen = HashSet::with_capacity(callees.len());
    callees.retain(|&callee| seen.insert(callee));
    Ok(())
}

/// The functions that a walk of the calls reached.
#[derive(Default)]
struct Reached {
    seen: HashSet<Va>,
    found: Vec<Va>,
}

impl Reached {
    /// Takes `callee` into the result and into `next` the first time.
    fn add(&mut self, callee: Va, next: &mut Vec<Va>, budget: &mut Budget) -> Result<(), Error> {
        if self.seen.contains(&callee) {
            return Ok(());
        }
        charge_growth::<Va>(budget, self.seen.len(), self.seen.capacity())?;
        self.seen.insert(callee);
        budget.push(&mut self.found, callee)?;
        budget.push(next, callee)
    }
}

/// Whether the exported address `va` is data, or why that was not decided.
fn exported_as_data(
    analysis: &mut Analysis<'_, '_>,
    va: Va,
) -> Result<Result<bool, Cause>, AnalysisError> {
    match analysis.with_tables(|tables, budget| only_data(tables.index, va, budget))? {
        Ok(data) => Ok(Ok(data)),
        Err(error) => budget_cause(&error).map(Err),
    }
}

/// Whether every export at `va` names data and the index of code has no start
/// there. A code export, a published method, a virtual slot and a call to an
/// address that the scan accepts as a start each give one, the evidence that
/// keeps an address from being known data for
/// [`Locator`](crate::locate::Locator). The caller has asked for a prologue.
fn only_data(index: &CodeIndex<'_>, va: Va, budget: &mut Budget) -> Result<bool, Error> {
    let exports = index.exports();
    budget.work(search_work(exports.len()))?;
    let mut rest = exports[exports.partition_point(|export| export.va < va)..].iter();
    let mut data = false;
    loop {
        budget.work(1)?;
        match rest.next() {
            Some(export) if export.va != va => break,
            Some(export) if export.kind != ExportKind::Data => return Ok(false),
            Some(_) => data = true,
            None => break,
        }
    }
    if !data {
        return Ok(false);
    }
    budget.work(search_work(index.starts().len()))?;
    Ok(index.start(va).is_none())
}

/// The export of `exports` at `rva`, the first in name table order.
fn export_at<'a>(exports: &[(Rva, usize, &'a [u8])], rva: Rva) -> Option<&'a [u8]> {
    strings::export_name(exports, rva)
}

/// Work of [`prologue`], the search of the section of the address and the
/// bytes compared.
fn prologue_work(image: &PeView<'_>) -> u64 {
    search_work(image.sections().len()) + PROLOGUE.len() as u64
}

/// `push ebp; mov ebp, esp` at `va`, in the bytes of the file.
fn prologue(image: &PeView<'_>, va: Va) -> bool {
    file_bytes(image, va, PROLOGUE.len()) == Some(PROLOGUE)
}

/// Up to `len` bytes of the file from the offset of `va`, `None` when no
/// byte of the file backs `va`. Like the Python `data[off:off + len]`, the
/// bytes may run past the region of `va`.
fn file_bytes<'a>(image: &PeView<'a>, va: Va, len: usize) -> Option<&'a [u8]> {
    let rva = image.va_to_rva(va)?;
    let offset = usize::try_from(image.rva_to_offset(rva)?.0).ok()?;
    let data = image.data();
    let end = offset.saturating_add(len).min(data.len());
    data.get(offset..end)
}

/// What a parent refusal stands for, or the error itself when it is not a
/// refusal. The work and memory counters of [`Budget`] and a failed
/// allocation are the parent quotas of the CFG; any other limit keeps its
/// own name.
fn budget_cause(error: &Error) -> Result<Cause, AnalysisError> {
    match error {
        Error::Limit("work") => Ok(Cause::Budget(CfgResource::ParentWork)),
        Error::Limit("memory") | Error::Allocation => Ok(Cause::Budget(CfgResource::ParentMemory)),
        Error::Limit(what) => Ok(Cause::Limit(what)),
        _ => Err(AnalysisError::Index(clone_error(error))),
    }
}

fn clone_error(error: &Error) -> Error {
    match error {
        Error::Io(error) => Error::Io(io::Error::new(error.kind(), error.to_string())),
        Error::NotRegularFile => Error::NotRegularFile,
        Error::FileChanged => Error::FileChanged,
        Error::Allocation => Error::Allocation,
        Error::Limit(what) => Error::Limit(what),
        Error::Overflow(what) => Error::Overflow(what),
        Error::Malformed(what) => Error::Malformed(what),
    }
}

/// Grows `buffer` to hold `extra` more bytes, charging the new capacity.
fn grow(buffer: &mut String, extra: usize, budget: &mut Budget) -> Result<(), Error> {
    let needed = buffer.len().saturating_add(extra);
    if needed > buffer.capacity() {
        let capacity = needed.max(buffer.capacity().saturating_mul(2)).max(64);
        budget.reserve(capacity as u64)?;
        buffer
            .try_reserve_exact(capacity - buffer.len())
            .map_err(|_| Error::Allocation)?;
    }
    Ok(())
}

fn push(buffer: &mut String, text: &str, budget: &mut Budget) -> Result<(), Error> {
    grow(buffer, text.len(), budget)?;
    buffer.push_str(text);
    Ok(())
}

/// Why a function whose flow was refused has no digest.
fn refusal_cause(refusal: FlowRefusal) -> Result<Cause, AnalysisError> {
    match refusal {
        FlowRefusal::Exhausted(resource) | FlowRefusal::Doubt(FlowDoubt::Budget(resource)) => {
            Ok(Cause::Budget(resource))
        }
        FlowRefusal::Doubt(FlowDoubt::Weak(weakness)) => Ok(Cause::Flow(weakness)),
        FlowRefusal::Parent(error) => budget_cause(&error),
    }
}

/// The canonical lines of the function at `start`, whose flow `flow` is
/// exact, given to `sink`.
fn walk<'a>(
    tables: &FlowTables<'_, 'a>,
    exports: &[(Rva, usize, &'a [u8])],
    flow: &Flow,
    cfg: &mut CfgBudget<'_>,
    scratch: &mut Scratch,
    start: Va,
    sink: &mut Sink<'_, '_>,
) -> Result<Option<Cause>, AnalysisError> {
    let image = tables.image;
    match read_flow(image, flow, cfg, scratch) {
        Ok(()) => {}
        Err(Stop::Refused(cause)) => return Ok(Some(cause)),
        Err(Stop::Fatal(error)) => return Err(error),
    }
    let names = Names {
        image,
        exports,
        imports: tables.imports,
        base: image.image_base().0,
        end: image.image_base().0 + u64::from(image.declared_image_size()),
        low: start.0,
        high: flow_end(image, flow, &scratch.stubs),
    };
    let mut stubs = std::mem::take(&mut scratch.stubs);
    let result = emit_flow(image, flow, &names, cfg, scratch, &stubs, sink);
    stubs.clear();
    scratch.stubs = stubs;
    match result {
        Ok(()) => Ok(None),
        Err(Stop::Refused(cause)) => Ok(Some(cause)),
        Err(Stop::Fatal(error)) => Err(error),
    }
}

/// Collects into `callees` the unnamed callees of the function at `start`,
/// whose flow `flow` is exact, in the address order of their calls. The
/// calls of the flow and the stubs of its frames are those that
/// [`walk`] renders, so the rule of [`callee`] gives the same callees
/// without decoding the blocks again.
fn collect<'a>(
    tables: &FlowTables<'_, 'a>,
    exports: &[(Rva, usize, &'a [u8])],
    flow: &Flow,
    cfg: &mut CfgBudget<'_>,
    scratch: &mut Scratch,
    start: Va,
    callees: &mut Vec<Va>,
) -> Result<Option<Cause>, AnalysisError> {
    let image = tables.image;
    match read_flow(image, flow, cfg, scratch) {
        Ok(()) => {}
        Err(Stop::Refused(cause)) => return Ok(Some(cause)),
        Err(Stop::Fatal(error)) => return Err(error),
    }
    let names = Names {
        image,
        exports,
        imports: tables.imports,
        base: image.image_base().0,
        end: image.image_base().0 + u64::from(image.declared_image_size()),
        low: start.0,
        high: flow_end(image, flow, &scratch.stubs),
    };
    let Scratch { stubs, literal, .. } = scratch;
    let budget = cfg.parent_mut();
    let mut result = Ok(());
    let mut next_stub = 0usize;
    for call in &flow.calls {
        let site = names.base + u64::from(call.site_rva);
        while let Some(stub) = stubs.get(next_stub)
            && stub.address.0 < site
        {
            result = collect_call(&names, near_call(stub), literal, budget, callees);
            if result.is_err() {
                break;
            }
            next_stub += 1;
        }
        if result.is_err() {
            break;
        }
        let target = direct_target(call).map(|rva| names.base + u64::from(rva));
        result = collect_call(&names, target, literal, budget, callees);
        if result.is_err() {
            break;
        }
    }
    if result.is_ok() {
        for stub in &stubs[next_stub..] {
            result = collect_call(&names, near_call(stub), literal, budget, callees);
            if result.is_err() {
                break;
            }
        }
    }
    stubs.clear();
    match result {
        Ok(()) => Ok(None),
        Err(Stop::Refused(cause)) => Ok(Some(cause)),
        Err(Stop::Fatal(error)) => Err(error),
    }
}

/// The target of a call of a flow when it is a direct near call. The CFG
/// knows the target of an indirect call only when it reads an import slot,
/// and then classifies it as an import, which a direct call never is.
fn direct_target(call: &CallRef) -> Option<u32> {
    call.target().filter(|_| {
        !matches!(
            call.kind,
            CallKind::ImportUnambiguous | CallKind::ImportAmbiguous
        )
    })
}

/// Adds `target`, the target of a direct near call, to `callees` when it is
/// an unnamed callee.
fn collect_call(
    names: &Names<'_, '_>,
    target: Option<u64>,
    literal: &mut String,
    budget: &mut Budget,
    callees: &mut Vec<Va>,
) -> Result<(), Stop> {
    budget.work(CALL_WORK)?;
    if let Some(value) = target
        && callee(names, value, literal, budget)?
    {
        budget.push(callees, Va(value))?;
    }
    Ok(())
}

/// The target of `instruction` when it is a direct near call, the only call
/// that depth replaces.
fn near_call(instruction: &Instruction) -> Option<u64> {
    match instruction.operands().first().map(|operand| operand.kind) {
        Some(OperandKind::NearBranch { target, .. }) if instruction.mnemonic == Mnemonic::Call => {
            Some(u64::from(target))
        }
        _ => None,
    }
}

enum Stop {
    /// A quota or a limit refused work, a [`Cause::Budget`] or a
    /// [`Cause::Limit`].
    Refused(Cause),
    Fatal(AnalysisError),
}

impl From<Error> for Stop {
    fn from(error: Error) -> Self {
        match budget_cause(&error) {
            Ok(cause) => Stop::Refused(cause),
            Err(error) => Stop::Fatal(error),
        }
    }
}

impl From<CfgError> for Stop {
    fn from(error: CfgError) -> Self {
        match error {
            CfgError::Exhausted(resource) => Stop::Refused(Cause::Budget(resource)),
            error => Stop::Fatal(AnalysisError::Flow(error)),
        }
    }
}

/// Decodes the stubs of the exception frames of `flow` into
/// `scratch.stubs`, in address order. Each stub gives the instruction at its
/// start and the direct `jmp` after it, when no block or table of the flow
/// holds them.
fn read_flow<'i>(
    image: &'i PeView<'i>,
    flow: &Flow,
    cfg: &mut CfgBudget<'_>,
    scratch: &mut Scratch,
) -> Result<(), Stop> {
    let base = image.image_base().0;
    let budget = cfg.parent_mut();
    scratch.handlers.clear();
    budget.allocate(&mut scratch.handlers, flow.exception_frames.len())?;
    scratch.handlers.extend(
        flow.exception_frames
            .iter()
            .map(|frame| frame.handler_rva)
            .filter(|&rva| rva != 0),
    );
    budget.sort(scratch.handlers.len())?;
    sort_by_key(&mut scratch.handlers, budget, |&item| item)?;
    scratch.handlers.dedup();
    scratch.stubs.clear();
    budget.allocate(&mut scratch.stubs, 2 * scratch.handlers.len())?;
    let outside =
        |rva: u32| flow.block_at(Rva(rva)).is_none() && !in_ranges(&flow.data_ranges, rva);
    for &rva in &scratch.handlers {
        if !outside(rva) {
            continue;
        }
        let Some(stub) =
            cfg.decode_one(image, Va(base + u64::from(rva)), RedecodeKind::Semantic)?
        else {
            continue;
        };
        scratch.stubs.push(stub);
        let next = rva + u32::from(stub.len);
        if !outside(next) {
            continue;
        }
        if let Some(jump) =
            cfg.decode_one(image, Va(base + u64::from(next)), RedecodeKind::Semantic)?
            && direct_jump(&jump)
        {
            scratch.stubs.push(jump);
        }
    }
    let budget = cfg.parent_mut();
    budget.sort(scratch.stubs.len())?;
    sort_by_key(&mut scratch.stubs, budget, |stub| stub.address)?;
    scratch.stubs.dedup_by_key(|stub| stub.address);
    Ok(())
}

fn in_ranges(ranges: &[DataRange], rva: u32) -> bool {
    let index = ranges.partition_point(|range| range.start_rva <= rva);
    index
        .checked_sub(1)
        .is_some_and(|index| rva - ranges[index].start_rva < ranges[index].len)
}

fn direct_jump(instruction: &Instruction) -> bool {
    instruction.mnemonic == Mnemonic::Jmp
        && matches!(
            instruction.operands().first().map(|operand| operand.kind),
            Some(OperandKind::NearBranch { .. })
        )
}

/// End of the last instruction of the function, the bound of the values
/// replaced by their distance from the start.
fn flow_end(image: &PeView<'_>, flow: &Flow, stubs: &[Instruction]) -> u64 {
    let base = image.image_base().0;
    let blocks = flow
        .blocks
        .iter()
        .map(|block| base + u64::from(block.start_rva) + u64::from(block.len));
    let stubs = stubs
        .iter()
        .map(|stub| stub.address.0 + u64::from(stub.len));
    blocks.chain(stubs).max().unwrap_or(0)
}

/// Every instruction of `flow` and the stubs, in address order.
fn emit_flow<'i>(
    image: &'i PeView<'i>,
    flow: &Flow,
    names: &Names<'_, '_>,
    cfg: &mut CfgBudget<'_>,
    scratch: &mut Scratch,
    stubs: &[Instruction],
    sink: &mut Sink<'_, '_>,
) -> Result<(), Stop> {
    let base = image.image_base().0;
    let mut instructions = std::mem::take(&mut scratch.instructions);
    let mut result = Ok(());
    let mut next_stub = 0usize;
    for block in &flow.blocks {
        let block_va = base + u64::from(block.start_rva);
        while let Some(stub) = stubs.get(next_stub)
            && stub.address.0 < block_va
        {
            result = canonical(names, scratch, cfg.parent_mut(), stub, sink);
            if result.is_err() {
                break;
            }
            next_stub += 1;
        }
        if result.is_err() {
            break;
        }
        instructions.clear();
        result = cfg
            .parent_mut()
            .allocate(&mut instructions, usize::from(block.instruction_count))
            .map_err(Stop::from);
        if result.is_err() {
            break;
        }
        let walked = cfg.visit_block(image, flow, block, RedecodeKind::Semantic, |instruction| {
            instructions.push(*instruction);
            Visit::Continue
        });
        if let Err(error) = walked {
            result = Err(error.into());
            break;
        }
        for instruction in &instructions {
            result = canonical(names, scratch, cfg.parent_mut(), instruction, sink);
            if result.is_err() {
                break;
            }
        }
        if result.is_err() {
            break;
        }
    }
    if result.is_ok() {
        for stub in &stubs[next_stub..] {
            result = canonical(names, scratch, cfg.parent_mut(), stub, sink);
            if result.is_err() {
                break;
            }
        }
    }
    instructions.clear();
    scratch.instructions = instructions;
    result
}

/// Replaces the values of one instruction and gives its line to `sink`.
fn canonical(
    names: &Names<'_, '_>,
    scratch: &mut Scratch,
    budget: &mut Budget,
    instruction: &Instruction,
    sink: &mut Sink<'_, '_>,
) -> Result<(), Stop> {
    budget.work(LINE_WORK)?;
    let call = near_call(instruction);
    let Scratch {
        rendered,
        line,
        literal,
        ..
    } = scratch;
    rendered.clear();
    grow(rendered, 256, budget)?;
    let mnemonic_len = crate::x86::render(instruction, rendered);
    line.clear();
    push(line, &rendered[..mnemonic_len], budget)?;
    push(line, " ", budget)?;
    let operands = rendered[mnemonic_len..]
        .strip_prefix(' ')
        .unwrap_or_default();
    let byte_table = operands.contains("byte ptr [e");
    let bytes = operands.as_bytes();
    let hex = |k: usize| {
        bytes
            .get(k)
            .is_some_and(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(b))
    };
    let mut at = 0usize;
    let mut copied = 0usize;
    while at < bytes.len() {
        if bytes[at] != b'0' || bytes.get(at + 1) != Some(&b'x') || !hex(at + 2) {
            at += 1;
            continue;
        }
        let mut end = at + 2;
        while hex(end) {
            end += 1;
        }
        push(line, &operands[copied..at], budget)?;
        let token = &operands[at..end];
        // Longer than 64 bits, the value is outside the image anyway.
        let value = u64::from_str_radix(&token[2..], 16).unwrap_or(u64::MAX);
        let site = Site {
            value,
            token,
            call: call == Some(value),
            byte_table,
        };
        replace(names, site, line, literal, budget, sink)?;
        copied = end;
        at = end;
    }
    push(line, &operands[copied..], budget)?;
    budget.work(line.len() as u64 / HASH_BYTES_PER_WORK + 1)?;
    sink.hasher.update(b"\n");
    sink.hasher.update(line.as_bytes());
    if let Some(lines) = sink.lines.as_deref_mut() {
        push(&mut lines.text, line, budget)?;
        budget.push(&mut lines.ends, (instruction.address, lines.text.len()))?;
    }
    Ok(())
}

/// One hexadecimal value of the operands of an instruction.
struct Site<'t> {
    value: u64,
    /// The value as the operands write it.
    token: &'t str,
    /// The value is the target of a direct near call.
    call: bool,
    /// The operands read a byte through a base register.
    byte_table: bool,
}

/// Whether a direct near call to `value` goes to an unnamed function, the
/// calls that depth replaces, by the same rules as [`replace`].
fn callee(
    names: &Names<'_, '_>,
    value: u64,
    literal: &mut String,
    budget: &mut Budget,
) -> Result<bool, Stop> {
    Ok(names.replaced(value)
        && !names.named(value, budget)?
        && !names.literal(value, literal, budget)?
        && strings::in_code(names.image, Va(value)))
}

/// Appends what the value of `site` stands for.
fn replace(
    names: &Names<'_, '_>,
    site: Site<'_>,
    line: &mut String,
    literal: &mut String,
    budget: &mut Budget,
    sink: &Sink<'_, '_>,
) -> Result<(), Stop> {
    let Site {
        value,
        token,
        call,
        byte_table,
    } = site;
    if !(names.base..names.end).contains(&value) {
        return Ok(push(line, token, budget)?);
    }
    if (names.low..names.high).contains(&value) {
        return Ok(push(line, &format!("+{:#x}", value - names.low), budget)?);
    }
    if let Some(name) = names.name(value, budget)? {
        match name {
            Name::Export(bytes) | Name::Import(ImportTarget::Name { name: bytes, .. }) => {
                grow(line, 2 * bytes.len(), budget)?;
                line.extend(bytes.iter().map(|&byte| char::from(byte)));
            }
            Name::Import(ImportTarget::Ordinal(ordinal)) => {
                push(line, &format!("ord{ordinal}"), budget)?;
            }
        }
        return Ok(());
    }
    if names.literal(value, literal, budget)? {
        let text = source_file_name(literal).unwrap_or(literal.as_str());
        grow(line, strings::py_repr_len(text), budget)?;
        strings::push_py_repr(line, text);
        return Ok(());
    }
    let in_code = strings::in_code(names.image, Va(value));
    if sink.substitute && call && in_code {
        let at = sink
            .tokens
            .binary_search_by_key(&Va(value), |&(callee, _)| callee)
            .map_err(|_| {
                Stop::Fatal(AnalysisError::Flow(CfgError::Internal(
                    "a callee of the second pass is missing from the first",
                )))
            })?;
        let text = match sink.tokens[at].1 {
            Token::Recursion(position) => format!("function recursion {position}"),
            Token::Digest(digest) => format!("function {}", hex(&digest)),
        };
        return Ok(push(line, &text, budget)?);
    }
    if sink.substitute && byte_table && !in_code {
        budget.work(TABLE_BYTES as u64)?;
        let text = match file_bytes(names.image, Va(value), TABLE_BYTES) {
            Some(bytes) => format!("bytes {}", hex(bytes)),
            None => "bytes ?".to_owned(),
        };
        return Ok(push(line, &text, budget)?);
    }
    Ok(push(line, "address", budget)?)
}

/// Lowercase hexadecimal of `bytes`.
pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

/// The file name of an `Assert` source path, the first group of the Python
/// `(?:[A-Za-z]:)?[\\/].*[\\/]([^\\/]+\.(?:pas|inc|dpr|dpk))` matched whole
/// and ignoring case, with the characters that Python's case folding lets
/// match an ASCII letter.
fn source_file_name(text: &str) -> Option<&str> {
    let separator = |c: char| c == '/' || c == '\\';
    let mut chars = text.char_indices();
    let rest = match (chars.next(), chars.next()) {
        (Some((_, drive)), Some((colon, ':'))) if letter(drive) => &text[colon + 1..],
        _ => text,
    };
    let after = rest.strip_prefix(separator)?;
    let last = after.rfind(separator)?;
    if after[..last].contains('\n') {
        return None;
    }
    let name = &after[last + 1..];
    let tail: Vec<char> = name.chars().rev().take(4).collect();
    if name.chars().count() < 5 || tail[3] != '.' {
        return None;
    }
    let ext = [tail[2], tail[1], tail[0]];
    let matches = |pattern: &str| {
        pattern
            .chars()
            .zip(ext)
            .all(|(wanted, got)| folds_to(got, wanted))
    };
    ["pas", "inc", "dpr", "dpk"]
        .iter()
        .any(|pattern| matches(pattern))
        .then_some(name)
}

/// Whether Python's case-insensitive match of `wanted`, a lowercase ASCII
/// letter, accepts `got`.
fn folds_to(got: char, wanted: char) -> bool {
    got.to_ascii_lowercase() == wanted && got.is_ascii()
        || matches!(
            (wanted, got),
            ('s', '\u{17f}') | ('i', '\u{130}' | '\u{131}') | ('k', '\u{212a}')
        )
}

fn letter(c: char) -> bool {
    c.is_ascii_alphabetic() || matches!(c, '\u{130}' | '\u{131}' | '\u{17f}' | '\u{212a}')
}

enum Name<'a> {
    Export(&'a [u8]),
    Import(ImportTarget<'a>),
}

/// What the replacement of values needs.
struct Names<'n, 'a> {
    image: &'a PeView<'a>,
    exports: &'n [(Rva, usize, &'a [u8])],
    imports: &'n crate::ImportTable<'a>,
    base: u64,
    end: u64,
    low: u64,
    high: u64,
}

impl<'a> Names<'_, 'a> {
    /// Whether `value` is replaced by a name, a literal or a callee, inside
    /// the image and outside the function.
    fn replaced(&self, value: u64) -> bool {
        (self.base..self.end).contains(&value) && !(self.low..self.high).contains(&value)
    }

    fn named(&self, value: u64, budget: &mut Budget) -> Result<bool, Error> {
        Ok(self.name(value, budget)?.is_some())
    }

    /// The export at `value`, the import of a `jmp [slot]` thunk at `value`,
    /// or the import whose slot is `value`, the Python `call_name` and IAT.
    fn name(&self, value: u64, budget: &mut Budget) -> Result<Option<Name<'a>>, Error> {
        let rva = Rva((value - self.base) as u32);
        budget.work(search_work(self.exports.len()))?;
        if let Some(name) = export_at(self.exports, rva) {
            return Ok(Some(Name::Export(name)));
        }
        match self.image.read(rva, 6, budget) {
            Ok(bytes) if bytes[..2] == [0xff, 0x25] => {
                let slot = u64::from(u32::from_le_bytes([bytes[2], bytes[3], bytes[4], bytes[5]]));
                if let Some(slot) = slot.checked_sub(self.base)
                    && let Ok(slot) = u32::try_from(slot)
                    && let Some((_, import)) = self.imports.by_slot(Rva(slot))
                {
                    return Ok(Some(Name::Import(import.target)));
                }
            }
            Ok(_) | Err(Error::Malformed(_)) => {}
            Err(error) => return Err(error),
        }
        Ok(self
            .imports
            .by_slot(rva)
            .map(|(_, import)| Name::Import(import.target)))
    }

    /// Decodes the string literal at `value` into `text`, `false` when none
    /// starts there.
    fn literal(&self, value: u64, text: &mut String, budget: &mut Budget) -> Result<bool, Error> {
        let span: Option<LiteralSpan<'_>> = strings::literal_at(self.image, Va(value), budget)?;
        let Some(span) = span else {
            return Ok(false);
        };
        text.clear();
        budget.work(2 * span.text.len() as u64)?;
        grow(text, strings::literal_capacity(span), budget)?;
        strings::push_literal(text, span);
        Ok(true)
    }
}

/// What ends the `fingerprint` command early.
#[derive(Debug)]
pub enum CommandError {
    /// The argument is neither a hex address nor an export name. The lines
    /// of the arguments before it are already written, and `report` counts
    /// them.
    Unknown {
        name: String,
        report: Box<Report>,
    },
    Analysis(AnalysisError),
    Io(io::Error),
}

impl fmt::Display for CommandError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unknown { name, .. } => {
                let mut quoted = String::new();
                strings::push_py_repr(&mut quoted, name);
                write!(f, "{quoted} is neither a hex address nor an export name")
            }
            Self::Analysis(error) => error.fmt(f),
            Self::Io(error) => error.fmt(f),
        }
    }
}

impl From<AnalysisError> for CommandError {
    fn from(error: AnalysisError) -> Self {
        Self::Analysis(error)
    }
}

impl From<Error> for CommandError {
    fn from(error: Error) -> Self {
        Self::Analysis(AnalysisError::Index(error))
    }
}

impl From<io::Error> for CommandError {
    fn from(error: io::Error) -> Self {
        Self::Io(error)
    }
}

/// What `fingerprint` reports besides its output.
#[derive(Clone, Debug, Default)]
pub struct Report {
    /// The lines written, and those without a digest because of a quota or a
    /// limit ([`Partial::limited`]), with the first of them.
    pub functions: u64,
    pub not_analyzed: u64,
    pub first: Option<(Va, Partial)>,
    pub tables: FileTables,
}

/// The `fingerprint` command. Each of `functions`, a hex address or an
/// exact export name, gets one line, in order, as the Python command prints
/// it, with `v2:` before the digest.
pub fn run<'a, W: io::Write>(
    out: &mut W,
    image: &'a PeView<'a>,
    functions: &[String],
    depth: u32,
    budget: &mut Budget,
) -> Result<Report, CommandError> {
    let mut analysis = Analysis::new(image, budget);
    let mut fingerprinter = Fingerprinter::new(depth);
    let mut report = Report::default();
    for function in functions {
        let va = match python_hex(function) {
            Some(va) => Va(va),
            None => match export_address(&mut analysis, function)? {
                Some(va) => va,
                None => {
                    out.flush()?;
                    report.tables = analysis.tables_read();
                    let name = function.clone();
                    let report = Box::new(report);
                    return Err(CommandError::Unknown { name, report });
                }
            },
        };
        let (result, label) = fingerprinter.query(&mut analysis, va, None)?;
        write_line(out, va, result, label, analysis.budget())?;
        report.functions += 1;
        if let Fingerprint::Partial(partial) = result
            && partial.limited()
        {
            report.not_analyzed += 1;
            report.first.get_or_insert((va, partial));
        }
    }
    report.tables = analysis.tables_read();
    Ok(report)
}

/// The output line of `va`. The name is paid for before any of it is written.
pub fn write_line<W: io::Write>(
    out: &mut W,
    va: Va,
    result: Fingerprint,
    label: Option<&[u8]>,
    budget: &mut Budget,
) -> Result<(), Error> {
    match result {
        Fingerprint::Digest(digest) => {
            let label = label
                .map(|label| safe_budgeted(label, budget))
                .transpose()?;
            write!(out, "{VERSION}:{}  0x{:08x}", hex(&digest), va.0)?;
            if let Some(label) = label {
                write!(out, " {label}")?;
            }
            writeln!(out)
        }
        Fingerprint::NotAStart => writeln!(
            out,
            "0x{0:08x}: no function starts at 0x{0:08x} (not an export, a known start or push ebp; mov ebp, esp)",
            va.0
        ),
        Fingerprint::Data => writeln!(
            out,
            "0x{0:08x}: no function starts at 0x{0:08x} (exported as data)",
            va.0
        ),
        Fingerprint::Partial(partial) => writeln!(out, "0x{:08x}: {partial}", va.0),
    }?;
    Ok(())
}

/// Address of the first export named `name` in the name table.
fn export_address(analysis: &mut Analysis<'_, '_>, name: &str) -> Result<Option<Va>, CommandError> {
    // Export names are Latin-1 bytes, as Python decodes them.
    let Some(bytes) = name
        .chars()
        .map(|c| u8::try_from(u32::from(c)).ok())
        .collect::<Option<Vec<u8>>>()
    else {
        return Ok(None);
    };
    let image = analysis.image();
    let target = analysis.with_tables(|tables, budget| {
        let Some(found) = tables.exports.by_name(&bytes, budget)? else {
            return Ok(None);
        };
        budget.work(tables.exports.ordinal_work())?;
        Ok::<_, Error>(tables.exports.by_ordinal(found.ordinal))
    })??;
    Ok(match target {
        Some(crate::ExportTarget::Address(rva)) => image.rva_to_va(rva),
        _ => None,
    })
}

/// The value of Python's `int(text, 16)` when it is not negative.
fn python_hex(text: &str) -> Option<u64> {
    let text = text.trim();
    let text = text.strip_prefix('+').unwrap_or(text);
    let (digits, prefixed) = match text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
        Some(rest) => (rest, true),
        None => (text, false),
    };
    let mut value: u64 = 0;
    let mut seen = false;
    // An underscore may follow the prefix or a digit, never another one.
    let mut underscore_allowed = prefixed;
    let mut last_underscore = false;
    for c in digits.chars() {
        if c == '_' {
            if !underscore_allowed {
                return None;
            }
            underscore_allowed = false;
            last_underscore = true;
            continue;
        }
        let digit = c.to_digit(16)?;
        value = value.checked_mul(16)?.checked_add(u64::from(digit))?;
        seen = true;
        underscore_allowed = true;
        last_underscore = false;
    }
    (seen && !last_underscore).then_some(value)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash_bytes::TESTED_ENTRIES;
    use crate::test_alloc;

    #[test]
    fn a_digest_that_a_quota_refused_is_apart_from_one_that_the_code_refuses() {
        for (cause, limited) in [
            (Cause::Budget(CfgResource::ParentWork), true),
            (Cause::Limit("read"), true),
            (Cause::Flow(Weakness::Greedy), true),
            (Cause::Flow(Weakness::OpenPath { edge: None }), false),
        ] {
            for callee in [None, Some(Va(0x40_1000))] {
                let partial = Partial { callee, cause };
                assert_eq!(partial.limited(), limited, "{partial}");
            }
        }
    }

    #[test]
    fn hex_arguments_follow_python_int_base_16() {
        let accepted = [
            ("401000", 0x401000),
            ("0x401000", 0x401000),
            ("0X40_10_00", 0x401000),
            ("0x_401000", 0x401000),
            (" +401000\n", 0x401000),
            ("DeadBeef", 0xdeadbeef),
        ];
        for (text, value) in accepted {
            assert_eq!(python_hex(text), Some(value), "{text:?}");
        }
        for text in [
            "", "_401000", "401000_", "40__10", "0x", "0x__1", "-1", "Name", "4 0",
        ] {
            assert_eq!(python_hex(text), None, "{text:?}");
        }
    }

    /// What the walks keep, at the sizes around each growth of a table.
    #[test]
    fn what_the_walks_keep_is_charged_before_it_is() {
        let entries = TESTED_ENTRIES as u64;
        let mut budget = Budget::default();
        let mut memo = HashMap::new();
        let mut reach = HashMap::new();
        let mut reached = Reached::default();
        let mut next = Vec::new();
        for at in 0..entries {
            let key = Key {
                start: Va(at),
                depth: 1,
                ancestors: Vec::new(),
            };
            test_alloc::start_following_budget();
            keep(&mut memo, key.clone(), Ok([0; 32]), &mut budget).unwrap();
            keep(&mut memo, key, Ok([1; 32]), &mut budget).unwrap();
            keep(&mut reach, (Va(at), 1u32), Vec::<Va>::new(), &mut budget).unwrap();
            reached.add(Va(at), &mut next, &mut budget).unwrap();
            reached.add(Va(at), &mut next, &mut budget).unwrap();
            let report = test_alloc::stop();
            assert!(report.worst_excess <= 0, "{at} {report:?}");
        }
        assert_eq!(memo.len(), TESTED_ENTRIES);
        assert!(
            memo.values()
                .all(|&outcome: &Outcome| outcome == Ok([1; 32]))
        );
        assert_eq!(reached.found.len(), TESTED_ENTRIES);
        assert_eq!(next, reached.found);

        for size in [0, 1, 3, 4, 7, 8, 14, 15, 1_000, entries] {
            let mut callees: Vec<Va> = (0..2 * size).map(|at| Va(at * 7 % size.max(1))).collect();
            let mut budget = Budget::default();
            test_alloc::start_following_budget();
            keep_first(&mut callees, &mut budget).unwrap();
            let report = test_alloc::stop();
            assert!(report.worst_excess <= 0, "{size} {report:?}");
            assert_eq!(budget.used().work, 2 * size);
            let mut seen = HashSet::new();
            assert!(callees.iter().all(|&callee| seen.insert(callee)));
            assert_eq!(callees.first(), (size > 0).then_some(&Va(0)));
        }
    }

    #[test]
    fn each_parent_limit_gives_its_own_reason() {
        let cause = |error: Error| budget_cause(&error).ok();
        assert_eq!(
            cause(Error::Limit("work")),
            Some(Cause::Budget(CfgResource::ParentWork))
        );
        for error in [Error::Limit("memory"), Error::Allocation] {
            assert_eq!(cause(error), Some(Cause::Budget(CfgResource::ParentMemory)));
        }
        for what in ["file I/O", "read length", "addresses"] {
            let reason = cause(Error::Limit(what)).unwrap();
            assert_eq!(reason, Cause::Limit(what));
            assert_eq!(reason.to_string(), format!("not analyzed (limit {what})"));
        }
        assert!(cause(Error::Malformed("header")).is_none());
        assert!(cause(Error::Overflow("size")).is_none());
    }

    #[test]
    fn source_paths_are_cut_to_the_file_name_as_in_python() {
        let cut = [
            ("C:\\build\\Unit1.pas", "Unit1.pas"),
            ("/home/x/y/Main.DPR", "Main.DPR"),
            ("\\\\server\\a.inc", "a.inc"),
            ("d:/a/b.dpk", "b.dpk"),
            ("/a\\b/c.pas", "c.pas"),
            // Python folds these to the ASCII letters of the pattern.
            ("\u{212a}:/a/x.pa\u{17f}", "x.pa\u{17f}"),
            ("/a/x.\u{130}nc", "x.\u{130}nc"),
            ("/a/b\nc.pas", "b\nc.pas"),
        ];
        for (text, name) in cut {
            assert_eq!(source_file_name(text), Some(name), "{text:?}");
        }
        let kept = [
            "Unit1.pas",
            "C:Unit1.pas",
            "/Unit1.pas",
            "/a/.pas",
            "/a/b.pas\n",
            "/a/b.pass",
            "/a\n/b.pas",
            "/a\nb/c.pas",
            "/a/b.txt",
        ];
        for text in kept {
            assert_eq!(source_file_name(text), None, "{text:?}");
        }
    }
}
