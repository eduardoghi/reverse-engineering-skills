//! The lines that locate a reference site, `print_refs` of the Python
//! reference.
//!
//! A reference listed by `str` has two independent kinds of evidence, read
//! from one [`AddressClaim`] of [`Analysis::operand_claims`]. The operand
//! axis says whether an instruction of an exact flow reads the pointer at the
//! site, and a reference that none confirms stays listed with `?` after its
//! kind. The owner axis gives the line that names the function, which says no
//! more than the claim:
//!
//! - `function 0x...`, the text of the Python reference, only for an
//!   exclusive owner.
//! - `reached from 0x..., not proven exclusive` when an exact flow from that
//!   start holds the site and another start could hold it too. When the only
//!   doubt is where a jump table that holds the site ends, the line goes on
//!   with `(the table at 0x... may end before it)`.
//! - `owners disagree (0x... or 0x...)` for two starts of the same strength.
//! - `probably in 0x... (... flow, not verified)` when only weak flows hold
//!   it.
//! - `nearest prologue 0x..., not checked to reach it`, the line of the
//!   Python reference without a decoder, when no examined flow holds it.
//! - `owner not determined (work budget)`, followed by that line, when a
//!   quota stopped the work before any exact evidence. The parentheses name
//!   the kind of quota, work, memory, re-decode, flow or batch.
//!
//! The nearest prologue and the exports around the site are the structural
//! lines of the Python reference (`55 8b ec` anywhere before the site in its
//! section, and the exports that may name code), which need no index beyond
//! the literal catalog. Each one is built the first time a site needs it.

use std::fmt;
use std::io::Write;
use std::mem::size_of;

use super::{PROLOGUE, budgeted_format, write_line};
use crate::analysis::{Analysis, AnalysisError, Attribution, Enumeration, Refusal, WorkSummary};
use crate::cfg::CfgResource;
use crate::claim::{AddressClaim, Gap, Link, OperandClaim, OperandSite, OwnerClaim, Weakness};
use crate::locate::{Exhaustion, Strength};
use crate::sorting::{sort_by_key, sort_moving_by_key};
use crate::strings::{
    StringCatalog, budgeted_sort, for_each_section_bytes, in_code, safe_budgeted,
};
use crate::symbols::{ExportKind, classify_export_name, classify_work};
use crate::{Budget, Counters, Error, PeView, Result, Rva, Va};

/// One reference to print, and the target that its bytes encode.
#[derive(Clone, Copy)]
pub(super) struct Reference {
    pub code: bool,
    pub site: Va,
    pub target: Va,
}

/// What `str` prints, in order. A group of references is printed after the
/// claims of every reference in code are known, so that they are asked once,
/// deduplicated and in ascending order, for the whole command.
enum Piece {
    Line(String),
    References { start: usize, end: usize },
}

#[derive(Default)]
pub(super) struct Plan {
    pieces: Vec<Piece>,
    references: Vec<Reference>,
}

impl Plan {
    pub(super) fn line(&mut self, budget: &mut Budget, line: String) -> Result<()> {
        budget.push(&mut self.pieces, Piece::Line(line))
    }

    /// A group of references, printed by ascending site.
    pub(super) fn references(
        &mut self,
        budget: &mut Budget,
        group: impl Iterator<Item = Reference>,
    ) -> Result<()> {
        let start = self.references.len();
        for reference in group {
            budget.push(&mut self.references, reference)?;
        }
        let end = self.references.len();
        budget.sort(end - start)?;
        sort_by_key(&mut self.references[start..end], budget, |reference| {
            reference.site
        })?;
        budget.push(&mut self.pieces, Piece::References { start, end })
    }

    /// The operand sites of the references in code, in print order.
    fn operand_sites(&self, budget: &mut Budget) -> Result<Vec<OperandSite>> {
        let mut sites = Vec::new();
        budget.work(self.references.len() as u64)?;
        for reference in self.references.iter().filter(|reference| reference.code) {
            budget.push(
                &mut sites,
                OperandSite {
                    site: reference.site,
                    target: reference.target,
                },
            )?;
        }
        Ok(sites)
    }
}

/// The most lines below the `ref` line of a reference in code, an owner
/// line, the nearest prologue and two exports. The vector that holds them
/// gets this capacity at once, so it never grows.
const DETAIL_LINES: usize = 4;
/// What the owner line may add to the lines of one reference in code. Work
/// for the line, its indented copy and its write. Memory for the line, its
/// indented copy and, when the reference has no structural line, the vector
/// of its lines. The `?` mark is already in the lines without attribution.
const OWNER_WORK: u64 = 3 * OwnerLine::MAX_CAPACITY + 2 * INDENT;
const OWNER_MEMORY: u64 =
    2 * OwnerLine::MAX_CAPACITY + INDENT + (DETAIL_LINES * size_of::<String>()) as u64;
/// The indentation of the lines below a `ref` line.
const INDENT: u64 = 8;

/// The lines of a plan, paid before the claims are asked.
///
/// The lines that a `str` without attribution prints are paid first, with the
/// charges of printing them and every reference in code marked, and then the
/// owner lines of the references in code. The claims get only what is left, so a quota they reach
/// leaves sites not analyzed and never stops the printing of the lines.
pub(super) struct Prepaid {
    describer: Describer,
    /// References in code, and whether their owner lines are paid.
    code: u64,
    owners: bool,
    /// What was charged for the lines, owner lines included when paid.
    paid: Counters,
}

/// Pays the lines of `plan`. A budget that pays the lines but not the owner
/// lines leaves the references without attribution.
pub(super) fn prepay(
    image: &PeView<'_>,
    catalog: &StringCatalog<'_>,
    plan: &Plan,
    budget: &mut Budget,
) -> Result<Prepaid> {
    let before = budget.used();
    let mut describer = Describer::default();
    write_lines(
        &mut std::io::sink(),
        image,
        catalog,
        plan,
        None,
        &mut describer,
        budget,
    )?;
    let code = plan
        .references
        .iter()
        .filter(|reference| reference.code)
        .count() as u64;
    let work = code.saturating_mul(OWNER_WORK);
    let memory = code.saturating_mul(OWNER_MEMORY);
    let owners = code > 0 && budget.remaining_work() >= work && budget.remaining_memory() >= memory;
    if owners {
        budget.work(work)?;
        budget.reserve(memory)?;
    }
    let after = budget.used();
    Ok(Prepaid {
        describer,
        code,
        owners,
        paid: Counters {
            read_bytes: 0,
            memory_bytes: after.memory_bytes - before.memory_bytes,
            work: after.work - before.work,
        },
    })
}

/// The claims of the references in code of a plan, in print order, and the
/// summary of their attribution. `None` when no reference is in code, so
/// nothing was asked.
pub(super) struct Claimed {
    claims: Option<Vec<AddressClaim<OperandClaim>>>,
    pub summary: Option<ReferenceSummary>,
}

/// Asks the claims of every reference in code of `plan` in one query of the
/// session, when their owner lines are paid. A quota that stops the indexes of
/// the Locator leaves every site not analyzed, as a quota that stops the
/// batches does. A quota that stops the query itself leaves the references
/// without attribution. Either way the lines are still printed.
pub(super) fn claim(
    analysis: &mut Analysis<'_, '_>,
    plan: &Plan,
    prepaid: &Prepaid,
) -> std::result::Result<Claimed, AnalysisError> {
    if prepaid.code == 0 {
        return Ok(Claimed {
            claims: None,
            summary: None,
        });
    }
    let unpaid = Claimed {
        claims: None,
        summary: Some(ReferenceSummary::Unpaid {
            references: prepaid.code,
        }),
    };
    if !prepaid.owners {
        return Ok(unpaid);
    }
    let (claims, attribution) = match ask(analysis, plan) {
        Ok(asked) => asked,
        Err(AnalysisError::Index(Error::Limit("memory" | "work"))) => return Ok(unpaid),
        Err(error) => return Err(error),
    };
    let distinct = attribution.owners.not_code
        + attribution.owners.not_analyzed
        + attribution.owners.not_recovered
        + attribution.owners.probable
        + attribution.owners.conflict
        + attribution.owners.reached.total()
        + attribution.owners.exclusive.total();
    Ok(Claimed {
        claims: Some(claims),
        summary: Some(ReferenceSummary::Attributed(WorkSummary {
            enumeration: Enumeration::Complete { sites: distinct },
            attribution,
            sites: false,
        })),
    })
}

fn ask(
    analysis: &mut Analysis<'_, '_>,
    plan: &Plan,
) -> std::result::Result<(Vec<AddressClaim<OperandClaim>>, Attribution), AnalysisError> {
    let sites = plan.operand_sites(analysis.budget())?;
    match analysis.operand_claims(&sites) {
        Ok(claims) => Ok((claims.claims, claims.attribution)),
        Err(AnalysisError::Index(Error::Limit(resource))) => {
            let cause = match resource {
                "memory" => Exhaustion::Cfg(CfgResource::ParentMemory),
                "work" => Exhaustion::Cfg(CfgResource::ParentWork),
                _ => return Err(Error::Limit(resource).into()),
            };
            Ok(not_analyzed(&sites, cause, analysis.budget())?)
        }
        Err(error) => Err(error),
    }
}

/// Every site not analyzed by `cause`, counted as the session counts them.
fn not_analyzed(
    sites: &[OperandSite],
    cause: Exhaustion,
    budget: &mut Budget,
) -> Result<(Vec<AddressClaim<OperandClaim>>, Attribution)> {
    let mut claims = Vec::new();
    budget.allocate(&mut claims, sites.len())?;
    claims.resize(sites.len(), AddressClaim::not_analyzed(cause));
    let mut distinct: Vec<Va> = Vec::new();
    budget.allocate(&mut distinct, sites.len())?;
    budget.sort(sites.len())?;
    distinct.extend(sites.iter().map(|site| site.site));
    sort_by_key(&mut distinct, budget, |&item| item)?;
    distinct.dedup();
    let mut attribution = Attribution::default();
    attribution.owners.not_analyzed = distinct.len() as u64;
    attribution.sites.not_analyzed = distinct.len() as u64;
    attribution.first_refusal = distinct.first().map(|&site| Refusal { site, cause });
    Ok((claims, attribution))
}

/// Writes the plan, with the claims of its references in code. The lines were
/// paid by [`prepay`], so they are counted on a budget of their own whose
/// limits are what was paid. A line that costs more than its bound is
/// refused there instead of going uncharged.
pub(super) fn render<W: Write>(
    out: &mut W,
    image: &PeView<'_>,
    catalog: &StringCatalog<'_>,
    plan: &Plan,
    claimed: &Claimed,
    prepaid: &mut Prepaid,
) -> Result<()> {
    let mut paid = Budget::of(prepaid.paid);
    write_lines(
        out,
        image,
        catalog,
        plan,
        claimed.claims.as_deref(),
        &mut prepaid.describer,
        &mut paid,
    )
}

/// Writes the plan. With `claims`, one per reference in code in print order,
/// each such reference gets its owner line and, when no exact flow confirms
/// its operand, the `?` mark. Without them nothing confirms an operand, so
/// every reference in code is marked.
fn write_lines<W: Write>(
    out: &mut W,
    image: &PeView<'_>,
    catalog: &StringCatalog<'_>,
    plan: &Plan,
    claims: Option<&[AddressClaim<OperandClaim>]>,
    describer: &mut Describer,
    budget: &mut Budget,
) -> Result<()> {
    let mut claims = claims.map(|claims| claims.iter());
    for piece in &plan.pieces {
        match *piece {
            Piece::Line(ref line) => write_line(out, budget, line)?,
            Piece::References { start, end } => {
                for reference in &plan.references[start..end] {
                    let claim = match claims.as_mut() {
                        Some(claims) if reference.code => {
                            Some(claims.next().expect("one claim per reference in code"))
                        }
                        _ => None,
                    };
                    let kind = if reference.code { "ref" } else { "ptr" };
                    let confirmed = claim.is_some_and(|claim| claim.site.is_confirmed());
                    let mark = if reference.code && !confirmed {
                        "?"
                    } else {
                        ""
                    };
                    let line = budgeted_format(budget, 32, || {
                        format!("    {kind}{mark} 0x{:08x}", reference.site.0)
                    })?;
                    write_line(out, budget, &line)?;
                    let owner = claim.map(|claim| claim.owner);
                    let names = &catalog.export_names;
                    for line in describer.describe(image, names, reference.site, owner, budget)? {
                        write_detail(out, budget, &line)?;
                    }
                }
            }
        }
    }
    Ok(())
}

/// Writes a line below a `ref` or `ptr` line, indented.
pub(crate) fn write_detail<W: Write>(out: &mut W, budget: &mut Budget, line: &str) -> Result<()> {
    let capacity = line.len().saturating_add(INDENT as usize);
    let rendered = budgeted_format(budget, capacity, || format!("        {line}"))?;
    write_line(out, budget, &rendered)
}

/// The stderr summary of the references in code. The owner line of
/// [`WorkSummary`], then the operand line, and a note on the `?` mark when
/// some reference has it. `Unpaid` when the budget left after the lines did
/// not pay for the claims, so none was asked or none came back.
#[derive(Clone, Copy, Debug)]
pub enum ReferenceSummary {
    Attributed(WorkSummary),
    Unpaid { references: u64 },
}

impl ReferenceSummary {
    /// Whether a quota left a reference out or without its claims.
    pub fn incomplete(&self) -> bool {
        match self {
            Self::Attributed(work) => work.incomplete(),
            Self::Unpaid { .. } => true,
        }
    }
}

impl fmt::Display for ReferenceSummary {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let work = match self {
            ReferenceSummary::Attributed(work) => work,
            ReferenceSummary::Unpaid { references } => {
                return write!(
                    f,
                    "bpl-xref: owners: not determined for {references} references in code, the \
                     budget left after their lines does not pay for the claims, so no owner line \
                     is printed and every ref is marked ?, unconfirmed"
                );
            }
        };
        work.fmt(f)?;
        let sites = &work.attribution.sites;
        write!(
            f,
            "\nbpl-xref: operands: {} read by an instruction of an exact flow, {} unverified, \
             {} not analyzed",
            sites.confirmed.total(),
            sites.unverified,
            sites.not_analyzed
        )?;
        if sites.not_code > 0 {
            write!(f, ", {} outside code", sites.not_code)?;
        }
        if sites.unverified + sites.not_analyzed + sites.not_code > 0 {
            f.write_str(
                "\nbpl-xref: a ref marked ? holds the pointer, but no exact flow confirms \
                 an instruction that reads it",
            )?;
            if let Some(refusal) = work.attribution.first_refusal
                && sites.not_analyzed > 0
            {
                write!(
                    f,
                    ", and for some of them the {} kept that from being checked",
                    quota(refusal.cause)
                )?;
            }
        }
        Ok(())
    }
}

/// Offsets of `55 8b ec` in each executable section, by section RVA.
type Prologues = Vec<(Rva, Vec<(u32, Va)>)>;

/// The named exports by RVA, as the string catalog keeps them.
pub(crate) type ExportNames<'a> = [(Rva, usize, &'a [u8])];

/// The lines below a reference site, shared by `str` and `calls`, with the
/// structural indexes that each built on first use.
#[derive(Default)]
pub(crate) struct Describer {
    prologues: Option<Prologues>,
    /// Exports that may name code, by address and name.
    functions: Option<Vec<(Va, Vec<u8>)>>,
}

impl Describer {
    /// A describer with both indexes built now, so that `exports` need not
    /// outlive it.
    pub(crate) fn built(
        image: &PeView<'_>,
        exports: &ExportNames<'_>,
        budget: &mut Budget,
    ) -> Result<Self> {
        Ok(Self {
            prologues: Some(prologues(image, budget)?),
            functions: Some(functions(image, exports, budget)?),
        })
    }

    /// The section of `va` outside code, or else the owner line that `owner`
    /// allows, the nearest prologue when no flow names an owner, and the
    /// exports around `va`. `exports` is read only while the index of
    /// functions is not built.
    pub(crate) fn describe(
        &mut self,
        image: &PeView<'_>,
        exports: &ExportNames<'_>,
        va: Va,
        owner: Option<OwnerClaim>,
        budget: &mut Budget,
    ) -> Result<Vec<String>> {
        let Some(rva) = image.va_to_rva(va) else {
            return Ok(vec!["in section ?".to_owned()]);
        };
        if !in_code(image, va) {
            let name = if let Some(section) = image.section_at(rva) {
                let end = section.name.iter().position(|&b| b == 0).unwrap_or(8);
                safe_budgeted(&section.name[..end], budget)?
            } else {
                "?".to_owned()
            };
            let capacity = name.len().saturating_add(16);
            return Ok(vec![budgeted_format(budget, capacity, || {
                format!("in section {name}")
            })?]);
        }
        let mut lines = Vec::new();
        if let Some(line) = owner.and_then(owner_line) {
            push_detail(&mut lines, line.render(budget)?, budget)?;
        }
        // It takes the place of the prologue line, which such an owner does
        // not print, so the lines of a reference cost no more.
        if let Some(text) = owner.and_then(called_start_line) {
            let line = budgeted_format(budget, 64, || text.to_owned())?;
            push_detail(&mut lines, line, budget)?;
        }
        let structural = !matches!(
            owner,
            Some(
                OwnerClaim::Exclusive { .. }
                    | OwnerClaim::Reached { .. }
                    | OwnerClaim::Conflict { .. }
                    | OwnerClaim::Probable { .. }
            )
        );
        if structural && let Some(prologue) = self.nearest_prologue(image, rva, budget)? {
            let line = budgeted_format(budget, 64, || {
                format!(
                    "nearest prologue 0x{:08x}, not checked to reach it",
                    prologue.0
                )
            })?;
            push_detail(&mut lines, line, budget)?;
        }
        let functions = self.functions(image, exports, budget)?;
        let lookup = u64::from((functions.len().max(1) as u64).ilog2() + 1);
        budget.work(lookup)?;
        let index = functions.partition_point(|&(addr, _)| addr <= va);
        for (which, at) in [("prev", index.checked_sub(1)), ("next", Some(index))] {
            let Some((addr, name)) = at.and_then(|at| functions.get(at)) else {
                continue;
            };
            let rendered = safe_budgeted(name, budget)?;
            let capacity = rendered.len().saturating_add(32);
            let line = budgeted_format(budget, capacity, || {
                format!("{which} export 0x{:08x} {rendered}", addr.0)
            })?;
            push_detail(&mut lines, line, budget)?;
        }
        Ok(lines)
    }

    /// The nearest `55 8b ec` that ends at or before `rva` in its section.
    fn nearest_prologue(
        &mut self,
        image: &PeView<'_>,
        rva: Rva,
        budget: &mut Budget,
    ) -> Result<Option<Va>> {
        if self.prologues.is_none() {
            self.prologues = Some(prologues(image, budget)?);
        }
        let sections = self.prologues.as_ref().unwrap();
        let Some(section) = image.section_at(rva) else {
            return Ok(None);
        };
        let delta = rva.0 - section.rva.0;
        let lookup = u64::from((sections.len().max(1) as u64).ilog2() + 1);
        budget.work(lookup)?;
        let Ok(index) = sections.binary_search_by_key(&section.rva, |&(key, _)| key) else {
            return Ok(None);
        };
        Ok(prologue_before(&sections[index].1, delta))
    }

    fn functions(
        &mut self,
        image: &PeView<'_>,
        exports: &ExportNames<'_>,
        budget: &mut Budget,
    ) -> Result<&[(Va, Vec<u8>)]> {
        if self.functions.is_none() {
            self.functions = Some(functions(image, exports, budget)?);
        }
        Ok(self.functions.as_deref().unwrap())
    }
}

/// Adds a line below a reference, the first one with room for all.
fn push_detail(lines: &mut Vec<String>, line: String, budget: &mut Budget) -> Result<()> {
    debug_assert!(lines.len() < DETAIL_LINES);
    budget.allocate(lines, DETAIL_LINES)?;
    lines.push(line);
    Ok(())
}

/// The last prologue that ends at or before `delta` bytes into its section.
fn prologue_before(prologues: &[(u32, Va)], delta: u32) -> Option<Va> {
    prologues
        .partition_point(|&(offset, _)| {
            (offset as usize).saturating_add(PROLOGUE.len()) <= delta as usize
        })
        .checked_sub(1)
        .map(|at| prologues[at].1)
}

fn prologues(image: &PeView<'_>, budget: &mut Budget) -> Result<Prologues> {
    let mut sections: Prologues = Vec::new();
    for_each_section_bytes(image, true, budget, |budget, va, bytes| {
        budget.work(bytes.len() as u64)?;
        let Some(rva) = image.va_to_rva(va) else {
            return Ok(());
        };
        let mut found = Vec::new();
        for offset in memchr::memmem::find_iter(bytes, PROLOGUE) {
            budget.push(&mut found, (offset as u32, Va(va.0 + offset as u64)))?;
        }
        if !found.is_empty() {
            budget.push(&mut sections, (rva, found))?;
        }
        Ok(())
    })?;
    budget.sort(sections.len())?;
    sort_moving_by_key(&mut sections, budget, |&(rva, _)| rva)?;
    Ok(sections)
}

fn functions(
    image: &PeView<'_>,
    exports: &ExportNames<'_>,
    budget: &mut Budget,
) -> Result<Vec<(Va, Vec<u8>)>> {
    let mut functions = Vec::new();
    for &(rva, _, name) in exports {
        // Every name is paid before the classification, also when it is data
        // or outside code.
        budget.work(classify_work(name))?;
        if classify_export_name(name) == ExportKind::Data {
            continue;
        }
        let va = Va(image.image_base().0 + u64::from(rva.0));
        if !in_code(image, va) {
            continue;
        }
        budget.work(name.len() as u64)?;
        budget.reserve(name.len() as u64)?;
        budget.push(&mut functions, (va, name.to_vec()))?;
    }
    budget.sort(functions.len())?;
    budgeted_sort(
        &mut functions,
        budget,
        |left: &(Va, Vec<u8>), right: &(Va, Vec<u8>)| {
            (left.1.len().min(right.1.len()) as u64).saturating_add(1)
        },
        |left, right| left.0.cmp(&right.0).then_with(|| left.1.cmp(&right.1)),
    )?;
    Ok(functions)
}

/// The owner line of a claim, before it is formatted.
enum OwnerLine {
    Function {
        start: Va,
        stub: Option<Va>,
    },
    Reached {
        start: Va,
        stub: Option<Va>,
    },
    /// The jump table at `table` holds the site and may end before it.
    ReachedInTable {
        start: Va,
        table: Va,
    },
    Disagree {
        first: Va,
        second: Va,
    },
    Probable {
        start: Va,
        flow: &'static str,
    },
    NotDetermined {
        quota: &'static str,
    },
}

fn owner_line(owner: OwnerClaim) -> Option<OwnerLine> {
    let stub = |link: Link| match link {
        Link::Flow => None,
        Link::FrameStub { handler } => Some(handler),
    };
    Some(match owner {
        OwnerClaim::Exclusive { start, link, .. } => OwnerLine::Function {
            start,
            stub: stub(link),
        },
        OwnerClaim::Reached {
            start,
            link: Link::Flow,
            gap: Gap::TableEnd { table },
            ..
        } => OwnerLine::ReachedInTable { start, table },
        OwnerClaim::Reached { start, link, .. } => OwnerLine::Reached {
            start,
            stub: stub(link),
        },
        OwnerClaim::Conflict { first, second, .. } => OwnerLine::Disagree { first, second },
        OwnerClaim::Probable {
            start, weakness, ..
        } => OwnerLine::Probable {
            start,
            flow: match weakness {
                Weakness::Greedy => "greedy flow",
                Weakness::Partial { .. } => "partial flow",
                Weakness::OpenPath { .. } => "flow with an open path",
                Weakness::Unreliable { .. } => "unreliable flow",
            },
        },
        OwnerClaim::NotAnalyzed { cause, .. } => OwnerLine::NotDetermined {
            quota: quota(cause),
        },
        OwnerClaim::NotRecovered { .. } | OwnerClaim::NotCode(_) => return None,
    })
}

/// What to add below the owner line when only a call or a jump says that a
/// function starts where the line names one.
fn called_start_line(owner: OwnerClaim) -> Option<&'static str> {
    match owner {
        OwnerClaim::Exclusive {
            strength: Strength::Caller,
            ..
        }
        | OwnerClaim::Reached {
            strength: Strength::Caller,
            ..
        }
        | OwnerClaim::Probable {
            strength: Strength::Caller,
            ..
        } => Some("only a call or a jump says a function starts there"),
        OwnerClaim::Conflict {
            strength: Strength::Caller,
            ..
        } => Some("only calls or jumps say that functions start there"),
        _ => None,
    }
}

/// The kind of quota that refused the work for a site.
pub(crate) fn quota(cause: Exhaustion) -> &'static str {
    match cause {
        // The dataflow never decides an owner, so its quota keeps the work
        // text instead of adding one.
        Exhaustion::Cfg(
            CfgResource::SessionWork
            | CfgResource::FlowWork
            | CfgResource::ParentWork
            | CfgResource::Dataflow,
        ) => "work budget",
        Exhaustion::Cfg(
            CfgResource::ParentMemory
            | CfgResource::TempMemory
            | CfgResource::RetainedMemory
            | CfgResource::LiveMemory,
        ) => "memory budget",
        Exhaustion::Cfg(CfgResource::Redecode) => "re-decode budget",
        Exhaustion::Cfg(
            CfgResource::Instructions
            | CfgResource::Blocks
            | CfgResource::Edges
            | CfgResource::Span
            | CfgResource::SingleFlow
            | CfgResource::RecoveryRounds
            | CfgResource::ExceptionDepth
            | CfgResource::BoundSearch
            | CfgResource::TableEntries
            | CfgResource::OverlapRepairs
            | CfgResource::BlockInstructions
            | CfgResource::OnEntries
            | CfgResource::AddressSearch,
        ) => "flow limit",
        Exhaustion::BatchFlows => "batch limit",
    }
}

impl OwnerLine {
    /// The largest [`Self::capacity`].
    const MAX_CAPACITY: u64 = 96;

    /// The capacity charged for the line, at least its length.
    fn capacity(&self) -> usize {
        match self {
            OwnerLine::Function { stub: None, .. } => 24,
            OwnerLine::Function { stub: Some(_), .. } => 72,
            OwnerLine::Reached { stub: None, .. } => 48,
            OwnerLine::Reached { stub: Some(_), .. } | OwnerLine::ReachedInTable { .. } => 96,
            OwnerLine::Disagree { .. } => 48,
            OwnerLine::Probable { .. } => 64,
            OwnerLine::NotDetermined { .. } => 48,
        }
    }

    fn render(&self, budget: &mut Budget) -> Result<String> {
        budgeted_format(budget, self.capacity(), || self.to_string())
    }
}

impl fmt::Display for OwnerLine {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            OwnerLine::Function { start, stub: None } => write!(f, "function 0x{:08x}", start.0),
            OwnerLine::Function {
                start,
                stub: Some(handler),
            } => write!(
                f,
                "function 0x{:08x}, in the stub of its exception frame at 0x{:08x}",
                start.0, handler.0
            ),
            OwnerLine::Reached { start, stub: None } => {
                write!(f, "reached from 0x{:08x}, not proven exclusive", start.0)
            }
            OwnerLine::Reached {
                start,
                stub: Some(handler),
            } => write!(
                f,
                "in the stub of an exception frame of 0x{:08x} at 0x{:08x}, not proven exclusive",
                start.0, handler.0
            ),
            OwnerLine::ReachedInTable { start, table } => write!(
                f,
                "reached from 0x{:08x}, not proven exclusive \
                 (the table at 0x{:08x} may end before it)",
                start.0, table.0
            ),
            OwnerLine::Disagree { first, second } => write!(
                f,
                "owners disagree (0x{:08x} or 0x{:08x})",
                first.0, second.0
            ),
            OwnerLine::Probable { start, flow } => {
                write!(f, "probably in 0x{:08x} ({flow}, not verified)", start.0)
            }
            OwnerLine::NotDetermined { quota } => write!(f, "owner not determined ({quota})"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::string_table::{BASE, RVA, image};
    use super::{
        OWNER_MEMORY, OWNER_WORK, OwnerLine, called_start_line, functions, owner_line,
        prologue_before, push_detail, write_detail,
    };
    use crate::cfg::{CfgResource, FlowStatus, PartialReason};
    use crate::claim::{Exclusion, Gap, Link, OwnerClaim, Stop, Weakness};
    use crate::locate::{Exhaustion, Place, Strength};
    use crate::{Budget, Limits, PeView, Rva, Va};

    #[test]
    fn every_export_name_is_paid_before_it_is_read() {
        let data = image(0x400);
        let view = PeView::parse(&data, &mut Budget::default()).unwrap();
        let listed = (Rva(RVA + 0x10), 0, b"Reader".as_slice());
        let resource = (Rva(RVA), 1, b"@Unit@TThing@".as_slice());
        let outside = (Rva(0x9000), 2, b"Outside$qqrv".as_slice());
        let find = |exports: &[_]| {
            let mut budget = Budget::default();
            let found = functions(&view, exports, &mut budget).unwrap();
            (found, budget.used().work)
        };
        let (alone, work_alone) = find(&[listed]);
        assert_eq!(
            alone,
            [(Va(BASE + u64::from(RVA) + 0x10), b"Reader".to_vec())]
        );
        let (all, work_all) = find(&[resource, listed, outside]);
        assert_eq!(all, alone);
        let paid = |name: &[u8]| 2 * name.len() as u64 + 1;
        assert_eq!(work_all - work_alone, paid(resource.2) + paid(outside.2));
        // A name that is not listed is refused when its reading is not paid.
        for entry in [resource, outside] {
            let limited = |work| {
                Budget::new(Limits {
                    work,
                    ..Limits::default()
                })
            };
            let exports = [entry];
            assert!(functions(&view, &exports, &mut limited(paid(entry.2) - 1)).is_err());
            let found = functions(&view, &exports, &mut limited(paid(entry.2))).unwrap();
            assert!(found.is_empty());
        }
    }

    #[test]
    fn prologue_must_end_before_the_queried_address() {
        let prologues = [(0xfd, Va(0x4010fd)), (0xfe, Va(0x4010fe))];
        assert_eq!(prologue_before(&prologues, 0x100), Some(Va(0x4010fd)));
        assert_eq!(prologue_before(&prologues, 0x101), Some(Va(0x4010fe)));
        assert_eq!(prologue_before(&prologues, 0xff), None);
    }

    const FLOWS: [&str; 4] = [
        "greedy flow",
        "partial flow",
        "flow with an open path",
        "unreliable flow",
    ];

    /// Every owner line, with `start` and `other` as its addresses.
    fn owner_lines(start: Va, other: Va) -> Vec<OwnerLine> {
        let mut lines = vec![
            OwnerLine::Function { start, stub: None },
            OwnerLine::Function {
                start,
                stub: Some(other),
            },
            OwnerLine::Reached { start, stub: None },
            OwnerLine::Reached {
                start,
                stub: Some(other),
            },
            OwnerLine::ReachedInTable {
                start,
                table: other,
            },
            OwnerLine::Disagree {
                first: start,
                second: other,
            },
        ];
        lines.extend(FLOWS.map(|flow| OwnerLine::Probable { start, flow }));
        lines.extend(EXHAUSTIONS.map(|cause| {
            owner_line(OwnerClaim::NotAnalyzed {
                cause,
                covered_by: Some(start),
            })
            .unwrap()
        }));
        lines
    }

    const EXHAUSTIONS: [Exhaustion; 17] = [
        Exhaustion::Cfg(CfgResource::SessionWork),
        Exhaustion::Cfg(CfgResource::FlowWork),
        Exhaustion::Cfg(CfgResource::ParentWork),
        Exhaustion::Cfg(CfgResource::ParentMemory),
        Exhaustion::Cfg(CfgResource::TempMemory),
        Exhaustion::Cfg(CfgResource::RetainedMemory),
        Exhaustion::Cfg(CfgResource::LiveMemory),
        Exhaustion::Cfg(CfgResource::Redecode),
        Exhaustion::Cfg(CfgResource::Instructions),
        Exhaustion::Cfg(CfgResource::Blocks),
        Exhaustion::Cfg(CfgResource::Edges),
        Exhaustion::Cfg(CfgResource::Span),
        Exhaustion::Cfg(CfgResource::SingleFlow),
        Exhaustion::Cfg(CfgResource::RecoveryRounds),
        Exhaustion::Cfg(CfgResource::ExceptionDepth),
        Exhaustion::BatchFlows,
        Exhaustion::Cfg(CfgResource::Dataflow),
    ];

    #[test]
    fn a_site_not_analyzed_names_the_kind_of_quota() {
        let lines: Vec<String> = EXHAUSTIONS
            .map(|cause| {
                let claim = OwnerClaim::NotAnalyzed {
                    cause,
                    covered_by: None,
                };
                owner_line(claim).unwrap().to_string()
            })
            .into();
        let quota = |at: usize| lines[at].strip_prefix("owner not determined (").unwrap();
        for at in 0..3 {
            assert_eq!(quota(at), "work budget)");
        }
        for at in 3..7 {
            assert_eq!(quota(at), "memory budget)");
        }
        assert_eq!(quota(7), "re-decode budget)");
        for at in 8..15 {
            assert_eq!(quota(at), "flow limit)");
        }
        assert_eq!(quota(15), "batch limit)");
        assert_eq!(quota(16), "work budget)");
    }

    /// What one owner line costs when the reference has no other line, so the
    /// owner line also pays for the vector of lines.
    fn cost(line: &OwnerLine) -> (u64, u64) {
        let mut budget = Budget::default();
        let mut lines = Vec::new();
        let rendered = line.render(&mut budget).unwrap();
        assert!(rendered.len() <= line.capacity(), "{rendered}");
        assert!(line.capacity() as u64 <= OwnerLine::MAX_CAPACITY);
        push_detail(&mut lines, rendered, &mut budget).unwrap();
        let mut out = Vec::new();
        write_detail(&mut out, &mut budget, &lines[0]).unwrap();
        let used = budget.used();
        (used.work, used.memory_bytes)
    }

    #[test]
    fn every_owner_line_costs_no_more_than_its_bound() {
        // The widest addresses, the narrowest, and a deterministic spread of
        // others in between.
        let mut seed = 0x9e37_79b9_u32;
        let mut pairs = vec![(0, 0), (u32::MAX, u32::MAX), (0x0040_1000, u32::MAX)];
        for _ in 0..256 {
            seed ^= seed << 13;
            seed ^= seed >> 17;
            seed ^= seed << 5;
            pairs.push((seed, seed.rotate_left(16)));
        }
        for (start, other) in pairs {
            for line in owner_lines(Va(u64::from(start)), Va(u64::from(other))) {
                let (work, memory) = cost(&line);
                assert!(
                    work <= OWNER_WORK && memory <= OWNER_MEMORY,
                    "{line} costs {work} work and {memory} bytes"
                );
            }
        }
    }

    /// The line below an owner that only a call or a jump gives takes the
    /// place of the prologue line, and costs no more than it.
    #[test]
    fn only_an_owner_that_a_call_alone_gives_has_a_second_line() {
        let (start, other) = (Va(0x0040_1000), Va(0x0040_1080));
        let claims = |strength| {
            [
                OwnerClaim::Exclusive {
                    start,
                    strength,
                    link: Link::Flow,
                    by: Exclusion::Window,
                },
                OwnerClaim::Reached {
                    start,
                    strength,
                    link: Link::Flow,
                    gap: Gap::Window { farthest: other },
                },
                OwnerClaim::Probable {
                    start,
                    strength,
                    weakness: Weakness::Greedy,
                    examined: 1,
                    stop: Stop::Span,
                },
                OwnerClaim::Conflict {
                    first: start,
                    second: other,
                    strength,
                    reached: 2,
                },
            ]
        };
        let [one, two, three, conflict] = claims(Strength::Caller).map(called_start_line);
        let single = "only a call or a jump says a function starts there";
        assert_eq!([one, two, three], [Some(single); 3]);
        assert_eq!(
            conflict,
            Some("only calls or jumps say that functions start there")
        );
        for strength in [Strength::Weak, Strength::Medium, Strength::Strong] {
            assert_eq!(claims(strength).map(called_start_line), [None; 4]);
        }
        let prologue = format!(
            "nearest prologue 0x{:08x}, not checked to reach it",
            u32::MAX
        );
        for line in [single, conflict.unwrap()] {
            assert!(line.len() <= prologue.len(), "{line}");
        }
    }

    /// The line of each owner claim, so that no level reads as another.
    #[test]
    fn every_owner_claim_has_its_own_line() {
        let (start, other) = (Va(0x0040_1000), Va(0x0040_1080));
        let stub = Link::FrameStub { handler: other };
        let gap = Gap::Window { farthest: other };
        let partial = FlowStatus::Partial(PartialReason::UnresolvedTarget);
        let probable = |weakness| OwnerClaim::Probable {
            start,
            strength: Strength::Weak,
            weakness,
            examined: 1,
            stop: Stop::Span,
        };
        let cases = [
            (
                OwnerClaim::Exclusive {
                    start,
                    strength: Strength::Weak,
                    link: Link::Flow,
                    by: Exclusion::Window,
                },
                "function 0x00401000",
            ),
            (
                OwnerClaim::Exclusive {
                    start,
                    strength: Strength::Strong,
                    link: stub,
                    by: Exclusion::Window,
                },
                "function 0x00401000, in the stub of its exception frame at 0x00401080",
            ),
            (
                OwnerClaim::Reached {
                    start,
                    strength: Strength::Weak,
                    link: Link::Flow,
                    gap,
                },
                "reached from 0x00401000, not proven exclusive",
            ),
            (
                OwnerClaim::Reached {
                    start,
                    strength: Strength::Medium,
                    link: stub,
                    gap,
                },
                "in the stub of an exception frame of 0x00401000 at 0x00401080, not proven exclusive",
            ),
            (
                OwnerClaim::Reached {
                    start,
                    strength: Strength::Weak,
                    link: Link::Flow,
                    gap: Gap::TableEnd { table: other },
                },
                "reached from 0x00401000, not proven exclusive \
                 (the table at 0x00401080 may end before it)",
            ),
            (
                OwnerClaim::Conflict {
                    first: start,
                    second: other,
                    strength: Strength::Weak,
                    reached: 2,
                },
                "owners disagree (0x00401000 or 0x00401080)",
            ),
            (
                probable(Weakness::Greedy),
                "probably in 0x00401000 (greedy flow, not verified)",
            ),
            (
                probable(Weakness::Partial { status: partial }),
                "probably in 0x00401000 (partial flow, not verified)",
            ),
            (
                probable(Weakness::OpenPath { edge: None }),
                "probably in 0x00401000 (flow with an open path, not verified)",
            ),
            (
                probable(Weakness::Unreliable {
                    status: FlowStatus::Complete,
                }),
                "probably in 0x00401000 (unreliable flow, not verified)",
            ),
            (
                OwnerClaim::NotAnalyzed {
                    cause: Exhaustion::Cfg(CfgResource::SessionWork),
                    covered_by: Some(start),
                },
                "owner not determined (work budget)",
            ),
        ];
        for (claim, line) in cases {
            assert_eq!(owner_line(claim).unwrap().to_string(), line, "{claim:?}");
        }
        // Without a holder the nearest prologue is the only line, as in the
        // Python reference without a decoder.
        let not_recovered = OwnerClaim::NotRecovered {
            nearest: Some(start),
            limit: None,
            examined: 1,
            stop: Stop::Span,
        };
        assert!(owner_line(not_recovered).is_none());
        assert!(owner_line(OwnerClaim::NotCode(Place::OutsideImage)).is_none());
    }
}
