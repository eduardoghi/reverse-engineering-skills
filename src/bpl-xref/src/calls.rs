//! The `calls` command, the direct branches and relocated pointers that lead
//! to each target.
//!
//! The sites come from the byte scan of [`crate::sites`] and from the
//! reference index, the same set as the Python reference. Whether an
//! instruction starts at a branch site and which function holds each site are
//! claims of one [`Analysis`] session, asked once for the sites of every
//! target, deduplicated and in ascending order. A branch site is printed
//! plain when an exact flow confirms that it starts an instruction, marked
//! `?` when nothing confirms it, and left out only when the claim proves it
//! inside another instruction or table
//! ([`crate::claim::SiteClaim::is_omitted`]). A pointer in code is printed
//! plain when an exact flow confirms an instruction whose operand field at
//! the site encodes the target ([`crate::claim::OperandClaim`]), marked `?`
//! otherwise, and never left out. A pointer outside code stays plain. The
//! owner line follows the owner axis ([`crate::owner_text`]).
//!
//! The scan, the pointer lookup and the attribution are charged to the
//! parent budget of the session. A quota that stops the enumeration and one
//! that stops the attribution are reported apart in [`CallsReport::summary`],
//! and a site that a quota left unattributed is printed as such, never
//! dropped.

use std::io::Write;

use crate::analysis::{
    Analysis, AnalysisError, Attribution, BranchSite, Enumeration, OperandSite, WorkSummary,
};
use crate::cfg::{CfgError, CfgLimits, CfgResource};
use crate::claim::{AddressClaim, OperandClaim, SiteAxis, SiteLevel};
use crate::commands::{DescribeContext, budgeted_format, write_line};
use crate::locate::Exhaustion;
use crate::owner_text::{NOT_DETERMINED, OwnerLine, OwnerText, owner_text};
use crate::sites::{DirectSite, parent_exhaustion, scan_direct_sites};
use crate::strings::{export_names_by_rva, repr_with_budget};
use crate::symbols::{ExportTarget, TableIssue, TableState};
use crate::xref::ReferenceSource;
use crate::{Budget, Error, PeView, Va};

/// Options of [`run_calls`].
#[derive(Clone, Copy, Debug, Default)]
pub struct CallsOptions {
    /// Limits of the CFG session, `CfgLimits::for_budget` of what the
    /// parent has left when `None`.
    pub session_limits: Option<CfgLimits>,
}

/// Which enumeration of sites a quota stopped.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StoppedScan {
    /// The byte scan for direct branches.
    Branches,
    /// The reference index or its lookup of the targets.
    Pointers,
}

/// What `calls` reports besides its output.
#[derive(Clone, Debug)]
pub struct CallsReport {
    /// The enumeration and the attribution of the distinct sites, branches
    /// and pointers, on both axes.
    pub summary: WorkSummary,
    pub stopped_scan: Option<StoppedScan>,
    pub relocations: Option<(TableState, Vec<(TableIssue, u64)>)>,
    pub exports: TableState,
    pub export_issues: Vec<(TableIssue, u64)>,
}

#[derive(Debug)]
pub enum CallsError {
    /// An argument is neither a hex address nor an export name. The text is
    /// the argument as Python `repr` writes it.
    Unknown(String),
    Error(Error),
    /// A flow query failed for a reason other than a quota.
    Flow(CfgError),
}

impl From<Error> for CallsError {
    fn from(error: Error) -> Self {
        Self::Error(error)
    }
}

/// An integer as Python `int(text, 16)` reads it, of any size.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HexInt {
    pub negative: bool,
    /// Lowercase hex digits without leading zeros, `0` for zero.
    pub digits: String,
}

impl HexInt {
    /// The value, when it is not negative and fits in 64 bits.
    pub fn address(&self) -> Option<u64> {
        if self.negative && self.digits != "0" || self.digits.len() > 16 {
            return None;
        }
        u64::from_str_radix(&self.digits, 16).ok()
    }

    /// The value as Python `f"0x{value:08x}"` writes it, the sign inside the
    /// zero padding.
    pub fn python_text(&self) -> String {
        if self.negative && self.digits != "0" {
            format!("0x-{:0>7}", self.digits)
        } else {
            format!("0x{:0>8}", self.digits)
        }
    }
}

/// The value of `text` as Python `int(text, 16)` reads it. Surrounding
/// whitespace, a sign, a `0x` prefix and single underscores between digits
/// are allowed.
pub fn parse_hex_int(text: &str) -> Option<HexInt> {
    let text = text.trim();
    let (negative, text) = match text.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, text.strip_prefix('+').unwrap_or(text)),
    };
    let text = text
        .strip_prefix("0x")
        .or_else(|| text.strip_prefix("0X"))
        .map(|rest| rest.strip_prefix('_').unwrap_or(rest))
        .unwrap_or(text);
    if text.is_empty() || text.starts_with('_') || text.ends_with('_') || text.contains("__") {
        return None;
    }
    if !text.chars().all(|c| c == '_' || c.is_ascii_hexdigit()) {
        return None;
    }
    let digits: String = text
        .chars()
        .filter(|&c| c != '_')
        .skip_while(|&c| c == '0')
        .map(|c| c.to_ascii_lowercase())
        .collect();
    let digits = if digits.is_empty() {
        "0".to_owned()
    } else {
        digits
    };
    Some(HexInt { negative, digits })
}

/// The value of `text` as Python `int(text, 16)` reads it, when it is not
/// negative and fits in 64 bits.
pub fn parse_hex_address(text: &str) -> Option<u64> {
    parse_hex_int(text)?.address()
}

/// A target of the command. A hex value that is negative or above 64 bits
/// has no site, and keeps the text of the reference.
#[derive(Clone, Debug, Eq, PartialEq)]
enum Target {
    Address(Va),
    Beyond(String),
}

/// The line after the sites of a target (`listed`) or in place of them when
/// a quota stopped the enumeration, naming the quota as the enumeration line
/// of the work summary does. The scan and the index stop only on the parent
/// work or memory.
fn stopped_line(listed: bool, cause: Exhaustion) -> &'static str {
    use CfgResource::{ParentMemory, ParentWork};
    match (listed, cause) {
        (true, Exhaustion::Cfg(ParentWork)) => {
            "    more references may exist, a quota stopped the search (work budget)"
        }
        (true, Exhaustion::Cfg(ParentMemory)) => {
            "    more references may exist, a quota stopped the search (memory budget)"
        }
        (true, _) => "    more references may exist, a quota stopped the search",
        (false, Exhaustion::Cfg(ParentWork)) => {
            "    no references found before a quota stopped the search (work budget)"
        }
        (false, Exhaustion::Cfg(ParentMemory)) => {
            "    no references found before a quota stopped the search (memory budget)"
        }
        (false, _) => "    no references found before a quota stopped the search",
    }
}

const NO_REFERENCES: &str =
    "    no references (it may only be reached through a register or a table built at run time)";

/// A site of one target and the claim that decides how it is printed.
#[derive(Clone, Copy)]
struct Reference {
    target: Va,
    site: Va,
    /// The branch form, or `None` for a pointer.
    branch: Option<usize>,
    claim: usize,
}

/// Runs `calls` for the targets named by `args`, hex addresses or export
/// names, in their order and without repetition.
pub fn run_calls<W: Write>(
    out: &mut W,
    image: &PeView<'_>,
    args: &[String],
    options: CallsOptions,
    budget: &mut Budget,
) -> Result<CallsReport, CallsError> {
    let mut analysis = match options.session_limits {
        Some(limits) => Analysis::with_session_limits(image, budget, limits),
        None => Analysis::new(image, budget),
    };
    // A hex address wins over an export of the same name, as in the Python
    // reference.
    let mut targets: Vec<Target> = Vec::new();
    for arg in args {
        let (exports, budget) = analysis.exports_with_budget()?;
        budget.work((arg.len() as u64).saturating_add(1))?;
        let target = match parse_hex_int(arg) {
            Some(value) => match value.address() {
                Some(address) => Target::Address(Va(address)),
                None => Target::Beyond(budgeted_format(budget, arg.len() + 4, || {
                    value.python_text()
                })?),
            },
            None => {
                let rva = match exports.by_name(arg.as_bytes(), budget)? {
                    Some(name) => match exports.by_ordinal(name.ordinal) {
                        Some(ExportTarget::Address(rva) | ExportTarget::Invalid(rva)) => Some(rva),
                        _ => None,
                    },
                    None => None,
                };
                match rva {
                    Some(rva) => Target::Address(Va(image.image_base().0 + u64::from(rva.0))),
                    None => return Err(CallsError::Unknown(repr_with_budget(arg, budget)?)),
                }
            }
        };
        budget.work(targets.len() as u64)?;
        if !targets.contains(&target) {
            budget.push(&mut targets, target)?;
        }
    }
    let (exports, budget) = analysis.exports_with_budget()?;
    let export_state = exports.status().state();
    let export_issues = exports.status().issues().collect::<Vec<_>>();
    let export_names = export_names_by_rva(exports, budget)?;
    let mut sorted: Vec<Va> = Vec::new();
    budget.allocate(&mut sorted, targets.len())?;
    sorted.extend(targets.iter().filter_map(|target| match target {
        Target::Address(va) => Some(*va),
        Target::Beyond(_) => None,
    }));
    budget.sort(sorted.len())?;
    sorted.sort_unstable();

    // The structural lines come first, so that the output can still be
    // written after a quota stops the enumeration.
    let context = DescribeContext::new(image, &export_names, analysis.budget())?;
    drop(export_names);

    // The enumeration scans the branches, then looks up the pointers.
    let scan = scan_direct_sites(image, &sorted, analysis.budget())?;
    let mut stopped = scan
        .stopped
        .map(|stop| (StoppedScan::Branches, stop.reached, stop.cause));
    let mut relocations = None;
    let mut no_relocations = false;
    let pointers = match analysis.references() {
        Ok((index, budget)) => {
            relocations = Some((
                index.status().state(),
                index.status().issues().collect::<Vec<_>>(),
            ));
            no_relocations = index.source() == ReferenceSource::CodeScan;
            index.references(image, &sorted, budget)
        }
        Err(error) => Err(error),
    };
    let pointers = match pointers {
        Ok(pointers) => pointers,
        Err(error) => {
            let cause = parent_exhaustion(&error).ok_or(error)?;
            stopped.get_or_insert((StoppedScan::Pointers, None, cause));
            Vec::new()
        }
    };

    // Attribution, in one session for the sites of every target.
    let budget = analysis.budget();
    let mut branches: Vec<BranchSite> = Vec::new();
    budget.allocate(&mut branches, scan.sites.len())?;
    branches.extend(scan.sites.iter().map(|site| BranchSite {
        site: site.site,
        target: site.target,
    }));
    let mut operands: Vec<OperandSite> = Vec::new();
    budget.allocate(&mut operands, pointers.len())?;
    operands.extend(
        pointers
            .iter()
            .map(|&(site, target)| OperandSite { site, target }),
    );
    let branch_claims = match analysis.branch_claims(&branches) {
        Ok(claims) => claims,
        Err(error) => analysis.refused(&branches, refusal(error)?)?,
    };
    let operand_claims = match analysis.operand_claims(&operands) {
        Ok(claims) => claims,
        Err(error) => analysis.refused(&operands, refusal(error)?)?,
    };
    let attribution = join(&branch_claims.attribution, &operand_claims.attribution);
    drop((branches, operands));

    // Each target with its sites in ascending order, a branch before a
    // pointer at the same address, as the stable sort of the reference.
    let budget = analysis.budget();
    let mut references: Vec<Reference> = Vec::new();
    budget.allocate(&mut references, scan.sites.len() + pointers.len())?;
    for (at, site) in scan.sites.iter().enumerate() {
        if branch_claims.claims[at].site.is_omitted() {
            continue;
        }
        references.push(Reference {
            target: site.target,
            site: site.site,
            branch: Some(at),
            claim: at,
        });
    }
    for (at, &(site, target)) in pointers.iter().enumerate() {
        references.push(Reference {
            target,
            site,
            branch: None,
            claim: at,
        });
    }
    budget.sort(references.len())?;
    references.sort_unstable_by_key(|reference| {
        (reference.target, reference.site, reference.branch.is_none())
    });

    let enumeration = match stopped {
        Some((_, reached, cause)) => Enumeration::Interrupted {
            sites: (scan.sites.len() + pointers.len()) as u64,
            reached,
            cause,
        },
        None => Enumeration::Complete {
            sites: (scan.sites.len() + pointers.len()) as u64,
        },
    };
    let mut printer = Printer {
        image,
        context: &context,
        sites: &scan.sites,
        branch_claims: &branch_claims.claims,
        operand_claims: &operand_claims.claims,
        marked: false,
        marked_pointer: false,
    };
    if no_relocations {
        write_line(
            out,
            budget,
            "no relocation table: pointers are matching values in code, some may be unrelated numbers",
        )?;
    }
    for target in &targets {
        let target = match target {
            Target::Address(va) => *va,
            Target::Beyond(text) => {
                write_line(out, budget, text)?;
                write_line(out, budget, NO_REFERENCES)?;
                continue;
            }
        };
        let line = budgeted_format(budget, 16, || format!("0x{:08x}", target.0))?;
        write_line(out, budget, &line)?;
        let first = references.partition_point(|reference| reference.target < target);
        let mine = references[first..]
            .iter()
            .take_while(|reference| reference.target == target);
        let mut any = false;
        for reference in mine {
            any = true;
            printer.reference(out, budget, reference)?;
        }
        match stopped {
            Some((_, _, cause)) => write_line(out, budget, stopped_line(any, cause))?,
            None if !any => write_line(out, budget, NO_REFERENCES)?,
            None => {}
        }
    }
    if printer.marked {
        write_line(
            out,
            budget,
            "a call or jump marked ? was found in the bytes only, since no complete flow of its function confirms an instruction there, so it may be part of another instruction",
        )?;
    }
    if printer.marked_pointer {
        write_line(
            out,
            budget,
            "a ptr marked ? lies in code where no complete flow confirms an instruction whose operand holds the address, so it may be data or part of another instruction",
        )?;
    }
    Ok(CallsReport {
        summary: WorkSummary {
            enumeration,
            attribution,
            sites: true,
        },
        stopped_scan: stopped.map(|(scan, _, _)| scan),
        relocations,
        exports: export_state,
        export_issues,
    })
}

/// The quota of a claim query that the parent refused before or between
/// its batches, which leaves every site in place, unattributed.
fn refusal(error: AnalysisError) -> Result<Exhaustion, CallsError> {
    match error {
        AnalysisError::Flow(error) => Err(CallsError::Flow(error)),
        AnalysisError::Index(error) => Ok(parent_exhaustion(&error).ok_or(error)?),
    }
}

/// The counts of both queries on both axes, with the first refusal in
/// ascending order of address. A pointer is never omitted, so the omitted
/// sites are branches only.
fn join(branches: &Attribution, pointers: &Attribution) -> Attribution {
    let (a, b) = (&branches.owners, &pointers.owners);
    let mut owners = *a;
    owners.exclusive.flow += b.exclusive.flow;
    owners.exclusive.frame_stub += b.exclusive.frame_stub;
    owners.reached.flow += b.reached.flow;
    owners.reached.frame_stub += b.reached.frame_stub;
    owners.conflict += b.conflict;
    owners.probable += b.probable;
    owners.not_recovered += b.not_recovered;
    owners.not_analyzed += b.not_analyzed;
    owners.not_code += b.not_code;
    let (a, b) = (&branches.sites, &pointers.sites);
    let mut sites = *a;
    sites.confirmed.flow += b.confirmed.flow;
    sites.confirmed.frame_stub += b.confirmed.frame_stub;
    sites.omitted += b.omitted;
    sites.unverified += b.unverified;
    sites.not_analyzed += b.not_analyzed;
    sites.not_code += b.not_code;
    let first_refusal = match (branches.first_refusal, pointers.first_refusal) {
        (Some(x), Some(y)) => Some(if y.site < x.site { y } else { x }),
        (x, y) => x.or(y),
    };
    Attribution {
        owners,
        sites,
        first_refusal,
    }
}

struct Printer<'p, 'i> {
    image: &'p PeView<'i>,
    context: &'p DescribeContext,
    sites: &'p [DirectSite],
    branch_claims: &'p [AddressClaim],
    operand_claims: &'p [AddressClaim<OperandClaim>],
    /// Whether a branch site is marked.
    marked: bool,
    /// Whether a pointer is marked.
    marked_pointer: bool,
}

impl Printer<'_, '_> {
    fn reference<W: Write>(
        &mut self,
        out: &mut W,
        budget: &mut Budget,
        reference: &Reference,
    ) -> Result<(), CallsError> {
        let (kind, mark, owner) = match reference.branch {
            Some(at) => {
                let claim = &self.branch_claims[reference.claim];
                let form = self.sites[at].form;
                let marked = !matches!(claim.site.level(), SiteLevel::Confirmed { .. });
                self.marked |= marked;
                (form.mnemonic(), if marked { "?" } else { "" }, claim.owner)
            }
            None => {
                let claim = &self.operand_claims[reference.claim];
                // A pointer outside code is data that the relocation or the
                // matching value shows, with no instruction to confirm.
                let marked = !matches!(
                    claim.site.level(),
                    SiteLevel::Confirmed { .. } | SiteLevel::NotCode
                );
                self.marked_pointer |= marked;
                ("ptr", if marked { "?" } else { "" }, claim.owner)
            }
        };
        let line = budgeted_format(budget, 32, || {
            format!("    {kind}{mark} 0x{:08x}", reference.site.0)
        })?;
        write_line(out, budget, &line)?;
        let site = reference.site;
        if let Some(line) = DescribeContext::section_line(self.image, site, budget)? {
            return self.detail(out, budget, &line);
        }
        match owner_text(&owner) {
            OwnerText::Line(line) => {
                let line = budgeted_format(budget, OwnerLine::CAPACITY, || line.render())?;
                self.detail(out, budget, &line)?;
            }
            OwnerText::NotDetermined => {
                self.detail(out, budget, NOT_DETERMINED)?;
                self.prologue(out, budget, site)?;
            }
            OwnerText::NearestPrologue => self.prologue(out, budget, site)?,
        }
        let mut lines = Vec::new();
        self.context.export_lines(site, budget, &mut lines)?;
        for line in lines {
            self.detail(out, budget, &line)?;
        }
        Ok(())
    }

    fn prologue<W: Write>(
        &self,
        out: &mut W,
        budget: &mut Budget,
        site: Va,
    ) -> Result<(), CallsError> {
        if let Some(line) = self.context.prologue_line(self.image, site, budget)? {
            self.detail(out, budget, &line)?;
        }
        Ok(())
    }

    fn detail<W: Write>(
        &self,
        out: &mut W,
        budget: &mut Budget,
        line: &str,
    ) -> Result<(), CallsError> {
        let capacity = line.len().saturating_add(8);
        let rendered = budgeted_format(budget, capacity, || format!("        {line}"))?;
        write_line(out, budget, &rendered)?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The memory budget can stop the generated images only before any site
    /// is listed, so the line after listed sites is checked here for both
    /// quotas.
    #[test]
    fn a_stopped_line_names_its_quota() {
        let work = Exhaustion::Cfg(CfgResource::ParentWork);
        let memory = Exhaustion::Cfg(CfgResource::ParentMemory);
        for (listed, cause, quota) in [
            (true, work, "(work budget)"),
            (true, memory, "(memory budget)"),
            (false, work, "(work budget)"),
            (false, memory, "(memory budget)"),
        ] {
            let line = stopped_line(listed, cause);
            assert!(line.ends_with(quota), "{line}");
            assert_eq!(line.starts_with("    more references may exist"), listed);
        }
        assert!(!stopped_line(true, Exhaustion::BatchFlows).contains("budget"));
    }
}
