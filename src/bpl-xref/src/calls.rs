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
//! lines below a site are those of `str` ([`crate::commands::Describer`]),
//! with the owner line that the owner axis of its claim allows.
//!
//! The scan, the pointer lookup and the attribution are charged to the
//! parent budget of the session. A quota that stops the enumeration and one
//! that stops the attribution are reported apart in [`CallsReport::summary`],
//! and a site that a quota left unattributed is printed as such, never
//! dropped.

use std::io::{self, Write};

use crate::analysis::{
    Analysis, AnalysisError, Attribution, BranchSite, Enumeration, OperandSite, WorkSummary,
    unowned_claims,
};
use crate::cfg::{CfgError, CfgLimits, CfgResource};
use crate::claim::{AddressClaim, OperandClaim, OwnerClaim, Reclaimable, SiteAxis, SiteLevel};
use crate::commands::{Describer, budgeted_format, quota, write_detail, write_line};
use crate::locate::Exhaustion;
use crate::sites::{DirectSite, parent_exhaustion, scan_direct_sites};
use crate::sorting::sort_by_key;
use crate::strings::{export_names_by_rva, repr_with_budget};
use crate::symbols::{ExportTarget, TableIssue, TableState};
use crate::xref::ReferenceSource;
use crate::{Budget, Counters, Error, FileTables, PeView, Va};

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
    /// `argument`, as Python `repr` writes it, is neither a hex address nor
    /// one of the export names in `tables`.
    Unknown {
        argument: String,
        tables: Box<FileTables>,
    },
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
                    Some(name) => {
                        budget.work(exports.ordinal_work())?;
                        match exports.by_ordinal(name.ordinal) {
                            Some(ExportTarget::Address(rva) | ExportTarget::Invalid(rva)) => {
                                Some(rva)
                            }
                            _ => None,
                        }
                    }
                    None => None,
                };
                match rva {
                    Some(rva) => Target::Address(Va(image.image_base().0 + u64::from(rva.0))),
                    None => {
                        return Err(CallsError::Unknown {
                            argument: repr_with_budget(arg, budget)?,
                            tables: Box::new(analysis.tables_read()),
                        });
                    }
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
    sort_by_key(&mut sorted, budget, |&item| item)?;

    // The structural lines come first, so that the output can still be
    // written after a quota stops the enumeration.
    let mut describer = Describer::built(image, &export_names, analysis.budget())?;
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
    let mut branch_claims = match analysis.first_branch_claims(&branches) {
        Ok(claims) => claims,
        Err(error) => analysis.refused(&branches, refusal(error)?)?,
    };
    let mut operand_claims = match analysis.first_operand_claims(&operands) {
        Ok(claims) => claims,
        Err(error) => analysis.refused(&operands, refusal(error)?)?,
    };
    // Each target with its sites in ascending order, a branch before a
    // pointer at the same address, as the stable sort of the reference. The
    // second examination omits no site and reads none that the first one
    // omits, so the sites listed are those of the first one.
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
    sort_by_key(&mut references, budget, |reference| {
        (reference.target, reference.site, reference.branch.is_none())
    })?;

    let mut printer = Printer {
        image,
        describer: &mut describer,
        sites: &scan.sites,
        targets: &targets,
        references: &references,
        stopped: stopped.map(|(_, _, cause)| cause),
        no_relocations,
        as_cut: false,
    };

    // The second examination takes from the same quota as what the first
    // answers still have to print, so their whole text is counted and paid
    // before it starts, with every address without an owner written as not
    // analyzed, which it prints when a quota keeps it from being examined.
    // Without room for that, there is no examination and the text is that of
    // the first answers, whose unowned addresses claim nothing. The summary
    // and the notes still say of the ones with a start left out that they are
    // not analyzed. The end that a note gets for that is not charged, since
    // it is short and written at most once per note.
    let mut paid: Option<Counters> = None;
    let mut halted: Option<Exhaustion> = None;
    if unowned_claims(&branch_claims) + unowned_claims(&operand_claims) > 0 {
        let mut trial = analysis.budget().trial();
        printer.as_cut = true;
        let written = printer.write(
            &mut io::sink(),
            &mut trial,
            &branch_claims.claims,
            &operand_claims.claims,
        );
        printer.as_cut = false;
        match written {
            Ok(()) => {
                analysis.budget().charge_trial(&trial)?;
                let mut used = trial.used();
                analysis
                    .reclaim(
                        &branches,
                        &mut branch_claims,
                        |claim| claim,
                        None,
                        |budget, positions, claim| {
                            pay(budget, &mut used, positions, |budget, at| {
                                printer.branch(&mut io::sink(), budget, at, &claim)
                            })
                        },
                    )
                    .and_then(|_| {
                        analysis.reclaim(
                            &operands,
                            &mut operand_claims,
                            |claim| claim,
                            None,
                            |budget, positions, claim| {
                                pay(budget, &mut used, positions, |budget, at| {
                                    printer.pointer(&mut io::sink(), budget, pointers[at].0, &claim)
                                })
                            },
                        )
                    })
                    .map_err(flow_error)?;
                paid = Some(used);
            }
            Err(CallsError::Error(error)) => {
                halted = Some(parent_exhaustion(&error).ok_or(error)?);
            }
            Err(error) => return Err(error),
        }
    }

    match paid {
        Some(used) => printer.write(
            out,
            &mut Budget::of(used),
            &branch_claims.claims,
            &operand_claims.claims,
        )?,
        None => {
            let budget = analysis.budget();
            let marked =
                printer.lines(out, budget, &branch_claims.claims, &operand_claims.claims)?;
            let (notes, failed) = pay_notes(budget, marked);
            // The second examination that the quota left no room for comes
            // before the notes, which say what it counts.
            if let Some(cause) = halted {
                analysis
                    .reclaim(
                        &branches,
                        &mut branch_claims,
                        |claim| claim,
                        Some(cause),
                        |_, _, _| Ok(()),
                    )
                    .and_then(|_| {
                        analysis.reclaim(
                            &operands,
                            &mut operand_claims,
                            |claim| claim,
                            Some(cause),
                            |_, _, _| Ok(()),
                        )
                    })
                    .map_err(flow_error)?;
            }
            printer.notes(out, notes, &branch_claims.claims, &operand_claims.claims)?;
            failed?;
        }
    }
    let attribution = join(&branch_claims.attribution, &operand_claims.attribution);
    drop((branches, operands));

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

fn flow_error(error: AnalysisError) -> CallsError {
    match error {
        AnalysisError::Index(error) => CallsError::Error(error),
        AnalysisError::Flow(error) => CallsError::Flow(error),
    }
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
    describer: &'p mut Describer,
    sites: &'p [DirectSite],
    targets: &'p [Target],
    references: &'p [Reference],
    /// The quota that stopped the enumeration.
    stopped: Option<Exhaustion>,
    no_relocations: bool,
    /// Writes every claim without an owner as one that a quota cut, which
    /// costs no less than any line that the second examination leaves it with.
    as_cut: bool,
}

impl Printer<'_, '_> {
    /// Writes the whole answer from the claims of the two scans.
    fn write<W: Write>(
        &mut self,
        out: &mut W,
        budget: &mut Budget,
        branch_claims: &[AddressClaim],
        operand_claims: &[AddressClaim<OperandClaim>],
    ) -> Result<(), CallsError> {
        let marked = self.lines(out, budget, branch_claims, operand_claims)?;
        let (notes, failed) = pay_notes(budget, marked);
        self.notes(out, notes, branch_claims, operand_claims)?;
        failed
    }

    /// Writes the answer up to its notes, and says whether a branch and a
    /// pointer are marked.
    fn lines<W: Write>(
        &mut self,
        out: &mut W,
        budget: &mut Budget,
        branch_claims: &[AddressClaim],
        operand_claims: &[AddressClaim<OperandClaim>],
    ) -> Result<[bool; 2], CallsError> {
        if self.no_relocations {
            write_line(
                out,
                budget,
                "no relocation table: pointers are matching values in code, some may be unrelated numbers",
            )?;
        }
        let (mut marked, mut marked_pointer) = (false, false);
        for target in self.targets {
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
            let references = self.references;
            let first = references.partition_point(|reference| reference.target < target);
            let mine = references[first..]
                .iter()
                .take_while(|reference| reference.target == target);
            let mut any = false;
            for reference in mine {
                any = true;
                match reference.branch {
                    Some(_) => {
                        let claim = &branch_claims[reference.claim];
                        marked |= self.branch(out, budget, reference.claim, claim)?;
                    }
                    None => {
                        let claim = &operand_claims[reference.claim];
                        marked_pointer |= self.pointer(out, budget, reference.site, claim)?;
                    }
                }
            }
            match self.stopped {
                Some(cause) => write_line(out, budget, stopped_line(any, cause))?,
                None if !any => write_line(out, budget, NO_REFERENCES)?,
                None => {}
            }
        }
        Ok([marked, marked_pointer])
    }

    /// Writes the notes of the marked branches and pointers that `paid` says,
    /// each with the quota that kept one of its marked sites from being
    /// checked.
    fn notes<W: Write>(
        &self,
        out: &mut W,
        paid: [bool; 2],
        branch_claims: &[AddressClaim],
        operand_claims: &[AddressClaim<OperandClaim>],
    ) -> Result<(), CallsError> {
        // A listed claim whose site a quota cut is marked.
        let unread = |branch: bool| {
            self.references
                .iter()
                .filter(|reference| reference.branch.is_some() == branch)
                .find_map(|reference| match branch {
                    true => branch_claims[reference.claim].site.unread(),
                    false => operand_claims[reference.claim].site.unread(),
                })
        };
        if paid[0] {
            write_note(out, MARKED, unread(true))?;
        }
        if paid[1] {
            write_note(out, MARKED_POINTER, unread(false))?;
        }
        Ok(())
    }

    /// Writes the branch at `at` of the scan, and says whether it is marked.
    fn branch<W: Write>(
        &mut self,
        out: &mut W,
        budget: &mut Budget,
        at: usize,
        claim: &AddressClaim,
    ) -> Result<bool, CallsError> {
        let site = &self.sites[at];
        let marked = !matches!(claim.site.level(), SiteLevel::Confirmed { .. });
        let mark = if marked { "?" } else { "" };
        self.site(
            out,
            budget,
            site.form.mnemonic(),
            mark,
            site.site,
            claim.owner,
        )?;
        Ok(marked)
    }

    /// Writes the pointer at `site`, and says whether it is marked.
    fn pointer<W: Write>(
        &mut self,
        out: &mut W,
        budget: &mut Budget,
        site: Va,
        claim: &AddressClaim<OperandClaim>,
    ) -> Result<bool, CallsError> {
        // A pointer outside code is data that the relocation or the matching
        // value shows, with no instruction to confirm.
        let marked = !matches!(
            claim.site.level(),
            SiteLevel::Confirmed { .. } | SiteLevel::NotCode
        );
        let mark = if marked { "?" } else { "" };
        self.site(out, budget, "ptr", mark, site, claim.owner)?;
        Ok(marked)
    }

    fn site<W: Write>(
        &mut self,
        out: &mut W,
        budget: &mut Budget,
        kind: &str,
        mark: &str,
        site: Va,
        owner: OwnerClaim,
    ) -> Result<(), CallsError> {
        let owner = match owner {
            // The longest name of a quota.
            OwnerClaim::NotRecovered { .. } if self.as_cut => {
                owner.cut(Exhaustion::Cfg(CfgResource::Redecode))
            }
            _ => owner,
        };
        let line = budgeted_format(budget, 32, || format!("    {kind}{mark} 0x{:08x}", site.0))?;
        write_line(out, budget, &line)?;
        // Built with both indexes, so no export name is read again.
        let lines = self
            .describer
            .describe(self.image, &[], site, Some(owner), budget)?;
        for line in lines {
            write_detail(out, budget, &line)?;
        }
        Ok(())
    }
}

/// The note on the branches marked `?`.
const MARKED: &str = "a call or jump marked ? was found in the bytes only, since no complete flow of its function confirms an instruction there, so it may be part of another instruction";

/// The note on the pointers marked `?`.
const MARKED_POINTER: &str = "a ptr marked ? lies in code where no complete flow confirms an instruction whose operand holds the address, so it may be data or part of another instruction";

/// Charges the notes of the marked branches and pointers, as [`write_line`]
/// charges a line. Gives the notes that the budget paid, and the failure of
/// the one that it could not.
fn pay_notes(budget: &mut Budget, marked: [bool; 2]) -> ([bool; 2], Result<(), CallsError>) {
    let mut paid = [false; 2];
    for (at, note) in [MARKED, MARKED_POINTER].into_iter().enumerate() {
        if !marked[at] {
            continue;
        }
        if let Err(error) = budget.work(note.len() as u64) {
            return (paid, Err(error.into()));
        }
        paid[at] = true;
    }
    (paid, Ok(()))
}

/// Writes a note that [`pay_notes`] charged, which says when a quota kept one
/// of the marked sites from being checked.
fn write_note<W: Write>(
    out: &mut W,
    note: &str,
    unread: Option<Exhaustion>,
) -> Result<(), CallsError> {
    let put = |out: &mut W, part: &str| out.write_all(part.as_bytes()).map_err(Error::from);
    put(out, note)?;
    if let Some(cause) = unread {
        put(out, ", and for some of them the ")?;
        put(out, quota(cause))?;
        put(out, " kept that from being checked")?;
    }
    put(out, "\n")?;
    Ok(())
}

/// Pays what `write` charges for the claim of an address at its `positions`,
/// and adds it to `used`. The quota when there is no room for it, and then
/// what was written until it ended is charged too.
fn pay<K>(
    budget: &mut Budget,
    used: &mut Counters,
    positions: &[(K, u32)],
    mut write: impl FnMut(&mut Budget, usize) -> Result<bool, CallsError>,
) -> Result<(), Exhaustion> {
    let mut trial = budget.trial();
    let cause = |error: &Error| {
        parent_exhaustion(error).unwrap_or(Exhaustion::Cfg(CfgResource::ParentWork))
    };
    let written = positions
        .iter()
        .try_for_each(|&(_, at)| match write(&mut trial, at as usize) {
            Ok(_) => Ok(()),
            Err(CallsError::Error(error)) => Err(cause(&error)),
            Err(_) => Err(cause(&Error::Limit("work"))),
        });
    budget.charge_trial(&trial).map_err(|error| cause(&error))?;
    written?;
    used.add(trial.used());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Many claims that do not fit, as those of many addresses without an
    /// owner, write no more than is charged.
    #[test]
    fn the_lines_of_a_claim_that_does_not_fit_are_charged() {
        const LINE: u64 = 100;
        let mut budget = Budget::new(crate::Limits {
            work: 100 * LINE,
            ..Budget::default().limits()
        });
        let positions: Vec<((), u32)> = (0..64).map(|at| ((), at)).collect();
        let mut used = Counters::default();
        let (mut written, mut refused) = (0, 0);
        for _ in 0..1000 {
            let paid = pay(&mut budget, &mut used, &positions, |budget, _| {
                budget.work(LINE)?;
                written += LINE;
                Ok(true)
            });
            refused += u64::from(paid.is_err());
        }
        assert_eq!(refused, 999);
        assert_eq!(used.work, 64 * LINE);
        assert!(written <= budget.used().work, "{written}");
    }

    /// A note costs what it costs without the end that says that a quota kept
    /// a site from being checked, and it says so in full however little room
    /// is left.
    #[test]
    fn the_end_of_a_note_about_a_cut_is_not_charged() {
        let first = MARKED.len() as u64;
        let both = first + MARKED_POINTER.len() as u64;
        let cause = Some(Exhaustion::Cfg(CfgResource::ParentWork));
        let end = ", and for some of them the work budget kept that from being checked\n";
        for (work, expected) in [
            (both, [true, true]),
            (both - 1, [true, false]),
            (first - 1, [false, false]),
        ] {
            let mut budget = Budget::new(crate::Limits {
                work,
                ..crate::Limits::default()
            });
            let (paid, failed) = pay_notes(&mut budget, [true, true]);
            assert_eq!((paid, failed.is_ok()), (expected, expected == [true; 2]));
            let mut out = Vec::new();
            let mut charged = 0;
            for (note, _) in [MARKED, MARKED_POINTER].iter().zip(paid).filter(|x| x.1) {
                write_note(&mut out, note, cause).unwrap();
                charged += note.len() as u64;
                assert!(out.ends_with(end.as_bytes()));
            }
            assert_eq!(budget.used().work, charged);
        }
    }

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

    #[test]
    fn a_new_line_is_charged_to_the_quota_that_it_is_paid_from() {
        let mut budget = Budget::new(crate::Limits {
            work: 100,
            ..crate::Limits::default()
        });
        let mut used = Counters::default();
        let positions = [((), 1), ((), 2)];
        let mut line = |budget: &mut Budget, at: usize| -> Result<bool, CallsError> {
            budget.work(20 + at as u64)?;
            Ok(true)
        };
        assert!(pay(&mut budget, &mut used, &positions, &mut line).is_ok());
        assert_eq!((budget.used().work, used.work), (43, 43));
        assert!(pay(&mut budget, &mut used, &positions, &mut line).is_ok());
        assert_eq!((budget.used().work, used.work), (86, 86));
        // Without room for the whole of it, nothing is charged.
        assert!(pay(&mut budget, &mut used, &positions, &mut line).is_err());
        assert_eq!((budget.used().work, used.work), (86, 86));
    }
}
