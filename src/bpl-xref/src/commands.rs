use std::collections::{HashMap, HashSet};
use std::io::Write;
use std::mem::size_of;
use std::ops::Range;

use memchr::{memchr_iter, memmem};

mod describe;
#[cfg(test)]
#[path = "../tests/support/string_table.rs"]
mod string_table;

pub use self::describe::ReferenceSummary;
pub(crate) use self::describe::{Describer, quota, write_detail};
use self::describe::{Plan, Reference};
use crate::analysis::{Analysis, AnalysisError};
use crate::cfg::search_work;
use crate::dfm::{DfmForm, json_form, list_line, read_forms, safe_text, text_lines};
use crate::events::EventResolver;
use crate::rtti::{
    ClassIndex, EnumScan, EnumValues, MethodTarget, Parent, PublishedMethod, enumerated_types,
    identifier, imported_class, method_target,
};
use crate::strings::{
    CatalogLiteral, LiteralTexts, Runs, StringCatalog, all_literals, budgeted_sort, export_name,
    for_each_section_bytes, in_code, literal_catalog_at, pchar_catalog_at, repr_with_budget,
    safe_bytes,
};
use crate::symbols::{
    ExportTable, ImportTable, ImportTarget, Relocations, TableIssue, TableState, TableStatus,
};
use crate::xref::ReferenceIndex;
use crate::{Budget, Error, FileOffset, PeView, Result, Rva, Va};

pub struct CommandReport {
    pub matched: bool,
    pub resources: TableState,
    pub resource_issues: Vec<(TableIssue, u64)>,
    pub relocations: TableState,
    pub relocation_issues: Vec<(TableIssue, u64)>,
    pub exports: TableState,
    pub export_issues: Vec<(TableIssue, u64)>,
    /// Literals left out for their length, any of which may have the text.
    pub long_literals: u64,
    /// The same for the PChar strings.
    pub long_pchars: u64,
    /// Attribution of the references in code, `None` when there is none.
    pub references: Option<ReferenceSummary>,
}

pub struct VmtOptions {
    pub classes: Vec<String>,
    pub names: bool,
}

pub struct DfmOptions {
    pub forms: Vec<String>,
    pub all: bool,
    pub events: bool,
    pub json: bool,
    pub no_geometry: bool,
}

#[derive(Debug)]
pub struct DfmReport {
    pub resources: TableState,
    pub resource_issues: Vec<(TableIssue, u64)>,
    /// Forms of the answer that could not be read, or of the file when the
    /// names asked for select none.
    pub unreadable: u64,
    pub events: Option<crate::events::EventReport>,
}

#[derive(Debug)]
pub enum DfmCommandError {
    Error(Error),
    NoForms(Box<DfmReport>),
    NoSelection(Box<DfmReport>),
}

impl From<Error> for DfmCommandError {
    fn from(error: Error) -> Self {
        Self::Error(error)
    }
}

impl From<std::io::Error> for DfmCommandError {
    fn from(error: std::io::Error) -> Self {
        Self::Error(Error::Io(error))
    }
}

pub struct FlagsReport {
    pub thunks: usize,
    pub strings: usize,
    /// Literals left out for their length.
    pub long_literals: u64,
    /// The same for the PChar strings.
    pub long_pchars: u64,
    pub relocations: TableState,
    pub relocation_issues: Vec<(TableIssue, u64)>,
    pub imports: TableState,
    pub import_issues: Vec<(TableIssue, u64)>,
}

#[derive(Debug)]
pub enum CommandError {
    Error(Error),
    Outside(u64),
}

impl From<Error> for CommandError {
    fn from(error: Error) -> Self {
        Self::Error(error)
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct TableSummary {
    pub state: TableState,
    pub issues: Vec<(TableIssue, u64)>,
}

impl TableSummary {
    pub(crate) fn note(
        &mut self,
        issue: TableIssue,
        state: TableState,
        budget: &mut Budget,
    ) -> Result<()> {
        budget.work(1)?;
        if let Some(entry) = self.issues.iter_mut().find(|(known, _)| *known == issue) {
            entry.1 = entry.1.saturating_add(1);
        } else {
            budget.push(&mut self.issues, (issue, 1))?;
        }
        self.state = worse_state(self.state, state);
        Ok(())
    }

    pub(crate) fn merge(&mut self, status: &TableStatus, budget: &mut Budget) -> Result<()> {
        for (issue, count) in status.issues() {
            budget.work(1)?;
            if let Some(entry) = self.issues.iter_mut().find(|(known, _)| *known == issue) {
                entry.1 = entry.1.saturating_add(count);
            } else {
                budget.push(&mut self.issues, (issue, count))?;
            }
        }
        self.state = worse_state(self.state, status.state());
        Ok(())
    }

    /// As [`TableSummary::merge`], without a charge. There are never more
    /// entries than kinds of issue.
    fn add(&mut self, state: TableState, issues: impl IntoIterator<Item = (TableIssue, u64)>) {
        for (issue, count) in issues {
            match self.issues.iter_mut().find(|(known, _)| *known == issue) {
                Some((_, total)) => *total = total.saturating_add(count),
                None => self.issues.push((issue, count)),
            }
        }
        self.state = worse_state(self.state, state);
    }
}

/// How the tables of the files of one answer were read.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct FileTables {
    pub exports: TableSummary,
    pub imports: TableSummary,
    pub relocations: TableSummary,
}

impl FileTables {
    pub(crate) fn add_exports(&mut self, exports: &ExportTable<'_>) {
        let status = exports.status();
        self.exports.add(status.state(), status.issues());
    }

    pub(crate) fn add_imports(&mut self, imports: &ImportTable<'_>) {
        let status = imports.status();
        self.imports.add(status.state(), status.issues());
    }

    /// The relocations, as the search for classes read them.
    pub(crate) fn add_relocations(&mut self, classes: &ClassIndex) {
        let issues = classes.relocation_issues().iter().copied();
        self.relocations.add(classes.relocation_state(), issues);
    }
}

fn state_rank(state: TableState) -> u8 {
    match state {
        TableState::Absent => 0,
        TableState::Complete => 1,
        TableState::Partial => 2,
        TableState::Invalid => 3,
    }
}

fn worse_state(left: TableState, right: TableState) -> TableState {
    if state_rank(right) > state_rank(left) {
        right
    } else {
        left
    }
}

#[derive(Debug, Default)]
pub struct VmtReport {
    pub relocations: TableState,
    pub relocation_issues: Vec<(TableIssue, u64)>,
    pub methods: TableSummary,
    pub fields: TableSummary,
    pub field_types: TableSummary,
    pub interfaces: TableSummary,
    pub ancestry: TableSummary,
    pub skipped_methods: u64,
    /// Published methods whose name is not an identifier in ASCII.
    pub unread_methods: u64,
    /// Classes that the answer is about and [`ClassIndex`] does not read.
    pub unread_classes: u64,
}

#[derive(Debug)]
pub enum VmtCommandError {
    Error(Error),
    NoClasses(Box<VmtReport>),
    NoClass(Box<VmtReport>),
}

impl From<Error> for VmtCommandError {
    fn from(error: Error) -> Self {
        Self::Error(error)
    }
}

#[derive(Debug, Default)]
pub struct EnumReport {
    pub ambiguous: u64,
    pub unmapped: u64,
    pub unrecovered: u64,
    pub unread: u64,
}

#[derive(Debug)]
pub enum EnumCommandError {
    Error(Error),
    NoTypes(Box<EnumReport>),
}

impl From<Error> for EnumCommandError {
    fn from(error: Error) -> Self {
        Self::Error(error)
    }
}

type CommandResult<T> = std::result::Result<T, CommandError>;

const PROLOGUE: &[u8; 3] = b"\x55\x8b\xec";

struct RawMatch {
    encoding: RawEncoding,
    va: Va,
    kind: Option<&'static str>,
}

struct ResourcePlan<'a> {
    needle: &'a str,
    needle_repr: &'a str,
    matches: Vec<&'a crate::strings::ResourceText>,
    wanted: Vec<Va>,
}

pub fn run_str<W: Write>(
    out: &mut W,
    analysis: &mut Analysis<'_, '_>,
    needles: &[String],
) -> std::result::Result<CommandReport, AnalysisError> {
    let image = analysis.image();
    let mut plan = Plan::default();
    let (any_match, tables) = {
        let (catalog, index, budget) = analysis.literals_and_references()?;
        let any_match = plan_str(&mut plan, image, catalog, index, needles, budget)?;
        let tables = (
            catalog.resource_state,
            catalog.resource_issues.clone(),
            catalog.relocation_state,
            catalog.relocation_issues.clone(),
            catalog.long_literals,
            catalog.long_pchars,
        );
        (any_match, tables)
    };
    let mut prepaid = {
        let (catalog, _, budget) = analysis.literals_and_references()?;
        describe::prepay(image, catalog, &plan, budget)?
    };
    let claimed = describe::claim(analysis, &plan, &prepaid)?;
    {
        let (catalog, _, _) = analysis.literals_and_references()?;
        describe::render(out, image, catalog, &plan, &claimed, &mut prepaid)?;
    }
    let exports = analysis.exports()?;
    let export_issues = exports.status().issues().collect::<Vec<_>>();
    let (resources, resource_issues, relocations, relocation_issues, long_literals, long_pchars) =
        tables;
    Ok(CommandReport {
        matched: any_match,
        resources,
        resource_issues,
        relocations,
        relocation_issues,
        exports: exports.status().state(),
        export_issues,
        long_literals,
        long_pchars,
        references: claimed.summary,
    })
}

/// What `str` prints for `needles`, with the references of each match left
/// for the claims. Whether anything matched.
fn plan_str(
    plan: &mut Plan,
    image: &PeView<'_>,
    catalog: &StringCatalog<'_>,
    index: &mut ReferenceIndex,
    needles: &[String],
    budget: &mut Budget,
) -> Result<bool> {
    let mut any_match = false;
    let tables = Coverage::build(catalog.string_ranges.iter().copied(), budget)?;
    for needle in needles {
        let needle_repr = repr_with_budget(needle, budget)?;
        let mut holders = Vec::new();
        for literal in catalog.literals.iter().chain(catalog.pchars.iter()) {
            budget.work(
                literal
                    .text
                    .len()
                    .saturating_add(needle.len())
                    .saturating_add(1) as u64,
            )?;
            if needle != &literal.text && literal.text.contains(needle) {
                budget.push(&mut holders, literal)?;
            }
        }
        let interiors = literal_interiors(&holders, budget)?;
        let mut raw_matches = Vec::new();
        for encoding in [RawEncoding::Ansi, RawEncoding::Utf16] {
            if let Some(pattern) = encoding.encode(needle, budget)? {
                let step = encoding.step();
                let mut callback = |budget: &mut Budget, offset: usize| -> Result<()> {
                    budget.work(12)?;
                    let kind = literal_kind(image.data(), offset, pattern.len(), encoding);
                    budget.work(step as u64)?;
                    let terminated = terminated(image.data(), offset, pattern.len(), step);
                    let in_table = tables.holds(offset as u64, budget)?;
                    for rva in rvas_for_offset(image, offset as u64, budget)? {
                        let va = Va(image.image_base().0 + u64::from(rva.0));
                        let in_holder = interiors.holds(va.0, budget)?;
                        if (kind.is_some() || terminated)
                            && !in_table
                            && !in_holder
                            && mapped_span_ok(image, rva, kind, pattern.len(), step, budget)?
                        {
                            budget.push(&mut raw_matches, RawMatch { encoding, va, kind })?;
                        }
                    }
                    Ok(())
                };
                for_each_overlap(image.data(), &pattern, budget, &mut callback)?;
            }
        }
        let (resource_matches, wanted) = resource_plan(catalog, needle, budget)?;
        any_match |= !raw_matches.is_empty() || !holders.is_empty() || !resource_matches.is_empty();
        let mut targets = Vec::new();
        for raw in &raw_matches {
            budget.push(&mut targets, raw.va)?;
            if raw.kind == Some("ShortString")
                && let Some(length_va) = raw.va.0.checked_sub(1)
            {
                budget.push(&mut targets, Va(length_va))?;
            }
        }
        for holder in &holders {
            budget.push(&mut targets, holder.va)?;
        }
        for &record in &wanted {
            budget.push(&mut targets, record)?;
        }
        budget.sort(targets.len())?;
        targets.sort_unstable();
        targets.dedup();
        index.prepare_targets(image, &targets, budget)?;

        for raw in raw_matches {
            let label = match raw.kind {
                Some(kind) => budgeted_format(budget, 40, || format!(", {kind}"))?,
                None => String::new(),
            };
            let capacity = needle_repr
                .len()
                .saturating_add(raw.encoding.name().len())
                .saturating_add(label.len())
                .saturating_add(40);
            let line = budgeted_format(budget, capacity, || {
                format!(
                    "{needle_repr} ({}{label}) at 0x{:08x}",
                    raw.encoding.name(),
                    raw.va.0
                )
            })?;
            plan.line(budget, line)?;
            let mut raw_targets = Vec::new();
            budget.push(&mut raw_targets, raw.va)?;
            if raw.kind == Some("ShortString")
                && let Some(length_va) = raw.va.0.checked_sub(1)
            {
                budget.push(&mut raw_targets, Va(length_va))?;
                let line = budgeted_format(budget, 48, || {
                    format!("    length byte at 0x{length_va:08x}")
                })?;
                plan.line(budget, line)?;
            }
            let refs = index.references(image, &raw_targets, budget)?;
            if refs.is_empty() {
                plan.line(budget, "    no direct references".to_owned())?;
            } else {
                plan.references(budget, references(image, refs.iter().copied()))?;
                if refs.iter().any(|&(site, _)| !in_code(image, site)) {
                    plan.line(
                        budget,
                        "    (run `bpl-xref calls` on a ptr address to find the code that reads it)"
                            .to_owned(),
                    )?;
                }
            }
        }
        for holder in holders {
            let text = repr_with_budget(&holder.text, budget)?;
            let capacity = needle_repr
                .len()
                .saturating_add(text.len())
                .saturating_add(32);
            let line = budgeted_format(budget, capacity, || {
                format!("{needle_repr} in {text} at 0x{:08x}", holder.va.0)
            })?;
            plan.line(budget, line)?;
            let targets = [holder.va];
            let refs = index.references(image, &targets, budget)?;
            if refs.is_empty() {
                plan.line(budget, "    no direct references".to_owned())?;
            } else {
                plan.references(budget, references(image, refs.iter().copied()))?;
            }
        }
        let resources = ResourcePlan {
            needle,
            needle_repr: &needle_repr,
            matches: resource_matches,
            wanted,
        };
        plan_resstrings(plan, image, catalog, index, resources, budget)?;
    }
    Ok(any_match)
}

/// The union of half-open ranges, kept as disjoint ascending ranges, so that
/// asking whether one of them holds a point is a binary search.
struct Coverage(Vec<(u64, u64)>);

impl Coverage {
    /// The union of `spans`, which may overlap, nest, touch, repeat or be
    /// empty.
    fn build(
        spans: impl ExactSizeIterator<Item = (u64, u64)>,
        budget: &mut Budget,
    ) -> Result<Self> {
        let count = spans.len();
        let mut ranges = Vec::new();
        budget.allocate(&mut ranges, count)?;
        budget.work(count as u64)?;
        ranges.extend(spans.filter(|&(lo, hi)| lo < hi));
        // The order of the ranges comes from the file, so each comparison is
        // paid before it is made.
        budgeted_sort(&mut ranges, budget, |_, _| 1, |a, b| a.cmp(b))?;
        budget.work(ranges.len() as u64)?;
        ranges.dedup_by(|next, kept| {
            let joins = next.0 <= kept.1;
            if joins {
                kept.1 = kept.1.max(next.1);
            }
            joins
        });
        Ok(Self(ranges))
    }

    fn holds(&self, point: u64, budget: &mut Budget) -> Result<bool> {
        if self.0.is_empty() {
            return Ok(false);
        }
        // The search, and one more look at the range that it finds.
        budget.work(search_work(self.0.len()).saturating_add(1))?;
        let after = self.0.partition_point(|&(lo, _)| {
            crate::look();
            lo <= point
        });
        // The ranges are disjoint, so only the last one that starts at or
        // before the point may hold it.
        Ok(after.checked_sub(1).is_some_and(|last| {
            crate::look();
            point < self.0[last].1
        }))
    }
}

/// The addresses of `literals` past the first byte of each one. A match that
/// starts at one of them is part of the text of a literal, not a string of its
/// own.
fn literal_interiors(literals: &[&CatalogLiteral], budget: &mut Budget) -> Result<Coverage> {
    Coverage::build(
        literals.iter().map(|literal| {
            let start = literal.va.0;
            (
                start.saturating_add(1),
                start.saturating_add(literal.size as u64),
            )
        }),
        budget,
    )
}

/// The references of `(site, target)` pairs, `ref` in code and `ptr`
/// elsewhere.
fn references(
    image: &PeView<'_>,
    pairs: impl Iterator<Item = (Va, Va)>,
) -> impl Iterator<Item = Reference> {
    pairs.map(|(site, target)| Reference {
        code: in_code(image, site),
        site,
        target,
    })
}

fn lowercase_budgeted(text: &str, budget: &mut Budget) -> Result<String> {
    let capacity = text.len().saturating_mul(3);
    budget.work(text.len() as u64)?;
    budget.reserve(capacity as u64)?;
    Ok(text.to_lowercase())
}

fn match_work(wanted: &[String], candidate: &str) -> u64 {
    wanted.iter().fold(0u64, |total, name| {
        total.saturating_add((name.len().saturating_add(candidate.len()).saturating_add(1)) as u64)
    })
}

pub fn run_dfm<W: Write>(
    out: &mut W,
    image: &PeView<'_>,
    options: &DfmOptions,
    budget: &mut Budget,
) -> std::result::Result<DfmReport, DfmCommandError> {
    let report = read_forms(image, budget)?;
    if report.forms.is_empty() {
        return Err(DfmCommandError::NoForms(Box::new(DfmReport {
            resources: report.resources,
            resource_issues: report.resource_issues,
            unreadable: 0,
            events: None,
        })));
    }
    let selected = if !options.forms.is_empty() {
        let mut wanted = Vec::new();
        for name in &options.forms {
            let lower = lowercase_budgeted(name, budget)?;
            budget.push(&mut wanted, lower)?;
        }
        let mut selected = Vec::new();
        budget.allocate(&mut selected, report.forms.len())?;
        for form in &report.forms {
            let resource = lowercase_budgeted(&form.resource, budget)?;
            budget.work(match_work(&wanted, &resource))?;
            if wanted.contains(&resource) {
                budget.push(&mut selected, form)?;
                continue;
            }
            if let Some(object) = &form.object {
                let class = lowercase_budgeted(&object.class, budget)?;
                let name = lowercase_budgeted(&object.name, budget)?;
                budget
                    .work(match_work(&wanted, &class).saturating_add(match_work(&wanted, &name)))?;
                if wanted.contains(&class) || wanted.contains(&name) {
                    budget.push(&mut selected, form)?;
                }
            }
        }
        if selected.is_empty() {
            return Err(DfmCommandError::NoSelection(Box::new(DfmReport {
                resources: report.resources,
                resource_issues: report.resource_issues,
                unreadable: unreadable(&report.forms),
                events: None,
            })));
        }
        selected
    } else if options.all || options.json || options.events {
        let mut selected = Vec::new();
        budget.allocate(&mut selected, report.forms.len())?;
        for form in &report.forms {
            budget.push(&mut selected, form)?;
        }
        selected
    } else {
        let exports = ExportTable::parse(image, budget)?;
        let imports = ImportTable::parse(image, budget)?;
        let index = ClassIndex::discover(image, budget)?;
        let mut resolver = EventResolver::new(image, &imports, &index, &exports, budget)?;
        let mut lines = Vec::new();
        for form in &report.forms {
            let events = match &form.object {
                Some(object) => resolver.count_events(object, budget)?,
                None => 0,
            };
            let line = list_line(form, events, budget)?;
            budget.push(&mut lines, line)?;
        }
        for line in lines {
            write_line(out, budget, &line)?;
        }
        return Ok(DfmReport {
            resources: report.resources,
            resource_issues: report.resource_issues,
            unreadable: unreadable(&report.forms),
            events: Some(resolver.report()),
        });
    };
    let unreadable = unreadable(selected.iter().copied());

    if options.json {
        let mut items = Vec::new();
        for form in &selected {
            let value = json_form(form, options.no_geometry, budget)?;
            budget.push(&mut items, value)?;
        }
        let mut total = 3usize;
        for item in &items {
            total = total.saturating_add(item.len());
        }
        if !items.is_empty() {
            total = total.saturating_add(items.len() - 1);
        }
        budget.work(total as u64)?;
        budget.reserve(total as u64)?;
        let mut text = String::with_capacity(total);
        text.push('[');
        for (index, item) in items.iter().enumerate() {
            if index != 0 {
                text.push(',');
            }
            text.push_str(item);
        }
        text.push_str("]\n");
        out.write_all(text.as_bytes())?;
        return Ok(DfmReport {
            resources: report.resources,
            resource_issues: report.resource_issues,
            unreadable,
            events: None,
        });
    }

    if options.events {
        let exports = ExportTable::parse(image, budget)?;
        let imports = ImportTable::parse(image, budget)?;
        let index = ClassIndex::discover(image, budget)?;
        let mut resolver = EventResolver::new(image, &imports, &index, &exports, budget)?;
        for form in selected {
            let Some(object) = &form.object else {
                let resource = safe_text(&form.resource, budget)?;
                let error = form.error.as_deref().unwrap_or("");
                let capacity = resource
                    .len()
                    .saturating_add(error.len())
                    .saturating_add(48);
                let line = budgeted_format(budget, capacity, || {
                    format!("{resource}: unreadable: {error}")
                })?;
                write_line(out, budget, &line)?;
                continue;
            };
            let events = resolver.collect_events(object, budget)?;
            let resource = safe_text(&form.resource, budget)?;
            for event in events {
                let component = safe_text(&event.component, budget)?;
                let name = safe_text(&event.event, budget)?;
                let handler = safe_text(&event.handler, budget)?;
                let capacity = resource
                    .len()
                    .saturating_add(component.len())
                    .saturating_add(name.len())
                    .saturating_add(handler.len())
                    .saturating_add(8);
                let line = budgeted_format(budget, capacity, || {
                    format!("{resource}  {component}.{name} = {handler}")
                })?;
                write_line(out, budget, &line)?;
                for line in resolver.resolve(&event.owner, &event.handler, budget)? {
                    write_line(out, budget, &line)?;
                }
            }
        }
        return Ok(DfmReport {
            resources: report.resources,
            resource_issues: report.resource_issues,
            unreadable,
            events: Some(resolver.report()),
        });
    }

    for form in selected {
        for line in text_lines(form, options.no_geometry, budget)? {
            write_line(out, budget, &line)?;
        }
    }
    Ok(DfmReport {
        resources: report.resources,
        resource_issues: report.resource_issues,
        unreadable,
        events: None,
    })
}

fn unreadable<'f, 'a: 'f>(forms: impl IntoIterator<Item = &'f DfmForm<'a>>) -> u64 {
    let forms = forms.into_iter();
    forms.filter(|form| form.object.is_none()).count() as u64
}

pub fn run_flags<W: Write>(
    out: &mut W,
    image: &PeView<'_>,
    range: Option<(u64, u64)>,
    budget: &mut Budget,
) -> CommandResult<FlagsReport> {
    let imports = ImportTable::parse(image, budget)?;
    let mut used = HashSet::new();
    let mut next_suffix = HashMap::new();
    let mut thunks = 0usize;
    for_each_section_bytes(image, true, budget, |budget, va, bytes| {
        budget.work(bytes.len() as u64)?;
        for found in memmem::find_iter(bytes, &[0xff, 0x25]) {
            if found + 6 > bytes.len() {
                continue;
            }
            let slot = u32::from_le_bytes([
                bytes[found + 2],
                bytes[found + 3],
                bytes[found + 4],
                bytes[found + 5],
            ]);
            let Some(slot_rva) = image.va_to_rva(Va(u64::from(slot))) else {
                continue;
            };
            let Some((_, import)) = imports.by_slot(slot_rva) else {
                continue;
            };
            let name = match import.target {
                ImportTarget::Ordinal(ordinal) => {
                    budgeted_format(budget, 24, || format!("ord{ordinal}"))?
                }
                ImportTarget::Name { name, .. } => budgeted_latin1_string(name, budget)?,
            };
            let flag = flag_name("thunk.", &name, 96, budget)?;
            emit_flag(
                out,
                budget,
                &mut used,
                &mut next_suffix,
                &flag,
                6,
                Va(va.0 + found as u64),
            )?;
            thunks += 1;
        }
        Ok(())
    })?;

    let LiteralTexts {
        literals,
        pchars,
        long,
        long_pchars,
        relocations: status,
    } = match range {
        Some((lo, hi)) => range_literals(image, lo, hi, budget)?,
        None => all_literals(image, budget)?,
    };
    let mut strings = 0usize;
    for literal in &literals {
        let flag = flag_name("str.", &literal.text, 48, budget)?;
        emit_flag(
            out,
            budget,
            &mut used,
            &mut next_suffix,
            &flag,
            literal.size,
            literal.va,
        )?;
        strings += 1;
    }
    for pchar in &pchars {
        let flag = flag_name("str.", &pchar.text, 48, budget)?;
        emit_flag(
            out,
            budget,
            &mut used,
            &mut next_suffix,
            &flag,
            pchar.size,
            pchar.va,
        )?;
        strings += 1;
    }
    let relocation_issues = status.issues().collect::<Vec<_>>();
    let import_issues = imports.status().issues().collect::<Vec<_>>();
    Ok(FlagsReport {
        thunks,
        strings,
        long_literals: long,
        long_pchars,
        relocations: status.state(),
        relocation_issues,
        imports: imports.status().state(),
        import_issues,
    })
}

fn plan_resstrings(
    out: &mut Plan,
    image: &PeView<'_>,
    catalog: &StringCatalog<'_>,
    index: &mut ReferenceIndex,
    plan: ResourcePlan<'_>,
    budget: &mut Budget,
) -> Result<()> {
    if plan.matches.is_empty() {
        return Ok(());
    }
    let refs = index.references_with_target(image, &plan.wanted, budget)?;
    let groups = group_refs(refs, budget)?;
    for text in plan.matches {
        let where_ = if text.text == plan.needle {
            String::new()
        } else {
            let rendered = repr_with_budget(&text.text, budget)?;
            budgeted_format(budget, rendered.len() + 5, || format!(" in {rendered}"))?
        };
        let languages = entries_of(&catalog.resources, text.id, |other| other.id, budget)?.len();
        let language = if languages > 1 {
            match text.language {
                Some(language) => {
                    budgeted_format(budget, 32, || format!(", language 0x{language:04x}"))?
                }
                None => String::new(),
            }
        } else {
            String::new()
        };
        let capacity = plan
            .needle_repr
            .len()
            .saturating_add(language.len())
            .saturating_add(where_.len())
            .saturating_add(64);
        let line = budgeted_format(budget, capacity, || {
            format!(
                "{} (resourcestring {}{language}){where_}",
                plan.needle_repr, text.id
            )
        })?;
        out.line(budget, line)?;
        let records = entries_of(&catalog.records, text.id, |&(id, _)| id, budget)?;
        if records.is_empty() {
            out.line(
                budget,
                "    no resourcestring record, the string table may not come from Delphi code"
                    .to_owned(),
            )?;
            continue;
        }
        // The search of a name, and one more look at the entry that it finds.
        let name_search = search_work(catalog.export_names.len()).saturating_add(1);
        for &(_, record_va) in &catalog.records[records] {
            let name = match image.va_to_rva(record_va) {
                Some(rva) => {
                    budget.work(name_search)?;
                    export_name(&catalog.export_names, rva)
                }
                None => None,
            };
            if let Some(name) = name {
                let rendered = budgeted_safe_bytes(name, budget)?;
                let capacity = rendered.len().saturating_add(32);
                let line = budgeted_format(budget, capacity, || {
                    format!("    record 0x{:08x} {rendered}", record_va.0)
                })?;
                out.line(budget, line)?;
            } else {
                let line =
                    budgeted_format(budget, 32, || format!("    record 0x{:08x}", record_va.0))?;
                out.line(budget, line)?;
            }
            budget.work(search_work(groups.len()))?;
            let group = groups.binary_search_by_key(&record_va, |&(target, _)| target);
            if let Ok(index) = group {
                out.references(budget, groups[index].1.iter().copied())?;
            } else if name.is_some() {
                out.line(
                    budget,
                    "    no references here, other packages load it through the export".to_owned(),
                )?;
            } else {
                out.line(budget, "    no references".to_owned())?;
            }
        }
    }
    Ok(())
}

/// The entries of `sorted`, in the order of their ids, whose id is `id`. Both
/// searches are paid before they run.
fn entries_of<T>(
    sorted: &[T],
    id: i64,
    key: impl Fn(&T) -> i64,
    budget: &mut Budget,
) -> Result<Range<usize>> {
    budget.work(search_work(sorted.len()).saturating_mul(2))?;
    let start = sorted.partition_point(|entry| key(entry) < id);
    let end = sorted.partition_point(|entry| key(entry) <= id);
    Ok(start..end)
}

type RefGroups = Vec<(Va, Vec<Reference>)>;

fn group_refs(refs: Vec<(bool, Va, Va)>, budget: &mut Budget) -> Result<RefGroups> {
    let mut pairs = Vec::new();
    for (code, site, target) in refs {
        budget.push(&mut pairs, (target, code, site))?;
    }
    budget.sort(pairs.len())?;
    pairs.sort_unstable_by_key(|&(target, _, site)| (target, site));
    budget.work(pairs.len() as u64)?;
    pairs.dedup();
    let mut groups: RefGroups = Vec::new();
    for (target, code, site) in pairs {
        if groups.last().is_none_or(|&(last, _)| last != target) {
            budget.push(&mut groups, (target, Vec::new()))?;
        }
        let index = groups.len() - 1;
        budget.push(&mut groups[index].1, Reference { code, site, target })?;
    }
    Ok(groups)
}

#[derive(Clone, Copy)]
enum RawEncoding {
    Ansi,
    Utf16,
}

impl RawEncoding {
    fn name(self) -> &'static str {
        match self {
            Self::Ansi => "cp1252",
            Self::Utf16 => "utf-16-le",
        }
    }

    fn step(self) -> usize {
        match self {
            Self::Ansi => 1,
            Self::Utf16 => 2,
        }
    }

    fn encode(self, text: &str, budget: &mut Budget) -> Result<Option<Vec<u8>>> {
        match self {
            Self::Ansi => cp1252_encode(text, budget),
            Self::Utf16 => {
                let capacity = text.len().saturating_mul(2);
                budget.work(text.len() as u64)?;
                budget.reserve(capacity as u64)?;
                let mut bytes = Vec::with_capacity(capacity);
                for unit in text.encode_utf16() {
                    bytes.extend_from_slice(&unit.to_le_bytes());
                }
                Ok(Some(bytes))
            }
        }
    }
}

fn cp1252_encode(text: &str, budget: &mut Budget) -> Result<Option<Vec<u8>>> {
    let capacity = text.len();
    budget.work(text.len() as u64)?;
    budget.reserve(capacity as u64)?;
    let mut bytes = Vec::with_capacity(capacity);
    for c in text.chars() {
        let Some(byte) = cp1252_byte(c) else {
            return Ok(None);
        };
        bytes.push(byte);
    }
    Ok(Some(bytes))
}

fn cp1252_byte(c: char) -> Option<u8> {
    let code = u32::from(c);
    if code <= 0x7f || (0xa0..=0xff).contains(&code) {
        return Some(code as u8);
    }
    Some(match c {
        '\u{20ac}' => 0x80,
        '\u{201a}' => 0x82,
        '\u{0192}' => 0x83,
        '\u{201e}' => 0x84,
        '\u{2026}' => 0x85,
        '\u{2020}' => 0x86,
        '\u{2021}' => 0x87,
        '\u{02c6}' => 0x88,
        '\u{2030}' => 0x89,
        '\u{0160}' => 0x8a,
        '\u{2039}' => 0x8b,
        '\u{0152}' => 0x8c,
        '\u{017d}' => 0x8e,
        '\u{2018}' => 0x91,
        '\u{2019}' => 0x92,
        '\u{201c}' => 0x93,
        '\u{201d}' => 0x94,
        '\u{2022}' => 0x95,
        '\u{2013}' => 0x96,
        '\u{2014}' => 0x97,
        '\u{02dc}' => 0x98,
        '\u{2122}' => 0x99,
        '\u{0161}' => 0x9a,
        '\u{203a}' => 0x9b,
        '\u{0153}' => 0x9c,
        '\u{017e}' => 0x9e,
        '\u{0178}' => 0x9f,
        _ => return None,
    })
}

fn literal_kind(
    data: &[u8],
    offset: usize,
    bytes: usize,
    encoding: RawEncoding,
) -> Option<&'static str> {
    if matches!(encoding, RawEncoding::Ansi)
        && offset >= 1
        && data[offset - 1] as usize == bytes
        && bytes < 256
    {
        return Some("ShortString");
    }
    if offset >= 8 && data[offset - 8..offset - 4] == [0xff; 4] {
        let length = u32::from_le_bytes([
            data[offset - 4],
            data[offset - 3],
            data[offset - 2],
            data[offset - 1],
        ]) as usize;
        match encoding {
            RawEncoding::Ansi if length == bytes => return Some("AnsiString literal"),
            RawEncoding::Utf16 if length == bytes / 2 => {
                return Some("UnicodeString literal");
            }
            _ => {}
        }
    }
    None
}

fn terminated(data: &[u8], offset: usize, bytes: usize, step: usize) -> bool {
    let start = offset + bytes;
    let end = start.saturating_add(step).min(data.len());
    data[start..end].iter().all(|&byte| byte == 0)
}

fn rvas_for_offset(image: &PeView<'_>, offset: u64, budget: &mut Budget) -> Result<Vec<Rva>> {
    let capacity = image.sections().len().saturating_add(1);
    let mut rvas = Vec::new();
    budget.allocate(&mut rvas, capacity)?;
    image.visit_offset_rvas(FileOffset(offset), budget, |rva| rvas.push(rva))?;
    Ok(rvas)
}

fn mapped_span_ok(
    image: &PeView<'_>,
    rva: Rva,
    kind: Option<&'static str>,
    bytes: usize,
    step: usize,
    budget: &mut Budget,
) -> Result<bool> {
    let prefix = match kind {
        Some("ShortString") => 1usize,
        Some(_) => 8usize,
        None => 0usize,
    };
    let needed = prefix
        .checked_add(bytes)
        .and_then(|len| len.checked_add(step))
        .ok_or(Error::Overflow("literal span"))?;
    let Some(start) = u32::try_from(prefix)
        .ok()
        .and_then(|p| rva.0.checked_sub(p))
    else {
        return Ok(false);
    };
    match image.read(
        Rva(start),
        u32::try_from(needed).map_err(|_| Error::Limit("read length"))?,
        budget,
    ) {
        Ok(_) => Ok(true),
        Err(Error::Malformed(_)) => Ok(false),
        Err(err) => Err(err),
    }
}

pub(crate) fn budgeted_format(
    budget: &mut Budget,
    capacity: usize,
    build: impl FnOnce() -> String,
) -> Result<String> {
    budget.work(capacity as u64)?;
    budget.reserve(capacity as u64)?;
    Ok(build())
}

fn budgeted_latin1_string(bytes: &[u8], budget: &mut Budget) -> Result<String> {
    let capacity = bytes.len().saturating_mul(2);
    budget.work(capacity as u64)?;
    budget.reserve(capacity as u64)?;
    let mut text = String::with_capacity(capacity);
    for &byte in bytes {
        text.push(char::from(byte));
    }
    Ok(text)
}

fn budgeted_safe_bytes(name: &[u8], budget: &mut Budget) -> Result<String> {
    budget.work(name.len() as u64)?;
    let capacity = crate::strings::safe_len(name);
    budget.work(capacity as u64)?;
    budget.reserve(capacity as u64)?;
    Ok(safe_bytes(name))
}

fn resource_plan<'a>(
    catalog: &'a StringCatalog<'_>,
    needle: &str,
    budget: &mut Budget,
) -> Result<(Vec<&'a crate::strings::ResourceText>, Vec<Va>)> {
    let mut matches = Vec::new();
    for text in &catalog.resources {
        budget.work((text.text.len().saturating_add(needle.len()) + 1) as u64)?;
        if text.text.contains(needle) {
            budget.push(&mut matches, text)?;
        }
    }
    let mut wanted = Vec::new();
    for text in &matches {
        let records = entries_of(&catalog.records, text.id, |&(id, _)| id, budget)?;
        for &(_, va) in &catalog.records[records] {
            budget.push(&mut wanted, va)?;
        }
    }
    budget.sort(wanted.len())?;
    wanted.sort_unstable();
    budget.work(wanted.len() as u64)?;
    wanted.dedup();
    Ok((matches, wanted))
}

fn for_each_overlap(
    data: &[u8],
    needle: &[u8],
    budget: &mut Budget,
    mut callback: impl FnMut(&mut Budget, usize) -> Result<()>,
) -> Result<()> {
    let Some(&first) = needle.first() else {
        for offset in 0..=data.len() {
            budget.work(1)?;
            callback(budget, offset)?;
        }
        return Ok(());
    };
    let mut start = 0usize;
    while start < data.len() {
        let end = (start + (1 << 16)).min(data.len());
        budget.work((end - start) as u64)?;
        for position in memchr_iter(first, &data[start..end]) {
            let offset = start + position;
            budget.work(needle.len() as u64)?;
            if data[offset..].starts_with(needle) {
                callback(budget, offset)?;
            }
        }
        start = end;
    }
    Ok(())
}

pub(crate) fn write_line<W: Write>(out: &mut W, budget: &mut Budget, line: &str) -> Result<()> {
    budget.work(line.len() as u64)?;
    out.write_all(line.as_bytes())?;
    out.write_all(b"\n")?;
    Ok(())
}

fn emit_flag<W: Write>(
    out: &mut W,
    budget: &mut Budget,
    used: &mut HashSet<String>,
    next_suffix: &mut HashMap<String, usize>,
    name: &str,
    size: usize,
    va: Va,
) -> Result<()> {
    budget.work(name.len() as u64)?;
    budget.reserve((name.len().saturating_add(32)) as u64)?;
    let mut unique = String::with_capacity(name.len());
    unique.push_str(name);
    let mut suffix = *next_suffix.get(name).unwrap_or(&1);
    loop {
        budget.work((unique.len().saturating_add(8)) as u64)?;
        if !used.contains(&unique) {
            break;
        }
        let capacity = name.len().saturating_add(24);
        unique = budgeted_format(budget, capacity, || format!("{name}_{suffix}"))?;
        suffix += 1;
    }
    // Each table keeps a copy of a name.
    let copies = unique.len().saturating_add(name.len());
    budget.reserve(copies as u64)?;
    budget.work(copies as u64)?;
    charge_table_growth(budget, used.len(), used.capacity(), size_of::<String>())?;
    used.try_reserve(1).map_err(|_| Error::Allocation)?;
    charge_table_growth(
        budget,
        next_suffix.len(),
        next_suffix.capacity(),
        size_of::<(String, usize)>(),
    )?;
    next_suffix.try_reserve(1).map_err(|_| Error::Allocation)?;
    next_suffix.insert(name.to_owned(), suffix);
    used.insert(unique.clone());
    let capacity = unique.len().saturating_add(40);
    let line = budgeted_format(budget, capacity, || {
        format!("f+ {unique} {size} @ 0x{:08x}", va.0)
    })?;
    write_line(out, budget, &line)
}

/// The most bytes that a standard hash table of `capacity` entries of `entry`
/// bytes requests. It has at most `capacity + capacity / 7 + 1` buckets, each
/// with its entry and a control byte, and 32 bytes cover the control bytes
/// past the last bucket and the padding before them.
fn table_bytes(capacity: usize, entry: usize) -> u64 {
    let buckets = (capacity as u64).saturating_add(capacity as u64 / 7 + 1);
    buckets.saturating_mul(entry as u64 + 1).saturating_add(32)
}

/// The most entries that the table of a full map of `capacity` entries holds
/// after it grows for one more.
fn grown_capacity(capacity: usize) -> usize {
    capacity.saturating_mul(2).saturating_add(1).max(3)
}

/// Charges the table that room for one more entry can make a map allocate,
/// before it does. The charge of the old table stays, and both tables live
/// while the entries are copied. For maps that only grow.
fn charge_table_growth(
    budget: &mut Budget,
    len: usize,
    capacity: usize,
    entry: usize,
) -> Result<()> {
    if len == capacity {
        budget.reserve(table_bytes(grown_capacity(capacity), entry))?;
    }
    Ok(())
}

fn flag_name(prefix: &str, text: &str, limit: usize, budget: &mut Budget) -> Result<String> {
    let capacity = prefix.len().saturating_add(limit);
    budget.work(text.len() as u64)?;
    budget.reserve(capacity as u64)?;
    let mut out = String::with_capacity(capacity);
    out.push_str(prefix);
    for c in text.trim_start_matches('@').chars().take(limit) {
        if c.is_ascii_alphanumeric() || matches!(c, '.' | '_') {
            out.push(c);
        } else {
            out.push('_');
        }
    }
    Ok(out)
}

fn range_literals(
    image: &PeView<'_>,
    lo: u64,
    hi: u64,
    budget: &mut Budget,
) -> CommandResult<LiteralTexts> {
    let mut targets = Vec::new();
    let status = Relocations::scan_highlow(image, budget, |budget, rva| {
        let va = Va(image.image_base().0 + u64::from(rva.0));
        if lo <= va.0
            && va.0 < hi
            && let Some(value) = read_u32_va(image, va, budget)?
        {
            budget.push(&mut targets, Va(u64::from(value)))?;
        }
        Ok(())
    })?;
    if status.state() == TableState::Absent {
        targets = range_targets_absent(image, lo, hi, budget)?;
    }
    budget.sort(targets.len())?;
    targets.sort_unstable();
    budget.work(targets.len() as u64)?;
    targets.dedup();
    let mut literals = Vec::new();
    let mut pchars = Vec::new();
    let mut long = 0;
    let mut long_pchars = 0;
    let mut runs = Runs::default();
    for va in targets.iter().copied() {
        if let Some(literal) = literal_catalog_at(image, va, &mut long, &mut runs, budget)? {
            budget.push(&mut literals, literal)?;
        }
    }
    let mut runs = Runs::default();
    for va in targets {
        if let Some(pchar) = pchar_catalog_at(image, va, &mut long_pchars, &mut runs, budget)? {
            budget.push(&mut pchars, pchar)?;
        }
    }
    Ok(LiteralTexts {
        literals,
        pchars,
        long,
        long_pchars,
        relocations: status,
    })
}

fn range_targets_absent(
    image: &PeView<'_>,
    lo: u64,
    hi: u64,
    budget: &mut Budget,
) -> CommandResult<Vec<Va>> {
    if image.va_to_rva(Va(lo)).is_none() {
        return Err(CommandError::Outside(lo));
    }
    let mut targets = Vec::new();
    let mut va = lo;
    while va < hi {
        let Some(rva) = image.va_to_rva(Va(va)) else {
            break;
        };
        let tail = match image.tail(rva) {
            Ok(tail) => tail,
            Err(Error::Malformed(_)) => break,
            Err(err) => return Err(CommandError::Error(err)),
        };
        if tail.is_empty() {
            break;
        }
        budget.work(tail.len() as u64)?;
        let remaining = (hi - va) as usize;
        let positions = tail.len().saturating_sub(3).min(remaining);
        for index in 0..positions {
            let raw = &tail[index..index + 4];
            budget.push(
                &mut targets,
                Va(u64::from(u32::from_le_bytes([
                    raw[0], raw[1], raw[2], raw[3],
                ]))),
            )?;
        }
        va = va.saturating_add(tail.len() as u64);
    }
    Ok(targets)
}

fn read_u32_va(image: &PeView<'_>, va: Va, budget: &mut Budget) -> Result<Option<u32>> {
    let Some(rva) = image.va_to_rva(va) else {
        return Ok(None);
    };
    match image.read(rva, 4, budget) {
        Ok(raw) => Ok(Some(u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]))),
        Err(Error::Malformed(_)) => Ok(None),
        Err(err) => Err(err),
    }
}

fn vmt_report(index: &ClassIndex, wanted: &[String], budget: &mut Budget) -> Result<VmtReport> {
    let mut issues = Vec::new();
    for &(issue, count) in index.relocation_issues() {
        budget.push(&mut issues, (issue, count))?;
    }
    let mut report = VmtReport {
        relocations: index.relocation_state(),
        relocation_issues: issues,
        unread_classes: index.unread(wanted, budget)?,
        ..VmtReport::default()
    };
    for class in index.classes() {
        report.interfaces.merge(class.interface_status(), budget)?;
    }
    Ok(report)
}

pub fn run_vmt<W: Write>(
    out: &mut W,
    image: &PeView<'_>,
    imports: &ImportTable<'_>,
    options: &VmtOptions,
    budget: &mut Budget,
) -> std::result::Result<VmtReport, VmtCommandError> {
    let index = ClassIndex::discover(image, budget)?;
    let mut report = vmt_report(&index, &options.classes, budget)?;
    if index.is_empty() {
        return Err(VmtCommandError::NoClasses(Box::new(report)));
    }
    if options.names {
        let (skipped, matched) =
            write_vmt_names(out, image, imports, &index, options, &mut report, budget)?;
        report.skipped_methods = skipped;
        if !matched {
            return Err(VmtCommandError::NoClass(Box::new(report)));
        }
        return Ok(report);
    }
    if options.classes.is_empty() {
        for class in index.classes() {
            let base = match index.parent(image, imports, class.vmt, budget)? {
                Parent::Local(vmt) => match index.class(vmt) {
                    Some(parent) => {
                        budget.work(parent.name.len() as u64)?;
                        budget.reserve(parent.name.len() as u64)?;
                        parent.name.clone()
                    }
                    None => b"-".to_vec(),
                },
                Parent::Imported { name, .. } => {
                    let name = imported_class(&name);
                    budget.work(name.len() as u64)?;
                    budget.reserve(name.len() as u64)?;
                    name.to_vec()
                }
                Parent::None => b"-".to_vec(),
                Parent::Invalid => {
                    report
                        .ancestry
                        .note(TableIssue::Ancestry, TableState::Partial, budget)?;
                    b"-".to_vec()
                }
            };
            let method_table = index.published_methods(image, class.vmt, budget)?;
            report.methods.merge(&method_table.status, budget)?;
            let field_table = index.published_fields(image, imports, class.vmt, budget)?;
            report.fields.merge(&field_table.status, budget)?;
            report
                .field_types
                .merge(&field_table.class_status, budget)?;
            let methods = method_table.methods.len();
            let fields = field_table.fields.len();
            let name = budgeted_safe_bytes(&class.name, budget)?;
            let base = budgeted_safe_bytes(&base, budget)?;
            let capacity = name.len().saturating_add(base.len()).saturating_add(64);
            let line = budgeted_format(budget, capacity, || {
                format!(
                    "0x{:08x} {name} < {base}  {methods} methods  {fields} fields",
                    class.vmt.0
                )
            })?;
            write_line(out, budget, &line)?;
        }
        return Ok(report);
    }

    let mut matched = false;
    for wanted in &options.classes {
        for class in index.find(wanted, budget)? {
            matched = true;
            let ancestry = index.ancestry(image, imports, class.vmt, budget)?;
            report.ancestry.merge(&ancestry.status, budget)?;
            let chain = ancestry.chain;
            let imported = ancestry.imported;
            let mut capacity = 0usize;
            for &vmt in &chain {
                if let Some(entry) = index.class(vmt) {
                    capacity = capacity.saturating_add(entry.name.len()).saturating_add(3);
                }
            }
            if let Some((module, name)) = &imported {
                capacity = capacity
                    .saturating_add(name.len())
                    .saturating_add(module.len())
                    .saturating_add(7);
            }
            budget.work(capacity as u64)?;
            budget.reserve(capacity as u64)?;
            let mut rendered = Vec::with_capacity(capacity);
            for &vmt in &chain {
                if let Some(entry) = index.class(vmt) {
                    if !rendered.is_empty() {
                        rendered.extend_from_slice(b" < ");
                    }
                    rendered.extend_from_slice(&entry.name);
                }
            }
            if let Some((module, name)) = &imported {
                if !rendered.is_empty() {
                    rendered.extend_from_slice(b" < ");
                }
                rendered.extend_from_slice(name);
                rendered.extend_from_slice(b" in ");
                rendered.extend_from_slice(module);
            }
            let chain_text = budgeted_safe_bytes(&rendered, budget)?;
            let line = budgeted_format(budget, chain_text.len() + 16, || {
                format!("0x{:08x} {chain_text}", class.vmt.0)
            })?;
            write_line(out, budget, &line)?;
            for &vmt in &chain {
                let Some(entry) = index.class(vmt) else {
                    continue;
                };
                let method_table = index.published_methods(image, vmt, budget)?;
                report.methods.merge(&method_table.status, budget)?;
                let field_table = index.published_fields(image, imports, vmt, budget)?;
                report.fields.merge(&field_table.status, budget)?;
                report
                    .field_types
                    .merge(&field_table.class_status, budget)?;
                let mut methods = method_table.methods;
                let mut fields = field_table.fields;
                if methods.is_empty() && fields.is_empty() {
                    continue;
                }
                budget.reserve(methods.len().saturating_mul(size_of::<PublishedMethod>()) as u64)?;
                budget.sort(methods.len())?;
                methods.sort_by_key(|method| method.code);
                budgeted_sort(
                    &mut fields,
                    budget,
                    |left, right| {
                        (left.name.len().min(right.name.len())
                            + left.class.len().min(right.class.len())
                            + 1) as u64
                    },
                    |left, right| {
                        (left.offset, left.name.as_slice(), left.class.as_slice()).cmp(&(
                            right.offset,
                            right.name.as_slice(),
                            right.class.as_slice(),
                        ))
                    },
                )?;
                let class_name = budgeted_safe_bytes(&entry.name, budget)?;
                let line =
                    budgeted_format(budget, class_name.len() + 4, || format!("  {class_name}"))?;
                write_line(out, budget, &line)?;
                for method in methods {
                    let name = budgeted_safe_bytes(&method.name, budget)?;
                    let line = budgeted_format(budget, name.len() + 16, || {
                        format!("    0x{:08x} {name}", method.code.0)
                    })?;
                    write_line(out, budget, &line)?;
                }
                for field in fields {
                    let name = budgeted_safe_bytes(&field.name, budget)?;
                    let class = budgeted_safe_bytes(&field.class, budget)?;
                    let capacity = name.len().saturating_add(class.len()).saturating_add(24);
                    let line = budgeted_format(budget, capacity, || {
                        format!("    +0x{:x} {name}: {class}", field.offset)
                    })?;
                    write_line(out, budget, &line)?;
                }
            }
        }
    }
    if !matched {
        return Err(VmtCommandError::NoClass(Box::new(report)));
    }
    Ok(report)
}

fn write_vmt_names<W: Write>(
    out: &mut W,
    image: &PeView<'_>,
    imports: &ImportTable<'_>,
    index: &ClassIndex,
    options: &VmtOptions,
    report: &mut VmtReport,
    budget: &mut Budget,
) -> Result<(u64, bool)> {
    let mut wanted = Vec::new();
    for name in &options.classes {
        budget.work(name.len() as u64)?;
        budget.reserve(name.len() as u64)?;
        budget.push(&mut wanted, name.to_ascii_lowercase())?;
    }
    let mut lines = Vec::new();
    let mut matched = false;
    let mut skipped = 0u64;
    for class in index.classes() {
        if !wanted.is_empty() {
            budget.work(class.name.len() as u64)?;
            budget.reserve(class.name.len() as u64)?;
            let lower = class.name.to_ascii_lowercase();
            let mut selected = false;
            for name in &wanted {
                budget.work((name.len().min(lower.len()) + 1) as u64)?;
                if name.as_bytes() == lower.as_slice() {
                    selected = true;
                    break;
                }
            }
            if !selected {
                continue;
            }
        }
        matched = true;
        let method_table = index.published_methods(image, class.vmt, budget)?;
        report.methods.merge(&method_table.status, budget)?;
        for method in method_table.methods {
            if !identifier(&method.name) {
                report.unread_methods = report.unread_methods.saturating_add(1);
                continue;
            }
            if !matches!(
                method_target(image, imports, method.code, budget)?,
                MethodTarget::Code
            ) {
                skipped = skipped.saturating_add(1);
                continue;
            }
            let capacity = class.name.len() + method.name.len() + 1;
            budget.work(capacity as u64)?;
            budget.reserve(capacity as u64)?;
            let mut name = Vec::with_capacity(capacity);
            name.extend_from_slice(&class.name);
            name.push(b'.');
            name.extend_from_slice(&method.name);
            budget.push(&mut lines, (method.code, name))?;
        }
    }
    if !wanted.is_empty() && !matched {
        return Ok((skipped, false));
    }
    budgeted_sort(
        &mut lines,
        budget,
        |left, right| (left.1.len().min(right.1.len()) + 1) as u64,
        |left, right| left.0.cmp(&right.0).then_with(|| left.1.cmp(&right.1)),
    )?;
    for pair in lines.windows(2) {
        budget.work((pair[0].1.len().min(pair[1].1.len()) + 1) as u64)?;
    }
    budget.work(lines.len() as u64)?;
    lines.dedup();
    for (va, name) in lines {
        let name = budgeted_safe_bytes(&name, budget)?;
        let line = budgeted_format(budget, name.len() + 16, || format!("0x{:08x} {name}", va.0))?;
        write_line(out, budget, &line)?;
    }
    Ok((skipped, true))
}

pub fn run_enum<W: Write>(
    out: &mut W,
    image: &PeView<'_>,
    imports: &ImportTable<'_>,
    types: &[String],
    budget: &mut Budget,
) -> std::result::Result<EnumReport, EnumCommandError> {
    let mut queries = Vec::new();
    for name in types {
        budget.work(name.len() as u64)?;
        budget.reserve(name.len() as u64)?;
        budget.push(&mut queries, name.as_bytes().to_vec())?;
    }
    let EnumScan {
        types: found,
        ambiguous,
        unmapped,
        unrecovered,
        unread,
    } = enumerated_types(image, imports, &queries, budget)?;
    let report = EnumReport {
        ambiguous,
        unmapped,
        unrecovered,
        unread,
    };
    let mut any = false;
    for result in found {
        for item in result {
            any = true;
            let name = budgeted_safe_bytes(&item.name, budget)?;
            let line = budgeted_format(budget, name.len() + 32, || {
                format!("0x{:08x} {name} ({}..{})", item.va.0, item.low, item.high)
            })?;
            write_line(out, budget, &line)?;
            match item.values {
                EnumValues::Names(values) => {
                    for (index, value) in values.iter().enumerate() {
                        let value_name = budgeted_safe_bytes(value, budget)?;
                        let number = item.low.saturating_add(index as i64);
                        let line = budgeted_format(budget, value_name.len() + 24, || {
                            format!("    {number} {value_name}")
                        })?;
                        write_line(out, budget, &line)?;
                    }
                }
                EnumValues::Subrange(base) => {
                    let base = budgeted_safe_text(&base, budget)?;
                    let line = budgeted_format(budget, base.len() + 64, || {
                        format!("    subrange of {base}, without names of its own")
                    })?;
                    write_line(out, budget, &line)?;
                }
                EnumValues::ExternalSubrange(base) => {
                    let base = budgeted_safe_text(&base, budget)?;
                    let line = budgeted_format(budget, base.len() + 96, || {
                        format!("    subrange of {base}, imported base not verified")
                    })?;
                    write_line(out, budget, &line)?;
                }
                EnumValues::Unrecovered => {
                    write_line(
                        out,
                        budget,
                        "    names and base type could not be recovered",
                    )?;
                }
            }
        }
    }
    if !any {
        return Err(EnumCommandError::NoTypes(Box::new(report)));
    }
    Ok(report)
}

fn budgeted_safe_text(text: &str, budget: &mut Budget) -> Result<String> {
    let capacity = text.chars().fold(0usize, |total, character| {
        total.saturating_add(if (' '..='~').contains(&character) {
            1
        } else {
            4
        })
    });
    budget.work(capacity as u64)?;
    budget.reserve(capacity as u64)?;
    let mut safe = String::with_capacity(capacity);
    for character in text.chars() {
        if (' '..='~').contains(&character) {
            safe.push(character);
        } else {
            safe.push_str(&format!("\\x{:02x}", u32::from(character)));
        }
    }
    Ok(safe)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Limits;

    fn coverage(spans: &[(u64, u64)], budget: &mut Budget) -> Result<Coverage> {
        Coverage::build(spans.iter().copied(), budget)
    }

    /// Every point of `spans` and its neighbours, against a search of them one
    /// by one.
    fn assert_same_points(spans: &[(u64, u64)]) {
        let union = coverage(spans, &mut Budget::default()).unwrap();
        assert!(union.0.iter().all(|&(lo, hi)| lo < hi), "{spans:?}");
        assert!(
            union.0.windows(2).all(|pair| pair[0].1 < pair[1].0),
            "{spans:?}"
        );
        for &(lo, hi) in spans {
            for point in [lo, hi]
                .into_iter()
                .flat_map(|end| [end.saturating_sub(1), end, end.saturating_add(1)])
            {
                assert_eq!(
                    union.holds(point, &mut Budget::default()).unwrap(),
                    spans.iter().any(|&(lo, hi)| lo <= point && point < hi),
                    "point {point}, {spans:?}"
                );
            }
        }
    }

    #[test]
    fn coverage_holds_the_points_of_the_ranges_and_no_others() {
        const TOP: u64 = u64::MAX;
        // Touching, nested, repeated, empty, reversed, apart by one and at the
        // ends of the address space.
        for spans in [
            &[][..],
            &[(5, 5)],
            &[(5, 9), (9, 12)],
            &[(9, 12), (5, 9)],
            &[(5, 9), (10, 12)],
            &[(5, 20), (7, 9)],
            &[(5, 9), (5, 9), (5, 9)],
            &[(5, 9), (5, 20)],
            &[(8, 3), (1, 2)],
            &[(0, 1), (TOP - 1, TOP), (TOP, TOP)],
            &[(1, 4), (3, 6), (5, 8), (20, 21)],
        ] {
            assert_same_points(spans);
        }
        // Pseudo-random ranges from a fixed seed, so that a failure repeats.
        let mut state = 1u64;
        let mut next = move |bound: u64| {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            (state >> 33) % bound
        };
        for _ in 0..4000 {
            let space = 1 + next(80);
            let spans: Vec<(u64, u64)> = (0..next(12))
                .map(|_| {
                    let lo = next(space);
                    (lo, lo + next(10))
                })
                .collect();
            assert_same_points(&spans);
        }
    }

    #[test]
    fn a_literal_holds_the_bytes_past_its_first_one() {
        let literal = |va: u64, size: usize| CatalogLiteral {
            va: Va(va),
            text: String::new(),
            size,
        };
        // Lengths of nothing, one byte and three bytes, one literal inside
        // another and one at the top of the address space.
        let literals = [
            literal(10, 0),
            literal(20, 1),
            literal(30, 3),
            literal(40, 8),
            literal(42, 2),
            literal(u64::MAX - 1, 8),
        ];
        let literals: Vec<&CatalogLiteral> = literals.iter().collect();
        let interiors = literal_interiors(&literals, &mut Budget::default()).unwrap();
        for point in (0..60).chain(u64::MAX - 4..=u64::MAX) {
            assert_eq!(
                interiors.holds(point, &mut Budget::default()).unwrap(),
                literals.iter().any(|literal| {
                    literal.va.0 < point && point < literal.va.0.saturating_add(literal.size as u64)
                }),
                "point {point}"
            );
        }
    }

    #[test]
    fn coverage_charges_each_search_at_least_its_comparisons() {
        for len in (0..=260).chain([1023, 1024, 1025, 65_535, 65_536, 65_537]) {
            let spans: Vec<(u64, u64)> = (0..len).map(|n| (4 * n + 1, 4 * n + 3)).collect();
            let union = coverage(&spans, &mut Budget::default()).unwrap();
            let step = (len / 512).max(1) * 4 + 1;
            let mut most = 0;
            for point in (0..4 * len + 8).step_by(step as usize) {
                let mut budget = Budget::default();
                crate::LOOKED.set(0);
                union.holds(point, &mut budget).unwrap();
                let looked = crate::LOOKED.get();
                assert!(looked <= budget.used().work, "len {len}, point {point}");
                most = most.max(budget.used().work);
            }
            // The charge grows with the logarithm of the length.
            assert!(most <= search_work(len as usize) + 1, "len {len}");
        }
        // An empty union has nothing to search and charges nothing.
        let union = coverage(&[], &mut Budget::default()).unwrap();
        let mut budget = Budget::default();
        assert!(!union.holds(1, &mut budget).unwrap());
        assert_eq!(budget.used().work, 0);
    }

    #[test]
    fn coverage_is_refused_before_it_allocates_or_searches() {
        let spans: Vec<(u64, u64)> = (0..100).map(|n| (4 * n, 4 * n + 2)).collect();
        let mut budget = Budget::default();
        let union = coverage(&spans, &mut budget).unwrap();
        let used = budget.used();
        // One entry to collect and one to merge for each range, and each
        // comparison of the sort.
        let mut sorting = Budget::default();
        let mut sorted = spans.clone();
        budgeted_sort(&mut sorted, &mut sorting, |_, _| 1, |a, b| a.cmp(b)).unwrap();
        assert_eq!(used.work, 100 + sorting.used().work + 100);
        assert_eq!(used.memory_bytes, 100 * 16);
        let limited = |work, memory_bytes| {
            Budget::new(Limits {
                work,
                memory_bytes,
                ..Limits::default()
            })
        };
        assert!(coverage(&spans, &mut limited(used.work, used.memory_bytes)).is_ok());
        assert!(coverage(&spans, &mut limited(used.work - 1, used.memory_bytes)).is_err());
        assert!(coverage(&spans, &mut limited(used.work, used.memory_bytes - 1)).is_err());
        let mut budget = limited(search_work(100), 0);
        crate::LOOKED.set(0);
        assert!(union.holds(1, &mut budget).is_err());
        assert_eq!(crate::LOOKED.get(), 0);
    }

    #[test]
    fn both_searches_of_an_id_are_paid_before_they_run() {
        for len in [0, 1, 2, 3, 7, 63, 64, 65, 1000] {
            // Each id three times, so that a range has several entries.
            let sorted: Vec<i64> = (0..len as i64).map(|n| n / 3).collect();
            let need = 2 * search_work(len);
            for id in -1..=len as i64 / 3 + 1 {
                let search = |budget: &mut Budget| {
                    crate::LOOKED.set(0);
                    entries_of(
                        &sorted,
                        id,
                        |&entry| {
                            crate::look();
                            entry
                        },
                        budget,
                    )
                };
                let mut budget = Budget::default();
                let found = search(&mut budget).unwrap();
                assert!(crate::LOOKED.get() <= need, "len {len}, id {id}");
                assert_eq!(budget.used().work, need);
                assert_eq!(
                    sorted[found],
                    sorted
                        .iter()
                        .copied()
                        .filter(|&n| n == id)
                        .collect::<Vec<_>>()
                );
                let mut short = Budget::new(Limits {
                    work: need - 1,
                    ..Limits::default()
                });
                assert!(search(&mut short).is_err());
                assert_eq!(crate::LOOKED.get(), 0);
            }
        }
    }

    /// The image of one string table, its records at these RVAs and an address
    /// that only the data refers to.
    const RECORDS: u64 = string_table::BASE + 0x1310;
    const REFERENCED: u64 = string_table::BASE + 0x1320;

    /// The work of the lines of one resourcestring with three records, at
    /// `records` and the two addresses after it, among `names` named exports of
    /// which none is at a record and `others` more texts and records of other
    /// ids. `referenced` asks for the references of one more address, which no
    /// record of the text has. The search of the references and their grouping
    /// are not counted.
    fn resstring_work(records: u64, names: u32, others: i64, referenced: bool) -> u64 {
        let mut data = string_table::table_image(b"\x01\0Q\0");
        string_table::put_u32(&mut data, string_table::at(0x1400), REFERENCED as u32);
        let mut budget = Budget::default();
        let image = PeView::parse(&data, &mut budget).unwrap();
        let exports = ExportTable::parse(&image, &mut budget).unwrap();
        let mut catalog = crate::strings::catalog(&image, &exports, &mut budget).unwrap();
        let text = catalog.resources[0].clone();
        let records = [0, 4, 8].map(|offset| Va(records + offset));
        catalog.records = records.map(|record| (text.id, record)).to_vec();
        for other in 1..=others {
            let mut next = text.clone();
            next.id += other;
            catalog.records.push((next.id, Va(RECORDS)));
            catalog.resources.push(next);
        }
        catalog.export_names = (0..names)
            .map(|n| (Rva(0x10_0000 + n), n as usize, b"x".as_slice()))
            .collect();
        let mut wanted = records.to_vec();
        if referenced {
            wanted.push(Va(REFERENCED));
        }
        let mut index = ReferenceIndex::build(&image, &mut budget).unwrap();
        index.prepare_targets(&image, &wanted, &mut budget).unwrap();
        let mut apart = Budget::default();
        let refs = index
            .references_with_target(&image, &wanted, &mut apart)
            .unwrap();
        let groups = group_refs(refs, &mut apart).unwrap();
        assert_eq!(groups.len(), usize::from(referenced));
        let resources = ResourcePlan {
            needle: "Q",
            needle_repr: "'Q'",
            matches: vec![&text],
            wanted,
        };
        let mut budget = Budget::default();
        let mut plan = Plan::default();
        plan_resstrings(
            &mut plan,
            &image,
            &catalog,
            &mut index,
            resources,
            &mut budget,
        )
        .unwrap();
        budget.used().work - apart.used().work
    }

    #[test]
    fn a_resourcestring_line_pays_each_search_it_makes() {
        let base = resstring_work(RECORDS, 0, 0, false);
        // Each of the three records pays the search among the names, with one
        // more look, and a record outside the image has no name to search.
        assert_eq!(
            base - resstring_work(string_table::BASE - 0x1_0000, 0, 0, false),
            3 * (search_work(0) + 1)
        );
        for names in [1023, 4096] {
            assert_eq!(
                resstring_work(RECORDS, names, 0, false) - base,
                3 * (search_work(names as usize) - search_work(0))
            );
        }
        // Two searches among the texts and two among the records.
        assert_eq!(
            resstring_work(RECORDS, 0, 1000, false) - base,
            2 * (search_work(1001) - search_work(1)) + 2 * (search_work(1003) - search_work(3))
        );
        // Each record searches the references of its address.
        assert_eq!(
            resstring_work(RECORDS, 0, 0, true) - base,
            3 * (search_work(1) - search_work(0))
        );
    }

    #[test]
    fn each_resourcestring_pays_the_search_of_its_records() {
        let data = string_table::table_image(b"\x01\0Q\0");
        let mut budget = Budget::default();
        let image = PeView::parse(&data, &mut budget).unwrap();
        let exports = ExportTable::parse(&image, &mut budget).unwrap();
        let mut catalog = crate::strings::catalog(&image, &exports, &mut budget).unwrap();
        let other = (catalog.resources[0].id + 1, Va(RECORDS));
        let mut work = |records: Vec<(i64, Va)>| {
            catalog.records = records;
            let mut budget = Budget::default();
            let (matches, wanted) = resource_plan(&catalog, "Q", &mut budget).unwrap();
            assert_eq!((matches.len(), wanted.len()), (1, 0));
            budget.used().work
        };
        assert_eq!(
            work(vec![other]) - work(Vec::new()),
            2 * (search_work(1) - search_work(0))
        );
    }

    #[test]
    fn a_table_of_each_capacity_fits_its_bound() {
        /// The bytes that a set requests for `capacity` entries, and the
        /// capacity that it gets.
        fn requested<T: std::hash::Hash + Eq>(capacity: usize) -> (usize, u64) {
            let mut set = HashSet::<T>::new();
            crate::test_alloc::start();
            set.try_reserve(capacity).unwrap();
            let report = crate::test_alloc::stop();
            (set.capacity(), report.peak_real as u64)
        }
        for capacity in (3..=14).map(|bits| 7usize << (bits - 3)).chain([3]) {
            for (got, bytes, entry) in [
                {
                    let (got, bytes) = requested::<String>(capacity);
                    (got, bytes, size_of::<String>())
                },
                {
                    let (got, bytes) = requested::<(String, usize)>(capacity);
                    (got, bytes, size_of::<(String, usize)>())
                },
            ] {
                assert_eq!(got, capacity);
                assert!(
                    bytes <= table_bytes(capacity, entry),
                    "{capacity} entries of {entry} bytes ask {bytes}"
                );
            }
        }
    }

    #[test]
    fn the_charge_for_a_table_covers_it_at_every_size() {
        // The keys exist before the measure, so the heap it sees is that of
        // the two tables alone.
        let keys: Vec<(String, String)> = (0..14_337)
            .map(|n: u32| (n.to_string(), n.to_string()))
            .collect();
        let mut budget = Budget::default();
        let mut used = HashSet::new();
        let mut next_suffix = HashMap::new();
        crate::test_alloc::start();
        for (name, unique) in keys {
            let before = budget.used().memory_bytes;
            charge_table_growth(
                &mut budget,
                used.len(),
                used.capacity(),
                size_of::<String>(),
            )
            .unwrap();
            charge_table_growth(
                &mut budget,
                next_suffix.len(),
                next_suffix.capacity(),
                size_of::<(String, usize)>(),
            )
            .unwrap();
            crate::test_alloc::charge((budget.used().memory_bytes - before) as i64);
            let most = (
                grown_capacity(used.capacity()),
                grown_capacity(next_suffix.capacity()),
            );
            used.try_reserve(1).unwrap();
            next_suffix.try_reserve(1).unwrap();
            assert!(used.capacity() <= most.0 && next_suffix.capacity() <= most.1);
            used.insert(unique);
            next_suffix.insert(name, 1usize);
        }
        let report = crate::test_alloc::stop();
        assert!(report.events > 0 && report.worst_excess <= 0, "{report:?}");
    }

    #[test]
    fn the_table_of_a_flag_name_is_refused_before_it_grows() {
        let limited = |memory_bytes| {
            Budget::new(Limits {
                memory_bytes,
                ..Limits::default()
            })
        };
        let bytes = table_bytes(3, size_of::<String>());
        assert!(charge_table_growth(&mut limited(bytes), 0, 0, size_of::<String>()).is_ok());
        assert!(charge_table_growth(&mut limited(bytes - 1), 0, 0, size_of::<String>()).is_err());
        // A table with room grows nothing.
        assert!(charge_table_growth(&mut limited(0), 2, 3, size_of::<String>()).is_ok());
    }

    #[test]
    fn flag_names_cost_at_least_what_they_allocate() {
        // Each side of growths of the tables, with distinct names and with one
        // name repeated, which only the set of names keeps anew.
        for count in [
            1, 2, 3, 4, 7, 8, 14, 15, 28, 29, 56, 57, 448, 449, 14_336, 14_337u64,
        ] {
            for repeated in [false, true] {
                let names: Vec<String> = (0..count)
                    .map(|n| if repeated { 0 } else { n }.to_string())
                    .collect();
                let mut budget = Budget::default();
                let mut used = HashSet::new();
                let mut next_suffix = HashMap::new();
                crate::test_alloc::start();
                for (at, name) in names.iter().enumerate() {
                    emit_flag(
                        &mut std::io::sink(),
                        &mut budget,
                        &mut used,
                        &mut next_suffix,
                        name,
                        1,
                        Va(0x401000 + at as u64),
                    )
                    .unwrap();
                }
                let report = crate::test_alloc::stop();
                let charged = budget.used().memory_bytes;
                assert!(
                    report.peak_real <= charged as i64,
                    "{count} names, repeated {repeated}, {charged} charged, {report:?}"
                );
            }
        }
    }

    #[test]
    fn one_flag_on_empty_tables_is_charged_exactly() {
        const LEN: u64 = 100;
        let name = "a".repeat(LEN as usize);
        let emit = |out: &mut Vec<u8>,
                    budget: &mut Budget,
                    used: &mut HashSet<String>,
                    next_suffix: &mut HashMap<String, usize>| {
            emit_flag(out, budget, used, next_suffix, &name, 1, Va(0x401000))
        };
        let names = table_bytes(3, size_of::<String>());
        let suffixes = table_bytes(3, size_of::<(String, usize)>());
        // The name being built and the copy that each table keeps.
        let before_tables = (LEN + 32) + 2 * LEN;

        let mut out = Vec::new();
        let mut budget = Budget::default();
        emit(
            &mut out,
            &mut budget,
            &mut HashSet::new(),
            &mut HashMap::new(),
        )
        .unwrap();
        let used = budget.used();
        assert_eq!(
            used.memory_bytes,
            before_tables + names + suffixes + (LEN + 40)
        );
        // The scan of the name, its lookup, the copies, and the line, built and
        // written without its end.
        let written = out.len() as u64 - 1;
        assert_eq!(used.work, LEN + (LEN + 8) + 2 * LEN + (LEN + 40) + written);

        // Each table is paid before it exists.
        for (memory_bytes, capacities) in [
            (before_tables + names - 1, (0, 0)),
            (before_tables + names + suffixes - 1, (3, 0)),
        ] {
            let mut budget = Budget::new(Limits {
                memory_bytes,
                ..Limits::default()
            });
            let (mut used, mut next_suffix) = (HashSet::new(), HashMap::new());
            assert!(emit(&mut Vec::new(), &mut budget, &mut used, &mut next_suffix).is_err());
            assert_eq!((used.capacity(), next_suffix.capacity()), capacities);
        }
    }

    #[test]
    fn flag_collisions_keep_order_and_cross_base_suffixes() {
        let mut out = Vec::new();
        let mut budget = Budget::default();
        let mut used = HashSet::new();
        let mut next_suffix = HashMap::new();
        for (index, name) in ["same", "same_1", "same", "same_2", "same_1", "same"]
            .into_iter()
            .enumerate()
        {
            emit_flag(
                &mut out,
                &mut budget,
                &mut used,
                &mut next_suffix,
                name,
                1,
                Va(0x401000 + index as u64),
            )
            .unwrap();
        }
        let names = String::from_utf8(out)
            .unwrap()
            .lines()
            .map(|line| line.split_whitespace().nth(1).unwrap().to_owned())
            .collect::<Vec<_>>();
        assert_eq!(
            names,
            ["same", "same_1", "same_2", "same_2_1", "same_1_1", "same_3"]
        );
    }

    #[test]
    fn thousands_of_equal_flag_names_stay_unique() {
        let mut out = Vec::new();
        let mut budget = Budget::default();
        let mut used = HashSet::new();
        let mut next_suffix = HashMap::new();
        for index in 0..2000 {
            emit_flag(
                &mut out,
                &mut budget,
                &mut used,
                &mut next_suffix,
                "same",
                1,
                Va(0x401000 + index),
            )
            .unwrap();
        }
        assert_eq!(used.len(), 2000);
        assert_eq!(String::from_utf8(out).unwrap().lines().count(), 2000);
    }
}
