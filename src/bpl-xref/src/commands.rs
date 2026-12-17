use std::collections::{HashMap, HashSet};
use std::io::Write;
use std::mem::size_of;

use memchr::{memchr_iter, memmem};

use crate::dfm::{json_form, list_line, read_forms, safe_text, text_lines};
use crate::events::EventResolver;
use crate::rtti::{
    ClassIndex, EnumScan, EnumValues, MethodTarget, Parent, PublishedMethod, enumerated_types,
    identifier, imported_class, method_target,
};
use crate::strings::{
    CatalogLiteral, StringCatalog, all_literals, budgeted_sort, catalog, export_name,
    for_each_section_bytes, in_code, literal_catalog_at, pchar_catalog_at, repr_with_budget,
    safe_bytes,
};
use crate::symbols::{
    ExportKind, ExportTable, ImportTable, ImportTarget, Relocations, TableIssue, TableState,
    TableStatus, classify_export_name,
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

#[derive(Debug, Default)]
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
    image: &PeView<'_>,
    exports: &ExportTable<'_>,
    needles: &[String],
    budget: &mut Budget,
) -> Result<CommandReport> {
    let catalog = catalog(image, exports, budget)?;
    let context = DescribeContext::new(image, &catalog.export_names, budget)?;
    let mut index = ReferenceIndex::build(image, budget)?;
    let mut any_match = false;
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
        let mut raw_matches = Vec::new();
        for encoding in [RawEncoding::Ansi, RawEncoding::Utf16] {
            if let Some(pattern) = encoding.encode(needle, budget)? {
                let step = encoding.step();
                let mut callback = |budget: &mut Budget, offset: usize| -> Result<()> {
                    budget.work(12)?;
                    let kind = literal_kind(image.data(), offset, pattern.len(), encoding);
                    budget.work(step as u64)?;
                    let terminated = terminated(image.data(), offset, pattern.len(), step);
                    let mut in_table = false;
                    if !catalog.string_ranges.is_empty() {
                        budget.work((catalog.string_ranges.len() + 1) as u64)?;
                        in_table = catalog
                            .string_ranges
                            .iter()
                            .any(|&(lo, hi)| lo <= offset as u64 && (offset as u64) < hi);
                    }
                    for rva in rvas_for_offset(image, offset as u64, budget)? {
                        let va = Va(image.image_base().0 + u64::from(rva.0));
                        let mut in_holder = false;
                        if !holders.is_empty() {
                            budget.work((holders.len() + 1) as u64)?;
                            in_holder = holders
                                .iter()
                                .any(|lit| lit.va < va && va.0 < lit.va.0 + lit.size as u64);
                        }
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
        let (resource_matches, wanted) = resource_plan(&catalog, needle, budget)?;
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
            write_line(out, budget, &line)?;
            let mut raw_targets = Vec::new();
            budget.push(&mut raw_targets, raw.va)?;
            if raw.kind == Some("ShortString")
                && let Some(length_va) = raw.va.0.checked_sub(1)
            {
                budget.push(&mut raw_targets, Va(length_va))?;
                let line = budgeted_format(budget, 48, || {
                    format!("    length byte at 0x{length_va:08x}")
                })?;
                write_line(out, budget, &line)?;
            }
            let refs = index.references_with_kind(image, &raw_targets, budget)?;
            if refs.is_empty() {
                write_line(out, budget, "    no direct references")?;
            } else {
                print_ref_sites(out, budget, image, &context, refs.iter().copied())?;
                if refs.iter().any(|(is_ref, _)| !is_ref) {
                    write_line(
                        out,
                        budget,
                        "    (run `bpl-xref calls` on a ptr address to find the code that reads it)",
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
            write_line(out, budget, &line)?;
            let targets = [holder.va];
            let refs = index.references_with_kind(image, &targets, budget)?;
            if refs.is_empty() {
                write_line(out, budget, "    no direct references")?;
            } else {
                print_ref_sites(out, budget, image, &context, refs.iter().copied())?;
            }
        }
        let plan = ResourcePlan {
            needle,
            needle_repr: &needle_repr,
            matches: resource_matches,
            wanted,
        };
        print_resstrings(out, image, &catalog, &mut index, &context, plan, budget)?;
    }
    let export_issues = exports.status().issues().collect::<Vec<_>>();
    Ok(CommandReport {
        matched: any_match,
        resources: catalog.resource_state,
        resource_issues: catalog.resource_issues,
        relocations: catalog.relocation_state,
        relocation_issues: catalog.relocation_issues,
        exports: exports.status().state(),
        export_issues,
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
            events: Some(resolver.report()),
        });
    };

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
        events: None,
    })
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

    let (literals, pchars, status) = if let Some((lo, hi)) = range {
        let (literals, pchars, status) = range_literals(image, lo, hi, budget)?;
        (literals, pchars, status)
    } else {
        all_literals(image, budget)?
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
        relocations: status.state(),
        relocation_issues,
        imports: imports.status().state(),
        import_issues,
    })
}

/// The structural description of an address, the nearest prologue and the
/// exported functions around it, as the Python reference gives it without a
/// decoder.
pub(crate) struct DescribeContext {
    sections: Vec<(Rva, Vec<(u32, Va)>)>,
    funcs: Vec<(Va, Vec<u8>)>,
    func_addrs: Vec<Va>,
}

impl DescribeContext {
    /// `export_names` are the named exports by RVA, as the string catalog
    /// keeps them.
    pub(crate) fn new(
        image: &PeView<'_>,
        export_names: &[(Rva, usize, &[u8])],
        budget: &mut Budget,
    ) -> Result<Self> {
        let mut sections: Vec<(Rva, Vec<(u32, Va)>)> = Vec::new();
        for_each_section_bytes(image, true, budget, |budget, va, bytes| {
            budget.work(bytes.len() as u64)?;
            let Some(rva) = image.va_to_rva(va) else {
                return Ok(());
            };
            let mut prologues = Vec::new();
            if bytes.len() >= PROLOGUE.len() {
                for offset in 0..=bytes.len() - PROLOGUE.len() {
                    if &bytes[offset..offset + PROLOGUE.len()] == PROLOGUE {
                        budget.push(&mut prologues, (offset as u32, Va(va.0 + offset as u64)))?;
                    }
                }
            }
            if !prologues.is_empty() {
                budget.push(&mut sections, (rva, prologues))?;
            }
            Ok(())
        })?;
        budget.sort(sections.len())?;
        sections.sort_unstable_by_key(|&(rva, _)| rva);

        let mut funcs = Vec::new();
        for &(rva, _, name) in export_names {
            if classify_export_name(name) == ExportKind::Data {
                continue;
            }
            let va = Va(image.image_base().0 + u64::from(rva.0));
            if !in_code(image, va) {
                continue;
            }
            budget.work(name.len() as u64)?;
            budget.reserve(name.len() as u64)?;
            budget.push(&mut funcs, (va, name.to_vec()))?;
        }
        budget.sort(funcs.len())?;
        budgeted_sort(
            &mut funcs,
            budget,
            |left: &(Va, Vec<u8>), right: &(Va, Vec<u8>)| {
                (left.1.len().min(right.1.len()) as u64).saturating_add(1)
            },
            |left, right| left.0.cmp(&right.0).then_with(|| left.1.cmp(&right.1)),
        )?;
        let mut func_addrs = Vec::new();
        for &(va, _) in &funcs {
            budget.push(&mut func_addrs, va)?;
        }
        Ok(Self {
            sections,
            funcs,
            func_addrs,
        })
    }

    fn describe(&self, image: &PeView<'_>, va: Va, budget: &mut Budget) -> Result<Vec<String>> {
        if let Some(line) = Self::section_line(image, va, budget)? {
            return Ok(vec![line]);
        }
        let mut lines = Vec::new();
        if let Some(line) = self.prologue_line(image, va, budget)? {
            budget.push(&mut lines, line)?;
        }
        self.export_lines(va, budget, &mut lines)?;
        Ok(lines)
    }

    /// `in section NAME` for an address outside code, the whole description
    /// of such an address.
    pub(crate) fn section_line(
        image: &PeView<'_>,
        va: Va,
        budget: &mut Budget,
    ) -> Result<Option<String>> {
        let Some(rva) = image.va_to_rva(va) else {
            return Ok(Some("in section ?".to_owned()));
        };
        if in_code(image, va) {
            return Ok(None);
        }
        let name = if let Some(section) = image.section_at(rva) {
            let end = section.name.iter().position(|&b| b == 0).unwrap_or(8);
            budgeted_safe_bytes(&section.name[..end], budget)?
        } else {
            "?".to_owned()
        };
        let capacity = name.len().saturating_add(16);
        Ok(Some(budgeted_format(budget, capacity, || {
            format!("in section {name}")
        })?))
    }

    /// The nearest prologue that ends before `va` in its section, not
    /// checked to reach it.
    pub(crate) fn prologue_line(
        &self,
        image: &PeView<'_>,
        va: Va,
        budget: &mut Budget,
    ) -> Result<Option<String>> {
        let Some((rva, section)) = image
            .va_to_rva(va)
            .and_then(|rva| image.section_at(rva).map(|section| (rva, section)))
        else {
            return Ok(None);
        };
        let delta = rva.0 - section.rva.0;
        let lookup = u64::from((self.sections.len().max(1) as u64).ilog2() + 1);
        budget.work(lookup)?;
        let Ok(index) = self
            .sections
            .binary_search_by_key(&section.rva, |&(key, _)| key)
        else {
            return Ok(None);
        };
        let Some(prologue) = prologue_before(&self.sections[index].1, delta) else {
            return Ok(None);
        };
        Ok(Some(budgeted_format(budget, 64, || {
            format!(
                "nearest prologue 0x{:08x}, not checked to reach it",
                prologue.0
            )
        })?))
    }

    /// `prev export` and `next export` around `va`.
    pub(crate) fn export_lines(
        &self,
        va: Va,
        budget: &mut Budget,
        lines: &mut Vec<String>,
    ) -> Result<()> {
        let lookup = u64::from((self.func_addrs.len().max(1) as u64).ilog2() + 1);
        budget.work(lookup)?;
        let index = self.func_addrs.partition_point(|&addr| addr <= va);
        if index > 0 {
            let (addr, name) = &self.funcs[index - 1];
            let rendered = budgeted_safe_bytes(name, budget)?;
            let capacity = rendered.len().saturating_add(32);
            let line = budgeted_format(budget, capacity, || {
                format!("prev export 0x{:08x} {rendered}", addr.0)
            })?;
            budget.push(lines, line)?;
        }
        if index < self.funcs.len() {
            let (addr, name) = &self.funcs[index];
            let rendered = budgeted_safe_bytes(name, budget)?;
            let capacity = rendered.len().saturating_add(32);
            let line = budgeted_format(budget, capacity, || {
                format!("next export 0x{:08x} {rendered}", addr.0)
            })?;
            budget.push(lines, line)?;
        }
        Ok(())
    }
}

fn prologue_before(prologues: &[(u32, Va)], delta: u32) -> Option<Va> {
    prologues
        .partition_point(|&(offset, _)| {
            (offset as usize).saturating_add(PROLOGUE.len()) <= delta as usize
        })
        .checked_sub(1)
        .map(|at| prologues[at].1)
}

fn print_ref_sites<W: Write>(
    out: &mut W,
    budget: &mut Budget,
    image: &PeView<'_>,
    context: &DescribeContext,
    sites: impl Iterator<Item = (bool, Va)>,
) -> Result<()> {
    let mut refs: Vec<(bool, Va)> = Vec::new();
    for item in sites {
        budget.push(&mut refs, item)?;
    }
    budget.sort(refs.len())?;
    refs.sort_unstable_by_key(|&(_, site)| site);
    for (is_ref, site) in refs {
        let kind = if is_ref { "ref" } else { "ptr" };
        let line = budgeted_format(budget, 32, || format!("    {kind} 0x{:08x}", site.0))?;
        write_line(out, budget, &line)?;
        for line in context.describe(image, site, budget)? {
            let capacity = line.len().saturating_add(8);
            let rendered = budgeted_format(budget, capacity, || format!("        {line}"))?;
            write_line(out, budget, &rendered)?;
        }
    }
    Ok(())
}

fn print_resstrings<W: Write>(
    out: &mut W,
    image: &PeView<'_>,
    catalog: &StringCatalog<'_>,
    index: &mut ReferenceIndex,
    context: &DescribeContext,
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
        let start = catalog
            .resources
            .partition_point(|other| other.id < text.id);
        let end = catalog
            .resources
            .partition_point(|other| other.id <= text.id);
        let languages = end - start;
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
        write_line(out, budget, &line)?;
        let rec_start = catalog.records.partition_point(|&(id, _)| id < text.id);
        let rec_end = catalog.records.partition_point(|&(id, _)| id <= text.id);
        if rec_start == rec_end {
            write_line(
                out,
                budget,
                "    no resourcestring record, the string table may not come from Delphi code",
            )?;
            continue;
        }
        for &(_, record_va) in &catalog.records[rec_start..rec_end] {
            let rva = image.va_to_rva(record_va);
            let name = rva.and_then(|rva| export_name(&catalog.export_names, rva));
            if let Some(name) = name {
                let rendered = budgeted_safe_bytes(name, budget)?;
                let capacity = rendered.len().saturating_add(32);
                let line = budgeted_format(budget, capacity, || {
                    format!("    record 0x{:08x} {rendered}", record_va.0)
                })?;
                write_line(out, budget, &line)?;
            } else {
                let line =
                    budgeted_format(budget, 32, || format!("    record 0x{:08x}", record_va.0))?;
                write_line(out, budget, &line)?;
            }
            let lookup = u64::from((groups.len().max(1) as u64).ilog2() + 1);
            budget.work(lookup)?;
            let group = groups.binary_search_by_key(&record_va, |&(target, _)| target);
            if let Ok(index) = group {
                print_ref_sites(out, budget, image, context, groups[index].1.iter().copied())?;
            } else if name.is_some() {
                write_line(
                    out,
                    budget,
                    "    no references here, other packages load it through the export",
                )?;
            } else {
                write_line(out, budget, "    no references")?;
            }
        }
    }
    Ok(())
}

type RefGroups = Vec<(Va, Vec<(bool, Va)>)>;

fn group_refs(refs: Vec<(bool, Va, Va)>, budget: &mut Budget) -> Result<RefGroups> {
    let mut pairs = Vec::new();
    for (is_ref, site, target) in refs {
        budget.push(&mut pairs, (target, is_ref, site))?;
    }
    budget.sort(pairs.len())?;
    pairs.sort_unstable_by_key(|&(target, _, site)| (target, site));
    budget.work(pairs.len() as u64)?;
    pairs.dedup();
    let mut groups: Vec<(Va, Vec<(bool, Va)>)> = Vec::new();
    for (target, is_ref, site) in pairs {
        if groups.last().is_none_or(|&(last, _)| last != target) {
            budget.push(&mut groups, (target, Vec::new()))?;
        }
        let index = groups.len() - 1;
        budget.push(&mut groups[index].1, (is_ref, site))?;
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
        let lookup = u64::from((catalog.records.len().max(1) as u64).ilog2() + 1);
        budget.work(lookup.saturating_mul(2))?;
        let start = catalog.records.partition_point(|&(id, _)| id < text.id);
        let end = catalog.records.partition_point(|&(id, _)| id <= text.id);
        for &(_, va) in &catalog.records[start..end] {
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
    let table_entry = unique.len().saturating_add(name.len()).saturating_add(128);
    budget.reserve(table_entry as u64)?;
    budget.work((unique.len().saturating_add(name.len())) as u64)?;
    used.try_reserve(1).map_err(|_| Error::Allocation)?;
    next_suffix.try_reserve(1).map_err(|_| Error::Allocation)?;
    next_suffix.insert(name.to_owned(), suffix);
    used.insert(unique.clone());
    let capacity = unique.len().saturating_add(40);
    let line = budgeted_format(budget, capacity, || {
        format!("f+ {unique} {size} @ 0x{:08x}", va.0)
    })?;
    write_line(out, budget, &line)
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
) -> CommandResult<(Vec<CatalogLiteral>, Vec<CatalogLiteral>, TableStatus)> {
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
    for va in targets.iter().copied() {
        if let Some(literal) = literal_catalog_at(image, va, budget)? {
            budget.push(&mut literals, literal)?;
        }
    }
    for va in targets {
        if let Some(pchar) = pchar_catalog_at(image, va, budget)? {
            budget.push(&mut pchars, pchar)?;
        }
    }
    Ok((literals, pchars, status))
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

fn vmt_report(index: &ClassIndex, budget: &mut Budget) -> Result<VmtReport> {
    let mut issues = Vec::new();
    for &(issue, count) in index.relocation_issues() {
        budget.push(&mut issues, (issue, count))?;
    }
    let mut report = VmtReport {
        relocations: index.relocation_state(),
        relocation_issues: issues,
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
    let mut report = vmt_report(&index, budget)?;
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
        let mut query = Vec::with_capacity(name.len());
        let mut possible = true;
        for character in name.chars() {
            match u8::try_from(u32::from(character)) {
                Ok(byte) => query.push(byte),
                Err(_) => {
                    possible = false;
                    break;
                }
            }
        }
        budget.push(&mut queries, possible.then_some(query))?;
    }
    let EnumScan {
        types: found,
        ambiguous,
        unmapped,
        unrecovered,
    } = enumerated_types(image, imports, &queries, budget)?;
    let report = EnumReport {
        ambiguous,
        unmapped,
        unrecovered,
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
    fn prologue_must_end_before_the_queried_address() {
        let prologues = [(0xfd, Va(0x4010fd)), (0xfe, Va(0x4010fe))];
        assert_eq!(prologue_before(&prologues, 0x100), Some(Va(0x4010fd)));
        assert_eq!(prologue_before(&prologues, 0x101), Some(Va(0x4010fe)));
        assert_eq!(prologue_before(&prologues, 0xff), None);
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
