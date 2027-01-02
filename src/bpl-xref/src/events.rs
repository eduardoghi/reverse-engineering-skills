//! Association between DFM event properties and Delphi methods.
//!
//! The form tree comes from the DFM parser, the classes and published tables
//! from the RTTI/VMT index, and the exported functions from the export table.
//! Presentation stays in the command layer; this module returns rendered
//! resolution lines for the event writer.

use std::collections::{HashMap, HashSet};
use std::fmt::{self, Write as _};
use std::rc::Rc;

use crate::commands::TableSummary;
use crate::dfm::{
    DfmObject, DfmProp, DfmValue, FLAG_INLINE, push_str_budgeted, reserve_string, safe_text,
};
use crate::hash_bytes::{charge_growth, table_bytes};
use crate::rtti::{ClassIndex, MethodTarget, method_target};
use crate::strings::{budgeted_sort, safe_budgeted};
use crate::symbols::{
    ExportKind, ExportTable, ExportTarget, ImportTable, TableIssue, TableState,
    classify_export_name, classify_work,
};
use crate::{Budget, Error, PeView, Result, Va};

const MAX_CANDIDATES: usize = 10;

#[derive(Debug, Default)]
pub struct EventReport {
    pub relocations: TableState,
    pub relocation_issues: Vec<(TableIssue, u64)>,
    pub exports: TableSummary,
    pub imports: TableSummary,
    pub methods: TableSummary,
    pub ancestry: TableSummary,
    pub skipped_targets: u64,
    pub ambiguous: u64,
    pub uncertain: u64,
    /// Classes that [`ClassIndex`] does not read, one of which may be that of
    /// a form.
    pub unread_classes: u64,
}

#[derive(Clone, Debug)]
pub struct DfmEvent {
    pub owner: String,
    pub component: String,
    pub event: String,
    pub handler: String,
}

struct ExportedFunction {
    va: Va,
    name: Vec<u8>,
    #[allow(dead_code)]
    unit: String,
    class: String,
    method: String,
}

struct PublishedHit {
    class: Vec<u8>,
    method: Vec<u8>,
    code: Va,
    target: MethodTarget,
}

struct InvalidExport {
    name: Vec<u8>,
    va: Option<Va>,
    label: &'static str,
}

pub struct EventResolver<'a> {
    image: &'a PeView<'a>,
    imports: &'a ImportTable<'a>,
    index: &'a ClassIndex,
    functions: Vec<ExportedFunction>,
    by_class: HashMap<(String, String), Vec<usize>>,
    by_method: HashMap<String, Vec<usize>>,
    exported_by_class: HashMap<String, Vec<String>>,
    invalid_by_class: HashMap<(String, String), Vec<InvalidExport>>,
    methods_cache: HashMap<String, Rc<HashSet<String>>>,
    vmts_cache: HashMap<String, Rc<Vec<Va>>>,
    report: EventReport,
}

impl<'a> EventResolver<'a> {
    pub fn new(
        image: &'a PeView<'a>,
        imports: &'a ImportTable<'a>,
        index: &'a ClassIndex,
        exports: &ExportTable<'a>,
        budget: &mut Budget,
    ) -> Result<Self> {
        let mut report = EventReport {
            relocations: index.relocation_state(),
            relocation_issues: Vec::new(),
            ..EventReport::default()
        };
        for &(issue, count) in index.relocation_issues() {
            budget.push(&mut report.relocation_issues, (issue, count))?;
        }
        report.exports.merge(exports.status(), budget)?;
        report.imports.merge(imports.status(), budget)?;

        let mut functions = Vec::new();
        let mut invalid_by_class: HashMap<(String, String), Vec<InvalidExport>> = HashMap::new();
        for name in exports.names() {
            budget.work(classify_work(name.name))?;
            if classify_export_name(name.name) == ExportKind::Data {
                continue;
            }
            let Some((unit, class, method)) = parse_exported_method(name.name) else {
                continue;
            };
            let unit = latin1_lower(unit, budget)?;
            let class = latin1_lower(class, budget)?;
            let method = latin1_lower(method, budget)?;
            budget.work(exports.ordinal_work())?;
            let (valid, va, label) = match exports.by_ordinal(name.ordinal) {
                Some(ExportTarget::Address(rva)) => match image.rva_to_va(rva) {
                    Some(va) => match method_target(image, imports, va, budget)? {
                        MethodTarget::Code => (true, Some(va), "code"),
                        other => (false, Some(va), target_label(other)),
                    },
                    None => (false, None, "outside image"),
                },
                Some(ExportTarget::Forwarder(_)) => (false, None, "forwarder"),
                Some(ExportTarget::Invalid(_)) => (false, None, "invalid export"),
                Some(ExportTarget::Hole) | None => (false, None, "missing export"),
            };
            budget.work(name.name.len() as u64)?;
            budget.reserve(name.name.len() as u64)?;
            if valid {
                budget.push(
                    &mut functions,
                    ExportedFunction {
                        va: va.expect("valid export has an address"),
                        name: name.name.to_vec(),
                        unit,
                        class,
                        method,
                    },
                )?;
                continue;
            }
            report.skipped_targets = report.skipped_targets.saturating_add(1);
            let key_len = class.len() as u64 + method.len() as u64 + 2;
            budget.work(key_len)?;
            add_invalid(
                &mut invalid_by_class,
                (class, method),
                InvalidExport {
                    name: name.name.to_vec(),
                    va,
                    label,
                },
                budget,
            )?;
        }
        budgeted_sort(
            &mut functions,
            budget,
            |left, right| (left.name.len().min(right.name.len()) + 1) as u64,
            |left, right| {
                left.va
                    .cmp(&right.va)
                    .then_with(|| left.name.cmp(&right.name))
            },
        )?;

        let (by_class, by_method, exported_by_class) = build_function_maps(&functions, budget)?;

        Ok(Self {
            image,
            imports,
            index,
            functions,
            by_class,
            by_method,
            exported_by_class,
            invalid_by_class,
            methods_cache: HashMap::new(),
            vmts_cache: HashMap::new(),
            report,
        })
    }

    pub fn report(self) -> EventReport {
        self.report
    }

    pub fn count_events(&mut self, object: &DfmObject<'_>, budget: &mut Budget) -> Result<usize> {
        self.count_object(object, None, budget)
    }

    pub fn collect_events(
        &mut self,
        object: &DfmObject<'_>,
        budget: &mut Budget,
    ) -> Result<Vec<DfmEvent>> {
        let mut events = Vec::new();
        self.collect_object(object, None, &mut events, budget)?;
        Ok(events)
    }

    /// Lines printed below one `component.event = handler` line. Exact
    /// exported methods come first, then published methods of the class or
    /// its ancestors, then guarded candidates by method name.
    pub fn resolve(
        &mut self,
        owner: &str,
        handler: &str,
        budget: &mut Budget,
    ) -> Result<Vec<String>> {
        let owner_lower = lower_text(owner, budget)?;
        let handler_lower = lower_text(handler, budget)?;
        // The copy of the key, and its search in each of the two maps.
        let key_work = (owner_lower.len() + handler_lower.len() + 2) as u64;
        budget.work(3 * key_work)?;
        budget.reserve((owner_lower.len() + handler_lower.len() + 64) as u64)?;
        let key = (owner_lower.clone(), handler_lower.clone());
        let exact = match self.by_class.get(&key) {
            Some(indices) => {
                let mut copied = Vec::new();
                for &index in indices {
                    budget.work(1)?;
                    budget.push(&mut copied, index)?;
                }
                copied
            }
            None => Vec::new(),
        };
        let mut invalid_lines = Vec::new();
        let mut invalid_count = 0u64;
        if let Some(entries) = self.invalid_by_class.get(&key) {
            for entry in entries {
                invalid_count = invalid_count.saturating_add(1);
                let name = safe_budgeted(&entry.name, budget)?;
                let capacity = name.len().saturating_add(64);
                let line = budgeted_line(budget, capacity, |out| {
                    if let Some(va) = entry.va {
                        write!(
                            out,
                            "    ? 0x{:08x} {name} (exported, {})",
                            va.0, entry.label
                        )
                    } else {
                        write!(out, "    ? {name} (exported, {})", entry.label)
                    }
                })?;
                budget.push(&mut invalid_lines, line)?;
            }
        }
        let exports_incomplete = !matches!(
            self.report.exports.state,
            TableState::Complete | TableState::Absent
        );
        if !exact.is_empty() {
            let mut distinct = HashSet::new();
            for &index in &exact {
                insert_address(&mut distinct, self.functions[index].va.0, budget)?;
            }
            let certain = distinct.len() == 1 && !exports_incomplete && invalid_count == 0;
            let mut lines = Vec::new();
            for &index in &exact {
                let function = &self.functions[index];
                let name = safe_budgeted(&function.name, budget)?;
                let capacity = name.len().saturating_add(24);
                let line = budgeted_line(budget, capacity, |out| {
                    if certain {
                        write!(out, "    0x{:08x} {name}", function.va.0)
                    } else {
                        write!(out, "    ? 0x{:08x} {name}", function.va.0)
                    }
                })?;
                budget.push(&mut lines, line)?;
            }
            if certain {
                return Ok(lines);
            }
            for line in invalid_lines {
                budget.push(&mut lines, line)?;
            }
            for message in self.exact_messages(
                owner,
                handler,
                distinct.len(),
                invalid_count,
                exports_incomplete,
                budget,
            )? {
                budget.push(&mut lines, message)?;
            }
            if distinct.len() > 1 {
                self.report.ambiguous = self.report.ambiguous.saturating_add(1);
            }
            self.report.uncertain = self.report.uncertain.saturating_add(1);
            return Ok(lines);
        }
        let precedence_uncertain = exports_incomplete || invalid_count > 0;
        let published =
            self.published_handler(owner, &handler_lower, precedence_uncertain, budget)?;
        if !published.is_empty() {
            return Ok(published);
        }
        let mut lines = self.candidates(owner, &handler_lower, budget)?;
        if precedence_uncertain {
            let owner = safe_text(owner, budget)?;
            let handler = safe_text(handler, budget)?;
            let capacity = owner
                .len()
                .saturating_add(handler.len())
                .saturating_add(160);
            let line = budgeted_line(budget, capacity, |out| {
                write!(
                    out,
                    "    ? the export table is incomplete or an exported target was discarded, so {owner}.{handler} is not proven"
                )
            })?;
            budget.push(&mut lines, line)?;
        }
        Ok(lines)
    }

    fn exact_messages(
        &self,
        owner: &str,
        handler: &str,
        distinct: usize,
        invalid: u64,
        exports_incomplete: bool,
        budget: &mut Budget,
    ) -> Result<Vec<String>> {
        let mut lines = Vec::new();
        let owner = safe_text(owner, budget)?;
        let handler = safe_text(handler, budget)?;
        if distinct > 1 {
            let capacity = owner.len().saturating_add(handler.len()).saturating_add(96);
            let line = budgeted_line(budget, capacity, |out| {
                write!(
                    out,
                    "    ? {distinct} distinct targets for {owner}.{handler}, the owning unit is ambiguous"
                )
            })?;
            budget.push(&mut lines, line)?;
        }
        if invalid > 0 {
            let line = budgeted_line(budget, 96, |out| {
                write!(
                    out,
                    "    ? {invalid} exported target(s) for {owner}.{handler} have no file-backed code"
                )
            })?;
            budget.push(&mut lines, line)?;
        }
        if exports_incomplete {
            let capacity = owner
                .len()
                .saturating_add(handler.len())
                .saturating_add(128);
            let line = budgeted_line(budget, capacity, |out| {
                write!(
                    out,
                    "    ? the export table is incomplete, so {owner}.{handler} is not proven"
                )
            })?;
            budget.push(&mut lines, line)?;
        }
        Ok(lines)
    }

    fn methods_of(&mut self, owner: &str, budget: &mut Budget) -> Result<Rc<HashSet<String>>> {
        budget.work((owner.len() + 1) as u64)?;
        if let Some(methods) = self.methods_cache.get(owner) {
            return Ok(Rc::clone(methods));
        }
        let owner_lower = lower_text(owner, budget)?;
        let mut names: HashSet<String> = HashSet::new();
        budget.work((owner_lower.len() + 1) as u64)?;
        if let Some(methods) = self.exported_by_class.get(&owner_lower) {
            for method in methods {
                insert_method_name(&mut names, method, budget)?;
            }
        }
        let vmts = self.vmts_of(owner, budget)?;
        for &vmt in vmts.iter() {
            let ancestry = self.index.ancestry(self.image, self.imports, vmt, budget)?;
            self.report.ancestry.merge(&ancestry.status, budget)?;
            for cls in ancestry.chain {
                let Some(class) = self.index.class(cls) else {
                    continue;
                };
                let class_lower = latin1_lower(&class.name, budget)?;
                budget.work((class_lower.len() + 1) as u64)?;
                if let Some(methods) = self.exported_by_class.get(&class_lower) {
                    for method in methods {
                        insert_method_name(&mut names, method, budget)?;
                    }
                }
                let table = self.index.published_methods(self.image, cls, budget)?;
                self.report.methods.merge(&table.status, budget)?;
                for method in table.methods {
                    let lower = latin1_lower(&method.name, budget)?;
                    insert_method_name(&mut names, &lower, budget)?;
                }
            }
        }
        let methods = share(names, budget)?;
        keep_for_owner(&mut self.methods_cache, owner, Rc::clone(&methods), budget)?;
        Ok(methods)
    }

    fn vmts_of(&mut self, owner: &str, budget: &mut Budget) -> Result<Rc<Vec<Va>>> {
        budget.work((owner.len() + 1) as u64)?;
        if let Some(vmts) = self.vmts_cache.get(owner) {
            return Ok(Rc::clone(vmts));
        }
        let mut vmts = Vec::new();
        for class in self.index.find(owner, budget)? {
            budget.work(1)?;
            budget.push(&mut vmts, class.vmt)?;
        }
        if !owner.is_ascii() {
            // The name is in another encoding here, so any of them may be it.
            self.report.unread_classes = self.index.unread(&[], budget)?;
        }
        let vmts = share(vmts, budget)?;
        keep_for_owner(&mut self.vmts_cache, owner, Rc::clone(&vmts), budget)?;
        Ok(vmts)
    }

    fn published_handler(
        &mut self,
        owner: &str,
        handler_lower: &str,
        precedence_uncertain: bool,
        budget: &mut Budget,
    ) -> Result<Vec<String>> {
        let mut hits: Vec<PublishedHit> = Vec::new();
        let mut imported_lines: Vec<String> = Vec::new();
        let mut uncertain_at: Option<Vec<u8>> = None;
        for &vmt in self.vmts_of(owner, budget)?.iter() {
            let ancestry = self.index.ancestry(self.image, self.imports, vmt, budget)?;
            self.report.ancestry.merge(&ancestry.status, budget)?;
            let mut found = false;
            for &cls in &ancestry.chain {
                let Some(class) = self.index.class(cls) else {
                    continue;
                };
                let table = self.index.published_methods(self.image, cls, budget)?;
                self.report.methods.merge(&table.status, budget)?;
                let mut method = None;
                for candidate in table.methods {
                    let lower = latin1_lower(&candidate.name, budget)?;
                    if lower == handler_lower {
                        method = Some(candidate);
                        break;
                    }
                }
                if let Some(method) = method {
                    let target = method_target(self.image, self.imports, method.code, budget)?;
                    budget.work((class.name.len() + method.name.len() + 2) as u64)?;
                    budget.reserve((class.name.len() + method.name.len() + 48) as u64)?;
                    budget.push(
                        &mut hits,
                        PublishedHit {
                            class: class.name.clone(),
                            method: method.name,
                            code: method.code,
                            target,
                        },
                    )?;
                    found = true;
                    break;
                }
                if !matches!(
                    table.status.state(),
                    TableState::Complete | TableState::Absent
                ) {
                    if uncertain_at.is_none() {
                        budget.work(class.name.len() as u64)?;
                        budget.reserve(class.name.len() as u64)?;
                        uncertain_at = Some(class.name.clone());
                    }
                    break;
                }
            }
            if found {
                continue;
            }
            if uncertain_at.is_none()
                && !matches!(
                    ancestry.status.state(),
                    TableState::Complete | TableState::Absent
                )
                && let Some(last) = ancestry.chain.last().and_then(|&vmt| self.index.class(vmt))
            {
                budget.work(last.name.len() as u64)?;
                budget.reserve(last.name.len() as u64)?;
                uncertain_at = Some(last.name.clone());
            }
            if uncertain_at.is_none()
                && let Some((module, name)) = ancestry.imported.as_ref()
            {
                let Some(last) = ancestry.chain.last().and_then(|&vmt| self.index.class(vmt))
                else {
                    continue;
                };
                let last_name = safe_budgeted(&last.name, budget)?;
                let name = safe_budgeted(name, budget)?;
                let module = safe_budgeted(module, budget)?;
                let capacity = last_name
                    .len()
                    .saturating_add(name.len())
                    .saturating_add(module.len())
                    .saturating_add(96);
                let line = budgeted_line(budget, capacity, |out| {
                    write!(
                        out,
                        "    not in this file, {last_name} inherits from {name} in {module}, look for the method in its exports"
                    )
                })?;
                budget.push(&mut imported_lines, line)?;
            }
        }

        if hits.is_empty() {
            if precedence_uncertain {
                return Ok(Vec::new());
            }
            if let Some(class) = uncertain_at {
                self.report.uncertain = self.report.uncertain.saturating_add(1);
                let owner = safe_text(owner, budget)?;
                let class = safe_budgeted(&class, budget)?;
                let capacity = owner.len().saturating_add(class.len()).saturating_add(128);
                let mut lines = Vec::new();
                let line = budgeted_line(budget, capacity, |out| {
                    write!(
                        out,
                        "    ? {owner} is not proven because the published table or ancestry of {class} is incomplete"
                    )
                })?;
                budget.push(&mut lines, line)?;
                return Ok(lines);
            }
            return Ok(imported_lines);
        }

        let mut distinct = HashSet::new();
        let mut invalid = 0u64;
        for hit in &hits {
            if hit.target == MethodTarget::Code {
                insert_address(&mut distinct, hit.code.0, budget)?;
            } else {
                invalid = invalid.saturating_add(1);
            }
        }
        let ambiguous = distinct.len() > 1
            || invalid > 0
            || uncertain_at.is_some()
            || !imported_lines.is_empty()
            || precedence_uncertain;
        let mut lines = Vec::new();
        if ambiguous {
            if distinct.len() > 1 || !imported_lines.is_empty() {
                self.report.ambiguous = self.report.ambiguous.saturating_add(1);
            }
            if uncertain_at.is_some() || invalid > 0 || precedence_uncertain {
                self.report.uncertain = self.report.uncertain.saturating_add(1);
            }
            for hit in &hits {
                let class_name = safe_budgeted(&hit.class, budget)?;
                let method_name = safe_budgeted(&hit.method, budget)?;
                let capacity = class_name
                    .len()
                    .saturating_add(method_name.len())
                    .saturating_add(48);
                let line = budgeted_line(budget, capacity, |out| {
                    if hit.target == MethodTarget::Code {
                        write!(
                            out,
                            "    ? 0x{:08x} {class_name}.{method_name} (published)",
                            hit.code.0
                        )
                    } else {
                        write!(
                            out,
                            "    ? 0x{:08x} {class_name}.{method_name} (published, {})",
                            hit.code.0,
                            target_label(hit.target)
                        )
                    }
                })?;
                budget.push(&mut lines, line)?;
            }
            for line in imported_lines {
                budget.push(&mut lines, line)?;
            }
            if let Some(class) = uncertain_at {
                let owner = safe_text(owner, budget)?;
                let class = safe_budgeted(&class, budget)?;
                let capacity = owner.len().saturating_add(class.len()).saturating_add(128);
                let line = budgeted_line(budget, capacity, |out| {
                    write!(
                        out,
                        "    ? {owner} is not proven because the published table or ancestry of {class} is incomplete"
                    )
                })?;
                budget.push(&mut lines, line)?;
            }
            if precedence_uncertain {
                let owner = safe_text(owner, budget)?;
                let handler = safe_text(handler_lower, budget)?;
                let capacity = owner
                    .len()
                    .saturating_add(handler.len())
                    .saturating_add(160);
                let line = budgeted_line(budget, capacity, |out| {
                    write!(
                        out,
                        "    ? the export table is incomplete or an exported target was discarded, so the published association for {owner}.{handler} is not proven"
                    )
                })?;
                budget.push(&mut lines, line)?;
            }
            if distinct.len() > 1 {
                let owner = safe_text(owner, budget)?;
                let handler = safe_text(handler_lower, budget)?;
                let capacity = owner.len().saturating_add(handler.len()).saturating_add(96);
                let line = budgeted_line(budget, capacity, |out| {
                    write!(
                        out,
                        "    ? {} distinct targets for {owner}.{handler}, the owning class is ambiguous",
                        distinct.len()
                    )
                })?;
                budget.push(&mut lines, line)?;
            }
            if invalid > 0 {
                self.report.skipped_targets = self.report.skipped_targets.saturating_add(invalid);
                let line = budgeted_line(budget, 96, |out| {
                    write!(
                        out,
                        "    ? {invalid} published target(s) have no file-backed code"
                    )
                })?;
                budget.push(&mut lines, line)?;
            }
        } else {
            for hit in &hits {
                let class_name = safe_budgeted(&hit.class, budget)?;
                let method_name = safe_budgeted(&hit.method, budget)?;
                let capacity = class_name
                    .len()
                    .saturating_add(method_name.len())
                    .saturating_add(32);
                let line = budgeted_line(budget, capacity, |out| {
                    write!(
                        out,
                        "    0x{:08x} {class_name}.{method_name} (published)",
                        hit.code.0
                    )
                })?;
                budget.push(&mut lines, line)?;
            }
        }
        Ok(lines)
    }

    fn candidates(
        &mut self,
        owner: &str,
        handler_lower: &str,
        budget: &mut Budget,
    ) -> Result<Vec<String>> {
        let mut lines = Vec::new();
        budget.work((handler_lower.len() + 1) as u64)?;
        let candidates = self.by_method.get(handler_lower);
        if let Some(candidates) = candidates {
            for &index in candidates.iter().take(MAX_CANDIDATES) {
                let function = &self.functions[index];
                let name = safe_budgeted(&function.name, budget)?;
                let capacity = name.len().saturating_add(24);
                let line = budgeted_line(budget, capacity, |out| {
                    write!(out, "    ? 0x{:08x} {name}", function.va.0)
                })?;
                budget.push(&mut lines, line)?;
            }
            if candidates.len() > MAX_CANDIDATES {
                let more = candidates.len() - MAX_CANDIDATES;
                let line = budgeted_line(budget, 80, |out| {
                    write!(
                        out,
                        "    ? {more} more, find the ancestor form's class to pick one"
                    )
                })?;
                budget.push(&mut lines, line)?;
            }
            return Ok(lines);
        }
        if self.index.is_empty() {
            let line = budgeted_line(budget, 48, |out| {
                out.write_str("    no exported method with that name")
            })?;
            budget.push(&mut lines, line)?;
            return Ok(lines);
        }
        if !self.vmts_of(owner, budget)?.is_empty() {
            let line = budgeted_line(budget, 64, |out| {
                out.write_str("    no exported or published method with that name")
            })?;
            budget.push(&mut lines, line)?;
            return Ok(lines);
        }
        let owner = safe_text(owner, budget)?;
        let capacity = owner.len().saturating_add(160);
        let line = budgeted_line(budget, capacity, |out| {
            write!(
                out,
                "    no method with that name and no VMT for {owner} in this file (the linker kept the form without its class, or the class is in a package)"
            )
        })?;
        budget.push(&mut lines, line)?;
        Ok(lines)
    }

    fn count_object(
        &mut self,
        object: &DfmObject<'_>,
        inherited: Option<&str>,
        budget: &mut Budget,
    ) -> Result<usize> {
        let owner = self.owner(object, inherited);
        let methods = self.methods_of(owner, budget)?;
        let mut count = self.count_props(&object.props, &methods, budget)?;
        for child in &object.children {
            count = count.saturating_add(self.count_object(child, Some(owner), budget)?);
        }
        Ok(count)
    }

    fn count_props(
        &mut self,
        props: &[DfmProp<'_>],
        methods: &HashSet<String>,
        budget: &mut Budget,
    ) -> Result<usize> {
        let mut count = 0usize;
        for prop in props {
            budget.work(1)?;
            match &prop.value {
                DfmValue::Ident(value) => {
                    if self.is_event(&prop.name, value, methods, budget)? {
                        count = count.saturating_add(1);
                    }
                }
                DfmValue::Collection(items) => {
                    for item in items {
                        count =
                            count.saturating_add(self.count_props(&item.props, methods, budget)?);
                    }
                }
                _ => {}
            }
        }
        Ok(count)
    }

    fn collect_object(
        &mut self,
        object: &DfmObject<'_>,
        inherited: Option<&str>,
        events: &mut Vec<DfmEvent>,
        budget: &mut Budget,
    ) -> Result<()> {
        let owner = self.owner(object, inherited);
        let methods = self.methods_of(owner, budget)?;
        self.collect_props(&object.name, &object.props, owner, &methods, events, budget)?;
        for child in &object.children {
            self.collect_object(child, Some(owner), events, budget)?;
        }
        Ok(())
    }

    fn collect_props(
        &mut self,
        path: &str,
        props: &[DfmProp<'_>],
        owner: &str,
        methods: &HashSet<String>,
        events: &mut Vec<DfmEvent>,
        budget: &mut Budget,
    ) -> Result<()> {
        for prop in props {
            budget.work(1)?;
            match &prop.value {
                DfmValue::Ident(value) => {
                    if self.is_event(&prop.name, value, methods, budget)? {
                        budget_string(budget, path)?;
                        budget_string(budget, &prop.name)?;
                        budget_string(budget, value)?;
                        budget_string(budget, owner)?;
                        budget.push(
                            events,
                            DfmEvent {
                                owner: owner.to_owned(),
                                component: path.to_owned(),
                                event: prop.name.clone(),
                                handler: value.clone(),
                            },
                        )?;
                    }
                }
                DfmValue::Collection(items) => {
                    let capacity = path
                        .len()
                        .saturating_add(prop.name.len())
                        .saturating_add(24);
                    for (index, item) in items.iter().enumerate() {
                        let child = budgeted_line(budget, capacity, |out| {
                            write!(out, "{path}.{}[{index}]", prop.name)
                        })?;
                        self.collect_props(&child, &item.props, owner, methods, events, budget)?;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn owner<'o>(&self, object: &'o DfmObject<'_>, inherited: Option<&'o str>) -> &'o str {
        if object.flags & FLAG_INLINE != 0 {
            &object.class
        } else {
            inherited.unwrap_or(&object.class)
        }
    }

    fn is_event(
        &mut self,
        name: &str,
        value: &str,
        methods: &HashSet<String>,
        budget: &mut Budget,
    ) -> Result<bool> {
        if value == "nil" {
            return Ok(false);
        }
        if name.starts_with("On") {
            return Ok(true);
        }
        let lower = lower_text(value, budget)?;
        budget.work((lower.len() + 1) as u64)?;
        Ok(methods.contains(&lower))
    }
}

type FunctionMaps = (
    HashMap<(String, String), Vec<usize>>,
    HashMap<String, Vec<usize>>,
    HashMap<String, Vec<String>>,
);

fn build_function_maps(
    functions: &[ExportedFunction],
    budget: &mut Budget,
) -> Result<FunctionMaps> {
    let mut by_class: HashMap<(String, String), Vec<usize>> = HashMap::new();
    let mut by_method: HashMap<String, Vec<usize>> = HashMap::new();
    let mut exported_by_class: HashMap<String, Vec<String>> = HashMap::new();
    // Each map reserves a key per function, so no insert grows one.
    budget.reserve(
        table_bytes::<((String, String), Vec<usize>)>(functions.len())
            .saturating_add(table_bytes::<(String, Vec<usize>)>(functions.len()))
            .saturating_add(table_bytes::<(String, Vec<String>)>(functions.len())),
    )?;
    by_class
        .try_reserve(functions.len())
        .map_err(|_| Error::Allocation)?;
    by_method
        .try_reserve(functions.len())
        .map_err(|_| Error::Allocation)?;
    exported_by_class
        .try_reserve(functions.len())
        .map_err(|_| Error::Allocation)?;
    for (index, function) in functions.iter().enumerate() {
        let key_len = function.class.len() as u64 + function.method.len() as u64 + 2;
        budget.work(key_len.saturating_mul(2))?;
        // The copies of the class and the method that the keys and the list
        // of methods take, whether or not the key is new.
        let class_len = function.class.len() as u64;
        let method_len = function.method.len() as u64;
        budget.reserve(
            class_len
                .saturating_mul(2)
                .saturating_add(method_len.saturating_mul(3)),
        )?;
        let same_method = by_class
            .entry((function.class.clone(), function.method.clone()))
            .or_default();
        budget.push(same_method, index)?;
        let named = by_method.entry(function.method.clone()).or_default();
        budget.push(named, index)?;
        let of_class = exported_by_class.entry(function.class.clone()).or_default();
        budget.push(of_class, function.method.clone())?;
    }
    Ok((by_class, by_method, exported_by_class))
}

/// Parse a Delphi exported method name such as
/// `@Uorders@TFOrderEdit@BtnSaveClick$qqrp14System@TObject`.
pub(crate) fn parse_exported_method(name: &[u8]) -> Option<(&[u8], &[u8], &[u8])> {
    if !name.starts_with(b"@") {
        return None;
    }
    let unit_end = name[1..].iter().position(|&byte| byte == b'@')? + 1;
    if unit_end == 1 {
        return None;
    }
    let unit = &name[1..unit_end];
    let class_start = unit_end + 1;
    let class_end = name[class_start..].iter().position(|&byte| byte == b'@')? + class_start;
    let class = &name[class_start..class_end];
    if class.is_empty() || class.contains(&b'$') {
        return None;
    }
    let method_start = class_end + 1;
    let method_end = name[method_start..].iter().position(|&byte| byte == b'$')? + method_start;
    let method = &name[method_start..method_end];
    if method.is_empty() || method.contains(&b'@') {
        return None;
    }
    Some((unit, class, method))
}

fn latin1_lower(raw: &[u8], budget: &mut Budget) -> Result<String> {
    budget.work(raw.len() as u64)?;
    budget.reserve((raw.len() as u64).saturating_mul(3))?;
    let text: String = raw.iter().map(|&byte| char::from(byte)).collect();
    Ok(text.to_lowercase())
}

fn lower_text(text: &str, budget: &mut Budget) -> Result<String> {
    budget.work(text.len() as u64)?;
    budget.reserve((text.len() as u64).saturating_mul(4))?;
    Ok(text.to_lowercase())
}

fn budget_string(budget: &mut Budget, text: &str) -> Result<()> {
    budget.work(text.len() as u64)?;
    budget.reserve(text.len() as u64)
}

fn insert_address(set: &mut HashSet<u64>, address: u64, budget: &mut Budget) -> Result<()> {
    budget.work((std::mem::size_of::<u64>() + 1) as u64)?;
    budget.reserve((std::mem::size_of::<u64>() + 48) as u64)?;
    set.insert(address);
    Ok(())
}

fn insert_method_name(names: &mut HashSet<String>, name: &str, budget: &mut Budget) -> Result<()> {
    let lookup = (name.len() + 1) as u64;
    budget.work(lookup)?;
    if names.contains(name) {
        return Ok(());
    }
    // `insert` looks the name up again.
    budget.work(lookup)?;
    charge_growth::<String>(budget, names.len(), names.capacity())?;
    budget.reserve(name.len() as u64)?;
    names.insert(name.to_owned());
    Ok(())
}

/// Keeps `export` under `key` with the exports of the same name that have no
/// code.
fn add_invalid(
    invalid: &mut HashMap<(String, String), Vec<InvalidExport>>,
    key: (String, String),
    export: InvalidExport,
    budget: &mut Budget,
) -> Result<()> {
    if !invalid.contains_key(&key) {
        charge_growth::<((String, String), Vec<InvalidExport>)>(
            budget,
            invalid.len(),
            invalid.capacity(),
        )?;
    }
    // `entry` looks the key up again, at the price the caller paid for the
    // lookup above.
    budget.work(key.0.len() as u64 + key.1.len() as u64 + 2)?;
    budget.push(invalid.entry(key).or_default(), export)
}

/// Keeps `value` for `owner`, which `cache` does not hold yet.
fn keep_for_owner<T>(
    cache: &mut HashMap<String, T>,
    owner: &str,
    value: T,
    budget: &mut Budget,
) -> Result<()> {
    budget.work(owner.len() as u64)?;
    charge_growth::<(String, T)>(budget, cache.len(), cache.capacity())?;
    budget.reserve(owner.len() as u64)?;
    cache.insert(owner.to_owned(), value);
    Ok(())
}

/// Puts `value` behind an `Rc`, whose allocation, two counts and the value,
/// is charged first.
fn share<T>(value: T, budget: &mut Budget) -> Result<Rc<T>> {
    budget.reserve(std::mem::size_of::<(usize, usize, T)>() as u64)?;
    Ok(Rc::new(value))
}

fn target_label(target: MethodTarget) -> &'static str {
    match target {
        MethodTarget::Code => "code",
        MethodTarget::UnbackedCode => "unbacked code",
        MethodTarget::ImportSlot => "import slot",
        MethodTarget::OutsideCode => "outside code",
    }
}

struct LineBuffer<'b> {
    text: String,
    budget: &'b mut Budget,
    error: Option<Error>,
}

impl fmt::Write for LineBuffer<'_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        if self.error.is_some() {
            return Err(fmt::Error);
        }
        if let Err(error) = push_str_budgeted(&mut self.text, self.budget, text) {
            self.error = Some(error);
            return Err(fmt::Error);
        }
        Ok(())
    }
}

fn budgeted_line(
    budget: &mut Budget,
    capacity: usize,
    build: impl FnOnce(&mut LineBuffer<'_>) -> fmt::Result,
) -> Result<String> {
    budget.work(capacity as u64)?;
    let mut text = String::new();
    reserve_string(&mut text, budget, capacity)?;
    let mut buffer = LineBuffer {
        text,
        budget,
        error: None,
    };
    if build(&mut buffer).is_err() {
        return Err(buffer.error.take().unwrap_or(Error::Allocation));
    }
    if let Some(error) = buffer.error.take() {
        return Err(error);
    }
    Ok(buffer.text)
}

#[cfg(test)]
#[allow(clippy::duplicate_mod)]
#[path = "../tests/support/table_images.rs"]
mod table_images;

#[cfg(test)]
mod tests {
    use super::table_images as tab;
    use super::{
        EventResolver, ExportedFunction, InvalidExport, add_invalid, budgeted_line,
        build_function_maps, insert_address, insert_method_name, keep_for_owner,
        parse_exported_method, share,
    };
    use crate::hash_bytes::assert_covers_every_size;
    use crate::rtti::ClassIndex;
    use crate::symbols::{ExportTable, ImportTable};
    use crate::{Budget, Limits, PeView, Va, test_alloc};
    use std::collections::{HashMap, HashSet};
    use std::fmt::Write as _;
    use std::rc::Rc;

    #[test]
    fn parses_delphi_mangled_methods() {
        assert_eq!(
            parse_exported_method(b"@Uorders@TFOrderEdit@BtnSaveClick$qqrp14System@TObject"),
            Some((&b"Uorders"[..], &b"TFOrderEdit"[..], &b"BtnSaveClick"[..]))
        );
        assert_eq!(
            parse_exported_method(b"@Units@TForm@Run$qqrv"),
            Some((&b"Units"[..], &b"TForm"[..], &b"Run"[..]))
        );
    }

    #[test]
    fn rejects_names_without_the_expected_shape() {
        assert_eq!(parse_exported_method(b"plain"), None);
        assert_eq!(parse_exported_method(b"@U@T@Run"), None);
        assert_eq!(parse_exported_method(b"@U@@Run$qqrv"), None);
        assert_eq!(parse_exported_method(b"@U@T@$qqrv"), None);
        assert_eq!(parse_exported_method(b"@U@T$x@Run$qqrv"), None);
        assert_eq!(
            parse_exported_method(b"@U@T@Run$x@More$qqrv"),
            Some((&b"U"[..], &b"T"[..], &b"Run"[..]))
        );
        assert_eq!(parse_exported_method(b"@@T@Run$qqrv"), None);
    }

    fn function(class: &str, method: &str) -> ExportedFunction {
        ExportedFunction {
            va: Va(0x401000),
            name: b"@U@T@Run$qqrv".to_vec(),
            unit: "U".to_owned(),
            class: class.to_owned(),
            method: method.to_owned(),
        }
    }

    /// Sizes around each growth of a table, up to 14,337.
    const SIZES: [usize; 28] = [
        1, 2, 3, 4, 7, 8, 14, 15, 28, 29, 56, 57, 112, 113, 224, 225, 448, 449, 896, 897, 1_792,
        1_793, 3_584, 3_585, 7_168, 7_169, 14_336, 14_337,
    ];

    fn unbounded() -> Budget {
        Budget::new(Limits {
            memory_bytes: u64::MAX,
            work: u64::MAX,
            ..Limits::default()
        })
    }

    #[test]
    fn the_maps_of_the_functions_are_charged_before_they_allocate() {
        for size in SIZES {
            // A key and a list of its own for each function, and then one of
            // each for all of them, so that the lists grow.
            for shared in [false, true] {
                let functions: Vec<_> = (0..size)
                    .map(|at| {
                        let at = if shared { 0 } else { at };
                        function(&format!("t{at}"), &format!("run{at}"))
                    })
                    .collect();
                let mut budget = unbounded();
                test_alloc::start_following_budget();
                let maps = build_function_maps(&functions, &mut budget).unwrap();
                let report = test_alloc::stop();
                drop(maps);
                assert!(report.worst_excess <= 0, "{size} {shared} {report:?}");
            }
        }
    }

    #[test]
    fn a_method_name_is_charged_before_it_is_kept() {
        let names: Vec<_> = (0..14_337).map(|at| format!("run{at}")).collect();
        let mut budget = unbounded();
        let mut set = HashSet::new();
        for name in &names {
            // Each call is compared with what it alone charges, twice for the
            // same name, the second of which keeps nothing.
            for _ in 0..2 {
                test_alloc::start_following_budget();
                insert_method_name(&mut set, name, &mut budget).unwrap();
                let report = test_alloc::stop();
                assert!(report.worst_excess <= 0, "{name} {report:?}");
            }
        }
        assert_eq!(set.len(), names.len());
    }

    fn with_work(work: u64) -> Budget {
        Budget::new(Limits {
            memory_bytes: u64::MAX,
            work,
            ..Limits::default()
        })
    }

    #[test]
    fn both_lookups_of_a_new_method_name_are_paid_before_they_run() {
        // Each lookup of "Run" takes 4 units.
        let mut names = HashSet::new();
        assert!(insert_method_name(&mut names, "Run", &mut with_work(7)).is_err());
        assert!(names.is_empty());
        let mut budget = unbounded();
        insert_method_name(&mut names, "Run", &mut budget).unwrap();
        assert_eq!(budget.used().work, 8);
        // A name the set holds is looked up once.
        insert_method_name(&mut names, "Run", &mut budget).unwrap();
        assert_eq!(budget.used().work, 12);
    }

    #[test]
    fn the_second_lookup_of_an_export_without_code_is_paid_before_it_runs() {
        // The caller pays the first lookup, and each takes 7 units.
        let key = || ("TA".to_owned(), "Run".to_owned());
        let export = || InvalidExport {
            name: Vec::new(),
            va: None,
            label: "forwarder",
        };
        let mut invalid = HashMap::new();
        assert!(add_invalid(&mut invalid, key(), export(), &mut with_work(6)).is_err());
        assert!(invalid.is_empty());
        let mut budget = unbounded();
        add_invalid(&mut invalid, key(), export(), &mut budget).unwrap();
        add_invalid(&mut invalid, key(), export(), &mut budget).unwrap();
        assert_eq!(budget.used().work, 14);
    }

    #[test]
    fn the_name_of_an_owner_is_paid_before_it_is_kept() {
        let mut cache = HashMap::new();
        assert!(keep_for_owner(&mut cache, "TForm1", 0u64, &mut with_work(5)).is_err());
        assert!(cache.is_empty());
        let mut budget = unbounded();
        keep_for_owner(&mut cache, "TForm1", 0u64, &mut budget).unwrap();
        assert_eq!(budget.used().work, 6);
    }

    #[test]
    fn an_address_is_charged_before_it_is_kept() {
        let mut budget = unbounded();
        let mut set = HashSet::new();
        test_alloc::start_following_budget();
        for address in 0..14_337 {
            insert_address(&mut set, address, &mut budget).unwrap();
            insert_address(&mut set, address, &mut budget).unwrap();
        }
        let report = test_alloc::stop();
        assert_eq!(set.len(), 14_337);
        assert!(report.worst_excess <= 0, "{report:?}");
    }

    #[test]
    fn what_the_resolver_keeps_for_an_owner_is_charged_before_it_is() {
        let mut text = tab::Text::new();
        text.at(0x1000, &[0xc3]);
        let data = tab::image(&text, None);
        let mut budget = unbounded();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let exports = ExportTable::parse(&view, &mut budget).unwrap();
        let imports = ImportTable::parse(&view, &mut budget).unwrap();
        let index = ClassIndex::discover(&view, &mut budget).unwrap();
        let mut resolver =
            EventResolver::new(&view, &imports, &index, &exports, &mut budget).unwrap();
        // Short names, so the room that the charges of the text leave stays
        // below the allocations that are compared.
        let owners: Vec<_> = (0..14_337).map(|at| format!("{at:x}")).collect();
        for owner in &owners {
            test_alloc::start_following_budget();
            let methods = resolver.methods_of(owner, &mut budget).unwrap();
            let report = test_alloc::stop();
            assert!(methods.is_empty());
            assert!(report.worst_excess <= 0, "{owner} {report:?}");
        }
    }

    /// The two maps that a handler is searched in, and the set of the methods
    /// that a property is, each take the text of the key.
    #[test]
    fn each_search_of_a_handler_is_paid_before_it_runs() {
        let mut text = tab::Text::new();
        text.at(0x1000, &[0xc3]);
        let data = tab::image(&text, None);
        let mut budget = unbounded();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let exports = ExportTable::parse(&view, &mut budget).unwrap();
        let imports = ImportTable::parse(&view, &mut budget).unwrap();
        let index = ClassIndex::discover(&view, &mut budget).unwrap();
        let mut resolver =
            EventResolver::new(&view, &imports, &index, &exports, &mut budget).unwrap();
        for size in [1usize, 40, 1_000] {
            let (owner, handler) = ("T".repeat(size), "r".repeat(size));
            // the names in lower case, the key and its search in two maps
            let work = 2 * size as u64 + 3 * (2 * size as u64 + 2);
            let mut short = with_work(work - 1);
            assert!(resolver.resolve(&owner, &handler, &mut short).is_err());
            assert!(short.used().work <= 2 * size as u64);

            let methods = HashSet::from([handler.clone()]);
            let work = 2 * size as u64 + 1;
            let mut exact = with_work(work);
            assert!(
                resolver
                    .is_event("Name", &handler, &methods, &mut exact)
                    .unwrap()
            );
            assert_eq!(exact.used().work, work);
            let mut short = with_work(work - 1);
            assert!(
                resolver
                    .is_event("Name", &handler, &methods, &mut short)
                    .is_err()
            );
        }
    }

    #[test]
    fn an_export_without_code_is_charged_before_it_is_kept() {
        for shared in [false, true] {
            let keys: Vec<_> = (0..14_337)
                .map(|at| {
                    let at = if shared { 0 } else { at };
                    (format!("t{at}"), format!("run{at}"))
                })
                .collect();
            let mut budget = unbounded();
            let mut invalid = HashMap::new();
            for key in keys {
                test_alloc::start_following_budget();
                let export = InvalidExport {
                    name: Vec::new(),
                    va: None,
                    label: "forwarder",
                };
                add_invalid(&mut invalid, key, export, &mut budget).unwrap();
                let report = test_alloc::stop();
                assert!(report.worst_excess <= 0, "{shared} {report:?}");
            }
        }
    }

    #[test]
    fn what_is_kept_for_an_owner_is_charged_before_it_is() {
        let owners: Vec<_> = (0..14_337).map(|at| format!("t{at}")).collect();
        let values: Vec<_> = owners.iter().map(|_| Rc::new(HashSet::new())).collect();
        let mut budget = unbounded();
        let mut cache: HashMap<String, Rc<HashSet<String>>> = HashMap::new();
        for (owner, value) in owners.iter().zip(values) {
            test_alloc::start_following_budget();
            keep_for_owner(&mut cache, owner, value, &mut budget).unwrap();
            let report = test_alloc::stop();
            assert!(report.worst_excess <= 0, "{report:?}");
        }
        assert_eq!(cache.len(), owners.len());
    }

    #[test]
    fn a_shared_value_is_charged_what_it_takes_before_it_does() {
        let mut budget = unbounded();
        test_alloc::start_following_budget();
        let names = share(HashSet::<String>::new(), &mut budget).unwrap();
        let report = test_alloc::stop();
        assert_eq!(report.worst_excess, 0, "{report:?}");
        test_alloc::start_following_budget();
        let vmts = share(Vec::<Va>::new(), &mut budget).unwrap();
        let report = test_alloc::stop();
        assert_eq!(report.worst_excess, 0, "{report:?}");
        drop((names, vmts));
    }

    #[test]
    fn the_tables_of_exports_without_code_are_covered_at_every_size() {
        assert_covers_every_size(|at| {
            (
                (format!("c{at}"), String::new()),
                Vec::<InvalidExport>::new(),
            )
        });
    }

    #[test]
    fn index_building_charges_before_allocating_map_storage() {
        let functions = vec![function("TA", "Run"), function("TB", "Run")];
        let mut budget = Budget::new(Limits {
            memory_bytes: 64,
            work: u64::MAX,
            ..Limits::default()
        });
        assert!(build_function_maps(&functions, &mut budget).is_err());
    }

    #[test]
    fn cache_insertion_and_formatting_charge_memory() {
        let mut budget = Budget::new(Limits {
            memory_bytes: 8,
            work: u64::MAX,
            ..Limits::default()
        });
        let mut names = HashSet::new();
        assert!(insert_method_name(&mut names, "Run", &mut budget).is_err());

        let mut budget = Budget::new(Limits {
            memory_bytes: 8,
            work: u64::MAX,
            ..Limits::default()
        });
        assert!(
            budgeted_line(&mut budget, 8, |out| {
                for _ in 0..64 {
                    out.write_str("x")?;
                }
                Ok(())
            })
            .is_err()
        );

        let mut called = false;
        let mut budget = Budget::new(Limits {
            memory_bytes: 1,
            work: u64::MAX,
            ..Limits::default()
        });
        assert!(
            budgeted_line(&mut budget, 8, |_out| {
                called = true;
                Ok(())
            })
            .is_err()
        );
        assert!(!called, "the closure ran before the reservation");
    }
}
