//! Association between DFM event properties and Delphi methods.
//!
//! The form tree comes from the DFM parser, the classes and published tables
//! from the RTTI/VMT index, and the exported functions from the export table.
//! Presentation stays in the command layer; this module returns rendered
//! resolution lines for the event writer.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::commands::TableSummary;
use crate::dfm::{DfmObject, DfmProp, DfmValue, FLAG_INLINE, safe_text};
use crate::rtti::ClassIndex;
use crate::strings::{budgeted_sort, in_code, safe_bytes, safe_len};
use crate::symbols::{ExportTable, ExportTarget, ImportTable, TableIssue, TableState};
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
    class: String,
    method: String,
}

pub struct EventResolver<'a> {
    image: &'a PeView<'a>,
    imports: &'a ImportTable<'a>,
    index: &'a ClassIndex,
    functions: Vec<ExportedFunction>,
    by_class: HashMap<(String, String), Vec<usize>>,
    by_method: HashMap<String, Vec<usize>>,
    exported_by_class: HashMap<String, Vec<String>>,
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
        for name in exports.names() {
            budget.work(name.name.len() as u64 + 1)?;
            if name.name.starts_with(b"@$xp$")
                || (name.name.starts_with(b"@") && name.name.ends_with(b"@"))
            {
                continue;
            }
            let Some(ExportTarget::Address(rva)) = exports.by_ordinal(name.ordinal) else {
                continue;
            };
            let Some(va) = image.rva_to_va(rva) else {
                continue;
            };
            if !in_code(image, va) {
                continue;
            }
            let Some((class, method)) = parse_exported_method(name.name) else {
                continue;
            };
            let class = latin1_lower(class, budget)?;
            let method = latin1_lower(method, budget)?;
            budget.reserve(name.name.len() as u64)?;
            budget.push(
                &mut functions,
                ExportedFunction {
                    va,
                    name: name.name.to_vec(),
                    class,
                    method,
                },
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

        let mut by_class: HashMap<(String, String), Vec<usize>> = HashMap::new();
        let mut by_method: HashMap<String, Vec<usize>> = HashMap::new();
        let mut exported_by_class: HashMap<String, Vec<String>> = HashMap::new();
        by_class
            .try_reserve(functions.len())
            .map_err(|_| Error::Allocation)?;
        by_method
            .try_reserve(functions.len())
            .map_err(|_| Error::Allocation)?;
        exported_by_class
            .try_reserve(functions.len())
            .map_err(|_| Error::Allocation)?;
        budget.reserve((functions.len() as u64).saturating_mul(128))?;
        for (index, function) in functions.iter().enumerate() {
            budget.work(function.class.len() as u64 + function.method.len() as u64 + 2)?;
            by_class
                .entry((function.class.clone(), function.method.clone()))
                .or_default()
                .push(index);
            by_method
                .entry(function.method.clone())
                .or_default()
                .push(index);
            exported_by_class
                .entry(function.class.clone())
                .or_default()
                .push(function.method.clone());
        }

        Ok(Self {
            image,
            imports,
            index,
            functions,
            by_class,
            by_method,
            exported_by_class,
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
        if let Some(exact) = self
            .by_class
            .get(&(owner_lower.clone(), handler_lower.clone()))
        {
            let mut lines = Vec::new();
            for &index in exact {
                let function = &self.functions[index];
                let name = safe_budgeted(&function.name, budget)?;
                let capacity = name.len().saturating_add(24);
                let line = budgeted_line(budget, capacity, || {
                    format!("    0x{:08x} {name}", function.va.0)
                })?;
                budget.push(&mut lines, line)?;
            }
            if !lines.is_empty() {
                return Ok(lines);
            }
        }
        let published = self.published_handler(owner, &handler_lower, budget)?;
        if !published.is_empty() {
            return Ok(published);
        }
        self.candidates(owner, &handler_lower, budget)
    }

    fn methods_of(&mut self, owner: &str, budget: &mut Budget) -> Result<Rc<HashSet<String>>> {
        if let Some(methods) = self.methods_cache.get(owner) {
            return Ok(Rc::clone(methods));
        }
        let owner_lower = lower_text(owner, budget)?;
        let mut names: HashSet<String> = HashSet::new();
        if let Some(methods) = self.exported_by_class.get(&owner_lower) {
            for method in methods {
                budget_string(budget, method)?;
                names.insert(method.clone());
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
                if let Some(methods) = self.exported_by_class.get(&class_lower) {
                    for method in methods {
                        budget_string(budget, method)?;
                        names.insert(method.clone());
                    }
                }
                let table = self.index.published_methods(self.image, cls, budget)?;
                self.report.methods.merge(&table.status, budget)?;
                for method in table.methods {
                    let lower = latin1_lower(&method.name, budget)?;
                    budget_string(budget, &lower)?;
                    names.insert(lower);
                }
            }
        }
        let methods = Rc::new(names);
        budget.reserve(owner.len() as u64)?;
        self.methods_cache
            .insert(owner.to_owned(), Rc::clone(&methods));
        Ok(methods)
    }

    fn vmts_of(&mut self, owner: &str, budget: &mut Budget) -> Result<Rc<Vec<Va>>> {
        if let Some(vmts) = self.vmts_cache.get(owner) {
            return Ok(Rc::clone(vmts));
        }
        let mut vmts = Vec::new();
        for class in self.index.find(owner, budget)? {
            budget.work(1)?;
            budget.push(&mut vmts, class.vmt)?;
        }
        let vmts = Rc::new(vmts);
        budget.reserve(owner.len() as u64)?;
        self.vmts_cache.insert(owner.to_owned(), Rc::clone(&vmts));
        Ok(vmts)
    }

    fn published_handler(
        &mut self,
        owner: &str,
        handler_lower: &str,
        budget: &mut Budget,
    ) -> Result<Vec<String>> {
        let mut lines = Vec::new();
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
                for method in table.methods {
                    let lower = latin1_lower(&method.name, budget)?;
                    if lower != handler_lower {
                        continue;
                    }
                    let class_name = safe_budgeted(&class.name, budget)?;
                    let method_name = safe_budgeted(&method.name, budget)?;
                    let capacity = class_name
                        .len()
                        .saturating_add(method_name.len())
                        .saturating_add(32);
                    let line = budgeted_line(budget, capacity, || {
                        format!(
                            "    0x{:08x} {class_name}.{method_name} (published)",
                            method.code.0
                        )
                    })?;
                    budget.push(&mut lines, line)?;
                    found = true;
                    break;
                }
                if found {
                    break;
                }
            }
            if found {
                continue;
            }
            let Some((module, name)) = ancestry.imported.as_ref() else {
                continue;
            };
            let Some(last) = ancestry.chain.last().and_then(|&vmt| self.index.class(vmt)) else {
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
            let line = budgeted_line(budget, capacity, || {
                format!(
                    "    not in this file, {last_name} inherits from {name} in {module}, look for the method in its exports"
                )
            })?;
            budget.push(&mut lines, line)?;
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
        let candidates = self.by_method.get(handler_lower);
        if let Some(candidates) = candidates {
            for &index in candidates.iter().take(MAX_CANDIDATES) {
                let function = &self.functions[index];
                let name = safe_budgeted(&function.name, budget)?;
                let capacity = name.len().saturating_add(24);
                let line = budgeted_line(budget, capacity, || {
                    format!("    ? 0x{:08x} {name}", function.va.0)
                })?;
                budget.push(&mut lines, line)?;
            }
            if candidates.len() > MAX_CANDIDATES {
                let more = candidates.len() - MAX_CANDIDATES;
                let line = budgeted_line(budget, 80, || {
                    format!("    ? {more} more, find the ancestor form's class to pick one")
                })?;
                budget.push(&mut lines, line)?;
            }
            return Ok(lines);
        }
        if self.index.is_empty() {
            let line = budgeted_line(budget, 48, || {
                "    no exported method with that name".to_owned()
            })?;
            budget.push(&mut lines, line)?;
            return Ok(lines);
        }
        if !self.vmts_of(owner, budget)?.is_empty() {
            let line = budgeted_line(budget, 64, || {
                "    no exported or published method with that name".to_owned()
            })?;
            budget.push(&mut lines, line)?;
            return Ok(lines);
        }
        let owner = safe_text(owner, budget)?;
        let capacity = owner.len().saturating_add(160);
        let line = budgeted_line(budget, capacity, || {
            format!(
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
                        let child = budgeted_line(budget, capacity, || {
                            format!("{path}.{}[{index}]", prop.name)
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
        Ok(methods.contains(&lower))
    }
}

/// Parse a Delphi exported method name such as
/// `@Uorders@TFOrderEdit@BtnSaveClick$qqrp14System@TObject`.
pub(crate) fn parse_exported_method(name: &[u8]) -> Option<(&[u8], &[u8])> {
    if !name.starts_with(b"@") {
        return None;
    }
    let unit_end = name[1..].iter().position(|&byte| byte == b'@')? + 1;
    if unit_end == 1 {
        return None;
    }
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
    Some((class, method))
}

fn latin1_lower(raw: &[u8], budget: &mut Budget) -> Result<String> {
    budget.work(raw.len() as u64)?;
    budget.reserve((raw.len() as u64).saturating_mul(3))?;
    let text: String = raw.iter().map(|&byte| char::from(byte)).collect();
    Ok(text.to_lowercase())
}

fn lower_text(text: &str, budget: &mut Budget) -> Result<String> {
    budget.work(text.len() as u64)?;
    budget.reserve((text.len() as u64).saturating_mul(3))?;
    Ok(text.to_lowercase())
}

fn budget_string(budget: &mut Budget, text: &str) -> Result<()> {
    budget.work(text.len() as u64)?;
    budget.reserve(text.len() as u64)
}

fn safe_budgeted(name: &[u8], budget: &mut Budget) -> Result<String> {
    budget.work(name.len() as u64)?;
    let capacity = safe_len(name);
    budget.work(capacity as u64)?;
    budget.reserve(capacity as u64)?;
    Ok(safe_bytes(name))
}

fn budgeted_line(
    budget: &mut Budget,
    capacity: usize,
    build: impl FnOnce() -> String,
) -> Result<String> {
    budget.work(capacity as u64)?;
    budget.reserve(capacity as u64)?;
    Ok(build())
}

#[cfg(test)]
mod tests {
    use super::parse_exported_method;

    #[test]
    fn parses_delphi_mangled_methods() {
        assert_eq!(
            parse_exported_method(b"@Uorders@TFOrderEdit@BtnSaveClick$qqrp14System@TObject"),
            Some((&b"TFOrderEdit"[..], &b"BtnSaveClick"[..]))
        );
        assert_eq!(
            parse_exported_method(b"@Units@TForm@Run$qqrv"),
            Some((&b"TForm"[..], &b"Run"[..]))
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
            Some((&b"T"[..], &b"Run"[..]))
        );
        assert_eq!(parse_exported_method(b"@@T@Run$qqrv"), None);
    }
}
