use std::collections::HashSet;
use std::fmt::Write as _;
use std::io::Write;

use memchr::{memchr_iter, memmem};

use crate::strings::{
    CatalogLiteral, StringCatalog, all_literals, catalog, export_name, for_each_section_bytes,
    in_code, literal_catalog_at, pchar_catalog_at, repr_with_budget, safe_bytes,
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
}

pub struct FlagsReport {
    pub thunks: usize,
    pub strings: usize,
    pub relocations: TableState,
    pub relocation_issues: Vec<(TableIssue, u64)>,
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

type CommandResult<T> = std::result::Result<T, CommandError>;

const PROLOGUE: &[u8; 3] = b"\x55\x8b\xec";

pub fn run_str<W: Write>(
    out: &mut W,
    image: &PeView<'_>,
    exports: &ExportTable<'_>,
    needles: &[String],
    budget: &mut Budget,
) -> Result<CommandReport> {
    let catalog = catalog(image, exports, budget)?;
    let context = DescribeContext::new(image, &catalog, budget)?;
    let mut index = ReferenceIndex::build(image, budget)?;
    let mut any_match = false;
    for needle in needles {
        let needle_repr = repr_with_budget(needle, budget)?;
        let mut holders = Vec::new();
        for literal in catalog.literals.iter().chain(catalog.pchars.iter()) {
            if needle != &literal.text && literal.text.contains(needle) {
                budget.push(&mut holders, literal)?;
            }
        }
        for encoding in [RawEncoding::Ansi, RawEncoding::Utf16] {
            if let Some(pattern) = encoding.encode(needle) {
                let step = encoding.step();
                let name = encoding.name();
                let mut callback = |budget: &mut Budget, offset: usize| -> Result<()> {
                    let kind = literal_kind(image.data(), offset, pattern.len(), encoding);
                    let terminated = terminated(image.data(), offset, pattern.len(), step);
                    let va = rva_for_offset(image, offset as u64, budget)?
                        .map(|rva| Va(image.image_base().0 + u64::from(rva.0)));
                    let in_table = catalog
                        .string_ranges
                        .iter()
                        .any(|&(lo, hi)| lo <= offset as u64 && (offset as u64) < hi);
                    let in_holder = va.is_some_and(|va| {
                        holders
                            .iter()
                            .any(|lit| lit.va < va && va.0 < lit.va.0 + lit.size as u64)
                    });
                    if let Some(va) = va
                        && (kind.is_some() || terminated)
                        && !in_table
                        && !in_holder
                    {
                        any_match = true;
                        let label = kind.map(|kind| format!(", {kind}")).unwrap_or_default();
                        let line = format!("{needle_repr} ({name}{label}) at 0x{:08x}", va.0);
                        write_line(out, budget, &line)?;
                        let mut targets = Vec::new();
                        budget.push(&mut targets, va)?;
                        if kind == Some("ShortString")
                            && let Some(length_va) = va.0.checked_sub(1)
                        {
                            budget.push(&mut targets, Va(length_va))?;
                        }
                        if kind == Some("ShortString") {
                            write_line(
                                out,
                                budget,
                                &format!("    length byte at 0x{:08x}", va.0 - 1),
                            )?;
                        }
                        let refs = index.references_with_kind(image, &targets, budget)?;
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
                    Ok(())
                };
                for_each_overlap(image.data(), &pattern, budget, &mut callback)?;
            }
        }
        for holder in holders {
            any_match = true;
            let text = repr_with_budget(&holder.text, budget)?;
            write_line(
                out,
                budget,
                &format!("{needle_repr} in {text} at 0x{:08x}", holder.va.0),
            )?;
            let targets = [holder.va];
            let refs = index.references_with_kind(image, &targets, budget)?;
            if refs.is_empty() {
                write_line(out, budget, "    no direct references")?;
            } else {
                print_ref_sites(out, budget, image, &context, refs.iter().copied())?;
            }
        }
        if print_resstrings(
            out,
            image,
            &catalog,
            &mut index,
            &context,
            (needle, &needle_repr),
            budget,
        )? {
            any_match = true;
        }
    }
    Ok(CommandReport {
        matched: any_match,
        resources: catalog.resource_state,
        resource_issues: catalog.resource_issues,
        relocations: catalog.relocation_state,
        relocation_issues: catalog.relocation_issues,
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
                ImportTarget::Ordinal(ordinal) => format!("ord{ordinal}"),
                ImportTarget::Name { name, .. } => latin1_string(name),
            };
            emit_flag(
                out,
                budget,
                &mut used,
                &flag_name("thunk.", &name, 96),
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
        emit_flag(
            out,
            budget,
            &mut used,
            &flag_name("str.", &literal.text, 48),
            literal.size,
            literal.va,
        )?;
        strings += 1;
    }
    for pchar in &pchars {
        emit_flag(
            out,
            budget,
            &mut used,
            &flag_name("str.", &pchar.text, 48),
            pchar.size,
            pchar.va,
        )?;
        strings += 1;
    }
    let relocation_issues = status.issues().collect::<Vec<_>>();
    Ok(FlagsReport {
        thunks,
        strings,
        relocations: status.state(),
        relocation_issues,
    })
}

struct DescribeContext {
    sections: Vec<(Rva, Vec<(u32, Va)>)>,
    funcs: Vec<(Va, String)>,
    func_addrs: Vec<Va>,
}

impl DescribeContext {
    fn new(image: &PeView<'_>, catalog: &StringCatalog<'_>, budget: &mut Budget) -> Result<Self> {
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
        for &(rva, _, name) in &catalog.export_names {
            if name.starts_with(b"@$xp$")
                || (name.first() == Some(&b'@') && name.last() == Some(&b'@'))
            {
                continue;
            }
            let va = Va(image.image_base().0 + u64::from(rva.0));
            if !in_code(image, va) {
                continue;
            }
            budget.push(&mut funcs, (va, latin1_string(name)))?;
        }
        budget.sort(funcs.len())?;
        funcs.sort_unstable_by(|(left_va, left_name), (right_va, right_name)| {
            left_va
                .cmp(right_va)
                .then_with(|| left_name.as_bytes().cmp(right_name.as_bytes()))
        });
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
        let Some(rva) = image.va_to_rva(va) else {
            return Ok(vec!["in section ?".to_owned()]);
        };
        if !in_code(image, va) {
            let name = image
                .section_at(rva)
                .map(|section| {
                    let end = section.name.iter().position(|&b| b == 0).unwrap_or(8);
                    safe_bytes(&section.name[..end])
                })
                .unwrap_or_else(|| "?".to_owned());
            return Ok(vec![format!("in section {name}")]);
        }
        let section = image.section_at(rva);
        let mut lines = Vec::new();
        if let Some(section) = section {
            let delta = rva.0 - section.rva.0;
            let lookup = u64::from((self.sections.len().max(1) as u64).ilog2() + 1);
            budget.work(lookup)?;
            if let Ok(index) = self
                .sections
                .binary_search_by_key(&section.rva, |&(key, _)| key)
                && let Some(prologue) = self.sections[index]
                    .1
                    .partition_point(|&(offset, _)| offset < delta)
                    .checked_sub(1)
                    .map(|at| self.sections[index].1[at].1)
            {
                lines.push(format!(
                    "nearest prologue 0x{:08x}, not checked to reach it",
                    prologue.0
                ));
            }
        }
        let lookup = u64::from((self.func_addrs.len().max(1) as u64).ilog2() + 1);
        budget.work(lookup)?;
        let index = self.func_addrs.partition_point(|&addr| addr <= va);
        if index > 0 {
            let (addr, name) = &self.funcs[index - 1];
            lines.push(format!(
                "prev export 0x{:08x} {}",
                addr.0,
                safe_bytes(name.as_bytes())
            ));
        }
        if index < self.funcs.len() {
            let (addr, name) = &self.funcs[index];
            lines.push(format!(
                "next export 0x{:08x} {}",
                addr.0,
                safe_bytes(name.as_bytes())
            ));
        }
        Ok(lines)
    }
}

fn print_ref_sites<W: Write>(
    out: &mut W,
    budget: &mut Budget,
    image: &PeView<'_>,
    context: &DescribeContext,
    refs: impl Iterator<Item = (bool, Va)>,
) -> Result<()> {
    let mut refs = refs.collect::<Vec<_>>();
    budget.sort(refs.len())?;
    refs.sort_unstable_by_key(|&(_, site)| site);
    for (is_ref, site) in refs {
        let kind = if is_ref { "ref" } else { "ptr" };
        write_line(out, budget, &format!("    {kind} 0x{:08x}", site.0))?;
        for line in context.describe(image, site, budget)? {
            write_line(out, budget, &format!("        {line}"))?;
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
    needle: (&str, &str),
    budget: &mut Budget,
) -> Result<bool> {
    let (needle, needle_repr) = needle;
    let mut matches = Vec::new();
    for text in &catalog.resources {
        if text.text.contains(needle) {
            budget.push(&mut matches, text)?;
        }
    }
    if matches.is_empty() {
        return Ok(false);
    }
    let mut wanted = Vec::new();
    for text in &matches {
        let start = catalog.records.partition_point(|&(id, _)| id < text.id);
        let end = catalog.records.partition_point(|&(id, _)| id <= text.id);
        for &(_, va) in &catalog.records[start..end] {
            budget.push(&mut wanted, va)?;
        }
    }
    budget.sort(wanted.len())?;
    wanted.sort_unstable();
    wanted.dedup();
    let refs = index.references_with_target(image, &wanted, budget)?;
    for text in matches {
        let where_ = if text.text == needle {
            String::new()
        } else {
            let rendered = repr_with_budget(&text.text, budget)?;
            format!(" in {rendered}")
        };
        let start = catalog
            .resources
            .partition_point(|other| other.id < text.id);
        let end = catalog
            .resources
            .partition_point(|other| other.id <= text.id);
        let languages = end - start;
        let language = if languages > 1 {
            text.language
                .map(|language| format!(", language 0x{language:04x}"))
                .unwrap_or_default()
        } else {
            String::new()
        };
        write_line(
            out,
            budget,
            &format!(
                "{needle_repr} (resourcestring {}{language}){where_}",
                text.id
            ),
        )?;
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
                write_line(
                    out,
                    budget,
                    &format!("    record 0x{:08x} {}", record_va.0, safe_bytes(name)),
                )?;
            } else {
                write_line(out, budget, &format!("    record 0x{:08x}", record_va.0))?;
            }
            let record_refs = refs
                .iter()
                .filter(|&&(_, _, target)| target == record_va)
                .map(|&(is_ref, site, _)| (is_ref, site))
                .collect::<Vec<_>>();
            if !record_refs.is_empty() {
                print_ref_sites(out, budget, image, context, record_refs.into_iter())?;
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
    Ok(true)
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

    fn encode(self, text: &str) -> Option<Vec<u8>> {
        match self {
            Self::Ansi => cp1252_encode(text),
            Self::Utf16 => Some(text.encode_utf16().flat_map(u16::to_le_bytes).collect()),
        }
    }
}

fn cp1252_encode(text: &str) -> Option<Vec<u8>> {
    let mut bytes = Vec::with_capacity(text.len());
    for c in text.chars() {
        bytes.push(cp1252_byte(c)?);
    }
    Some(bytes)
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

fn rva_for_offset(image: &PeView<'_>, offset: u64, budget: &mut Budget) -> Result<Option<Rva>> {
    let mut first = None;
    image.visit_offset_rvas(FileOffset(offset), budget, |rva| {
        if first.is_none() {
            first = Some(rva);
        }
    })?;
    Ok(first)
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
            if data[offset..].starts_with(needle) {
                callback(budget, offset)?;
            }
        }
        start = end;
    }
    Ok(())
}

fn write_line<W: Write>(out: &mut W, budget: &mut Budget, line: &str) -> Result<()> {
    budget.work(line.len() as u64)?;
    out.write_all(line.as_bytes())?;
    out.write_all(b"\n")?;
    Ok(())
}

fn emit_flag<W: Write>(
    out: &mut W,
    budget: &mut Budget,
    used: &mut HashSet<String>,
    name: &str,
    size: usize,
    va: Va,
) -> Result<()> {
    let mut unique = name.to_owned();
    let mut suffix = 1usize;
    while used.contains(&unique) {
        unique.clear();
        let _ = write!(unique, "{name}_{suffix}");
        suffix += 1;
    }
    budget.reserve((unique.len() + 32) as u64)?;
    budget.work(unique.len() as u64)?;
    used.insert(unique.clone());
    write_line(out, budget, &format!("f+ {unique} {size} @ 0x{:08x}", va.0))
}

fn flag_name(prefix: &str, text: &str, limit: usize) -> String {
    let mut out = String::with_capacity(prefix.len() + limit);
    out.push_str(prefix);
    for c in text.trim_start_matches('@').chars().take(limit) {
        if c.is_ascii_alphanumeric() || matches!(c, '.' | '_') {
            out.push(c);
        } else {
            out.push('_');
        }
    }
    out
}

fn latin1_string(bytes: &[u8]) -> String {
    bytes.iter().map(|&byte| char::from(byte)).collect()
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
        let Some(rva) = image.va_to_rva(Va(lo)) else {
            return Err(CommandError::Outside(lo));
        };
        let Some(offset) = image.rva_to_offset(rva) else {
            return Err(CommandError::Outside(lo));
        };
        let start = offset.0 as usize;
        let end = start
            .saturating_add((hi.saturating_sub(lo).saturating_add(3)) as usize)
            .min(image.data().len());
        let chunk = &image.data()[start.min(end)..end];
        budget.work(chunk.len() as u64)?;
        for index in 0..chunk.len().saturating_sub(3) {
            let raw = &chunk[index..index + 4];
            budget.push(
                &mut targets,
                Va(u64::from(u32::from_le_bytes([
                    raw[0], raw[1], raw[2], raw[3],
                ]))),
            )?;
        }
    }
    budget.sort(targets.len())?;
    targets.sort_unstable();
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
