use std::cmp::{Ordering, Reverse};

use memchr::memmem;

use crate::code_index::sort_bound;
use crate::resources::Resources;
use crate::sorting::{sort_by_key, sort_moving_by_key};
use crate::symbols::{ExportTable, ExportTarget, Relocations, TableIssue, TableState, TableStatus};
use crate::unicode_printable::is_printable;
use crate::{Budget, Error, PeView, Result, Rva, Va};

const RT_STRING: u32 = 6;
const MAX_LITERAL: u32 = 1 << 16;
const MAX_PCHAR: usize = 4096;
const RESOURCE_PREFIX: &str = "resourcestring\t";

/// A Delphi literal with the reference-count header. The text borrows the
/// mapped file region and is decoded only when the output line is built.
#[derive(Clone, Copy, Debug)]
pub(crate) struct LiteralSpan<'a> {
    pub(crate) va: Va,
    pub(crate) text: &'a [u8],
    pub(crate) wide: bool,
}

impl LiteralSpan<'_> {
    /// Whether the text has more than the characters that an answer takes.
    fn is_long(&self) -> bool {
        self.text.len() / (1 + usize::from(self.wide)) > MAX_LITERAL as usize
    }
}

/// A zero-terminated PChar or PWideChar literal inside one mapped region.
#[derive(Clone, Copy, Debug)]
struct PcharSpan<'a> {
    va: Va,
    text: &'a [u8],
    wide: bool,
}

impl PcharSpan<'_> {
    /// Whether the text is longer than an answer takes. The terminator of a
    /// narrow one counts.
    fn is_long(&self) -> bool {
        if self.wide {
            self.text.len() > 2 * MAX_PCHAR
        } else {
            self.text.len() >= MAX_PCHAR
        }
    }
}

/// Bytes of text already read, and whether a zero ends them. Many addresses may
/// be inside one long text. They are read in order, so the last run is enough
/// for none of them to read it again.
#[derive(Clone, Copy, Default)]
struct Run {
    start: u64,
    end: u64,
    zero: bool,
    /// Bytes that all the texts had past those that tell that one is long.
    past: usize,
}

impl Run {
    /// Reads the text that starts at `va` and at `tail`. `read` gives how many
    /// bytes of a part of `tail` are text, and whether a zero ends them, and
    /// `enough` bytes tell that a text is too long for an answer.
    ///
    /// Only sections that share bytes of the file have more text past `enough`
    /// than the file, and one more long text there is not read to its end. It
    /// is taken for one that goes to the end of `tail`, and each address inside
    /// it reads at most `enough` bytes.
    fn read(
        &mut self,
        image: &PeView<'_>,
        va: Va,
        tail: &[u8],
        enough: usize,
        read: impl FnOnce(&[u8]) -> Result<(usize, bool)>,
    ) -> Result<(usize, bool)> {
        // No part ends inside a wide character.
        let most = (enough + image.data().len() - self.past) & !1;
        let part = &tail[..tail.len().min(most)];
        let (end, zero) = read(part)?;
        self.past += end.saturating_sub(enough);
        if end == part.len() && end < tail.len() {
            return Ok((tail.len(), true));
        }
        if end > 0 {
            self.start = va.0;
            self.end = va.0 + end as u64;
            self.zero = zero;
        }
        Ok((end, zero))
    }

    /// How many of its bytes come from `va` on, and whether a zero ends them,
    /// when `va` is inside.
    fn after(&self, va: Va) -> Option<(usize, bool)> {
        (self.start..self.end)
            .contains(&va.0)
            .then(|| ((self.end - va.0) as usize, self.zero))
    }
}

/// The last run of each kind of text, for addresses that are read in order.
#[derive(Default)]
pub(crate) struct Runs {
    literal: Run,
    narrow: Run,
    wide: Run,
}

/// A decoded string table entry. The sequence resolves a repeated language,
/// where the last table wins as it does in the reference.
#[derive(Clone, Debug)]
pub(crate) struct ResourceText {
    pub(crate) id: i64,
    pub(crate) language: Option<u32>,
    pub(crate) text: String,
    sequence: usize,
}

pub(crate) struct CatalogLiteral {
    pub(crate) va: Va,
    pub(crate) text: String,
    pub(crate) size: usize,
}

/// The literals that the addresses of a file, or of a range of it, lead to.
pub(crate) struct LiteralTexts {
    pub(crate) literals: Vec<CatalogLiteral>,
    pub(crate) pchars: Vec<CatalogLiteral>,
    /// The literals and the PChar strings left out for their length.
    pub(crate) long: u64,
    pub(crate) long_pchars: u64,
    pub(crate) relocations: TableStatus,
}

pub(crate) struct StringCatalog<'a> {
    pub(crate) literals: Vec<CatalogLiteral>,
    pub(crate) pchars: Vec<CatalogLiteral>,
    pub(crate) resources: Vec<ResourceText>,
    pub(crate) records: Vec<(i64, Va)>,
    pub(crate) export_names: Vec<(Rva, usize, &'a [u8])>,
    pub(crate) string_ranges: Vec<(u64, u64)>,
    pub(crate) long_literals: u64,
    pub(crate) long_pchars: u64,
    pub(crate) resource_state: TableState,
    pub(crate) resource_issues: Vec<(TableIssue, u64)>,
    pub(crate) relocation_state: TableState,
    pub(crate) relocation_issues: Vec<(TableIssue, u64)>,
}

/// Result of the string analysis. The lines are the CLI contract. The table
/// states and issue counts are diagnostics for partial or invalid recovery.
pub struct StringReport {
    pub lines: Vec<String>,
    /// Literals left out for their length.
    pub long_literals: u64,
    /// PChar strings left out for their length.
    pub long_pchars: u64,
    pub resources: TableState,
    pub resource_issues: Vec<(TableIssue, u64)>,
    pub relocations: TableState,
    pub relocation_issues: Vec<(TableIssue, u64)>,
}

/// Builds the sorted lines of the `strings` command.
pub fn analyze(
    image: &PeView<'_>,
    exports: &ExportTable<'_>,
    budget: &mut Budget,
) -> Result<StringReport> {
    let mut resources = Resources::parse(image, budget)?;
    let (resource_texts, _string_ranges) = resource_strings(image, &mut resources, budget)?;
    let resource_state = resources.status().state();
    let resource_issues = resources.status().issues().collect::<Vec<_>>();
    let samples = relocation_samples(image, &resource_texts, budget)?;
    let relocation_state = samples.relocations.state();
    let relocation_issues = samples.relocations.issues().collect::<Vec<_>>();
    let (literals, long_literals) = literals(image, &samples.targets, budget)?;
    let (pchars, long_pchars) = if samples.present {
        pchar_literals(image, &samples.targets, &samples.handlers, budget)?
    } else {
        (Vec::new(), 0)
    };
    let export_names = export_names_by_rva(exports, budget)?;
    let records = records_from_candidates(samples.candidates, budget)?;

    let mut lines = Vec::new();
    for literal in &literals {
        let text = decode_literal(*literal, budget)?;
        let prefix = if literal.wide { "unicode\t" } else { "ansi\t" };
        let line = repr_line(prefix, &text, budget)?;
        budget.push(&mut lines, line)?;
    }
    for pchar in &pchars {
        let text = decode_pchar(*pchar, budget)?;
        let prefix = if pchar.wide { "pwidechar\t" } else { "pchar\t" };
        let line = repr_line(prefix, &text, budget)?;
        budget.push(&mut lines, line)?;
    }
    for text in &resource_texts {
        let record_lookup = u64::from((records.len().max(1) as u64).ilog2() + 1);
        budget.work(record_lookup.saturating_mul(2))?;
        let start = records.partition_point(|&(id, _)| id < text.id);
        let end = records.partition_point(|&(id, _)| id <= text.id);
        let mut labels: Vec<&[u8]> = Vec::new();
        let lookup = u64::from((export_names.len().max(1) as u64).ilog2() + 1);
        for &(_, va) in &records[start..end] {
            budget.work(lookup)?;
            if let Some(rva) = image.va_to_rva(va)
                && let Some(name) = export_name(&export_names, rva)
            {
                budget.push(&mut labels, name)?;
            }
        }
        budget.sort(labels.len())?;
        budgeted_sort(labels.as_mut_slice(), budget, name_cost, |a, b| a.cmp(b))?;
        let mut names_bytes = 0usize;
        for name in &labels {
            names_bytes = names_bytes.saturating_add(name.len());
        }
        budget.work((names_bytes as u64).saturating_mul(2))?;
        let mut label_len = 0usize;
        for name in &labels {
            label_len = label_len.saturating_add(safe_len(name));
        }
        if labels.is_empty() {
            label_len = 1;
        } else {
            label_len = label_len.saturating_add(labels.len() - 1);
        }
        budget.work((text.text.len() as u64).saturating_mul(2))?;
        let repr_len = py_repr_len(&text.text);
        let total = RESOURCE_PREFIX
            .len()
            .saturating_add(label_len)
            .saturating_add(1)
            .saturating_add(repr_len);
        budget.reserve(total as u64)?;
        let mut line = String::with_capacity(total);
        line.push_str(RESOURCE_PREFIX);
        if labels.is_empty() {
            line.push('-');
        } else {
            for (index, name) in labels.iter().enumerate() {
                if index != 0 {
                    line.push(' ');
                }
                push_safe(&mut line, name);
            }
        }
        line.push('\t');
        push_py_repr(&mut line, &text.text);
        budget.push(&mut lines, line)?;
    }
    budget.sort(lines.len())?;
    budgeted_sort(
        lines.as_mut_slice(),
        budget,
        |a: &String, b: &String| line_cost(a, b),
        |a, b| a.cmp(b),
    )?;
    Ok(StringReport {
        lines,
        long_literals,
        long_pchars,
        resources: resource_state,
        resource_issues,
        relocations: relocation_state,
        relocation_issues,
    })
}

pub(crate) fn catalog<'a>(
    image: &PeView<'a>,
    exports: &ExportTable<'a>,
    budget: &mut Budget,
) -> Result<StringCatalog<'a>> {
    let mut resources = Resources::parse(image, budget)?;
    let (resource_texts, string_ranges) = resource_strings(image, &mut resources, budget)?;
    let resource_state = resources.status().state();
    let resource_issues = resources.status().issues().collect::<Vec<_>>();
    let samples = relocation_samples(image, &resource_texts, budget)?;
    let relocation_state = samples.relocations.state();
    let relocation_issues = samples.relocations.issues().collect::<Vec<_>>();
    let (literal_spans, long_literals) = literals(image, &samples.targets, budget)?;
    let (pchar_spans, long_pchars) = if samples.present {
        pchar_literals(image, &samples.targets, &samples.handlers, budget)?
    } else {
        (Vec::new(), 0)
    };
    let export_names = export_names_by_rva(exports, budget)?;
    let records = records_from_candidates(samples.candidates, budget)?;
    let mut literals = Vec::new();
    for span in literal_spans {
        let text = decode_literal(span, budget)?;
        budget.push(
            &mut literals,
            CatalogLiteral {
                va: span.va,
                size: span.text.len(),
                text,
            },
        )?;
    }
    let mut pchars = Vec::new();
    for span in pchar_spans {
        let text = decode_pchar(span, budget)?;
        budget.push(
            &mut pchars,
            CatalogLiteral {
                va: span.va,
                size: span.text.len(),
                text,
            },
        )?;
    }
    Ok(StringCatalog {
        literals,
        pchars,
        resources: resource_texts,
        records,
        export_names,
        string_ranges,
        long_literals,
        long_pchars,
        resource_state,
        resource_issues,
        relocation_state,
        relocation_issues,
    })
}

pub(crate) fn all_literals(image: &PeView<'_>, budget: &mut Budget) -> Result<LiteralTexts> {
    let samples = relocation_samples(image, &[], budget)?;
    let (literal_spans, long_literals) = literals(image, &samples.targets, budget)?;
    let (pchar_spans, long_pchars) = if samples.present {
        pchar_literals(image, &samples.targets, &samples.handlers, budget)?
    } else {
        (Vec::new(), 0)
    };
    let mut literals = Vec::new();
    for span in literal_spans {
        let text = decode_literal(span, budget)?;
        budget.push(
            &mut literals,
            CatalogLiteral {
                va: span.va,
                size: span.text.len(),
                text,
            },
        )?;
    }
    let mut pchars = Vec::new();
    for span in pchar_spans {
        let text = decode_pchar(span, budget)?;
        budget.push(
            &mut pchars,
            CatalogLiteral {
                va: span.va,
                size: span.text.len(),
                text,
            },
        )?;
    }
    Ok(LiteralTexts {
        literals,
        pchars,
        long: long_literals,
        long_pchars,
        relocations: samples.relocations,
    })
}

/// The literal at `va`, or one more in `long` when it is too long.
pub(crate) fn literal_catalog_at(
    image: &PeView<'_>,
    va: Va,
    long: &mut u64,
    runs: &mut Runs,
    budget: &mut Budget,
) -> Result<Option<CatalogLiteral>> {
    let Some(span) = read_literal(image, va, Some(&mut runs.literal), budget)? else {
        return Ok(None);
    };
    if span.is_long() {
        *long += 1;
        return Ok(None);
    }
    let text = decode_literal(span, budget)?;
    Ok(Some(CatalogLiteral {
        va: span.va,
        size: span.text.len(),
        text,
    }))
}

/// The PChar at `va`, or one more in `long` when it is too long.
pub(crate) fn pchar_catalog_at(
    image: &PeView<'_>,
    va: Va,
    long: &mut u64,
    runs: &mut Runs,
    budget: &mut Budget,
) -> Result<Option<CatalogLiteral>> {
    let Some(span) = pchar_at(image, va, runs, budget)? else {
        return Ok(None);
    };
    if span.is_long() {
        *long += 1;
        return Ok(None);
    }
    let text = decode_pchar(span, budget)?;
    Ok(Some(CatalogLiteral {
        va: span.va,
        size: span.text.len(),
        text,
    }))
}

pub(crate) fn in_code(image: &PeView<'_>, va: Va) -> bool {
    image.is_code_extent(va)
}

/// `name` as every output shows it, paid for before it is written.
pub(crate) fn safe_budgeted(name: &[u8], budget: &mut Budget) -> Result<String> {
    budget.work(name.len() as u64)?;
    let capacity = safe_len(name);
    budget.work(capacity as u64)?;
    budget.reserve(capacity as u64)?;
    Ok(safe_bytes(name))
}

pub(crate) fn safe_bytes(name: &[u8]) -> String {
    let mut text = String::new();
    push_safe(&mut text, name);
    text
}

struct RelocSamples {
    present: bool,
    targets: Vec<Va>,
    handlers: Vec<Va>,
    candidates: Vec<(i64, u32, Va)>,
    relocations: TableStatus,
}

fn relocation_samples(
    image: &PeView<'_>,
    texts: &[ResourceText],
    budget: &mut Budget,
) -> Result<RelocSamples> {
    let mut samples = RelocSamples {
        present: false,
        targets: Vec::new(),
        handlers: Vec::new(),
        candidates: Vec::new(),
        relocations: TableStatus::new(),
    };
    let exists = |id: u32| {
        texts
            .binary_search_by_key(&i64::from(id), |text| text.id)
            .is_ok()
    };
    let text_lookup = u64::from((texts.len().max(1) as u64).ilog2() + 1);
    let state = Relocations::scan_highlow(image, budget, |budget, patched| {
        let (rva, va) = (patched.rva, patched.va());
        let Some(value) = patched.value(budget)? else {
            return Ok(());
        };
        budget.push(&mut samples.targets, Va(u64::from(value)))?;
        if let Some(before) = rva.0.checked_sub(2)
            && let Some(bytes) = patched.read(Rva(before), 9, budget)?
            && bytes[0..2] == [0x55, 0x68]
            && bytes[6..9] == [0x64, 0xff, 0x30]
        {
            budget.push(&mut samples.handlers, Va(u64::from(value)))?;
        }
        if !texts.is_empty()
            && let Some(after) = rva.0.checked_add(4)
            && let Some(ident) = patched.dword(Rva(after), budget)?
            && value != 0
        {
            budget.work(text_lookup)?;
            if exists(ident) {
                budget.push(&mut samples.candidates, (i64::from(ident), value, va))?;
            }
        }
        Ok(())
    })?;
    samples.relocations = state;
    samples.present = samples.relocations.state() != TableState::Absent;
    if !samples.present {
        for_each_section_bytes(image, true, budget, |budget, va, bytes| {
            budget.work(bytes.len() as u64)?;
            for found in memmem::find_iter(bytes, &[0xff; 4]) {
                let target =
                    va.0.checked_add(found as u64)
                        .and_then(|v| v.checked_add(8))
                        .ok_or(Error::Overflow("literal reference"))?;
                budget.push(&mut samples.targets, Va(target))?;
            }
            Ok(())
        })?;
        let mut previous: Option<(Va, u32)> = None;
        for_each_section_bytes(image, false, budget, |budget, va, bytes| {
            let len = bytes.len() & !3;
            budget.work((len / 4) as u64)?;
            for offset in (0..len).step_by(4) {
                let raw = &bytes[offset..offset + 4];
                let value = u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]);
                let current = Va(va.0 + offset as u64);
                if let Some((previous_va, module)) = previous
                    && previous_va.0 + 4 == current.0
                    && module != 0
                {
                    budget.work(text_lookup)?;
                    if exists(value) {
                        budget.push(
                            &mut samples.candidates,
                            (i64::from(value), module, previous_va),
                        )?;
                    }
                }
                previous = Some((current, value));
            }
            Ok(())
        })?;
    }
    budget.sort(samples.targets.len())?;
    sort_by_key(&mut samples.targets, budget, |&item| item)?;
    samples.targets.dedup();
    budget.sort(samples.handlers.len())?;
    sort_by_key(&mut samples.handlers, budget, |&item| item)?;
    samples.handlers.dedup();
    Ok(samples)
}

pub(crate) fn for_each_section_bytes<'a>(
    image: &PeView<'a>,
    executable_only: bool,
    budget: &mut Budget,
    mut callback: impl FnMut(&mut Budget, Va, &'a [u8]) -> Result<()>,
) -> Result<()> {
    for section in image.sections() {
        if executable_only && !section.executable {
            continue;
        }
        let declared = section.raw_size.min(section.content_size());
        let tail = match image.tail(section.rva) {
            Ok(tail) => tail,
            Err(Error::Malformed(_)) => continue,
            Err(err) => return Err(err),
        };
        let len = (declared as usize).min(tail.len());
        if len == 0 {
            continue;
        }
        let va = Va(image.image_base().0 + u64::from(section.rva.0));
        callback(budget, va, &tail[..len])?;
    }
    Ok(())
}

/// The literals at `targets`, and how many more are too long.
fn literals<'a>(
    image: &PeView<'a>,
    targets: &[Va],
    budget: &mut Budget,
) -> Result<(Vec<LiteralSpan<'a>>, u64)> {
    let mut result = Vec::new();
    let mut long = 0;
    let mut run = Run::default();
    for &va in targets {
        match read_literal(image, va, Some(&mut run), budget)? {
            Some(span) if span.is_long() => long += 1,
            Some(span) => budget.push(&mut result, span)?,
            None => {}
        }
    }
    Ok((result, long))
}

/// The PChar strings at `targets`, and how many more are too long.
fn pchar_literals<'a>(
    image: &PeView<'a>,
    targets: &[Va],
    handlers: &[Va],
    budget: &mut Budget,
) -> Result<(Vec<PcharSpan<'a>>, u64)> {
    let mut result = Vec::new();
    let mut long = 0;
    let mut runs = Runs::default();
    let handler_lookup = u64::from((handlers.len().max(1) as u64).ilog2() + 1);
    for &va in targets {
        budget.work(handler_lookup)?;
        if handlers.binary_search(&va).is_ok() {
            continue;
        }
        let Some(rva) = image.va_to_rva(va) else {
            continue;
        };
        if image.section_at(rva).is_none() {
            continue;
        }
        match pchar_at(image, va, &mut runs, budget)? {
            Some(span) if span.is_long() => long += 1,
            Some(span) => budget.push(&mut result, span)?,
            None => {}
        }
    }
    Ok((result, long))
}

pub(crate) fn literal_at<'a>(
    image: &PeView<'a>,
    va: Va,
    budget: &mut Budget,
) -> Result<Option<LiteralSpan<'a>>> {
    read_literal(image, va, None, budget)
}

/// The literal at `va`. One that is too long is only read with `run`, the last
/// text that such a literal had.
fn read_literal<'a>(
    image: &PeView<'a>,
    va: Va,
    run: Option<&mut Run>,
    budget: &mut Budget,
) -> Result<Option<LiteralSpan<'a>>> {
    let Some(header_va) = va.0.checked_sub(8) else {
        return Ok(None);
    };
    let Some(rva) = image.va_to_rva(Va(header_va)) else {
        return Ok(None);
    };
    let header_tail = match image.tail(rva) {
        Ok(tail) => tail,
        Err(Error::Malformed(_)) => return Ok(None),
        Err(err) => return Err(err),
    };
    if header_tail.len() < 8 {
        return Ok(None);
    }
    budget.work(8)?;
    let header = &header_tail[..8];
    if header[0..4] != [0xff; 4] {
        return Ok(None);
    }
    let raw = &header[4..8];
    let n = u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]);
    if n == 0 {
        return Ok(None);
    }
    let n = n as usize;
    if n > MAX_LITERAL as usize {
        return match run {
            Some(run) => read_long_literal(image, va, n, header_tail, run, budget),
            None => Ok(None),
        };
    }

    // A UnicodeString structure starts two bytes before the RefCnt header.
    // Require the prefix, header, text and terminator in the same mapped
    // region; the tail from the prefix makes that true by construction.
    if let Some(prefix_va) = va.0.checked_sub(10)
        && let Some(prefix_rva) = image.va_to_rva(Va(prefix_va))
        && let Ok(prefix_tail) = image.tail(prefix_rva)
        && prefix_tail.len() >= 2
    {
        budget.work(2)?;
        if prefix_tail[0..2] == [0x02, 0x00] {
            let text_len = n.checked_mul(2).ok_or(Error::Overflow("literal length"))?;
            let needed = 10usize
                .checked_add(text_len)
                .and_then(|len| len.checked_add(2))
                .ok_or(Error::Overflow("literal length"))?;
            if prefix_tail.len() >= needed {
                budget.work((text_len + 2) as u64)?;
                if prefix_tail[2..6] == [0xff; 4]
                    && prefix_tail[6..10] == header[4..8]
                    && prefix_tail[10 + text_len..12 + text_len] == [0, 0]
                {
                    let text = &prefix_tail[10..10 + text_len];
                    if utf16_acceptable(text) {
                        return Ok(Some(LiteralSpan {
                            va,
                            text,
                            wide: true,
                        }));
                    }
                    return Ok(None);
                }
            }
        }
    }

    let ansi_len = n.checked_add(1).ok_or(Error::Overflow("literal length"))?;
    if header_tail.len() < 8 + ansi_len {
        return Ok(None);
    }
    budget.work(ansi_len as u64)?;
    let text = &header_tail[8..8 + n];
    if header_tail[8 + n] != 0 {
        return Ok(None);
    }
    if text.iter().all(|&byte| literal_char_ok(cp1252(byte))) {
        Ok(Some(LiteralSpan {
            va,
            text,
            wide: false,
        }))
    } else {
        Ok(None)
    }
}

/// The literal at `va` of `n` characters, more than an answer takes. The first
/// one that is not text ends its reading, and each block is paid before the look
/// at it, so a length that is not one costs little.
///
/// No text is read again and again for the headers inside it. The four bytes 0xff
/// of a header are no wide text, and an ANSI text is in `run`.
fn read_long_literal<'a>(
    image: &PeView<'a>,
    va: Va,
    n: usize,
    header_tail: &'a [u8],
    run: &mut Run,
    budget: &mut Budget,
) -> Result<Option<LiteralSpan<'a>>> {
    // Neither form of the text goes past what an index can say.
    if n.checked_mul(2).is_none_or(|bytes| bytes > usize::MAX - 12) {
        return Ok(None);
    }
    budget.work(12)?;
    let prefix = va.0.checked_sub(10).and_then(|va| image.va_to_rva(Va(va)));
    if let Some(tail) = prefix.and_then(|rva| image.tail(rva).ok())
        && tail.starts_with(&[2, 0])
        && tail.get(2..10) == Some(&header_tail[..8])
        && let Some(text) = tail.get(10..10 + 2 * n)
        && tail.get(10 + 2 * n..12 + 2 * n) == Some(&[0, 0])
    {
        // The addresses inside `run` are of ANSI texts.
        let ansi = *run;
        let (end, _) = run.read(image, va, text, 0, |part| long_utf16_end(part, budget))?;
        *run = Run {
            past: run.past,
            ..ansi
        };
        return Ok((end == text.len()).then_some(LiteralSpan {
            va,
            text,
            wide: true,
        }));
    }
    let Some(text) = header_tail.get(8..8 + n) else {
        return Ok(None);
    };
    if header_tail.get(8 + n) != Some(&0) {
        return Ok(None);
    }
    let (end, _) = match run.after(va) {
        Some(known) => known,
        None => run.read(image, va, text, 0, |part| {
            text_end(part, |byte| literal_char_ok(cp1252(byte)), budget)
        })?,
    };
    Ok((end >= n).then_some(LiteralSpan {
        va,
        text,
        wide: false,
    }))
}

/// How many bytes of `text` are what [`utf16_acceptable`] takes, paid by the
/// block. No zero ends them.
fn long_utf16_end(text: &[u8], budget: &mut Budget) -> Result<(usize, bool)> {
    let units = text.as_chunks::<2>().0.iter();
    let mut chars = char::decode_utf16(units.map(|unit| u16::from_le_bytes(*unit)));
    let (mut at, mut paid) = (0, 0);
    while at < text.len() {
        // A character takes at most two units.
        if at + 4 > paid {
            budget.work(256)?;
            paid += 256;
        }
        let Some(next) = chars.next() else {
            break;
        };
        let c = next.unwrap_or('\u{fffd}');
        if !literal_char_ok(c) {
            break;
        }
        at += 2 * c.len_utf16();
    }
    Ok((at, false))
}

/// How many bytes of `tail` are the text that `ok` takes, and whether a zero
/// ends them. Each block is paid before the look at it.
fn text_end(tail: &[u8], ok: fn(u8) -> bool, budget: &mut Budget) -> Result<(usize, bool)> {
    for (index, block) in tail.chunks(256).enumerate() {
        budget.work(block.len() as u64)?;
        if let Some(at) = block.iter().position(|&byte| !ok(byte)) {
            return Ok((256 * index + at, block[at] == 0));
        }
    }
    Ok((tail.len(), false))
}

fn pchar_byte_ok(byte: u8) -> bool {
    (0x20..0x7f).contains(&byte) || matches!(byte, b'\t' | b'\r' | b'\n')
}

/// How many bytes of `tail` are wide text, and whether a zero ends them.
fn wide_end(tail: &[u8], budget: &mut Budget) -> Result<(usize, bool)> {
    let mut end = 0;
    while let Some(&[low, high]) = tail.get(end..end + 2) {
        budget.work(2)?;
        if high != 0 || !wide_char_ok(latin1(low)) {
            return Ok((end, low == 0 && high == 0));
        }
        end += 2;
    }
    Ok((end, false))
}

/// The PChar or PWideChar at `va`, whatever its length is.
fn pchar_at<'a>(
    image: &PeView<'a>,
    va: Va,
    runs: &mut Runs,
    budget: &mut Budget,
) -> Result<Option<PcharSpan<'a>>> {
    let Some(rva) = image.va_to_rva(va) else {
        return Ok(None);
    };
    let tail = match image.tail(rva) {
        Ok(tail) => tail,
        Err(Error::Malformed(_)) => return Ok(None),
        Err(err) => return Err(err),
    };
    if read_literal(image, va, Some(&mut runs.literal), budget)?.is_some() {
        return Ok(None);
    }

    // The other half of a wide character starts no text.
    let (end, zero) = match runs.wide.after(va) {
        Some((left, zero)) if left % 2 == 0 => {
            budget.work(2)?;
            (left, zero)
        }
        _ => runs.wide.read(image, va, tail, 2 * MAX_PCHAR + 2, |part| {
            wide_end(part, budget)
        })?,
    };
    if zero && end >= 6 {
        return Ok(Some(PcharSpan {
            va,
            text: &tail[..end],
            wide: true,
        }));
    }

    let (end, zero) = match runs.narrow.after(va) {
        Some(known) => {
            budget.work(1)?;
            known
        }
        None => runs.narrow.read(image, va, tail, MAX_PCHAR, |part| {
            text_end(part, pchar_byte_ok, budget)
        })?,
    };
    if !zero {
        return Ok(None);
    }
    let raw = &tail[..end];
    if raw.len() < 4 || !(0x20..0x7f).contains(&raw[0]) {
        return Ok(None);
    }
    if let Some(name) = raw[1..].get(..usize::from(raw[0])) {
        // An address inside a text that was read before has not paid for them.
        budget.work(name.len() as u64)?;
        if short_name_fullmatch(name) {
            return Ok(None);
        }
    }
    let value = u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]);
    let low = image.image_base().0;
    let high = low + u64::from(image.declared_image_size());
    if (low..high).contains(&u64::from(value)) {
        return Ok(None);
    }
    Ok(Some(PcharSpan {
        va,
        text: raw,
        wide: false,
    }))
}

fn utf16_acceptable(bytes: &[u8]) -> bool {
    let (units, remainder) = bytes.as_chunks::<2>();
    for result in char::decode_utf16(units.iter().map(|unit| u16::from_le_bytes(*unit))) {
        let c = result.unwrap_or('\u{fffd}');
        if !literal_char_ok(c) {
            return false;
        }
    }
    remainder.is_empty() || literal_char_ok('\u{fffd}')
}

fn short_name_fullmatch(raw: &[u8]) -> bool {
    let Some((&first, rest)) = raw.split_first() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == b'_')
        && rest.iter().all(|&byte| {
            byte.is_ascii_alphanumeric()
                || byte == b'_'
                || matches!(
                    byte,
                    b'<' | b'>' | b'.' | b',' | b'$' | b' ' | b'`' | b'[' | b']'
                )
        })
}

type ResourceStrings = (Vec<ResourceText>, Vec<(u64, u64)>);

fn resource_strings(
    image: &PeView<'_>,
    resources: &mut Resources,
    budget: &mut Budget,
) -> Result<ResourceStrings> {
    let mut texts = Vec::new();
    let mut ranges = Vec::new();
    let mut sequence = 0usize;
    for index in 0..resources.entries().len() {
        let entry = resources.entries()[index];
        if entry.type_id != RT_STRING {
            continue;
        }
        let Some(name_id) = entry.name_id else {
            continue;
        };
        let Some(body) = resources.data(image, &entry, budget)? else {
            continue;
        };
        if let Some(offset) = image.rva_to_offset(entry.data_rva) {
            budget.push(&mut ranges, (offset.0, offset.0 + body.len() as u64))?;
        }
        let first = (i64::from(name_id) - 1) * 16;
        let mut position = 0usize;
        for index in 0..16i64 {
            if position + 2 > body.len() {
                break;
            }
            let n = usize::from(u16::from_le_bytes([body[position], body[position + 1]]));
            let start = position + 2;
            let end = start.saturating_add(2 * n).min(body.len());
            if n != 0 {
                let text = decode_utf16(&body[start..end], budget)?;
                let text = ResourceText {
                    id: first + index,
                    language: entry.language,
                    text,
                    sequence,
                };
                sequence += 1;
                budget.push(&mut texts, text)?;
            }
            position = position.saturating_add(2 + 2 * n);
        }
    }
    budget.sort(texts.len())?;
    // For a repeated language the last table in the file wins.
    sort_moving_by_key(&mut texts, budget, |text| {
        (text.id, text.language, Reverse(text.sequence))
    })?;
    texts.dedup_by(|a, b| a.id == b.id && a.language == b.language);
    budget.sort(texts.len())?;
    sort_moving_by_key(&mut texts, budget, |text| (text.id, text.language))?;
    Ok((texts, ranges))
}

fn records_from_candidates(
    candidates: Vec<(i64, u32, Va)>,
    budget: &mut Budget,
) -> Result<Vec<(i64, Va)>> {
    let Some(handle) = common_module(&candidates, budget)? else {
        return Ok(Vec::new());
    };
    let mut records = Vec::new();
    for (ident, module, va) in candidates {
        if module == handle {
            budget.push(&mut records, (ident, va))?;
        }
    }
    budget.sort(records.len())?;
    sort_by_key(&mut records, budget, |&(id, _)| id)?;
    Ok(records)
}

fn common_module(candidates: &[(i64, u32, Va)], budget: &mut Budget) -> Result<Option<u32>> {
    let mut modules = Vec::new();
    for (index, &(_, module, _)) in candidates.iter().enumerate() {
        budget.push(&mut modules, (module, index))?;
    }
    budget.sort(modules.len())?;
    sort_by_key(&mut modules, budget, |&item| item)?;
    let mut best: Option<(u32, usize, usize)> = None;
    let mut index = 0;
    while index < modules.len() {
        let module = modules[index].0;
        let first = modules[index].1;
        let start = index;
        while index < modules.len() && modules[index].0 == module {
            index += 1;
        }
        let count = index - start;
        if best.is_none_or(|(_, best_count, best_first)| {
            count > best_count || (count == best_count && first < best_first)
        }) {
            best = Some((module, count, first));
        }
    }
    Ok(best.map(|(module, _, _)| module))
}

pub(crate) fn export_names_by_rva<'a>(
    exports: &ExportTable<'a>,
    budget: &mut Budget,
) -> Result<Vec<(Rva, usize, &'a [u8])>> {
    // One unit per name visited, the names left out of the list included, and
    // the search of its ordinal among the slots without an address.
    let per_name = 1 + exports.ordinal_work();
    budget.work((exports.names().len() as u64).saturating_mul(per_name))?;
    let mut names = Vec::new();
    for (index, entry) in exports.names().iter().enumerate() {
        if let Some(ExportTarget::Address(rva)) = exports.by_ordinal(entry.ordinal) {
            budget.push(&mut names, (rva, index, entry.name))?;
        }
    }
    budget.sort(names.len())?;
    sort_by_key(&mut names, budget, |&(rva, index, _)| (rva, index))?;
    Ok(names)
}

pub(crate) fn export_name<'a>(names: &[(Rva, usize, &'a [u8])], rva: Rva) -> Option<&'a [u8]> {
    let index = names.partition_point(|&(key, _, _)| key < rva);
    names
        .get(index)
        .filter(|&&(key, _, _)| key == rva)
        .map(|&(_, _, name)| name)
}

fn decode_literal(span: LiteralSpan<'_>, budget: &mut Budget) -> Result<String> {
    if span.wide {
        decode_utf16(span.text, budget)
    } else {
        budget.work((span.text.len() as u64).saturating_mul(2))?;
        let capacity = span.text.iter().fold(0usize, |total, &byte| {
            total.saturating_add(cp1252(byte).len_utf8())
        });
        budget.reserve(capacity as u64)?;
        let mut text = String::with_capacity(capacity);
        for &byte in span.text {
            text.push(cp1252(byte));
        }
        Ok(text)
    }
}

fn decode_pchar(span: PcharSpan<'_>, budget: &mut Budget) -> Result<String> {
    if span.wide {
        budget.work((span.text.len() as u64).saturating_mul(2))?;
        let capacity = span.text.iter().step_by(2).fold(0usize, |total, &byte| {
            total.saturating_add(latin1(byte).len_utf8())
        });
        budget.reserve(capacity as u64)?;
        let mut text = String::with_capacity(capacity);
        for &byte in span.text.iter().step_by(2) {
            text.push(latin1(byte));
        }
        Ok(text)
    } else {
        budget.work((span.text.len() as u64).saturating_mul(2))?;
        let capacity = span.text.iter().fold(0usize, |total, &byte| {
            total.saturating_add(latin1(byte).len_utf8())
        });
        budget.reserve(capacity as u64)?;
        let mut text = String::with_capacity(capacity);
        for &byte in span.text {
            text.push(latin1(byte));
        }
        Ok(text)
    }
}

fn decode_utf16(bytes: &[u8], budget: &mut Budget) -> Result<String> {
    budget.work(bytes.len() as u64)?;
    budget.reserve(
        (bytes.len() as u64)
            .checked_mul(3)
            .ok_or(Error::Limit("memory"))?,
    )?;
    Ok(decode_utf16_raw(bytes))
}

pub(crate) fn decode_cp1252(bytes: &[u8]) -> String {
    bytes.iter().map(|&byte| cp1252(byte)).collect()
}

pub(crate) fn decode_utf16_raw(bytes: &[u8]) -> String {
    let mut text = String::with_capacity(bytes.len());
    push_utf16(&mut text, bytes);
    text
}

/// Appends the text of `span` as `decode_literal` decodes it, into a buffer
/// that the caller reuses and charges.
pub(crate) fn push_literal(text: &mut String, span: LiteralSpan<'_>) {
    if span.wide {
        push_utf16(text, span.text);
    } else {
        text.extend(span.text.iter().map(|&byte| cp1252(byte)));
    }
}

/// Bytes that `push_literal` may append for `span`.
pub(crate) fn literal_capacity(span: LiteralSpan<'_>) -> usize {
    // A UTF-16 unit decodes to at most 3 bytes of UTF-8, and a cp1252 byte
    // to at most 3.
    span.text.len().saturating_mul(3)
}

fn push_utf16(text: &mut String, bytes: &[u8]) {
    let (units, remainder) = bytes.as_chunks::<2>();
    for result in char::decode_utf16(units.iter().map(|unit| u16::from_le_bytes(*unit))) {
        text.push(result.unwrap_or('\u{fffd}'));
    }
    if !remainder.is_empty() {
        // Python folds a trailing odd byte into an unpaired high surrogate at
        // the end of the input, producing one replacement instead of two.
        let ends_with_high = units
            .last()
            .is_some_and(|unit| (0xd800..=0xdbff).contains(&u16::from_le_bytes(*unit)));
        if !ends_with_high {
            text.push('\u{fffd}');
        }
    }
}

fn cp1252(byte: u8) -> char {
    match byte {
        0x80 => '\u{20ac}',
        0x82 => '\u{201a}',
        0x83 => '\u{0192}',
        0x84 => '\u{201e}',
        0x85 => '\u{2026}',
        0x86 => '\u{2020}',
        0x87 => '\u{2021}',
        0x88 => '\u{02c6}',
        0x89 => '\u{2030}',
        0x8a => '\u{0160}',
        0x8b => '\u{2039}',
        0x8c => '\u{0152}',
        0x8e => '\u{017d}',
        0x91 => '\u{2018}',
        0x92 => '\u{2019}',
        0x93 => '\u{201c}',
        0x94 => '\u{201d}',
        0x95 => '\u{2022}',
        0x96 => '\u{2013}',
        0x97 => '\u{2014}',
        0x98 => '\u{02dc}',
        0x99 => '\u{2122}',
        0x9a => '\u{0161}',
        0x9b => '\u{203a}',
        0x9c => '\u{0153}',
        0x9e => '\u{017e}',
        0x9f => '\u{0178}',
        _ => latin1(byte),
    }
}

fn latin1(byte: u8) -> char {
    char::from(byte)
}

fn literal_char_ok(c: char) -> bool {
    ('\0' < c && c < ' ') || c == '\x7f' || is_printable(c)
}

fn wide_char_ok(c: char) -> bool {
    is_printable(c) || matches!(c, '\t' | '\r' | '\n')
}

pub(crate) fn repr_with_budget(text: &str, budget: &mut Budget) -> Result<String> {
    budget.work((text.len() as u64).saturating_mul(2))?;
    let len = py_repr_len(text);
    budget.reserve(len as u64)?;
    let mut out = String::with_capacity(len);
    push_py_repr(&mut out, text);
    Ok(out)
}

fn repr_line(prefix: &str, text: &str, budget: &mut Budget) -> Result<String> {
    budget.work((prefix.len() as u64).saturating_add((text.len() as u64).saturating_mul(2)))?;
    let repr_len = py_repr_len(text);
    let total = prefix.len().saturating_add(repr_len);
    budget.reserve(total as u64)?;
    let mut line = String::with_capacity(total);
    line.push_str(prefix);
    push_py_repr(&mut line, text);
    Ok(line)
}

pub(crate) fn py_repr_len(text: &str) -> usize {
    let quote = if text.contains('\'') && !text.contains('"') {
        '"'
    } else {
        '\''
    };
    let mut len = 2;
    for c in text.chars() {
        len += match c {
            '\\' | '\t' | '\n' | '\r' => 2,
            c if c == quote => 2,
            c if is_printable(c) => c.len_utf8(),
            c if u32::from(c) <= 0xff => 4,
            c if u32::from(c) <= 0xffff => 6,
            _ => 10,
        };
    }
    len
}

pub(crate) fn push_py_repr(out: &mut String, text: &str) {
    let quote = if text.contains('\'') && !text.contains('"') {
        '"'
    } else {
        '\''
    };
    out.push(quote);
    for c in text.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '\t' => out.push_str("\\t"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            c if c == quote => {
                out.push('\\');
                out.push(quote);
            }
            c if is_printable(c) => out.push(c),
            c if u32::from(c) <= 0xff => push_escape(out, 'x', u32::from(c), 2),
            c if u32::from(c) <= 0xffff => push_escape(out, 'u', u32::from(c), 4),
            c => push_escape(out, 'U', u32::from(c), 8),
        }
    }
    out.push(quote);
}

fn push_escape(out: &mut String, kind: char, code: u32, digits: usize) {
    out.push('\\');
    out.push(kind);
    for shift in (0..digits).rev() {
        let nibble = (code >> (shift * 4)) & 0xf;
        out.push(char::from_digit(nibble, 16).unwrap_or('0'));
    }
}

fn name_cost(a: &&[u8], b: &&[u8]) -> u64 {
    (a.len().min(b.len()) as u64).saturating_add(1)
}

fn line_cost(a: &str, b: &str) -> u64 {
    (a.len().min(b.len()) as u64).saturating_add(1)
}

/// In-place heap sort that charges the comparison width before looking at the
/// two items. Numbers are not enough for long labels and lines that share a
/// prefix.
pub(crate) fn budgeted_sort<T, C, F>(
    items: &mut [T],
    budget: &mut Budget,
    mut cost: C,
    mut cmp: F,
) -> Result<()>
where
    C: FnMut(&T, &T) -> u64,
    F: FnMut(&T, &T) -> Ordering,
{
    if items.len() < 2 {
        return Ok(());
    }
    for start in (0..items.len() / 2).rev() {
        sift_down(items, start, items.len(), budget, &mut cost, &mut cmp)?;
    }
    for end in (1..items.len()).rev() {
        items.swap(0, end);
        sift_down(items, 0, end, budget, &mut cost, &mut cmp)?;
    }
    Ok(())
}

// Items that the insertions of `counted_sort` move, which nothing charges.
#[cfg(test)]
thread_local! {
    static MOVED: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// The longest list that [`counted_sort`] sorts by insertion, which moves at most its square.
const INSERTION_ITEMS: usize = 32;

/// Sorts `items` in place and returns the comparisons that it made, one less than their number
/// when they are in order and at most `sort_bound` more in any order. A short list is sorted by
/// binary insertion, and a long one by a heapsort that takes the root down to a leaf and then up
/// to its place, so on average each makes about half of that bound.
pub(crate) fn counted_sort<T: Ord>(items: &mut [T]) -> u64 {
    let mut compared = 0;
    let mut less = |left: &T, right: &T| {
        crate::look();
        compared += 1;
        left < right
    };
    if items.len() <= INSERTION_ITEMS {
        for at in 1..items.len() {
            if less(&items[at], &items[at - 1]) {
                let place = items[..at - 1].partition_point(|item| !less(&items[at], item));
                #[cfg(test)]
                MOVED.with(|moved| moved.set(moved.get() + (at - place) as u64));
                items[place..=at].rotate_right(1);
            }
        }
        return compared;
    }
    if items.is_sorted_by(|left, right| !less(right, left)) {
        return compared;
    }
    for start in (0..items.len() / 2).rev() {
        sift_through(items, start, &mut less);
    }
    for end in (1..items.len()).rev() {
        items.swap(0, end);
        sift_through(&mut items[..end], 0, &mut less);
    }
    compared
}

/// The most comparisons that [`counted_sort`] makes on `entries` items.
pub(crate) fn counted_sort_bound(entries: usize) -> Result<u64> {
    let pass = entries.saturating_sub(1) as u64;
    Ok(pass.saturating_add(sort_bound(entries)?))
}

/// Sorts `items` and charges the comparisons that it made, once `budget` covers the most that it
/// may make.
pub(crate) fn sort_counted<T: Ord>(items: &mut [T], budget: &mut Budget) -> Result<()> {
    if budget.remaining_work() < counted_sort_bound(items.len())? {
        return Err(Error::Limit("work"));
    }
    budget.work(counted_sort(items))
}

/// Moves the item at `root` to its place in the heap below it, with at most two comparisons for
/// each level.
fn sift_through<T>(items: &mut [T], root: usize, less: &mut impl FnMut(&T, &T) -> bool) {
    let mut at = root;
    while 2 * at + 1 < items.len() {
        let child = 2 * at + 1;
        let right = child + 1 < items.len() && less(&items[child], &items[child + 1]);
        at = child + usize::from(right);
    }
    while at != root && less(&items[at], &items[root]) {
        at = (at - 1) / 2;
    }
    while at != root {
        items.swap(root, at);
        at = (at - 1) / 2;
    }
}

fn sift_down<T, C, F>(
    items: &mut [T],
    mut root: usize,
    end: usize,
    budget: &mut Budget,
    cost: &mut C,
    cmp: &mut F,
) -> Result<()>
where
    C: FnMut(&T, &T) -> u64,
    F: FnMut(&T, &T) -> Ordering,
{
    loop {
        let child = 2 * root + 1;
        if child >= end {
            return Ok(());
        }
        let mut swap = root;
        budget.work(cost(&items[swap], &items[child]))?;
        if cmp(&items[swap], &items[child]) == Ordering::Less {
            swap = child;
        }
        if child + 1 < end {
            budget.work(cost(&items[swap], &items[child + 1]))?;
            if cmp(&items[swap], &items[child + 1]) == Ordering::Less {
                swap = child + 1;
            }
        }
        if swap == root {
            return Ok(());
        }
        items.swap(root, swap);
        root = swap;
    }
}

pub(crate) fn safe_len(name: &[u8]) -> usize {
    name.iter().fold(0usize, |total, &byte| {
        total.saturating_add(if (0x20..=0x7e).contains(&byte) { 1 } else { 4 })
    })
}

fn push_safe(out: &mut String, name: &[u8]) {
    for &byte in name {
        if (0x20..=0x7e).contains(&byte) {
            out.push(char::from(byte));
        } else {
            push_escape(out, 'x', u32::from(byte), 2);
        }
    }
}

#[cfg(test)]
fn py_repr(text: &str) -> String {
    let mut out = String::with_capacity(py_repr_len(text));
    push_py_repr(&mut out, text);
    out
}

#[cfg(test)]
#[allow(clippy::duplicate_mod)]
#[path = "../tests/support/locate_images.rs"]
mod locate_images;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Limits;

    use super::locate_images::{Pe, TEXT_RVA};

    /// The largest item of a full heap goes down to a leaf and back up to the root.
    #[test]
    fn a_root_that_stays_costs_two_comparisons_for_each_level() {
        for levels in 1..10u32 {
            let heap: Vec<u32> = (1..1 << levels).rev().collect();
            let mut items = heap.clone();
            let mut compared = 0;
            sift_through(&mut items, 0, &mut |left, right| {
                compared += 1;
                left < right
            });
            assert_eq!((items, compared), (heap, 2 * (levels - 1)));
        }
    }

    /// The records of one identifier stay in the order of their addresses. The
    /// list is longer than those that an unstable sort leaves in order too.
    #[test]
    fn the_records_of_an_identifier_keep_their_order() {
        let candidates: Vec<_> = (0..60u32)
            .map(|at| (i64::from(at % 3), 1, Va(0x1000 + u64::from(at))))
            .collect();
        let records = records_from_candidates(candidates, &mut Budget::default()).unwrap();
        let expected: Vec<_> = (0..3)
            .flat_map(|id| (0..20).map(move |at| (id, Va(0x1000 + 3 * at + id as u64))))
            .collect();
        assert_eq!(records, expected);
    }

    #[test]
    fn cp1252_undefined_bytes_stay_controls() {
        for byte in [0x81, 0x8d, 0x8f, 0x90, 0x9d] {
            assert!(!literal_char_ok(cp1252(byte)));
        }
        assert_eq!(cp1252(0x96), '\u{2013}');
    }

    #[test]
    fn utf16_replaces_lone_surrogates_and_odd_bytes() {
        assert_eq!(decode_utf16_raw(b"A\0"), "A");
        assert_eq!(decode_utf16_raw(&[0x00, 0xd8]), "\u{fffd}");
        assert_eq!(decode_utf16_raw(&[0x00, 0xd8, 0x00, 0xdc]), "\u{10000}");
        assert_eq!(decode_utf16_raw(b"A\0\0"), "A\u{fffd}");
        assert_eq!(
            decode_utf16_raw(&[0x00, 0xd8, 0x01, 0xd8, 0x00, 0xdc]),
            "\u{fffd}\u{10400}"
        );
        assert_eq!(
            decode_utf16_raw(&[0x00, 0xd8, 0x41, 0x00, 0x00, 0x00]),
            "\u{fffd}A\u{0}"
        );
        assert_eq!(decode_utf16_raw(&[0x00, 0xd8, 0x41]), "\u{fffd}");
        assert_eq!(decode_utf16_raw(&[0x00, 0xdc, 0x41]), "\u{fffd}\u{fffd}");
        assert_eq!(decode_utf16_raw(&[0x41, 0x00, 0x00, 0xd8]), "A\u{fffd}");
        assert_eq!(decode_utf16_raw(&[0x00, 0xd8, 0x41, 0x00]), "\u{fffd}A");
        assert_eq!(
            decode_utf16_raw(&[0x00, 0xd8, 0x41, 0x42]),
            "\u{fffd}\u{4241}"
        );
        assert_eq!(
            decode_utf16_raw(&[0x00, 0xd8, 0x00, 0xdc, 0x41]),
            "\u{10000}\u{fffd}"
        );
        assert_eq!(decode_utf16_raw(&[0x41]), "\u{fffd}");
    }

    #[test]
    fn decode_reserves_the_utf8_output_size() {
        let ansi = [0x80u8; 10];
        let span = LiteralSpan {
            va: Va(0x400000),
            text: &ansi,
            wide: false,
        };
        let mut small = Budget::new(Limits {
            memory_bytes: 20,
            work: u64::MAX,
            ..Limits::default()
        });
        assert!(matches!(
            decode_literal(span, &mut small),
            Err(Error::Limit("memory"))
        ));
        let mut exact = Budget::new(Limits {
            memory_bytes: 30,
            work: u64::MAX,
            ..Limits::default()
        });
        assert_eq!(decode_literal(span, &mut exact).unwrap().len(), 30);

        let wide = [0x80u8, 0, 0x80, 0];
        let span = PcharSpan {
            va: Va(0x400000),
            text: &wide,
            wide: true,
        };
        let mut small = Budget::new(Limits {
            memory_bytes: 3,
            work: u64::MAX,
            ..Limits::default()
        });
        assert!(matches!(
            decode_pchar(span, &mut small),
            Err(Error::Limit("memory"))
        ));
        let mut exact = Budget::new(Limits {
            memory_bytes: 4,
            work: u64::MAX,
            ..Limits::default()
        });
        assert_eq!(decode_pchar(span, &mut exact).unwrap().len(), 4);
    }

    /// Only a short list is sorted by insertion, so the moves that nothing
    /// charges stay in proportion to the items.
    #[test]
    fn a_counted_sort_moves_few_items_for_each_one() {
        for count in [32u64, 33, 1_000] {
            let mut list: Vec<u64> = (0..count).rev().collect();
            MOVED.set(0);
            counted_sort(&mut list);
            assert!(list.is_sorted());
            assert_eq!(MOVED.get() > 0, count <= 32, "{count}");
            assert!(MOVED.get() <= 16 * count, "{count}: {}", MOVED.get());
        }
    }

    #[test]
    fn sorting_long_shared_prefixes_charges_the_comparison_width() {
        let mut items = vec!["x".repeat(1000), "x".repeat(1000)];
        let mut small = Budget::new(Limits {
            work: 10,
            ..Limits::default()
        });
        assert!(matches!(
            budgeted_sort(
                &mut items,
                &mut small,
                |a: &String, b: &String| line_cost(a, b),
                |a, b| a.cmp(b),
            ),
            Err(Error::Limit("work"))
        ));
        let mut enough = Budget::new(Limits {
            work: 10_000,
            ..Limits::default()
        });
        budgeted_sort(
            &mut items,
            &mut enough,
            |a: &String, b: &String| line_cost(a, b),
            |a, b| a.cmp(b),
        )
        .unwrap();
    }

    #[test]
    fn utf16_validation_checks_the_whole_literal() {
        assert!(utf16_acceptable(&[0x00, 0xd8, 0x41, 0x00]));
        assert!(utf16_acceptable(&[0x00, 0xd8, 0x01, 0xd8, 0x00, 0xdc]));
        assert!(!utf16_acceptable(&[
            0x00, 0xd8, 0x01, 0xd8, 0x00, 0xdc, 0x81, 0x00
        ]));
    }

    /// Reads the addresses of `text` at `places`, in that order and with the
    /// same runs, and gives what each one finds and what it pays.
    fn pchars(text: &[u8], places: &[u32]) -> Vec<(Option<(usize, bool)>, u64)> {
        let mut pe = Pe::new();
        pe.code(TEXT_RVA, text);
        let data = pe.build();
        let mut parse = Budget::default();
        let image = PeView::parse(&data, &mut parse).unwrap();
        let mut runs = Runs::default();
        places
            .iter()
            .map(|&at| {
                let mut budget = Budget::default();
                let va = image.rva_to_va(Rva(TEXT_RVA + at)).unwrap();
                let found = pchar_at(&image, va, &mut runs, &mut budget).unwrap();
                (
                    found.map(|text| (text.text.len(), text.wide)),
                    budget.used().work,
                )
            })
            .collect()
    }

    /// The other half of a wide character finds no text, and the next address
    /// still finds the text that was read before it.
    #[test]
    fn the_other_half_of_a_wide_character_leaves_the_text_that_was_read() {
        let text = [b"a\0".repeat(600), vec![0, 0, 1]].concat();
        let read = pchars(&text, &[8, 13, 16]);
        assert_eq!(
            [read[0].0, read[1].0, read[2].0],
            [Some((1_192, true)), None, Some((1_184, true))]
        );
        // The first eight bytes of each address are for the header of a literal.
        assert_eq!(read[0].1, 8 + 1_194);
        assert_eq!(read[2].1, 8 + 2);
    }

    #[test]
    fn an_address_inside_a_text_pays_for_the_look_at_it() {
        let text = [b" ".repeat(600), vec![0, 0, 1]].concat();
        let read = pchars(&text, &[8, 13]);
        assert_eq!(read[0].0, Some((592, false)));
        assert_eq!(read[1].0, Some((587, false)));
        // The look for a wide text finds none in the first two bytes, and a
        // space is the length of a name of 32.
        assert_eq!(read[1].1, 8 + 2 + 1 + 32);
    }

    #[test]
    fn a_wide_text_has_three_characters_at_least() {
        for (count, found) in [(2, None), (3, Some((6, true)))] {
            let text = [vec![1; 8], b"a\0".repeat(count), vec![0, 0, 1]].concat();
            assert_eq!(pchars(&text, &[8])[0].0, found, "{count}");
        }
    }

    /// Each unit of a long wide text is paid, also the two of a character
    /// outside the first plane.
    #[test]
    fn a_long_wide_text_pays_for_each_of_its_units() {
        for unit in ["a", "\u{1f600}"] {
            let text: Vec<u8> = unit
                .repeat(5_000)
                .encode_utf16()
                .flat_map(u16::to_le_bytes)
                .collect();
            let mut budget = Budget::default();
            let read = long_utf16_end(&text, &mut budget).unwrap();
            assert_eq!(read, (text.len(), false));
            let paid = budget.used().work;
            let size = text.len() as u64;
            assert!((size..size + 512).contains(&paid), "{unit} {paid}");
        }
    }

    #[test]
    fn safe_bytes_escapes_latin1_once() {
        assert_eq!(safe_bytes(b"caf\xe9"), "caf\\xe9");
    }

    #[test]
    fn repr_matches_python_escaping() {
        assert_eq!(
            py_repr("Pedido \u{2013} cancelado"),
            "'Pedido \u{2013} cancelado'"
        );
        assert_eq!(py_repr("\u{7}"), "'\\x07'");
        assert_eq!(py_repr("a\nb'c\\d"), "\"a\\nb'c\\\\d\"");
        assert_eq!(py_repr("\u{a0}"), "'\\xa0'");
        assert_eq!(py_repr("\u{2028}"), "'\\u2028'");
        assert_eq!(py_repr("I'm \"x\""), "'I\\'m \"x\"'");
        assert_eq!(py_repr("a\"b"), "'a\"b'");
        for c in ['\u{0000}', '\u{001f}', '\u{007f}', '\u{0080}', '\u{009f}'] {
            let text = c.to_string();
            assert_eq!(py_repr_len(&text), py_repr(&text).len());
        }
    }

    #[test]
    fn short_names_are_recognized_like_the_reference() {
        assert!(short_name_fullmatch(b"TForm"));
        assert!(short_name_fullmatch(b"a b,c$d`[e]"));
        assert!(!short_name_fullmatch(b"1Form"));
        assert!(!short_name_fullmatch(b"TForm;"));
    }

    /// The list of the export names by address pays one unit per name before
    /// it visits any, and then its sort.
    #[test]
    fn each_export_name_is_charged_before_the_list_is_built() {
        for count in [2u32, 16, 64] {
            let mut pe = Pe::new();
            pe.code(TEXT_RVA, &[0xc3]);
            for at in 0..count {
                pe.export(&format!("n{at:03}"), TEXT_RVA);
            }
            let data = pe.build();
            let mut parse = Budget::default();
            let image = PeView::parse(&data, &mut parse).unwrap();
            let exports = ExportTable::parse(&image, &mut parse).unwrap();
            let mut sorting = Budget::default();
            sorting.sort(count as usize).unwrap();
            let mut budget = Budget::default();
            let names = export_names_by_rva(&exports, &mut budget).unwrap();
            assert_eq!(names.len(), count as usize);
            assert_eq!(
                budget.used().work,
                u64::from(count) + sorting.used().work,
                "{count} names"
            );
            let mut short = Budget::new(Limits {
                work: u64::from(count) - 1,
                ..Limits::default()
            });
            assert!(export_names_by_rva(&exports, &mut short).is_err());
            assert_eq!(short.used().memory_bytes, 0);
        }
    }
}
