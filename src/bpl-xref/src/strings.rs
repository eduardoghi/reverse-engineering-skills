use std::cmp::Reverse;

use memchr::{memchr, memmem};

use crate::resources::Resources;
use crate::symbols::{ExportTable, ExportTarget, Relocations, TableState};
use crate::{Budget, Error, PeView, Result, Rva, Va};

const RT_STRING: u32 = 6;
const MAX_LITERAL: u32 = 1 << 16;
const MAX_PCHAR: usize = 4096;

/// A Delphi literal with the reference-count header, kept as a file span so
/// the text is decoded only when the output line is built.
#[derive(Clone, Copy, Debug)]
struct LiteralSpan {
    offset: usize,
    len: usize,
    wide: bool,
}

/// A zero-terminated PChar or PWideChar literal, also kept as a file span.
#[derive(Clone, Copy, Debug)]
struct PcharSpan {
    offset: usize,
    len: usize,
    wide: bool,
}

/// A decoded string table entry. The sequence resolves a repeated language,
/// where the last table wins as it does in the reference.
#[derive(Clone, Debug)]
struct ResourceText {
    id: i64,
    language: Option<u32>,
    text: String,
    sequence: usize,
}

/// Builds the sorted lines of the `strings` command.
pub fn lines(
    image: &PeView<'_>,
    exports: &ExportTable<'_>,
    budget: &mut Budget,
) -> Result<Vec<String>> {
    let data = image.data();
    let resources = Resources::parse(image, budget)?;
    let resource_texts = resource_strings(image, &resources, budget)?;
    let samples = relocation_samples(image, data, &resource_texts, budget)?;
    let literals = literals(image, data, &samples.targets, budget)?;
    let pchars = if samples.present {
        pchar_literals(image, data, &samples.targets, &samples.handlers, budget)?
    } else {
        Vec::new()
    };
    let export_names = export_names_by_rva(exports, budget)?;
    let records = records_from_candidates(samples.candidates, budget)?;

    let mut lines = Vec::new();
    for literal in &literals {
        let text = decode_literal(data, *literal);
        let kind = if literal.wide { "unicode" } else { "ansi" };
        push_line(&mut lines, format!("{kind}\t{}", py_repr(&text)), budget)?;
    }
    for pchar in &pchars {
        let text = decode_pchar(data, *pchar);
        let kind = if pchar.wide { "pwidechar" } else { "pchar" };
        push_line(&mut lines, format!("{kind}\t{}", py_repr(&text)), budget)?;
    }
    for text in &resource_texts {
        let start = records.partition_point(|&(id, _)| id < text.id);
        let end = records.partition_point(|&(id, _)| id <= text.id);
        let mut labels: Vec<&[u8]> = Vec::new();
        for &(_, va) in &records[start..end] {
            if let Some(rva) = image.va_to_rva(va)
                && let Some(name) = export_name(&export_names, rva)
            {
                budget.push(&mut labels, name)?;
            }
        }
        budget.sort(labels.len())?;
        labels.sort_unstable();
        let label = if labels.is_empty() {
            "-".to_owned()
        } else {
            let mut joined = String::new();
            for (index, name) in labels.iter().enumerate() {
                if index != 0 {
                    joined.push(' ');
                }
                push_safe(&mut joined, name);
            }
            joined
        };
        let line = format!("resourcestring\t{label}\t{}", py_repr(&text.text));
        push_line(&mut lines, line, budget)?;
    }
    budget.sort(lines.len())?;
    lines.sort_unstable();
    Ok(lines)
}

fn push_line(lines: &mut Vec<String>, line: String, budget: &mut Budget) -> Result<()> {
    budget.reserve(line.len() as u64)?;
    budget.push(lines, line)
}

struct RelocSamples {
    present: bool,
    targets: Vec<Va>,
    handlers: Vec<Va>,
    candidates: Vec<(i64, u32, Va)>,
}

fn relocation_samples(
    image: &PeView<'_>,
    data: &[u8],
    texts: &[ResourceText],
    budget: &mut Budget,
) -> Result<RelocSamples> {
    let mut samples = RelocSamples {
        present: false,
        targets: Vec::new(),
        handlers: Vec::new(),
        candidates: Vec::new(),
    };
    let exists = |id: u32| {
        texts
            .binary_search_by_key(&i64::from(id), |text| text.id)
            .is_ok()
    };
    let state = Relocations::scan_highlow(image, budget, |budget, rva| {
        let va = Va(image.image_base().0 + u64::from(rva.0));
        let Some(value) = read_u32_va(image, data, va) else {
            return Ok(());
        };
        budget.push(&mut samples.targets, Va(u64::from(value)))?;
        if let Some(off) = file_offset(image, va)
            && off >= 2
            && data[off - 2..off] == [0x55, 0x68]
            && data.get(off + 4..off + 7) == Some(&[0x64, 0xff, 0x30])
        {
            budget.push(&mut samples.handlers, Va(u64::from(value)))?;
        }
        if let Some(ident) = read_u32_va(image, data, Va(va.0 + 4))
            && value != 0
            && exists(ident)
        {
            budget.push(&mut samples.candidates, (i64::from(ident), value, va))?;
        }
        Ok(())
    })?;
    samples.present = state != TableState::Absent;
    if !samples.present {
        for (start, len, va) in code_ranges(image, data) {
            for found in memmem::find_iter(&data[start..start + len], &[0xff; 4]) {
                let target =
                    va.0.checked_add(found as u64)
                        .and_then(|v| v.checked_add(8))
                        .ok_or(Error::Overflow("literal reference"))?;
                budget.push(&mut samples.targets, Va(target))?;
            }
        }
        let mut previous: Option<(Va, u32)> = None;
        for section in image.sections() {
            let start = section.file_offset.0 as usize;
            if start >= data.len() {
                continue;
            }
            let len = (section.raw_size as usize).min(data.len() - start);
            let len = len & !3;
            let va0 = image.image_base().0 + u64::from(section.rva.0);
            for offset in (0..len).step_by(4) {
                let raw = &data[start + offset..start + offset + 4];
                let value = u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]);
                let va = Va(va0 + offset as u64);
                if let Some((previous_va, module)) = previous
                    && previous_va.0 + 4 == va.0
                    && module != 0
                    && exists(value)
                {
                    budget.push(
                        &mut samples.candidates,
                        (i64::from(value), module, previous_va),
                    )?;
                }
                previous = Some((va, value));
            }
        }
    }
    budget.sort(samples.targets.len())?;
    samples.targets.sort_unstable();
    samples.targets.dedup();
    budget.sort(samples.handlers.len())?;
    samples.handlers.sort_unstable();
    samples.handlers.dedup();
    Ok(samples)
}

fn literals(
    image: &PeView<'_>,
    data: &[u8],
    targets: &[Va],
    budget: &mut Budget,
) -> Result<Vec<LiteralSpan>> {
    let mut result = Vec::new();
    for &va in targets {
        if let Some(span) = literal_at(image, data, va, budget)? {
            budget.push(&mut result, span)?;
        }
    }
    Ok(result)
}

fn pchar_literals(
    image: &PeView<'_>,
    data: &[u8],
    targets: &[Va],
    handlers: &[Va],
    budget: &mut Budget,
) -> Result<Vec<PcharSpan>> {
    let mut result = Vec::new();
    for &va in targets {
        if handlers.binary_search(&va).is_ok() {
            continue;
        }
        if !section_contains_va(image, va) {
            continue;
        }
        if let Some(span) = pchar_at(image, data, va, budget)? {
            budget.push(&mut result, span)?;
        }
    }
    Ok(result)
}

fn code_ranges<'a>(image: &PeView<'a>, data: &'a [u8]) -> Vec<(usize, usize, Va)> {
    let mut ranges = Vec::new();
    for section in image.sections() {
        if !section.executable {
            continue;
        }
        let declared = if section.virtual_size == 0 {
            section.raw_size
        } else {
            section.raw_size.min(section.virtual_size)
        };
        let start = section.file_offset.0 as usize;
        if start >= data.len() {
            continue;
        }
        let len = (declared as usize).min(data.len() - start);
        if len != 0 {
            ranges.push((
                start,
                len,
                Va(image.image_base().0 + u64::from(section.rva.0)),
            ));
        }
    }
    ranges
}

/// Match the reference reader when converting an address to a file offset. A
/// section covers max(VirtualSize, SizeOfRawData), but only the bytes backed by
/// the file are readable. Header bytes follow when no section matches.
fn file_offset(image: &PeView<'_>, va: Va) -> Option<usize> {
    let rva = image.va_to_rva(va)?;
    for section in image.sections() {
        let size = section.virtual_size.max(section.raw_size);
        if rva.0 >= section.rva.0 && rva.0 - section.rva.0 < size {
            let delta = rva.0 - section.rva.0;
            if delta >= section.available_raw_bytes() {
                return None;
            }
            return usize::try_from(section.file_offset.0 + u64::from(delta)).ok();
        }
    }
    (rva.0 < image.headers_size()).then_some(rva.0 as usize)
}

fn section_contains_va(image: &PeView<'_>, va: Va) -> bool {
    let Some(rva) = image.va_to_rva(va) else {
        return false;
    };
    image.sections().iter().any(|section| {
        let size = section.virtual_size.max(section.raw_size);
        rva.0 >= section.rva.0 && rva.0 - section.rva.0 < size
    })
}

fn read_u32_va(image: &PeView<'_>, data: &[u8], va: Va) -> Option<u32> {
    let off = file_offset(image, va)?;
    let end = off.checked_add(4)?;
    let raw = data.get(off..end)?;
    Some(u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]))
}

fn literal_at(
    image: &PeView<'_>,
    data: &[u8],
    va: Va,
    budget: &mut Budget,
) -> Result<Option<LiteralSpan>> {
    budget.work(8)?;
    let Some(off) = file_offset(image, va) else {
        return Ok(None);
    };
    if off < 8 || data[off - 8..off - 4] != [0xff; 4] {
        return Ok(None);
    }
    let raw = &data[off - 4..off];
    let n = u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]);
    if n == 0 || n > MAX_LITERAL {
        return Ok(None);
    }
    let n = n as usize;
    let wide_end = off
        .checked_add(n.checked_mul(2).ok_or(Error::Overflow("literal length"))?)
        .ok_or(Error::Overflow("literal length"))?;
    if off >= 10
        && data[off - 10..off - 8] == [0x02, 0x00]
        && data.get(wide_end..wide_end + 2) == Some(&[0, 0])
    {
        let text = &data[off..wide_end];
        budget.work(text.len() as u64)?;
        if utf16_acceptable(text) {
            return Ok(Some(LiteralSpan {
                offset: off,
                len: text.len(),
                wide: true,
            }));
        }
        return Ok(None);
    }
    let end = off
        .checked_add(n)
        .ok_or(Error::Overflow("literal length"))?;
    if data.get(end) != Some(&0) {
        return Ok(None);
    }
    let text = &data[off..end];
    budget.work(text.len() as u64)?;
    if text.iter().all(|&byte| literal_char_ok(cp1252(byte))) {
        Ok(Some(LiteralSpan {
            offset: off,
            len: text.len(),
            wide: false,
        }))
    } else {
        Ok(None)
    }
}

fn pchar_at(
    image: &PeView<'_>,
    data: &[u8],
    va: Va,
    budget: &mut Budget,
) -> Result<Option<PcharSpan>> {
    let Some(off) = file_offset(image, va) else {
        return Ok(None);
    };
    if literal_at(image, data, va, budget)?.is_some() {
        return Ok(None);
    }

    let mut end = off;
    let limit = 2 * MAX_PCHAR;
    let mut wide = true;
    loop {
        if end + 1 >= data.len() {
            wide = false;
            break;
        }
        let low = data[end];
        let high = data[end + 1];
        if low == 0 && high == 0 {
            break;
        }
        if end - off >= limit {
            wide = false;
            break;
        }
        budget.work(2)?;
        // Any nonzero high byte or non-printable low byte is already fatal to
        // the wide candidate, so stop instead of scanning to the terminator.
        if high != 0 || !wide_char_ok(latin1(low)) {
            wide = false;
            break;
        }
        end += 2;
    }
    if wide && end + 1 < data.len() && data[end] == 0 && data[end + 1] == 0 && end - off >= 6 {
        return Ok(Some(PcharSpan {
            offset: off,
            len: end - off,
            wide: true,
        }));
    }

    let hay = &data[off..data.len().min(off + MAX_PCHAR)];
    let Some(relative) = memchr(0, hay) else {
        return Ok(None);
    };
    budget.work(relative as u64 + 1)?;
    let end = off + relative;
    let raw = &data[off..end];
    if raw.len() < 4
        || !(0x20..0x7f).contains(&raw[0])
        || (usize::from(raw[0]) < raw.len()
            && short_name_fullmatch(&raw[1..1 + usize::from(raw[0])]))
    {
        return Ok(None);
    }
    let value = u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]);
    let low = image.image_base().0;
    let high = low + u64::from(image.declared_image_size());
    if (low..high).contains(&u64::from(value)) {
        return Ok(None);
    }
    if !raw
        .iter()
        .all(|&byte| (0x20..0x7f).contains(&byte) || matches!(byte, b'\t' | b'\r' | b'\n'))
    {
        return Ok(None);
    }
    Ok(Some(PcharSpan {
        offset: off,
        len: raw.len(),
        wide: false,
    }))
}

fn utf16_acceptable(bytes: &[u8]) -> bool {
    let (units, _) = bytes.as_chunks::<2>();
    let mut index = 0;
    while index < units.len() {
        let unit = units[index];
        index += 1;
        let first = u16::from_le_bytes(unit);
        let code = if (0xd800..=0xdbff).contains(&first) {
            let Some(low) = units.get(index) else {
                return literal_char_ok('\u{fffd}');
            };
            index += 1;
            let second = u16::from_le_bytes(*low);
            if (0xdc00..=0xdfff).contains(&second) {
                0x10000 + ((u32::from(first) - 0xd800) << 10) + (u32::from(second) - 0xdc00)
            } else {
                return literal_char_ok('\u{fffd}')
                    && literal_char_ok(char::from_u32(u32::from(second)).unwrap_or('\u{fffd}'));
            }
        } else if (0xdc00..=0xdfff).contains(&first) {
            0xfffd
        } else {
            u32::from(first)
        };
        if !literal_char_ok(char::from_u32(code).unwrap_or('\u{fffd}')) {
            return false;
        }
    }
    true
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

fn resource_strings(
    image: &PeView<'_>,
    resources: &Resources,
    budget: &mut Budget,
) -> Result<Vec<ResourceText>> {
    let mut texts = Vec::new();
    let mut sequence = 0usize;
    for entry in resources.entries() {
        if entry.type_id != RT_STRING {
            continue;
        }
        let Some(name_id) = entry.name_id else {
            continue;
        };
        let Some(body) = resources.data(image, entry, budget)? else {
            continue;
        };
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
    texts.sort_by_key(|text| (text.id, text.language, Reverse(text.sequence)));
    texts.dedup_by(|a, b| a.id == b.id && a.language == b.language);
    texts.sort_by_key(|text| (text.id, text.language));
    Ok(texts)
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
    records.sort_unstable_by_key(|&(id, _)| id);
    Ok(records)
}

fn common_module(candidates: &[(i64, u32, Va)], budget: &mut Budget) -> Result<Option<u32>> {
    let mut modules = Vec::new();
    for (index, &(_, module, _)) in candidates.iter().enumerate() {
        budget.push(&mut modules, (module, index))?;
    }
    budget.sort(modules.len())?;
    modules.sort_unstable();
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

fn export_names_by_rva<'a>(
    exports: &ExportTable<'a>,
    budget: &mut Budget,
) -> Result<Vec<(Rva, &'a [u8])>> {
    let mut names = Vec::new();
    for entry in exports.names() {
        if let Some(ExportTarget::Address(rva)) = exports.by_ordinal(entry.ordinal) {
            budget.push(&mut names, (rva, entry.name))?;
        }
    }
    budget.sort(names.len())?;
    names.sort_by_key(|&(rva, _)| rva);
    Ok(names)
}

fn export_name<'a>(names: &[(Rva, &'a [u8])], rva: Rva) -> Option<&'a [u8]> {
    let index = names.partition_point(|&(key, _)| key < rva);
    names
        .get(index)
        .filter(|&&(key, _)| key == rva)
        .map(|&(_, name)| name)
}

fn decode_literal(data: &[u8], span: LiteralSpan) -> String {
    let raw = &data[span.offset..span.offset + span.len];
    if span.wide {
        decode_utf16_raw(raw)
    } else {
        raw.iter().map(|&byte| cp1252(byte)).collect()
    }
}

fn decode_pchar(data: &[u8], span: PcharSpan) -> String {
    let raw = &data[span.offset..span.offset + span.len];
    if span.wide {
        raw.iter().step_by(2).map(|&byte| latin1(byte)).collect()
    } else {
        raw.iter().map(|&byte| latin1(byte)).collect()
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

fn decode_utf16_raw(bytes: &[u8]) -> String {
    let (units, remainder) = bytes.as_chunks::<2>();
    let mut text = String::with_capacity(bytes.len());
    let mut index = 0;
    while index < units.len() {
        let unit = units[index];
        index += 1;
        let first = u16::from_le_bytes(unit);
        if (0xd800..=0xdbff).contains(&first) {
            if let Some(low) = units.get(index) {
                index += 1;
                let second = u16::from_le_bytes(*low);
                if (0xdc00..=0xdfff).contains(&second) {
                    let code = 0x10000
                        + ((u32::from(first) - 0xd800) << 10)
                        + (u32::from(second) - 0xdc00);
                    text.push(char::from_u32(code).unwrap_or('\u{fffd}'));
                } else {
                    text.push('\u{fffd}');
                    text.push(char::from_u32(u32::from(second)).unwrap_or('\u{fffd}'));
                }
            } else {
                text.push('\u{fffd}');
            }
        } else if (0xdc00..=0xdfff).contains(&first) {
            text.push('\u{fffd}');
        } else {
            text.push(char::from_u32(u32::from(first)).unwrap_or('\u{fffd}'));
        }
    }
    if !remainder.is_empty() {
        text.push('\u{fffd}');
    }
    text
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

/// Python's `str.isprintable` for the character categories that matter to the
/// Delphi corpus. Printable means neither a control, separator, format,
/// surrogate, private use nor a noncharacter. Unassigned code points are kept
/// printable because Rust has no Unicode category table here.
fn is_printable(c: char) -> bool {
    if c == ' ' {
        return true;
    }
    if c.is_control() {
        return false;
    }
    let code = u32::from(c);
    if code < 0x80 {
        return true;
    }
    !matches!(
        code,
        0x00a0
            | 0x00ad
            | 0x1680
            | 0x180e
            | 0x2028
            | 0x2029
            | 0x202f
            | 0x205f
            | 0x3000
            | 0x0600..=0x0605
            | 0x061c
            | 0x06dd
            | 0x070f
            | 0x0890..=0x0891
            | 0x08e2
            | 0x2000..=0x200f
            | 0x202a..=0x202e
            | 0x2060..=0x2064
            | 0x2066..=0x206f
            | 0xfdd0..=0xfdef
            | 0xfeff
            | 0xfff9..=0xfffb
            | 0xe000..=0xf8ff
            | 0xf0000..=0xffffd
            | 0x100000..=0x10fffd
            | 0x110bd
            | 0x110cd
            | 0x13430..=0x1343f
            | 0x1bca0..=0x1bca3
            | 0x1d173..=0x1d17a
            | 0xe0001
            | 0xe0020..=0xe007f
    ) && !(code & 0xffff == 0xfffe || code & 0xffff == 0xffff)
}

/// Format a `str` the way Python's repr does. Printable text stays literal and
/// everything else uses the same `\x`, `\u` and `\U` escapes.
fn py_repr(text: &str) -> String {
    let quote = if text.contains('\'') && !text.contains('"') {
        '"'
    } else {
        '\''
    };
    let mut out = String::with_capacity(text.len() + 2);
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
            c if u32::from(c) <= 0xff => out.push_str(&format!("\\x{:02x}", u32::from(c))),
            c if u32::from(c) <= 0xffff => out.push_str(&format!("\\u{:04x}", u32::from(c))),
            c => out.push_str(&format!("\\U{:08x}", u32::from(c))),
        }
    }
    out.push(quote);
    out
}

fn push_safe(out: &mut String, name: &[u8]) {
    for &byte in name {
        if (0x20..=0x7e).contains(&byte) {
            out.push(char::from(byte));
        } else {
            out.push_str(&format!("\\x{byte:02x}"));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
    }

    #[test]
    fn short_names_are_recognized_like_the_reference() {
        assert!(short_name_fullmatch(b"TForm"));
        assert!(short_name_fullmatch(b"a b,c$d`[e]"));
        assert!(!short_name_fullmatch(b"1Form"));
        assert!(!short_name_fullmatch(b"TForm;"));
    }
}
