//! The text and the JSON of the answers.
//!
//! Both show the same facts under the same names. The words of the levels
//! ([`Level`]) are only in the line and in the key of the evidence. The text
//! has one line for each address and names at most [`SHOWN`] of its classes,
//! while the JSON has a row for each table.
//!
//! Nothing here keeps the text of an answer, which goes out a row at a time.
//! It is paid for before it is written, at one unit of work for each byte
//! ([`site_bytes`], [`list_bytes`]), as in `str` and `calls`. The price is
//! that of the longer of the two formats, so the format changes no answer.

use std::io::{self, Write};

use super::lists::{Lists, Row};
use super::trace::{Alternative, Form, Function, Trace};
use super::{Answer, Level};
use crate::case::{exhaustion_text, gap_text};
use crate::dataflow::Hypothesis;
use crate::images::ImageVa;
use crate::slots::Path;
use crate::strings::safe_bytes;
use crate::symbols::ImportTarget;
use crate::{Budget, ClassEntry, Error};

/// What follows the kind of a table whose end no known structure gives.
const NO_END: &str = ", end of the table unknown";
/// Classes that the text names for an address.
const SHOWN: usize = 3;
/// Bytes of an answer that its lists decide, but for its rows and the names of
/// the modules not given. They are numbers and words of this module.
const LISTED: u64 = 512;

/// Counts what is written to it and pays for it.
struct Meter<'b> {
    budget: &'b mut Budget,
    bytes: u64,
    refusal: Option<Error>,
}

impl Write for Meter<'_> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if let Err(error) = self.budget.work(bytes.len() as u64) {
            self.refusal = Some(error);
            return Err(io::ErrorKind::Other.into());
        }
        self.bytes += bytes.len() as u64;
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// The bytes that `write` gives, which are paid for once here. What is written
/// is paid for again for each copy, so a byte written costs more than
/// 1, and over 2 when a long list is written once.
fn measured<T>(
    budget: &mut Budget,
    write: impl FnOnce(&mut Meter<'_>) -> io::Result<T>,
) -> Result<u64, Error> {
    let mut meter = Meter {
        budget,
        bytes: 0,
        refusal: None,
    };
    match write(&mut meter) {
        Ok(_) => Ok(meter.bytes),
        Err(error) => Err(meter.refusal.unwrap_or(Error::Io(error))),
    }
}

/// What the site at `at` costs without the rows of its lists and the names of
/// the modules not given. `lists` has no list yet. The JSON has all the strings
/// of the text and longer names for them, and what the text says besides them
/// takes fewer than [`LISTED`] bytes.
pub(super) fn site_bytes(
    traced: &Trace,
    lists: &Lists<'_, '_>,
    at: usize,
    budget: &mut Budget,
) -> Result<u64, Error> {
    let bytes = measured(budget, |out| object(out, traced, lists, at))?;
    Ok(bytes + LISTED)
}

/// What the names of the modules not given cost in one answer.
pub(super) fn module_bytes(lists: &Lists<'_, '_>, budget: &mut Budget) -> Result<u64, Error> {
    measured(budget, |out| {
        array(out, &lists.missing, |out, name| quoted_name(out, name))
    })
}

/// What `rows`, a list, costs in one answer. A site with more than one list
/// joins the lines of an address in its text, which only makes it shorter.
///
/// It also pays for the order of the text. A row takes 45 bytes or more in the
/// JSON, and the two sorts of `n` rows by integers take `2 * log2(n)` steps
/// for each, fewer than that in any number of rows that fits in the memory.
pub(super) fn list_bytes(
    lists: &Lists<'_, '_>,
    rows: &[Row<'_, '_>],
    budget: &mut Budget,
) -> Result<u64, Error> {
    let short = measured(budget, |out| {
        addresses(out, &by_address(rows.iter(), lists), lists)
    })?;
    let long = measured(budget, |out| lines(out, rows, lists))?;
    Ok(short.max(long))
}

/// The memory that putting `rows` rows in the order of the text takes.
pub(super) fn sorting_memory(rows: usize) -> u64 {
    let row = size_of::<&Row<'_, '_>>() + size_of::<(ImageVa, usize)>();
    (rows as u64).saturating_mul(row as u64)
}

/// Writes the answers at `places` of `traced`, in that order.
pub(super) fn write<W: Write>(
    out: &mut W,
    traced: &Trace,
    lists: &Lists<'_, '_>,
    places: &[usize],
    json: bool,
) -> io::Result<()> {
    if !json {
        let mut cut = false;
        for &at in places {
            cut |= text(out, traced, lists, at)?;
        }
        if cut {
            writeln!(out, "Some classes were left out. --json lists all of them.")?;
        }
        return Ok(());
    }
    writeln!(out, "[")?;
    for (count, &at) in places.iter().enumerate() {
        object(out, traced, lists, at)?;
        writeln!(out, "{}", if count + 1 < places.len() { "," } else { "" })?;
    }
    writeln!(out, "]")
}

/// Every list of a call with its rows, the rows of all of them together.
fn rows<'t, 's, 'a>(
    lists: &'t Lists<'s, 'a>,
    answer: &'t Answer<'_>,
) -> impl Iterator<Item = &'t Row<'s, 'a>> + Clone {
    answer.lists.iter().flat_map(|list| lists.rows(list))
}

fn table(row: &Row<'_, '_>, lists: &Lists<'_, '_>) -> String {
    let mut kind = match row.target.path {
        Path::Vmt => "VMT".to_owned(),
        Path::Interface { .. } => "interface".to_owned(),
        Path::Virtual { of, slot, .. } => {
            let sign = if slot < 0 { '-' } else { '+' };
            let of = safe_bytes(&lists.class(of).name);
            format!("interface, VMT {sign}{:#x} of {of}", slot.unsigned_abs())
        }
        Path::Unadjusted { .. } => "interface, for another object".to_owned(),
        Path::Stub { .. } => "interface stub".to_owned(),
    };
    if !row.target.bounded {
        kind.push_str(NO_END);
    }
    kind
}

fn module(row: &Row<'_, '_>, lists: &Lists<'_, '_>) -> String {
    safe_bytes(lists.modules[row.vmt.image].unwrap_or(b"?"))
}

fn import(row: &Row<'_, '_>) -> Option<String> {
    row.import.map(|(module, target)| {
        let module = safe_bytes(module);
        match target {
            ImportTarget::Name { name, .. } => format!("{module}!{}", safe_bytes(name)),
            ImportTarget::Ordinal(ordinal) => format!("{module}!#{ordinal}"),
        }
    })
}

fn class<'s>(one: &Alternative, lists: &Lists<'s, '_>) -> Option<&'s ClassEntry> {
    one.class.map(|class| lists.class(class))
}

/// `rows` with those of one address of one image together, in the order that
/// they had among themselves. Images may have the same addresses.
fn by_address<'t, 's, 'a>(
    rows: impl Iterator<Item = &'t Row<'s, 'a>>,
    lists: &Lists<'_, '_>,
) -> Vec<&'t Row<'s, 'a>> {
    let mut rows: Vec<_> = rows.collect();
    rows.sort_by_key(|row| (row.target.code, lists.modules[row.vmt.image], row.vmt.image));
    rows
}

fn same_address(one: &&Row<'_, '_>, other: &&Row<'_, '_>) -> bool {
    (one.vmt.image, one.target.code) == (other.vmt.image, other.target.code)
}

/// How many classes `rows` have, with the first row of each of the first
/// [`SHOWN`], in their order.
fn classes<'t, 's, 'a>(rows: &[&'t Row<'s, 'a>]) -> (usize, Vec<&'t Row<'s, 'a>>) {
    let mut first: Vec<_> = rows
        .iter()
        .enumerate()
        .map(|(at, row)| (row.vmt, at))
        .collect();
    first.sort_unstable();
    first.dedup_by_key(|&mut (vmt, _)| vmt);
    let count = first.len();
    if count > SHOWN {
        first.select_nth_unstable_by_key(SHOWN, |&(_, at)| at);
        first.truncate(SHOWN);
    }
    first.sort_unstable_by_key(|&(_, at)| at);
    (count, first.into_iter().map(|(_, at)| rows[at]).collect())
}

/// `count` with its word in the singular or in the plural.
fn counted(count: usize, one: &str, more: &str) -> String {
    format!("{count} {}", if count == 1 { one } else { more })
}

fn list(names: impl Iterator<Item = impl AsRef<str>>) -> String {
    let mut text = String::new();
    for name in names {
        if !text.is_empty() {
            text.push_str(", ");
        }
        text.push_str(name.as_ref());
    }
    text
}

/// Writes one answer, and returns whether it left classes out.
fn text<W: Write>(
    out: &mut W,
    traced: &Trace,
    lists: &Lists<'_, '_>,
    at: usize,
) -> io::Result<bool> {
    let (site, one) = &traced.sites[at];
    let Some(facts) = &one.facts else {
        writeln!(out, "0x{:08x}: {}", site.0, traced.text(one.text))?;
        return Ok(false);
    };
    let answer = Answer::of(traced, lists, at, facts);
    writeln!(out, "0x{:08x} {}", site.0, traced.text(one.text))?;
    // What the level holds for comes before anything else on its line.
    write!(out, "    evidence: {}", answer.level.as_str())?;
    if let Some(Function { start, .. }) = facts.function {
        write!(out, " for executions that enter at 0x{:08x}", start.0)?;
        if !facts.reach.is_empty() {
            let reach = list(facts.reach.iter().map(Hypothesis::as_str));
            write!(out, " and pass calls that may not return ({reach})")?;
        }
    }
    let assumed = list(answer.assumed.names());
    if !assumed.is_empty() {
        write!(out, "; assumes {assumed}")?;
    }
    let missing = list(answer.lacks.names());
    if !missing.is_empty() {
        write!(out, "; missing {missing}")?;
    }
    if let Some(cause) = answer.stopped {
        write!(out, "; quota {}", exhaustion_text(cause))?;
    }
    writeln!(out)?;
    match facts.function {
        None => {}
        Some(Function { start, gap: None }) => writeln!(out, "    function 0x{:08x}", start.0)?,
        Some(Function {
            start,
            gap: Some(gap),
        }) => writeln!(
            out,
            "    reached from 0x{:08x}, not proven exclusive ({})",
            start.0,
            gap_text(gap)
        )?,
    }
    if lists.is_unpaid(at) {
        writeln!(out, "    the methods were not listed")?;
        return Ok(false);
    }
    for step in traced.steps(facts.steps) {
        writeln!(out, "    {step}")?;
    }
    for one in traced.alternatives(facts) {
        match one.form {
            Form::Object => writeln!(
                out,
                "    object: no static type, VMT slots and interface table slots alike"
            )?,
            Form::ClassReference => writeln!(
                out,
                "    class: handed over in eax, as in a call of a virtual class method"
            )?,
            Form::ClassTable => {
                let class = class(one, lists).map_or(&[][..], |class| &class.name);
                writeln!(out, "    class: {}, exactly", safe_bytes(class))?;
            }
            _ => writeln!(out, "    register: not loaded as the table of an object")?,
        }
        for step in traced.steps(one.steps) {
            writeln!(out, "      {step}")?;
        }
    }
    if answer.level == Level::Incomplete {
        writeln!(out, "    the methods were not listed")?;
        return Ok(false);
    }
    if !facts.form.reads_table() {
        writeln!(
            out,
            "    the register is not known to hold the table of a class or of an object, so the targets are unknown"
        )?;
        return Ok(false);
    }
    let rows = by_address(rows(lists, &answer), lists);
    write!(
        out,
        "    {} at offset {}: {}, {}",
        if answer.level.has_targets() {
            "targets"
        } else {
            "candidates"
        },
        hexadecimal(facts.offset),
        counted(rows.chunk_by(same_address).count(), "address", "addresses"),
        counted(classes(&rows).0, "class", "classes"),
    )?;
    if !answer.level.has_targets() {
        write!(out, ", and the call may reach any of them or none")?;
    }
    let open = answer.open();
    if !open.is_closed() {
        write!(
            out,
            "; more may exist ({}",
            list(open.iter().map(|cause| cause.as_str()))
        )?;
        not_given(out, lists)?;
        write!(out, ")")?;
    }
    let lacking = answer.lacking();
    if lacking > 0 {
        let tables = counted(lacking, "table has", "tables have");
        write!(out, "; {tables} no such slot")?;
    }
    writeln!(out)?;
    addresses(out, &rows, lists)
}

fn not_given<W: Write>(out: &mut W, lists: &Lists<'_, '_>) -> io::Result<()> {
    for (at, name) in lists.missing.iter().enumerate() {
        let before = if at == 0 { "; not given " } else { ", " };
        write!(out, "{before}{}", safe_bytes(name))?;
    }
    Ok(())
}

/// Writes one line for each address of `rows`, in their order, and returns
/// whether it left classes out.
fn addresses<W: Write>(
    out: &mut W,
    rows: &[&Row<'_, '_>],
    lists: &Lists<'_, '_>,
) -> io::Result<bool> {
    let mut cut = false;
    for rows in rows.chunk_by(same_address) {
        // The method is that of the address, so the same in every row.
        let row = rows[0];
        write!(
            out,
            "      0x{:08x} {}",
            row.target.code.0,
            module(row, lists)
        )?;
        if let Some(name) = row.name {
            write!(out, " {}", safe_bytes(name))?;
        }
        if let Some(import) = import(row) {
            write!(out, " -> {import}")?;
        }
        if row.is_abstract() {
            write!(out, " [abstract]")?;
        }
        let (count, shown) = classes(rows);
        let shown = shown.iter().map(|row| {
            // Two classes of one module may have the same name.
            let class = safe_bytes(row.class);
            format!("{class} at 0x{:08x} ({})", row.vmt.va.0, table(row, lists))
        });
        let classes = counted(count, "class", "classes");
        write!(out, ", {classes}: {}", list(shown))?;
        if count > SHOWN {
            cut = true;
            write!(out, " and {} more", count - SHOWN)?;
        }
        writeln!(out)?;
    }
    Ok(cut)
}

/// The function of a call, with why another one may have the call too.
fn function<W: Write>(out: &mut W, function: Option<Function>) -> io::Result<()> {
    let Some(Function { start, gap }) = function else {
        return write!(out, "null");
    };
    write!(
        out,
        "{{\"start\": \"0x{:08x}\", \"exclusive\": {}, \"reason\": ",
        start.0,
        gap.is_none()
    )?;
    match gap {
        None => write!(out, "null")?,
        Some(gap) => quoted(out, &gap_text(gap))?,
    }
    write!(out, "}}")
}

fn hexadecimal(offset: i32) -> String {
    let sign = if offset < 0 { "-" } else { "" };
    format!("{sign}0x{:x}", offset.unsigned_abs())
}

/// Writes `text`, which has only printable ASCII or comes from `safe_bytes`,
/// as a JSON string.
fn quoted<W: Write>(out: &mut W, text: &str) -> io::Result<()> {
    out.write_all(b"\"")?;
    let mut rest = text;
    while let Some(end) = rest.find(|c| !is_plain(c)) {
        out.write_all(&rest.as_bytes()[..end])?;
        let mut others = rest[end..].chars();
        if let Some(c) = others.next() {
            escaped(out, c)?;
        }
        rest = others.as_str();
    }
    out.write_all(rest.as_bytes())?;
    out.write_all(b"\"")
}

/// A name of the file, whose bytes are read as Latin-1, as the Python
/// reference reads them.
fn quoted_name<W: Write>(out: &mut W, name: &[u8]) -> io::Result<()> {
    out.write_all(b"\"")?;
    for run in name.chunk_by(|&one, &next| is_plain(one.into()) && is_plain(next.into())) {
        match *run {
            [byte] if !is_plain(byte.into()) => escaped(out, byte.into())?,
            _ => out.write_all(run)?,
        }
    }
    out.write_all(b"\"")
}

/// Whether a JSON string has `c` as it is.
fn is_plain(c: char) -> bool {
    matches!(c, ' '..='~') && !matches!(c, '"' | '\\')
}

fn escaped<W: Write>(out: &mut W, c: char) -> io::Result<()> {
    if matches!(c, '"' | '\\') {
        return write!(out, "\\{c}");
    }
    let mut units = [0; 2];
    for unit in c.encode_utf16(&mut units) {
        write!(out, "\\u{unit:04x}")?;
    }
    Ok(())
}

/// Writes an array of `items`, each by `write`.
fn array<W: Write, T>(
    out: &mut W,
    items: impl IntoIterator<Item = T>,
    mut write: impl FnMut(&mut W, T) -> io::Result<()>,
) -> io::Result<()> {
    write!(out, "[")?;
    for (at, item) in items.into_iter().enumerate() {
        if at > 0 {
            write!(out, ", ")?;
        }
        write(out, item)?;
    }
    write!(out, "]")
}

fn strings<'t, W: Write>(out: &mut W, items: impl Iterator<Item = &'t str>) -> io::Result<()> {
    array(out, items, |out, text| quoted(out, text))
}

/// Writes `rows` as an array, each in a line of its own.
fn lines<'t, 's: 't, 'a: 't, W: Write>(
    out: &mut W,
    rows: impl IntoIterator<Item = &'t Row<'s, 'a>>,
    lists: &Lists<'_, '_>,
) -> io::Result<()> {
    write!(out, "[")?;
    for (at, row) in rows.into_iter().enumerate() {
        write!(out, "{}\n   ", if at == 0 { "" } else { "," })?;
        line(out, row, lists)?;
    }
    write!(out, "]")
}

fn line<W: Write>(out: &mut W, row: &Row<'_, '_>, lists: &Lists<'_, '_>) -> io::Result<()> {
    write!(out, "[{}, ", row.target.code.0)?;
    quoted_name(out, lists.modules[row.vmt.image].unwrap_or(b"?"))?;
    write!(out, ", ")?;
    quoted_name(out, row.class)?;
    write!(out, ", ")?;
    quoted(out, &table(row, lists))?;
    write!(out, ", ")?;
    quoted_name(out, row.name.unwrap_or_default())?;
    write!(out, ", {}, {{", row.vmt.va.0)?;
    let import = import(row);
    if let Some(import) = &import {
        write!(out, "\"import\": ")?;
        quoted(out, import)?;
    }
    if row.is_abstract() {
        let before = if import.is_some() { ", " } else { "" };
        write!(out, "{before}\"abstract\": true")?;
    }
    write!(out, "}}]")
}

/// Writes the name of a key of an answer, before its value.
fn key<W: Write>(out: &mut W, name: &str) -> io::Result<()> {
    write!(out, ",\n  \"{name}\": ")
}

fn object<W: Write>(
    out: &mut W,
    traced: &Trace,
    lists: &Lists<'_, '_>,
    at: usize,
) -> io::Result<()> {
    let (site, one) = &traced.sites[at];
    let text = traced.text(one.text);
    write!(out, " {{\n  \"site\": \"0x{:08x}\"", site.0)?;
    let Some(facts) = &one.facts else {
        key(out, "error")?;
        quoted(out, text)?;
        return write!(out, "\n }}");
    };
    let answer = Answer::of(traced, lists, at, facts);
    key(out, "call")?;
    quoted(out, &format!("0x{:08x} {text}", site.0))?;
    key(out, "evidence")?;
    quoted(out, answer.level.as_str())?;
    key(out, "assumptions")?;
    strings(out, answer.assumed.names())?;
    key(out, "missing")?;
    strings(out, answer.lacks.names())?;
    key(out, "function")?;
    function(out, facts.function)?;
    key(out, "reach")?;
    strings(out, facts.reach.iter().map(Hypothesis::as_str))?;
    key(out, "form")?;
    quoted(out, facts.form.as_str())?;
    key(out, "offset")?;
    write!(out, "{}", facts.offset)?;
    key(out, "table")?;
    write!(out, "{}", facts.form.reads_table())?;
    let paid = !lists.is_unpaid(at);
    let alternatives = traced.alternatives(facts).iter().filter(|_| paid);
    // Those of a register that has one origin and no table are only steps.
    let apart = facts.form.reads_table() || facts.form == Form::Mixed;
    let shown = alternatives.clone().filter(|_| apart);
    key(out, "alternatives")?;
    array(out, shown.clone(), |out, one| {
        write!(out, "{{")?;
        typed(
            out,
            ["\"kind\": ", ", \"type\": ", ", \"exact\": "],
            class(one, lists),
        )?;
        write!(out, ", \"assumptions\": ")?;
        strings(out, one.origin.names())?;
        write!(out, ", \"steps\": ")?;
        strings(out, traced.steps(one.steps))?;
        write!(out, "}}")
    })?;
    let mut shown = shown;
    let keys = ["kind", "type", "exact"].map(|name| format!(",\n  \"{name}\": "));
    let [kind, class_name, exact] = keys.each_ref().map(String::as_str);
    match (shown.next(), shown.next()) {
        (Some(one), None) => typed(out, [kind, class_name, exact], class(one, lists))?,
        _ if facts.form == Form::ClassTable => {
            write!(out, "{kind}\"class\"{class_name}null{exact}false")?;
        }
        _ => typed(out, [kind, class_name, exact], None)?,
    }
    let steps = traced.steps(facts.steps).filter(|_| paid);
    let steps = steps.chain(alternatives.flat_map(|one| traced.steps(one.steps)));
    key(out, "steps")?;
    strings(out, steps)?;
    let targets = answer.level.has_targets();
    for (name, listed) in [("targets", targets), ("candidates", !targets)] {
        key(out, name)?;
        lines(out, rows(lists, &answer).filter(|_| listed), lists)?;
    }
    let open = answer.open();
    key(out, "open")?;
    strings(out, open.iter().map(|cause| cause.as_str()))?;
    key(out, "modules")?;
    let missing = lists.missing.iter().filter(|_| !open.is_closed());
    array(out, missing, |out, name| quoted_name(out, name))?;
    key(out, "without_slot")?;
    write!(out, "{}", answer.lacking())?;
    key(out, "quota")?;
    match answer.stopped {
        None => write!(out, "null")?,
        Some(cause) => quoted(out, &exhaustion_text(cause))?,
    }
    write!(out, "\n }}")
}

/// Writes the kind of what is known of a table, the name of its class and
/// whether that class is the exact one, each after its key.
fn typed<W: Write>(
    out: &mut W,
    [kind, name, exact]: [&str; 3],
    class: Option<&ClassEntry>,
) -> io::Result<()> {
    let Some(class) = class else {
        return write!(out, "{kind}null{name}null{exact}false");
    };
    write!(out, "{kind}\"class\"{name}")?;
    quoted_name(out, &class.name)?;
    write!(out, "{exact}true")
}
