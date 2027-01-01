//! The text and the JSON of the answers.
//!
//! Both show the same facts under the same names. The words of the levels
//! ([`Level`]) are only in the line and in the key of the evidence. The text
//! has one line for each address and names at most [`SHOWN`] of its classes,
//! while the JSON has a row for each table.
//!
//! Nothing here keeps the text of an answer, which goes out a row at a time.
//! It is paid for before it is written, at one unit of work for each byte
//! ([`site_bytes`], [`list_price`]), as in `str` and `calls`, and the text at
//! one more for each comparison that puts it in order. The price is that of the
//! costlier of the two formats, so the format changes no answer.

use std::io::{self, Write};

use super::denied::{self, Denials};
use super::lists::{List, Lists, Row, Tables};
use super::trace::{Alternative, Form, Function, Trace, Typing};
use super::{Answer, Assumptions, Lacks, Level, Place, Solved, entered};
use crate::case::{exhaustion_text, gap_text};
use crate::classes::{ClassId, OpenCause};
use crate::dataflow::Hypothesis;
use crate::denial::Denial;
use crate::images::ImageVa;
use crate::slots::Path;
use crate::sorting::sort_held_by_key;
use crate::strings::safe_bytes;
use crate::symbols::ImportTarget;
use crate::{Budget, Error};

/// What follows the kind of a table whose end no known structure gives.
const NO_END: &str = ", end of the table unknown";
/// Classes that the text names for an address.
const SHOWN: usize = 3;
/// Bytes of an answer that its lists decide, but for its rows and the names of
/// the modules not given, and the line that says that a quota left something
/// unread. They are numbers and words of this module.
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
    let facts = traced.sites[at].1.facts.iter();
    let alternatives = facts.flat_map(|facts| traced.alternatives(facts));
    let tables = alternatives.filter_map(|one| one.tables);
    // Each line of `outside` looks for a module, here and in each copy.
    let modules = tables.clone().filter_map(|one| lists.outside(one));
    let searches = modules.map(|class| lists.search_work(class.module)).sum();
    budget.work(searches)?;
    let bytes = measured(budget, |out| {
        let place = Place {
            traced,
            lists,
            at,
            told: None,
            unread: None,
            entry: None,
            accepted: Assumptions::ALL,
            denials: Denials::default(),
            lacks: Lacks::default(),
        };
        object(out, &place)?;
        outside(out, lists, tables)
    })?;
    // [`Answer::of`] orders the lists, at most 17 of them, by insertion.
    let facts = traced.sites[at].1.facts.iter();
    let known: usize = facts.map(|facts| traced.alternatives(facts).len()).sum();
    Ok(bytes + searches + LISTED + (known * (known + 1) / 2) as u64)
}

/// What `step` costs in one answer, with what comes around it.
pub(super) fn step_bytes(step: &str, budget: &mut Budget) -> Result<u64, Error> {
    Ok(measured(budget, |out| quoted(out, step))? + 8)
}

/// What the names of the modules not given cost in one answer.
pub(super) fn module_bytes(lists: &Lists<'_, '_>, budget: &mut Budget) -> Result<u64, Error> {
    measured(budget, |out| {
        array(out, &lists.missing, |out, name| quoted_name(out, name))
    })
}

/// What `list` costs in one answer, and the classes of its rows. The lists of
/// the answer have at most `most` rows. A site with more than one list joins
/// the lines of an address in its text, which only makes them shorter.
pub(super) fn list_price(
    lists: &Lists<'_, '_>,
    list: &List,
    most: usize,
    budget: &mut Budget,
) -> Result<(u64, usize), Error> {
    let rows = lists.rows(list);
    // Measuring the text puts the list in order once more.
    budget.work(order_work(rows.len(), rows.len()))?;
    let mut compared = 0;
    let ordered = by_address(rows.iter(), lists, &mut compared);
    let short = measured(budget, |out| {
        if list.tables.is_known() {
            without_slot(out, lists, list)?;
            implementers(out, lists, list)?;
        }
        addresses(out, &ordered, lists, &mut compared)
    })?;
    let count = classes(&ordered, &mut 0).len();
    let long = measured(budget, |out| lines(out, rows, lists))?;
    // The text of a site with this list alone does the same again, but for the
    // count, and compares each row with the next one after each sort.
    let order = if most > rows.len() {
        order_work(rows.len(), most)
    } else {
        compared + 3 * rows.len() as u64
    };
    Ok(((short + order).max(long), count))
}

/// The part of `rows` rows in what the text compares to order the `most` of a
/// site. It sorts them by address, then by class to count the classes, and
/// those of each address by class and by place, and compares each one with the
/// next one after each sort. The parts of a site add up to at least the sorts
/// of all its rows, since each one counts the levels of `most` and one more.
pub(super) fn order_work(rows: usize, most: usize) -> u64 {
    let levels = u64::from(most.max(1).ilog2()) + 1;
    (rows as u64).saturating_mul(4 * (levels + 2))
}

/// The memory that putting `rows` rows in the order of the text takes, with
/// what the sort of the places needs.
pub(super) fn sorting_memory(rows: usize) -> u64 {
    let place = size_of::<(ClassId, usize)>();
    let row = size_of::<&Row<'_, '_>>() + place;
    (rows as u64)
        .saturating_mul(row as u64)
        .saturating_add((rows / 2 * place) as u64)
}

/// Writes the answers at `places` of `solved`, in that order.
pub(super) fn write<W: Write>(
    out: &mut W,
    solved: &Solved<'_, '_>,
    places: &[usize],
    json: bool,
) -> io::Result<()> {
    if !json {
        let mut cut = false;
        for &at in places {
            cut |= text(out, &solved.place(at))?;
        }
        if cut {
            writeln!(out, "Some classes were left out. --json lists all of them.")?;
        }
        return Ok(());
    }
    writeln!(out, "[")?;
    for (count, &at) in places.iter().enumerate() {
        object(out, &solved.place(at))?;
        writeln!(out, "{}", if count + 1 < places.len() { "," } else { "" })?;
    }
    writeln!(out, "]")
}

/// The rows of all the lists of a call, each one once.
fn rows<'t, 's, 'a>(
    lists: &'t Lists<'s, 'a>,
    answer: &'t Answer<'_>,
) -> impl Iterator<Item = &'t Row<'s, 'a>> + Clone {
    let each = answer.lists.iter().enumerate();
    each.flat_map(move |(at, list)| {
        let before = &answer.lists[..at];
        let rows = lists.rows(list).iter();
        rows.filter(move |row| !before.iter().any(|list| lists.repeats(list, row)))
    })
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
    safe_bytes(lists.module(row.vmt.image).unwrap_or(b"?"))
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

/// The class or the interface whose table a way gives.
struct Known<'t> {
    kind: &'static str,
    name: &'t [u8],
    /// Its module, `None` when its image has no name.
    module: Option<&'t [u8]>,
    /// Whether the table is of no class below it.
    exact: bool,
    /// Whether an image has it.
    given: bool,
}

fn known<'t, 'a: 't>(one: &Alternative, lists: &Lists<'t, 'a>) -> Option<Known<'t>> {
    let of = |class, exact| Known {
        kind: "class",
        name: &lists.class(class).name,
        module: lists.module(lists.table(class).image),
        exact,
        given: true,
    };
    let import = |class, exact| {
        let class = lists.import(class)?;
        Some(Known {
            kind: "class",
            name: last_name(class.symbol),
            module: Some(class.module),
            exact,
            given: false,
        })
    };
    match one.tables? {
        Tables::Any | Tables::AnyVmt => None,
        Tables::Vmt(class) => Some(of(class, true)),
        Tables::Below(class) => Some(of(class, false)),
        Tables::BelowImport(class) => import(class, false),
        Tables::Import(class) => import(class, true),
        Tables::Interface(kind) => {
            let (name, image) = lists.interface(kind)?;
            Some(Known {
                kind: "interface",
                name,
                module: lists.module(image),
                exact: false,
                given: true,
            })
        }
    }
}

/// The name of the class of `symbol`, which has `@` around each part.
pub(super) fn last_name(symbol: &[u8]) -> &[u8] {
    let parts = symbol.strip_suffix(b"@").unwrap_or(symbol);
    parts.rsplit(|&byte| byte == b'@').next().unwrap_or(parts)
}

/// The words for the table of `known`, after `maybe` when it is not proven.
fn described(known: &Known<'_>, typing: Typing) -> String {
    let mut text = safe_bytes(known.name);
    if typing == Typing::Maybe {
        text.insert_str(0, "maybe ");
    }
    if let Some(module) = known.module.filter(|_| !known.given) {
        text.push_str(&format!(" of {}", safe_bytes(module)));
    }
    text.push_str(match (known.exact, known.kind) {
        (true, _) => ", exactly",
        (false, "interface") => ", an interface, or one below it",
        (false, _) => " or a class below it",
    });
    text
}

/// `rows` with those of one address of one image together, in the order that
/// they had among themselves. Images may have the same addresses.
fn by_address<'t, 's, 'a>(
    rows: impl Iterator<Item = &'t Row<'s, 'a>>,
    lists: &Lists<'_, '_>,
    compared: &mut u64,
) -> Vec<&'t Row<'s, 'a>> {
    let mut rows: Vec<_> = rows.collect();
    *compared += sort_held_by_key(&mut rows, |row| {
        let image = row.vmt.image;
        (row.target.code, lists.rank(image), image)
    });
    rows
}

fn same_address(one: &&Row<'_, '_>, other: &&Row<'_, '_>) -> bool {
    (one.vmt.image, one.target.code) == (other.vmt.image, other.target.code)
}

/// The classes of `rows`, each one once, with the place of its first row.
fn classes(rows: &[&Row<'_, '_>], compared: &mut u64) -> Vec<(ClassId, usize)> {
    let mut first: Vec<(ClassId, usize)> = rows
        .iter()
        .enumerate()
        .map(|(at, row)| (row.target.class, at))
        .collect();
    *compared += sort_held_by_key(&mut first, |&(class, _)| class);
    first.dedup_by_key(|&mut (class, _)| class);
    first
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

/// Where `denial` is, with the name of its module when that is not the one of the call.
fn address(denial: &Denial, lists: &Lists<'_, '_>) -> String {
    let ImageVa { image, va } = denial.at;
    match lists.module(image).filter(|_| image != 0) {
        None => format!("0x{:08x}", va.0),
        Some(module) => format!("0x{:08x} of {}", va.0, safe_bytes(module)),
    }
}

/// The steps that tell what the code shows against an answer, and that some of it is not shown.
fn denied_steps(denials: Denials<'_>, lists: &Lists<'_, '_>) -> impl Iterator<Item = String> {
    let steps = denials.shown();
    let limit = denials.limit();
    let steps = steps.map(move |denial| denied::step(denial, &address(denial, lists), limit));
    let [certain, others] = denials.left_out();
    let more = (certain + others > 0)
        .then(|| format!("{certain} more contradictions and {others} more possible ones"));
    steps.chain(more)
}

/// Writes one answer, and returns whether it left classes out.
pub(super) fn text<W: Write>(out: &mut W, place: &Place<'_, '_, '_>) -> io::Result<bool> {
    let &Place {
        traced,
        lists,
        at,
        told,
        unread,
        denials,
        ..
    } = place;
    let (site, one) = &traced.sites[at];
    let Ok(facts) = &one.facts else {
        writeln!(out, "0x{:08x}: {}", site.0, traced.text(one.text))?;
        return Ok(false);
    };
    let answer = Answer::of(place, facts);
    writeln!(out, "0x{:08x} {}", site.0, traced.text(one.text))?;
    // What the level holds for comes before anything else on its line.
    write!(out, "    evidence: {}", answer.level.as_str())?;
    if let Some(Function { start, .. }) = facts.function {
        write!(out, " read from 0x{:08x}", start.0)?;
        if !facts.reach.is_empty() {
            let reach = list(facts.reach.iter().map(Hypothesis::as_str));
            write!(out, ", past calls that may not return ({reach})")?;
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
    for denial in denials.certain() {
        let names: Vec<_> = denied::assumptions(denial).names().collect();
        let at = address(denial, lists);
        match &names[..] {
            [name] => write!(out, "; contradicted {name} at {at}")?,
            [one, other] => write!(out, "; {one} and {other} cannot both hold at {at}")?,
            _ => {
                let names = names.join(", ");
                write!(out, "; {names} cannot all hold at {at}")?;
            }
        }
    }
    let unentered = entered::unread(place.entry);
    if let Some(cause) = answer.stopped.or(unread).or(unentered) {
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
    if unread.is_some() {
        writeln!(out, "    what could narrow the class was not all read")?;
    }
    if unentered.is_some() {
        writeln!(
            out,
            "    what enters the function past its start was not all looked for"
        )?;
    }
    if lists.is_unpaid(at) {
        writeln!(out, "    the methods were not listed")?;
        return Ok(false);
    }
    let entered = entered::step(place.entry);
    for step in traced
        .steps(facts.steps)
        .chain(told)
        .chain(entered.as_deref())
    {
        writeln!(out, "    {step}")?;
    }
    for step in denied_steps(denials, lists) {
        writeln!(out, "    {step}")?;
    }
    let mut alternatives = traced.alternatives(facts).iter().peekable();
    while let Some(one) = alternatives.next() {
        let known = known(one, lists);
        let known = known.map(|known| described(&known, facts.typing));
        match (one.form, known) {
            (Form::Object, Some(known)) => writeln!(out, "    object: {known}")?,
            (Form::ClassReference | Form::ClassTable, Some(known)) => {
                writeln!(out, "    class: {known}")?;
            }
            (Form::Object | Form::ClassReference, None) if facts.typing != Typing::Unknown => {
                writeln!(out, "    nil, so no call comes from here")?;
            }
            (Form::Object, None) => writeln!(
                out,
                "    object: no static type, VMT slots and interface table slots alike"
            )?,
            (Form::ClassReference, None) => writeln!(
                out,
                "    class: handed over in eax, as in a call of a virtual class method"
            )?,
            _ => writeln!(out, "    register: not loaded as the table of an object")?,
        }
        // What one instruction gives can be of more than one class.
        if alternatives
            .peek()
            .is_some_and(|next| next.steps == one.steps)
        {
            continue;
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
    // What the order takes is paid for by now.
    let mut compared = 0;
    let rows = by_address(rows(lists, &answer), lists, &mut compared);
    let count = match &answer.lists[..] {
        [list] => list.classes,
        _ => classes(&rows, &mut compared).len(),
    };
    write!(
        out,
        "    {} at offset {}: {}, {}",
        match (answer.level.has_targets(), facts.typing, &answer.lists[..]) {
            (true, ..) => "targets",
            (false, Typing::Unknown, _) => "candidates",
            (false, _, [one]) if matches!(one.tables, Tables::Interface(_)) => {
                "candidates of that interface"
            }
            (false, _, [_]) => "candidates of that class",
            (false, ..) => "candidates of those classes",
        },
        hexadecimal(facts.offset),
        counted(rows.chunk_by(same_address).count(), "address", "addresses"),
        counted(count, "class", "classes"),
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
    if facts.typing != Typing::Unknown {
        outside(out, lists, answer.lists.iter().map(|list| list.tables))?;
        if let Some(list) = answer.lists.iter().find(|list| list.lacking > 0) {
            without_slot(out, lists, list)?;
        }
        for list in &answer.lists {
            implementers(out, lists, list)?;
        }
    }
    addresses(out, &rows, lists, &mut compared)
}

/// Writes a line for each class of `tables` whose table is not known from the
/// files, and how to give its module when no file is it. The list may have those
/// of the ones below it, and a method that they inherit from it.
fn outside<W: Write>(
    out: &mut W,
    lists: &Lists<'_, '_>,
    tables: impl Iterator<Item = Tables>,
) -> io::Result<()> {
    for tables in tables {
        if let Some(class) = lists.outside(tables) {
            let module = safe_bytes(class.module);
            write!(
                out,
                "      the table of {}, of {module}, is not known from the files given, so neither is \
                 what it has at the slot",
                safe_bytes(last_name(class.symbol)),
            )?;
            // A module that two files are is not one to give.
            match lists.lacks_module(class.module) {
                true => writeln!(out, "; give {module} with --with")?,
                false => writeln!(out)?,
            }
        }
    }
    Ok(())
}

/// Writes which class is the first of `list` without the slot.
fn without_slot<W: Write>(out: &mut W, lists: &Lists<'_, '_>, list: &List) -> io::Result<()> {
    let Some(class) = list.first_lacking else {
        return Ok(());
    };
    let table = lists.table(class);
    writeln!(
        out,
        "      the table of {} at 0x{:08x} ({}) has no slot there",
        safe_bytes(&lists.class(class).name),
        table.va.0,
        lists.module(table.image).map_or("?".into(), safe_bytes)
    )
}

/// Writes what the rows of `list`, when it is of an interface, do not say of the
/// classes that implement it.
fn implementers<W: Write>(out: &mut W, lists: &Lists<'_, '_>, list: &List) -> io::Result<()> {
    if !matches!(list.tables, Tables::Interface(_)) {
        return Ok(());
    }
    if list.untied > 0 {
        let classes = counted(list.untied as usize, "class has", "classes have");
        let entry = if list.only_untied {
            "an entry"
        } else {
            "an unlisted entry"
        };
        return writeln!(
            out,
            "      {classes} {entry} for an interface that the files do not tell from this one"
        );
    }
    let has = |cause| list.open.contains(cause);
    if !lists.rows(list).is_empty() {
        return Ok(());
    }
    if has(OpenCause::MethodTableMissing) {
        let gives = match has(OpenCause::UnknownInterface) {
            true => "may give",
            false => "gives",
        };
        writeln!(
            out,
            "      a class of the files given {gives} it by a property"
        )?;
    }
    if has(OpenCause::UnreadInterfaces) {
        writeln!(out, "      the interfaces of some class cannot be read")?;
    }
    // Any other entry of the interface has one of these or is counted apart.
    let explained = [
        OpenCause::MethodTableMissing,
        OpenCause::UnreadInterfaces,
        OpenCause::TableEndUnknown,
        OpenCause::UnreadSlot,
    ];
    if list.lacking > 0 || !list.refused.is_empty() || explained.into_iter().any(has) {
        return Ok(());
    }
    let why = match list.is_outside() {
        false => "the table of an interface has no slot there",
        // A class of the files can have the entry from one that they do not show.
        true => {
            "no class that the files show has an entry for it, and one that they do not show can \
             have one for itself and for the ones below it"
        }
    };
    writeln!(out, "      {why}")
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
    compared: &mut u64,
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
        let mut classes = classes(rows, compared);
        let count = classes.len();
        *compared += sort_held_by_key(&mut classes, |&(_, at)| at);
        let shown = classes.iter().take(SHOWN).map(|&(_, at)| {
            let row = rows[at];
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
    quoted_name(out, lists.module(row.vmt.image).unwrap_or(b"?"))?;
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

pub(super) fn object<W: Write>(out: &mut W, place: &Place<'_, '_, '_>) -> io::Result<()> {
    let &Place {
        traced,
        lists,
        at,
        told,
        unread,
        denials,
        ..
    } = place;
    let (site, one) = &traced.sites[at];
    let text = traced.text(one.text);
    write!(out, " {{\n  \"site\": \"0x{:08x}\"", site.0)?;
    let Ok(facts) = &one.facts else {
        key(out, "error")?;
        quoted(out, text)?;
        return write!(out, "\n }}");
    };
    let answer = Answer::of(place, facts);
    key(out, "call")?;
    quoted(out, &format!("0x{:08x} {text}", site.0))?;
    key(out, "evidence")?;
    quoted(out, answer.level.as_str())?;
    key(out, "assumptions")?;
    strings(out, answer.assumed.names())?;
    key(out, "missing")?;
    strings(out, answer.lacks.names())?;
    key(out, "conflicts")?;
    array(out, denials.certain(), |out, denial| {
        write!(out, "{{\"names\": ")?;
        strings(out, denied::assumptions(denial).names())?;
        let at = denial.at;
        write!(out, ", \"at\": \"0x{:08x}\", \"module\": ", at.va.0)?;
        match lists.module(at.image).filter(|_| at.image != 0) {
            None => write!(out, "null")?,
            Some(module) => quoted_name(out, module)?,
        }
        write!(out, "}}")
    })?;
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
        let known = known(one, lists);
        write!(out, "{{")?;
        typed(
            out,
            ["\"kind\": ", ", \"type\": ", ", \"exact\": "],
            known.as_ref(),
        )?;
        write!(out, ", \"assumptions\": ")?;
        strings(out, one.origin.names())?;
        write!(out, ", \"steps\": ")?;
        strings(out, traced.steps(one.steps))?;
        write!(out, ", \"module\": ")?;
        match known.and_then(|known| known.module) {
            None => write!(out, "null")?,
            Some(module) => quoted_name(out, module)?,
        }
        write!(out, "}}")
    })?;
    let mut shown = shown;
    let keys = ["kind", "type", "exact"].map(|name| format!(",\n  \"{name}\": "));
    let [kind, class_name, exact] = keys.each_ref().map(String::as_str);
    match (shown.next(), shown.next()) {
        (Some(one), None) => {
            typed(out, [kind, class_name, exact], known(one, lists).as_ref())?;
        }
        _ if facts.form == Form::ClassTable || facts.typing != Typing::Unknown => {
            write!(out, "{kind}\"class\"{class_name}null{exact}false")?;
        }
        _ => typed(out, [kind, class_name, exact], None)?,
    }
    let steps = traced.steps(facts.steps).filter(|_| paid);
    let mut last = None;
    // The alternatives of one instruction share its steps.
    let own = alternatives.filter(|one| last.replace(one.steps) != Some(one.steps));
    let steps = steps.chain(own.flat_map(|one| traced.steps(one.steps)));
    let steps = steps.chain(told.filter(|_| paid));
    let entered = entered::step(place.entry);
    let steps = steps.chain(entered.as_deref());
    let against: Vec<_> = denied_steps(denials, lists).filter(|_| paid).collect();
    let steps = steps.chain(against.iter().map(String::as_str));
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
    let unentered = entered::unread(place.entry);
    match answer.stopped.or(unread).or(unentered).or(place.limit()) {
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
    class: Option<&Known<'_>>,
) -> io::Result<()> {
    let Some(class) = class else {
        return write!(out, "{kind}null{name}null{exact}false");
    };
    write!(out, "{kind}\"{}\"{name}", class.kind)?;
    quoted_name(out, class.name)?;
    write!(out, "{exact}{}", class.exact)
}
