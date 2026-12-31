use std::hash::{BuildHasher, RandomState};
use std::mem::size_of;

use object::endian::{LittleEndian as LE, U16, U32};
use object::pe;

use super::{TableIssue, TableStatus, advance};
use crate::cfg::search_work;
use crate::image::{MAX_NAME, head, table};
use crate::sorting::sort_by_key;
use crate::{Budget, Error, ImageId, PeView, Result, Rva};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ForwarderTarget<'a> {
    Name(&'a [u8]),
    Ordinal(u16),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Forwarder<'a> {
    pub raw: &'a [u8],
    pub module: &'a [u8],
    pub target: ForwarderTarget<'a>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExportTarget<'a> {
    Hole,
    Invalid(Rva),
    Address(Rva),
    Forwarder(Forwarder<'a>),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExportName<'a> {
    pub name: &'a [u8],
    pub ordinal: u32,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExportKind {
    /// A name that identifies code, with or without a Delphi mangled signature.
    Function,
    /// A name that identifies data, such as a resourcestring record or VMT.
    Data,
    /// A named address that cannot be classified from the export name alone.
    Unknown,
}

/// The work of [`classify_export_name`], which reads a name at most twice, and
/// of the step to the name.
pub(crate) fn classify_work(name: &[u8]) -> u64 {
    (name.len() as u64).saturating_mul(2).saturating_add(1)
}

/// Classifies an export name without assuming that every executable target is
/// a function. Resourcestrings and class VMTs live in CODE in Delphi packages
/// and are exported with data names.
pub fn classify_export_name(name: &[u8]) -> ExportKind {
    // RTTI is `@$xp$...` and a VMT is `@Unit@TClass@`. The VMT of a generic
    // class has its type arguments, with their `$`, inside the name, so both
    // forms are tested before the `$` of a signature.
    if name.starts_with(b"@$xp$") || (name.starts_with(b"@") && name.ends_with(b"@")) {
        return ExportKind::Data;
    }
    if name.contains(&b'$') {
        return ExportKind::Function;
    }
    // A resourcestring is `@Unit@_SName`. A unit with a dotted name gives one
    // component per part, so the `_` of its resourcestrings is on the last one.
    if let Some(rest) = name.strip_prefix(b"@") {
        let mut components = rest.split(|&byte| byte == b'@').skip(1);
        if let Some(second) = components.next()
            && (second.starts_with(b"_")
                || components.last().is_some_and(|last| last.starts_with(b"_")))
        {
            return ExportKind::Data;
        }
    }
    ExportKind::Unknown
}

pub struct ExportTable<'a> {
    pub module: Option<&'a [u8]>,
    image_id: ImageId,
    base: u32,
    addresses: &'a [U32<LE>],
    non_addresses: Vec<(u32, ExportTarget<'a>)>,
    status: TableStatus,
    names: Vec<ExportName<'a>>,
    by_name: Vec<(u64, u32)>,
    by_rva: Vec<(Rva, u32)>,
    name_hash: RandomState,
}

impl<'a> ExportTable<'a> {
    pub fn parse(image: &PeView<'a>, budget: &mut Budget) -> Result<Self> {
        let mut result = Self {
            module: None,
            image_id: image.id(),
            base: 0,
            addresses: &[],
            non_addresses: Vec::new(),
            status: TableStatus::new(),
            names: Vec::new(),
            by_name: Vec::new(),
            by_rva: Vec::new(),
            name_hash: RandomState::new(),
        };
        let Some(dir) = result
            .status
            .directory(image, pe::IMAGE_DIRECTORY_ENTRY_EXPORT)?
        else {
            return Ok(result);
        };
        let Ok(end) = advance(dir.rva, dir.size) else {
            result.status.damage(TableIssue::Directory);
            return Ok(result);
        };
        // A readable directory header and its RVA-addressed arrays can still
        // be used when the rest of the advertised export range is damaged.
        let Some(raw) = result
            .status
            .recover(image.tail(dir.rva), TableIssue::Directory)?
        else {
            return Ok(result);
        };
        if dir.size < size_of::<pe::ImageExportDirectory>() as u32 {
            result.status.damage(TableIssue::Directory);
            return Ok(result);
        }
        if dir.size as usize > raw.len() || end.0 > image.image_size() {
            result.status.damage(TableIssue::Directory);
        }
        let Some(header) = result.status.recover(
            head::<pe::ImageExportDirectory>(raw, budget, "export directory"),
            TableIssue::Directory,
        )?
        else {
            return Ok(result);
        };
        let module = Rva(header.name.get(LE));
        if module.0 != 0 {
            result.module = result.status.recover(
                image.name(module, MAX_NAME, budget),
                TableIssue::ExportNames,
            )?;
        }
        result.base = header.base.get(LE);
        let functions = header.number_of_functions.get(LE);
        if functions != 0 && result.base.checked_add(functions - 1).is_none() {
            result.status.damage(TableIssue::ExportAddresses);
        }
        result.addresses = export_array(
            image,
            header.address_of_functions.get(LE),
            functions,
            budget,
            &mut result.status,
            TableIssue::ExportAddresses,
        )?;
        let mut has_forwarder = false;
        for (index, entry) in result.addresses.iter().enumerate() {
            let rva = Rva(entry.get(LE));
            if rva.0 == 0 {
                continue;
            }
            let Some(ordinal) = result.base.checked_add(index as u32) else {
                result.status.damage(TableIssue::ExportAddresses);
                continue;
            };
            if dir.rva <= rva && rva < end {
                let forwarder = image
                    .name(rva, (end.0 - rva.0) as usize, budget)
                    .and_then(parse_forwarder);
                let target = match result.status.recover(forwarder, TableIssue::Forwarder)? {
                    Some(f) => {
                        has_forwarder = true;
                        ExportTarget::Forwarder(f)
                    }
                    None => ExportTarget::Invalid(rva),
                };
                budget.push(&mut result.non_addresses, (ordinal, target))?;
            } else if image.memory_span(rva, 1) {
                budget.push(&mut result.by_rva, (rva, ordinal))?;
            } else {
                result.status.damage(TableIssue::ExportTarget);
                budget.push(
                    &mut result.non_addresses,
                    (ordinal, ExportTarget::Invalid(rva)),
                )?;
            }
        }

        // The arrays and names have their own RVAs. Only forwarder strings
        // are identified and bounded by the directory's advertised interval.
        let count = header.number_of_names.get(LE);
        if result.addresses.is_empty() && count != 0 {
            result.status.damage(TableIssue::ExportNameAssociation);
            return Ok(result);
        }
        let pointers = export_array::<U32<LE>>(
            image,
            header.address_of_names.get(LE),
            count,
            budget,
            &mut result.status,
            TableIssue::ExportNames,
        )?;
        let ordinals = export_array::<U16<LE>>(
            image,
            header.address_of_name_ordinals.get(LE),
            count,
            budget,
            &mut result.status,
            TableIssue::ExportNames,
        )?;
        let count = pointers.len().min(ordinals.len());
        budget.allocate(&mut result.names, count)?;
        budget.allocate(&mut result.by_name, count)?;
        for (pointer, ordinal) in pointers.iter().zip(ordinals) {
            let eat_index = u32::from(ordinal.get(LE));
            if result
                .addresses
                .get(eat_index as usize)
                .is_none_or(|entry| entry.get(LE) == 0)
            {
                result.status.damage(TableIssue::ExportNameAssociation);
                continue;
            }
            let Some(name) = result.status.recover(
                image.name(Rva(pointer.get(LE)), MAX_NAME, budget),
                TableIssue::ExportNames,
            )?
            else {
                continue;
            };
            let index = result.names.len();
            budget.work(name.len() as u64)?;
            let Some(ordinal) = result.base.checked_add(eat_index) else {
                result.status.damage(TableIssue::ExportNameAssociation);
                continue;
            };
            result.names.push(ExportName { name, ordinal });
            result
                .by_name
                .push((result.name_hash.hash_one(name), index as u32));
        }
        budget.sort(result.by_name.len())?;
        sort_by_key(&mut result.by_name, budget, |&item| item)?;
        budget.sort(result.by_rva.len())?;
        sort_by_key(&mut result.by_rva, budget, |&item| item)?;
        result
            .status
            .finish(has_forwarder || !result.by_rva.is_empty());
        Ok(result)
    }

    pub(crate) fn image_id(&self) -> ImageId {
        self.image_id
    }

    pub fn status(&self) -> &TableStatus {
        &self.status
    }

    pub fn names(&self) -> &[ExportName<'a>] {
        &self.names
    }

    /// Length of the Export Address Table, including holes.
    pub fn slot_count(&self) -> usize {
        self.addresses.len()
    }

    /// The work of the search that [`ExportTable::by_ordinal`] makes among
    /// the slots without an address, and none where every slot has one. A
    /// walk of many ordinals pays it for each before it searches.
    pub(crate) fn ordinal_work(&self) -> u64 {
        if self.non_addresses.is_empty() {
            0
        } else {
            search_work(self.non_addresses.len())
        }
    }

    pub fn slots(&self) -> impl Iterator<Item = (u32, ExportTarget<'a>)> + '_ {
        let mut exceptions = self.non_addresses.iter().peekable();
        self.addresses
            .iter()
            .enumerate()
            .filter_map(move |(index, entry)| {
                let ordinal = self.base.checked_add(index as u32)?;
                let target = if exceptions.peek().is_some_and(|(next, _)| *next == ordinal) {
                    exceptions.next().unwrap().1
                } else {
                    address_or_hole(entry.get(LE))
                };
                Some((ordinal, target))
            })
    }

    pub fn by_ordinal(&self, ordinal: u32) -> Option<ExportTarget<'a>> {
        let index = ordinal.checked_sub(self.base)? as usize;
        let entry = self.addresses.get(index)?;
        match self
            .non_addresses
            .binary_search_by_key(&ordinal, |(ord, _)| {
                crate::look();
                *ord
            }) {
            Ok(index) => Some(self.non_addresses[index].1),
            Err(_) => Some(address_or_hole(entry.get(LE))),
        }
    }

    /// First matching name in the name pointer table. Names are case sensitive.
    pub fn by_name(&self, name: &[u8], budget: &mut Budget) -> Result<Option<ExportName<'a>>> {
        let mut first = None;
        self.visit_name(name, budget, |entry, _| {
            first = Some(entry);
            Ok(false)
        })?;
        Ok(first)
    }

    /// Visits the entries of `name`, which a table can repeat, in the order
    /// of the name pointer table and until `visit` returns `false`. The
    /// search of the first one is not charged.
    pub(crate) fn visit_name(
        &self,
        name: &[u8],
        budget: &mut Budget,
        mut visit: impl FnMut(ExportName<'a>, &mut Budget) -> Result<bool>,
    ) -> Result<()> {
        if name.len() >= MAX_NAME {
            return Ok(());
        }
        budget.work(name.len() as u64 + 1)?;
        let hash = self.name_hash.hash_one(name);
        let first = self.by_name.partition_point(|&(key, _)| {
            crate::look();
            key < hash
        });
        for &(_, index) in self.by_name[first..]
            .iter()
            .take_while(|&&(key, _)| key == hash)
        {
            let candidate = self.names[index as usize];
            budget.work(name.len().min(candidate.name.len()) as u64 + 1)?;
            if candidate.name == name && !visit(candidate, budget)? {
                break;
            }
        }
        Ok(())
    }

    /// The address of each export that has one, in order.
    pub(crate) fn addresses(&self) -> impl Iterator<Item = Rva> + '_ {
        self.by_rva.iter().map(|&(rva, _)| rva)
    }

    /// Addresses that a search of [`ExportTable::ordinals_at`] goes through.
    pub(crate) fn address_records(&self) -> usize {
        self.by_rva.len()
    }

    /// Whether an export has its address from `first` to `last`, both
    /// included. The search is not charged.
    pub(crate) fn exports_in(&self, first: Rva, last: Rva) -> bool {
        let start = self.by_rva.partition_point(|&(key, _)| {
            crate::look();
            key < first
        });
        crate::look();
        self.by_rva.get(start).is_some_and(|&(key, _)| key <= last)
    }

    /// The addresses of the exports from `from` up to `to`, with or without a
    /// name, in order. The two searches are not charged.
    pub(crate) fn addresses_between(&self, from: Rva, to: Rva) -> &[(Rva, u32)] {
        let first = self.by_rva.partition_point(|&(key, _)| key < from);
        let last = self.by_rva.partition_point(|&(key, _)| key < to);
        &self.by_rva[first..last.max(first)]
    }

    pub fn ordinals_at(&self, rva: Rva) -> impl Iterator<Item = u32> + '_ {
        let start = self.by_rva.partition_point(|&(key, _)| {
            crate::look();
            key < rva
        });
        self.by_rva[start..]
            .iter()
            .take_while(move |&&(key, _)| {
                crate::look();
                key == rva
            })
            .map(|&(_, ordinal)| ordinal)
    }
}

fn address_or_hole(rva: u32) -> ExportTarget<'static> {
    if rva == 0 {
        ExportTarget::Hole
    } else {
        ExportTarget::Address(Rva(rva))
    }
}

fn export_array<'a, T: object::pod::Pod>(
    image: &PeView<'a>,
    rva: u32,
    count: u32,
    budget: &mut Budget,
    status: &mut TableStatus,
    issue: TableIssue,
) -> Result<&'a [T]> {
    if count == 0 {
        return Ok(&[]);
    }
    if rva == 0 {
        status.damage(issue);
        return Ok(&[]);
    }
    let Some(tail) = status.recover(image.tail(Rva(rva)), issue)? else {
        return Ok(&[]);
    };
    let actual = tail.len() / size_of::<T>();
    let count = count as usize;
    if count > actual {
        status.damage(issue);
        return Ok(&[]);
    }
    table(tail, count, budget, "export array")
}

fn parse_forwarder(raw: &[u8]) -> Result<Forwarder<'_>> {
    let separator = raw
        .iter()
        .position(|&b| b == b'.')
        .ok_or(Error::Malformed("forwarder syntax"))?;
    let module = &raw[..separator];
    let symbol = &raw[separator + 1..];
    if module.is_empty() || symbol.is_empty() {
        return Err(Error::Malformed("forwarder syntax"));
    }
    let target = if let Some(digits) = symbol.strip_prefix(b"#") {
        if digits.is_empty() {
            return Err(Error::Malformed("forwarder ordinal"));
        }
        let mut ordinal = 0u16;
        for &digit in digits {
            if !digit.is_ascii_digit() {
                return Err(Error::Malformed("forwarder ordinal"));
            }
            ordinal = ordinal
                .checked_mul(10)
                .and_then(|n| n.checked_add(u16::from(digit - b'0')))
                .ok_or(Error::Malformed("forwarder ordinal"))?;
        }
        ForwarderTarget::Ordinal(ordinal)
    } else {
        ForwarderTarget::Name(symbol)
    };
    Ok(Forwarder {
        raw,
        module,
        target,
    })
}
