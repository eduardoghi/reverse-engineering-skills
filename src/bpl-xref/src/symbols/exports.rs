use std::hash::{BuildHasher, RandomState};
use std::mem::size_of;

use object::endian::{LittleEndian as LE, U16, U32};
use object::pe;

use super::advance;
use crate::image::{MAX_NAME, head, table};
use crate::{Budget, Error, PeView, Result, Rva};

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
    Address(Rva),
    Forwarder(Forwarder<'a>),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExportName<'a> {
    pub name: &'a [u8],
    pub ordinal: u32,
}

pub struct ExportTable<'a> {
    pub module: Option<&'a [u8]>,
    base: u32,
    addresses: &'a [U32<LE>],
    forwarders: Vec<(u32, Forwarder<'a>)>,
    names: Vec<ExportName<'a>>,
    by_name: Vec<(u64, u32)>,
    by_rva: Vec<(Rva, u32)>,
    name_hash: RandomState,
}

impl<'a> ExportTable<'a> {
    pub fn parse(image: &PeView<'a>, budget: &mut Budget) -> Result<Self> {
        let mut result = Self {
            module: None,
            base: 0,
            addresses: &[],
            forwarders: Vec::new(),
            names: Vec::new(),
            by_name: Vec::new(),
            by_rva: Vec::new(),
            name_hash: RandomState::new(),
        };
        let Some(dir) = image.directory(pe::IMAGE_DIRECTORY_ENTRY_EXPORT)? else {
            return Ok(result);
        };
        if dir.size < size_of::<pe::ImageExportDirectory>() as u32 {
            return Err(Error::Malformed("export directory size"));
        }
        let end = advance(dir.rva, dir.size)?;
        if end.0 > image.image_size() {
            return Err(Error::Malformed("export directory outside the image"));
        }
        let raw = image
            .tail(dir.rva)?
            .get(..dir.size as usize)
            .ok_or(Error::Malformed("export directory exceeds file region"))?;
        let header = head::<pe::ImageExportDirectory>(raw, budget, "export directory")?;
        let module = Rva(header.name.get(LE));
        if module.0 != 0 {
            result.module = Some(image.name(module, MAX_NAME, budget)?);
        }
        result.base = header.base.get(LE);
        let functions = header.number_of_functions.get(LE);
        if functions != 0 {
            result
                .base
                .checked_add(functions - 1)
                .ok_or(Error::Malformed("export ordinal range"))?;
        }
        result.addresses = export_array(
            image,
            header.address_of_functions.get(LE),
            functions,
            budget,
            "export address table",
        )?;
        for (index, entry) in result.addresses.iter().enumerate() {
            let rva = Rva(entry.get(LE));
            if rva.0 == 0 {
                continue;
            }
            let ordinal = result.base + index as u32;
            if dir.rva <= rva && rva < end {
                let raw = image.name(rva, (end.0 - rva.0) as usize, budget)?;
                budget.push(&mut result.forwarders, (ordinal, parse_forwarder(raw)?))?;
            } else {
                if !image.memory_span(rva, 1) {
                    return Err(Error::Malformed("export target outside mapped image"));
                }
                budget.push(&mut result.by_rva, (rva, ordinal))?;
            }
        }

        // The arrays and names have their own RVAs. Only forwarder strings
        // are identified and bounded by the directory's advertised interval.
        let count = header.number_of_names.get(LE);
        let pointers = export_array::<U32<LE>>(
            image,
            header.address_of_names.get(LE),
            count,
            budget,
            "export name pointers",
        )?;
        let ordinals = export_array::<U16<LE>>(
            image,
            header.address_of_name_ordinals.get(LE),
            count,
            budget,
            "export name ordinals",
        )?;
        budget.allocate(&mut result.names, pointers.len())?;
        budget.allocate(&mut result.by_name, pointers.len())?;
        for (index, (pointer, ordinal)) in pointers.iter().zip(ordinals).enumerate() {
            let eat_index = u32::from(ordinal.get(LE));
            if result
                .addresses
                .get(eat_index as usize)
                .is_none_or(|entry| entry.get(LE) == 0)
            {
                return Err(Error::Malformed(
                    "export name ordinal does not identify a target",
                ));
            }
            let name = image.name(Rva(pointer.get(LE)), MAX_NAME, budget)?;
            budget.work(name.len() as u64)?;
            result.names.push(ExportName {
                name,
                ordinal: result.base + eat_index,
            });
            result
                .by_name
                .push((result.name_hash.hash_one(name), index as u32));
        }
        budget.sort(result.by_name.len())?;
        result.by_name.sort_unstable();
        budget.sort(result.by_rva.len())?;
        result.by_rva.sort_unstable();
        Ok(result)
    }

    pub fn names(&self) -> &[ExportName<'a>] {
        &self.names
    }

    /// Length of the Export Address Table, including holes.
    pub fn slot_count(&self) -> usize {
        self.addresses.len()
    }

    pub fn slots(&self) -> impl Iterator<Item = (u32, ExportTarget<'a>)> + '_ {
        let mut forwarders = self.forwarders.iter().peekable();
        self.addresses
            .iter()
            .enumerate()
            .map(move |(index, entry)| {
                let ordinal = self.base + index as u32;
                let target = if forwarders.peek().is_some_and(|(next, _)| *next == ordinal) {
                    ExportTarget::Forwarder(forwarders.next().unwrap().1)
                } else {
                    address_or_hole(entry.get(LE))
                };
                (ordinal, target)
            })
    }

    pub fn by_ordinal(&self, ordinal: u32) -> Option<ExportTarget<'a>> {
        let index = ordinal.checked_sub(self.base)? as usize;
        let entry = self.addresses.get(index)?;
        match self
            .forwarders
            .binary_search_by_key(&ordinal, |(ord, _)| *ord)
        {
            Ok(index) => Some(ExportTarget::Forwarder(self.forwarders[index].1)),
            Err(_) => Some(address_or_hole(entry.get(LE))),
        }
    }

    /// First matching name in the name pointer table. Names are case sensitive.
    pub fn by_name(&self, name: &[u8], budget: &mut Budget) -> Result<Option<ExportName<'a>>> {
        if name.len() >= MAX_NAME {
            return Ok(None);
        }
        budget.work(name.len() as u64 + 1)?;
        let hash = self.name_hash.hash_one(name);
        let first = self.by_name.partition_point(|&(key, _)| key < hash);
        for &(_, index) in self.by_name[first..]
            .iter()
            .take_while(|&&(key, _)| key == hash)
        {
            let candidate = self.names[index as usize];
            budget.work(name.len().min(candidate.name.len()) as u64 + 1)?;
            if candidate.name == name {
                return Ok(Some(candidate));
            }
        }
        Ok(None)
    }

    pub fn ordinals_at(&self, rva: Rva) -> impl Iterator<Item = u32> + '_ {
        let start = self.by_rva.partition_point(|&(key, _)| key < rva);
        self.by_rva[start..]
            .iter()
            .take_while(move |&&(key, _)| key == rva)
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
    what: &'static str,
) -> Result<&'a [T]> {
    if count == 0 {
        return Ok(&[]);
    }
    if rva == 0 {
        return Err(Error::Malformed(what));
    }
    table(image.tail(Rva(rva))?, count as usize, budget, what)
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
