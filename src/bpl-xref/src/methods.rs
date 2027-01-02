//! The methods that the classes describe in their extended RTTI.
//!
//! From Delphi 2010 on, the table that `vmtMethodTable` names has a second
//! part, with one record for each method that the compiler describes. The
//! record gives the kind of the method and where each parameter is on entry,
//! which the decorated name does not tell in those compilers. A
//! [`MethodWorld`] finds the records of a routine by its address.
//!
//! The table has a count, the published methods, another count and the
//! records, each with the address of an entry, the flags and the index of the
//! slot. An entry has its size, the code, the name and, unless the compiler
//! left it out, the convention, the result and the parameters. Delphi 2009 has
//! the same VMT without the second part, and what follows its table is read as
//! a part that does not hold together. A table gives all its records or none.
//!
//! The linker leaves the records of the methods that it drops from an
//! executable, and gives all of them one address, which is of data. A table
//! with two addresses that are not of code is not one.

use iced_x86::Register;

use crate::cfg::search_work;
use crate::classes::{ClassId, ClassWorld};
use crate::images::ImageVa;
use crate::rtti::{ClassIndex, section_work};
use crate::sorting::sort_by_key;
use crate::{Budget, Error, PeView, Result, Va};

#[cfg(test)]
mod tests;

/// Bytes of a record of the second part.
const RECORD: usize = 8;

/// Bytes of an entry before the name.
const HEADER: usize = 7;

/// What a method receives before its parameters, by its record.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MethodKind {
    /// Nothing, so the first parameter is in EAX.
    Static,
    /// The object.
    Instance,
    /// A class reference.
    Class,
    /// A class reference or an object, and a flag in DL.
    Constructor,
    /// The object and a flag in DL.
    Destructor,
}

/// A method that a class describes. A routine can have more than one.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Described {
    image: u32,
    code: u32,
    class: ClassId,
    entry: u32,
    flags: u16,
    index: i16,
}

impl Described {
    /// Where the routine starts.
    pub fn code(&self) -> ImageVa {
        ImageVa {
            image: self.image as usize,
            va: Va(u64::from(self.code)),
        }
    }

    /// The class that declares it, which is not that of its object when the
    /// class is a helper.
    pub fn class(&self) -> ClassId {
        self.class
    }

    pub fn flags(&self) -> u16 {
        self.flags
    }

    /// `None` for a kind that no compiler measured writes.
    pub fn kind(&self) -> Option<MethodKind> {
        Some(match self.flags & 7 {
            1 => MethodKind::Static,
            2 => MethodKind::Instance,
            3 => MethodKind::Class,
            4 => MethodKind::Constructor,
            5 => MethodKind::Destructor,
            _ => return None,
        })
    }

    /// The index of its slot in the VMT, or that of a dynamic method.
    pub fn index(&self) -> i16 {
        self.index
    }
}

/// Where a parameter is on entry.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Place {
    Reg(Register),
    /// Bytes from the EBP of the routine, which its `push ebp` leaves right
    /// below the return address.
    Frame(u16),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MethodParam<'a> {
    pub flags: u8,
    /// The dword with the address of the cell of its type, 0 without one.
    pub kind: Va,
    pub place: Place,
    pub name: &'a [u8],
}

impl MethodParam<'_> {
    /// Whether it is the place for the result, which no name lists.
    pub fn is_result(&self) -> bool {
        self.flags & 0x40 != 0
    }
}

/// The entry of a method.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MethodEntry<'a> {
    pub name: &'a [u8],
    /// `None` when the compiler left it out or it does not hold together.
    pub signature: Option<MethodSignature<'a>>,
    /// Whether the compiler left the signature out, as it does for a method
    /// that takes an open array.
    pub bare: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MethodSignature<'a> {
    /// The value of `TCallConv`, 0 for the registers.
    pub convention: u8,
    /// The cell of the type of the result, 0 without one.
    pub result: Va,
    count: u8,
    params: &'a [u8],
}

impl<'a> MethodSignature<'a> {
    /// `Self` first when the method has one, and a hidden result last.
    pub fn params(&self) -> impl Iterator<Item = MethodParam<'a>> + use<'a> {
        let mut rest = self.params;
        (0..self.count).map_while(move |_| {
            let (param, after) = param(rest)?;
            rest = after;
            Some(param)
        })
    }
}

/// The described methods of a set of images, by address.
pub struct MethodWorld<'a> {
    views: Vec<&'a PeView<'a>>,
    methods: Vec<Described>,
}

impl<'a> MethodWorld<'a> {
    pub fn build(classes: &ClassWorld<'_, 'a>, budget: &mut Budget) -> Result<Self> {
        let images = classes.set().images();
        let mut views = Vec::new();
        budget.allocate(&mut views, images.len())?;
        views.extend(images.iter().map(|tables| tables.view()));
        let mut methods = Vec::new();
        for class in classes.classes() {
            let ImageVa { image, va } = classes.vmt(class);
            let first = methods.len();
            let whole = visit_records(views[image], images[image].classes(), va, budget, {
                |budget, record| {
                    let method = Described {
                        image: image as u32,
                        code: record.code,
                        class,
                        entry: record.entry,
                        flags: record.flags,
                        index: record.index,
                    };
                    budget.push(&mut methods, method)
                }
            })?;
            if !whole {
                methods.truncate(first);
            }
        }
        budget.sort(methods.len())?;
        sort_by_key(&mut methods, budget, |method| {
            (method.image, method.code, method.class, method.entry)
        })?;
        Ok(Self { views, methods })
    }

    /// Every record, by image and address.
    pub fn methods(&self) -> &[Described] {
        &self.methods
    }

    /// Those of the routine at `code`.
    pub fn at(&self, code: ImageVa, budget: &mut Budget) -> Result<&[Described]> {
        budget.work(2 * search_work(self.methods.len()))?;
        let key = (code.image as u64, code.va.0);
        let place = |method: &Described| {
            crate::look();
            (u64::from(method.image), u64::from(method.code))
        };
        let first = self.methods.partition_point(|method| place(method) < key);
        let rest = &self.methods[first..];
        Ok(&rest[..rest.partition_point(|method| place(method) == key)])
    }

    /// The entry that `method` names.
    pub fn entry(&self, method: &Described, budget: &mut Budget) -> Result<MethodEntry<'a>> {
        let view = self.views[method.image as usize];
        budget.work(section_work(view) + HEADER as u64)?;
        let Some(entry) = entry_at(view, method.entry) else {
            return Err(Error::Malformed("method of another image"));
        };
        let after = HEADER + entry.name;
        // Once here and once by who reads the parameters.
        budget.work(2 * (entry.bytes.len() - HEADER) as u64)?;
        Ok(MethodEntry {
            name: &entry.bytes[HEADER..after],
            signature: signature(&entry.bytes[after..]),
            bare: after == entry.bytes.len(),
        })
    }
}

struct Record {
    code: u32,
    entry: u32,
    flags: u16,
    index: i16,
}

/// Visits the records of the class at `vmt` and tells whether its table holds
/// together, which is also so without one.
fn visit_records<'a>(
    view: &PeView<'a>,
    index: &ClassIndex,
    vmt: Va,
    budget: &mut Budget,
    mut visit: impl FnMut(&mut Budget, Record) -> Result<()>,
) -> Result<bool> {
    let section_work = section_work(view);
    budget.work(section_work)?;
    let table = index.method_table(view, vmt, budget)?;
    let Some(table) = table.filter(|&table| table != 0) else {
        return Ok(true);
    };
    budget.work(section_work + 2)?;
    let Some((count, mut rest)) = bytes_at(view, table).and_then(u16_at) else {
        return Ok(false);
    };
    // The size of each published method and of its name.
    budget.work(3 * u64::from(count) + 2)?;
    for _ in 0..count {
        crate::look();
        let Some((_, after)) = sized(rest) else {
            return Ok(false);
        };
        rest = after;
    }
    let Some((count, rest)) = u16_at(rest) else {
        return Ok(false);
    };
    let Some(records) = rest.get(..usize::from(count) * RECORD) else {
        return Ok(false);
    };
    let mut dropped = None;
    for &[a, b, c, d, low, high, slot, sign] in records.as_chunks::<RECORD>().0 {
        // The section of the entry and, at most three times, that of its code.
        budget.work(4 * section_work + (RECORD + HEADER) as u64)?;
        crate::look();
        let entry = u32::from_le_bytes([a, b, c, d]);
        let Some(found) = entry_at(view, entry) else {
            return Ok(false);
        };
        let code = Va(u64::from(found.code));
        if !view.is_code_extent(code) {
            let mapped = view.va_to_rva(code).and_then(|rva| view.section_at(rva));
            if mapped.is_none() || *dropped.get_or_insert(code) != code {
                return Ok(false);
            }
        }
        let record = Record {
            code: found.code,
            entry,
            flags: u16::from_le_bytes([low, high]),
            index: i16::from_le_bytes([slot, sign]),
        };
        visit(budget, record)?;
    }
    Ok(true)
}

/// An entry with its size, of which `name` bytes after the header are the
/// name.
struct Entry<'a> {
    bytes: &'a [u8],
    code: u32,
    name: usize,
}

fn entry_at<'a>(view: &PeView<'a>, at: u32) -> Option<Entry<'a>> {
    Some(sized(bytes_at(view, at)?)?.0)
}

/// The entry that `bytes` starts with and what follows it.
fn sized(bytes: &[u8]) -> Option<(Entry<'_>, &[u8])> {
    let &[low, high, a, b, c, d, name] = bytes.first_chunk::<HEADER>()?;
    let size = usize::from(u16::from_le_bytes([low, high]));
    let (bytes, after) = bytes.split_at_checked(size)?;
    let entry = Entry {
        bytes,
        code: u32::from_le_bytes([a, b, c, d]),
        name: usize::from(name),
    };
    (size >= HEADER + entry.name).then_some((entry, after))
}

/// What the file has from `at` to the end of its section.
pub(crate) fn bytes_at<'a>(view: &PeView<'a>, at: u32) -> Option<&'a [u8]> {
    let rva = view.va_to_rva(Va(u64::from(at)))?;
    let (first, bytes) = view.mapped_part(rva)?;
    bytes.get((rva.0 - first.0) as usize..)
}

fn u16_at(bytes: &[u8]) -> Option<(u16, &[u8])> {
    let (&value, rest) = bytes.split_first_chunk()?;
    Some((u16::from_le_bytes(value), rest))
}

/// The version, the convention, the cell of the result, the size of the
/// parameters in the stack and their count, then each parameter.
fn signature(bytes: &[u8]) -> Option<MethodSignature<'_>> {
    let (&[_, convention, a, b, c, d, _, _, count], params) = bytes.split_first_chunk()?;
    let mut rest = params;
    for _ in 0..count {
        rest = param(rest)?.1;
    }
    Some(MethodSignature {
        convention,
        result: Va(u64::from(u32::from_le_bytes([a, b, c, d]))),
        count,
        params: &params[..params.len() - rest.len()],
    })
}

/// The flags, the cell of the type, the place, the name and the attributes,
/// whose size counts itself.
fn param(bytes: &[u8]) -> Option<(MethodParam<'_>, &[u8])> {
    let (&[flags, a, b, c, d, low, high, name], rest) = bytes.split_first_chunk()?;
    let place = match u16::from_le_bytes([low, high]) {
        0 => Place::Reg(Register::EAX),
        1 => Place::Reg(Register::EDX),
        2 => Place::Reg(Register::ECX),
        3..8 => return None,
        offset => Place::Frame(offset),
    };
    let (name, rest) = rest.split_at_checked(usize::from(name))?;
    let (attributes, _) = u16_at(rest)?;
    let rest = rest
        .get(usize::from(attributes)..)
        .filter(|_| attributes >= 2)?;
    let kind = Va(u64::from(u32::from_le_bytes([a, b, c, d])));
    Some((
        MethodParam {
            flags,
            kind,
            place,
            name,
        },
        rest,
    ))
}
