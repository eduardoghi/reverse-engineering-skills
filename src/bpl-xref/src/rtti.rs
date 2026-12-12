//! Delphi VMT and RTTI structures.
//!
//! The reader interprets the on-disk layout only. Metadata queries, ancestry
//! and table reads work on the same borrowed image view, and presentation
//! stays in the command layer.

use std::collections::HashSet;
use std::mem::size_of;

use memchr::memchr_iter;
use object::pe;

use crate::strings::{budgeted_sort, decode_cp1252, in_code};
use crate::symbols::{ImportTable, ImportTarget, Relocations};
use crate::{AddressRegion, Budget, FileOffset, PeView, Result, Va};

const TK_ENUMERATION: u8 = 3;
const MAX_ENUM_VALUES: i64 = 4096;
const MAX_INTERFACE_ENTRIES: u32 = 64;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum VmtLayout {
    Delphi2To2007,
    Delphi2009OrLater,
}

#[derive(Clone, Copy)]
struct Offsets {
    self_: i32,
    intf: i32,
    fields: i32,
    methods: i32,
    name: i32,
    parent: i32,
}

const DELPHI_2_TO_2007: Offsets = Offsets {
    self_: -0x4C,
    intf: -0x48,
    fields: -0x38,
    methods: -0x34,
    name: -0x2C,
    parent: -0x24,
};

const DELPHI_2009_OR_LATER: Offsets = Offsets {
    self_: -0x58,
    intf: -0x54,
    fields: -0x44,
    methods: -0x40,
    name: -0x38,
    parent: -0x30,
};

impl VmtLayout {
    fn offsets(self) -> Offsets {
        match self {
            Self::Delphi2To2007 => DELPHI_2_TO_2007,
            Self::Delphi2009OrLater => DELPHI_2009_OR_LATER,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Delphi2To2007 => "Delphi 2 to 2007",
            Self::Delphi2009OrLater => "Delphi 2009 or later",
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct InterfaceEntry {
    pub guid: Option<[u8; 16]>,
    pub vtable: Va,
    pub flags: Option<u32>,
}

#[derive(Clone, Debug)]
pub struct ClassEntry {
    pub vmt: Va,
    pub name: Vec<u8>,
    lower_name: Vec<u8>,
    interfaces: Vec<InterfaceEntry>,
}

impl ClassEntry {
    pub fn interfaces(&self) -> &[InterfaceEntry] {
        &self.interfaces
    }
}

#[derive(Clone, Debug)]
pub struct PublishedMethod {
    pub name: Vec<u8>,
    pub code: Va,
}

#[derive(Clone, Debug)]
pub struct PublishedField {
    pub offset: u32,
    pub name: Vec<u8>,
    pub class: Vec<u8>,
}

pub enum Parent {
    None,
    Local(Va),
    Imported { module: Vec<u8>, name: Vec<u8> },
}

pub type ImportedParent = (Vec<u8>, Vec<u8>);
pub type Ancestry = (Vec<Va>, Option<ImportedParent>);
type EnumBody = (Option<Vec<Vec<u8>>>, Option<String>);

pub struct ClassIndex {
    layout: VmtLayout,
    classes: Vec<ClassEntry>,
    by_name: Vec<(Vec<u8>, u32)>,
    marks: Vec<u64>,
}

impl ClassIndex {
    pub fn discover(image: &PeView<'_>, budget: &mut Budget) -> Result<Self> {
        let mut old = Vec::new();
        let mut modern = Vec::new();
        // The reference treats a directory without an address, without a size or
        // without file bytes as absent, even when the block walk would report
        // damage. Mirror that before deciding the fallback.
        let usable = match image.directory(pe::IMAGE_DIRECTORY_ENTRY_BASERELOC) {
            Ok(Some(directory)) => {
                directory.size != 0
                    && table_offset(image, Va(image.image_base().0 + u64::from(directory.rva.0)))
                        .is_some()
            }
            _ => false,
        };
        if usable {
            Relocations::scan_highlow(image, budget, |budget, rva| {
                let va = Va(image.image_base().0 + u64::from(rva.0));
                let Some(value) = read_u32_at(image, va, budget)? else {
                    return Ok(());
                };
                consider(image, va, value, &mut old, &mut modern, budget)
            })?;
        }
        if !usable {
            let data = image.data();
            for section in image.sections() {
                if section.raw_size == 0 {
                    continue;
                }
                let available =
                    (section.available_raw_bytes() as usize).min(section.raw_size as usize);
                let len = available & !3;
                if len == 0 {
                    continue;
                }
                let start = section.file_offset.0 as usize;
                let Some(bytes) = data.get(start..start + len) else {
                    continue;
                };
                budget.work((len / 4) as u64)?;
                let va0 = image.image_base().0 + u64::from(section.rva.0);
                for (index, raw) in bytes.as_chunks::<4>().0.iter().enumerate() {
                    let value = u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]);
                    let va = Va(va0 + (index as u64) * 4);
                    consider(image, va, value, &mut old, &mut modern, budget)?;
                }
            }
        }
        sort_candidates(&mut old, budget)?;
        sort_candidates(&mut modern, budget)?;
        let (layout, candidates) = if old.len() >= modern.len() {
            (VmtLayout::Delphi2To2007, old)
        } else {
            (VmtLayout::Delphi2009OrLater, modern)
        };
        let offsets = layout.offsets();
        let mut classes = Vec::new();
        budget.allocate(&mut classes, candidates.len())?;
        for (vmt, name) in candidates {
            let interfaces = read_interfaces(image, vmt, offsets, budget)?;
            budget.work(name.len() as u64)?;
            budget.reserve(name.len() as u64)?;
            let lower_name = name.to_ascii_lowercase();
            budget.reserve(lower_name.len() as u64)?;
            classes.push(ClassEntry {
                vmt,
                name,
                lower_name,
                interfaces,
            });
        }
        let mut by_name = Vec::new();
        budget.allocate(&mut by_name, classes.len())?;
        for (index, class) in classes.iter().enumerate() {
            budget.work(class.lower_name.len() as u64)?;
            budget.reserve(class.lower_name.len() as u64)?;
            by_name.push((class.lower_name.clone(), index as u32));
        }
        budgeted_sort(
            &mut by_name,
            budget,
            |left: &(Vec<u8>, u32), right: &(Vec<u8>, u32)| {
                (left.0.len().min(right.0.len()) as u64).saturating_add(1)
            },
            |left, right| left.0.cmp(&right.0).then(left.1.cmp(&right.1)),
        )?;
        let marks = build_marks(image, &classes, offsets, budget)?;
        Ok(Self {
            layout,
            classes,
            by_name,
            marks,
        })
    }

    pub fn layout(&self) -> VmtLayout {
        self.layout
    }

    pub fn is_empty(&self) -> bool {
        self.classes.is_empty()
    }

    pub fn classes(&self) -> &[ClassEntry] {
        &self.classes
    }

    pub fn class(&self, vmt: Va) -> Option<&ClassEntry> {
        let index = self
            .classes
            .binary_search_by_key(&vmt, |class| class.vmt)
            .ok()?;
        self.classes.get(index)
    }

    pub fn find(&self, name: &str, budget: &mut Budget) -> Result<Vec<&ClassEntry>> {
        let lower = ascii_lowercase(name, budget)?;
        let lookup = u64::from((self.by_name.len().max(1) as u64).ilog2() + 1);
        budget.work(lookup)?;
        let start = self
            .by_name
            .partition_point(|(key, _)| key.as_slice() < lower.as_slice());
        let mut found = Vec::new();
        for &(ref key, index) in &self.by_name[start..] {
            budget.work((key.len().min(lower.len()) + 1) as u64)?;
            if key.as_slice() != lower.as_slice() {
                break;
            }
            budget.push(&mut found, &self.classes[index as usize])?;
        }
        Ok(found)
    }

    pub fn parent(
        &self,
        image: &PeView<'_>,
        imports: &ImportTable<'_>,
        vmt: Va,
        budget: &mut Budget,
    ) -> Result<Parent> {
        let offsets = self.layout.offsets();
        let Some(cell) = field_u32(image, vmt, offsets.parent, budget)? else {
            return Ok(Parent::None);
        };
        if cell == 0 {
            return Ok(Parent::None);
        }
        let cell_va = Va(u64::from(cell));
        if let Some((module, name)) = import_at(image, imports, cell_va, budget)? {
            return Ok(Parent::Imported {
                module: module.to_vec(),
                name,
            });
        }
        let Some(value) = read_u32_at(image, cell_va, budget)? else {
            return Ok(Parent::None);
        };
        let parent = Va(u64::from(value));
        if self.class(parent).is_some() {
            Ok(Parent::Local(parent))
        } else {
            Ok(Parent::None)
        }
    }

    pub fn ancestry(
        &self,
        image: &PeView<'_>,
        imports: &ImportTable<'_>,
        vmt: Va,
        budget: &mut Budget,
    ) -> Result<Ancestry> {
        let mut chain = Vec::new();
        let mut seen = HashSet::new();
        let mut current = Some(vmt);
        let mut imported = None;
        while let Some(va) = current {
            budget.work(1)?;
            budget.reserve(size_of::<Va>() as u64)?;
            if !seen.insert(va.0) {
                break;
            }
            budget.push(&mut chain, va)?;
            if chain.len() > self.classes.len() {
                break;
            }
            match self.parent(image, imports, va, budget)? {
                Parent::None => break,
                Parent::Local(parent) => current = Some(parent),
                Parent::Imported { module, name } => {
                    imported = Some((module, name));
                    break;
                }
            }
        }
        Ok((chain, imported))
    }

    pub fn published_methods(
        &self,
        image: &PeView<'_>,
        vmt: Va,
        budget: &mut Budget,
    ) -> Result<Vec<PublishedMethod>> {
        let offsets = self.layout.offsets();
        let Some(table) = field_u32(image, vmt, offsets.methods, budget)? else {
            return Ok(Vec::new());
        };
        let Some(offset) = table_offset(image, Va(u64::from(table))) else {
            return Ok(Vec::new());
        };
        let data = image.data();
        let Some(count_bytes) = data.get(offset..offset + 2) else {
            return Ok(Vec::new());
        };
        budget.work(2)?;
        let count = u16::from_le_bytes([count_bytes[0], count_bytes[1]]);
        let mut methods = Vec::new();
        let mut position = offset + 2;
        for _ in 0..count {
            let Some(head) = position.checked_add(7) else {
                break;
            };
            if head > data.len() {
                break;
            }
            budget.work(7)?;
            let size = u16::from_le_bytes([data[position], data[position + 1]]);
            let code = u32::from_le_bytes([
                data[position + 2],
                data[position + 3],
                data[position + 4],
                data[position + 5],
            ]);
            let length = data[position + 6] as usize;
            let end = head.saturating_add(length).min(data.len());
            budget.work(end.saturating_sub(head) as u64)?;
            budget.reserve(end.saturating_sub(head) as u64)?;
            let name = data[head..end].to_vec();
            budget.push(
                &mut methods,
                PublishedMethod {
                    name,
                    code: Va(u64::from(code)),
                },
            )?;
            if size < 7 {
                break;
            }
            position = position.saturating_add(size as usize);
        }
        Ok(methods)
    }

    pub fn published_fields(
        &self,
        image: &PeView<'_>,
        imports: &ImportTable<'_>,
        vmt: Va,
        budget: &mut Budget,
    ) -> Result<Vec<PublishedField>> {
        let offsets = self.layout.offsets();
        let Some(table) = field_u32(image, vmt, offsets.fields, budget)? else {
            return Ok(Vec::new());
        };
        let Some(offset) = table_offset(image, Va(u64::from(table))) else {
            return Ok(Vec::new());
        };
        let data = image.data();
        if offset.checked_add(6).is_none_or(|end| end > data.len()) {
            return Ok(Vec::new());
        }
        budget.work(6)?;
        let count = u16::from_le_bytes([data[offset], data[offset + 1]]);
        let class_table = u32::from_le_bytes([
            data[offset + 2],
            data[offset + 3],
            data[offset + 4],
            data[offset + 5],
        ]);
        let mut types = Vec::new();
        if let Some(table) = table_offset(image, Va(u64::from(class_table)))
            && let Some(count_bytes) = data.get(table..table + 2)
        {
            budget.work(2)?;
            let count = u16::from_le_bytes([count_bytes[0], count_bytes[1]]) as usize;
            let raw = data
                .get(table + 2..table + 2 + 4 * count)
                .unwrap_or(&data[table + 2..]);
            budget.work((raw.len() / 4 * 4) as u64)?;
            for raw in raw.as_chunks::<4>().0 {
                let cell = u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]);
                let name = class_name_in(self, image, imports, Va(u64::from(cell)), budget)?;
                budget.push(&mut types, name)?;
            }
        }
        let mut fields = Vec::new();
        let mut position = offset + 6;
        for _ in 0..count {
            let Some(head) = position.checked_add(7) else {
                break;
            };
            if head > data.len() {
                break;
            }
            budget.work(7)?;
            let field_offset = u32::from_le_bytes([
                data[position],
                data[position + 1],
                data[position + 2],
                data[position + 3],
            ]);
            let index = u16::from_le_bytes([data[position + 4], data[position + 5]]) as usize;
            let length = data[position + 6] as usize;
            let end = head.saturating_add(length).min(data.len());
            budget.work(end.saturating_sub(head) as u64)?;
            budget.reserve(end.saturating_sub(head) as u64)?;
            let name = data[head..end].to_vec();
            let class = match types.get(index) {
                Some(name) => {
                    budget.work(name.len() as u64)?;
                    budget.reserve(name.len() as u64)?;
                    name.clone()
                }
                None => b"?".to_vec(),
            };
            budget.push(
                &mut fields,
                PublishedField {
                    offset: field_offset,
                    name,
                    class,
                },
            )?;
            position = position.saturating_add(7 + length);
        }
        Ok(fields)
    }

    pub fn vmt_end(&self, vmt: Va) -> Option<Va> {
        let index = self.marks.partition_point(|&mark| mark < vmt.0);
        self.marks.get(index).copied().map(Va)
    }

    pub fn method_table_end(&self, methods: Va) -> Option<Va> {
        let index = self.marks.partition_point(|&mark| mark <= methods.0);
        self.marks.get(index).copied().map(Va)
    }

    pub fn virtual_slot(
        &self,
        image: &PeView<'_>,
        vmt: Va,
        offset: i32,
        budget: &mut Budget,
    ) -> Result<Option<Va>> {
        if offset <= self.layout.offsets().parent {
            return Ok(None);
        }
        if let Some(end) = self.vmt_end(vmt) {
            let slot_end = vmt
                .0
                .checked_add_signed(i64::from(offset))
                .and_then(|start| start.checked_add(4));
            if slot_end.is_none_or(|end_of_slot| end_of_slot > end.0) {
                return Ok(None);
            }
        }
        let Some(slot) = vmt.0.checked_add_signed(i64::from(offset)) else {
            return Ok(None);
        };
        let Some(target) = read_u32_at(image, Va(slot), budget)? else {
            return Ok(None);
        };
        if target == 0 {
            return Ok(None);
        }
        let target = Va(u64::from(target));
        Ok(in_code(image, target).then_some(target))
    }

    pub fn virtual_slots(
        &self,
        image: &PeView<'_>,
        vmt: Va,
        budget: &mut Budget,
    ) -> Result<Vec<(i32, Va)>> {
        let mut slots = Vec::new();
        let Some(end) = self.vmt_end(vmt) else {
            return Ok(slots);
        };
        if end.0 <= vmt.0 {
            return Ok(slots);
        }
        let bytes = end.0 - vmt.0;
        let count = bytes / 4;
        budget.work(count)?;
        let mut offset = 0i32;
        while (offset as u64) < bytes {
            if let Some(target) = self.virtual_slot(image, vmt, offset, budget)? {
                budget.push(&mut slots, (offset, target))?;
            }
            offset = offset.saturating_add(4);
        }
        Ok(slots)
    }
}

#[derive(Clone, Debug)]
pub struct EnumeratedType {
    pub va: Va,
    pub name: Vec<u8>,
    pub low: i64,
    pub high: i64,
    pub values: Option<Vec<Vec<u8>>>,
    pub base: Option<String>,
}

pub fn enumerated_types(
    image: &PeView<'_>,
    imports: &ImportTable<'_>,
    queries: &[Option<Vec<u8>>],
    budget: &mut Budget,
) -> Result<Vec<Vec<EnumeratedType>>> {
    let mut found: Vec<Vec<EnumeratedType>> = Vec::new();
    budget.allocate(&mut found, queries.len())?;
    for _ in 0..queries.len() {
        found.push(Vec::new());
    }
    let data = image.data();
    budget.work(data.len() as u64)?;
    for position in memchr_iter(TK_ENUMERATION, data) {
        let Some(&length) = data.get(position + 1) else {
            continue;
        };
        if length == 0 {
            continue;
        }
        let start = position + 2;
        let Some(end) = start.checked_add(length as usize) else {
            continue;
        };
        let Some(name) = data.get(start..end) else {
            continue;
        };
        if !qualified(name) {
            continue;
        }
        let Some(after) = end.checked_add(13) else {
            continue;
        };
        if after > data.len() {
            continue;
        }
        budget.work(13)?;
        let low = i32::from_le_bytes([data[end + 1], data[end + 2], data[end + 3], data[end + 4]]);
        let high = i32::from_le_bytes([data[end + 5], data[end + 6], data[end + 7], data[end + 8]]);
        let difference = i64::from(high) - i64::from(low);
        if !(0..MAX_ENUM_VALUES).contains(&difference) {
            continue;
        }
        let mut matches = Vec::new();
        for (index, query) in queries.iter().enumerate() {
            let Some(query) = query.as_deref() else {
                continue;
            };
            budget.work((name.len().min(query.len()) + 1) as u64)?;
            if suffix_matches(name, query) {
                budget.push(&mut matches, index)?;
            }
        }
        if matches.is_empty() {
            continue;
        }
        let Some(va) = va_at_offset(image, position as u64, budget)? else {
            continue;
        };
        let (values, base) = read_enum_body(image, imports, data, end, difference, budget)?;
        let count = difference as usize + 1;
        for index in matches {
            let mut names = Vec::new();
            if let Some(values) = &values {
                budget.allocate(&mut names, values.len())?;
                for value in values {
                    budget.work(value.len() as u64)?;
                    budget.reserve(value.len() as u64)?;
                    names.push(value.clone());
                }
            }
            let item = EnumeratedType {
                va,
                name: name.to_vec(),
                low: i64::from(low),
                high: i64::from(high),
                values: values.as_ref().map(|_| names),
                base: base.clone(),
            };
            budget.work((name.len() + count) as u64)?;
            budget.push(&mut found[index], item)?;
        }
    }
    Ok(found)
}

fn read_enum_body(
    image: &PeView<'_>,
    imports: &ImportTable<'_>,
    data: &[u8],
    end: usize,
    difference: i64,
    budget: &mut Budget,
) -> Result<EnumBody> {
    let mut values = Vec::new();
    let mut position = end + 13;
    let count = difference as usize + 1;
    let mut complete = true;
    for _ in 0..count {
        let Some(&length) = data.get(position) else {
            complete = false;
            break;
        };
        let start = position + 1;
        let Some(value_end) = start.checked_add(length as usize) else {
            complete = false;
            break;
        };
        let Some(name) = data.get(start..value_end) else {
            complete = false;
            break;
        };
        budget.work(length as u64 + 1)?;
        if length == 0 || !identifier(name) {
            complete = false;
            break;
        }
        budget.reserve(length as u64)?;
        budget.push(&mut values, name.to_vec())?;
        position = value_end;
    }
    if complete && values.len() == count {
        return Ok((Some(values), None));
    }
    let cell = u32::from_le_bytes([
        data[end + 9],
        data[end + 10],
        data[end + 11],
        data[end + 12],
    ]);
    let base = enum_base(image, imports, Va(u64::from(cell)), budget)?;
    Ok((None, base))
}

fn enum_base(
    image: &PeView<'_>,
    imports: &ImportTable<'_>,
    cell: Va,
    budget: &mut Budget,
) -> Result<Option<String>> {
    if let Some((_, name)) = import_at(image, imports, cell, budget)? {
        return Ok(Some(latin1_string(&name)));
    }
    let Some(target) = read_u32_at(image, cell, budget)? else {
        return Ok(None);
    };
    let Some(offset) = table_offset(image, Va(u64::from(target))) else {
        return Ok(None);
    };
    let data = image.data();
    if data.get(offset) != Some(&TK_ENUMERATION) {
        return Ok(None);
    }
    let Some(&length) = data.get(offset + 1) else {
        return Ok(None);
    };
    let Some(raw) = data.get(offset + 2..offset + 2 + length as usize) else {
        return Ok(None);
    };
    budget.work(raw.len() as u64)?;
    Ok(Some(decode_cp1252(raw)))
}

fn consider(
    image: &PeView<'_>,
    va: Va,
    value: u32,
    old: &mut Vec<(Va, Vec<u8>)>,
    modern: &mut Vec<(Va, Vec<u8>)>,
    budget: &mut Budget,
) -> Result<()> {
    if value == 0 {
        return Ok(());
    }
    let vmt = Va(u64::from(value));
    if va.0.checked_add(0x4C) == Some(vmt.0)
        && let Some(name) = class_name_at(image, vmt, DELPHI_2_TO_2007.name, budget)?
    {
        budget.push(old, (vmt, name))?;
    }
    if va.0.checked_add(0x58) == Some(vmt.0)
        && let Some(name) = class_name_at(image, vmt, DELPHI_2009_OR_LATER.name, budget)?
    {
        budget.push(modern, (vmt, name))?;
    }
    Ok(())
}

fn class_name_at(
    image: &PeView<'_>,
    vmt: Va,
    offset: i32,
    budget: &mut Budget,
) -> Result<Option<Vec<u8>>> {
    let Some(slot) = vmt.0.checked_add_signed(i64::from(offset)) else {
        return Ok(None);
    };
    let Some(name) = read_u32_at(image, Va(slot), budget)? else {
        return Ok(None);
    };
    ident_at(image, Va(u64::from(name)), budget)
}

fn ident_at(image: &PeView<'_>, va: Va, budget: &mut Budget) -> Result<Option<Vec<u8>>> {
    if va.0 == 0 {
        return Ok(None);
    }
    let Some(&length) = read_bytes_at(image, va, 1, budget)?.and_then(|raw| raw.first()) else {
        return Ok(None);
    };
    if length == 0 {
        return Ok(None);
    }
    let Some(raw) = read_bytes_at(image, Va(va.0 + 1), length as usize, budget)? else {
        return Ok(None);
    };
    if !raw.iter().all(|&byte| (0x21..=0x7E).contains(&byte)) {
        return Ok(None);
    }
    budget.reserve(raw.len() as u64)?;
    Ok(Some(raw.to_vec()))
}

fn sort_candidates(candidates: &mut Vec<(Va, Vec<u8>)>, budget: &mut Budget) -> Result<()> {
    budget.sort(candidates.len())?;
    candidates.sort_unstable_by_key(|left| left.0);
    let mut last: Option<Va> = None;
    candidates.retain(|(vmt, _)| {
        if last == Some(*vmt) {
            false
        } else {
            last = Some(*vmt);
            true
        }
    });
    Ok(())
}

fn read_interfaces(
    image: &PeView<'_>,
    vmt: Va,
    offsets: Offsets,
    budget: &mut Budget,
) -> Result<Vec<InterfaceEntry>> {
    let Some(table) = field_u32(image, vmt, offsets.intf, budget)? else {
        return Ok(Vec::new());
    };
    if table == 0 {
        return Ok(Vec::new());
    }
    let Some(count) = read_u32_at(image, Va(u64::from(table)), budget)? else {
        return Ok(Vec::new());
    };
    if count == 0 || count >= MAX_INTERFACE_ENTRIES {
        return Ok(Vec::new());
    }
    let mut entries = Vec::new();
    budget.allocate(&mut entries, count as usize)?;
    for index in 0..count {
        let Some(entry) = u64::from(table)
            .checked_add(4)
            .and_then(|base| base.checked_add(u64::from(index) * 28))
        else {
            break;
        };
        let Some(vtable) = read_u32_at(image, Va(entry + 16), budget)? else {
            continue;
        };
        if vtable == 0 {
            continue;
        }
        let guid = read_bytes_at(image, Va(entry), 16, budget)?.map(|raw| {
            let mut guid = [0u8; 16];
            guid.copy_from_slice(raw);
            guid
        });
        let flags = read_u32_at(image, Va(entry + 20), budget)?;
        budget.push(
            &mut entries,
            InterfaceEntry {
                guid,
                vtable: Va(u64::from(vtable)),
                flags,
            },
        )?;
    }
    Ok(entries)
}

fn build_marks(
    image: &PeView<'_>,
    classes: &[ClassEntry],
    offsets: Offsets,
    budget: &mut Budget,
) -> Result<Vec<u64>> {
    let mut marks = Vec::new();
    for class in classes {
        if let Some(cell) = class.vmt.0.checked_add_signed(i64::from(offsets.self_)) {
            budget.push(&mut marks, cell)?;
        }
        let mut offset = offsets.intf;
        while offset <= offsets.name {
            if let Some(pointer) = field_u32(image, class.vmt, offset, budget)?
                && pointer != 0
            {
                budget.push(&mut marks, u64::from(pointer))?;
            }
            offset = offset.saturating_add(4);
        }
        for interface in &class.interfaces {
            budget.push(&mut marks, interface.vtable.0)?;
        }
    }
    budget.sort(marks.len())?;
    marks.sort_unstable();
    marks.dedup();
    Ok(marks)
}

fn class_name_in(
    index: &ClassIndex,
    image: &PeView<'_>,
    imports: &ImportTable<'_>,
    cell: Va,
    budget: &mut Budget,
) -> Result<Vec<u8>> {
    if let Some((_, name)) = import_at(image, imports, cell, budget)? {
        return Ok(imported_class(&name));
    }
    let Some(value) = read_u32_at(image, cell, budget)? else {
        return Ok(b"?".to_vec());
    };
    Ok(match index.class(Va(u64::from(value))) {
        Some(class) => {
            budget.work(class.name.len() as u64)?;
            budget.reserve(class.name.len() as u64)?;
            class.name.clone()
        }
        None => b"?".to_vec(),
    })
}

fn import_at<'a>(
    image: &PeView<'_>,
    imports: &ImportTable<'a>,
    cell: Va,
    budget: &mut Budget,
) -> Result<Option<(&'a [u8], Vec<u8>)>> {
    let Some(rva) = image.va_to_rva(cell) else {
        return Ok(None);
    };
    let Some((module, import)) = imports.by_slot(rva) else {
        return Ok(None);
    };
    Ok(Some((module, import_name(import.target, budget)?)))
}

fn import_name(target: ImportTarget<'_>, budget: &mut Budget) -> Result<Vec<u8>> {
    match target {
        ImportTarget::Name { name, .. } => {
            budget.work(name.len() as u64)?;
            budget.reserve(name.len() as u64)?;
            Ok(name.to_vec())
        }
        ImportTarget::Ordinal(ordinal) => {
            let text = format!("ord{ordinal}");
            budget.work(text.len() as u64)?;
            budget.reserve(text.len() as u64)?;
            Ok(text.into_bytes())
        }
    }
}

pub(crate) fn imported_class(name: &[u8]) -> Vec<u8> {
    if name.len() >= 3 && name.first() == Some(&b'@') && name.last() == Some(&b'@') {
        let inner = &name[1..name.len() - 1];
        let parts = inner.split(|&byte| byte == b'@').collect::<Vec<_>>();
        if parts.len() >= 2 && parts.iter().all(|part| !part.is_empty()) {
            return parts[parts.len() - 1].to_vec();
        }
    }
    name.to_vec()
}

fn field_u32(image: &PeView<'_>, vmt: Va, offset: i32, budget: &mut Budget) -> Result<Option<u32>> {
    let Some(slot) = vmt.0.checked_add_signed(i64::from(offset)) else {
        return Ok(None);
    };
    read_u32_at(image, Va(slot), budget)
}

fn read_u32_at(image: &PeView<'_>, va: Va, budget: &mut Budget) -> Result<Option<u32>> {
    let Some(raw) = read_bytes_at(image, va, 4, budget)? else {
        return Ok(None);
    };
    Ok(Some(u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]])))
}

fn read_bytes_at<'a>(
    image: &PeView<'a>,
    va: Va,
    length: usize,
    budget: &mut Budget,
) -> Result<Option<&'a [u8]>> {
    let Some(offset) = table_offset(image, va) else {
        return Ok(None);
    };
    let data = image.data();
    let Some(end) = offset.checked_add(length) else {
        return Ok(None);
    };
    let Some(raw) = data.get(offset..end) else {
        return Ok(None);
    };
    budget.work(length as u64)?;
    Ok(Some(raw))
}

fn table_offset(image: &PeView<'_>, va: Va) -> Option<usize> {
    let rva = image.va_to_rva(va)?;
    let offset = match image.region(rva)? {
        AddressRegion::File { offset, .. }
        | AddressRegion::Padding {
            offset: Some(offset),
            ..
        } => offset,
        _ => return None,
    };
    usize::try_from(offset.0).ok()
}

fn va_at_offset(image: &PeView<'_>, offset: u64, budget: &mut Budget) -> Result<Option<Va>> {
    let mut result = None;
    image.visit_offset_rvas(FileOffset(offset), budget, |rva| {
        if result.is_none() {
            result = image.rva_to_va(rva);
        }
    })?;
    Ok(result)
}

fn ascii_lowercase(text: &str, budget: &mut Budget) -> Result<Vec<u8>> {
    budget.work(text.len() as u64)?;
    budget.reserve(text.len() as u64)?;
    Ok(text.bytes().map(|byte| byte.to_ascii_lowercase()).collect())
}

fn latin1_string(bytes: &[u8]) -> String {
    bytes.iter().map(|&byte| char::from(byte)).collect()
}

pub(crate) fn identifier(name: &[u8]) -> bool {
    name.first()
        .is_some_and(|byte| byte.is_ascii_alphabetic() || *byte == b'_')
        && name
            .iter()
            .all(|byte| byte.is_ascii_alphanumeric() || *byte == b'_')
}

fn qualified(name: &[u8]) -> bool {
    !name.is_empty() && name.split(|&byte| byte == b'.').all(identifier)
}

fn suffix_matches(name: &[u8], query: &[u8]) -> bool {
    if query.is_empty() || query.len() > name.len() {
        return false;
    }
    let split = name.len() - query.len();
    if !name[split..].eq_ignore_ascii_case(query) {
        return false;
    }
    split == 0 || (name[split - 1] == b'.' && qualified(&name[..split - 1]))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn imported_class_returns_the_last_segment() {
        assert_eq!(imported_class(b"@Forms@TForm@"), b"TForm");
        assert_eq!(imported_class(b"@A@B@C@"), b"C");
        assert_eq!(imported_class(b"@TForm@"), b"@TForm@");
        assert_eq!(imported_class(b"plain"), b"plain");
    }

    #[test]
    fn qualified_suffixes_respect_segment_boundaries() {
        assert!(suffix_matches(b"TOwner.TKind", b"TKind"));
        assert!(suffix_matches(b"TOwner.TKind", b"towner.tkind"));
        assert!(!suffix_matches(b"TOwner.TKind", b"Kind"));
        assert!(!suffix_matches(b"XTKind", b"TKind"));
        assert!(!suffix_matches(b"TKind", b""));
        assert!(qualified(b"TOwner.TKind"));
        assert!(!qualified(b"TOwner..TKind"));
    }

    #[test]
    fn identifiers_are_ascii_only() {
        assert!(identifier(b"kFirst"));
        assert!(identifier(b"_x1"));
        assert!(!identifier(b"1x"));
        assert!(!identifier(b"x-y"));
    }
}
