//! Delphi VMT and RTTI structures.
//!
//! The reader interprets the on-disk layout only. Metadata queries, ancestry
//! and table reads work on the same borrowed image view, and presentation
//! stays in the command layer.

use std::collections::HashSet;
use std::mem::size_of;

use memchr::memchr_iter;
use object::pe;

use crate::cfg::search_work;
use crate::hash_bytes::charge_growth;
use crate::sorting::{sort_by_key, sort_moving_by_key};
use crate::strings::{budgeted_sort, decode_cp1252, for_each_section_bytes, in_code};
use crate::symbols::{
    ImportSlot, ImportTable, ImportTarget, Relocations, TableIssue, TableState, TableStatus,
};
use crate::{Budget, Error, FileOffset, ImageId, PeView, Result, Rva, Va};

const TK_ENUMERATION: u8 = 3;
const TK_INTERFACE: u8 = 15;
const MAX_ORD_TYPE: u8 = 5;
const MAX_ENUM_VALUES: i64 = 4096;
const MAX_INTERFACE_ENTRIES: u32 = 64;
/// An entry of an interface table, as the file has it.
type InterfaceRecord = [u8; 28];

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
    size: i32,
    parent: i32,
}

const DELPHI_2_TO_2007: Offsets = Offsets {
    self_: -0x4C,
    intf: -0x48,
    fields: -0x38,
    methods: -0x34,
    name: -0x2C,
    size: -0x28,
    parent: -0x24,
};

const DELPHI_2009_OR_LATER: Offsets = Offsets {
    self_: -0x58,
    intf: -0x54,
    fields: -0x44,
    methods: -0x40,
    name: -0x38,
    size: -0x34,
    parent: -0x30,
};

impl VmtLayout {
    /// Where a class has its own address, from there.
    pub(crate) fn own_offset(self) -> i32 {
        self.offsets().self_
    }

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
    /// `None` when the entry holds only zeros, as for an interface that was
    /// declared without a GUID.
    pub guid: Option<[u8; 16]>,
    pub vtable: Va,
    /// Offset in the instance of the pointer to `vtable`, as the file has it
    /// and not checked against the size of the instance. The stubs of the
    /// table take it back from the receiver, except those of an interface that
    /// the class delegates to a field.
    pub ioffset: u32,
    /// What gives the interface when it is not the pointer in the instance.
    /// Zero, a field (0xFF in the high byte), a virtual method (0xFE) or the
    /// address of a method.
    pub getter: u32,
}

#[derive(Clone, Debug)]
pub struct ClassEntry {
    pub vmt: Va,
    pub name: Vec<u8>,
    lower_name: Vec<u8>,
    interfaces: Vec<InterfaceEntry>,
    interface_status: TableStatus,
}

impl ClassEntry {
    pub fn interfaces(&self) -> &[InterfaceEntry] {
        &self.interfaces
    }

    pub fn interface_status(&self) -> &TableStatus {
        &self.interface_status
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
    /// Zero when the class table of the record does not give one.
    class_cell: u32,
    pub name: Vec<u8>,
    pub class: Vec<u8>,
}

impl PublishedField {
    /// The cell that names the class of the field, which is its identity.
    /// `class` is only its name, and two classes can share it.
    pub fn class_cell(&self) -> Option<Va> {
        (self.class_cell != 0).then_some(Va(u64::from(self.class_cell)))
    }
}

pub struct MethodTable {
    pub methods: Vec<PublishedMethod>,
    pub status: TableStatus,
}

pub struct FieldTable {
    pub fields: Vec<PublishedField>,
    pub status: TableStatus,
    pub class_status: TableStatus,
}

pub struct ClassAncestry {
    pub chain: Vec<Va>,
    pub imported: Option<ImportedParent>,
    pub status: TableStatus,
}

pub enum Parent {
    None,
    Local(Va),
    Imported { module: Vec<u8>, name: Vec<u8> },
    Invalid,
}

pub type ImportedParent = (Vec<u8>, Vec<u8>);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CandidateSource {
    Relocations,
    AlignedDwords,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MethodTarget {
    /// A plausible byte in a mapped executable section, not a confirmed function start.
    Code,
    /// Inside the declared executable extent but not backed by file bytes.
    UnbackedCode,
    ImportSlot,
    OutsideCode,
}

pub struct ClassIndex {
    image_id: ImageId,
    layout: VmtLayout,
    /// Whether as many classes fit one layout as the other.
    tied: bool,
    classes: Vec<ClassEntry>,
    /// The names of the classes that are not in `classes`, as they have
    /// letters outside ASCII.
    unread: Vec<Vec<u8>>,
    by_name: Vec<(Vec<u8>, u32)>,
    marks: Vec<u64>,
    source: CandidateSource,
    relocation_state: TableState,
    relocation_issues: Vec<(TableIssue, u64)>,
}

impl ClassIndex {
    pub fn discover<'a>(image: &PeView<'a>, budget: &mut Budget) -> Result<Self> {
        // The reads of the scan and of each class pay for their searches here,
        // and `read_span` for the bytes alone.
        let section_work = section_work(image);
        let mut old = Vec::new();
        let mut modern = Vec::new();
        // The part of the image that held the last address relocated. Those of
        // a table are neighbours, so one search serves many of them, and one
        // out of it pays for another.
        let mut part: (Rva, &'a [u8]) = (Rva(0), &[]);
        let (source, relocation_state, relocation_issues) =
            match image.directory(pe::IMAGE_DIRECTORY_ENTRY_BASERELOC) {
                Ok(None) => (
                    CandidateSource::AlignedDwords,
                    TableState::Absent,
                    Vec::new(),
                ),
                Ok(Some(_)) => {
                    let status = Relocations::scan_highlow(image, budget, |budget, patched| {
                        let rva = patched.rva;
                        let from = |(first, bytes): (Rva, &'a [u8])| {
                            let at = rva.0.checked_sub(first.0)?;
                            bytes.get(at as usize..).filter(|rest| !rest.is_empty())
                        };
                        let mut rest = from(part);
                        if rest.is_none() {
                            budget.work(section_work)?;
                            part = image.mapped_part(rva).unwrap_or((Rva(0), &[]));
                            rest = from(part);
                        }
                        let Some(raw) = rest.and_then(|rest| rest.first_chunk::<4>()) else {
                            return Ok(());
                        };
                        budget.work(raw.len() as u64)?;
                        let va = Va(image.image_base().0 + u64::from(rva.0));
                        let value = u32::from_le_bytes(*raw);
                        consider(image, va, value, &mut old, &mut modern, budget)
                    })?;
                    let mut issues = Vec::new();
                    for issue in status.issues() {
                        budget.push(&mut issues, issue)?;
                    }
                    (CandidateSource::Relocations, status.state(), issues)
                }
                Err(Error::Malformed(_)) => {
                    let mut issues = Vec::new();
                    budget.push(&mut issues, (TableIssue::Directory, 1))?;
                    (CandidateSource::Relocations, TableState::Invalid, issues)
                }
                Err(err) => return Err(err),
            };
        if source == CandidateSource::AlignedDwords {
            budget.work(section_work * image.sections().len() as u64)?;
            for_each_section_bytes(image, false, budget, |budget, va0, bytes| {
                let len = bytes.len() & !3;
                if len == 0 {
                    return Ok(());
                }
                budget.work((len / 4) as u64)?;
                for (index, raw) in bytes[..len].as_chunks::<4>().0.iter().enumerate() {
                    let value = u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]);
                    let va = Va(va0.0 + (index as u64) * 4);
                    consider(image, va, value, &mut old, &mut modern, budget)?;
                }
                Ok(())
            })?;
        }
        sort_candidates(&mut old, budget)?;
        sort_candidates(&mut modern, budget)?;
        let tied = old.len() == modern.len();
        let (layout, candidates) = if old.len() >= modern.len() {
            (VmtLayout::Delphi2To2007, old)
        } else {
            (VmtLayout::Delphi2009OrLater, modern)
        };
        let offsets = layout.offsets();
        let mut classes = Vec::new();
        let mut unread = Vec::new();
        budget.allocate(&mut classes, candidates.len())?;
        for (vmt, name) in candidates {
            if !name.is_ascii() {
                budget.push(&mut unread, name)?;
                continue;
            }
            // The three reads of its interfaces and the eight fields of its
            // structure that `build_marks` reads.
            budget.work(11 * section_work)?;
            let (interfaces, interface_status) = read_interfaces(image, vmt, offsets, budget)?;
            budget.work(name.len() as u64)?;
            budget.reserve(name.len() as u64)?;
            let lower_name = name.to_ascii_lowercase();
            budget.work(lower_name.len() as u64)?;
            budget.reserve(lower_name.len() as u64)?;
            classes.push(ClassEntry {
                vmt,
                name,
                lower_name,
                interfaces,
                interface_status,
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
            image_id: image.id(),
            layout,
            tied,
            classes,
            unread,
            by_name,
            marks,
            source,
            relocation_state,
            relocation_issues,
        })
    }

    /// How many classes the index leaves out for the letters outside ASCII of
    /// their names. With `wanted`, only those with one of these names, in any
    /// case.
    pub fn unread(&self, wanted: &[String], budget: &mut Budget) -> Result<u64> {
        let mut count = 0;
        for name in &self.unread {
            let mut counts = wanted.is_empty();
            for wanted in wanted {
                counts |= foreign_suffix(name, wanted.as_bytes(), budget)? == Some(true);
            }
            count += u64::from(counts);
        }
        Ok(count)
    }

    pub(crate) fn image_id(&self) -> ImageId {
        self.image_id
    }

    pub fn source(&self) -> CandidateSource {
        self.source
    }

    pub fn relocation_state(&self) -> TableState {
        self.relocation_state
    }

    pub fn relocation_issues(&self) -> &[(TableIssue, u64)] {
        &self.relocation_issues
    }

    pub fn layout(&self) -> VmtLayout {
        self.layout
    }

    /// The layout, `None` when as many classes fit one as the other, which
    /// includes an image without classes.
    pub(crate) fn settled_layout(&self) -> Option<VmtLayout> {
        (!self.tied).then_some(self.layout)
    }

    pub fn is_empty(&self) -> bool {
        self.classes.is_empty()
    }

    pub fn classes(&self) -> &[ClassEntry] {
        &self.classes
    }

    pub fn class(&self, vmt: Va) -> Option<&ClassEntry> {
        self.classes.get(self.position(vmt)?)
    }

    /// Where the class at `vmt` is in [`ClassIndex::classes`]. The search is
    /// not charged by the index.
    pub(crate) fn position(&self, vmt: Va) -> Option<usize> {
        self.classes
            .binary_search_by_key(&vmt, |class| {
                crate::look();
                class.vmt
            })
            .ok()
    }

    /// Visits the field for the parent of each structure of `image` with the
    /// shape of a class that the index does not have. The index takes one
    /// layout for the whole image and only names of printable ASCII, and it
    /// looks only at the addresses relocated or, without relocations, at
    /// aligned dwords. A candidate here has either layout, any name and any
    /// address, since an image that loads at its own base runs without the
    /// relocation of a class. It is not necessarily a class.
    pub(crate) fn visit_unseen(
        &self,
        image: &PeView<'_>,
        budget: &mut Budget,
        mut visit: impl FnMut(&mut Budget, Va) -> Result<()>,
    ) -> Result<()> {
        const LAYOUTS: [VmtLayout; 2] = [VmtLayout::Delphi2To2007, VmtLayout::Delphi2009OrLater];
        let section_work = section_work(image);
        let index_work = search_work(self.classes.len());
        let mut consider = |budget: &mut Budget, va: Va, value: u32| -> Result<()> {
            let vmt = Va(u64::from(value));
            for layout in LAYOUTS {
                let offsets = layout.offsets();
                let at = |offset: i32| vmt.0.checked_add_signed(i64::from(offset)).map(Va);
                if at(offsets.self_) != Some(va) {
                    continue;
                }
                budget.work(index_work)?;
                if layout == self.layout && self.position(vmt).is_some() {
                    continue;
                }
                // The sections of the field for its name and of the name.
                // Each part of a class is read alone, since two sections side
                // by side can share one.
                budget.work(2 * section_work)?;
                if has_name(image, vmt, offsets.name, budget)?
                    && let Some(field) = at(offsets.parent)
                {
                    visit(budget, field)?;
                }
            }
            Ok(())
        };
        budget.work(1 + image.sections().len() as u64)?;
        let before = LAYOUTS.map(|layout| u64::from(layout.offsets().self_.unsigned_abs()));
        for (first, bytes) in image.mapped_parts() {
            budget.work(bytes.len() as u64)?;
            let first = image.image_base().0 + u64::from(first.0);
            for (at, raw) in bytes.array_windows::<4>().enumerate() {
                crate::look();
                let va = Va(first + at as u64);
                let value = u32::from_le_bytes(*raw);
                // Every byte gets here, and almost none is at the right distance
                // before the address that it starts.
                let distance = u64::from(value).wrapping_sub(va.0);
                if distance == before[0] || distance == before[1] {
                    consider(budget, va, value)?;
                }
            }
        }
        Ok(())
    }

    /// Whether the scan read every pointer that can mark a class. Damaged
    /// relocations hide some of them.
    pub(crate) fn is_complete(&self) -> bool {
        matches!(
            self.relocation_state,
            TableState::Absent | TableState::Complete
        )
    }

    pub fn find(&self, name: &str, budget: &mut Budget) -> Result<Vec<&ClassEntry>> {
        let lower = ascii_lowercase(name, budget)?;
        let mut low = 0usize;
        let mut high = self.by_name.len();
        while low < high {
            let middle = low + (high - low) / 2;
            let key = &self.by_name[middle].0;
            budget.work((key.len().min(lower.len()) + 1) as u64)?;
            if key.as_slice() < lower.as_slice() {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        let mut found = Vec::new();
        for &(ref key, index) in &self.by_name[low..] {
            budget.work((key.len().min(lower.len()) + 1) as u64)?;
            if key.as_slice() != lower.as_slice() {
                break;
            }
            budget.work(1)?;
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
        Ok(self.parent_detail(image, imports, vmt, budget)?.0)
    }

    fn parent_detail(
        &self,
        image: &PeView<'_>,
        imports: &ImportTable<'_>,
        vmt: Va,
        budget: &mut Budget,
    ) -> Result<(Parent, bool)> {
        let offsets = self.layout.offsets();
        let Some(cell) = field_u32(image, vmt, offsets.parent, budget)? else {
            return Ok((Parent::Invalid, false));
        };
        if cell == 0 {
            return Ok((Parent::None, true));
        }
        let cell_va = Va(u64::from(cell));
        if let Some((module, name)) = import_at(image, imports, cell_va, budget)? {
            budget.work(module.len() as u64)?;
            budget.reserve(module.len() as u64)?;
            return Ok((
                Parent::Imported {
                    module: module.to_vec(),
                    name,
                },
                true,
            ));
        }
        let Some(value) = read_u32_at(image, cell_va, budget)? else {
            return Ok((Parent::Invalid, false));
        };
        let parent = Va(u64::from(value));
        if self.class(parent).is_some() {
            Ok((Parent::Local(parent), true))
        } else {
            Ok((Parent::Invalid, false))
        }
    }

    pub fn ancestry(
        &self,
        image: &PeView<'_>,
        imports: &ImportTable<'_>,
        vmt: Va,
        budget: &mut Budget,
    ) -> Result<ClassAncestry> {
        let mut status = TableStatus::new();
        status.present();
        let mut chain = Vec::new();
        let mut seen = HashSet::new();
        let mut current = Some(vmt);
        let mut imported = None;
        while let Some(va) = current {
            budget.work(1)?;
            reserve_one(&mut seen, budget)?;
            if !seen.insert(va.0) {
                status.damage(TableIssue::Ancestry);
                break;
            }
            budget.push(&mut chain, va)?;
            if chain.len() > self.classes.len() {
                status.damage(TableIssue::Ancestry);
                break;
            }
            let (parent, complete) = self.parent_detail(image, imports, va, budget)?;
            if !complete {
                status.damage(TableIssue::Ancestry);
                break;
            }
            match parent {
                Parent::None => break,
                Parent::Invalid => {
                    status.damage(TableIssue::Ancestry);
                    break;
                }
                Parent::Local(parent) => current = Some(parent),
                Parent::Imported { module, name } => {
                    imported = Some((module, name));
                    break;
                }
            }
        }
        status.finish(!chain.is_empty());
        Ok(ClassAncestry {
            chain,
            imported,
            status,
        })
    }

    /// The table of methods of the class at `vmt`, 0 without one. `None` in the
    /// layout that has no second part in it.
    pub(crate) fn method_table(
        &self,
        image: &PeView<'_>,
        vmt: Va,
        budget: &mut Budget,
    ) -> Result<Option<u32>> {
        if self.layout == VmtLayout::Delphi2To2007 {
            return Ok(None);
        }
        field_u32(image, vmt, self.layout.offsets().methods, budget)
    }

    pub fn published_methods(
        &self,
        image: &PeView<'_>,
        vmt: Va,
        budget: &mut Budget,
    ) -> Result<MethodTable> {
        let mut status = TableStatus::new();
        let offsets = self.layout.offsets();
        let Some(table) = field_u32(image, vmt, offsets.methods, budget)? else {
            status.damage(TableIssue::MethodTable);
            return Ok(MethodTable {
                methods: Vec::new(),
                status,
            });
        };
        if table == 0 {
            return Ok(MethodTable {
                methods: Vec::new(),
                status,
            });
        }
        status.present();
        let table = Va(u64::from(table));
        let Some(count_bytes) = read_span(image, table, 2, budget)? else {
            status.damage(TableIssue::MethodTable);
            return Ok(MethodTable {
                methods: Vec::new(),
                status,
            });
        };
        let count = u16::from_le_bytes([count_bytes[0], count_bytes[1]]);
        let mut methods = Vec::new();
        let mut position = table.0.checked_add(2);
        for _ in 0..count {
            let Some(at) = position else {
                status.damage(TableIssue::MethodTable);
                break;
            };
            if !same_region(image, table, Va(at)) {
                status.damage(TableIssue::MethodTable);
                break;
            }
            let Some(header) = read_span(image, Va(at), 7, budget)? else {
                status.damage(TableIssue::MethodTable);
                break;
            };
            let size = u16::from_le_bytes([header[0], header[1]]);
            let name_length = header[6] as usize;
            let Some(needed) = 7usize.checked_add(name_length) else {
                status.damage(TableIssue::MethodTable);
                break;
            };
            if (size as usize) < needed {
                status.damage(TableIssue::MethodTable);
                break;
            }
            let Some(record) = read_span(image, Va(at), size as usize, budget)? else {
                status.damage(TableIssue::MethodTable);
                break;
            };
            let code = u32::from_le_bytes([record[2], record[3], record[4], record[5]]);
            budget.work(name_length as u64)?;
            budget.reserve(name_length as u64)?;
            let name = record[7..needed].to_vec();
            budget.push(
                &mut methods,
                PublishedMethod {
                    name,
                    code: Va(u64::from(code)),
                },
            )?;
            position = at.checked_add(size as u64);
        }
        status.finish(!methods.is_empty());
        Ok(MethodTable { methods, status })
    }

    pub fn published_fields(
        &self,
        image: &PeView<'_>,
        imports: &ImportTable<'_>,
        vmt: Va,
        budget: &mut Budget,
    ) -> Result<FieldTable> {
        let mut status = TableStatus::new();
        let mut class_status = TableStatus::new();
        let offsets = self.layout.offsets();
        let Some(table) = field_u32(image, vmt, offsets.fields, budget)? else {
            status.damage(TableIssue::FieldTable);
            return Ok(FieldTable {
                fields: Vec::new(),
                status,
                class_status,
            });
        };
        if table == 0 {
            return Ok(FieldTable {
                fields: Vec::new(),
                status,
                class_status,
            });
        }
        status.present();
        let table = Va(u64::from(table));
        let Some(header) = read_span(image, table, 6, budget)? else {
            status.damage(TableIssue::FieldTable);
            return Ok(FieldTable {
                fields: Vec::new(),
                status,
                class_status,
            });
        };
        let count = u16::from_le_bytes([header[0], header[1]]);
        let class_table = u32::from_le_bytes([header[2], header[3], header[4], header[5]]);
        let mut cells: &[[u8; 4]] = &[];
        let mut types = Vec::new();
        if class_table != 0 {
            class_status.present();
            let class_table = Va(u64::from(class_table));
            if let Some(count_bytes) = read_span(image, class_table, 2, budget)? {
                let type_count = u16::from_le_bytes([count_bytes[0], count_bytes[1]]) as usize;
                if let Some(total) = type_count
                    .checked_mul(4)
                    .and_then(|value| value.checked_add(2))
                    && let Some(raw) = read_span(image, class_table, total, budget)?
                {
                    cells = raw[2..].as_chunks::<4>().0;
                    for &cell in cells {
                        let cell = u32::from_le_bytes(cell);
                        let name =
                            match class_name_in(self, image, imports, Va(u64::from(cell)), budget)?
                            {
                                ClassName::Resolved(name) => name,
                                ClassName::Unknown => b"?".to_vec(),
                                ClassName::Corrupt => {
                                    class_status.damage(TableIssue::FieldClassTable);
                                    b"?".to_vec()
                                }
                            };
                        budget.push(&mut types, name)?;
                    }
                } else {
                    class_status.damage(TableIssue::FieldClassTable);
                }
            } else {
                class_status.damage(TableIssue::FieldClassTable);
            }
        }
        let mut fields = Vec::new();
        let mut position = table.0.checked_add(6);
        for _ in 0..count {
            let Some(at) = position else {
                status.damage(TableIssue::FieldTable);
                break;
            };
            if !same_region(image, table, Va(at)) {
                status.damage(TableIssue::FieldTable);
                break;
            }
            let Some(field_header) = read_span(image, Va(at), 7, budget)? else {
                status.damage(TableIssue::FieldTable);
                break;
            };
            let field_offset = u32::from_le_bytes([
                field_header[0],
                field_header[1],
                field_header[2],
                field_header[3],
            ]);
            let index = u16::from_le_bytes([field_header[4], field_header[5]]) as usize;
            let name_length = field_header[6] as usize;
            let Some(needed) = 7usize.checked_add(name_length) else {
                status.damage(TableIssue::FieldTable);
                break;
            };
            let Some(record) = read_span(image, Va(at), needed, budget)? else {
                status.damage(TableIssue::FieldTable);
                break;
            };
            budget.work(name_length as u64)?;
            budget.reserve(name_length as u64)?;
            let name = record[7..needed].to_vec();
            let class = match types.get(index) {
                Some(name) => {
                    budget.work(name.len() as u64)?;
                    budget.reserve(name.len() as u64)?;
                    name.clone()
                }
                None => {
                    class_status.damage(TableIssue::FieldClassTable);
                    b"?".to_vec()
                }
            };
            budget.push(
                &mut fields,
                PublishedField {
                    offset: field_offset,
                    class_cell: cells.get(index).map_or(0, |&cell| u32::from_le_bytes(cell)),
                    name,
                    class,
                },
            )?;
            position = at.checked_add(needed as u64);
        }
        status.finish(!fields.is_empty());
        class_status.finish(!types.is_empty());
        Ok(FieldTable {
            fields,
            status,
            class_status,
        })
    }

    pub fn parent_offset(&self) -> i32 {
        self.layout.offsets().parent
    }

    /// Offset from a VMT to the size of an instance.
    pub(crate) fn size_offset(&self) -> i32 {
        self.layout.offsets().size
    }

    /// Offset from a VMT to the first field of its structure.
    pub(crate) fn self_offset(&self) -> i32 {
        self.layout.offsets().self_
    }

    /// Whether a structure of the class at `vmt` starts at `at`.
    pub(crate) fn has_structure(
        &self,
        image: &PeView<'_>,
        vmt: Va,
        at: Va,
        budget: &mut Budget,
    ) -> Result<bool> {
        let offsets = self.layout.offsets();
        // One read of every field.
        budget.work(section_work(image))?;
        let Some(first) = vmt.0.checked_add_signed(i64::from(offsets.intf)) else {
            return Ok(false);
        };
        let length = (offsets.name - offsets.intf) as usize + 4;
        let fields = read_span(image, Va(first), length, budget)?;
        Ok(fields.is_some_and(|fields| {
            let (fields, _) = fields.as_chunks();
            fields
                .iter()
                .any(|&field| u64::from(u32::from_le_bytes(field)) == at.0)
        }))
    }

    /// Structures that the end of a table is searched among.
    pub(crate) fn mark_count(&self) -> usize {
        self.marks.len()
    }

    pub fn vmt_end(&self, vmt: Va) -> Option<Va> {
        let index = self.marks.partition_point(|&mark| {
            crate::look();
            mark < vmt.0
        });
        self.marks.get(index).copied().map(Va)
    }

    pub fn method_table_end(&self, methods: Va) -> Option<Va> {
        let index = self.marks.partition_point(|&mark| {
            crate::look();
            mark <= methods.0
        });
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
        if !same_region(image, vmt, Va(slot)) {
            return Ok(None);
        }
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
pub enum EnumValues {
    Names(Vec<Vec<u8>>),
    Subrange(String),
    ExternalSubrange(String),
    Unrecovered,
}

#[derive(Clone, Debug)]
pub struct EnumeratedType {
    pub va: Va,
    pub name: Vec<u8>,
    pub low: i64,
    pub high: i64,
    pub values: EnumValues,
}

#[derive(Debug, Default)]
pub struct EnumScan {
    pub types: Vec<Vec<EnumeratedType>>,
    pub ambiguous: u64,
    pub unmapped: u64,
    pub unrecovered: u64,
    /// Types that a query names and that have letters outside ASCII.
    pub unread: u64,
}

/// Finds the enumerated types that `queries` name in UTF-8. Only a type whose
/// name is ASCII is read, and the others are counted.
pub fn enumerated_types(
    image: &PeView<'_>,
    imports: &ImportTable<'_>,
    queries: &[Vec<u8>],
    budget: &mut Budget,
) -> Result<EnumScan> {
    let mut scan = EnumScan::default();
    budget.allocate(&mut scan.types, queries.len())?;
    for _ in 0..queries.len() {
        scan.types.push(Vec::new());
    }
    let data = image.data();
    // The records of the image, and those of the bytes that no section has.
    let mut inside: Vec<&[u8]> = Vec::new();
    let mut outside: Vec<&[u8]> = Vec::new();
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
        budget.work(name.len() as u64)?;
        let read = qualified(name);
        if !read && name.is_ascii() {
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
        let ord_type = data[end];
        if ord_type > MAX_ORD_TYPE {
            continue;
        }
        let difference = i64::from(high) - i64::from(low);
        if !(0..MAX_ENUM_VALUES).contains(&difference) {
            continue;
        }
        // Most bytes that look like a type have no such numbers, so the letters
        // of their names are not looked at.
        if !read && !foreign(name, budget)? {
            continue;
        }
        let mut matches = Vec::new();
        for (index, query) in queries.iter().enumerate() {
            budget.work((name.len().min(query.len()) + 1) as u64)?;
            let found = if read {
                suffix_matches(name, query)
            } else {
                foreign_suffix(name, query, budget)?.is_some()
            };
            if found {
                budget.push(&mut matches, index)?;
            }
        }
        if matches.is_empty() {
            continue;
        }
        if !read {
            scan.unread = scan.unread.saturating_add(1);
            continue;
        }
        let count = difference as usize + 1;
        let (values_complete, values_end) = scan_enum_values(data, after, count, budget)?;
        let total_length = if values_complete {
            values_end - position
        } else {
            after - position
        };
        let Ok(total_length) = u32::try_from(total_length) else {
            continue;
        };
        let rva = match mapping_for_offset(image, position as u64, budget)? {
            OffsetMapping::Single(rva) => rva,
            OffsetMapping::Ambiguous => {
                scan.ambiguous = scan.ambiguous.saturating_add(1);
                continue;
            }
            OffsetMapping::Unmapped => {
                budget.push(&mut outside, &data[position..][..total_length as usize])?;
                continue;
            }
        };
        let span = match image.read(rva, total_length, budget) {
            Ok(span) => span,
            Err(Error::Malformed(_)) => {
                scan.unmapped = scan.unmapped.saturating_add(1);
                continue;
            }
            Err(err) => return Err(err),
        };
        let Some(va) = image.rva_to_va(rva) else {
            scan.unmapped = scan.unmapped.saturating_add(1);
            continue;
        };
        budget.push(&mut inside, span)?;
        let values = if values_complete {
            EnumValues::Names(enum_value_names(span, after - position, count, budget)?)
        } else {
            match enum_base(
                image,
                imports,
                span,
                end - position,
                va,
                ord_type,
                i64::from(low),
                i64::from(high),
                budget,
            )? {
                Some(EnumBase::Local(base)) => EnumValues::Subrange(base),
                Some(EnumBase::External(base)) => EnumValues::ExternalSubrange(base),
                None => {
                    scan.unrecovered = scan.unrecovered.saturating_add(1);
                    EnumValues::Unrecovered
                }
            }
        };
        for index in matches {
            budget.work(name.len() as u64)?;
            budget.reserve(name.len() as u64)?;
            let item = EnumeratedType {
                va,
                name: name.to_vec(),
                low: i64::from(low),
                high: i64::from(high),
                values: clone_enum_values(&values, budget)?,
            };
            budget.work(1)?;
            budget.push(&mut scan.types[index], item)?;
        }
    }
    // The copy of a program after itself says nothing that the image does not.
    if outside.is_empty() {
        return Ok(scan);
    }
    // The set has its whole table from the start, so each record is read once
    // for its hash and once for the one that is equal to it.
    budget.reserve(crate::hash_bytes::table_bytes::<&[u8]>(inside.len()))?;
    let mut known = HashSet::with_capacity(inside.len());
    for record in inside {
        budget.work(2 * (record.len() as u64 + 1))?;
        known.insert(record);
    }
    for record in outside {
        budget.work(2 * (record.len() as u64 + 1))?;
        if !known.contains(record) {
            scan.unmapped = scan.unmapped.saturating_add(1);
        }
    }
    Ok(scan)
}

fn scan_enum_values(
    data: &[u8],
    start: usize,
    count: usize,
    budget: &mut Budget,
) -> Result<(bool, usize)> {
    let mut position = start;
    for _ in 0..count {
        let Some(&length) = data.get(position) else {
            return Ok((false, start));
        };
        let Some(end) = position.checked_add(1 + length as usize) else {
            return Ok((false, start));
        };
        let Some(name) = data.get(position + 1..end) else {
            return Ok((false, start));
        };
        budget.work(length as u64 + 1)?;
        if length == 0 || !identifier(name) {
            return Ok((false, start));
        }
        position = end;
    }
    Ok((true, position))
}

fn enum_value_names(
    span: &[u8],
    start: usize,
    count: usize,
    budget: &mut Budget,
) -> Result<Vec<Vec<u8>>> {
    let mut values = Vec::new();
    let mut position = start;
    for _ in 0..count {
        let length = span[position] as usize;
        let start = position + 1;
        let end = start + length;
        budget.work(length as u64)?;
        budget.reserve(length as u64)?;
        budget.push(&mut values, span[start..end].to_vec())?;
        position = end;
    }
    Ok(values)
}

fn clone_enum_values(values: &EnumValues, budget: &mut Budget) -> Result<EnumValues> {
    Ok(match values {
        EnumValues::Names(names) => {
            let mut cloned = Vec::new();
            budget.allocate(&mut cloned, names.len())?;
            for name in names {
                budget.work(name.len() as u64)?;
                budget.reserve(name.len() as u64)?;
                cloned.push(name.clone());
            }
            EnumValues::Names(cloned)
        }
        EnumValues::Subrange(base) => {
            budget.work(base.len() as u64)?;
            budget.reserve(base.len() as u64)?;
            EnumValues::Subrange(base.clone())
        }
        EnumValues::ExternalSubrange(base) => {
            budget.work(base.len() as u64)?;
            budget.reserve(base.len() as u64)?;
            EnumValues::ExternalSubrange(base.clone())
        }
        EnumValues::Unrecovered => EnumValues::Unrecovered,
    })
}

enum EnumBase {
    Local(String),
    External(String),
}

fn enum_names_valid(
    image: &PeView<'_>,
    target: Va,
    start: usize,
    count: usize,
    budget: &mut Budget,
) -> Result<bool> {
    let mut offset = start;
    for _ in 0..count {
        let Some(va) = target.0.checked_add(offset as u64) else {
            return Ok(false);
        };
        if !same_region(image, target, Va(va)) {
            return Ok(false);
        }
        let Some(header) = read_span(image, Va(va), 1, budget)? else {
            return Ok(false);
        };
        let length = header[0] as usize;
        if length == 0 {
            return Ok(false);
        }
        let Some(raw) = read_span(image, Va(va), 1 + length, budget)? else {
            return Ok(false);
        };
        if !identifier(&raw[1..]) {
            return Ok(false);
        }
        offset = offset.saturating_add(1 + length);
    }
    Ok(true)
}

#[allow(clippy::too_many_arguments)]
fn enum_base(
    image: &PeView<'_>,
    imports: &ImportTable<'_>,
    span: &[u8],
    end: usize,
    candidate: Va,
    candidate_ord_type: u8,
    candidate_low: i64,
    candidate_high: i64,
    budget: &mut Budget,
) -> Result<Option<EnumBase>> {
    let cell = u32::from_le_bytes([
        span[end + 9],
        span[end + 10],
        span[end + 11],
        span[end + 12],
    ]);
    let cell = Va(u64::from(cell));
    if let Some((_, name)) = import_at(image, imports, cell, budget)? {
        return Ok(Some(EnumBase::External(latin1_string(&name, budget)?)));
    }
    let Some(target) = read_u32_at(image, cell, budget)? else {
        return Ok(None);
    };
    let target = Va(u64::from(target));
    if target == candidate {
        return Ok(None);
    }
    let Some(bytes) = read_span(image, target, 2, budget)? else {
        return Ok(None);
    };
    if bytes[0] != TK_ENUMERATION {
        return Ok(None);
    }
    let length = bytes[1] as usize;
    if length == 0 {
        return Ok(None);
    }
    let Some(total) = 2usize
        .checked_add(length)
        .and_then(|value| value.checked_add(13))
    else {
        return Ok(None);
    };
    let Some(header) = read_span(image, target, total, budget)? else {
        return Ok(None);
    };
    let name = &header[2..2 + length];
    budget.work(name.len() as u64)?;
    if !qualified(name) {
        return Ok(None);
    }
    let base_end = 2 + length;
    let base_ord_type = header[base_end];
    if base_ord_type > MAX_ORD_TYPE || base_ord_type != candidate_ord_type {
        return Ok(None);
    }
    let base_low = i64::from(i32::from_le_bytes([
        header[base_end + 1],
        header[base_end + 2],
        header[base_end + 3],
        header[base_end + 4],
    ]));
    let base_high = i64::from(i32::from_le_bytes([
        header[base_end + 5],
        header[base_end + 6],
        header[base_end + 7],
        header[base_end + 8],
    ]));
    let base_difference = base_high - base_low;
    if !(0..MAX_ENUM_VALUES).contains(&base_difference)
        || candidate_low < base_low
        || candidate_high > base_high
    {
        return Ok(None);
    }
    let names_start = base_end
        .checked_add(13)
        .ok_or(Error::Overflow("enum base names"))?;
    if !enum_names_valid(
        image,
        target,
        names_start,
        base_difference as usize + 1,
        budget,
    )? {
        return Ok(None);
    }
    budget.reserve((name.len() as u64).saturating_mul(3))?;
    Ok(Some(EnumBase::Local(decode_cp1252(name))))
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
    let distance = vmt.0.checked_sub(va.0);
    if !matches!(distance, Some(0x4C | 0x58)) {
        return Ok(());
    }
    // The structure, the field for its name, the length of the name and the
    // name.
    budget.work(4 * section_work(image))?;
    if distance == Some(0x4C)
        && vmt_header_valid(image, vmt, DELPHI_2_TO_2007, budget)?
        && let Some(name) = class_name_at(image, vmt, DELPHI_2_TO_2007.name, budget)?
    {
        budget.push(old, (vmt, name))?;
    }
    if distance == Some(0x58)
        && vmt_header_valid(image, vmt, DELPHI_2009_OR_LATER, budget)?
        && let Some(name) = class_name_at(image, vmt, DELPHI_2009_OR_LATER.name, budget)?
    {
        budget.push(modern, (vmt, name))?;
    }
    Ok(())
}

/// Work of finding the bytes at an address, a search of the sections with a
/// look at the address and one at the section found.
pub(crate) fn section_work(image: &PeView<'_>) -> u64 {
    search_work(image.sections().len()) + 2
}

fn vmt_header_valid(
    image: &PeView<'_>,
    vmt: Va,
    offsets: Offsets,
    budget: &mut Budget,
) -> Result<bool> {
    let Some(start) = vmt.0.checked_add_signed(i64::from(offsets.self_)) else {
        return Ok(false);
    };
    let Some(length) = offsets
        .parent
        .checked_sub(offsets.self_)
        .and_then(|value| value.checked_add(4))
        .and_then(|value| usize::try_from(value).ok())
    else {
        return Ok(false);
    };
    Ok(read_span(image, Va(start), length, budget)?.is_some())
}

/// Whether one section has both addresses.
pub(crate) fn same_region(image: &PeView<'_>, left: Va, right: Va) -> bool {
    let Some(left_rva) = image.va_to_rva(left) else {
        return false;
    };
    let Some(right_rva) = image.va_to_rva(right) else {
        return false;
    };
    match (image.section_at(left_rva), image.section_at(right_rva)) {
        (Some(a), Some(b)) => a.rva == b.rva,
        (None, None) => true,
        _ => false,
    }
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

/// Whether the file has a name, which can be empty and can go on into the
/// next section.
fn has_name(image: &PeView<'_>, vmt: Va, offset: i32, budget: &mut Budget) -> Result<bool> {
    let Some(name) = field_u32(image, vmt, offset, budget)? else {
        return Ok(false);
    };
    Ok(read_span(image, Va(u64::from(name)), 1, budget)?.is_some())
}

fn ident_at(image: &PeView<'_>, va: Va, budget: &mut Budget) -> Result<Option<Vec<u8>>> {
    if va.0 == 0 {
        return Ok(None);
    }
    let Some(header) = read_span(image, va, 1, budget)? else {
        return Ok(None);
    };
    let length = header[0] as usize;
    if length == 0 {
        return Ok(None);
    }
    let Some(raw) = read_span(image, va, 1 + length, budget)? else {
        return Ok(None);
    };
    let name = &raw[1..];
    if name.is_ascii() {
        if !name.iter().all(|&byte| (0x21..=0x7E).contains(&byte)) {
            return Ok(None);
        }
    } else if !foreign(name, budget)? {
        return Ok(None);
    }
    budget.work(name.len() as u64)?;
    budget.reserve(name.len() as u64)?;
    Ok(Some(name.to_vec()))
}

fn sort_candidates(candidates: &mut Vec<(Va, Vec<u8>)>, budget: &mut Budget) -> Result<()> {
    budget.sort(candidates.len())?;
    sort_moving_by_key(candidates, budget, |left| left.0)?;
    budget.work(candidates.len() as u64)?;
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
) -> Result<(Vec<InterfaceEntry>, TableStatus)> {
    let mut status = TableStatus::new();
    let mut entries = Vec::new();
    if let Some((_, records)) = interface_records(image, vmt, offsets, &mut status, budget)? {
        budget.allocate(&mut entries, records.len())?;
        for record in records {
            let entry = interface_entry(record);
            if entry.vtable != Va(0) {
                budget.push(&mut entries, entry)?;
            }
        }
    }
    Ok((entries, status))
}

/// The entries of the interface table of the class at `vmt` and the address
/// after them. Without any, `status` says whether the class has no table.
fn interface_records<'a>(
    image: &PeView<'a>,
    vmt: Va,
    offsets: Offsets,
    status: &mut TableStatus,
    budget: &mut Budget,
) -> Result<Option<(Va, &'a [InterfaceRecord])>> {
    let table = field_u32(image, vmt, offsets.intf, budget)?;
    if table == Some(0) {
        return Ok(None);
    }
    if let Some(table) = table {
        status.present();
        let table = Va(u64::from(table));
        let count = read_u32_at(image, table, budget)?;
        if let Some(count) = count.filter(|&count| count < MAX_INTERFACE_ENTRIES) {
            let length = 4 + count as usize * size_of::<InterfaceRecord>();
            if let Some(raw) = read_span(image, table, length, budget)? {
                let after = Va(table.0 + length as u64);
                return Ok(Some((after, raw[4..].as_chunks().0)));
            }
        }
    }
    status.damage(TableIssue::InterfaceTable);
    Ok(None)
}

/// The two dwords that lead from the class at `vmt` to the methods of its entry
/// at `entry`, a position in [`ClassEntry::interfaces`]. They are the field with
/// the address of the interface table and what the entry has there.
pub(crate) fn interface_cells(
    image: &PeView<'_>,
    index: &ClassIndex,
    vmt: Va,
    entry: usize,
    budget: &mut Budget,
) -> Result<Option<[Va; 2]>> {
    let offsets = index.layout.offsets();
    // The sections of the field, of the count and of the entries.
    budget.work(3 * section_work(image))?;
    let mut status = TableStatus::new();
    let Some((after, records)) = interface_records(image, vmt, offsets, &mut status, budget)?
    else {
        return Ok(None);
    };
    budget.work(records.len() as u64)?;
    // Those that lead to no methods are not in the class.
    let has_methods = |record: &InterfaceRecord| interface_entry(record).vtable != Va(0);
    let mut kept = (0..records.len()).filter(|&at| has_methods(&records[at]));
    let left = kept.nth(entry).map(|at| size_of_val(&records[at..]) as u64);
    let field = vmt.0.checked_add_signed(offsets.intf.into());
    Ok(left
        .zip(field)
        .map(|(left, field)| [Va(field), Va(after.0 - left + 16)]))
}

fn interface_entry(record: &InterfaceRecord) -> InterfaceEntry {
    let dword = |at: usize| {
        u32::from_le_bytes([record[at], record[at + 1], record[at + 2], record[at + 3]])
    };
    InterfaceEntry {
        guid: guid_at(record),
        vtable: Va(u64::from(dword(16))),
        ioffset: dword(20),
        getter: dword(24),
    }
}

/// The GUID that `raw` starts with, `None` when it has only zeros.
fn guid_at(raw: &[u8]) -> Option<[u8; 16]> {
    raw.first_chunk().copied().filter(|guid| *guid != [0; 16])
}

/// The interface table of a class as the file has it.
pub(crate) struct InterfaceTable<'a> {
    start: Va,
    records: &'a [InterfaceRecord],
    /// The dwords after the records, one for each, or none when the file ends
    /// before the last one.
    cells: &'a [[u8; 4]],
}

impl InterfaceTable<'_> {
    /// Every entry, those without a table of methods too, and the dword that
    /// is the cell of its type when the table names the types.
    pub fn entries(&self) -> impl Iterator<Item = (InterfaceEntry, u32)> {
        let cells = self.cells.iter().map(|&cell| u32::from_le_bytes(cell));
        let entries = self.records.iter().map(interface_entry);
        entries.zip(cells.chain(std::iter::repeat(0)))
    }

    /// Whether this table or one of the methods of its entries starts at
    /// `at`.
    pub fn has_structure(&self, at: Va, budget: &mut Budget) -> Result<bool> {
        budget.work(1 + self.records.len() as u64)?;
        let mut entries = self.records.iter().map(interface_entry);
        Ok(at == self.start
            || entries.any(|entry| {
                crate::look();
                entry.vtable == at
            }))
    }
}

/// The interface table of the class at `vmt`, `None` when it has none that
/// can be read.
pub(crate) fn interface_table<'a>(
    image: &PeView<'a>,
    index: &ClassIndex,
    vmt: Va,
    budget: &mut Budget,
) -> Result<Option<InterfaceTable<'a>>> {
    let mut status = TableStatus::new();
    // The sections of the field, of the count, of the entries and of the
    // cells.
    budget.work(4 * section_work(image))?;
    let offsets = index.layout.offsets();
    let Some((after, records)) = interface_records(image, vmt, offsets, &mut status, budget)?
    else {
        return Ok(None);
    };
    let cells = read_span(image, after, 4 * records.len(), budget)?;
    Ok(Some(InterfaceTable {
        // After the count.
        start: Va(after.0 - size_of_val(records) as u64 - 4),
        records,
        cells: cells.map_or(&[], |raw| raw.as_chunks().0),
    }))
}

/// The type info of an interface.
#[derive(Clone, Copy, Debug)]
pub(crate) struct InterfaceType<'a> {
    pub info: Va,
    pub name: &'a [u8],
    /// The dword with the address of the cell that names the interface it
    /// descends from, or with 0 for the root.
    pub parent: Va,
    /// Whether it is a `dispinterface`.
    pub dispatch: bool,
    pub guid: Option<[u8; 16]>,
}

/// Visits the type info of each interface that the image declares, by
/// address. The compilers write before each one a cell with its address,
/// which an image that loads at its own base needs not relocate, so every
/// byte is looked at. The operand of a jump through a table that follows it
/// has the same shape, so the name is checked too.
pub(crate) fn interface_types<'a>(
    image: &PeView<'a>,
    budget: &mut Budget,
    mut visit: impl FnMut(&mut Budget, InterfaceType<'a>) -> Result<()>,
) -> Result<()> {
    budget.work(1 + image.sections().len() as u64)?;
    for (first, bytes) in image.mapped_parts() {
        budget.work(bytes.len() as u64)?;
        let first = image.image_base().0 + u64::from(first.0);
        for (at, &[a, b, c, d, kind]) in bytes.array_windows().enumerate() {
            crate::look();
            let info = first + at as u64 + 4;
            if kind != TK_INTERFACE || u64::from(u32::from_le_bytes([a, b, c, d])) != info {
                continue;
            }
            budget.work(2)?;
            let info_bytes = &bytes[at + 4..];
            let Some(&length) = info_bytes.get(1).filter(|&&length| length != 0) else {
                continue;
            };
            // After the name, the cell of the parent, the flags and the GUID.
            let end = 2 + usize::from(length);
            let Some(raw) = info_bytes.get(2..end + 4 + 1 + 16) else {
                continue;
            };
            let (name, rest) = raw.split_at(usize::from(length));
            // The name is read once for each of its two checks.
            budget.work((2 * name.len() + 16) as u64)?;
            if name.iter().any(u8::is_ascii_control) || str::from_utf8(name).is_err() {
                continue;
            }
            let found = InterfaceType {
                info: Va(info),
                name,
                parent: Va(info + end as u64),
                // `ifDispInterface` of the flags.
                dispatch: rest[4] & 2 != 0,
                guid: guid_at(&rest[5..]),
            };
            visit(budget, found)?;
        }
    }
    Ok(())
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
    sort_by_key(&mut marks, budget, |&item| item)?;
    marks.dedup();
    Ok(marks)
}

enum ClassName {
    Resolved(Vec<u8>),
    Unknown,
    Corrupt,
}

fn class_name_in(
    index: &ClassIndex,
    image: &PeView<'_>,
    imports: &ImportTable<'_>,
    cell: Va,
    budget: &mut Budget,
) -> Result<ClassName> {
    if cell.0 == 0 {
        return Ok(ClassName::Corrupt);
    }
    if let Some((_, name)) = import_at(image, imports, cell, budget)? {
        let name = imported_class(&name);
        budget.work(name.len() as u64)?;
        budget.reserve(name.len() as u64)?;
        return Ok(ClassName::Resolved(name.to_vec()));
    }
    let Some(value) = read_u32_at(image, cell, budget)? else {
        return Ok(ClassName::Corrupt);
    };
    Ok(match index.class(Va(u64::from(value))) {
        Some(class) => {
            budget.work(class.name.len() as u64)?;
            budget.reserve(class.name.len() as u64)?;
            ClassName::Resolved(class.name.clone())
        }
        None => ClassName::Unknown,
    })
}

/// Makes room for one more address. A full table is replaced by one with
/// twice the buckets, whose memory is charged whole before it exists, since
/// both are there while the entries move.
fn reserve_one(seen: &mut HashSet<u64>, budget: &mut Budget) -> Result<()> {
    charge_growth::<u64>(budget, seen.len(), seen.capacity())?;
    seen.try_reserve(1).map_err(|_| Error::Allocation)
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
            budget.work(16)?;
            budget.reserve(16)?;
            Ok(format!("ord{ordinal}").into_bytes())
        }
    }
}

pub(crate) fn imported_class(name: &[u8]) -> &[u8] {
    if name.len() >= 3 && name.first() == Some(&b'@') && name.last() == Some(&b'@') {
        let inner = &name[1..name.len() - 1];
        let mut segments = 0usize;
        for part in inner.split(|&byte| byte == b'@') {
            if part.is_empty() {
                return name;
            }
            segments += 1;
        }
        if segments >= 2
            && let Some(position) = inner.iter().rposition(|&byte| byte == b'@')
        {
            return &inner[position + 1..];
        }
    }
    name
}

fn field_u32(image: &PeView<'_>, vmt: Va, offset: i32, budget: &mut Budget) -> Result<Option<u32>> {
    let Some(slot) = vmt.0.checked_add_signed(i64::from(offset)) else {
        return Ok(None);
    };
    read_u32_at(image, Va(slot), budget)
}

pub(crate) fn read_u32_at(image: &PeView<'_>, va: Va, budget: &mut Budget) -> Result<Option<u32>> {
    let Some(raw) = read_span(image, va, 4, budget)? else {
        return Ok(None);
    };
    Ok(Some(u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]])))
}

fn read_span<'a>(
    image: &PeView<'a>,
    va: Va,
    length: usize,
    budget: &mut Budget,
) -> Result<Option<&'a [u8]>> {
    let Some(rva) = image.va_to_rva(va) else {
        return Ok(None);
    };
    let Ok(length) = u32::try_from(length) else {
        return Ok(None);
    };
    match image.read(rva, length, budget) {
        Ok(raw) => Ok(Some(raw)),
        Err(Error::Malformed(_)) => Ok(None),
        Err(err) => Err(err),
    }
}

enum OffsetMapping {
    Single(Rva),
    Ambiguous,
    Unmapped,
}

fn mapping_for_offset(
    image: &PeView<'_>,
    offset: u64,
    budget: &mut Budget,
) -> Result<OffsetMapping> {
    let mut first = None;
    let mut multiple = false;
    image.visit_offset_rvas(FileOffset(offset), budget, |rva| {
        if first.is_none() {
            first = Some(rva);
        } else {
            multiple = true;
        }
    })?;
    Ok(match (first, multiple) {
        (None, _) => OffsetMapping::Unmapped,
        (Some(_), true) => OffsetMapping::Ambiguous,
        (Some(rva), false) => OffsetMapping::Single(rva),
    })
}

pub fn method_target(
    image: &PeView<'_>,
    imports: &ImportTable<'_>,
    target: Va,
    budget: &mut Budget,
) -> Result<MethodTarget> {
    budget.work(1)?;
    let Some(rva) = image.va_to_rva(target) else {
        return Ok(MethodTarget::OutsideCode);
    };
    if !matches!(imports.slot_at(rva), ImportSlot::NotImport) {
        return Ok(MethodTarget::ImportSlot);
    }
    match image.code_class(target) {
        crate::image::CodeClass::Code => Ok(MethodTarget::Code),
        crate::image::CodeClass::Unbacked => Ok(MethodTarget::UnbackedCode),
        crate::image::CodeClass::Outside => Ok(MethodTarget::OutsideCode),
    }
}

fn ascii_lowercase(text: &str, budget: &mut Budget) -> Result<Vec<u8>> {
    budget.work(text.len() as u64)?;
    budget.reserve(text.len() as u64)?;
    Ok(text.bytes().map(|byte| byte.to_ascii_lowercase()).collect())
}

fn latin1_string(bytes: &[u8], budget: &mut Budget) -> Result<String> {
    budget.work(bytes.len() as u64)?;
    budget.reserve((bytes.len() as u64).saturating_mul(2))?;
    Ok(bytes.iter().map(|&byte| char::from(byte)).collect())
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

/// Whether `name` is a name of the language with letters outside ASCII, which
/// the files have in UTF-8.
fn foreign(name: &[u8], budget: &mut Budget) -> Result<bool> {
    if name.is_ascii() {
        return Ok(false);
    }
    budget.work(name.len() as u64)?;
    let Ok(text) = str::from_utf8(name) else {
        return Ok(false);
    };
    // The marks are those of a nested and of a generic type.
    let mut letters = text.chars();
    Ok(letters
        .next()
        .is_some_and(|c| c.is_alphabetic() || c == '_')
        && letters.all(|c| c.is_alphanumeric() || "_.<>,{}`$[]".contains(c)))
}

fn suffix_matches(name: &[u8], query: &[u8]) -> bool {
    if query.is_empty() || query.len() > name.len() {
        return false;
    }
    let split = name.len() - query.len();
    if !name[split..].eq_ignore_ascii_case(query) {
        return false;
    }
    split == 0 || name[split - 1] == b'.'
}

/// Whether `query` is a name that ends `name`, which is [`foreign`], in any
/// case of any letter, and if so whether it is all of it.
fn foreign_suffix(name: &[u8], query: &[u8], budget: &mut Budget) -> Result<Option<bool>> {
    // The query comes from the command line and may have any length. In lower case
    // a name has at most one letter for each of its bytes, and one of the query
    // takes at most four.
    if query.len() > 4 * name.len() {
        budget.work(1)?;
        return Ok(None);
    }
    // Both texts are read whole, and then their letters.
    budget.work(2 * (name.len() as u64 + query.len() as u64 + 1))?;
    let (Ok(name), Ok(query)) = (str::from_utf8(name), str::from_utf8(query)) else {
        return Ok(None);
    };
    let mut name = lower_from_the_end(name);
    if query.is_empty() || !lower_from_the_end(query).all(|c| name.next() == Some(c)) {
        return Ok(None);
    }
    Ok(match name.next() {
        None => Some(true),
        Some('.') => Some(false),
        Some(_) => None,
    })
}

fn lower_from_the_end(text: &str) -> impl Iterator<Item = char> {
    text.chars().rev().flat_map(|c| c.to_lowercase().rev())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash_bytes::table_bytes;

    /// The budget counts these records by their size, so another size would
    /// move the point where a command that runs out of memory stops.
    #[test]
    fn the_records_of_a_class_have_the_size_that_the_quotas_expect() {
        assert_eq!(size_of::<PublishedField>(), 56);
        assert_eq!(size_of::<InterfaceEntry>(), 40);
    }

    /// Every table that a set of addresses goes through is charged before it
    /// exists, together with the one that it replaces.
    #[test]
    fn a_set_of_addresses_pays_for_each_table_that_it_has() {
        let mut budget = Budget::default();
        let mut seen = HashSet::new();
        let mut paid = 0;
        for address in 0..14_337u64 {
            let before = table_bytes::<u64>(seen.capacity());
            crate::test_alloc::start();
            reserve_one(&mut seen, &mut budget).unwrap();
            assert!(seen.insert(address));
            let peak = crate::test_alloc::stop().peak_real as u64;
            let charged = budget.used().memory_bytes - paid;
            paid += charged;
            assert!(peak <= charged, "{address}: {peak} bytes for {charged}");
            assert!(table_bytes::<u64>(seen.capacity()) <= before.max(charged));
            // The bound is not loose, so that a deep line still fits.
            assert!(charged <= 2 * peak, "{address}: {charged} for {peak}");
        }
        assert!(paid > 0);
    }

    #[test]
    fn imported_class_returns_the_last_segment() {
        assert_eq!(imported_class(b"@Forms@TForm@"), b"TForm");
        assert_eq!(imported_class(b"@A@B@C@"), b"C");
        assert_eq!(imported_class(b"@TForm@"), b"@TForm@");
        assert_eq!(imported_class(b"plain"), b"plain");
    }

    /// A query comes from the command line, so it may be much longer than any
    /// name, and then it is not read for each of them.
    #[test]
    fn a_name_outside_ascii_pays_for_a_query_that_may_match() {
        for (query, found) in [
            ("tkind".to_owned(), None),
            ("TÉTAT".to_owned(), Some(false)),
            ("ÉTAT".to_owned(), None),
            (String::new(), None),
            ("É".repeat(24), None),
        ] {
            let mut budget = Budget::default();
            let name = "TOwner.Tétat";
            let answer = foreign_suffix(name.as_bytes(), query.as_bytes(), &mut budget);
            assert_eq!(answer.unwrap(), found);
            assert!(budget.used().work >= (name.len() + query.len()) as u64);
        }
        let mut budget = Budget::default();
        let long = "É".repeat(1 << 16);
        let answer = foreign_suffix("TÉtat".as_bytes(), long.as_bytes(), &mut budget);
        assert_eq!((answer.unwrap(), budget.used().work), (None, 1));
        // The letters that take the most and the fewest bytes in each case.
        for (name, query) in [("ékkk", "É\u{212a}\u{212a}\u{212a}"), ("İ", "i\u{307}")] {
            let answer = foreign_suffix(name.as_bytes(), query.as_bytes(), &mut budget);
            assert_eq!(answer.unwrap(), Some(true), "{name}");
        }
        let empty = foreign_suffix("TÉtat.".as_bytes(), b"", &mut budget);
        assert_eq!(empty.unwrap(), None);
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
