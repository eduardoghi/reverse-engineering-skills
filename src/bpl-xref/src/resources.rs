use std::mem::size_of;

use object::endian::LittleEndian as LE;
use object::pe;

use crate::image::{head, table};
use crate::symbols::{TableIssue, TableStatus};
use crate::{Budget, Error, PeView, Result, Rva};

/// One leaf of the resource tree. Offsets are validated while walking, but the
/// payload is only read when a caller asks for it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ResourceEntry {
    pub type_id: u32,
    /// `None` for a named resource instead of a numeric one.
    pub name_id: Option<u32>,
    /// RVA of the length-prefixed UTF-16 resource name for a named entry.
    pub name_rva: Option<Rva>,
    /// `None` for a named language instead of a numeric one.
    pub language: Option<u32>,
    pub data_rva: Rva,
    pub size: u32,
}

/// A bounded walk of the resource directory. Named resource types are skipped
/// because the callers in this crate select a numeric type; named names and
/// languages are kept as absent IDs so their data is still reachable.
pub struct Resources {
    entries: Vec<ResourceEntry>,
    status: TableStatus,
    end: Option<Rva>,
}

const MAX_DIRECTORY_ENTRIES: usize = 4096;
const MAX_TOTAL_ENTRIES: usize = 32768;
const MAX_DEPTH: u8 = 2;
const DIRECTORY_HEADER: u32 = 16;
const DATA_ENTRY: u32 = 16;

impl Resources {
    pub fn parse(image: &PeView<'_>, budget: &mut Budget) -> Result<Self> {
        let mut result = Self {
            entries: Vec::new(),
            status: TableStatus::new(),
            end: None,
        };
        let Some(dir) = result
            .status
            .directory(image, pe::IMAGE_DIRECTORY_ENTRY_RESOURCE)?
        else {
            return Ok(result);
        };
        if dir.size == 0 {
            // A linker leaves the address of a root without entries.
            if !is_empty_root(image, dir.rva, budget)? {
                result.status.damage(TableIssue::ResourceDirectory);
            }
            return Ok(result);
        }
        let end = match dir.rva.checked_add(dir.size) {
            Some(end) => end,
            None => {
                result.status.damage(TableIssue::ResourceDirectory);
                return Ok(result);
            }
        };
        result.end = Some(end);
        if end.0 > image.image_size() {
            result.status.damage(TableIssue::ResourceDirectory);
        }
        let mut walker = Walker {
            image,
            budget,
            base: dir.rva,
            end,
            entries: &mut result.entries,
            status: &mut result.status,
            total: 0,
        };
        let mut path = Vec::new();
        walker.walk(dir.rva, 0, 0, None, None, &mut path)?;
        result.status.finish(!result.entries.is_empty());
        Ok(result)
    }

    pub fn status(&self) -> &TableStatus {
        &self.status
    }

    pub fn entries(&self) -> &[ResourceEntry] {
        &self.entries
    }

    /// The UTF-16LE units of a named resource, without the length prefix.
    pub fn name_units<'a>(
        &mut self,
        image: &PeView<'a>,
        entry: &ResourceEntry,
        budget: &mut Budget,
    ) -> Result<Option<&'a [u8]>> {
        let Some(rva) = entry.name_rva else {
            return Ok(None);
        };
        let header = match image.read(rva, 2, budget) {
            Ok(header) => header,
            Err(Error::Malformed(_)) => {
                self.status.damage(TableIssue::ResourceName);
                self.status.finish(!self.entries.is_empty());
                return Ok(None);
            }
            Err(err) => return Err(err),
        };
        let units = usize::from(u16::from_le_bytes([header[0], header[1]]));
        if units > 4096 {
            self.status.damage(TableIssue::ResourceName);
            self.status.finish(!self.entries.is_empty());
            return Ok(None);
        }
        let bytes = match units
            .checked_mul(2)
            .and_then(|bytes| u32::try_from(bytes).ok())
        {
            Some(bytes) => bytes,
            None => {
                self.status.damage(TableIssue::ResourceName);
                self.status.finish(!self.entries.is_empty());
                return Ok(None);
            }
        };
        let total = match bytes.checked_add(2) {
            Some(total) => total,
            None => {
                self.status.damage(TableIssue::ResourceName);
                self.status.finish(!self.entries.is_empty());
                return Ok(None);
            }
        };
        if self
            .end
            .is_some_and(|end| rva.checked_add(total).is_none_or(|span| span.0 > end.0))
        {
            self.status.damage(TableIssue::ResourceOutsideSize);
        }
        let full = match image.read(rva, total, budget) {
            Ok(full) => full,
            Err(Error::Malformed(_)) => {
                self.status.damage(TableIssue::ResourceName);
                self.status.finish(!self.entries.is_empty());
                return Ok(None);
            }
            Err(err) => return Err(err),
        };
        // A valid name recovered outside the declared directory size leaves the
        // table partially usable, not invalid.
        self.status.finish(!self.entries.is_empty());
        Ok(Some(&full[2..]))
    }

    /// The file-backed payload of an entry. A payload that leaves the file or
    /// its region is skipped and marks the table as partially recovered.
    pub fn data<'a>(
        &mut self,
        image: &PeView<'a>,
        entry: &ResourceEntry,
        budget: &mut Budget,
    ) -> Result<Option<&'a [u8]>> {
        if entry.size == 0 {
            return Ok(Some(&[]));
        }
        match image.read(entry.data_rva, entry.size, budget) {
            Ok(body) => Ok(Some(body)),
            Err(Error::Malformed(_)) => {
                self.status.damage(TableIssue::ResourceData);
                self.status.finish(!self.entries.is_empty());
                Ok(None)
            }
            Err(err) => Err(err),
        }
    }
}

/// Whether the directory at `root` can be read and has no entries.
fn is_empty_root(image: &PeView<'_>, root: Rva, budget: &mut Budget) -> Result<bool> {
    let bytes = match image.read(root, DIRECTORY_HEADER, budget) {
        Ok(bytes) => bytes,
        Err(Error::Malformed(_)) => return Ok(false),
        Err(err) => return Err(err),
    };
    let header = head::<pe::ImageResourceDirectory>(bytes, budget, "resource directory")?;
    let counts = [header.number_of_named_entries, header.number_of_id_entries];
    Ok(counts.iter().all(|count| count.get(LE) == 0))
}

struct Walker<'a, 'b> {
    image: &'b PeView<'a>,
    budget: &'b mut Budget,
    base: Rva,
    end: Rva,
    entries: &'b mut Vec<ResourceEntry>,
    status: &'b mut TableStatus,
    total: usize,
}

impl Walker<'_, '_> {
    fn outside_declared(&self, rva: Rva, bytes: u32) -> bool {
        rva.checked_add(bytes).is_none_or(|end| end.0 > self.end.0)
    }

    fn walk(
        &mut self,
        directory: Rva,
        depth: u8,
        type_id: u32,
        name_id: Option<u32>,
        name_rva: Option<Rva>,
        path: &mut Vec<Rva>,
    ) -> Result<()> {
        if self.outside_declared(directory, DIRECTORY_HEADER) {
            self.status.damage(TableIssue::ResourceOutsideSize);
        }
        let header_bytes = match self.image.read(directory, DIRECTORY_HEADER, self.budget) {
            Ok(bytes) => bytes,
            Err(Error::Malformed(_)) => {
                self.status.damage(TableIssue::ResourceDirectory);
                return Ok(());
            }
            Err(err) => return Err(err),
        };
        let header = match self.status.recover(
            head::<pe::ImageResourceDirectory>(header_bytes, self.budget, "resource directory"),
            TableIssue::ResourceDirectory,
        )? {
            Some(header) => header,
            None => return Ok(()),
        };
        let count = usize::from(header.number_of_named_entries.get(LE))
            + usize::from(header.number_of_id_entries.get(LE));
        if count > MAX_DIRECTORY_ENTRIES {
            self.status.damage(TableIssue::ResourceEntries);
            return Ok(());
        }
        self.total = self.total.saturating_add(count);
        if self.total > MAX_TOTAL_ENTRIES {
            self.status.damage(TableIssue::ResourceEntries);
            return Ok(());
        }
        let entry_start = match directory.checked_add(DIRECTORY_HEADER) {
            Some(start) => start,
            None => {
                self.status.damage(TableIssue::ResourceDirectory);
                return Ok(());
            }
        };
        let declared_bytes = match count.checked_mul(size_of::<pe::ImageResourceDirectoryEntry>()) {
            Some(bytes) => bytes,
            None => {
                self.status.damage(TableIssue::ResourceEntries);
                return Ok(());
            }
        };
        if self.outside_declared(
            entry_start,
            u32::try_from(declared_bytes).unwrap_or(u32::MAX),
        ) {
            self.status.damage(TableIssue::ResourceOutsideSize);
        }
        let available = match self.image.tail(directory) {
            Ok(tail) => tail.len().saturating_sub(DIRECTORY_HEADER as usize),
            Err(Error::Malformed(_)) => 0,
            Err(err) => return Err(err),
        };
        let readable = declared_bytes.min(available);
        let readable = readable - readable % size_of::<pe::ImageResourceDirectoryEntry>();
        if readable != declared_bytes {
            self.status.damage(TableIssue::ResourceDirectory);
        }
        if readable == 0 {
            return Ok(());
        }
        let raw = match self.image.read(entry_start, readable as u32, self.budget) {
            Ok(raw) => raw,
            Err(Error::Malformed(_)) => {
                self.status.damage(TableIssue::ResourceDirectory);
                return Ok(());
            }
            Err(err) => return Err(err),
        };
        let raw = match table::<pe::ImageResourceDirectoryEntry>(
            raw,
            readable / size_of::<pe::ImageResourceDirectoryEntry>(),
            self.budget,
            "resource directory entries",
        ) {
            Ok(raw) => raw,
            Err(Error::Malformed(_)) => {
                self.status.damage(TableIssue::ResourceDirectory);
                return Ok(());
            }
            Err(err) => return Err(err),
        };
        for entry in raw {
            let name = entry.name_or_id.get(LE);
            let offset = entry.offset_to_data_or_directory.get(LE);
            let named = name & pe::IMAGE_RESOURCE_NAME_IS_STRING != 0;
            let entry_name_rva = if named {
                match self
                    .base
                    .checked_add(name & !pe::IMAGE_RESOURCE_NAME_IS_STRING)
                {
                    Some(rva) => Some(rva),
                    None => {
                        self.status.damage(TableIssue::ResourceEntry);
                        continue;
                    }
                }
            } else {
                None
            };
            let is_directory = offset & pe::IMAGE_RESOURCE_DATA_IS_DIRECTORY != 0;
            let target = offset & !pe::IMAGE_RESOURCE_DATA_IS_DIRECTORY;
            let target = match self.base.checked_add(target) {
                Some(target) => target,
                None => {
                    self.status.damage(TableIssue::ResourceEntry);
                    continue;
                }
            };

            if depth == 0 {
                // A named type is not the numeric type the callers select.
                if named {
                    continue;
                }
                if is_directory {
                    if path.contains(&target) {
                        self.status.damage(TableIssue::ResourceCycle);
                        continue;
                    }
                    path.push(target);
                    self.walk(target, 1, name, None, None, path)?;
                    path.pop();
                } else {
                    self.status.damage(TableIssue::ResourceEntry);
                }
                continue;
            }

            if is_directory {
                if depth >= MAX_DEPTH {
                    self.status.damage(TableIssue::ResourceDepth);
                    continue;
                }
                if path.contains(&target) {
                    self.status.damage(TableIssue::ResourceCycle);
                    continue;
                }
                let next_name = if named { None } else { Some(name) };
                let next_name_rva = if named { entry_name_rva } else { None };
                path.push(target);
                self.walk(target, depth + 1, type_id, next_name, next_name_rva, path)?;
                path.pop();
                continue;
            }

            if depth != MAX_DEPTH {
                self.status.damage(TableIssue::ResourceEntry);
                continue;
            }
            if self.outside_declared(target, DATA_ENTRY) {
                self.status.damage(TableIssue::ResourceOutsideSize);
            }
            let data_bytes = match self.image.read(target, DATA_ENTRY, self.budget) {
                Ok(bytes) => bytes,
                Err(Error::Malformed(_)) => {
                    self.status.damage(TableIssue::ResourceData);
                    continue;
                }
                Err(err) => return Err(err),
            };
            let data = match self.status.recover(
                head::<pe::ImageResourceDataEntry>(data_bytes, self.budget, "resource data entry"),
                TableIssue::ResourceData,
            )? {
                Some(data) => data,
                None => continue,
            };
            let data_rva = Rva(data.offset_to_data.get(LE));
            let size = data.size.get(LE);
            if size != 0 && !self.image.memory_span(data_rva, 1) {
                self.status.damage(TableIssue::ResourceData);
                continue;
            }
            let language = if named { None } else { Some(name) };
            self.budget.push(
                self.entries,
                ResourceEntry {
                    type_id,
                    name_id,
                    name_rva,
                    language,
                    data_rva,
                    size,
                },
            )?;
        }
        Ok(())
    }
}
