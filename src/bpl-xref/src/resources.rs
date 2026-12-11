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
}

const MAX_DIRECTORY_ENTRIES: usize = 4096;
const MAX_TOTAL_ENTRIES: usize = 32768;
const MAX_DEPTH: u8 = 2;

impl Resources {
    pub fn parse(image: &PeView<'_>, budget: &mut Budget) -> Result<Self> {
        let mut result = Self {
            entries: Vec::new(),
            status: TableStatus::new(),
        };
        let Some(dir) = result
            .status
            .directory(image, pe::IMAGE_DIRECTORY_ENTRY_RESOURCE)?
        else {
            return Ok(result);
        };
        if dir.size == 0 {
            result.status.damage(TableIssue::ResourceDirectory);
            return Ok(result);
        }
        let mut walker = Walker {
            image,
            budget,
            base: dir.rva,
            entries: &mut result.entries,
            status: &mut result.status,
            total: 0,
        };
        let mut path = Vec::new();
        walker.walk(dir.rva, 0, 0, None, &mut path)?;
        result.status.finish(!result.entries.is_empty());
        Ok(result)
    }

    pub fn status(&self) -> &TableStatus {
        &self.status
    }

    pub fn entries(&self) -> &[ResourceEntry] {
        &self.entries
    }

    /// The file-backed payload of an entry, or `None` when the data directory
    /// points outside the available bytes. A truncated shared resource does not
    /// hide the other entries.
    pub fn data<'a>(
        &self,
        image: &PeView<'a>,
        entry: &ResourceEntry,
        budget: &mut Budget,
    ) -> Result<Option<&'a [u8]>> {
        match image.read(entry.data_rva, entry.size, budget) {
            Ok(body) => Ok(Some(body)),
            Err(Error::Malformed(_)) => Ok(None),
            Err(err) => Err(err),
        }
    }
}

struct Walker<'a, 'b> {
    image: &'b PeView<'a>,
    budget: &'b mut Budget,
    base: Rva,
    entries: &'b mut Vec<ResourceEntry>,
    status: &'b mut TableStatus,
    total: usize,
}

impl Walker<'_, '_> {
    fn walk(
        &mut self,
        directory: Rva,
        depth: u8,
        type_id: u32,
        name_id: Option<u32>,
        path: &mut Vec<Rva>,
    ) -> Result<()> {
        let tail = match self.image.tail(directory) {
            Ok(tail) => tail,
            Err(Error::Malformed(_)) => {
                self.status.damage(TableIssue::ResourceDirectory);
                return Ok(());
            }
            Err(err) => return Err(err),
        };
        let header = match self.status.recover(
            head::<pe::ImageResourceDirectory>(tail, self.budget, "resource directory"),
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
        let available =
            tail.len().saturating_sub(16) / size_of::<pe::ImageResourceDirectoryEntry>();
        if count > available {
            self.status.damage(TableIssue::ResourceDirectory);
        }
        let count = count.min(available);
        if count == 0 {
            return Ok(());
        }
        let raw = match table::<pe::ImageResourceDirectoryEntry>(
            &tail[16..],
            count,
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
                    self.walk(target, 1, name, None, path)?;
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
                path.push(target);
                self.walk(target, depth + 1, type_id, next_name, path)?;
                path.pop();
                continue;
            }

            if depth != MAX_DEPTH {
                self.status.damage(TableIssue::ResourceEntry);
                continue;
            }
            let language = if named { None } else { Some(name) };
            let data = match self.image.tail(target) {
                Ok(tail) => tail,
                Err(Error::Malformed(_)) => {
                    self.status.damage(TableIssue::ResourceData);
                    continue;
                }
                Err(err) => return Err(err),
            };
            let data = match self.status.recover(
                head::<pe::ImageResourceDataEntry>(data, self.budget, "resource data entry"),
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
            self.budget.push(
                self.entries,
                ResourceEntry {
                    type_id,
                    name_id,
                    language,
                    data_rva,
                    size,
                },
            )?;
        }
        Ok(())
    }
}
