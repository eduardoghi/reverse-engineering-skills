use std::fs::{self, File};
use std::io::{self, Read};
use std::mem::size_of;
use std::path::Path;

use object::endian::{LittleEndian as LE, U16, U32};
use object::{pe, pod};

use crate::{Budget, Error, FileOffset, Result, Rva, Va};

const MAX_SECTIONS: usize = 4096;
pub(crate) const MAX_NAME: usize = 4096;

pub struct ImageBytes(Vec<u8>);

impl ImageBytes {
    pub fn open(path: &Path, budget: &mut Budget) -> Result<Self> {
        // Check before open too, so an ordinary FIFO does not block on open.
        // Inputs are ordinary files on a trusted filesystem.
        if !fs::metadata(path)?.is_file() {
            return Err(Error::NotRegularFile);
        }
        let mut file = File::open(path)?;
        let meta = file.metadata()?;
        if !meta.is_file() {
            return Err(Error::NotRegularFile);
        }
        let size = meta.len();
        budget.check_file(size)?;
        budget.read(size.checked_add(1).ok_or(Error::Limit("read"))?)?;
        let len = usize::try_from(size).map_err(|_| Error::Limit("file size"))?;
        let mut data = Vec::new();
        budget.allocate(&mut data, len)?;
        data.resize(len, 0);
        match file.read_exact(&mut data) {
            Err(err) if err.kind() == io::ErrorKind::UnexpectedEof => {
                return Err(Error::FileChanged);
            }
            result => result?,
        }
        if file.read(&mut [0])? != 0 {
            return Err(Error::FileChanged);
        }
        Ok(Self(data))
    }

    pub fn as_slice(&self) -> &[u8] {
        &self.0
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PeKind {
    Pe32,
    Pe32Plus,
}

#[derive(Clone, Copy, Debug)]
pub struct Section {
    pub name: [u8; 8],
    pub rva: Rva,
    pub virtual_size: u32,
    pub file_offset: FileOffset,
    pub raw_size: u32,
    pub executable: bool,
    available: u32,
}

impl Section {
    fn image_size(self) -> u32 {
        self.virtual_size.max(self.raw_size)
    }

    pub fn available_raw_bytes(self) -> u32 {
        self.available
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AddressRegion {
    File { offset: FileOffset, available: u32 },
    ZeroFill { available: u32 },
    Truncated { missing: u32 },
}

#[derive(Clone, Copy)]
pub(crate) struct Directory {
    pub rva: Rva,
    pub size: u32,
}

pub struct PeView<'a> {
    data: &'a [u8],
    kind: PeKind,
    machine: u16,
    base: Va,
    image_size: u32,
    headers: u32,
    directories: &'a [pe::ImageDataDirectory],
    sections: Vec<Section>,
    by_file_offset: Vec<u16>,
}

impl<'a> PeView<'a> {
    pub fn parse(data: &'a [u8], budget: &mut Budget) -> Result<Self> {
        budget.check_file(data.len() as u64)?;
        let dos = head::<pe::ImageDosHeader>(data, budget, "DOS header")?;
        if dos.e_magic.get(LE) != pe::IMAGE_DOS_SIGNATURE {
            return Err(Error::Malformed("DOS signature"));
        }
        let nt = dos.e_lfanew.get(LE) as usize;
        if nt < size_of::<pe::ImageDosHeader>() {
            return Err(Error::Malformed("PE header offset"));
        }
        let nt_data = data.get(nt..).ok_or(Error::Malformed("PE header offset"))?;
        let signature = head::<U32<LE>>(nt_data, budget, "PE signature")?;
        if signature.get(LE) != pe::IMAGE_NT_SIGNATURE {
            return Err(Error::Malformed("PE signature"));
        }
        let nt_data = &nt_data[4..];
        let header = head::<pe::ImageFileHeader>(nt_data, budget, "COFF header")?;
        let optional_size = usize::from(header.size_of_optional_header.get(LE));
        let after_coff = &nt_data[size_of::<pe::ImageFileHeader>()..];
        let optional = after_coff
            .get(..optional_size)
            .ok_or(Error::Malformed("optional header span"))?;
        let magic = head::<U16<LE>>(optional, budget, "optional header magic")?.get(LE);
        let (kind, base, image_size, headers, directory_count, fixed_size) = match magic {
            pe::IMAGE_NT_OPTIONAL_HDR32_MAGIC => {
                let h =
                    head::<pe::ImageOptionalHeader32>(optional, budget, "PE32 optional header")?;
                (
                    PeKind::Pe32,
                    Va(u64::from(h.image_base.get(LE))),
                    h.size_of_image.get(LE),
                    h.size_of_headers.get(LE),
                    h.number_of_rva_and_sizes.get(LE),
                    size_of::<pe::ImageOptionalHeader32>(),
                )
            }
            pe::IMAGE_NT_OPTIONAL_HDR64_MAGIC => {
                let h =
                    head::<pe::ImageOptionalHeader64>(optional, budget, "PE32+ optional header")?;
                (
                    PeKind::Pe32Plus,
                    Va(h.image_base.get(LE)),
                    h.size_of_image.get(LE),
                    h.size_of_headers.get(LE),
                    h.number_of_rva_and_sizes.get(LE),
                    size_of::<pe::ImageOptionalHeader64>(),
                )
            }
            _ => return Err(Error::Malformed("optional header magic")),
        };
        let last = image_size
            .checked_sub(1)
            .and_then(|end| base.checked_add_rva(Rva(end)))
            .ok_or(Error::Malformed("image address range"))?;
        if kind == PeKind::Pe32 && last.0 > u64::from(u32::MAX) {
            return Err(Error::Malformed("image address range"));
        }
        let directories = table::<pe::ImageDataDirectory>(
            &optional[fixed_size..],
            directory_count as usize,
            budget,
            "data directories",
        )?;
        let count = usize::from(header.number_of_sections.get(LE));
        if count > MAX_SECTIONS {
            return Err(Error::Limit("section count"));
        }
        let first_section = nt + 4 + size_of::<pe::ImageFileHeader>() + optional_size;
        let section_table_end = first_section + count * size_of::<pe::ImageSectionHeader>();
        if section_table_end > headers as usize
            || headers as usize > data.len()
            || headers > image_size
        {
            return Err(Error::Malformed("size of headers"));
        }
        let raw_sections = table::<pe::ImageSectionHeader>(
            &after_coff[optional_size..],
            count,
            budget,
            "section table",
        )?;
        let (sections, by_file_offset) =
            parse_sections(raw_sections, headers, image_size, data.len(), budget)?;
        Ok(Self {
            data,
            kind,
            machine: header.machine.get(LE).0,
            base,
            image_size,
            headers,
            directories,
            sections,
            by_file_offset,
        })
    }

    pub fn kind(&self) -> PeKind {
        self.kind
    }

    pub fn machine(&self) -> u16 {
        self.machine
    }

    pub fn image_base(&self) -> Va {
        self.base
    }

    pub fn image_size(&self) -> u32 {
        self.image_size
    }

    pub fn sections(&self) -> &[Section] {
        &self.sections
    }

    pub fn rva_to_va(&self, rva: Rva) -> Option<Va> {
        (rva.0 < self.image_size)
            .then(|| self.base.checked_add_rva(rva))
            .flatten()
    }

    pub fn va_to_rva(&self, va: Va) -> Option<Rva> {
        va.checked_sub_base(self.base)
            .filter(|rva| rva.0 < self.image_size)
    }

    pub fn region(&self, rva: Rva) -> Option<AddressRegion> {
        if rva.0 < self.headers {
            return Some(AddressRegion::File {
                offset: FileOffset(u64::from(rva.0)),
                available: self.headers - rva.0,
            });
        }
        let index = self
            .sections
            .partition_point(|s| s.rva <= rva)
            .checked_sub(1)?;
        let section = self.sections[index];
        let delta = rva.0 - section.rva.0;
        if delta < section.available {
            Some(AddressRegion::File {
                offset: FileOffset(section.file_offset.0 + u64::from(delta)),
                available: section.available - delta,
            })
        } else if delta < section.raw_size {
            Some(AddressRegion::Truncated {
                missing: section.raw_size - delta,
            })
        } else if delta < section.image_size() {
            Some(AddressRegion::ZeroFill {
                available: section.image_size() - delta,
            })
        } else {
            None
        }
    }

    pub fn rva_to_offset(&self, rva: Rva) -> Option<FileOffset> {
        match self.region(rva)? {
            AddressRegion::File { offset, .. } => Some(offset),
            _ => None,
        }
    }

    pub fn offset_to_rva(&self, offset: FileOffset) -> Option<Rva> {
        if offset.0 < u64::from(self.headers) {
            return Some(Rva(offset.0 as u32));
        }
        let index = self
            .by_file_offset
            .partition_point(|&i| self.sections[usize::from(i)].file_offset <= offset);
        let section = self.sections[usize::from(*self.by_file_offset.get(index.checked_sub(1)?)?)];
        let delta = offset.0 - section.file_offset.0;
        (delta < u64::from(section.available)).then(|| Rva(section.rva.0 + delta as u32))
    }

    /// A span must be wholly file backed by one region, including its last byte.
    pub fn read(&self, rva: Rva, bytes: u32, budget: &mut Budget) -> Result<&'a [u8]> {
        let tail = self.tail(rva)?;
        let span = tail
            .get(..bytes as usize)
            .ok_or(Error::Malformed("RVA span outside its file region"))?;
        budget.work(u64::from(bytes))?;
        Ok(span)
    }

    pub(crate) fn tail(&self, rva: Rva) -> Result<&'a [u8]> {
        let Some(AddressRegion::File { offset, available }) = self.region(rva) else {
            return Err(Error::Malformed("RVA has no file bytes"));
        };
        let start = offset.0 as usize;
        Ok(&self.data[start..start + available as usize])
    }

    pub(crate) fn directory(&self, index: usize) -> Result<Option<Directory>> {
        let Some(dir) = self.directories.get(index) else {
            return Ok(None);
        };
        let rva = Rva(dir.virtual_address.get(LE));
        let size = dir.size.get(LE);
        if rva.0 == 0 && size == 0 {
            Ok(None)
        } else if rva.0 == 0 {
            Err(Error::Malformed("directory size without an RVA"))
        } else {
            Ok(Some(Directory { rva, size }))
        }
    }

    pub(crate) fn name(&self, rva: Rva, max: usize, budget: &mut Budget) -> Result<&'a [u8]> {
        if rva.0 == 0 {
            return Err(Error::Malformed("null name RVA"));
        }
        let tail = self.tail(rva)?;
        let span = &tail[..tail.len().min(max).min(MAX_NAME)];
        // Charge each searched block before touching it. Short names do not
        // use up the budget for the unread tail of the section.
        for (index, chunk) in span.chunks(64).enumerate() {
            budget.work(chunk.len() as u64)?;
            if let Some(end) = chunk.iter().position(|&byte| byte == 0) {
                let name = &span[..64 * index + end];
                return if name.is_empty() {
                    Err(Error::Malformed("empty name"))
                } else {
                    Ok(name)
                };
            }
        }
        Err(Error::Malformed(
            "missing name terminator within its bounded span",
        ))
    }

    pub(crate) fn memory_span(&self, rva: Rva, bytes: u32) -> bool {
        if rva.0 < self.headers {
            return bytes <= self.headers - rva.0;
        }
        let Some(index) = self
            .sections
            .partition_point(|s| s.rva <= rva)
            .checked_sub(1)
        else {
            return false;
        };
        let section = self.sections[index];
        bytes <= section.image_size().saturating_sub(rva.0 - section.rva.0)
    }
}

fn parse_sections(
    raw_sections: &[pe::ImageSectionHeader],
    headers: u32,
    image_size: u32,
    file_len: usize,
    budget: &mut Budget,
) -> Result<(Vec<Section>, Vec<u16>)> {
    let mut sections = Vec::new();
    budget.allocate(&mut sections, raw_sections.len())?;
    for raw in raw_sections {
        let raw_size = raw.size_of_raw_data.get(LE);
        let offset = u64::from(raw.pointer_to_raw_data.get(LE));
        let section = Section {
            name: raw.name,
            rva: Rva(raw.virtual_address.get(LE)),
            virtual_size: raw.virtual_size.get(LE),
            file_offset: FileOffset(offset),
            raw_size,
            executable: raw.characteristics.get(LE).0 & pe::IMAGE_SCN_MEM_EXECUTE.0 != 0,
            available: ((file_len as u64)
                .saturating_sub(offset)
                .min(u64::from(raw_size))) as u32,
        };
        if section.image_size() == 0 {
            continue;
        }
        if section.rva.0 < headers
            || section
                .rva
                .checked_add(section.image_size())
                .is_none_or(|end| end.0 > image_size)
        {
            return Err(Error::Malformed("section image range"));
        }
        if raw_size != 0 && offset < u64::from(headers) {
            return Err(Error::Malformed("section raw data overlaps headers"));
        }
        sections.push(section);
    }
    budget.sort(sections.len())?;
    sections.sort_unstable_by_key(|s| s.rva);
    if sections
        .windows(2)
        .any(|pair| pair[0].rva.0 + pair[0].image_size() > pair[1].rva.0)
    {
        return Err(Error::Malformed("overlapping section RVAs"));
    }
    let mut by_file_offset = Vec::new();
    budget.allocate(&mut by_file_offset, sections.len())?;
    by_file_offset.extend(
        sections
            .iter()
            .enumerate()
            .filter(|(_, s)| s.raw_size != 0)
            .map(|(index, _)| index as u16),
    );
    budget.sort(by_file_offset.len())?;
    by_file_offset.sort_unstable_by_key(|&i| sections[usize::from(i)].file_offset);
    for pair in by_file_offset.windows(2) {
        let (left, right) = (
            sections[usize::from(pair[0])],
            sections[usize::from(pair[1])],
        );
        if left.file_offset.0 + u64::from(left.raw_size) > right.file_offset.0 {
            return Err(Error::Malformed("overlapping section file offsets"));
        }
    }
    Ok((sections, by_file_offset))
}

pub(crate) fn head<'a, T: pod::Pod>(
    data: &'a [u8],
    budget: &mut Budget,
    what: &'static str,
) -> Result<&'a T> {
    let (value, _) = pod::from_bytes(data).map_err(|_| Error::Malformed(what))?;
    budget.work(size_of::<T>() as u64)?;
    Ok(value)
}

pub(crate) fn table<'a, T: pod::Pod>(
    data: &'a [u8],
    count: usize,
    budget: &mut Budget,
    what: &'static str,
) -> Result<&'a [T]> {
    let (values, _) = pod::slice_from_bytes(data, count).map_err(|_| Error::Malformed(what))?;
    budget.work(std::mem::size_of_val(values) as u64)?;
    Ok(values)
}
