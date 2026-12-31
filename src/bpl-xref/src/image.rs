use std::fs::{self, File};
use std::io::{self, Read};
use std::mem::size_of;
use std::ops::Range;
use std::path::Path;

use object::endian::{LittleEndian as LE, U16, U32};
use object::{pe, pod};

use crate::file_map::{self, FileMapping};
use crate::sorting::sort_by_key;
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
        budget.reserve_io(size.checked_add(1).ok_or(Error::Limit("file I/O"))?)?;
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

/// Identity of one concrete image. Two images with equivalent headers, base
/// and size but different bytes get different identifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ImageId {
    first: u64,
    second: u64,
}

impl ImageId {
    pub(crate) fn of(data: &[u8]) -> Self {
        let mut first = 0xcbf2_9ce4_8422_2325u64;
        let mut second = 0x8422_2325_cbf2_9ce4u64;
        for &byte in data {
            first = (first ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3);
            second = (second ^ u64::from(byte)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
            second = second.rotate_left(7);
        }
        Self { first, second }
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
    pub mapped_size: u32,
    pub file_offset: FileOffset,
    pub raw_size: u32,
    pub executable: bool,
    pub writable: bool,
    available: u32,
    mapped_file_offset: FileOffset,
    mapped_raw: u32,
    mapped_available: u32,
}

impl Section {
    pub fn content_size(&self) -> u32 {
        if self.virtual_size == 0 {
            self.raw_size
        } else {
            self.virtual_size
        }
    }

    pub fn mapped_file_offset(self) -> Option<FileOffset> {
        (self.mapped_raw != 0).then_some(self.mapped_file_offset)
    }

    pub fn available_mapped_bytes(self) -> u32 {
        self.mapped_available
    }

    pub fn available_raw_bytes(self) -> u32 {
        self.available
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CodeClass {
    /// Executable extent with file-backed bytes.
    Code,
    /// Executable extent without a file-backed byte at this address.
    Unbacked,
    /// Outside every executable section or beyond its content size.
    Outside,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AddressRegion {
    File {
        offset: FileOffset,
        available: u32,
    },
    ZeroFill {
        available: u32,
    },
    Padding {
        offset: Option<FileOffset>,
        available: u32,
    },
    Truncated {
        missing: u32,
    },
}

#[derive(Clone, Copy)]
pub(crate) struct Directory {
    pub rva: Rva,
    pub size: u32,
}

pub struct PeView<'a> {
    data: &'a [u8],
    id: ImageId,
    kind: PeKind,
    machine: u16,
    relocations_stripped: bool,
    base: Va,
    entry: Rva,
    image_size: u32,
    declared_image_size: u32,
    headers: u32,
    directories: &'a [pe::ImageDataDirectory],
    sections: Vec<Section>,
    file_mappings: Vec<FileMapping>,
    section_alignment: u32,
    file_alignment: u32,
}

impl<'a> PeView<'a> {
    pub fn parse(data: &'a [u8], budget: &mut Budget) -> Result<Self> {
        budget.check_file(data.len() as u64)?;
        budget.work(data.len() as u64)?;
        let id = ImageId::of(data);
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
        let (
            kind,
            base,
            image_size,
            headers,
            directory_count,
            fixed_size,
            section_alignment,
            file_alignment,
            entry,
        ) = match magic {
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
                    h.section_alignment.get(LE),
                    h.file_alignment.get(LE),
                    Rva(h.address_of_entry_point.get(LE)),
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
                    h.section_alignment.get(LE),
                    h.file_alignment.get(LE),
                    Rva(h.address_of_entry_point.get(LE)),
                )
            }
            _ => return Err(Error::Malformed("optional header magic")),
        };
        let alignment = Alignment::new(section_alignment, file_alignment)?;
        let declared_image_size = image_size;
        let image_size = declared_image_size
            .checked_next_multiple_of(alignment.section)
            .ok_or(Error::Overflow("image extent"))?;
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
        let sections = parse_sections(
            raw_sections,
            headers,
            image_size,
            data.len(),
            alignment,
            budget,
        )?;
        let mut file_mappings = Vec::new();
        budget.allocate(&mut file_mappings, sections.len() + 1)?;
        file_mappings.push(FileMapping::new(FileOffset(0), headers, Rva(0)));
        for section in &sections {
            if section.mapped_available != 0 {
                file_mappings.push(FileMapping::new(
                    section.mapped_file_offset,
                    section.mapped_available,
                    section.rva,
                ));
            }
        }
        budget.sort(file_mappings.len())?;
        sort_by_key(&mut file_mappings, budget, |entry| (entry.start, entry.rva))?;
        file_map::index(&mut file_mappings);
        Ok(Self {
            data,
            id,
            kind,
            machine: header.machine.get(LE).0,
            relocations_stripped: header.characteristics.get(LE).0
                & pe::IMAGE_FILE_RELOCS_STRIPPED.0
                != 0,
            base,
            entry,
            image_size,
            declared_image_size,
            headers,
            directories,
            sections,
            file_mappings,
            section_alignment,
            file_alignment,
        })
    }

    pub fn id(&self) -> ImageId {
        self.id
    }

    pub fn kind(&self) -> PeKind {
        self.kind
    }

    pub fn machine(&self) -> u16 {
        self.machine
    }

    /// Whether the headers say that the image has no relocations, so that the
    /// loader keeps it at its base.
    pub(crate) fn relocations_stripped(&self) -> bool {
        self.relocations_stripped
    }

    /// Where the loader enters the image, if the headers name an address.
    pub(crate) fn entry_point(&self) -> Option<Va> {
        (self.entry.0 != 0)
            .then(|| self.base.checked_add_rva(self.entry))
            .flatten()
    }

    pub fn image_base(&self) -> Va {
        self.base
    }

    pub fn image_size(&self) -> u32 {
        self.image_size
    }

    pub fn declared_image_size(&self) -> u32 {
        self.declared_image_size
    }

    pub fn section_alignment(&self) -> u32 {
        self.section_alignment
    }

    pub fn file_alignment(&self) -> u32 {
        self.file_alignment
    }

    pub fn sections(&self) -> &[Section] {
        &self.sections
    }

    /// The bytes this view was parsed from. Multi-byte access must still be
    /// bounded by a mapping; this is exposed for offset-based readers.
    pub fn data(&self) -> &'a [u8] {
        self.data
    }

    pub fn headers_size(&self) -> u32 {
        self.headers
    }

    pub fn rva_to_va(&self, rva: Rva) -> Option<Va> {
        (rva.0 < self.image_size)
            .then(|| self.base.checked_add_rva(rva))
            .flatten()
    }

    pub fn va_to_rva(&self, va: Va) -> Option<Rva> {
        crate::look();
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
        let (section, delta) = self.section_at_inner(rva)?;
        let body = section.content_size();
        let end = if delta < body {
            body
        } else {
            section.mapped_size
        };
        if delta < section.mapped_available {
            let offset = FileOffset(section.mapped_file_offset.0 + u64::from(delta));
            let available = section.mapped_available.min(end) - delta;
            if delta < body {
                Some(AddressRegion::File { offset, available })
            } else {
                Some(AddressRegion::Padding {
                    offset: Some(offset),
                    available,
                })
            }
        } else if delta < section.mapped_raw {
            Some(AddressRegion::Truncated {
                missing: section.mapped_raw.min(end) - delta,
            })
        } else if delta < body {
            Some(AddressRegion::ZeroFill {
                available: body - delta,
            })
        } else {
            Some(AddressRegion::Padding {
                offset: None,
                available: end - delta,
            })
        }
    }

    pub fn code_class(&self, va: Va) -> CodeClass {
        let Some(rva) = self.va_to_rva(va) else {
            return CodeClass::Outside;
        };
        let Some(section) = self.section_at(rva) else {
            return CodeClass::Outside;
        };
        if !section.executable || rva.0 - section.rva.0 >= section.content_size() {
            return CodeClass::Outside;
        }
        match self.region(rva) {
            Some(AddressRegion::File { available, .. }) if available > 0 => CodeClass::Code,
            _ => CodeClass::Unbacked,
        }
    }

    pub fn is_code_extent(&self, va: Va) -> bool {
        self.code_class(va) != CodeClass::Outside
    }

    pub fn rva_to_offset(&self, rva: Rva) -> Option<FileOffset> {
        match self.region(rva)? {
            AddressRegion::File { offset, .. } => Some(offset),
            AddressRegion::Padding { offset, .. } => offset,
            _ => None,
        }
    }

    /// Visits each file-backed mapping, ordered by its physical start and then RVA.
    /// Shared bytes can map to several RVAs, including an alias of the headers.
    pub fn visit_offset_rvas(
        &self,
        offset: FileOffset,
        budget: &mut Budget,
        mut callback: impl FnMut(Rva),
    ) -> Result<()> {
        file_map::visit(&self.file_mappings, offset, budget, &mut callback)
    }

    pub fn section_at(&self, rva: Rva) -> Option<&Section> {
        self.section_at_inner(rva).map(|(section, _)| section)
    }

    fn section_at_inner(&self, rva: Rva) -> Option<(&Section, u32)> {
        let index = self
            .sections
            .partition_point(|s| {
                crate::look();
                s.rva <= rva
            })
            .checked_sub(1)?;
        crate::look();
        let section = &self.sections[index];
        let delta = rva.0 - section.rva.0;
        (delta < section.mapped_size).then_some((section, delta))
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
        if rva.0 < self.headers {
            return Ok(&self.data[rva.0 as usize..self.headers as usize]);
        }
        if let Some((section, delta)) = self.section_at_inner(rva)
            && delta < section.mapped_available
        {
            return Ok(&self.section_bytes(section)[delta as usize..]);
        }
        Err(Error::Malformed("RVA has no file bytes"))
    }

    pub(crate) fn section_bytes(&self, section: &Section) -> &'a [u8] {
        let first = section.mapped_file_offset.0 as usize;
        self.data
            .get(first..first + section.mapped_available as usize)
            .unwrap_or_default()
    }

    /// The bytes that the file has for the headers and then for each section,
    /// with the address of the first one of each.
    pub(crate) fn mapped_parts(&self) -> impl Iterator<Item = (Rva, &'a [u8])> {
        let headers = (Rva(0), &self.data[..self.headers as usize]);
        let sections = self.sections.iter();
        std::iter::once(headers)
            .chain(sections.map(|section| (section.rva, self.section_bytes(section))))
    }

    /// Whether the file ends before the bytes that a section declares.
    pub fn is_cut(&self) -> bool {
        self.sections.iter().any(|section| {
            crate::look();
            section.mapped_available < section.mapped_raw
        })
    }

    /// The bytes that the file has for the headers or the section that holds
    /// `rva`, with the address of the first one.
    pub(crate) fn mapped_part(&self, rva: Rva) -> Option<(Rva, &'a [u8])> {
        let (rvas, bytes) = self.mapped_region(rva)?;
        Some((Rva(rvas.start), bytes))
    }

    /// The addresses of the headers or of the section that holds `rva`, and
    /// the bytes that the file has for them.
    pub(crate) fn mapped_region(&self, rva: Rva) -> Option<(Range<u32>, &'a [u8])> {
        if rva.0 < self.headers {
            return Some((0..self.headers, &self.data[..self.headers as usize]));
        }
        let (section, _) = self.section_at_inner(rva)?;
        let first = section.rva.0;
        let rvas = first..first + section.mapped_size;
        Some((rvas, self.section_bytes(section)))
    }

    /// The byte that the loader leaves at `rva`, zero after those of the file
    /// until the end of the last page of a section. `None` where nothing is
    /// mapped or the file ends before its bytes.
    pub(crate) fn loaded_byte(&self, rva: Rva) -> Option<u8> {
        if rva.0 < self.headers {
            return self.data.get(rva.0 as usize).copied();
        }
        let (section, delta) = self.section_at_inner(rva)?;
        match self.section_bytes(section).get(delta as usize) {
            Some(&byte) => Some(byte),
            None => (delta >= section.mapped_raw).then_some(0),
        }
    }

    /// The data directory `index`, or `None` without one. Relocations of size
    /// 0 are none, whatever their address, as the loader takes them.
    pub(crate) fn directory(&self, index: usize) -> Result<Option<Directory>> {
        let Some(dir) = self.directories.get(index) else {
            return Ok(None);
        };
        let rva = Rva(dir.virtual_address.get(LE));
        let size = dir.size.get(LE);
        if size == 0 && (rva.0 == 0 || index == pe::IMAGE_DIRECTORY_ENTRY_BASERELOC) {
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
        self.section_at_inner(rva)
            .is_some_and(|(section, delta)| bytes <= section.mapped_size - delta)
    }
}

#[derive(Clone, Copy)]
struct Alignment {
    section: u32,
    flat: bool,
}

impl Alignment {
    fn new(section: u32, file: u32) -> Result<Self> {
        // This static mapper uses the 4 KiB page convention of the Delphi corpus.
        let flat = section < 4096;
        if !section.is_power_of_two()
            || !file.is_power_of_two()
            || file > section
            || (flat && file != section)
            || (!flat && !(512..=65536).contains(&file))
        {
            return Err(Error::Malformed("section and file alignment"));
        }
        Ok(Self { section, flat })
    }
}

fn parse_sections(
    raw_sections: &[pe::ImageSectionHeader],
    headers: u32,
    image_size: u32,
    file_len: usize,
    alignment: Alignment,
    budget: &mut Budget,
) -> Result<Vec<Section>> {
    let mut sections = Vec::new();
    budget.allocate(&mut sections, raw_sections.len())?;
    for raw in raw_sections {
        let raw_size = raw.size_of_raw_data.get(LE);
        let virtual_size = raw.virtual_size.get(LE);
        let rva = Rva(raw.virtual_address.get(LE));
        let offset = u64::from(raw.pointer_to_raw_data.get(LE));
        let body = if virtual_size == 0 {
            raw_size
        } else {
            virtual_size
        };
        if body == 0 {
            continue;
        }
        let mapped_size = body
            .checked_next_multiple_of(alignment.section)
            .ok_or(Error::Overflow("section extent"))?;
        if rva.0 < headers
            || !rva.0.is_multiple_of(alignment.section)
            || rva
                .checked_add(mapped_size)
                .ok_or(Error::Overflow("section RVA"))?
                .0
                > image_size
        {
            return Err(Error::Malformed("section image range or alignment"));
        }
        if alignment.flat && raw_size != 0 && offset != u64::from(rva.0) {
            return Err(Error::Malformed(
                "non-flat file offset in low-alignment image",
            ));
        }
        if offset == 0 && raw_size != 0 {
            return Err(Error::Malformed("raw section without file offset"));
        }
        // Page-aligned images use sector boundaries for the mapped file start.
        // Keep the declared extent and do not infer bytes after its raw end.
        let start = if alignment.flat {
            offset
        } else {
            offset & !511
        };
        let mapped_raw = if raw_size == 0 {
            0
        } else {
            (offset - start + u64::from(raw_size)).min(u64::from(mapped_size)) as u32
        };
        sections.push(Section {
            name: raw.name,
            rva,
            virtual_size,
            mapped_size,
            file_offset: FileOffset(offset),
            raw_size,
            executable: raw.characteristics.get(LE).0 & pe::IMAGE_SCN_MEM_EXECUTE.0 != 0,
            writable: raw.characteristics.get(LE).0 & pe::IMAGE_SCN_MEM_WRITE.0 != 0,
            available: ((file_len as u64)
                .saturating_sub(offset)
                .min(u64::from(raw_size))) as u32,
            mapped_file_offset: FileOffset(start),
            mapped_raw,
            mapped_available: ((file_len as u64)
                .saturating_sub(start)
                .min(u64::from(mapped_raw))) as u32,
        });
    }
    budget.sort(sections.len())?;
    sort_by_key(&mut sections, budget, |s| s.rva)?;
    if sections
        .windows(2)
        .any(|pair| pair[0].rva.0 + pair[0].mapped_size > pair[1].rva.0)
    {
        return Err(Error::Malformed("ambiguous overlapping section RVAs"));
    }
    Ok(sections)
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

#[cfg(test)]
impl PeView<'_> {
    /// The view with the identity of `other`, as if the digests of their
    /// bytes were equal.
    pub(crate) fn sharing_id(mut self, other: &PeView<'_>) -> Self {
        self.id = other.id;
        self
    }
}
