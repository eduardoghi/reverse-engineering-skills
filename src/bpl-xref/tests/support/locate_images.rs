//! Synthetic images with exports and one import, shared by the Locator tests
//! and the accounting tests of the library.

#![allow(dead_code)]

pub const BASE: u64 = 0x40_0000;
pub const HEADERS: usize = 0x400;
pub const OPTIONAL: usize = 0x98;
pub const TEXT_RVA: u32 = 0x1000;
pub const TEXT_RAW: usize = 0x2000;
pub const DATA_RVA: u32 = 0x4000;
pub const DATA_RAW: usize = 0x1000;
pub const IMAGE_SIZE: u32 = 0x5000;
pub const EXPORT_RVA: u32 = 0x4100;
pub const IMPORT_RVA: u32 = 0x4800;
pub const RELOC_RVA: u32 = 0x5000;
pub const RELOC_RAW: usize = 0x200;

pub fn put16(data: &mut [u8], offset: usize, value: u16) {
    data[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
}

pub fn put32(data: &mut [u8], offset: usize, value: u32) {
    data[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

/// A PE32 image with one executable section, one data section, any number
/// of named exports and at most one import.
pub struct Pe {
    pub text: Vec<u8>,
    /// Virtual size of the executable section. Above `TEXT_RAW`, the tail
    /// has no file bytes.
    pub text_virtual: u32,
    pub data: Vec<u8>,
    pub exports: Vec<(String, u32)>,
    /// Imported name and the RVA of its IAT slot.
    pub import: Option<(String, u32)>,
    /// RVAs of HIGHLOW relocations. When there is any, a `.reloc` section
    /// follows the data section.
    pub relocations: Vec<u32>,
}

impl Pe {
    pub fn new() -> Self {
        Self {
            text: vec![0xcc; TEXT_RAW],
            text_virtual: TEXT_RAW as u32,
            data: vec![0; DATA_RAW],
            exports: Vec::new(),
            import: None,
            relocations: Vec::new(),
        }
    }

    pub fn code(&mut self, rva: u32, bytes: &[u8]) -> &mut Self {
        let offset = (rva - TEXT_RVA) as usize;
        self.text[offset..offset + bytes.len()].copy_from_slice(bytes);
        self
    }

    /// Writes the address of `target` at `rva` of `.text`, relocated.
    pub fn pointer(&mut self, rva: u32, target: u32) -> &mut Self {
        self.code(rva, &(BASE as u32 + target).to_le_bytes());
        self.relocations.push(rva);
        self
    }

    pub fn export(&mut self, name: &str, rva: u32) -> &mut Self {
        self.exports.push((name.to_owned(), rva));
        self
    }

    /// A function at `rva` with a try/finally whose stub, 0x26 bytes in, jumps
    /// to `HandleFinally`, exported at `handle_finally`, and back to the
    /// finally body with a short jump. Returns the address after its `ret`,
    /// 9 bytes past the start of the stub.
    pub fn finally_frame(&mut self, rva: u32, handle_finally: u32) -> u32 {
        let va = |rva: u32| (BASE as u32 + rva).to_le_bytes();
        let stub = rva + 0x26;
        // push ebp; mov ebp, esp; xor eax, eax; push ebp; push stub;
        // push fs:[eax]; mov fs:[eax], esp; nop * 4; xor eax, eax; pop edx;
        // pop ecx; pop ecx; mov fs:[eax], edx; push continuation
        let mut body = vec![0x55, 0x8b, 0xec, 0x31, 0xc0, 0x55, 0x68];
        body.extend_from_slice(&va(stub));
        body.extend_from_slice(&[0x64, 0xff, 0x30, 0x64, 0x89, 0x20]);
        body.extend_from_slice(&[0x90, 0x90, 0x90, 0x90]);
        body.extend_from_slice(&[0x33, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10, 0x68]);
        body.extend_from_slice(&va(stub + 7));
        // The finally body, `mov al, 0xb8; nop`, and its ret.
        body.extend_from_slice(&[0xb0, 0xb8, 0x90, 0xc3, 0xe9]);
        body.extend_from_slice(&handle_finally.wrapping_sub(stub + 5).to_le_bytes());
        // jmp to the finally body; pop ebp; ret
        body.extend_from_slice(&[0xeb, 0xf5, 0x5d, 0xc3]);
        self.export("@System@@HandleFinally$qqrv", handle_finally);
        self.code(rva, &body);
        rva + body.len() as u32
    }

    /// One block per page, each entry `3 << 12 | offset`, padded to 4.
    fn relocation_blocks(&self) -> Vec<u8> {
        let mut relocations = self.relocations.clone();
        relocations.sort_unstable();
        let mut directory = Vec::new();
        let mut pages: Vec<u32> = relocations.iter().map(|rva| rva & !0xfff).collect();
        pages.dedup();
        for page in pages {
            let mut words: Vec<u16> = relocations
                .iter()
                .filter(|rva| *rva & !0xfff == page)
                .map(|rva| 0x3000 | (rva & 0xfff) as u16)
                .collect();
            if words.len() % 2 == 1 {
                words.push(0);
            }
            directory.extend_from_slice(&page.to_le_bytes());
            directory.extend_from_slice(&(8 + 2 * words.len() as u32).to_le_bytes());
            for word in words {
                directory.extend_from_slice(&word.to_le_bytes());
            }
        }
        directory
    }

    pub fn build(&self) -> Vec<u8> {
        let relocated = !self.relocations.is_empty();
        let directory = self.relocation_blocks();
        let raw = directory.len().next_multiple_of(RELOC_RAW);
        let mut data = vec![0u8; HEADERS + TEXT_RAW + DATA_RAW + raw];
        data[..2].copy_from_slice(b"MZ");
        put32(&mut data, 0x3c, 0x80);
        data[0x80..0x84].copy_from_slice(b"PE\0\0");
        put16(&mut data, 0x84, 0x14c);
        put16(&mut data, 0x86, if relocated { 3 } else { 2 });
        let table = OPTIONAL + 96 + 16 * 8;
        put16(&mut data, 0x94, (table - OPTIONAL) as u16);
        put16(&mut data, 0x96, 0x2102);
        put16(&mut data, OPTIONAL, 0x10b);
        put32(&mut data, OPTIONAL + 28, BASE as u32);
        put32(&mut data, OPTIONAL + 32, 0x1000);
        put32(&mut data, OPTIONAL + 36, 0x200);
        put32(
            &mut data,
            OPTIONAL + 56,
            if relocated {
                RELOC_RVA + 0x1000
            } else {
                IMAGE_SIZE
            },
        );
        put32(&mut data, OPTIONAL + 60, HEADERS as u32);
        put32(&mut data, OPTIONAL + 92, 16);
        let text = table;
        data[text..text + 5].copy_from_slice(b".text");
        put32(&mut data, text + 8, self.text_virtual);
        put32(&mut data, text + 12, TEXT_RVA);
        put32(&mut data, text + 16, TEXT_RAW as u32);
        put32(&mut data, text + 20, HEADERS as u32);
        put32(&mut data, text + 36, 0x6000_0020);
        let section = table + 40;
        data[section..section + 5].copy_from_slice(b".data");
        put32(&mut data, section + 8, DATA_RAW as u32);
        put32(&mut data, section + 12, DATA_RVA);
        put32(&mut data, section + 16, DATA_RAW as u32);
        put32(&mut data, section + 20, (HEADERS + TEXT_RAW) as u32);
        put32(&mut data, section + 36, 0xc000_0040);
        if relocated {
            let header = section + 40;
            data[header..header + 6].copy_from_slice(b".reloc");
            put32(&mut data, header + 8, raw as u32);
            put32(&mut data, header + 12, RELOC_RVA);
            put32(&mut data, header + 16, raw as u32);
            put32(
                &mut data,
                header + 20,
                (HEADERS + TEXT_RAW + DATA_RAW) as u32,
            );
            put32(&mut data, header + 36, 0x4200_0040);
            let offset = HEADERS + TEXT_RAW + DATA_RAW;
            data[offset..offset + directory.len()].copy_from_slice(&directory);
            put32(&mut data, OPTIONAL + 96 + 5 * 8, RELOC_RVA);
            put32(&mut data, OPTIONAL + 96 + 5 * 8 + 4, directory.len() as u32);
        }
        let text_offset = HEADERS;
        data[text_offset..text_offset + TEXT_RAW].copy_from_slice(&self.text);
        let data_offset = HEADERS + TEXT_RAW;
        data[data_offset..data_offset + DATA_RAW].copy_from_slice(&self.data);
        let at = |rva: u32| data_offset + (rva - DATA_RVA) as usize;
        if !self.exports.is_empty() {
            put32(&mut data, OPTIONAL + 96, EXPORT_RVA);
            put32(&mut data, OPTIONAL + 100, 0x28);
            let count = self.exports.len() as u32;
            let eat = EXPORT_RVA + 0x40;
            let names = eat + 4 * count;
            let ordinals = names + 4 * count;
            let mut strings = ordinals + 2 * count;
            let header = at(EXPORT_RVA);
            put32(&mut data, header + 16, 1);
            put32(&mut data, header + 20, count);
            put32(&mut data, header + 24, count);
            put32(&mut data, header + 28, eat);
            put32(&mut data, header + 32, names);
            put32(&mut data, header + 36, ordinals);
            let mut sorted: Vec<(usize, &(String, u32))> =
                self.exports.iter().enumerate().collect();
            sorted.sort_by(|a, b| a.1.0.cmp(&b.1.0));
            for (index, (name, rva)) in self.exports.iter().enumerate() {
                let _ = name;
                put32(&mut data, at(eat + 4 * index as u32), *rva);
            }
            for (position, (index, (name, _))) in sorted.into_iter().enumerate() {
                put32(&mut data, at(names + 4 * position as u32), strings);
                put16(&mut data, at(ordinals + 2 * position as u32), index as u16);
                let offset = at(strings);
                data[offset..offset + name.len()].copy_from_slice(name.as_bytes());
                strings += name.len() as u32 + 1;
            }
        }
        if let Some((name, slot)) = &self.import {
            put32(&mut data, OPTIONAL + 104, IMPORT_RVA);
            put32(&mut data, OPTIONAL + 108, 40);
            let lookup = IMPORT_RVA + 0x40;
            let module = IMPORT_RVA + 0x60;
            let hint = IMPORT_RVA + 0x80;
            put32(&mut data, at(IMPORT_RVA), lookup);
            put32(&mut data, at(IMPORT_RVA + 12), module);
            put32(&mut data, at(IMPORT_RVA + 16), *slot);
            put32(&mut data, at(lookup), hint);
            let offset = at(module);
            data[offset..offset + 13].copy_from_slice(b"KERNEL32.dll\0");
            let offset = at(hint + 2);
            data[offset..offset + name.len()].copy_from_slice(name.as_bytes());
            let iat = if (TEXT_RVA..TEXT_RVA + TEXT_RAW as u32).contains(slot) {
                HEADERS + (*slot - TEXT_RVA) as usize
            } else {
                at(*slot)
            };
            put32(&mut data, iat, hint);
            put32(&mut data, iat + 4, 0);
        }
        data
    }
}

/// The file `data` with one more section, of `size` bytes mapped.
pub fn with_section(mut data: Vec<u8>, rva: u32, bytes: &[u8], size: u32, flags: u32) -> Vec<u8> {
    let table = OPTIONAL + 96 + 16 * 8;
    let count = usize::from(data[0x86]);
    let word = |bytes: &[u8]| u32::from_le_bytes(bytes[12..16].try_into().unwrap());
    let mut headers: Vec<[u8; 40]> = data[table..table + 40 * count]
        .chunks(40)
        .map(|header| header.try_into().unwrap())
        .collect();
    let mut header = [0; 40];
    header[..5].copy_from_slice(b".more");
    let fields = [size, rva, bytes.len() as u32, data.len() as u32];
    for (at, field) in fields.into_iter().enumerate() {
        put32(&mut header, 8 + 4 * at, field);
    }
    put32(&mut header, 36, flags);
    headers.push(header);
    headers.sort_by_key(|header| word(header));
    for (at, header) in headers.iter().enumerate() {
        data[table + 40 * at..][..40].copy_from_slice(header);
    }
    data[0x86] += 1;
    data.extend_from_slice(bytes);
    let end = (rva + size).next_multiple_of(0x1000);
    if end > IMAGE_SIZE + 0x1000 {
        put32(&mut data, OPTIONAL + 56, end);
    }
    data
}

/// The flags of a section with code.
pub const CODE: u32 = 0x6000_0020;
