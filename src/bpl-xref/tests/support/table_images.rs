//! Synthetic images with jump tables, shared by the jump table tests and the
//! accounting tests of the library.

#![allow(dead_code)]

pub const BASE: u32 = 0x40_0000;
pub const TEXT_RVA: u32 = 0x1000;
pub const TEXT_RAW: usize = 0x1000;
pub const RELOC_RVA: u32 = 0x3000;
pub const RELOC_RAW: usize = 0x200;
pub const HEADERS: usize = 0x400;
pub const OPTIONAL: usize = 0x98;

pub fn put16(data: &mut [u8], offset: usize, value: u16) {
    data[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
}

pub fn put32(data: &mut [u8], offset: usize, value: u32) {
    data[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

/// Code assembled at increasing RVAs of `.text`.
pub struct Text {
    pub bytes: Vec<u8>,
}

impl Text {
    pub fn new() -> Self {
        Self {
            bytes: vec![0xcc; TEXT_RAW],
        }
    }

    pub fn at(&mut self, rva: u32, bytes: &[u8]) {
        let offset = (rva - TEXT_RVA) as usize;
        self.bytes[offset..offset + bytes.len()].copy_from_slice(bytes);
    }

    pub fn dword(&mut self, rva: u32, value: u32) {
        self.at(rva, &value.to_le_bytes());
    }

    /// `jcc rel8` or `jmp rel8` from `rva` to `target`.
    pub fn short(&mut self, rva: u32, opcode: u8, target: u32) {
        let delta = i64::from(target) - i64::from(rva + 2);
        self.at(rva, &[opcode, i8::try_from(delta).unwrap() as u8]);
    }

    /// `jmp [index*4+table]`, 7 bytes. `sib` selects the index register
    /// (0x85 for eax, 0x8d for ecx).
    pub fn table_jump(&mut self, rva: u32, sib: u8, table: u32) {
        let mut bytes = vec![0xff, 0x24, sib];
        bytes.extend_from_slice(&(BASE + table).to_le_bytes());
        self.at(rva, &bytes);
    }

    pub fn table(&mut self, rva: u32, targets: &[u32]) {
        for (position, &target) in targets.iter().enumerate() {
            self.dword(rva + 4 * position as u32, BASE + target);
        }
    }
}

/// A PE with `.text` and, when `relocations` is given, a `.reloc` section
/// with one HIGHLOW entry per listed RVA.
pub fn image(text: &Text, relocations: Option<&[u32]>) -> Vec<u8> {
    let sections = if relocations.is_some() { 2 } else { 1 };
    let mut data = vec![0u8; HEADERS + TEXT_RAW + RELOC_RAW];
    data[..2].copy_from_slice(b"MZ");
    put32(&mut data, 0x3c, 0x80);
    data[0x80..0x84].copy_from_slice(b"PE\0\0");
    put16(&mut data, 0x84, 0x14c);
    put16(&mut data, 0x86, sections);
    let table = OPTIONAL + 96 + 16 * 8;
    put16(&mut data, 0x94, (table - OPTIONAL) as u16);
    put16(&mut data, OPTIONAL, 0x10b);
    put32(&mut data, OPTIONAL + 28, BASE);
    put32(&mut data, OPTIONAL + 32, 0x1000);
    put32(&mut data, OPTIONAL + 36, 0x200);
    put32(&mut data, OPTIONAL + 56, 0x4000);
    put32(&mut data, OPTIONAL + 60, HEADERS as u32);
    put32(&mut data, OPTIONAL + 92, 16);
    data[table..table + 5].copy_from_slice(b".text");
    put32(&mut data, table + 8, TEXT_RAW as u32);
    put32(&mut data, table + 12, TEXT_RVA);
    put32(&mut data, table + 16, TEXT_RAW as u32);
    put32(&mut data, table + 20, HEADERS as u32);
    put32(&mut data, table + 36, 0x6000_0020);
    data[HEADERS..HEADERS + TEXT_RAW].copy_from_slice(&text.bytes);
    if let Some(relocations) = relocations {
        let header = table + 40;
        data[header..header + 6].copy_from_slice(b".reloc");
        put32(&mut data, header + 8, RELOC_RAW as u32);
        put32(&mut data, header + 12, RELOC_RVA);
        put32(&mut data, header + 16, RELOC_RAW as u32);
        put32(&mut data, header + 20, (HEADERS + TEXT_RAW) as u32);
        put32(&mut data, header + 36, 0x4200_0040);
        // One block per page, each entry `3 << 12 | offset`, padded to 4.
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
        let offset = HEADERS + TEXT_RAW;
        data[offset..offset + directory.len()].copy_from_slice(&directory);
        put32(&mut data, OPTIONAL + 96 + 5 * 8, RELOC_RVA);
        put32(&mut data, OPTIONAL + 96 + 5 * 8 + 4, directory.len() as u32);
    }
    data
}
