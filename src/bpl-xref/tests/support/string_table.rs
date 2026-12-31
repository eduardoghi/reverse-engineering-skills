//! An image without relocations, with one section, AnsiString literals and
//! one string table, shared by the tests of `str` and of the library.

#![allow(dead_code)]

pub const BASE: u64 = 0x40_0000;
pub const RAW: usize = 0x400;
pub const OPTIONAL: usize = 0x98;
pub const RVA: u32 = 0x1000;

pub fn put_u16(data: &mut [u8], offset: usize, value: u16) {
    data[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
}

pub fn put_u32(data: &mut [u8], offset: usize, value: u32) {
    data[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

/// A PE32 image without relocations, with one section of `raw_size` bytes.
pub fn image(raw_size: usize) -> Vec<u8> {
    let mut data = vec![0; RAW + raw_size];
    data[..2].copy_from_slice(b"MZ");
    put_u32(&mut data, 0x3c, 0x80);
    data[0x80..0x84].copy_from_slice(b"PE\0\0");
    put_u16(&mut data, 0x84, 0x14c);
    put_u16(&mut data, 0x86, 1);
    let section = OPTIONAL + 96 + 16 * 8;
    put_u16(&mut data, 0x94, (section - OPTIONAL) as u16);
    put_u16(&mut data, OPTIONAL, 0x10b);
    put_u32(&mut data, OPTIONAL + 28, BASE as u32);
    put_u32(&mut data, OPTIONAL + 32, 0x1000);
    put_u32(&mut data, OPTIONAL + 36, 0x200);
    put_u32(
        &mut data,
        OPTIONAL + 56,
        RVA + (raw_size as u32).next_multiple_of(0x1000),
    );
    put_u32(&mut data, OPTIONAL + 60, RAW as u32);
    put_u32(&mut data, OPTIONAL + 92, 16);
    data[section..section + 5].copy_from_slice(b".text");
    put_u32(&mut data, section + 8, raw_size as u32);
    put_u32(&mut data, section + 12, RVA);
    put_u32(&mut data, section + 16, raw_size as u32);
    put_u32(&mut data, section + 20, RAW as u32);
    put_u32(&mut data, section + 36, 0x6000_0020);
    data
}

pub fn at(rva: u32) -> usize {
    RAW + (rva - RVA) as usize
}

pub fn va(rva: u32) -> u64 {
    BASE + u64::from(rva)
}

/// An AnsiString literal (reference count -1, length, text) at `rva`.
pub fn ansi_literal(data: &mut [u8], rva: u32, text: &[u8]) {
    let offset = at(rva);
    data[offset - 8..offset - 4].fill(0xff);
    put_u32(data, offset - 4, text.len() as u32);
    data[offset..offset + text.len()].copy_from_slice(text);
}

/// One string table of one string at RVA `0x1300`, as the resource directory
/// at `0x1100` describes it.
pub fn table_image(body: &[u8]) -> Vec<u8> {
    let mut data = image(0x800);
    put_u32(&mut data, OPTIONAL + 96 + 2 * 8, 0x1100);
    put_u32(&mut data, OPTIONAL + 96 + 2 * 8 + 4, 0x200);
    let root = at(0x1100);
    put_u16(&mut data, root + 14, 1);
    put_u32(&mut data, root + 16, 6);
    put_u32(&mut data, root + 20, 0x8000_0000 | 0x30);
    let kind = at(0x1130);
    put_u16(&mut data, kind + 14, 1);
    put_u32(&mut data, kind + 16, 4096);
    put_u32(&mut data, kind + 20, 0x8000_0000 | 0x50);
    let language = at(0x1150);
    put_u16(&mut data, language + 14, 1);
    put_u32(&mut data, language + 16, 0x409);
    put_u32(&mut data, language + 20, 0x70);
    let entry = at(0x1170);
    put_u32(&mut data, entry, 0x1300);
    put_u32(&mut data, entry + 4, body.len() as u32);
    data[at(0x1300)..at(0x1300) + body.len()].copy_from_slice(body);
    data
}
