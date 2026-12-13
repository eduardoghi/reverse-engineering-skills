#![forbid(unsafe_code)]

use bpl_xref::x86::{DecodeError, Decoder, RegionKind};
use bpl_xref::{Budget, Limits, PeKind, PeView, Va};
use iced_x86::{OpAccess, Register};

const OPTIONAL: usize = 0x98;
const HEADERS: usize = 0x400;
const RAW: usize = 0x200;
const BASE: u64 = 0x400000;
const TEXT_RVA: u32 = 0x1000;
const DATA_RVA: u32 = 0x2000;

type Section<'a> = (&'a [u8], u32, &'a [u8], u32, u32);

fn put_u16(data: &mut [u8], offset: usize, value: u16) {
    data[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
}

fn put_u32(data: &mut [u8], offset: usize, value: u32) {
    data[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

fn put_u64(data: &mut [u8], offset: usize, value: u64) {
    data[offset..offset + 8].copy_from_slice(&value.to_le_bytes());
}

fn image(text: &[u8], text_virtual: u32, text_raw: u32, data: &[u8]) -> Vec<u8> {
    let sections: [Section<'_>; 2] = [
        (b".text", TEXT_RVA, text, text_virtual, text_raw),
        (
            b".data",
            DATA_RVA,
            data,
            data.len() as u32,
            data.len() as u32,
        ),
    ];
    let mut raw_offsets = Vec::new();
    let mut raw_size = HEADERS;
    for (_, _, body, _, _) in &sections {
        raw_offsets.push(raw_size);
        raw_size += body.len().div_ceil(RAW) * RAW;
    }
    let mut bytes = vec![0u8; raw_size];
    bytes[..2].copy_from_slice(b"MZ");
    put_u32(&mut bytes, 0x3c, 0x80);
    bytes[0x80..0x84].copy_from_slice(b"PE\0\0");
    put_u16(&mut bytes, 0x84, 0x14c);
    put_u16(&mut bytes, 0x86, sections.len() as u16);
    let table = OPTIONAL + 96 + 16 * 8;
    put_u16(&mut bytes, 0x94, (table - OPTIONAL) as u16);
    put_u16(&mut bytes, OPTIONAL, 0x10b);
    put_u32(&mut bytes, OPTIONAL + 28, BASE as u32);
    put_u32(&mut bytes, OPTIONAL + 32, 0x1000);
    put_u32(&mut bytes, OPTIONAL + 36, RAW as u32);
    let mut end = 0u32;
    for (_, rva, _, virtual_size, _) in &sections {
        end = end.max(rva + virtual_size);
    }
    put_u32(&mut bytes, OPTIONAL + 56, end.next_multiple_of(0x1000));
    put_u32(&mut bytes, OPTIONAL + 60, HEADERS as u32);
    put_u32(&mut bytes, OPTIONAL + 92, 16);
    for (index, (name, rva, body, virtual_size, raw_size)) in sections.iter().enumerate() {
        let header = table + index * 40;
        bytes[header..header + name.len()].copy_from_slice(name);
        put_u32(&mut bytes, header + 8, *virtual_size);
        put_u32(&mut bytes, header + 12, *rva);
        put_u32(&mut bytes, header + 16, *raw_size);
        put_u32(&mut bytes, header + 20, raw_offsets[index] as u32);
        put_u32(
            &mut bytes,
            header + 36,
            if index == 0 { 0x60000020 } else { 0xC0000040 },
        );
        let start = raw_offsets[index];
        bytes[start..start + body.len()].copy_from_slice(body);
    }
    bytes
}

fn pe64_image() -> Vec<u8> {
    let mut data = vec![0u8; 0x600];
    data[..2].copy_from_slice(b"MZ");
    put_u32(&mut data, 0x3c, 0x80);
    data[0x80..0x84].copy_from_slice(b"PE\0\0");
    put_u16(&mut data, 0x84, 0x8664);
    put_u16(&mut data, 0x86, 1);
    let section_table = OPTIONAL + 0xf0 + 16 * 8;
    put_u16(&mut data, 0x94, 0xf0);
    put_u16(&mut data, OPTIONAL, 0x20b);
    put_u64(&mut data, OPTIONAL + 24, 0x1_4000_0000);
    put_u32(&mut data, OPTIONAL + 32, 0x1000);
    put_u32(&mut data, OPTIONAL + 36, 0x200);
    put_u32(&mut data, OPTIONAL + 56, 0x2000);
    put_u32(&mut data, OPTIONAL + 60, 0x400);
    put_u32(&mut data, OPTIONAL + 108, 16);
    let header = section_table;
    data[header..header + 5].copy_from_slice(b".text");
    put_u32(&mut data, header + 8, 0x200);
    put_u32(&mut data, header + 12, 0x1000);
    put_u32(&mut data, header + 16, 0x200);
    put_u32(&mut data, header + 20, 0x400);
    put_u32(&mut data, header + 36, 0x60000020);
    data[0x400] = 0x90;
    data
}

fn parse(data: &[u8]) -> (PeView<'_>, Budget) {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    (view, budget)
}

#[test]
fn decodes_file_backed_executable_code() {
    let data = image(&[0x90, 0x90], 2, 2, &[]);
    let (view, mut budget) = parse(&data);
    let mut decoder = Decoder::new(&view, &mut budget).unwrap();
    let instruction = decoder
        .decode(Va(BASE + u64::from(TEXT_RVA)), &mut budget)
        .unwrap();
    assert_eq!(instruction.len, 1);
    assert_eq!(instruction.address, Va(BASE + u64::from(TEXT_RVA)));
}

#[test]
fn refuses_zero_fill_without_file_backing() {
    let data = image(&[0x90, 0x90], 0x10, 2, &[]);
    let (view, mut budget) = parse(&data);
    let mut decoder = Decoder::new(&view, &mut budget).unwrap();
    let error = decoder
        .decode(Va(BASE + u64::from(TEXT_RVA) + 8), &mut budget)
        .unwrap_err();
    assert!(matches!(
        error,
        DecodeError::Unbacked {
            kind: RegionKind::ZeroFill,
            ..
        }
    ));
}

#[test]
fn refuses_non_executable_sections() {
    let data = image(&[0x90], 1, 1, &[0x90]);
    let (view, mut budget) = parse(&data);
    let mut decoder = Decoder::new(&view, &mut budget).unwrap();
    let error = decoder
        .decode(Va(BASE + u64::from(DATA_RVA)), &mut budget)
        .unwrap_err();
    assert!(matches!(error, DecodeError::NotExecutable(_)));
}

#[test]
fn does_not_cross_a_section_boundary() {
    // The next section is physically contiguous but belongs to another RVA
    // region. E9 needs four bytes and must be reported truncated.
    let data = image(&[0xe9], 1, 1, &[0x00, 0x00, 0x00, 0x00]);
    let (view, mut budget) = parse(&data);
    let mut decoder = Decoder::new(&view, &mut budget).unwrap();
    let error = decoder
        .decode(Va(BASE + u64::from(TEXT_RVA)), &mut budget)
        .unwrap_err();
    assert!(matches!(error, DecodeError::Truncated { available: 1, .. }));
}

#[test]
fn budget_is_charged_before_decoding_the_window() {
    let data = image(&[0x90], 1, 1, &[]);
    let (view, _) = parse(&data);
    let mut budget = Budget::new(Limits {
        memory_bytes: u64::MAX,
        work: 0,
        ..Limits::default()
    });
    let mut decoder = Decoder::new(&view, &mut budget).unwrap();
    let error = decoder
        .decode(Va(BASE + u64::from(TEXT_RVA)), &mut budget)
        .unwrap_err();
    assert!(matches!(error, DecodeError::Budget(_)));
}

#[test]
fn semantic_collection_is_charged_before_the_instruction() {
    let data = image(&[0x90], 1, 1, &[]);
    let (view, _) = parse(&data);
    let mut budget = Budget::new(Limits {
        memory_bytes: u64::MAX,
        work: 1,
        ..Limits::default()
    });
    let mut decoder = Decoder::new(&view, &mut budget).unwrap();
    let error = decoder
        .decode(Va(BASE + u64::from(TEXT_RVA)), &mut budget)
        .unwrap_err();
    assert!(matches!(error, DecodeError::Budget(_)));
}

#[test]
fn decode_and_semantic_work_are_charged_before_collection() {
    let data = image(&[0x90], 1, 1, &[]);
    let (view, _) = parse(&data);
    let mut budget = Budget::new(Limits {
        memory_bytes: u64::MAX,
        work: 40,
        ..Limits::default()
    });
    let mut decoder = Decoder::new(&view, &mut budget).unwrap();
    let error = decoder
        .decode(Va(BASE + u64::from(TEXT_RVA)), &mut budget)
        .unwrap_err();
    assert!(matches!(error, DecodeError::Budget(_)));
}

#[test]
fn decoder_initialization_is_charged() {
    let data = image(&[0x90], 1, 1, &[]);
    let (view, _) = parse(&data);
    let mut budget = Budget::new(Limits {
        memory_bytes: 1,
        work: u64::MAX,
        ..Limits::default()
    });
    assert!(Decoder::new(&view, &mut budget).is_err());
}

#[test]
fn rejects_pe32_plus_and_arm_images() {
    let pe64 = pe64_image();
    let (view, _) = parse(&pe64);
    let mut budget = Budget::default();
    assert!(matches!(
        Decoder::new(&view, &mut budget),
        Err(DecodeError::UnsupportedImage {
            kind: PeKind::Pe32Plus,
            machine: 0x8664,
        })
    ));

    let mut arm = image(&[0x90], 1, 1, &[]);
    put_u16(&mut arm, 0x84, 0x1c4);
    let (view, _) = parse(&arm);
    let mut budget = Budget::default();
    assert!(matches!(
        Decoder::new(&view, &mut budget),
        Err(DecodeError::UnsupportedImage { machine: 0x1c4, .. })
    ));
}

#[test]
fn rejects_an_image_outside_the_32_bit_address_space() {
    let mut data = image(&[0x90], 0x1000, 1, &[]);
    put_u32(&mut data, OPTIONAL + 28, 0xffff_f000);
    put_u32(&mut data, OPTIONAL + 56, 0x2000);
    let mut budget = Budget::default();
    assert!(PeView::parse(&data, &mut budget).is_err());
}

#[test]
fn exact_register_access_recovers_partial_and_implicit_registers() {
    let data = image(&[0x9f, 0x9e, 0xb0, 0x01, 0xb4, 0x02], 6, 6, &[]);
    let (view, mut budget) = parse(&data);
    let mut decoder = Decoder::new(&view, &mut budget).unwrap();
    let base = Va(BASE + u64::from(TEXT_RVA));
    let cases: [(u64, Register, OpAccess); 4] = [
        (0, Register::AH, OpAccess::Write),
        (1, Register::AH, OpAccess::Read),
        (2, Register::AL, OpAccess::Write),
        (4, Register::AH, OpAccess::Write),
    ];
    for (offset, register, access) in cases {
        let va = Va(base.0 + offset);
        let instruction = decoder.decode(va, &mut budget).unwrap();
        assert!(
            instruction.access.write_gpr.contains(Register::EAX)
                || instruction.access.read_gpr.contains(Register::EAX)
        );
        let mut exact = Vec::new();
        decoder
            .for_each_exact_register_access(va, &mut budget, |reg, acc| {
                exact.push((reg, acc));
            })
            .unwrap();
        assert!(
            exact.contains(&(register, access)),
            "missing {register:?} {access:?} in {exact:?}"
        );
    }
}

#[test]
fn exact_register_access_is_budgeted() {
    let data = image(&[0x9f], 1, 1, &[]);
    let (view, _) = parse(&data);
    let mut budget = Budget::new(Limits {
        memory_bytes: u64::MAX,
        work: 1,
        ..Limits::default()
    });
    let mut decoder = Decoder::new(&view, &mut budget).unwrap();
    let error = decoder
        .for_each_exact_register_access(Va(BASE + u64::from(TEXT_RVA)), &mut budget, |_, _| {})
        .unwrap_err();
    assert!(matches!(error, DecodeError::Budget(_)));
}
