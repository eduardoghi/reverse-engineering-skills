//! Small PE files for the tests, built here for x86 and x64.

// Each test file uses its own part of this module
#![allow(dead_code)]

use pe_emu::{Arg, Call, Emu, Error, Image, Options, Ret, Returned};

pub const TEXT: u64 = 0x1000;
pub const DATA: u64 = 0x2000;
pub const RELOC: u64 = 0x3000;
pub const BASE32: u64 = 0x40_0000;
pub const BASE64: u64 = 0x1_4000_0000;

pub fn hex(text: &str) -> Vec<u8> {
    let digits: Vec<u8> = text.bytes().filter(|b| !b.is_ascii_whitespace()).collect();
    let digit = |b: u8| char::from(b).to_digit(16).expect("a hexadecimal digit") as u8;
    digits
        .chunks(2)
        .map(|p| digit(p[0]) << 4 | digit(p[1]))
        .collect()
}

/// What goes in the file. The functions are 0x40 bytes apart in `.text`, and `.data` has one page.
#[derive(Clone, Default)]
pub struct Pe {
    pub x64: bool,
    pub base: Option<u64>,
    pub functions: Vec<Vec<u8>>,
    pub dll: String,
    pub imports: Vec<String>,
    pub exports: Vec<(u32, String)>,
    /// Offsets in `.text` of 32-bit addresses, or of 64-bit ones on x64.
    pub relocations: Vec<u16>,
    pub data: Vec<(usize, Vec<u8>)>,
    /// RVA and size of the directory of thread variables.
    pub tls: Option<(u32, u32)>,
    /// A DLL that Windows loads at any address, and calls the first function of.
    pub library: bool,
    pub stamp: u32,
}

pub fn pe(functions: &[&str]) -> Pe {
    let functions = functions.iter().map(|f| hex(f)).collect();
    Pe {
        functions,
        dll: "ext.dll".into(),
        ..Pe::default()
    }
}

fn put(data: &mut [u8], at: usize, bytes: &[u8]) {
    data[at..at + bytes.len()].copy_from_slice(bytes);
}

fn dwords(values: &[u32]) -> Vec<u8> {
    values.iter().flat_map(|v| v.to_le_bytes()).collect()
}

impl Pe {
    pub fn x64(mut self) -> Self {
        self.x64 = true;
        self
    }

    /// Makes a DLL whose entry point, before the other functions, returns true.
    pub fn library(mut self, stamp: u32) -> Self {
        self.functions.insert(0, hex("b801000000 c3"));
        (self.library, self.stamp) = (true, stamp);
        self
    }

    pub fn imports(mut self, dll: &str, names: &[&str]) -> Self {
        self.dll = dll.into();
        self.imports = names.iter().map(|n| n.to_string()).collect();
        self
    }

    pub fn data(mut self, at: usize, bytes: &[u8]) -> Self {
        self.data.push((at, bytes.into()));
        self
    }

    pub fn base(&self) -> u64 {
        self.base.unwrap_or(if self.x64 { BASE64 } else { BASE32 })
    }

    fn data_section(&self) -> Vec<u8> {
        let mut data = vec![0; 0x1000];
        let word = if self.x64 { 8 } else { 4 };
        if !self.imports.is_empty() {
            // Descriptor at 0x200, slots at 0x400 and a copy of them at 0x800, names from 0xA00
            for (i, name) in self.imports.iter().enumerate() {
                let at = 0xA00 + 0x20 * i;
                put(&mut data, at + 2, name.as_bytes());
                for table in [0x800, 0x400] {
                    put(
                        &mut data,
                        table + word * i,
                        &(DATA as u32 + at as u32).to_le_bytes(),
                    );
                }
            }
            put(&mut data, 0x3E0, self.dll.as_bytes());
            let data_at = DATA as u32;
            put(
                &mut data,
                0x200,
                &dwords(&[data_at + 0x800, 0, 0, data_at + 0x3E0, data_at + 0x400]),
            );
        }
        if !self.exports.is_empty() {
            // Directory at 0x500, then functions, names, ordinals and texts
            let (at, count) = (DATA as u32 + 0x500, self.exports.len());
            let (functions, names, ordinals) = (0x540, 0x580, 0x5C0);
            let rva = |offset: usize| DATA as u32 + offset as u32;
            put(
                &mut data,
                0x500 + 20,
                &dwords(&[count as u32, count as u32]),
            );
            put(
                &mut data,
                0x500 + 28,
                &dwords(&[rva(functions), rva(names), rva(ordinals)]),
            );
            assert!(count <= 8 && at != 0);
            for (i, (function, name)) in self.exports.iter().enumerate() {
                let text = 0x600 + 0x40 * i;
                put(&mut data, text, name.as_bytes());
                put(&mut data, functions + 4 * i, &function.to_le_bytes());
                put(&mut data, names + 4 * i, &rva(text).to_le_bytes());
                put(&mut data, ordinals + 2 * i, &(i as u16).to_le_bytes());
            }
        }
        for (at, bytes) in &self.data {
            put(&mut data, *at, bytes);
        }
        data
    }

    pub fn build(&self) -> Vec<u8> {
        let mut text = Vec::new();
        for (i, function) in self.functions.iter().enumerate() {
            assert!(function.len() <= 0x40, "function {i} is too long");
            text.extend(function);
            text.resize(0x40 * (i + 1), 0xCC);
        }
        text.resize(text.len().max(0x200).next_multiple_of(0x200), 0xCC);
        assert!(text.len() <= 0x1000);
        let mut reloc = Vec::new();
        if self.library || !self.relocations.is_empty() {
            let kind = if self.x64 { 0xA000 } else { 0x3000 };
            let mut entries: Vec<u16> = self.relocations.iter().map(|r| kind | r).collect();
            entries.resize(entries.len().next_multiple_of(2), 0);
            reloc = dwords(&[TEXT as u32, 8 + 2 * entries.len() as u32]);
            reloc.extend(entries.iter().flat_map(|e| e.to_le_bytes()));
        }
        let mut directories = [(0, 0); 16];
        if !self.exports.is_empty() {
            directories[0] = (DATA as u32 + 0x500, 0x40);
        }
        if !self.imports.is_empty() {
            directories[1] = (DATA as u32 + 0x200, 40);
        }
        directories[5] = (RELOC as u32, reloc.len() as u32);
        if let Some(tls) = self.tls {
            directories[9] = tls;
        }
        reloc.resize(0x200, 0);
        let sections = [
            (".text", TEXT, text, 0x6000_0020u32),
            (".data", DATA, self.data_section(), 0xC000_0040),
            (".reloc", RELOC, reloc, 0x4200_0040),
        ];
        let base = self.base();
        let mut optional = vec![0x0B, if self.x64 { 2 } else { 1 }, 14, 0];
        optional.extend(dwords(&[0x200, 0x800, 0, TEXT as u32, TEXT as u32]));
        if self.x64 {
            optional.extend(base.to_le_bytes());
        } else {
            optional.extend(dwords(&[DATA as u32, base as u32]));
        }
        // The console, and for a DLL also a random base and no execution of data
        let kind = if self.library { 0x0140_0003 } else { 3 };
        optional.extend(dwords(&[0x1000, 0x200, 6, 0, 6, 0, 0x4000, 0x400, 0, kind]));
        let stack = [0x10_0000u64, 0x1000, 0x10_0000, 0x1000];
        for value in stack {
            let size = if self.x64 { 8 } else { 4 };
            optional.extend(&value.to_le_bytes()[..size]);
        }
        optional.extend(dwords(&[0, 16]));
        optional.extend(
            directories
                .iter()
                .flat_map(|(rva, size)| dwords(&[*rva, *size])),
        );

        let mut file = b"MZ".to_vec();
        file.resize(0x3C, 0);
        file.extend(dwords(&[0x40, 0x4550]));
        let machine: u16 = if self.x64 { 0x8664 } else { 0x14C };
        file.extend(machine.to_le_bytes());
        file.extend((sections.len() as u16).to_le_bytes());
        file.extend(dwords(&[self.stamp, 0, 0]));
        file.extend((optional.len() as u16).to_le_bytes());
        let kind = if self.x64 { 0x22u16 } else { 0x102 };
        file.extend((kind | u16::from(self.library) << 13).to_le_bytes());
        file.extend(&optional);
        let mut body = Vec::new();
        for (name, rva, raw, flags) in sections {
            let mut header = name.as_bytes().to_vec();
            header.resize(8, 0);
            header.extend(dwords(&[
                0x1000,
                rva as u32,
                raw.len() as u32,
                0x400 + body.len() as u32,
                0,
                0,
                0,
                flags,
            ]));
            file.extend(header);
            body.extend(raw);
        }
        file.resize(0x400, 0);
        file.extend(body);
        file
    }

    pub fn open(&self, options: Options) -> Emu {
        let image = Image::load(&self.build(), options.base, options.limits.memory)
            .expect("the image loads");
        Emu::new(image, options).expect("the emulator starts")
    }

    pub fn emu(&self) -> Emu {
        self.open(Options::default())
    }

    /// Address of a function.
    pub fn at(&self, index: usize) -> u64 {
        self.base() + TEXT + 0x40 * index as u64
    }
}

/// A call with the default limits.
pub fn to(addr: u64, args: &[Arg]) -> Call<'_> {
    Call {
        addr,
        this: None,
        args,
        conv: None,
        ret: Ret::Int,
        instructions: 200_000_000,
        seconds: 60.0,
        trace: false,
        reads: false,
    }
}

pub fn run(emu: &mut Emu, call: &Call) -> Result<Returned, Error> {
    emu.call(call, &mut |_, handler, _| {
        panic!("handler {handler} was not expected")
    })
}

pub fn value(emu: &mut Emu, call: &Call) -> u64 {
    run(emu, call).expect("the function returns").value
}

pub fn fault(emu: &mut Emu, call: &Call) -> String {
    match run(emu, call) {
        Err(Error::Fault(text)) => text,
        other => panic!("a fault was expected and not {other:?}"),
    }
}

pub fn refusal<T>(result: Result<T, Error>) -> String {
    match result {
        Err(Error::Refused(text)) => text,
        Err(other) => panic!("a refusal was expected and not {other:?}"),
        Ok(_) => panic!("a refusal was expected"),
    }
}

pub fn double(value: f64) -> Arg {
    Arg::F64(value.to_bits())
}

pub fn single(value: f32) -> Arg {
    Arg::F32(value.to_bits())
}

pub fn dword(emu: &Emu, at: u64) -> u32 {
    u32::from_le_bytes(
        emu.read(at, 4)
            .expect("mapped")
            .try_into()
            .expect("four bytes"),
    )
}

#[track_caller]
pub fn has(text: &str, part: &str) {
    assert!(text.contains(part), "{part:?} is not in {text:?}");
}
