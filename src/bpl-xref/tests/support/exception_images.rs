//! Synthetic images with Delphi RTL routines and exception frames, shared by
//! the exception tests and the accounting tests of the library.

#![allow(dead_code)]

pub const BASE: u32 = 0x40_0000;
pub const TEXT_RVA: u32 = 0x1000;
pub const TEXT_RAW: usize = 0x1000;
pub const RELOC_RVA: u32 = 0x3000;
pub const RELOC_RAW: usize = 0x200;
pub const IDATA_RVA: u32 = 0x4000;
pub const IDATA_RAW: usize = 0x400;
pub const HEADERS: usize = 0x400;
pub const OPTIONAL: usize = 0x98;

/// RTL routines, in the order of `SIGNATURES` and of the import names.
#[derive(Clone, Copy)]
pub enum Rtl {
    HandleFinally,
    HandleAnyException,
    HandleOnException,
    HandleAutoException,
    DoneExcept,
    RaiseExcept,
    RaiseAgain,
    TryFinallyExit,
}

/// Prefixes of the Delphi 2009 to 12 routines, with zero bytes where the
/// real routine has relocated addresses or call displacements.
pub const SIGNATURES: [&[u8]; 8] = [
    &[
        0x8b, 0x44, 0x24, 0x04, 0xf7, 0x40, 0x04, 0x06, 0x00, 0x00, 0x00, 0x0f, 0x84, 0x8f, 0x00,
        0x00, 0x00, 0x53, 0x31, 0xdb, 0x56, 0x57, 0x55, 0x55, 0x68, 0x00, 0x00, 0x00, 0x00, 0x64,
        0xff, 0x33, 0x64, 0x89, 0x23, 0x64, 0x8b, 0x1b, 0x8b, 0x50, 0x18, 0x8b, 0x48, 0x14, 0x53,
        0x50, 0x52, 0x51, 0x8b, 0x7c, 0x24, 0x34,
    ],
    &[
        0x8b, 0x44, 0x24, 0x04, 0xf7, 0x40, 0x04, 0x06, 0x00, 0x00, 0x00, 0x0f, 0x85, 0x13, 0x01,
        0x00, 0x00, 0x81, 0x38, 0xde, 0xfa, 0xed, 0x0e, 0x8b, 0x50, 0x18, 0x8b, 0x48, 0x14, 0x74,
        0x6e, 0xfc, 0xe8, 0x00, 0x00, 0x00, 0x00, 0x8b, 0x15, 0x00, 0x00, 0x00, 0x00, 0x85, 0xd2,
        0x0f, 0x84, 0xf1, 0x00, 0x00, 0x00,
    ],
    &[
        0x8b, 0x44, 0x24, 0x04, 0xf7, 0x40, 0x04, 0x06, 0x00, 0x00, 0x00, 0x0f, 0x85, 0x6f, 0x01,
        0x00, 0x00, 0x81, 0x38, 0xde, 0xfa, 0xed, 0x0e, 0x74, 0x1f, 0xfc, 0xe8, 0x00, 0x00, 0x00,
        0x00, 0x8b, 0x15, 0x00, 0x00, 0x00, 0x00, 0x85, 0xd2, 0x0f, 0x84, 0x53, 0x01, 0x00, 0x00,
    ],
    &[
        0x8b, 0x44, 0x24, 0x04, 0xf7, 0x40, 0x04, 0x06, 0x00, 0x00, 0x00, 0x0f, 0x85, 0xab, 0x00,
        0x00, 0x00, 0x81, 0x38, 0xde, 0xfa, 0xed, 0x0e, 0xfc, 0xe8, 0x00, 0x00, 0x00, 0x00, 0x74,
        0x27, 0x80, 0x3d, 0x00, 0x00, 0x00, 0x00, 0x00, 0x76, 0x1e, 0x80, 0x3d, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x77, 0x15,
    ],
    &[
        0xe8, 0x00, 0x00, 0x00, 0x00, 0x8b, 0x90, 0x00, 0x00, 0x00, 0x00, 0x8b, 0x0a, 0x89, 0x88,
        0x00, 0x00, 0x00, 0x00, 0x8b, 0x42, 0x08, 0xe8, 0x00, 0x00, 0x00, 0x00, 0x5a, 0x8b, 0x64,
        0x24, 0x2c, 0x31, 0xc0, 0x59, 0x64, 0x89, 0x08, 0x58, 0x5d, 0xe8, 0x00, 0x00, 0x00, 0x00,
        0xff, 0xe2,
    ],
    &[
        0x09, 0xc0, 0x75, 0x0a, 0xb8, 0xd8, 0x00, 0x00, 0x00, 0xe8, 0x00, 0x00, 0x00, 0x00, 0x5a,
        0x54, 0x55, 0x57, 0x56, 0x53, 0x50, 0x52, 0x89, 0xe0, 0x54, 0x6a, 0x07, 0x6a, 0x01, 0x68,
        0xde, 0xfa, 0xed, 0x0e, 0x52,
    ],
    &[
        0x8b, 0x44, 0x24, 0x30, 0xc7, 0x40, 0x04, 0x00, 0x00, 0x00, 0x00, 0xe8, 0x00, 0x00, 0x00,
        0x00, 0x8b, 0x90, 0x00, 0x00, 0x00, 0x00, 0x8b, 0x0a, 0x89, 0x88, 0x00, 0x00, 0x00, 0x00,
        0x8b, 0x42, 0x0c, 0x83, 0x60, 0x04, 0xfd, 0x81, 0x38, 0xde, 0xfa, 0xed, 0x0e,
    ],
    &[
        0x31, 0xd2, 0x8b, 0x4c, 0x24, 0x08, 0x8b, 0x44, 0x24, 0x04, 0x83, 0xc1, 0x05, 0x64, 0x89,
        0x02, 0xff, 0xd1, 0xc2, 0x0c, 0x00,
    ],
];

pub const NAMES: [&str; 8] = [
    "@System@@HandleFinally$qqrv",
    "@System@@HandleAnyException$qqrv",
    "@System@@HandleOnException$qqrv",
    "@System@@HandleAutoException$qqrv",
    "@System@@DoneExcept$qqrv",
    "@System@@RaiseExcept$qqrv",
    "@System@@RaiseAgain$qqrv",
    "@System@@TryFinallyExit$qqrv",
];

/// Where routines start in signature mode, and where the thunks start in
/// name mode.
pub const RTL_RVA: u32 = 0x1c00;
pub const THUNK_RVA: u32 = 0x1f00;
/// Import address table, one slot per name.
pub const IAT_RVA: u32 = IDATA_RVA + 0x80;

#[derive(Clone, Copy, PartialEq)]
pub enum Mode {
    /// Routines with the byte signatures in `.text`.
    Signature,
    /// `jmp dword [slot]` thunks to named imports.
    Name,
}

pub fn put16(data: &mut [u8], offset: usize, value: u16) {
    data[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
}

pub fn put32(data: &mut [u8], offset: usize, value: u32) {
    data[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

/// Code assembled at chosen RVAs of `.text`, with the RTL of one mode.
pub struct Code {
    pub bytes: Vec<u8>,
    pub mode: Mode,
}

impl Code {
    pub fn new(mode: Mode) -> Self {
        let mut code = Self {
            bytes: vec![0xcc; TEXT_RAW],
            mode,
        };
        for (position, signature) in SIGNATURES.iter().enumerate() {
            match mode {
                Mode::Signature => {
                    code.at(RTL_RVA + 0x40 * position as u32, signature);
                }
                Mode::Name => {
                    let slot = BASE + IAT_RVA + 4 * position as u32;
                    let mut thunk = vec![0xff, 0x25];
                    thunk.extend_from_slice(&slot.to_le_bytes());
                    code.at(THUNK_RVA + 8 * position as u32, &thunk);
                }
            }
        }
        code
    }

    pub fn rtl(&self, routine: Rtl) -> u32 {
        match self.mode {
            Mode::Signature => RTL_RVA + 0x40 * routine as u32,
            Mode::Name => THUNK_RVA + 8 * routine as u32,
        }
    }

    pub fn at(&mut self, rva: u32, bytes: &[u8]) -> u32 {
        let offset = (rva - TEXT_RVA) as usize;
        self.bytes[offset..offset + bytes.len()].copy_from_slice(bytes);
        rva + bytes.len() as u32
    }

    pub fn dword(&mut self, rva: u32, value: u32) -> u32 {
        self.at(rva, &value.to_le_bytes())
    }

    pub fn rel32(&mut self, rva: u32, opcode: u8, target: u32) -> u32 {
        let delta = target.wrapping_sub(rva + 5);
        let mut bytes = vec![opcode];
        bytes.extend_from_slice(&delta.to_le_bytes());
        self.at(rva, &bytes)
    }

    pub fn call(&mut self, rva: u32, target: u32) -> u32 {
        self.rel32(rva, 0xe8, target)
    }

    pub fn call_rtl(&mut self, rva: u32, routine: Rtl) -> u32 {
        let target = self.rtl(routine);
        self.call(rva, target)
    }

    pub fn jmp(&mut self, rva: u32, target: u32) -> u32 {
        self.rel32(rva, 0xe9, target)
    }

    pub fn short(&mut self, rva: u32, opcode: u8, target: u32) -> u32 {
        let delta = i64::from(target) - i64::from(rva + 2);
        self.at(rva, &[opcode, i8::try_from(delta).unwrap() as u8])
    }

    pub fn push(&mut self, rva: u32, target: u32) -> u32 {
        let mut bytes = vec![0x68];
        bytes.extend_from_slice(&(BASE + target).to_le_bytes());
        self.at(rva, &bytes)
    }

    /// `xor eax, eax; push ebp; push H; push fs:[eax]; mov fs:[eax], esp`,
    /// with `H` patched later. Returns the end.
    pub fn open(&mut self, rva: u32) -> u32 {
        self.at(
            rva,
            &[
                0x31, 0xc0, 0x55, 0x68, 0, 0, 0, 0, 0x64, 0xff, 0x30, 0x64, 0x89, 0x20,
            ],
        )
    }

    pub fn set_handler(&mut self, open: u32, handler: u32) {
        self.dword(open + 4, BASE + handler);
    }

    /// `xor eax, eax; pop edx; pop ecx; pop ecx; mov fs:[eax], edx`.
    pub fn close(&mut self, rva: u32) -> u32 {
        self.at(rva, &[0x33, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10])
    }

    pub fn stub(&mut self, rva: u32, routine: Rtl) -> u32 {
        let target = self.rtl(routine);
        self.jmp(rva, target)
    }
}

/// Addresses of one emitted frame.
#[derive(Clone, Copy, Debug)]
pub struct Layout {
    /// `push ebp`.
    pub open: u32,
    pub handler: u32,
    /// Finally body, except body or `on` table.
    pub body: u32,
    /// Finally continuation, or the end of an except or `on` construct.
    pub cont: u32,
    pub terminal: u32,
}

#[derive(Clone, Copy, PartialEq)]
pub enum Terminal {
    Ret,
    PopEaxJmpEax,
    PopEdxJmpEdx,
}

/// A try/finally at `rva` whose protected body is written by `body`. The
/// finally body is one `nop`. The code continues at `layout.cont`.
pub fn finally(
    code: &mut Code,
    rva: u32,
    terminal: Terminal,
    body: impl FnOnce(&mut Code, u32) -> u32,
) -> Layout {
    let pc = code.open(rva);
    let pc = body(code, pc);
    let pc = code.close(pc);
    let push = pc;
    let l = push + 5;
    let terminal_rva = l + 1;
    let handler = match terminal {
        Terminal::Ret => terminal_rva + 1,
        Terminal::PopEaxJmpEax | Terminal::PopEdxJmpEdx => terminal_rva + 3,
    };
    let cont = handler + 7;
    code.push(push, cont);
    code.at(l, &[0x90]);
    match terminal {
        Terminal::Ret => code.at(terminal_rva, &[0xc3]),
        Terminal::PopEaxJmpEax => code.at(terminal_rva, &[0x58, 0xff, 0xe0]),
        Terminal::PopEdxJmpEdx => code.at(terminal_rva, &[0x5a, 0xff, 0xe2]),
    };
    code.stub(handler, Rtl::HandleFinally);
    code.short(handler + 5, 0xeb, l);
    code.set_handler(rva, handler);
    Layout {
        open: rva + 2,
        handler,
        body: l,
        cont,
        terminal: if terminal == Terminal::Ret {
            terminal_rva
        } else {
            terminal_rva + 1
        },
    }
}

/// A try/except at `rva`. The protected body is written by `body`, the
/// handler body by `handler_body`, and the handler ends with `call
/// DoneExcept`. The code continues at `layout.cont`.
pub fn except(
    code: &mut Code,
    rva: u32,
    routine: Rtl,
    body: impl FnOnce(&mut Code, u32) -> u32,
    handler_body: impl FnOnce(&mut Code, u32) -> u32,
) -> Layout {
    let pc = code.open(rva);
    let pc = body(code, pc);
    let pc = code.close(pc);
    let jump = pc;
    let handler = jump + 5;
    code.stub(handler, routine);
    let pc = handler_body(code, handler + 5);
    let end = code.call_rtl(pc, Rtl::DoneExcept);
    code.jmp(jump, end);
    code.set_handler(rva, handler);
    Layout {
        open: rva + 2,
        handler,
        body: handler + 5,
        cont: end,
        terminal: 0,
    }
}

/// A try/except with `on` clauses. Each clause is `(cell, handler body
/// length)`, a zero cell being `else`. Every handler body is that many `nop`
/// and then jumps to the shared `call DoneExcept`.
pub fn on_clauses(code: &mut Code, rva: u32, clauses: &[(u32, u32)]) -> (Layout, Vec<u32>) {
    on_clauses_with(code, rva, clauses, nop)
}

/// `on_clauses` with the protected body written by `body`.
pub fn on_clauses_with(
    code: &mut Code,
    rva: u32,
    clauses: &[(u32, u32)],
    body: impl FnOnce(&mut Code, u32) -> u32,
) -> (Layout, Vec<u32>) {
    let pc = code.open(rva);
    let pc = body(code, pc);
    let pc = code.close(pc);
    let jump = pc;
    let handler = jump + 5;
    code.stub(handler, Rtl::HandleOnException);
    let table = handler + 5;
    let mut pc = code.dword(table, clauses.len() as u32);
    let mut handlers = Vec::new();
    let mut entry_fields = Vec::new();
    for &(cell, _) in clauses {
        entry_fields.push(pc);
        pc = code.dword(pc, if cell == 0 { 0 } else { BASE + cell });
        pc = code.dword(pc, 0);
    }
    let done_jumps_start = pc;
    // Bodies, each followed by a jump to the shared DoneExcept.
    let mut jumps = Vec::new();
    for &(_, len) in clauses {
        handlers.push(pc);
        for _ in 0..len {
            pc = code.at(pc, &[0x90]);
        }
        jumps.push(pc);
        pc += 5;
    }
    let done = pc;
    let end = code.call_rtl(done, Rtl::DoneExcept);
    for (position, &field) in entry_fields.iter().enumerate() {
        code.dword(field + 4, BASE + handlers[position]);
        code.jmp(jumps[position], done);
    }
    let _ = done_jumps_start;
    code.jmp(jump, end);
    code.set_handler(rva, handler);
    (
        Layout {
            open: rva + 2,
            handler,
            body: table,
            cont: end,
            terminal: 0,
        },
        handlers,
    )
}

/// A PE with `.text`, a `.reloc` section when `relocations` is given, and an
/// import table of the RTL names in name mode.
pub fn image(code: &Code, relocations: Option<&[u32]>) -> Vec<u8> {
    let imports = code.mode == Mode::Name;
    let sections = 1 + u16::from(relocations.is_some()) + u16::from(imports);
    let mut data = vec![0u8; HEADERS + TEXT_RAW + RELOC_RAW + IDATA_RAW];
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
    put32(&mut data, OPTIONAL + 56, 0x5000);
    put32(&mut data, OPTIONAL + 60, HEADERS as u32);
    put32(&mut data, OPTIONAL + 92, 16);
    data[table..table + 5].copy_from_slice(b".text");
    put32(&mut data, table + 8, TEXT_RAW as u32);
    put32(&mut data, table + 12, TEXT_RVA);
    put32(&mut data, table + 16, TEXT_RAW as u32);
    put32(&mut data, table + 20, HEADERS as u32);
    put32(&mut data, table + 36, 0x6000_0020);
    data[HEADERS..HEADERS + TEXT_RAW].copy_from_slice(&code.bytes);
    let mut header = table + 40;
    if let Some(relocations) = relocations {
        data[header..header + 6].copy_from_slice(b".reloc");
        put32(&mut data, header + 8, RELOC_RAW as u32);
        put32(&mut data, header + 12, RELOC_RVA);
        put32(&mut data, header + 16, RELOC_RAW as u32);
        put32(&mut data, header + 20, (HEADERS + TEXT_RAW) as u32);
        put32(&mut data, header + 36, 0x4200_0040);
        let mut directory = Vec::new();
        let mut pages: Vec<u32> = relocations.iter().map(|rva| rva & !0xfff).collect();
        pages.sort_unstable();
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
        header += 40;
    }
    if imports {
        data[header..header + 6].copy_from_slice(b".idata");
        put32(&mut data, header + 8, IDATA_RAW as u32);
        put32(&mut data, header + 12, IDATA_RVA);
        put32(&mut data, header + 16, IDATA_RAW as u32);
        put32(
            &mut data,
            header + 20,
            (HEADERS + TEXT_RAW + RELOC_RAW) as u32,
        );
        put32(&mut data, header + 36, 0xc000_0040);
        let section = HEADERS + TEXT_RAW + RELOC_RAW;
        let at = |rva: u32| section + (rva - IDATA_RVA) as usize;
        let lookup = IDATA_RVA + 0x40;
        let module = IDATA_RVA + 0x100;
        put32(&mut data, at(IDATA_RVA), lookup);
        put32(&mut data, at(IDATA_RVA) + 12, module);
        put32(&mut data, at(IDATA_RVA) + 16, IAT_RVA);
        data[at(module)..at(module) + 8].copy_from_slice(b"rtl.bpl\0");
        for (position, name) in NAMES.iter().enumerate() {
            let hint = IDATA_RVA + 0x120 + 0x30 * position as u32;
            data[at(hint) + 2..at(hint) + 2 + name.len()].copy_from_slice(name.as_bytes());
            put32(&mut data, at(lookup) + 4 * position, hint);
            put32(&mut data, at(IAT_RVA) + 4 * position, hint);
        }
        put32(&mut data, OPTIONAL + 96 + 8, IDATA_RVA);
        put32(&mut data, OPTIONAL + 96 + 8 + 4, 40);
    }
    data
}

pub fn nop(code: &mut Code, pc: u32) -> u32 {
    code.at(pc, &[0x90])
}
