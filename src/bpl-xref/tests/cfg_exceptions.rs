#![forbid(unsafe_code)]

//! Delphi exception frames recovered with `include_exceptions`, on synthetic
//! images. RTL routines are identified by the byte signatures of Delphi 2009
//! to 12 placed in `.text`, or by decorated import names behind thunks.

use bpl_xref::cfg::FlowCache;
use bpl_xref::cfg::{
    BLOCK_DONE_EXCEPT, BLOCK_FINALLY_ENTRY, BLOCK_FINALLY_RETURN, BLOCK_FRAME_OPEN,
    BLOCK_HANDLER_ENTRY, BLOCK_NORETURN_CALL, BLOCK_TRY_FINALLY_EXIT, BasicBlock, BuildKind,
    CfgBudget, CfgLimits, CfgResource, DataKind, DataRange, EDGE_CONDITIONAL_FALSE,
    EDGE_CONDITIONAL_TRUE, EDGE_EXC_HANDLER, EDGE_EXC_RETURN, EDGE_FLAG_REGION_SUMMARY, EDGE_NEXT,
    EDGE_TABLE_CASE, EDGE_UNCONDITIONAL, Edge, ExceptionFrame, FRAME_CONT_UNREACHED,
    FRAME_HAS_ELSE, FRAME_INDIRECT_TERMINAL, FRAME_REGION_APPROX, FRAME_STUB_BY_NAME,
    FRAME_STUB_BY_SIGNATURE, FlowMetrics, FlowOptions, FlowStatus, FrameKind, JumpTable,
    MAX_FRAME_DEPTH, MAX_ON_ENTRIES, NO_PARENT, OnEntry, PartialReason, UnresolvedEdge,
    UnresolvedReason,
};
use bpl_xref::locate::{Coverage, DecodedAt, Exhaustion, Locator, Owner};
use bpl_xref::x86::{Decoder, FlowControl, OpAccess, OperandKind, Register};
use bpl_xref::{Budget, ClassIndex, CodeIndex, ExportTable, ImportTable, PeView, Va};

const BASE: u32 = 0x40_0000;
const TEXT_RVA: u32 = 0x1000;
const TEXT_RAW: usize = 0x1000;
const RELOC_RVA: u32 = 0x3000;
const RELOC_RAW: usize = 0x200;
const IDATA_RVA: u32 = 0x4000;
const IDATA_RAW: usize = 0x400;
const HEADERS: usize = 0x400;
const OPTIONAL: usize = 0x98;

/// RTL routines, in the order of `SIGNATURES` and of the import names.
#[derive(Clone, Copy)]
enum Rtl {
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
const SIGNATURES: [&[u8]; 8] = [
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

const NAMES: [&str; 8] = [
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
const RTL_RVA: u32 = 0x1c00;
const THUNK_RVA: u32 = 0x1f00;
/// Import address table, one slot per name.
const IAT_RVA: u32 = IDATA_RVA + 0x80;

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    /// Routines with the byte signatures in `.text`.
    Signature,
    /// `jmp dword [slot]` thunks to named imports.
    Name,
}

fn put16(data: &mut [u8], offset: usize, value: u16) {
    data[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
}

fn put32(data: &mut [u8], offset: usize, value: u32) {
    data[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

/// Code assembled at chosen RVAs of `.text`, with the RTL of one mode.
struct Code {
    bytes: Vec<u8>,
    mode: Mode,
}

impl Code {
    fn new(mode: Mode) -> Self {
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

    fn rtl(&self, routine: Rtl) -> u32 {
        match self.mode {
            Mode::Signature => RTL_RVA + 0x40 * routine as u32,
            Mode::Name => THUNK_RVA + 8 * routine as u32,
        }
    }

    fn at(&mut self, rva: u32, bytes: &[u8]) -> u32 {
        let offset = (rva - TEXT_RVA) as usize;
        self.bytes[offset..offset + bytes.len()].copy_from_slice(bytes);
        rva + bytes.len() as u32
    }

    fn dword(&mut self, rva: u32, value: u32) -> u32 {
        self.at(rva, &value.to_le_bytes())
    }

    fn rel32(&mut self, rva: u32, opcode: u8, target: u32) -> u32 {
        let delta = target.wrapping_sub(rva + 5);
        let mut bytes = vec![opcode];
        bytes.extend_from_slice(&delta.to_le_bytes());
        self.at(rva, &bytes)
    }

    fn call(&mut self, rva: u32, target: u32) -> u32 {
        self.rel32(rva, 0xe8, target)
    }

    fn call_rtl(&mut self, rva: u32, routine: Rtl) -> u32 {
        let target = self.rtl(routine);
        self.call(rva, target)
    }

    fn jmp(&mut self, rva: u32, target: u32) -> u32 {
        self.rel32(rva, 0xe9, target)
    }

    fn short(&mut self, rva: u32, opcode: u8, target: u32) -> u32 {
        let delta = i64::from(target) - i64::from(rva + 2);
        self.at(rva, &[opcode, i8::try_from(delta).unwrap() as u8])
    }

    fn push(&mut self, rva: u32, target: u32) -> u32 {
        let mut bytes = vec![0x68];
        bytes.extend_from_slice(&(BASE + target).to_le_bytes());
        self.at(rva, &bytes)
    }

    /// `xor eax, eax; push ebp; push H; push fs:[eax]; mov fs:[eax], esp`,
    /// with `H` patched later. Returns the end.
    fn open(&mut self, rva: u32) -> u32 {
        self.at(
            rva,
            &[
                0x31, 0xc0, 0x55, 0x68, 0, 0, 0, 0, 0x64, 0xff, 0x30, 0x64, 0x89, 0x20,
            ],
        )
    }

    fn set_handler(&mut self, open: u32, handler: u32) {
        self.dword(open + 4, BASE + handler);
    }

    /// `xor eax, eax; pop edx; pop ecx; pop ecx; mov fs:[eax], edx`.
    fn close(&mut self, rva: u32) -> u32 {
        self.at(rva, &[0x33, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10])
    }

    fn stub(&mut self, rva: u32, routine: Rtl) -> u32 {
        let target = self.rtl(routine);
        self.jmp(rva, target)
    }
}

/// Addresses of one emitted frame.
#[derive(Clone, Copy, Debug)]
struct Layout {
    /// `push ebp`.
    open: u32,
    handler: u32,
    /// Finally body, except body or `on` table.
    body: u32,
    /// Finally continuation, or the end of an except or `on` construct.
    cont: u32,
    terminal: u32,
}

#[derive(Clone, Copy, PartialEq)]
enum Terminal {
    Ret,
    PopEaxJmpEax,
    PopEdxJmpEdx,
}

/// A try/finally at `rva` whose protected body is written by `body`. The
/// finally body is one `nop`. The code continues at `layout.cont`.
fn finally(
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
fn except(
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
fn on_clauses(code: &mut Code, rva: u32, clauses: &[(u32, u32)]) -> (Layout, Vec<u32>) {
    on_clauses_with(code, rva, clauses, nop)
}

/// `on_clauses` with the protected body written by `body`.
fn on_clauses_with(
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
fn image(code: &Code, relocations: Option<&[u32]>) -> Vec<u8> {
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

#[derive(Debug)]
struct Out {
    start: u32,
    exhaustive: bool,
    call_sites: Vec<u32>,
    status: FlowStatus,
    blocks: Vec<BasicBlock>,
    edges: Vec<Edge>,
    unresolved: Vec<UnresolvedEdge>,
    jump_tables: Vec<JumpTable>,
    data_ranges: Vec<DataRange>,
    frames: Vec<ExceptionFrame>,
    entries: Vec<OnEntry>,
    metrics: FlowMetrics,
    instructions: Vec<(u32, u32)>,
}

impl Out {
    fn block_starts(&self) -> Vec<u32> {
        self.blocks.iter().map(|block| block.start_rva).collect()
    }

    fn block(&self, start: u32) -> &BasicBlock {
        self.blocks
            .iter()
            .find(|block| block.start_rva == start)
            .unwrap_or_else(|| panic!("no block at {start:#x}"))
    }

    /// The block whose bytes contain `rva`.
    fn block_with(&self, rva: u32) -> &BasicBlock {
        self.blocks
            .iter()
            .find(|block| block.start_rva <= rva && rva < block.start_rva + u32::from(block.len))
            .unwrap_or_else(|| panic!("no block contains {rva:#x}"))
    }

    fn edges_of(&self, block: &BasicBlock) -> &[Edge] {
        let first = block.edge_first as usize;
        &self.edges[first..first + usize::from(block.edge_count)]
    }

    fn targets(&self, rva: u32, kind: u8) -> Vec<u32> {
        let block = self.block_with(rva);
        let mut targets: Vec<u32> = self
            .edges_of(block)
            .iter()
            .filter(|edge| edge.kind == kind)
            .map(|edge| edge.target_rva)
            .collect();
        targets.sort_unstable();
        targets
    }

    fn reasons(&self) -> Vec<UnresolvedReason> {
        self.unresolved.iter().map(|edge| edge.reason).collect()
    }

    fn has_instruction(&self, rva: u32) -> bool {
        self.instructions.iter().any(|&(start, _)| start == rva)
    }

    /// Invariants of a flow with exception structures:
    ///
    /// - edges go to block starts and every block is reachable from the
    ///   entry through any edge kind;
    /// - normal successors of each block end are covered by normal edges or
    ///   unresolved references, never by exceptional edges, and a call that
    ///   does not return has no fallthrough edge;
    /// - `EDGE_EXC_HANDLER` leaves only a block that ends with the opening of
    ///   a frame and goes to one of its handler bodies, and `EDGE_EXC_RETURN`
    ///   leaves only a finally terminal and goes to its continuation;
    /// - frames are ordered, open in a block, have earlier parents, valid
    ///   entries, and handler targets that are blocks or unresolved;
    /// - no instruction lies inside a data range.
    fn check(&self, view: &PeView<'_>) {
        let starts = self.block_starts();
        assert!(starts.windows(2).all(|pair| pair[0] < pair[1]));
        let mut reachable = std::collections::BTreeSet::new();
        let mut stack = vec![self.start];
        while let Some(start) = stack.pop() {
            if !reachable.insert(start) {
                continue;
            }
            for edge in self.edges_of(self.block(start)) {
                assert!(starts.contains(&edge.target_rva), "{edge:?} is not a block");
                stack.push(edge.target_rva);
            }
        }
        assert_eq!(reachable.len(), self.blocks.len(), "unreachable block");
        let base = view.image_base().0;
        let mut budget = Budget::default();
        let mut decoder = Decoder::new(view, &mut budget).unwrap();
        for block in &self.blocks {
            let end = block.start_rva + u32::from(block.len);
            let mut pc = block.start_rva;
            let mut last = None;
            while pc < end {
                let instruction = decoder
                    .decode(Va(base + u64::from(pc)), &mut budget)
                    .unwrap();
                last = Some((pc, instruction));
                pc += u32::from(instruction.len);
            }
            assert_eq!(pc, end);
            let (site, instruction) = last.unwrap();
            let next = site + u32::from(instruction.len);
            let target = instruction
                .operands()
                .iter()
                .find_map(|operand| match operand.kind {
                    OperandKind::NearBranch { target, .. } => {
                        view.va_to_rva(Va(u64::from(target))).map(|rva| rva.0)
                    }
                    _ => None,
                });
            let edges = self.edges_of(block);
            let normal = |required: u32| {
                edges.iter().any(|edge| {
                    edge.target_rva == required
                        && matches!(
                            edge.kind,
                            EDGE_NEXT
                                | EDGE_UNCONDITIONAL
                                | EDGE_CONDITIONAL_TRUE
                                | EDGE_CONDITIONAL_FALSE
                        )
                }) || self
                    .unresolved
                    .iter()
                    .any(|edge| edge.site_rva == site && edge.target() == Some(required))
            };
            let issue = self.unresolved.iter().any(|edge| edge.site_rva == site);
            let noreturn = block.flags & BLOCK_NORETURN_CALL != 0;
            match instruction.flow {
                FlowControl::ConditionalBranch => {
                    assert!(normal(next));
                    assert!(target.is_some_and(normal) || issue);
                }
                FlowControl::UnconditionalBranch => {
                    assert!(target.is_some_and(normal) || issue);
                }
                FlowControl::Call | FlowControl::IndirectCall if noreturn => {
                    assert!(!edges.iter().any(|edge| edge.kind == EDGE_NEXT));
                }
                FlowControl::Next | FlowControl::Call | FlowControl::IndirectCall => {
                    assert!(normal(next), "fallthrough of {site:#x} is lost");
                }
                FlowControl::IndirectBranch => {
                    assert!(
                        issue
                            || block.flags & BLOCK_FINALLY_RETURN != 0
                            || edges.iter().any(|edge| edge.kind == EDGE_TABLE_CASE)
                    );
                }
                _ => {}
            }
            for edge in edges {
                match edge.kind {
                    EDGE_EXC_HANDLER => {
                        assert!(block.flags & BLOCK_FRAME_OPEN != 0);
                        assert_eq!(edge.flags, EDGE_FLAG_REGION_SUMMARY);
                        let frame = self
                            .frames
                            .iter()
                            .find(|frame| block.start_rva <= frame.open_rva && frame.open_rva < end)
                            .expect("handler edge without a frame");
                        let entries = &self.entries[frame.entries_first as usize
                            ..frame.entries_first as usize + usize::from(frame.entries_len)];
                        assert!(
                            frame.body_rva == edge.target_rva
                                || entries
                                    .iter()
                                    .any(|entry| entry.handler_rva == edge.target_rva)
                        );
                        let entry = self.block(edge.target_rva).flags;
                        assert!(entry & (BLOCK_HANDLER_ENTRY | BLOCK_FINALLY_ENTRY) != 0);
                    }
                    EDGE_EXC_RETURN => {
                        assert!(block.flags & BLOCK_FINALLY_RETURN != 0);
                        assert!(self.frames.iter().any(|frame| {
                            frame.terminal_rva == site && frame.cont_rva == edge.target_rva
                        }));
                    }
                    EDGE_TABLE_CASE => {}
                    _ => assert!(edge.flags == 0),
                }
            }
        }
        assert!(
            self.frames
                .windows(2)
                .all(|pair| pair[0].open_rva < pair[1].open_rva)
        );
        for (position, frame) in self.frames.iter().enumerate() {
            assert!(frame.flags & FRAME_REGION_APPROX != 0);
            assert!(self.has_instruction(frame.open_rva));
            assert!(frame.parent == NO_PARENT || usize::from(frame.parent) < position);
            assert!(
                frame.entries_first as usize + usize::from(frame.entries_len) <= self.entries.len()
            );
            let link = self.block_with(frame.open_rva);
            let link_edges = self.edges_of(link);
            let targets: Vec<u32> = if frame.kind == FrameKind::On {
                self.entries[frame.entries_first as usize
                    ..frame.entries_first as usize + usize::from(frame.entries_len)]
                    .iter()
                    .map(|entry| entry.handler_rva)
                    .collect()
            } else {
                vec![frame.body_rva]
            };
            for target in targets {
                assert!(
                    link_edges
                        .iter()
                        .any(|edge| edge.kind == EDGE_EXC_HANDLER && edge.target_rva == target)
                        || self
                            .unresolved
                            .iter()
                            .any(|edge| edge.target() == Some(target)),
                    "handler {target:#x} of {frame:?}"
                );
            }
        }
        for range in &self.data_ranges {
            let end = range.start_rva + range.len;
            for &(start, len) in &self.instructions {
                assert!(!(start < end && range.start_rva < start + len));
            }
        }
        if self.exhaustive {
            self.check_exhaustive(view);
        }
    }

    /// An exhaustive flow is complete, its only unresolved references are
    /// calls and jumps to other functions, every frame continuation is an
    /// edge or marked unreached, and, decoded again here, it holds no trap
    /// and no write through `fs` outside the opening and stub of a frame.
    fn check_exhaustive(&self, view: &PeView<'_>) {
        assert_eq!(self.status, FlowStatus::Complete);
        assert_eq!((self.metrics.frame_orphans, self.metrics.traps), (0, 0));
        for edge in &self.unresolved {
            assert!(
                edge.reason == UnresolvedReason::TargetFunction
                    || self.call_sites.contains(&edge.site_rva),
                "{edge:?}"
            );
        }
        for frame in &self.frames {
            if frame.kind == FrameKind::Finally && frame.flags & FRAME_CONT_UNREACHED == 0 {
                assert_eq!(
                    self.targets(frame.terminal_rva, EDGE_EXC_RETURN),
                    vec![frame.cont_rva]
                );
            }
        }
        let base = view.image_base().0;
        let mut budget = Budget::default();
        let mut decoder = Decoder::new(view, &mut budget).unwrap();
        for &(start, _) in &self.instructions {
            let instruction = decoder
                .decode(Va(base + u64::from(start)), &mut budget)
                .unwrap();
            assert!(
                !matches!(
                    instruction.flow,
                    FlowControl::Interrupt | FlowControl::Exception
                ),
                "trap at {start:#x}"
            );
            let fs_write = instruction.operands().iter().any(|operand| {
                matches!(operand.kind, OperandKind::Memory(memory) if memory.segment == Register::FS)
                    && !matches!(operand.access, OpAccess::Read | OpAccess::CondRead)
            });
            if fs_write {
                assert!(
                    self.frames
                        .iter()
                        .any(|frame| frame.open_rva <= start && start < frame.handler_rva),
                    "frame link at {start:#x} outside every frame"
                );
            }
        }
    }
}

fn build_with(data: &[u8], options: FlowOptions, limits: Option<CfgLimits>) -> Out {
    build_at(data, TEXT_RVA, options, limits)
}

fn build_at(data: &[u8], start: u32, options: FlowOptions, limits: Option<CfgLimits>) -> Out {
    let mut parent = Budget::default();
    let view = PeView::parse(data, &mut parent).unwrap();
    let exports = ExportTable::parse(&view, &mut parent).unwrap();
    let imports = ImportTable::parse(&view, &mut parent).unwrap();
    let classes = ClassIndex::discover(&view, &mut parent).unwrap();
    let index = CodeIndex::build(&view, &exports, &imports, &classes, &mut parent).unwrap();
    let limits = limits.unwrap_or_else(|| CfgLimits::for_budget(&parent, TEXT_RAW as u64));
    let mut budget = CfgBudget::new(&mut parent, limits);
    let lease = budget
        .build_flow(
            &view,
            &index,
            &imports,
            Va(u64::from(BASE + start)),
            options,
            BuildKind::InitialDecode,
        )
        .unwrap();
    let mut instructions = Vec::new();
    let mut decode_budget = Budget::default();
    let mut decoder = Decoder::new(&view, &mut decode_budget).unwrap();
    for block in lease.blocks.iter() {
        let mut pc = block.start_rva;
        while pc < block.start_rva + u32::from(block.len) {
            let instruction = decoder
                .decode(Va(u64::from(BASE + pc)), &mut decode_budget)
                .unwrap();
            instructions.push((pc, u32::from(instruction.len)));
            pc += u32::from(instruction.len);
        }
    }
    let out = Out {
        start,
        exhaustive: lease.exhaustive(),
        call_sites: lease.calls.iter().map(|call| call.site_rva).collect(),
        status: lease.status,
        blocks: lease.blocks.clone(),
        edges: lease.edges.clone(),
        unresolved: lease.unresolved.clone(),
        jump_tables: lease.jump_tables.clone(),
        data_ranges: lease.data_ranges.clone(),
        frames: lease.exception_frames.clone(),
        entries: lease.on_entries.clone(),
        metrics: lease.metrics,
        instructions,
    };
    assert_eq!(budget.temp_bytes(), 0, "temporary bytes leak");
    assert_eq!(budget.retained_bytes(), lease.live_bytes);
    drop(lease);
    assert_eq!(budget.retained_bytes(), 0);
    if !out.blocks.is_empty() {
        out.check(&view);
    }
    out
}

fn on() -> FlowOptions {
    FlowOptions {
        include_exceptions: true,
        ..FlowOptions::default()
    }
}

fn build(code: &Code, exceptions: bool) -> Out {
    let data = image(code, None);
    let options = if exceptions {
        on()
    } else {
        FlowOptions::default()
    };
    build_with(&data, options, None)
}

fn nop(code: &mut Code, pc: u32) -> u32 {
    code.at(pc, &[0x90])
}

/// One try/finally whose continuation returns.
fn simple_finally(mode: Mode, terminal: Terminal) -> (Code, Layout) {
    let mut code = Code::new(mode);
    let layout = finally(&mut code, TEXT_RVA, terminal, nop);
    code.at(layout.cont, &[0xc3]);
    (code, layout)
}

#[test]
fn finally_adds_a_summary_edge_and_the_normal_exit() {
    let (code, layout) = simple_finally(Mode::Signature, Terminal::Ret);
    let flow = build(&code, true);
    assert_eq!(flow.status, FlowStatus::Complete, "{flow:?}");
    assert_eq!(
        flow.frames,
        vec![ExceptionFrame {
            open_rva: layout.open,
            handler_rva: layout.handler,
            body_rva: layout.body,
            cont_rva: layout.cont,
            terminal_rva: layout.terminal,
            region_start: layout.open + 12,
            // The closing instruction, `mov fs:[eax], edx`.
            region_end: layout.body - 8,
            entries_first: 0,
            parent: NO_PARENT,
            entries_len: 0,
            kind: FrameKind::Finally,
            flags: FRAME_REGION_APPROX | FRAME_STUB_BY_SIGNATURE,
        }]
    );
    assert_eq!(
        flow.targets(layout.open, EDGE_EXC_HANDLER),
        vec![layout.body]
    );
    assert_eq!(
        flow.targets(layout.terminal, EDGE_EXC_RETURN),
        vec![layout.cont]
    );
    assert!(flow.block_with(layout.open).flags & BLOCK_FRAME_OPEN != 0);
    assert!(flow.block(layout.body).flags & BLOCK_FINALLY_ENTRY != 0);
    assert!(flow.block_with(layout.terminal).flags & BLOCK_FINALLY_RETURN != 0);
    assert!(flow.unresolved.is_empty());
    assert_eq!(flow.metrics.frame_sites, 1);
    assert_eq!(flow.metrics.exception_frames, 1);
    // The stub itself is never part of the flow.
    assert!(!flow.has_instruction(layout.handler));
}

#[test]
fn option_off_keeps_the_base_flow_and_counts_the_site() {
    let (code, layout) = simple_finally(Mode::Signature, Terminal::Ret);
    let flow = build(&code, false);
    assert_eq!(flow.status, FlowStatus::Complete);
    assert!(flow.frames.is_empty() && flow.entries.is_empty());
    assert!(!flow.has_instruction(layout.cont));
    assert!(flow.blocks.iter().all(|block| block.flags == 0));
    assert!(
        flow.edges
            .iter()
            .all(|edge| edge.kind <= EDGE_CONDITIONAL_FALSE)
    );
    assert_eq!(flow.metrics.frame_sites, 1);
    assert_eq!(flow.metrics.exception_frames, 0);
    assert_eq!(flow.metrics.recovery_rounds, 0);
}

#[test]
fn indirect_finally_terminals_are_known_returns() {
    for terminal in [Terminal::PopEaxJmpEax, Terminal::PopEdxJmpEdx] {
        let (code, layout) = simple_finally(Mode::Signature, terminal);
        let off = build(&code, false);
        assert_eq!(off.reasons(), vec![UnresolvedReason::IndirectBranch]);
        let flow = build(&code, true);
        assert_eq!(flow.status, FlowStatus::Complete, "{flow:?}");
        assert!(flow.unresolved.is_empty());
        assert_eq!(flow.frames[0].terminal_rva, layout.terminal);
        assert!(flow.frames[0].flags & FRAME_INDIRECT_TERMINAL != 0);
        assert_eq!(
            flow.targets(layout.terminal, EDGE_EXC_RETURN),
            vec![layout.cont]
        );
    }
}

#[test]
fn except_body_is_a_handler_that_ends_in_done_except() {
    let mut code = Code::new(Mode::Signature);
    let layout = except(&mut code, TEXT_RVA, Rtl::HandleAnyException, nop, nop);
    code.at(layout.cont, &[0xc3]);
    let flow = build(&code, true);
    assert_eq!(flow.status, FlowStatus::Complete, "{flow:?}");
    let frame = flow.frames[0];
    assert_eq!(frame.kind, FrameKind::Except);
    assert_eq!(frame.body_rva, layout.handler + 5);
    assert_eq!(frame.cont_rva, layout.cont);
    assert_eq!(frame.region_end, layout.handler);
    assert_eq!(
        flow.targets(layout.open, EDGE_EXC_HANDLER),
        vec![layout.body]
    );
    let body = flow.block(layout.body);
    assert!(body.flags & BLOCK_HANDLER_ENTRY != 0);
    assert!(body.flags & BLOCK_DONE_EXCEPT != 0);
    assert!(
        flow.edges_of(body)
            .iter()
            .any(|edge| edge.kind == EDGE_NEXT && edge.target_rva == layout.cont)
    );
    // Without the option the handler body is not recovered.
    assert!(!build(&code, false).has_instruction(layout.body));
}

#[test]
fn except_body_aligned_to_four_bytes_is_recovered() {
    // The Python reader treated an aligned body after the stub as padding.
    let mut code = Code::new(Mode::Signature);
    // Opening, closing, `jmp end` and stub take 32 bytes, so a protected
    // body of four `nop` puts H+5 at an address multiple of 4.
    let layout = except(
        &mut code,
        TEXT_RVA,
        Rtl::HandleAnyException,
        |code, pc| code.at(pc, &[0x90; 4]),
        nop,
    );
    code.at(layout.cont, &[0xc3]);
    assert_eq!(layout.body % 4, 0, "{layout:?}");
    let flow = build(&code, true);
    assert_eq!(flow.status, FlowStatus::Complete);
    assert!(flow.has_instruction(layout.body));
}

#[test]
fn on_table_with_classes_and_else_adds_one_edge_per_handler() {
    let mut code = Code::new(Mode::Signature);
    // Cells in code stand for class references, the last clause is `else`.
    let (layout, handlers) = on_clauses(&mut code, TEXT_RVA, &[(0x1800, 1), (0x1804, 2), (0, 1)]);
    code.at(layout.cont, &[0xc3]);
    let flow = build(&code, true);
    assert_eq!(flow.status, FlowStatus::Complete, "{flow:?}");
    let frame = flow.frames[0];
    assert_eq!(frame.kind, FrameKind::On);
    assert_eq!(frame.body_rva, layout.body);
    assert!(frame.flags & FRAME_HAS_ELSE != 0);
    assert_eq!(
        flow.entries,
        vec![
            OnEntry {
                class_cell_rva: 0x1800,
                handler_rva: handlers[0]
            },
            OnEntry {
                class_cell_rva: 0x1804,
                handler_rva: handlers[1]
            },
            OnEntry {
                class_cell_rva: 0,
                handler_rva: handlers[2]
            },
        ]
    );
    assert_eq!(flow.targets(layout.open, EDGE_EXC_HANDLER), handlers);
    assert_eq!(
        flow.data_ranges,
        vec![DataRange {
            start_rva: layout.body,
            len: 4 + 8 * 3,
            kind: DataKind::ExceptionTable,
        }]
    );
    for handler in handlers {
        assert!(flow.block(handler).flags & BLOCK_HANDLER_ENTRY != 0);
    }
}

#[test]
fn safecall_body_starts_after_the_stub() {
    let mut code = Code::new(Mode::Signature);
    let layout = except(&mut code, TEXT_RVA, Rtl::HandleAutoException, nop, nop);
    code.at(layout.cont, &[0xc3]);
    let flow = build(&code, true);
    assert_eq!(flow.status, FlowStatus::Complete);
    assert_eq!(flow.frames[0].kind, FrameKind::SafeCall);
    assert_eq!(flow.frames[0].cont_rva, 0);
    assert_eq!(
        flow.targets(layout.open, EDGE_EXC_HANDLER),
        vec![layout.body]
    );
}

#[test]
fn absolute_opening_and_pop_closing_are_recognized() {
    let mut code = Code::new(Mode::Signature);
    // push ebp; push H; push dword fs:[0]; mov fs:[0], esp
    let mut pc = code.at(TEXT_RVA, &[0x55, 0x68, 0, 0, 0, 0]);
    pc = code.at(
        pc,
        &[0x64, 0xff, 0x35, 0, 0, 0, 0, 0x64, 0x89, 0x25, 0, 0, 0, 0],
    );
    pc = code.at(pc, &[0x90]);
    // pop dword fs:[0]; add esp, 8
    pc = code.at(pc, &[0x64, 0x8f, 0x05, 0, 0, 0, 0, 0x83, 0xc4, 0x08]);
    let push = pc;
    let l = push + 5;
    let handler = l + 2;
    let cont = handler + 7;
    code.push(push, cont);
    code.at(l, &[0x90, 0xc3]);
    code.stub(handler, Rtl::HandleFinally);
    code.short(handler + 5, 0xeb, l);
    code.at(cont, &[0xc3]);
    code.dword(TEXT_RVA + 2, BASE + handler);
    let flow = build(&code, true);
    assert_eq!(flow.status, FlowStatus::Complete, "{flow:?}");
    let frame = flow.frames[0];
    assert_eq!(frame.open_rva, TEXT_RVA);
    assert_eq!(frame.region_start, TEXT_RVA + 20);
    assert_eq!(frame.cont_rva, cont);
    assert_eq!(frame.region_end, push - 10);
    assert_eq!(flow.targets(TEXT_RVA, EDGE_EXC_HANDLER), vec![l]);
}

#[test]
fn continuation_far_after_or_before_the_stub_is_read_from_the_push() {
    // CONT far after the stub, past code that is not part of the frame.
    let mut code = Code::new(Mode::Signature);
    let layout = finally(&mut code, TEXT_RVA, Terminal::Ret, nop);
    let far = layout.cont + 0x20;
    code.at(layout.cont, &[0xc3]);
    code.at(far, &[0xc3]);
    let push = layout.body - 5;
    code.push(push, far);
    let flow = build(&code, true);
    assert_eq!(flow.status, FlowStatus::Complete);
    assert_eq!(flow.frames[0].cont_rva, far);
    assert_eq!(flow.targets(layout.terminal, EDGE_EXC_RETURN), vec![far]);
    // CONT before the opening.
    let mut code = Code::new(Mode::Signature);
    let before = TEXT_RVA + 2;
    code.short(TEXT_RVA, 0xeb, TEXT_RVA + 3);
    code.at(before, &[0xc3]);
    let layout = finally(&mut code, TEXT_RVA + 3, Terminal::Ret, nop);
    code.push(layout.body - 5, before);
    let flow = build(&code, true);
    assert_eq!(flow.status, FlowStatus::Complete, "{flow:?}");
    assert_eq!(flow.frames[0].cont_rva, before);
    assert_eq!(flow.targets(layout.terminal, EDGE_EXC_RETURN), vec![before]);
}

#[test]
fn push_and_jump_into_a_displaced_finally_body() {
    let mut code = Code::new(Mode::Signature);
    let mut pc = code.open(TEXT_RVA);
    pc = code.at(pc, &[0x90]);
    pc = code.close(pc);
    let push = pc;
    let jump = push + 5;
    // A gap of `int3` between the jump and the body.
    let l = jump + 5 + 4;
    let handler = l + 2;
    let cont = handler + 7;
    code.push(push, cont);
    code.jmp(jump, l);
    code.at(l, &[0x90, 0xc3]);
    code.stub(handler, Rtl::HandleFinally);
    code.short(handler + 5, 0xeb, l);
    code.at(cont, &[0xc3]);
    code.set_handler(TEXT_RVA, handler);
    let flow = build(&code, true);
    assert_eq!(flow.status, FlowStatus::Complete, "{flow:?}");
    assert_eq!(flow.frames[0].cont_rva, cont);
    assert_eq!(flow.targets(l + 1, EDGE_EXC_RETURN), vec![cont]);
}

#[test]
fn exit_through_try_finally_exit_marks_the_block() {
    let mut code = Code::new(Mode::Signature);
    let mut exit_call = 0;
    let mut exit_jump = 0;
    let layout = finally(&mut code, TEXT_RVA, Terminal::Ret, |code, pc| {
        // test eax, eax; je over; call TryFinallyExit; jmp end; over:
        let pc = code.at(pc, &[0x85, 0xc0, 0x74, 10]);
        exit_call = pc;
        let pc = code.call_rtl(pc, Rtl::TryFinallyExit);
        exit_jump = pc;
        pc + 5
    });
    let end = layout.cont + 1;
    code.at(layout.cont, &[0x90, 0xc3]);
    code.jmp(exit_jump, end);
    let flow = build(&code, true);
    assert_eq!(flow.status, FlowStatus::Complete, "{flow:?}");
    let block = flow.block_with(exit_call);
    assert!(block.flags & BLOCK_TRY_FINALLY_EXIT != 0);
    assert_eq!(flow.targets(exit_jump, EDGE_UNCONDITIONAL), vec![end]);
}

#[test]
fn raise_has_a_dead_fallthrough_and_the_normal_exit_is_unreached() {
    let mut code = Code::new(Mode::Signature);
    let mut raise = 0;
    let layout = finally(&mut code, TEXT_RVA, Terminal::Ret, |code, pc| {
        raise = pc;
        code.call_rtl(pc, Rtl::RaiseExcept)
    });
    code.at(layout.cont, &[0xc3]);
    let off = build(&code, false);
    assert!(off.has_instruction(raise + 5));
    let flow = build(&code, true);
    assert_eq!(flow.status, FlowStatus::Complete, "{flow:?}");
    let block = flow.block_with(raise);
    assert!(block.flags & BLOCK_NORETURN_CALL != 0);
    assert!(flow.edges_of(block).is_empty());
    // The closing and `push CONT` after the raise are dead code.
    assert!(!flow.has_instruction(raise + 5));
    let frame = flow.frames[0];
    assert!(frame.flags & FRAME_CONT_UNREACHED != 0);
    assert_eq!(frame.cont_rva, layout.cont);
    assert!(flow.targets(layout.terminal, EDGE_EXC_RETURN).is_empty());
    assert!(!flow.has_instruction(layout.cont));
    assert!(flow.has_instruction(layout.body));
}

#[test]
fn reraise_in_a_handler_leaves_done_except_dead() {
    let mut code = Code::new(Mode::Signature);
    let mut again = 0;
    let layout = except(
        &mut code,
        TEXT_RVA,
        Rtl::HandleAnyException,
        nop,
        |code, pc| {
            again = pc;
            code.call_rtl(pc, Rtl::RaiseAgain)
        },
    );
    code.at(layout.cont, &[0xc3]);
    let flow = build(&code, true);
    assert_eq!(flow.status, FlowStatus::Complete, "{flow:?}");
    assert!(flow.block_with(again).flags & BLOCK_NORETURN_CALL != 0);
    // The `call DoneExcept` after the reraise is not reached.
    assert!(!flow.has_instruction(again + 5));
}

/// `depth` try/except frames, each inside the protected body of the last.
fn nested_excepts(code: &mut Code, rva: u32, depth: u32) -> Layout {
    except(
        code,
        rva,
        Rtl::HandleAnyException,
        |code, pc| {
            if depth > 1 {
                let inner = nested_excepts(code, pc, depth - 1);
                inner.cont
            } else {
                code.at(pc, &[0x90])
            }
        },
        nop,
    )
}

#[test]
fn nesting_up_to_the_depth_limit_is_accepted() {
    let mut code = Code::new(Mode::Signature);
    let layout = nested_excepts(&mut code, TEXT_RVA, MAX_FRAME_DEPTH);
    code.at(layout.cont, &[0xc3]);
    let flow = build(&code, true);
    assert_eq!(flow.status, FlowStatus::Complete, "{flow:?}");
    assert_eq!(flow.frames.len(), MAX_FRAME_DEPTH as usize);
    for (position, frame) in flow.frames.iter().enumerate() {
        let expected = if position == 0 {
            NO_PARENT
        } else {
            position as u16 - 1
        };
        assert_eq!(frame.parent, expected);
    }
}

#[test]
fn frames_deeper_than_the_limit_are_rejected() {
    let mut code = Code::new(Mode::Signature);
    let layout = nested_excepts(&mut code, TEXT_RVA, MAX_FRAME_DEPTH + 1);
    code.at(layout.cont, &[0xc3]);
    let flow = build(&code, true);
    assert_eq!(
        flow.status,
        FlowStatus::Partial(PartialReason::Resource(CfgResource::ExceptionDepth))
    );
    assert_eq!(flow.frames.len(), MAX_FRAME_DEPTH as usize);
    assert_eq!(flow.reasons(), vec![UnresolvedReason::ExceptionDepth]);
}

#[test]
fn unknown_stub_target_is_an_exception_stub() {
    let (mut code, layout) = simple_finally(Mode::Signature, Terminal::Ret);
    // A routine of another RTL version, with one internal branch changed.
    code.at(RTL_RVA + 13, &[0x90]);
    let flow = build(&code, true);
    assert_eq!(
        flow.status,
        FlowStatus::Partial(PartialReason::UnresolvedTarget)
    );
    assert!(flow.frames.is_empty());
    assert_eq!(flow.unresolved.len(), 1);
    let edge = flow.unresolved[0];
    assert_eq!(edge.reason, UnresolvedReason::ExceptionStub);
    assert_eq!(
        (edge.site_rva, edge.target()),
        (layout.open, Some(layout.handler))
    );
    assert!(
        flow.edges
            .iter()
            .all(|edge| edge.kind <= EDGE_CONDITIONAL_FALSE)
    );
}

#[test]
fn stub_without_the_finally_jump_is_an_exception_stub() {
    let (mut code, layout) = simple_finally(Mode::Signature, Terminal::Ret);
    code.at(layout.handler + 5, &[0x90, 0x90]);
    let flow = build(&code, true);
    assert_eq!(flow.reasons(), vec![UnresolvedReason::ExceptionStub]);
    assert!(flow.frames.is_empty());
}

/// A change to an emitted `on` frame.
type Mutation = dyn Fn(&mut Code, &Layout, &[u32]);

#[test]
fn implausible_on_tables_are_rejected() {
    let cases: [(&str, Box<Mutation>); 5] = [
        (
            "count zero",
            Box::new(|code, layout, _| {
                code.dword(layout.body, 0);
            }),
        ),
        (
            "count above the limit",
            Box::new(|code, layout, _| {
                code.dword(layout.body, MAX_ON_ENTRIES + 1);
            }),
        ),
        (
            "else before the last clause",
            Box::new(|code, layout, _| {
                code.dword(layout.body + 4, 0);
            }),
        ),
        (
            "handler inside the table",
            Box::new(|code, layout, _| {
                code.dword(layout.body + 8, BASE + layout.body + 4);
            }),
        ),
        (
            "handler outside code",
            Box::new(|code, layout, _| {
                code.dword(layout.body + 8, BASE + RELOC_RVA);
            }),
        ),
    ];
    for (name, mutate) in cases {
        let mut code = Code::new(Mode::Signature);
        let (layout, handlers) = on_clauses(&mut code, TEXT_RVA, &[(0x1800, 1), (0x1804, 1)]);
        code.at(layout.cont, &[0xc3]);
        mutate(&mut code, &layout, &handlers);
        let flow = build(&code, true);
        assert_eq!(
            flow.reasons(),
            vec![UnresolvedReason::ExceptionTable],
            "{name}"
        );
        assert_eq!(
            flow.status,
            FlowStatus::Partial(PartialReason::UnresolvedTarget),
            "{name}"
        );
        assert!(
            flow.frames.is_empty() && flow.data_ranges.is_empty(),
            "{name}"
        );
    }
}

#[test]
fn relocated_image_requires_relocated_on_entries() {
    let mut code = Code::new(Mode::Signature);
    let (layout, _) = on_clauses(&mut code, TEXT_RVA, &[(0x1800, 1)]);
    code.at(layout.cont, &[0xc3]);
    let cell = layout.body + 4;
    let handler = layout.body + 8;
    let full = image(&code, Some(&[cell, handler]));
    let flow = build_with(&full, on(), None);
    assert_eq!(flow.status, FlowStatus::Complete, "{flow:?}");
    let missing = image(&code, Some(&[cell]));
    let flow = build_with(&missing, on(), None);
    assert_eq!(flow.reasons(), vec![UnresolvedReason::ExceptionTable]);
}

#[test]
fn on_table_over_a_kept_instruction_is_rejected() {
    let mut code = Code::new(Mode::Signature);
    let (layout, _) = on_clauses(&mut code, TEXT_RVA, &[(0x1800, 1)]);
    code.at(layout.cont, &[0xc3]);
    // The protected body jumps into the table bytes, which decode as code.
    let mut code2 = Code::new(Mode::Signature);
    code2.bytes = code.bytes.clone();
    code2.at(layout.open + 12, &[0x74, 0x00]);
    code2.short(layout.open + 12, 0x74, layout.body + 4);
    code2.dword(layout.body + 4, 0x90909090);
    let flow = build(&code2, true);
    assert!(
        flow.reasons().contains(&UnresolvedReason::ExceptionTable),
        "{flow:?}"
    );
    assert!(flow.frames.is_empty());
}

#[test]
fn missing_or_ambiguous_continuations_are_reported() {
    // No closing before the push, so CONT is missing.
    let (mut code, layout) = simple_finally(Mode::Signature, Terminal::Ret);
    code.at(layout.body - 13, &[0x90; 8]);
    let flow = build(&code, true);
    assert_eq!(
        flow.status,
        FlowStatus::Partial(PartialReason::UnresolvedTarget)
    );
    assert_eq!(flow.reasons(), vec![UnresolvedReason::FinallyContinuation]);
    // The finally body is still a handler of the frame.
    assert_eq!(flow.frames[0].cont_rva, 0);
    assert_eq!(
        flow.targets(layout.open, EDGE_EXC_HANDLER),
        vec![layout.body]
    );
    // A second closing and `push` with another value jumps to L, so CONT is
    // ambiguous.
    let mut code = Code::new(Mode::Signature);
    let mut branch = 0;
    let layout = finally(&mut code, TEXT_RVA, Terminal::Ret, |_, pc| {
        branch = pc;
        pc + 2
    });
    code.at(layout.cont, &[0xc3, 0xc3]);
    let second = layout.cont + 2;
    let pc = code.close(second);
    let pc = code.push(pc, layout.cont + 1);
    code.jmp(pc, layout.body);
    code.short(branch, 0x74, second);
    let flow = build(&code, true);
    assert_eq!(flow.reasons(), vec![UnresolvedReason::FinallyContinuation]);
    assert_eq!(flow.frames[0].cont_rva, 0);
}

#[test]
fn handler_targets_inside_instructions_or_outside_the_span_are_unresolved() {
    // The second `on` handler points inside the shared `call DoneExcept`,
    // which the first handler reaches.
    let mut code = Code::new(Mode::Signature);
    let (layout, handlers) = on_clauses(&mut code, TEXT_RVA, &[(0x1800, 1), (0x1804, 1)]);
    code.at(layout.cont, &[0xc3]);
    let inside = layout.cont - 4;
    code.dword(layout.body + 4 + 8 + 4, BASE + inside);
    let flow = build(&code, true);
    assert_eq!(
        flow.status,
        FlowStatus::Partial(PartialReason::StructuralConflict),
        "{flow:?}"
    );
    assert!(
        flow.unresolved
            .iter()
            .any(|edge| edge.site_rva == layout.open + 9
                && edge.target() == Some(inside)
                && edge.reason == UnresolvedReason::InsideInstruction)
    );
    assert_eq!(
        flow.targets(layout.open, EDGE_EXC_HANDLER),
        vec![handlers[0]]
    );
    // A handler outside the span is OutsideSpan.
    let mut code = Code::new(Mode::Signature);
    let (layout, handlers) = on_clauses(&mut code, TEXT_RVA, &[(0x1800, 1)]);
    code.at(layout.cont, &[0xc3]);
    let options = FlowOptions {
        max_span: handlers[0] - TEXT_RVA,
        ..on()
    };
    let flow = build_with(&image(&code, None), options, None);
    assert!(
        flow.unresolved
            .iter()
            .any(|edge| edge.target() == Some(handlers[0])
                && edge.reason == UnresolvedReason::OutsideSpan),
        "{flow:?}"
    );
}

#[test]
fn imported_names_identify_handlers_and_calls() {
    let mut code = Code::new(Mode::Name);
    let mut raise = 0;
    let layout = finally(&mut code, TEXT_RVA, Terminal::Ret, |code, pc| {
        // call dword [slot of RaiseExcept]
        raise = pc;
        let slot = BASE + IAT_RVA + 4 * Rtl::RaiseExcept as u32;
        let mut bytes = vec![0xff, 0x15];
        bytes.extend_from_slice(&slot.to_le_bytes());
        code.at(pc, &bytes)
    });
    code.at(layout.cont, &[0xc3]);
    let flow = build(&code, true);
    assert_eq!(flow.status, FlowStatus::Complete, "{flow:?}");
    assert!(flow.frames[0].flags & FRAME_STUB_BY_NAME != 0);
    assert!(flow.block_with(raise).flags & BLOCK_NORETURN_CALL != 0);
    // A thunk call through `call thunk` is identified too.
    let mut code = Code::new(Mode::Name);
    let layout = except(&mut code, TEXT_RVA, Rtl::HandleOnException, nop, nop);
    code.at(layout.cont, &[0xc3]);
    let mut code_any = Code::new(Mode::Name);
    let layout_any = except(&mut code_any, TEXT_RVA, Rtl::HandleAnyException, nop, nop);
    code_any.at(layout_any.cont, &[0xc3]);
    let flow = build(&code_any, true);
    assert_eq!(flow.status, FlowStatus::Complete, "{flow:?}");
    assert!(flow.block(layout_any.body).flags & BLOCK_DONE_EXCEPT != 0);
    // HandleOnException with a body that is not a table is rejected.
    let flow = build(&code, true);
    assert_eq!(flow.reasons(), vec![UnresolvedReason::ExceptionTable]);
}

#[test]
fn delphi_5_routine_without_a_name_is_not_identified() {
    // Delphi 5 HandleAnyException differs from Delphi 2009 in one internal
    // branch displacement. Without a name it is an unknown RTL version.
    let mut code = Code::new(Mode::Signature);
    let layout = except(&mut code, TEXT_RVA, Rtl::HandleAnyException, nop, nop);
    code.at(layout.cont, &[0xc3]);
    code.at(RTL_RVA + 0x40 + 13, &[0x12]);
    let flow = build(&code, true);
    assert_eq!(flow.reasons(), vec![UnresolvedReason::ExceptionStub]);
}

#[test]
fn table_inside_a_protected_region_and_in_a_handler() {
    let mut code = Code::new(Mode::Signature);
    // A `case` dispatch with two targets that both return to `next`.
    fn case(code: &mut Code, pc: u32) -> u32 {
        let pc = code.at(pc, &[0x83, 0xf8, 0x01]);
        let ja = pc;
        let site = ja + 2;
        let table = site + 7;
        let first = table + 8;
        let next = first + 4;
        code.short(ja, 0x77, next);
        let mut jump = vec![0xff, 0x24, 0x85];
        jump.extend_from_slice(&(BASE + table).to_le_bytes());
        code.at(site, &jump);
        code.dword(table, BASE + first);
        code.dword(table + 4, BASE + first + 2);
        code.short(first, 0xeb, next);
        code.short(first + 2, 0xeb, next);
        next
    }
    let layout = except(&mut code, TEXT_RVA, Rtl::HandleAnyException, case, case);
    code.at(layout.cont, &[0xc3]);
    let both = FlowOptions {
        include_jump_tables: true,
        ..on()
    };
    let data = image(&code, None);
    let flow = build_with(&data, both, None);
    assert_eq!(flow.status, FlowStatus::Complete, "{flow:?}");
    assert_eq!(flow.frames.len(), 1);
    assert_eq!(flow.jump_tables.len(), 2);
    assert!(
        flow.data_ranges
            .iter()
            .all(|range| range.kind == DataKind::AddressTable)
    );
    // With tables only, the handler table is out of the flow.
    let tables = FlowOptions {
        include_jump_tables: true,
        ..FlowOptions::default()
    };
    let flow = build_with(&data, tables, None);
    assert_eq!(flow.jump_tables.len(), 1);
    assert!(flow.frames.is_empty());
    // With exceptions only, both sites stay indirect branches without a
    // partial status.
    let flow = build_with(&data, on(), None);
    assert_eq!(flow.status, FlowStatus::Complete);
    assert_eq!(
        flow.reasons(),
        vec![
            UnresolvedReason::IndirectBranch,
            UnresolvedReason::IndirectBranch
        ]
    );
}

/// Sequential and nested frames of every kind, with a raise.
fn mixed_code() -> Code {
    let mut code = Code::new(Mode::Signature);
    let first = finally(&mut code, TEXT_RVA, Terminal::PopEaxJmpEax, |code, pc| {
        let inner = except(code, pc, Rtl::HandleAnyException, nop, nop);
        inner.cont
    });
    let (second, _) = on_clauses(&mut code, first.cont, &[(0x1800, 2), (0, 1)]);
    let third = finally(&mut code, second.cont, Terminal::Ret, |code, pc| {
        let pc = code.at(pc, &[0x85, 0xc0, 0x75, 0x05]);
        code.call_rtl(pc, Rtl::RaiseExcept)
    });
    code.at(third.cont, &[0xc3]);
    code
}

#[test]
fn every_work_quota_ends_with_a_coherent_flow_and_no_leak() {
    let code = mixed_code();
    let data = image(&code, None);
    let full = build_with(&data, on(), None);
    assert_eq!(full.status, FlowStatus::Complete, "{full:?}");
    assert_eq!(full.frames.len(), 4);
    let parent = Budget::default();
    let base = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    let mut statuses = std::collections::BTreeSet::new();
    for flow_work in (97..30_000).step_by(97) {
        let limits = CfgLimits { flow_work, ..base };
        let flow = build_with(&data, on(), Some(limits));
        if flow.status == FlowStatus::Complete {
            assert_eq!(flow.frames, full.frames);
            assert_eq!(flow.edges, full.edges);
        }
        statuses.insert(format!("{:?}", flow.status));
    }
    assert!(statuses.contains("Complete"), "{statuses:?}");
    assert!(
        statuses.contains("Partial(Resource(FlowWork))"),
        "{statuses:?}"
    );
}

#[test]
fn every_temporary_quota_ends_with_a_coherent_flow_and_no_leak() {
    let code = mixed_code();
    let data = image(&code, None);
    let full = build_with(&data, on(), None);
    let parent = Budget::default();
    let base = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    let mut statuses = std::collections::BTreeSet::new();
    for temp_live_bytes in (61..40_000).step_by(61) {
        let limits = CfgLimits {
            temp_live_bytes,
            ..base
        };
        let flow = build_with(&data, on(), Some(limits));
        if flow.status == FlowStatus::Complete {
            assert_eq!(flow.frames, full.frames);
            assert_eq!(flow.edges, full.edges);
        }
        statuses.insert(format!("{:?}", flow.status));
    }
    assert!(statuses.contains("Complete"), "{statuses:?}");
    assert!(
        statuses.contains("Partial(Resource(TempMemory))"),
        "{statuses:?}"
    );
}

#[test]
fn stub_through_an_import_slot_is_not_a_frame_stub() {
    // The stub is always a direct `jmp rel32` in the corpus. A `jmp dword
    // [slot]` at H, even to a named RTL import, has another length and is
    // rejected.
    let mut code = Code::new(Mode::Name);
    let layout = except(&mut code, TEXT_RVA, Rtl::HandleAnyException, nop, nop);
    code.at(layout.cont, &[0xc3]);
    let slot = BASE + IAT_RVA + 4 * Rtl::HandleAnyException as u32;
    let mut stub = vec![0xff, 0x25];
    stub.extend_from_slice(&slot.to_le_bytes());
    code.at(layout.handler, &stub);
    let flow = build(&code, true);
    assert_eq!(
        flow.reasons(),
        vec![UnresolvedReason::ExceptionStub],
        "{flow:?}"
    );
    assert!(flow.frames.is_empty());
}

#[test]
fn branch_into_an_on_table_loses_to_the_table() {
    // `jz` in the protected body targets the class cell of the table. The
    // instruction decoded there loses to the table data, and the frame stays.
    let mut code = Code::new(Mode::Signature);
    let mut branch = 0;
    let (layout, handlers) = on_clauses_with(&mut code, TEXT_RVA, &[(0x1800, 1)], |code, pc| {
        branch = pc;
        code.at(pc, &[0x74, 0x00])
    });
    code.at(layout.cont, &[0xc3]);
    code.short(branch, 0x74, layout.body + 4);
    let flow = build(&code, true);
    assert_eq!(flow.frames.len(), 1, "{flow:?}");
    assert_eq!(flow.targets(layout.open, EDGE_EXC_HANDLER), handlers);
    assert!(!flow.reasons().contains(&UnresolvedReason::ExceptionTable));
    assert!(!flow.has_instruction(layout.body + 4));
    assert!(flow.unresolved.iter().any(|edge| edge.site_rva == branch));
    assert_eq!(flow.data_ranges.len(), 1);
}

#[test]
fn handler_jumping_back_into_its_on_table_settles() {
    // The only handler jumps back to the count field. Without the table as
    // data, the frame would enable the instruction that rejects it.
    let mut code = Code::new(Mode::Signature);
    let (layout, handlers) = on_clauses(&mut code, TEXT_RVA, &[(0x1800, 0)]);
    code.at(layout.cont, &[0xc3]);
    code.short(handlers[0], 0xeb, layout.body);
    let flow = build(&code, true);
    assert_ne!(
        flow.status,
        FlowStatus::Partial(PartialReason::Resource(CfgResource::RecoveryRounds)),
        "{flow:?}"
    );
    assert!(flow.metrics.recovery_rounds < 4, "{flow:?}");
    assert_eq!(flow.frames.len(), 1);
    assert!(!flow.has_instruction(layout.body));
}

#[test]
fn opening_reached_only_through_its_on_table_rejects_the_frame() {
    // The entry jumps into the class cell, whose bytes jump to the opening.
    // The opening depends on that instruction, so the table is rejected as a
    // structural conflict, and the result is stable.
    let mut code = Code::new(Mode::Signature);
    let start = TEXT_RVA + 2;
    let (layout, _) = on_clauses(&mut code, start, &[(0x1800, 1)]);
    code.at(layout.cont, &[0xc3]);
    let cell = layout.body + 4;
    code.short(TEXT_RVA, 0xeb, cell);
    // The cell bytes are `jmp short +0x1f` and still a mapped class address,
    // 0x4010eb. The jump lands past the frame, on a `jmp` to the opening.
    code.at(cell, &[0xeb, 0x1f, 0x40, 0x00]);
    code.jmp(cell + 2 + 0x1f, start);
    let flow = build(&code, true);
    assert_eq!(
        flow.status,
        FlowStatus::Partial(PartialReason::StructuralConflict),
        "{flow:?}"
    );
    assert!(flow.frames.is_empty());
    assert!(flow.reasons().contains(&UnresolvedReason::ExceptionTable));
    assert!(flow.has_instruction(cell));
    assert!(flow.metrics.recovery_rounds < 4, "{flow:?}");
}

#[test]
fn jump_table_over_an_on_table_rejects_both() {
    // The jump table of the protected body reads its entries from the `on`
    // table, cell and handler, both code addresses.
    let mut code = Code::new(Mode::Signature);
    let mut site = 0;
    let (layout, _) = on_clauses_with(&mut code, TEXT_RVA, &[(0x1800, 1)], |code, pc| {
        let pc = code.at(pc, &[0x83, 0xf8, 0x01, 0x77, 0x07]);
        site = pc;
        code.at(pc, &[0xff, 0x24, 0x85, 0, 0, 0, 0])
    });
    code.at(layout.cont, &[0xc3]);
    code.dword(site + 3, BASE + layout.body + 4);
    let options = FlowOptions {
        include_jump_tables: true,
        ..on()
    };
    let flow = build_with(&image(&code, None), options, None);
    assert!(flow.frames.is_empty(), "{flow:?}");
    assert!(flow.jump_tables.is_empty());
    assert!(flow.data_ranges.is_empty());
    let reasons = flow.reasons();
    assert!(reasons.contains(&UnresolvedReason::ExceptionTable));
    assert!(reasons.contains(&UnresolvedReason::JumpTableOverlap));
}

#[test]
fn except_stub_followed_by_a_finally_jump_is_rejected() {
    // A finally layout whose stub goes to HandleAnyException. The code after
    // the stub jumps back to the body, the shape of a finally, not of an
    // except handler.
    for routine in [Rtl::HandleAnyException, Rtl::HandleAutoException] {
        let (mut code, layout) = simple_finally(Mode::Signature, Terminal::Ret);
        code.stub(layout.handler, routine);
        let flow = build(&code, true);
        assert_eq!(
            flow.reasons(),
            vec![UnresolvedReason::ExceptionStub],
            "{flow:?}"
        );
        assert!(flow.frames.is_empty());
    }
}

#[test]
fn handler_stub_before_the_opening_is_rejected() {
    // `jmp short` over a stub and its except body, then an opening whose
    // `push H` names that earlier stub.
    for routine in [Rtl::HandleAnyException, Rtl::HandleAutoException] {
        let mut code = Code::new(Mode::Signature);
        let stub = TEXT_RVA + 2;
        let open = stub + 5 + 6;
        code.short(TEXT_RVA, 0xeb, open);
        code.stub(stub, routine);
        code.call_rtl(stub + 5, Rtl::DoneExcept);
        code.at(stub + 10, &[0xc3]);
        let pc = code.open(open);
        let pc = code.close(pc);
        code.at(pc, &[0xc3]);
        code.set_handler(open, stub);
        let flow = build(&code, true);
        assert_eq!(
            flow.reasons(),
            vec![UnresolvedReason::ExceptionStub],
            "{flow:?}"
        );
        assert!(flow.frames.is_empty());
    }
    // The same for an `on` table behind an earlier stub.
    let mut code = Code::new(Mode::Signature);
    let stub = TEXT_RVA + 2;
    let table = stub + 5;
    let handler = table + 12;
    let open = handler + 6;
    code.short(TEXT_RVA, 0xeb, open);
    code.stub(stub, Rtl::HandleOnException);
    code.dword(table, 1);
    code.dword(table + 4, BASE + 0x1800);
    code.dword(table + 8, BASE + handler);
    code.call_rtl(handler, Rtl::DoneExcept);
    code.at(handler + 5, &[0xc3]);
    let pc = code.open(open);
    let pc = code.close(pc);
    code.at(pc, &[0xc3]);
    code.set_handler(open, stub);
    let flow = build(&code, true);
    assert_eq!(
        flow.reasons(),
        vec![UnresolvedReason::ExceptionStub],
        "{flow:?}"
    );
    assert!(flow.frames.is_empty());
}

/// A `case` dispatch of two targets that both continue at the returned end.
fn case(code: &mut Code, pc: u32) -> u32 {
    let pc = code.at(pc, &[0x83, 0xf8, 0x01]);
    let ja = pc;
    let site = ja + 2;
    let table = site + 7;
    let first = table + 8;
    let next = first + 4;
    code.short(ja, 0x77, next);
    let mut jump = vec![0xff, 0x24, 0x85];
    jump.extend_from_slice(&(BASE + table).to_le_bytes());
    code.at(site, &jump);
    code.dword(table, BASE + first);
    code.dword(table + 4, BASE + first + 2);
    code.short(first, 0xeb, next);
    code.short(first + 2, 0xeb, next);
    next
}

/// Every frame kind together with jump tables in protected bodies, in
/// handlers and in `on` clauses, a raise and an exit through
/// `TryFinallyExit`. Returns the code and the frames in opening order.
fn structured_code() -> (Code, Vec<Layout>) {
    let mut code = Code::new(Mode::Signature);
    let mut inner = None;
    let first = finally(&mut code, TEXT_RVA, Terminal::Ret, |code, pc| {
        let layout = except(code, pc, Rtl::HandleAnyException, case, case);
        inner = Some(layout);
        layout.cont
    });
    let (second, _) = on_clauses_with(&mut code, first.cont, &[(0x1800, 2), (0, 1)], case);
    let third = finally(
        &mut code,
        second.cont,
        Terminal::PopEaxJmpEax,
        |code, pc| {
            let pc = case(code, pc);
            // `test eax, eax; je` over an exit through `call TryFinallyExit;
            // ret`, then `test eax, eax; jne` over `call RaiseExcept`.
            let pc = code.at(pc, &[0x85, 0xc0, 0x74, 6]);
            let pc = code.call_rtl(pc, Rtl::TryFinallyExit);
            let pc = code.at(pc, &[0xc3, 0x85, 0xc0, 0x75, 5]);
            code.call_rtl(pc, Rtl::RaiseExcept)
        },
    );
    code.at(third.cont, &[0xc3]);
    (code, vec![first, inner.unwrap(), second, third])
}

fn locate_options() -> FlowOptions {
    FlowOptions::LOCATE
}

#[test]
fn exhaustive_needs_both_structure_families_and_a_complete_flow() {
    let (code, _) = structured_code();
    let data = image(&code, None);
    let mut seen = Vec::new();
    for (tables, exceptions) in [(false, false), (true, false), (false, true), (true, true)] {
        let options = FlowOptions {
            include_jump_tables: tables,
            include_exceptions: exceptions,
            ..FlowOptions::default()
        };
        let flow = build_with(&data, options, None);
        assert_eq!(flow.status, FlowStatus::Complete, "{options:?} {flow:?}");
        assert_eq!(flow.exhaustive, tables && exceptions, "{options:?}");
        assert_eq!(flow.metrics.frame_orphans, 0);
        seen.push(flow);
    }
    let both = &seen[3];
    assert_eq!(both.frames.len(), 4);
    assert_eq!(both.jump_tables.len(), 4);
    assert_eq!(both, &build_with(&data, locate_options(), None));
    // Each family alone leaves something out that the other recovers.
    assert!(seen[1].instructions.len() < both.instructions.len());
    assert!(seen[2].instructions.len() < both.instructions.len());
    assert!(seen[0].instructions.len() < seen[1].instructions.len());
}

impl PartialEq for Out {
    fn eq(&self, other: &Self) -> bool {
        (
            self.status,
            self.exhaustive,
            &self.blocks,
            &self.edges,
            &self.unresolved,
            &self.jump_tables,
            &self.data_ranges,
            &self.frames,
            &self.entries,
            &self.instructions,
        ) == (
            other.status,
            other.exhaustive,
            &other.blocks,
            &other.edges,
            &other.unresolved,
            &other.jump_tables,
            &other.data_ranges,
            &other.frames,
            &other.entries,
            &other.instructions,
        )
    }
}

#[test]
fn unresolved_transfers_decide_exhaustiveness_by_kind() {
    let both = locate_options();
    let flow_of = |bytes: &[u8]| {
        let mut code = Code::new(Mode::Signature);
        code.at(TEXT_RVA, bytes);
        build_with(&image(&code, None), both, None)
    };
    // call eax; ret. An unresolved call returns.
    let flow = flow_of(&[0xff, 0xd0, 0xc3]);
    assert_eq!(flow.reasons(), vec![UnresolvedReason::Indirect]);
    assert!(flow.exhaustive);
    // jmp eax, complete but with an unknown successor.
    let flow = flow_of(&[0xff, 0xe0]);
    assert_eq!(flow.status, FlowStatus::Complete);
    assert_eq!(flow.reasons(), vec![UnresolvedReason::IndirectBranch]);
    assert!(!flow.exhaustive);
    // jmp far 0x1b:0x401000, complete but leaving the modeled flow.
    let flow = flow_of(&[0xea, 0x00, 0x10, 0x40, 0x00, 0x1b, 0x00]);
    assert_eq!(flow.status, FlowStatus::Complete);
    assert_eq!(flow.reasons(), vec![UnresolvedReason::FarBranch]);
    assert!(!flow.exhaustive);
    // jz to before the entry, outside the span.
    let mut code = Code::new(Mode::Signature);
    code.at(TEXT_RVA + 0x10, &[0x74, 0xee, 0xc3]);
    let flow = build_at(&image(&code, None), TEXT_RVA + 0x10, both, None);
    assert_eq!(flow.reasons(), vec![UnresolvedReason::OutsideSpan]);
    assert!(!flow.exhaustive);
    // A trap ends its path without a modeled successor.
    let flow = flow_of(&[0x85, 0xc0, 0x74, 0x01, 0xcc, 0xc3]);
    assert_eq!(flow.status, FlowStatus::Complete);
    assert_eq!(flow.metrics.traps, 1);
    assert!(!flow.exhaustive);
    // A jump table without a bound.
    let flow = flow_of(&[0xff, 0x24, 0x85, 0x00, 0x18, 0x40, 0x00]);
    assert_eq!(flow.reasons(), vec![UnresolvedReason::JumpTableNoBound]);
    assert!(!flow.exhaustive);
    // A frame whose stub reaches no identified handler.
    let mut code = Code::new(Mode::Signature);
    let pc = code.open(TEXT_RVA);
    let pc = code.close(pc);
    code.at(pc, &[0xc3]);
    code.jmp(pc + 1, 0x1e00);
    code.set_handler(TEXT_RVA, pc + 1);
    let flow = build_with(&image(&code, None), both, None);
    assert_eq!(flow.reasons(), vec![UnresolvedReason::ExceptionStub]);
    assert!(!flow.exhaustive);
}

#[test]
fn entries_inside_frames_are_not_exhaustive_when_they_reach_a_frame_transition() {
    let (code, _) = structured_code();
    let data = image(&code, None);
    let whole = build_with(&data, locate_options(), None);
    assert!(whole.exhaustive, "{whole:?}");
    let mut residual = 0;
    let mut inside = 0;
    for &(entry, _) in &whole.instructions {
        let flow = build_at(&data, entry, locate_options(), None);
        // Frames of the whole function whose protected body (up to its
        // closing) or finally body (up to its terminal) holds the entry.
        let enclosing: Vec<&ExceptionFrame> = whole
            .frames
            .iter()
            .filter(|frame| {
                (frame.open_rva < entry && entry <= frame.region_end)
                    || (frame.kind == FrameKind::Finally
                        && frame.body_rva <= entry
                        && entry <= frame.terminal_rva)
            })
            .collect();
        if enclosing.is_empty() {
            continue;
        }
        inside += 1;
        let transition = enclosing.iter().any(|frame| {
            flow.has_instruction(frame.region_end) || flow.has_instruction(frame.terminal_rva)
        });
        if transition {
            assert!(!flow.exhaustive, "entry {entry:#x} {flow:?}");
        } else if flow.exhaustive {
            // The documented residual case. No path from the entry leaves
            // the protected body normally, so no transition shows the frame.
            // An exit through `TryFinallyExit` has already left the frame.
            residual += 1;
            let after_exit = whole.blocks.iter().any(|block| {
                block.flags & BLOCK_TRY_FINALLY_EXIT != 0
                    && block.start_rva + u32::from(block.len) > entry
                    && block.start_rva < entry
            });
            assert!(
                after_exit
                    || flow.blocks.iter().any(|block| {
                        block.flags & (BLOCK_NORETURN_CALL | BLOCK_TRY_FINALLY_EXIT) != 0
                    }),
                "entry {entry:#x} {flow:?}"
            );
        }
    }
    assert!(inside > 20 && residual > 0, "{inside} {residual}");
}

#[test]
fn entry_inside_a_finally_body_reaches_an_orphan_terminal() {
    let (code, layout) = simple_finally(Mode::Signature, Terminal::Ret);
    let data = image(&code, None);
    let flow = build_at(&data, layout.body, locate_options(), None);
    assert_eq!(flow.status, FlowStatus::Complete);
    assert!(flow.has_instruction(layout.terminal));
    assert_eq!(flow.metrics.frame_orphans, 1);
    assert!(!flow.exhaustive);
}

#[test]
fn try_finally_exit_outside_a_held_frame_is_an_orphan() {
    let mut code = Code::new(Mode::Signature);
    let mut exit_call = 0;
    let layout = finally(&mut code, TEXT_RVA, Terminal::Ret, |code, pc| {
        let pc = code.at(pc, &[0x85, 0xc0, 0x74, 6]);
        exit_call = pc;
        let pc = code.call_rtl(pc, Rtl::TryFinallyExit);
        code.at(pc, &[0xc3])
    });
    code.at(layout.cont, &[0xc3]);
    let data = image(&code, None);
    let flow = build_at(&data, exit_call, locate_options(), None);
    assert_eq!(flow.status, FlowStatus::Complete);
    assert_eq!(flow.metrics.frame_orphans, 1);
    assert!(!flow.exhaustive);
    let whole = build_with(&data, locate_options(), None);
    assert!(whole.exhaustive, "{whole:?}");
}

/// Answers of the location queries for `vas` (RVAs), in one batch, in the
/// reversed batch, and one by one with a cold and with a warm cache, which
/// must all agree.
fn locate_all(data: &[u8], vas: &[u32]) -> (Vec<DecodedAt>, Vec<Owner>) {
    let mut parent = Budget::default();
    let view = PeView::parse(data, &mut parent).unwrap();
    let exports = ExportTable::parse(&view, &mut parent).unwrap();
    let imports = ImportTable::parse(&view, &mut parent).unwrap();
    let classes = ClassIndex::discover(&view, &mut parent).unwrap();
    let index = CodeIndex::build(&view, &exports, &imports, &classes, &mut parent).unwrap();
    let locator = Locator::new(&view, &exports, &imports, &classes, &index, &mut parent).unwrap();
    let vas: Vec<Va> = vas.iter().map(|&rva| Va(u64::from(BASE + rva))).collect();
    let limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    let decoded = locator
        .decoded_at_many(&mut cache, &mut budget, &vas)
        .unwrap();
    let owners = locator
        .owner_of_many(&mut cache, &mut budget, &vas)
        .unwrap();
    let reversed: Vec<Va> = vas.iter().rev().copied().collect();
    let mut cold = FlowCache::new();
    let mut backward = locator
        .decoded_at_many(&mut cold, &mut budget, &reversed)
        .unwrap();
    backward.reverse();
    assert_eq!(backward, decoded);
    for (at, &va) in vas.iter().enumerate() {
        assert_eq!(
            locator.decoded_at(&mut cache, &mut budget, va).unwrap(),
            decoded[at]
        );
        let mut alone = FlowCache::new();
        assert_eq!(
            locator.owner_of(&mut alone, &mut budget, va).unwrap(),
            owners[at]
        );
    }
    assert_eq!(budget.temp_bytes(), 0);
    (decoded, owners)
}

fn start_of(answer: &DecodedAt) -> Option<u32> {
    match answer {
        DecodedAt::Start { via, .. }
        | DecodedAt::Inside { via, .. }
        | DecodedAt::Data { via, .. }
        | DecodedAt::Absent { via } => Some((via.flow.start.0 - u64::from(BASE)) as u32),
        _ => None,
    }
}

#[test]
fn locate_answers_inside_handlers_tables_and_their_data() {
    let (mut code, layouts) = structured_code();
    // A call elsewhere makes the entry an index start.
    code.call(0x1b80, TEXT_RVA);
    let data = image(&code, None);
    let whole = build_with(&data, locate_options(), None);
    let [finally_one, except_one, on_one, finally_two] = layouts[..] else {
        unreachable!()
    };
    let table = whole.jump_tables[0];
    let case_target = whole
        .targets(table.site_rva, EDGE_TABLE_CASE)
        .last()
        .copied()
        .unwrap();
    let on_handler = whole.entries[0].handler_rva;
    let vas = [
        except_one.body,
        on_handler,
        finally_one.body,
        finally_two.body,
        case_target,
        table.table_rva + 2,
        on_one.body + 4,
        except_one.handler,
        except_one.handler + 2,
    ];
    let (decoded, owners) = locate_all(&data, &vas);
    for answer in &decoded[..5] {
        assert!(
            matches!(answer, DecodedAt::Start { via, .. } if via.exhaustive),
            "{answer:?}"
        );
    }
    assert!(matches!(
        decoded[5],
        DecodedAt::Data {
            kind: DataKind::AddressTable,
            len: 8,
            ..
        }
    ));
    assert!(matches!(
        decoded[6],
        DecodedAt::Data {
            kind: DataKind::ExceptionTable,
            ..
        }
    ));
    // Only the RTL enters the stub, so no flow explores it and no answer
    // claims its absence.
    for answer in &decoded[7..] {
        assert!(
            matches!(answer, DecodedAt::NotRecovered { candidates } if *candidates > 0),
            "{answer:?}"
        );
    }
    for (answer, owner) in decoded.iter().zip(&owners).take(7) {
        assert_eq!(start_of(answer), Some(TEXT_RVA));
        assert!(
            matches!(owner, Owner::Verified { via } if via.flow.start.0 == u64::from(BASE + TEXT_RVA))
        );
    }
    for owner in &owners[7..] {
        assert!(matches!(owner, Owner::NotRecovered { .. }), "{owner:?}");
    }
}

#[test]
fn locate_never_proves_absence_after_a_dead_fallthrough() {
    // A try body with `test eax, eax; jne` over `call RaiseExcept` and two
    // dead `nop`. The normal exit is reachable, so the frame is complete,
    // and the bytes after the raise are a gap.
    let mut code = Code::new(Mode::Signature);
    let mut dead = 0;
    let layout = finally(&mut code, TEXT_RVA, Terminal::Ret, |code, pc| {
        let pc = code.at(pc, &[0x85, 0xc0, 0x75, 7]);
        let pc = code.call_rtl(pc, Rtl::RaiseExcept);
        dead = pc;
        code.at(pc, &[0x90, 0x90])
    });
    code.at(layout.cont, &[0xc3]);
    // A finally whose protected body always raises, so its continuation is
    // never reached.
    let second_start = (layout.cont + 0x40) & !3;
    let unreached = finally(&mut code, second_start, Terminal::Ret, |code, pc| {
        code.call_rtl(pc, Rtl::RaiseExcept)
    });
    code.at(unreached.cont, &[0x90, 0xc3]);
    // Calls elsewhere make both functions index starts.
    code.call(0x1b00, second_start);
    code.call(0x1b80, TEXT_RVA);
    let data = image(&code, None);
    let whole = build_with(&data, locate_options(), None);
    assert!(whole.exhaustive, "{whole:?}");
    assert!(!whole.has_instruction(dead));
    let second = build_at(&data, second_start, locate_options(), None);
    assert!(second.exhaustive, "{second:?}");
    assert!(second.frames[0].flags & FRAME_CONT_UNREACHED != 0);
    let (decoded, _) = locate_all(&data, &[dead, dead + 1, unreached.cont, unreached.cont + 1]);
    for answer in decoded {
        assert!(
            matches!(answer, DecodedAt::NotRecovered { candidates } if candidates > 0),
            "{answer:?}"
        );
    }
}

#[test]
fn recognized_table_data_conflicts_with_a_heuristic_start_inside_it() {
    let mut code = Code::new(Mode::Signature);
    let end = case(&mut code, TEXT_RVA);
    code.at(end, &[0xc3]);
    let table = TEXT_RVA + 12;
    // Calls elsewhere make the function and the second entry weak starts.
    code.call(0x1b00, table + 4);
    code.call(0x1b80, TEXT_RVA);
    let data = image(&code, None);
    let (decoded, owners) = locate_all(&data, &[table, table + 4, table + 5]);
    assert!(
        matches!(decoded[0], DecodedAt::Data { start, .. } if start.0 == u64::from(BASE + table))
    );
    for answer in &decoded[1..] {
        match answer {
            DecodedAt::Conflict { first, second } => {
                assert!(matches!(
                    first.coverage,
                    Coverage::Start { .. } | Coverage::Inside { .. }
                ));
                assert!(matches!(second.coverage, Coverage::Data { .. }));
            }
            other => panic!("{other:?}"),
        }
    }
    assert!(
        matches!(owners[1], Owner::Ambiguous { .. } | Owner::Insufficient(_)),
        "{:?}",
        owners[1]
    );
}

/// A finally frame whose body ends with a `ret` that is not right before the
/// stub at `handler`, with one `nop` between them. Returns the continuation.
fn finally_with_padded_terminal(code: &mut Code, open: u32) -> u32 {
    let pc = code.open(open);
    let pc = nop(code, pc);
    let push = code.close(pc);
    let body = push + 5;
    let handler = body + 3;
    let cont = handler + 7;
    code.push(push, cont);
    code.at(body, &[0x90, 0xc3, 0x90]);
    code.stub(handler, Rtl::HandleFinally);
    code.short(handler + 5, 0xeb, body);
    code.set_handler(open, handler);
    cont
}

#[test]
fn finally_body_without_a_terminal_form_leaves_its_continuation_unknown() {
    let mut code = Code::new(Mode::Signature);
    let cont = finally_with_padded_terminal(&mut code, TEXT_RVA);
    code.at(cont, &[0x90, 0x90, 0x90, 0xc3]);
    let data = image(&code, None);
    let flow = build_with(&data, FlowOptions::LOCATE, None);
    assert_eq!(
        flow.status,
        FlowStatus::Partial(PartialReason::UnresolvedTarget)
    );
    assert!(!flow.exhaustive);
    assert!(
        flow.unresolved
            .iter()
            .any(|edge| edge.reason == UnresolvedReason::FinallyContinuation),
        "{:?}",
        flow.unresolved
    );
}

#[test]
fn code_behind_an_unknown_finally_continuation_is_never_absent() {
    let mut code = Code::new(Mode::Signature);
    let side = TEXT_RVA + 0x100;
    let far = TEXT_RVA + 0x200;
    // test eax, eax; jne side, then the frame, whose continuation jumps over
    // the side block to far.
    code.at(TEXT_RVA, &[0x85, 0xc0, 0x0f, 0x85]);
    code.dword(TEXT_RVA + 4, side - (TEXT_RVA + 8));
    let cont = finally_with_padded_terminal(&mut code, TEXT_RVA + 8);
    code.jmp(cont, far);
    code.at(side, &[0x90, 0xc3]);
    code.at(far, &[0x90, 0x90, 0xc3]);
    code.call(0x1b00, TEXT_RVA);
    let data = image(&code, None);
    let whole = build_with(&data, locate_options(), None);
    assert!(!whole.exhaustive);
    let (decoded, _) = locate_all(&data, &[cont, far]);
    for answer in &decoded {
        assert!(
            matches!(answer, DecodedAt::NotRecovered { .. }),
            "{answer:?}"
        );
    }
}

#[test]
fn an_unrecognized_frame_nested_in_a_recognized_one_is_an_orphan() {
    let mut code = Code::new(Mode::Signature);
    let hidden = 0x1a00;
    let layout = finally(&mut code, TEXT_RVA, Terminal::Ret, |code, pc| {
        // push ebp; mov eax, H; push eax; push fs:[0]; mov fs:[0], esp, a
        // form the recognizer does not accept, then pop fs:[0]; add esp, 8.
        let mut bytes = vec![0x55, 0xb8];
        bytes.extend_from_slice(&(BASE + hidden).to_le_bytes());
        bytes.extend_from_slice(&[0x50, 0x64, 0xff, 0x35, 0, 0, 0, 0]);
        bytes.extend_from_slice(&[0x64, 0x89, 0x25, 0, 0, 0, 0]);
        let pc = code.at(pc, &bytes);
        code.at(pc, &[0x64, 0x8f, 0x05, 0, 0, 0, 0, 0x83, 0xc4, 0x08])
    });
    code.at(layout.cont, &[0xc3]);
    code.at(hidden, &[0x90, 0x90, 0xc3]);
    let data = image(&code, None);
    let flow = build_with(&data, FlowOptions::LOCATE, None);
    assert_eq!(flow.frames.len(), 1);
    // The link of the hidden frame is not explained by the outer frame. Its
    // closing write lies inside the outer frame and is.
    assert_eq!(flow.metrics.frame_orphans, 1);
    assert!(!flow.exhaustive);
}

#[test]
fn a_transaction_fallback_is_a_trap() {
    let mut code = Code::new(Mode::Signature);
    // xbegin +2; ret; nop; nop; ret
    code.at(
        TEXT_RVA,
        &[0xc7, 0xf8, 0x02, 0, 0, 0, 0xc3, 0x90, 0x90, 0xc3],
    );
    let data = image(&code, None);
    let flow = build_with(&data, FlowOptions::LOCATE, None);
    assert_eq!(flow.metrics.traps, 1);
    assert!(!flow.exhaustive);
}

#[test]
fn frame_transition_checks_grow_linearly_with_the_frames() {
    let work = |frames: u32| {
        let mut code = Code::new(Mode::Signature);
        let mut pc = TEXT_RVA;
        for _ in 0..frames {
            pc = except(&mut code, pc, Rtl::HandleAnyException, nop, nop).cont;
        }
        code.at(pc, &[0xc3]);
        let data = image(&code, None);
        let flow = build_with(&data, FlowOptions::LOCATE, None);
        assert_eq!(flow.status, FlowStatus::Complete);
        assert_eq!(flow.frames.len(), frames as usize);
        assert!(flow.exhaustive);
        flow.metrics.construction_work
    };
    let (small, middle, large) = (work(16), work(32), work(64));
    // Twice the frames cost about twice the extra work, not four times.
    assert!(
        (large - middle) * 2 < (middle - small) * 5,
        "{small} {middle} {large}"
    );
}

#[test]
fn absent_needs_every_start_within_the_span_among_the_candidates() {
    let mut code = Code::new(Mode::Signature);
    let target = TEXT_RVA + 0x100;
    code.jmp(TEXT_RVA, target);
    let weak: Vec<u32> = (0..4).map(|n| TEXT_RVA + 0x10 + 4 * n).collect();
    for &start in &weak {
        code.at(start, &[0x90, 0xc3]);
    }
    code.at(target, &[0x90, 0x90, 0xc3]);
    code.call(0x1b00, TEXT_RVA);
    for (n, &start) in weak.iter().enumerate() {
        code.call(0x1b10 + 5 * n as u32, start);
    }
    let data = image(&code, None);
    let whole = build_with(&data, locate_options(), None);
    assert!(whole.exhaustive && whole.has_instruction(target));
    // The four nearest starts leave the address out, the fifth holds it.
    let (decoded, _) = locate_all(&data, &[target]);
    assert!(
        matches!(decoded[0], DecodedAt::NotRecovered { candidates: 4 }),
        "{:?}",
        decoded[0]
    );
}

/// Sizes of the flow at `start` that the work of a location query depends on.
#[derive(Debug)]
struct Sizes {
    unresolved: usize,
    calls: usize,
    exhaustive_work: u64,
    ranges: usize,
    blocks: usize,
    frames: usize,
}

/// One single query.
struct Query {
    answer: DecodedAt,
    query_work: u64,
    session_work: u64,
}

/// Answers `rvas` one by one in one session and one cache, with the query
/// work and the session work each one charged, the flow builds and the sizes
/// of the flow at `start`. `session_work` replaces the session quota.
fn single_queries(
    data: &[u8],
    start: u32,
    rvas: &[u32],
    session_work: Option<u64>,
) -> (Vec<Query>, u64, Sizes) {
    let mut parent = Budget::default();
    let view = PeView::parse(data, &mut parent).unwrap();
    let exports = ExportTable::parse(&view, &mut parent).unwrap();
    let imports = ImportTable::parse(&view, &mut parent).unwrap();
    let classes = ClassIndex::discover(&view, &mut parent).unwrap();
    let index = CodeIndex::build(&view, &exports, &imports, &classes, &mut parent).unwrap();
    let locator = Locator::new(&view, &exports, &imports, &classes, &index, &mut parent).unwrap();
    let mut limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    if let Some(work) = session_work {
        limits.session_work = work;
    }
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    let mut queries = Vec::new();
    for &rva in rvas {
        let (query, session) = (budget.stats().query_work, budget.session_work());
        let answer = locator
            .decoded_at(&mut cache, &mut budget, Va(u64::from(BASE + rva)))
            .unwrap();
        queries.push(Query {
            answer,
            query_work: budget.stats().query_work - query,
            session_work: budget.session_work() - session,
        });
    }
    let misses = cache.stats.misses;
    let mut fresh = Budget::default();
    let limits = CfgLimits::for_budget(&fresh, TEXT_RAW as u64);
    let mut budget = CfgBudget::new(&mut fresh, limits);
    let mut cache = FlowCache::new();
    let flow = cache
        .get(
            &view,
            &index,
            &imports,
            Va(u64::from(BASE + start)),
            FlowOptions::LOCATE,
            &mut budget,
        )
        .unwrap();
    let sizes = Sizes {
        unresolved: flow.unresolved.len(),
        calls: flow.calls.len(),
        exhaustive_work: flow.exhaustive_work(),
        ranges: flow.data_ranges.len(),
        blocks: flow.block_starts().len(),
        frames: flow.exception_frames.len(),
    };
    (queries, misses, sizes)
}

/// Comparisons of one binary search over `len` items, at least one.
fn search(len: usize) -> u64 {
    u64::from(usize::BITS - len.leading_zeros()).max(1)
}

/// A function of `count` unresolved `call eax` sites and a `ret`, made an
/// index start by a call from a later function. Returns the image and the
/// address right after the `ret`, which no flow covers.
fn unresolved_calls(count: u32) -> (Vec<u8>, u32) {
    let mut code = Code::new(Mode::Signature);
    let mut pc = TEXT_RVA;
    for _ in 0..count {
        pc = code.at(pc, &[0xff, 0xd0]);
    }
    let gap = code.at(pc, &[0xc3]);
    code.call(0x1f00, TEXT_RVA);
    (image(&code, None), gap)
}

#[test]
fn exhaustiveness_is_charged_by_the_unresolved_calls_on_every_query() {
    let mut warm = Vec::new();
    for count in [4u32, 64, 512] {
        let (data, gap) = unresolved_calls(count);
        let (queries, misses, sizes) = single_queries(&data, TEXT_RVA, &[gap, gap, gap], None);
        assert_eq!(
            (sizes.unresolved, sizes.calls),
            (count as usize, count as usize)
        );
        assert_eq!(
            sizes.exhaustive_work,
            u64::from(count) * search(count as usize)
        );
        for query in &queries {
            assert!(
                matches!(query.answer, DecodedAt::Absent { via } if via.exhaustive),
                "{:?}",
                query.answer
            );
        }
        // The flow is built once, and every query on the cached flow pays the
        // same work again.
        assert_eq!(misses, 1);
        assert_eq!(queries[1].query_work, queries[2].query_work);
        assert_eq!(queries[1].session_work, queries[2].session_work);
        warm.push((
            queries[1].query_work,
            sizes.unresolved as u64 + sizes.exhaustive_work,
        ));
    }
    // The query work grows by exactly the reliability pass and the
    // exhaustiveness bound, everything else is the same.
    for pair in warm.windows(2) {
        assert_eq!(pair[1].0 - pair[0].0, pair[1].1 - pair[0].1, "{warm:?}");
    }
}

#[test]
fn exhaustiveness_short_of_work_answers_budget() {
    let (data, gap) = unresolved_calls(512);
    // Building the flow needs headroom above the work it uses, so enough
    // repeated queries make the last one the first to run out.
    let rvas = [gap; 64];
    let all = |quota| single_queries(&data, TEXT_RVA, &rvas, quota).0;
    let queries = all(None);
    let warm = queries[1].session_work;
    let used: u64 = queries.iter().map(|query| query.session_work).sum();
    let short = all(Some(used - 1));
    let (last, earlier) = short.split_last().unwrap();
    for (query, expected) in earlier.iter().zip(&queries) {
        assert_eq!(query.answer, expected.answer);
        assert_eq!(query.session_work, expected.session_work);
    }
    // The last query, on the cached flow, stops before it decides anything.
    assert_eq!(
        last.answer,
        DecodedAt::Budget(Exhaustion::Cfg(CfgResource::SessionWork))
    );
    assert!(last.session_work < warm);
    let enough = all(Some(used));
    assert_eq!(enough.last().unwrap().answer, queries[1].answer);
    assert_eq!(enough.last().unwrap().session_work, warm);
}

#[test]
fn an_address_outside_the_blocks_is_charged_by_the_ranges_blocks_and_frames() {
    let mut seen = Vec::new();
    for (cases, framed) in [(1u32, false), (8, false), (64, false), (8, true)] {
        let mut code = Code::new(Mode::Signature);
        let mut pc = TEXT_RVA;
        if framed {
            let layout = except(&mut code, pc, Rtl::HandleAnyException, nop, nop);
            pc = layout.cont;
        }
        for _ in 0..cases {
            pc = case(&mut code, pc);
        }
        // The `ret` is covered, the address after it is not.
        let inside = pc;
        let gap = code.at(pc, &[0xc3]);
        code.call(0x1f00, TEXT_RVA);
        let data = image(&code, None);
        let (queries, _, sizes) = single_queries(&data, TEXT_RVA, &[inside, inside, gap], None);
        assert!(
            matches!(queries[1].answer, DecodedAt::Start { .. }),
            "{:?}",
            queries[1].answer
        );
        assert!(
            matches!(queries[2].answer, DecodedAt::Absent { .. }),
            "{:?}",
            queries[2].answer
        );
        assert_eq!(sizes.ranges, cases as usize);
        assert_eq!(sizes.frames, usize::from(framed));
        // Both queries find the flow in the cache and pay the same for it.
        // The block walk of the covered address is not query work, so the
        // difference is the search outside the blocks.
        let outside = search(sizes.ranges) + search(sizes.blocks) + sizes.frames as u64;
        assert_eq!(
            queries[2].query_work - queries[1].query_work,
            outside,
            "{sizes:?}"
        );
        seen.push(outside);
    }
    assert!(
        seen[0] < seen[1] && seen[1] < seen[2] && seen[1] < seen[3],
        "{seen:?}"
    );
}
