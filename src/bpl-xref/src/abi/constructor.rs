//! The exception frame that a class constructor links through the RTL.
//!
//! A constructor that has to allocate its object calls `ClassCreate`, which links an exception
//! frame in the 16 bytes that the constructor made room for, and unlinks it at its end. The flow
//! shows the unlink alone, a `pop dword fs:[0]` outside of every frame that it holds
//! ([`crate::cfg::FlowMetrics::frame_orphans`]), and the dataflow takes nothing from such a flow,
//! since the frame may have a handler that the flow does not show. [`constructor_frame`] finds both
//! halves in the form that the compilers give them.
//!
//! ```text
//!         ...
//!         test dl, dl
//!         je   body
//!         add  esp, -10h
//!         call ClassCreate
//! body:   ...
//!         je   end
//!         ...
//!         call AfterConstruction
//!         pop  dword fs:[0]
//!         add  esp, 0Ch
//! end:    ...
//!         ret
//! ```
//!
//! Past the `pop` the function only returns, so an execution passes there once at most and unlinks
//! one frame at most. If `ClassCreate` ran, that is the frame that it linked, whose handler leaves
//! through the RTL. If it did not run, neither does the `pop`. What this takes for granted is
//! [`crate::program::Supposition::ConstructorFrame`], and every answer that says something of the
//! function supposes it.
//!
//! With its orphan explained, the constructor is as sure as a function whose flow has none, and no
//! more, since a flow does not see every frame ([`crate::cfg::Flow::exhaustive`]).
//!
//! The call also gives the constructor its object. With a flag in DL above zero `ClassCreate`
//! creates one of the class in EAX, and below zero it gives back the EAX that it received, which is
//! the object already. With zero nothing calls it and EAX has the object too. So `Self` is a class
//! or an object before the call and an object past it, as long as nothing but that zero goes around
//! the call ([`ConstructorFrame::keeps_self`]).
//!
//! The search reads the finished flow and changes nothing in it. Each step is charged to the
//! dataflow work of the session before it runs, with at most a few units per block, edge, call,
//! exception frame and byte of the flow. Only the blocks before the test and after the closing are
//! decoded, each of them once, and their decoding is charged to the redecode quota.

use memchr::memchr_iter;

use crate::cfg::{
    BasicBlock, CfgBudget, CfgError, EDGE_CONDITIONAL_FALSE, EDGE_NEXT, Edge, Flow, FlowKey,
    RedecodeKind, Visit, WorkKind, routine_at, search_work,
};
use crate::code_index::{CodeIndex, Routine};
use crate::symbols::{ImportTable, ImportTarget};
use crate::x86::{FlowControl, Instruction, OperandKind, Register};
use crate::{PeView, Rva, Va};

/// `test dl, dl`, `je` over the next two instructions, `add esp, -10h` and the opcode of the call.
const OPENING: [u8; 8] = [0x84, 0xd2, 0x74, 0x08, 0x83, 0xc4, 0xf0, 0xe8];
/// Bytes of [`OPENING`] before the block that links the frame, and of that block before its call.
const TEST: u32 = 4;
const ROOM: u32 = 3;
/// `pop dword fs:[0]` and `add esp, 0Ch`.
const CLOSING: [u8; 10] = [0x64, 0x8f, 0x05, 0, 0, 0, 0, 0x83, 0xc4, 0x0c];
/// Bytes of the `pop`.
const UNLINK: usize = 7;
/// Bytes of a direct call.
const CALL: usize = 5;
/// Opcode of a short `je`.
const JE: u8 = 0x74;

/// `ClassCreate` and the handler of its frame, right after its `ret`, in every binary measured,
/// from Delphi 5 to Delphi 12.
const CLASS_CREATE: [u8; 77] = [
    0x52, 0x51, 0x53, 0x84, 0xd2, 0x7c, 0x03, 0xff, 0x50, 0xf4, 0x31, 0xd2, 0x8d, 0x4c, 0x24, 0x10,
    0x64, 0x8b, 0x1a, 0x89, 0x19, 0x89, 0x69, 0x08, 0xc7, 0x41, 0x04, 0, 0, 0, 0, 0x89, 0x41, 0x0c,
    0x64, 0x89, 0x0a, 0x5b, 0x59, 0x5a, 0xc3, 0xe9, 0, 0, 0, 0, 0x8b, 0x44, 0x24, 0x2c, 0x8b, 0x40,
    0x0c, 0x85, 0xc0, 0x74, 0x0e, 0x8b, 0x08, 0xb2, 0x81, 0x50, 0xff, 0x51, 0xfc, 0x58, 0xe8, 0, 0,
    0, 0, 0xe8, 0, 0, 0, 0, 0xc3,
];
/// Where the handler starts.
const HANDLER: u32 = 41;
/// The fields of four bytes that differ between images. The address of the handler, and the
/// distances to `HandleAnyException`, to `ClassDestroy` and to `RaiseAgain`.
const HANDLER_FIELD: usize = 27;
const HANDLE_FIELD: usize = 42;
const DESTROY_FIELD: usize = 67;
const RAISE_FIELD: usize = 72;
const FIELDS: [usize; 4] = [HANDLER_FIELD, HANDLE_FIELD, DESTROY_FIELD, RAISE_FIELD];
/// Start of the name that a package imports `ClassCreate` by.
const NAME: &[u8] = b"@System@@ClassCreate$";
/// Work of telling whether a routine is `ClassCreate`, above the looks at its bytes or at its name,
/// at the two routines that its handler goes to and at the tables of the image.
const IDENTITY_WORK: u64 = 512;

/// The call of a class constructor that links the frame that the only orphan of its flow unlinks.
/// Only [`constructor_frame`] makes one, and the dataflow states facts of a flow with an orphan
/// only with it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ConstructorFrame {
    flow: FlowKey,
    call: usize,
    /// Whether each instruction before the test of DL only goes on to it, and none reads the EAX
    /// that the constructor received or writes it or EDX. What the call gives back is then the
    /// object of the constructor. No other place has a copy of that EAX, and only a zero in DL goes
    /// around the call. So past the call a value that is that EAX is the object too.
    pub(crate) keeps_self: bool,
}

impl ConstructorFrame {
    /// The position of the call in `Flow::calls`, when `flow` is the one of the constructor.
    pub(crate) fn call_in(self, flow: &Flow) -> Option<usize> {
        (self.flow == flow.key).then_some(self.call)
    }
}

/// The frame of the constructor that `flow` is, whose only orphan it then explains. `None` for a
/// flow with another number of orphans or with a trap, without any work.
pub(crate) fn constructor_frame(
    budget: &mut CfgBudget<'_>,
    image: &PeView<'_>,
    index: &CodeIndex<'_>,
    imports: &ImportTable<'_>,
    flow: &Flow,
) -> Result<Option<ConstructorFrame>, CfgError> {
    if flow.metrics.frame_orphans != 1 || flow.metrics.traps != 0 {
        return Ok(None);
    }
    let mut search = Search {
        budget,
        image,
        index,
        imports,
        flow,
        section: search_work(image.sections().len()),
        keeps_self: false,
    };
    let found = search.run()?;
    Ok(found.map(|call| ConstructorFrame {
        flow: flow.key,
        call,
        keeps_self: search.keeps_self,
    }))
}

/// The search of both halves in `flow`. A block is named by its position in `Flow::blocks`, where
/// the first one is that of the entry, since no code before it is followed.
struct Search<'s, 'p> {
    budget: &'s mut CfgBudget<'p>,
    image: &'s PeView<'s>,
    index: &'s CodeIndex<'s>,
    imports: &'s ImportTable<'s>,
    flow: &'s Flow,
    /// Work of finding the bytes of an address.
    section: u64,
    /// [`ConstructorFrame::keeps_self`], which [`Search::lead`] finds.
    keeps_self: bool,
}

impl<'s> Search<'s, '_> {
    /// The position in `Flow::calls` of the call that links the frame.
    fn run(&mut self) -> Result<Option<usize>, CfgError> {
        let Some((link, call, target)) = self.opening()? else {
            return Ok(None);
        };
        let Some(unlink) = self.closing()? else {
            return Ok(None);
        };
        let found = self.ways_in(link, unlink)?
            && self.is_class_create(target)?
            && self.lead(link)?
            && self.tail(unlink)?;
        Ok(found.then_some(call))
    }

    fn pay(&mut self, units: u64) -> Result<(), CfgError> {
        Ok(self.budget.charge_work(units, WorkKind::Dataflow)?)
    }

    /// The bytes of the file from `rva` on, paid with [`Search::section`].
    fn bytes(&self, rva: u32) -> &'s [u8] {
        self.image.tail(Rva(rva)).unwrap_or_default()
    }

    fn call_at(&self, site: u32) -> Option<usize> {
        let calls = &self.flow.calls;
        calls
            .binary_search_by_key(&site, |call| {
                crate::look();
                call.site_rva
            })
            .ok()
    }

    /// The block that links the frame, the only one with the form of [`OPENING`], with its call and
    /// the routine called, where no other call of the flow goes.
    fn opening(&mut self) -> Result<Option<(usize, usize, u32)>, CfgError> {
        let (blocks, calls) = (&self.flow.blocks, &self.flow.calls);
        self.pay(blocks.len() as u64)?;
        let mut found = None;
        for (at, block) in blocks.iter().enumerate() {
            crate::look();
            if block.len != 8 || block.instruction_count != 2 {
                continue;
            }
            self.pay(self.section + OPENING.len() as u64)?;
            let code = self.bytes(block.start_rva.wrapping_sub(TEST));
            if code.starts_with(&OPENING) && found.replace(at).is_some() {
                return Ok(None);
            }
        }
        let Some(link) = found else {
            return Ok(None);
        };
        self.pay(search_work(calls.len()) + calls.len() as u64)?;
        let Some(call) = self.call_at(blocks[link].start_rva + ROOM) else {
            return Ok(None);
        };
        let Some(target) = calls[call].target() else {
            return Ok(None);
        };
        let same = calls.iter().filter(|other| {
            crate::look();
            other.target() == Some(target)
        });
        Ok((same.count() == 1).then_some((link, call, target)))
    }

    /// The block that unlinks the frame. It ends with a direct call and [`CLOSING`], outside of
    /// every frame that the flow holds, and the bytes of its `pop` are nowhere else in the flow.
    fn closing(&mut self) -> Result<Option<usize>, CfgError> {
        let (blocks, frames) = (&self.flow.blocks, &self.flow.exception_frames);
        self.pay(blocks.len() as u64 * (1 + self.section))?;
        self.pay(blocks.iter().map(|block| u64::from(block.len)).sum())?;
        let mut found = None;
        for (at, block) in blocks.iter().enumerate() {
            let code = self.bytes(block.start_rva);
            let code = &code[..code.len().min(usize::from(block.len))];
            for offset in memchr_iter(CLOSING[0], code) {
                if code[offset..].starts_with(&CLOSING[..UNLINK])
                    && found.replace((at, code, offset)).is_some()
                {
                    return Ok(None);
                }
            }
        }
        let Some((unlink, code, offset)) = found else {
            return Ok(None);
        };
        self.pay(search_work(self.flow.calls.len()) + frames.len() as u64)?;
        let pop = blocks[unlink].start_rva + offset as u32;
        let called = offset >= CALL
            && self
                .call_at(pop - CALL as u32)
                .is_some_and(|call| self.flow.calls[call].target().is_some());
        let held = frames.iter().any(|frame| {
            crate::look();
            (frame.open_rva..frame.handler_rva).contains(&pop)
        });
        Ok((code[offset..] == CLOSING && called && !held).then_some(unlink))
    }

    /// Whether the blocks up to `link` follow each other and each is entered from the one before
    /// alone, or from itself, and `unlink` is entered only past a `je` that goes to its end. One of
    /// the first blocks may still lead elsewhere, which [`goes_on`] tells.
    fn ways_in(&mut self, link: usize, unlink: usize) -> Result<bool, CfgError> {
        let flow = self.flow;
        let (blocks, starts) = (&flow.blocks, flow.block_starts());
        self.pay((blocks.len() + flow.edges.len()) as u64)?;
        for (from, block) in blocks.iter().enumerate() {
            crate::look();
            if from < link && !follows(block, &blocks[from + 1]) {
                return Ok(false);
            }
            for edge in edges(flow, block) {
                crate::look();
                let to = edge.target_rva;
                let next = from < link && to == starts[from + 1];
                if to <= starts[link] && to != block.start_rva && !next {
                    return Ok(false);
                }
                if to == starts[unlink] && edge.kind != EDGE_CONDITIONAL_FALSE {
                    return Ok(false);
                }
            }
        }
        self.pay(self.section)?;
        let over = blocks[unlink].len;
        let guard = self.bytes(starts[unlink].wrapping_sub(2));
        Ok(over < 0x80 && guard.starts_with(&[JE, over as u8]))
    }

    /// Whether the routine at `target` is `ClassCreate`, by the name that it is imported by, or by
    /// its bytes with a handler of its own that goes to the routines of the RTL.
    fn is_class_create(&mut self, target: u32) -> Result<bool, CfgError> {
        self.pay(IDENTITY_WORK)?;
        let code = self.bytes(target);
        if let [0xff, 0x25, a, b, c, d, ..] = *code {
            let slot = Va(u32::from_le_bytes([a, b, c, d]).into());
            let slot = self.image.va_to_rva(slot);
            let import = slot.and_then(|slot| self.imports.by_slot(slot));
            return Ok(import.is_some_and(|(_, import)| match import.target {
                ImportTarget::Name { name, .. } => name.starts_with(NAME),
                ImportTarget::Ordinal(_) => false,
            }));
        }
        let Some(code) = code.first_chunk::<{ CLASS_CREATE.len() }>() else {
            return Ok(false);
        };
        let mut bytes = code.iter().zip(&CLASS_CREATE).enumerate();
        let same = bytes.all(|(at, (found, known))| {
            crate::look();
            found == known || FIELDS.iter().any(|&field| (field..field + 4).contains(&at))
        });
        let field =
            |at: usize| u32::from_le_bytes([code[at], code[at + 1], code[at + 2], code[at + 3]]);
        let goes_to = |at: usize| {
            let next = target.wrapping_add(at as u32 + 4);
            let to = next.wrapping_add(field(at));
            routine_at(self.image, self.index, self.imports, to)
        };
        let handler = self.image.image_base().0 + u64::from(target) + u64::from(HANDLER);
        Ok(same
            && u64::from(field(HANDLER_FIELD)) == handler
            && goes_to(HANDLE_FIELD) == Some(Routine::HandleAnyException)
            && goes_to(RAISE_FIELD) == Some(Routine::RaiseAgain))
    }

    /// Whether the code from the entry to the test neither calls nor names the chain of frames, and
    /// the test is an instruction of the flow. The same instructions say whether the call gives the
    /// constructor its object.
    fn lead(&mut self, link: usize) -> Result<bool, CfgError> {
        let blocks = &self.flow.blocks;
        let base = self.image.image_base().0;
        let test = base + u64::from(blocks[link].start_rva - TEST);
        let (mut tested, mut kept) = (false, true);
        for block in &blocks[..link] {
            let start = base + u64::from(block.start_rva);
            let quiet = self.quiet(block, |instruction| {
                let at = instruction.address.0;
                tested |= at == test;
                // Past the test there is only its `je`.
                kept &= leaves_alone(instruction) && (at > test || goes_on(instruction, start));
            })?;
            if !quiet {
                return Ok(false);
            }
        }
        self.keeps_self = kept;
        Ok(tested)
    }

    /// Whether the code after `unlink` goes by one path to a return, and neither calls nor names the
    /// chain of frames. A block that only goes on to the next address is followed by the next block.
    fn tail(&mut self, unlink: usize) -> Result<bool, CfgError> {
        let flow = self.flow;
        for block in &flow.blocks[unlink + 1..] {
            let mut last = None;
            if !self.quiet(block, |instruction| last = Some(instruction.flow))? {
                return Ok(false);
            }
            match edges(flow, block) {
                [] => return Ok(last == Some(FlowControl::Return)),
                [edge] if edge.kind == EDGE_NEXT => {}
                _ => return Ok(false),
            }
        }
        Ok(false)
    }

    /// Whether no instruction of `block` calls or names the chain of frames. Each one is shown to
    /// `see` until then.
    fn quiet(
        &mut self,
        block: &BasicBlock,
        mut see: impl FnMut(&Instruction),
    ) -> Result<bool, CfgError> {
        let kind = RedecodeKind::Semantic;
        let walk = self
            .budget
            .visit_block(self.image, self.flow, block, kind, |instruction| {
                see(instruction);
                if calls(instruction) || names_frames(instruction) {
                    Visit::Stop
                } else {
                    Visit::Continue
                }
            })?;
        Ok(!walk.stopped)
    }
}

fn edges<'f>(flow: &'f Flow, block: &BasicBlock) -> &'f [Edge] {
    let first = block.edge_first as usize;
    &flow.edges[first..first + usize::from(block.edge_count)]
}

/// Whether `next` starts where `block` ends.
fn follows(block: &BasicBlock, next: &BasicBlock) -> bool {
    block.start_rva + u32::from(block.len) == next.start_rva
}

fn calls(instruction: &Instruction) -> bool {
    use FlowControl::{Call, IndirectCall};
    matches!(instruction.flow, Call | IndirectCall)
}

/// Whether the instruction neither reads nor writes EAX and does not write EDX.
fn leaves_alone(instruction: &Instruction) -> bool {
    // These have the conditional accesses too.
    let (read, written) = (instruction.access.read_gpr, instruction.access.write_gpr);
    instruction.lists_its_changes()
        && !read.contains(Register::EAX)
        && !written.contains(Register::EAX)
        && !written.contains(Register::EDX)
}

/// Whether the instruction leads only to the next one, or back to `start`, where its block starts,
/// as in the loop that clears the locals. The edges of the flow would not say it, since a branch to
/// where another function starts has none, even inside this one.
fn goes_on(instruction: &Instruction, start: u64) -> bool {
    use FlowControl::{ConditionalBranch, Next, UnconditionalBranch};
    let next = instruction.address.0 + u64::from(instruction.len);
    let to = instruction.operands().first().map(|operand| operand.kind);
    match (instruction.flow, to) {
        (Next, _) => true,
        (ConditionalBranch | UnconditionalBranch, Some(OperandKind::NearBranch { target, .. })) => {
            [start, next].contains(&target.into())
        }
        _ => false,
    }
}

/// Whether the instruction reads or writes through `fs`, where the chain of frames starts.
fn names_frames(instruction: &Instruction) -> bool {
    instruction.operands().iter().any(|operand| {
        matches!(operand.kind, OperandKind::Memory(memory) if memory.segment == Register::FS)
    })
}

#[cfg(test)]
#[path = "constructor_tests.rs"]
mod tests;
