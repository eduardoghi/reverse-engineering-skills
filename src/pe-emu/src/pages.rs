//! What the emulator translates, one page at a time.
//!
//! Unicorn translates up to 512 instructions in a row as one block. Its temporary values go to a table of 512 places
//! without any check, and some instructions keep one or more of them until the block ends, so about 230 instructions
//! of the x87 in a row end this process before the first one runs. A block also ends when it gets to 4000 operations.
//! A hook in front of an instruction adds ten to it, which is enough for nearly any code, and makes it slower. So only
//! the pages with a row that long have hooks. Where that isn't enough, the run ends now and then and goes on from there.
//!
//! Nothing in a page is translated before it goes through here, and a page that can run takes no writes. The first one
//! brings it here again, and then it has to be looked at before it runs.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashSet};
use std::ops::Range;

use iced_x86::{Decoder, DecoderOptions, FlowControl, Mnemonic, OpKind, Register};
use unicorn_engine::{MemType, Prot, TlbEntry, Unicorn};

use crate::image::PAGE;
use crate::run::{Run, Trouble, on_hooked};

const SIZE: usize = PAGE as usize;
/// The longest instruction.
const LONGEST: usize = 15;
/// Values that a row of instructions can keep in one page without hooks. A block reaches two pages at most, and 461
/// of these values fit in one.
const MAX_KEPT: u32 = 200;
/// The same for a whole block with hooks, which ends by its operations.
const MAX_KEPT_IN_HOOKS: u32 = 450;
const MAX_OPERATIONS: u32 = 4000;
/// Where those are too many, the run ends once in each piece of this size. No instruction keeps more values than it has
/// bytes. Two pieces in a row fit, because a run goes through the end that it starts from.
const PIECE: usize = 128;
/// Places where the run can end. More than these would make every start of it slow.
const MAX_ENDS: usize = 1 << 14;
const LOCK: u8 = 0xF0;

#[derive(Clone, Copy)]
enum Page {
    /// The emulator can translate it as it is, with hooks when it has a long row.
    Checked { long: bool },
    /// The program wrote to it after that.
    Written,
}

/// Why the run ends in front of an instruction.
#[derive(Clone, Copy, PartialEq)]
enum End {
    /// Its translation would end this process.
    Deadly,
    /// The row that it is in is too long, and goes on from there.
    Cut,
}

#[derive(Default)]
pub(crate) struct Pages {
    /// The ones that have code, or had it.
    known: RefCell<BTreeMap<u64, Page>>,
    hooked: RefCell<HashSet<u64>>,
    ends: RefCell<BTreeMap<u64, End>>,
    /// Whether the emulator can still have a page that has to come here.
    stale: Cell<bool>,
}

impl Pages {
    /// The pages of a range whose code may be translated.
    pub(crate) fn with_code(&self, range: &Range<u64>) -> Vec<u64> {
        let known = self.known.borrow();
        let pages = known.range(range.start & !(PAGE - 1)..range.end);
        pages.map(|(page, _)| *page).collect()
    }

    /// Makes the pages of a range new again, after what was translated from them is gone.
    pub(crate) fn forget(&self, range: &Range<u64>) {
        for page in self.with_code(range) {
            self.known.borrow_mut().remove(&page);
            let here = page..page + PAGE;
            self.ends.borrow_mut().retain(|at, _| !here.contains(at));
        }
        self.stale.set(true);
    }

    /// Tells that nothing is translated any more and that the hooks are gone. What the pages have is still the same.
    pub(crate) fn start_again(&self) {
        self.hooked.take();
        self.stale.set(true);
    }

    /// Makes the emulator ask for its pages again in the next run.
    pub(crate) fn ask_again(&self) {
        self.stale.set(true);
    }

    /// Whether the emulator has to ask for its pages again. The answer is only good once.
    pub(crate) fn take_stale(&self) -> bool {
        self.stale.take()
    }

    /// Where a run from some address has to end. A row that goes on from there gets to the next piece.
    pub(crate) fn ends(&self, from: u64) -> Vec<u64> {
        let ends = self.ends.borrow();
        let ends = ends.iter().map(|(at, end)| (*at, *end));
        let stays =
            |(at, end): (u64, End)| end == End::Deadly || at.wrapping_sub(from) >= LONGEST as u64;
        ends.filter(|end| stays(*end)).map(|(at, _)| at).collect()
    }

    /// Why a run ended at an address, when it is one of those.
    pub(crate) fn why(&self, at: u64) -> Option<Trouble> {
        Some(match self.ends.borrow().get(&at)? {
            End::Deadly => Trouble::Invalid(at),
            End::Cut => Trouble::Cut(at),
        })
    }
}

/// Tells the emulator what it can do with a page. An address is the same on both sides.
pub(crate) fn on_page(uc: &mut Unicorn<Run>, page: u64, kind: MemType) -> Option<TlbEntry> {
    let run = uc.get_data();
    let pages = &run.pages;
    run.uses_stack(page..page + PAGE);
    let known = pages.known.borrow().get(&page).copied();
    let perms = match (kind, known) {
        // The emulator also asks for this to forget the code of some memory
        (MemType::FETCH, _) if !run.running.get() => {
            pages.stale.set(true);
            Prot::READ | Prot::EXEC
        }
        (MemType::FETCH, Some(Page::Checked { long })) => {
            if long && hook_around(uc, page)? {
                uc.get_data().halt(Trouble::Again);
                return None;
            }
            Prot::READ | Prot::EXEC
        }
        (MemType::FETCH, _) => look(uc, page)?,
        // The code of the page can need hooks that aren't there any more, so it still has to ask before it runs, and
        // before the program changes it
        (MemType::READ, Some(Page::Checked { .. })) => Prot::READ,
        (MemType::WRITE, Some(_)) => {
            // Each write still drops the code that it touches, because every access has a hook
            pages.known.borrow_mut().insert(page, Page::Written);
            Prot::READ | Prot::WRITE
        }
        _ => Prot::READ | Prot::WRITE,
    };
    Some(TlbEntry { paddr: page, perms })
}

/// Checks the code of a page before any of it is translated. `None` stops the run.
fn look(uc: &mut Unicorn<Run>, page: u64) -> Option<Prot> {
    // An instruction that ends here can start in the page before, and one that starts here can end in the next one
    let mut code = [0; LONGEST + SIZE + LONGEST];
    if uc.mem_read(page, &mut code[LONGEST..][..SIZE]).is_err() {
        // The memory isn't there, and the emulator says it better
        return Some(Prot::ALL);
    }
    let (start, end) = (page - LONGEST as u64, page + PAGE);
    // What isn't mapped stays zeroed
    let _ = uc.mem_read(start, &mut code[..LONGEST]);
    let _ = uc.mem_read(end, &mut code[LONGEST + SIZE..]);
    let bits = if uc.get_data().x64 { 64 } else { 32 };
    let deadly = deadly(&code, bits).into_iter().map(|at| start + at as u64);
    let code = &code[LONGEST..];
    let long = at_most(code) > MAX_KEPT
        && rows(&weights(code, bits))
            .into_iter()
            .any(|kept| kept > MAX_KEPT);
    let new_hooks = long && hook_around(uc, page)?;

    let run = uc.get_data();
    // This can take long, and the code that it is for can be short
    run.look_at_clock();
    let pages = &run.pages;
    let is_long = |page| {
        let known = pages.known.borrow().get(&page).copied();
        matches!(known, Some(Page::Checked { long: true }))
    };
    let mut ends = pages.ends.borrow().clone();
    ends.retain(|at, _| !(start..end).contains(at));
    if long || is_long(page - PAGE) || is_long(end) {
        for at in cuts(uc, page, bits) {
            ends.entry(at).or_insert(End::Cut);
        }
    }
    ends.extend(deadly.filter(|at| *at < end).map(|at| (at, End::Deadly)));
    if ends.len() > MAX_ENDS {
        run.halt(Trouble::Crowded);
        return None;
    }
    pages
        .known
        .borrow_mut()
        .insert(page, Page::Checked { long });
    let new_ends = ends != *pages.ends.borrow();
    pages.ends.replace(ends);
    if new_hooks || new_ends {
        // The block that got here may have started in the page before, without them
        run.halt(Trouble::Again);
        return None;
    }
    Some(Prot::READ | Prot::EXEC)
}

/// Puts a hook in every instruction of a page and of the ones around it, because a block can go on to the next page.
/// Returns whether any of them is new.
fn hook_around(uc: &mut Unicorn<Run>, page: u64) -> Option<bool> {
    let mut any = false;
    for near in [page - PAGE, page, page + PAGE] {
        if uc.get_data().pages.hooked.borrow_mut().insert(near) {
            let hook = uc.add_code_hook(near, near + (PAGE - 1), on_hooked).ok()?;
            uc.get_data().hooks.borrow_mut().push(hook);
            any = true;
        }
    }
    Some(any)
}

/// Up to `size` bytes, fewer when the memory ends before. Code that never ran can still be only in a process.
pub(crate) fn code_at(uc: &Unicorn<Run>, at: u64, size: usize) -> Vec<u8> {
    let mut raw = vec![0; size];
    if uc.mem_read(at, &mut raw).is_err() {
        let mut mapped = 0;
        while let left = size - mapped
            && left > 0
        {
            let at = at.wrapping_add(mapped as u64);
            let piece = left.min(SIZE - at as usize % SIZE);
            let raw = &mut raw[mapped..mapped + piece];
            let live = uc.get_data().live.as_ref();
            if uc.mem_read(at, raw).is_err() && !live.is_some_and(|live| live.read(at, raw)) {
                break;
            }
            mapped += piece;
        }
        raw.truncate(mapped);
    }
    raw
}

fn is_prefix(byte: u8, bits: u32) -> bool {
    match byte {
        0x26 | 0x2E | 0x36 | 0x3E | 0x64..=0x67 | LOCK | 0xF2 | 0xF3 => true,
        0x40..=0x4F => bits == 64,
        _ => false,
    }
}

/// Where instructions start that the emulator can't translate, a test of a bit with a `lock` and without memory. No
/// processor takes them.
fn deadly(code: &[u8], bits: u32) -> Vec<usize> {
    let mut places = Vec::new();
    for (at, _) in code.iter().enumerate().filter(|(_, b)| **b == LOCK) {
        let prefix = |b: &&u8| is_prefix(**b, bits);
        let opcode = at + code[at..].iter().take_while(prefix).count();
        if let [0x0F, 0xA3 | 0xAB | 0xB3 | 0xBB, 0xC0..=0xFF, ..] | [0x0F, 0xBA, 0xE0..=0xFF, ..] =
            code[opcode..]
        {
            // It is the same one from any prefix before
            let before = code[..at].iter().rev().take_while(prefix).count();
            places.extend(at - before..=at);
        }
    }
    places
}

/// A quick look at some bytes. No row of instructions in them keeps more values than this, wherever it starts.
fn at_most(code: &[u8]) -> u32 {
    code.windows(4).map(most).sum()
}

/// The values that an instruction can keep, by its bytes after the prefixes.
fn most(opcode: &[u8]) -> u32 {
    match opcode {
        [0x0F, 0x3A, 0x21, ..] | [0xC4 | 0xC5, _, _, 0x21, ..] | [0xC4, _, _, 0x3A, ..] => 4,
        [0xD8..=0xDF | 0xC4 | 0xC5, ..] | [0x0F, 0x78, ..] => 2,
        [0x0F, 0x38 | 0x3A | 0x70 | 0xC6, ..] | [0xCE | 0xD4 | 0xD5, ..] => 1,
        _ if loads_thread_segment(opcode) => 1,
        _ => 0,
    }
}

/// Whether an instruction loads `fs` or `gs`. The other segments end the block.
fn loads_thread_segment(opcode: &[u8]) -> bool {
    match opcode {
        [0x8E, operand, ..] => matches!(operand >> 3 & 7, 4 | 5),
        [0x0F, 0xA1 | 0xA9 | 0xB4 | 0xB5, ..] => true,
        _ => false,
    }
}

/// What an instruction adds to the block that it is in.
#[derive(Clone, Copy)]
struct Weight {
    /// Up to `LONGEST`.
    length: usize,
    /// Values that stay in the table, at most.
    kept: u32,
    /// Operations with a hook in front of it, at least.
    operations: u32,
}

/// The weight of the instruction at the start of some bytes, or nothing when the block ends there.
fn weight(raw: &[u8], bits: u32) -> Option<Weight> {
    let prefixes = raw.iter().take_while(|b| is_prefix(**b, bits)).count();
    let opcode = &raw[prefixes..];
    // It also runs instructions with a `lock` that they can't have
    let i = Decoder::new(bits, raw, DecoderOptions::NO_INVALID_CHECK).decode();
    if i.is_invalid() || matches!(opcode, [0x8F, ..] | [0x0F, 0x78, ..]) {
        if let [0xC4 | 0xC5, ..] = opcode {
            let same = without_vex(raw, prefixes)?;
            let mut weight = weight(&same, bits)?;
            weight.length += raw.len() - same.len();
            return (weight.length <= LONGEST).then_some(weight);
        }
        let operations = if opcode.starts_with(&[0x0F, 0x78]) {
            15
        } else {
            11
        };
        return Some(Weight {
            length: length_here(raw, prefixes, bits)?,
            kept: most(opcode),
            operations,
        });
    }
    let goes_on = matches!(
        i.flow_control(),
        FlowControl::Next | FlowControl::XbeginXabortXend
    );
    if !goes_on && i.mnemonic() != Mnemonic::Into {
        return None;
    }
    let uses = |kind: fn(Register) -> bool| (0..i.op_count()).any(|n| kind(i.op_register(n)));
    let byte = i.op_kinds().any(|kind| kind == OpKind::Immediate8);
    let (kept, operations) = match (i.mnemonic(), opcode) {
        // The address of the instruction, and the number of a register
        (Mnemonic::Fxch | Mnemonic::Ffree | Mnemonic::Fst, _) | (_, [0xDC, ..])
            if uses(Register::is_st) =>
        {
            (2, 17)
        }
        (_, [0xD8..=0xDF, ..]) if uses(Register::is_st) => (2, 18),
        (_, [0xD8..=0xDF, ..]) => (1, 15),
        (Mnemonic::Insertps | Mnemonic::Vinsertps, _) => {
            let zeroed = (i.immediate8() & 0xF).count_ones();
            (zeroed, 13 + 2 * zeroed)
        }
        (Mnemonic::Crc32 | Mnemonic::Aam | Mnemonic::Aad | Mnemonic::Into, _) => (1, 11),
        _ if loads_thread_segment(opcode) => (1, 11),
        _ if byte && uses(|r| r.is_vector_register() || r.is_mm()) => (1, 11),
        _ => (0, 11),
    };
    Some(Weight {
        length: i.len(),
        kept,
        operations,
    })
}

/// The instruction that the emulator runs for one with a VEX prefix that no processor takes, which is the same one
/// without it. Nothing when it doesn't take it either.
fn without_vex(raw: &[u8], prefixes: usize) -> Option<Vec<u8>> {
    let (map, last, rest) = match &raw[prefixes..] {
        [0xC5, last, rest @ ..] => (1, last, rest),
        [0xC4, map, last, rest @ ..] => (map & 0x1F, last, rest),
        _ => return None,
    };
    let map: &[u8] = match map {
        1 => &[0x0F],
        2 => &[0x0F, 0x38],
        3 => &[0x0F, 0x3A],
        _ => return None,
    };
    let prefix: &[u8] = match last & 3 {
        0 => &[],
        1 => &[0x66],
        2 => &[0xF3],
        _ => &[0xF2],
    };
    Some([&raw[..prefixes], prefix, map, rest].concat())
}

/// Bytes of an instruction that the emulator takes and processors don't, or take as another one. Nothing when it ends
/// the block.
fn length_here(raw: &[u8], prefixes: usize, bits: u32) -> Option<usize> {
    let has = |prefix| raw[..prefixes].contains(&prefix);
    let wide = bits == 64 && prefixes > 0 && raw[prefixes - 1] & 0xF8 == 0x48;
    // Bytes of the opcode, whether an operand comes after it with its whole address, and bytes of the number at the end
    let (opcode, whole, number) = match raw[prefixes..] {
        [0x8F, ..] => (1, true, 0),
        [0xC6, ..] => (1, true, 1),
        [0xC7, ..] if has(0x66) && !wide => (1, true, 2),
        [0xC7, ..] => (1, true, 4),
        [0x0F, 0x38, ..] => (3, true, 0),
        [0x0F, 0x3A, ..] => (3, true, 1),
        [0x0F, 0x50, ..] => (2, false, 0),
        [0x0F, 0xD6, ..] if !has(0x66) => (2, false, 0),
        [0x0F, 0x71..=0x73, ..] => (2, false, 1),
        [0x0F, 0x78, ..] => (2, false, 2),
        [0x0F, 0x70 | 0xC2 | 0xC4..=0xC6, ..] => (2, true, 1),
        [0x0F, ..] => (2, true, 0),
        _ => return None,
    };
    let operand = if whole {
        // A `mov` with the same one, after a prefix that changes its address or one that does nothing
        let mut same = vec![if has(0x67) { 0x67 } else { 0x3E }, 0x8B];
        same.extend(raw.get(prefixes + opcode..)?);
        let same = Decoder::new(bits, &same, DecoderOptions::NONE).decode();
        if same.is_invalid() {
            return None;
        }
        same.len() - 2
    } else {
        1
    };
    let length = prefixes + opcode + operand + number;
    (length <= LONGEST).then_some(length)
}

/// The weight of the instruction at each place.
fn weights(code: &[u8], bits: u32) -> Vec<Option<Weight>> {
    let places = code.windows(LONGEST).map(|raw| weight(raw, bits));
    places.collect()
}

/// The values that the instructions keep from each place to the end of its row.
fn rows(weights: &[Option<Weight>]) -> Vec<u32> {
    let mut rows = vec![0; weights.len() + LONGEST];
    for (at, weight) in weights.iter().enumerate().rev() {
        if let Some(weight) = weight {
            rows[at] = weight.kept + rows[at + weight.length];
        }
    }
    rows
}

/// Where the run has to end in a page and in the ones around it, because some block with hooks would keep too many
/// values. Each piece has as many places as the longest instruction has bytes, so a row gets to one of them wherever
/// it starts.
fn cuts(uc: &Unicorn<Run>, page: u64, bits: u32) -> Vec<u64> {
    let first = page - PAGE;
    let mut code = vec![0; 3 * SIZE + LONGEST];
    for (piece, at) in code.chunks_mut(SIZE).zip((first..).step_by(SIZE)) {
        let _ = uc.mem_read(at, piece);
    }
    let weights = weights(&code, bits);
    let rows = rows(&weights);
    let mut cut = [false; 3 * SIZE / PIECE];
    for start in (0..2 * SIZE).filter(|start| rows[*start] > MAX_KEPT_IN_HOOKS) {
        let (mut at, mut kept, mut operations) = (start, 0, 0);
        while operations < MAX_OPERATIONS
            && let Some(Some(weight)) = weights.get(at)
        {
            at += weight.length;
            kept += weight.kept;
            operations += weight.operations;
        }
        // The ones that end before the page were there when that one was looked at
        if kept > MAX_KEPT_IN_HOOKS && at > SIZE {
            let last = cut.len().min(at.div_ceil(PIECE));
            cut[start / PIECE + 1..last].fill(true);
        }
    }
    let pieces = (0..cut.len()).filter(|n| cut[*n]);
    let places = pieces.flat_map(|n| n * PIECE..n * PIECE + LONGEST);
    places.map(|at| first + at as u64).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::emu::take_turn;
    use crate::run::tests::hex;
    use unicorn_engine::{Arch, Mode, TranslationBlock};

    /// Each opcode of one to three bytes, with a few prefixes.
    fn opcodes(bits: u32) -> Vec<Vec<u8>> {
        let mut prefixes = vec!["", "66", "f3", "f0", "67"];
        if bits == 64 {
            prefixes.push("48");
        }
        let maps = [
            "", "0f", "0f38", "0f3a", "c5f8", "c5f9", "c4e178", "c4e27b", "c4e379",
        ];
        let mut all = Vec::new();
        for (prefix, map) in prefixes.iter().flat_map(|p| maps.map(|m| (*p, m))) {
            let alone = |byte: &u8| map.is_empty() && (is_prefix(*byte, bits) || *byte == 0x0F);
            let opcodes = (0..=255).filter(|byte| !alone(byte));
            all.extend(opcodes.map(|byte| [hex(prefix), hex(map), vec![byte]].concat()));
        }
        all
    }

    #[test]
    fn an_instruction_has_the_length_that_the_emulator_gives_it() {
        const CODE: u64 = 0x1_0000;
        take_turn();
        for (bits, mode) in [(32, Mode::MODE_32), (64, Mode::MODE_64)] {
            let mut uc = Unicorn::new(Arch::X86, mode).expect("the emulator starts");
            uc.mem_map(CODE, PAGE, Prot::ALL).expect("it is mapped");
            // The length that it has there, when it doesn't end the block. Many `nop` come after it, and then a jump
            let mut check = |form: &[u8]| {
                let mut raw = form.to_vec();
                raw.resize(24, 0x90);
                raw.extend([0xEB, 0xFE]);
                if deadly(&raw, bits).contains(&0) {
                    return None;
                }
                let mut block = TranslationBlock {
                    pc: 0,
                    icount: 0,
                    size: 0,
                };
                uc.mem_write(CODE, &raw).expect("it is written");
                uc.ctl_remove_cache(CODE, CODE + 1).expect("it goes away");
                uc.ctl_request_cache(CODE, Some(&mut block))
                    .expect("it is translated");
                if usize::from(block.size) != raw.len() {
                    return None;
                }
                let length = raw.len() - usize::from(block.icount);
                let here = weight(&raw[..LONGEST], bits).map(|w| w.length);
                assert_eq!(here, Some(length), "{bits} bits, {form:x?}");
                Some(length)
            };
            let mut longer = 0;
            for opcode in opcodes(bits) {
                if check(&[&opcode[..], &[0x90]].concat()) == Some(opcode.len()) {
                    // What comes after it is another instruction
                    continue;
                }
                let forms = [0x00, 0x05, 0x44, 0xC1, 0xD1, 0xF8, 0xFF];
                let forms = forms.map(|b| [&opcode[..], &[b]].concat());
                longer += forms.iter().filter_map(|form| check(form)).count();
            }
            assert!(longer > 10_000, "{longer}");
        }
    }

    #[test]
    fn any_instruction_fits_after_the_values_that_a_block_can_keep() {
        const CODE: u64 = 0x1_0000;
        const TIMES: usize = 12;
        take_turn();
        // insertps keeps a value for each field that it clears, four of them and then two
        let most = [
            &hex("660f3a21c00f").repeat(MAX_KEPT_IN_HOOKS as usize / 4)[..],
            &hex("660f3a21c003"),
        ];
        let most = most.concat();
        for (bits, mode) in [(32, Mode::MODE_32), (64, Mode::MODE_64)] {
            let mut uc = Unicorn::new(Arch::X86, mode).expect("the emulator starts");
            uc.mem_map(CODE, PAGE, Prot::ALL).expect("it is mapped");
            let kept = |code: &[u8]| rows(&weights(code, bits))[0];
            assert_eq!(
                kept(&[&most[..], &[0xC3; LONGEST]].concat()),
                MAX_KEPT_IN_HOOKS
            );
            let mut check = |form: &[u8]| {
                let mut raw = form.repeat(TIMES * LONGEST);
                raw.truncate((TIMES + 1) * LONGEST);
                // In ring 3, a move of a control register is a fault and ends the block. This is ring 0
                let prefixes = form.iter().take_while(|b| is_prefix(**b, bits)).count();
                let same = without_vex(form, prefixes).unwrap_or_else(|| form.to_vec());
                let is_of_the_system = same.windows(2).any(|b| matches!(b, [0x0F, 0x20..=0x23]));
                if is_of_the_system || kept(&raw) > 0 || !deadly(&raw, bits).is_empty() {
                    return 0;
                }
                let mut block = TranslationBlock {
                    pc: 0,
                    icount: 0,
                    size: 0,
                };
                raw.push(0xC3);
                uc.mem_write(CODE, &[&most[..], &raw].concat())
                    .expect("it is written");
                uc.ctl_remove_cache(CODE, CODE + 1).expect("it goes away");
                // If each one kept a value, this process would end here
                uc.ctl_request_cache(CODE, Some(&mut block))
                    .expect("it is translated");
                usize::from(usize::from(block.size) >= most.len() + TIMES * form.len())
            };
            let mut whole = 0;
            // Of the prefixes, only this one makes other instructions
            let others = |opcode: &Vec<u8>| opcode[0] == 0x66 || !is_prefix(opcode[0], bits);
            for opcode in opcodes(bits).into_iter().filter(others) {
                // Registers with each opcode that the second byte can have, and memory
                let operands = [0xC1, 0x00, 0xCA, 0xD3, 0xDC, 0xE5, 0xEE, 0xF7, 0xF8];
                let short = matches!(opcode[..], [_] | [0x0F, _]);
                for operand in &operands[..if short { operands.len() } else { 2 }] {
                    whole += check(&[&opcode[..], &[*operand]].concat());
                }
                whole += check(&[&opcode[..], &[0xC1, 0x03]].concat());
            }
            assert!(whole > 5_000, "{whole}");
        }
    }

    #[test]
    fn code_ends_where_the_memory_does() {
        const CODE: u64 = 0x1_0000;
        take_turn();
        let run = Run::new(false, 0, 0..0, 0..0, 0);
        let mut uc = Unicorn::new_with_data(Arch::X86, Mode::MODE_32, run).expect("it starts");
        uc.mem_map(CODE, 2 * PAGE, Prot::ALL).expect("it is mapped");
        let data: Vec<u8> = (0..2 * SIZE).map(|n| (n % 251 + 1) as u8).collect();
        uc.mem_write(CODE, &data).expect("it is written");
        for (from, size, seen) in [
            (0, 2 * SIZE, 2 * SIZE),
            (0, 3 * SIZE, 2 * SIZE),
            (SIZE - 3, 2 * SIZE, SIZE + 3),
            (2 * SIZE - 3, LONGEST, 3),
            (2 * SIZE - 3, 3, 3),
            (2 * SIZE, LONGEST, 0),
        ] {
            let expected = &data[from..from + seen];
            assert_eq!(code_at(&uc, CODE + from as u64, size), expected, "{from}");
        }
        assert!(code_at(&uc, CODE - 1, LONGEST).is_empty());
        assert!(code_at(&uc, u64::MAX, LONGEST).is_empty());
    }

    #[test]
    fn a_test_of_a_bit_with_a_lock_needs_memory() {
        for (code, bits, places) in [
            ("f00fa3c8", 32, &[0][..]),
            ("f00fabc0", 32, &[0]),
            ("f00fb3ff", 64, &[0]),
            ("f00fbbc8", 64, &[0]),
            ("f00fbae001", 32, &[0]),
            ("f00fbaff01", 32, &[0]),
            // From any of its prefixes, and after another instruction
            ("66f0f20fa3c8", 32, &[0, 1]),
            ("90f067f00fa3c8", 32, &[1, 1, 2, 3]),
            ("f0480fbae027", 64, &[0]),
            // There it is `lock dec eax` and then the other one
            ("f0480fbae027", 32, &[]),
            // In memory, another instruction, without the `lock` and at the end of the bytes
            ("f00fa30c24", 32, &[]),
            ("f00fba2c2401", 32, &[]),
            ("f00fbad801", 32, &[]),
            ("f00fa2c0", 32, &[]),
            ("0fa3c8", 32, &[]),
            ("f00fa3", 32, &[]),
            ("9090f0", 32, &[]),
        ] {
            assert_eq!(deadly(&hex(code), bits), places, "{code}");
        }
    }

    #[test]
    fn the_quick_look_never_says_less_than_the_exact_one() {
        // Everything that keeps values, and some that don't
        let codes = [
            "d9c9",
            "d8c0",
            "dcc1",
            "ddd1",
            "ddc1",
            "d930",
            "d9e8",
            "d9fe",
            "660f3a21c00f",
            "660f3a21c005",
            "c4e37921c00f",
            "0f70c01b",
            "0fc6c01b",
            "c5f8c6c11b",
            "660f3a0fc108",
            "f20f38f1c1",
            "660f3a63c10c",
            "660f78c10408",
            "f20f78c10408",
            "c5f870c190",
            "8ee0",
            "668eec",
            "0fa1",
            "0fa9",
            "0fb400",
            "0fb544243f",
            "90",
            "0fa2",
            "8bc1",
            "c6c800",
        ];
        for bits in [32, 64] {
            for (n, one) in codes.iter().enumerate() {
                for other in &codes[n..] {
                    let mut code = hex(&[*one, *other].concat()).repeat(SIZE);
                    code.truncate(SIZE + LONGEST - 1);
                    let exact = rows(&weights(&code, bits))[0];
                    assert!(at_most(&code) >= exact, "{one} {other}, {exact}");
                    let busy = |code: &str| !matches!(code, "90" | "0fa2" | "8bc1" | "c6c800");
                    assert_eq!(exact > 0, busy(one) || busy(other), "{one} {other}");
                }
            }
        }
    }
}
