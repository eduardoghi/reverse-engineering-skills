//! What differs between the code of a file and the code of a process that has it loaded, such as hooks and patches.

use std::collections::BTreeMap;
use std::ops::Range;
use std::time::Duration;

use iced_x86::{Decoder, DecoderOptions, FlowControl, Instruction, Mnemonic, OpKind, Register};

use crate::Result;
use crate::image::{Image, Import, PAGE};
use crate::live::Live;
use crate::process::{Process, code_changes, module_at};

/// Changes that one comparison collects at most.
const MAX_CHANGES: usize = 1 << 16;
/// Limits of what the report shows of one function, of one change and of what can't be read.
const SHOWN: usize = 16;
/// A name only covers the addresses near it.
const NEAR: u64 = 0x1_0000;
/// Jumps that are followed through memory outside the modules, where a hook can have its first stop.
const HOPS: usize = 4;

/// Consecutive bytes of code that differ.
#[derive(Debug, Clone, PartialEq)]
pub struct CodeChange {
    pub at: u64,
    pub file: Vec<u8>,
    pub memory: Vec<u8>,
    pub jump: Option<Jump>,
}

/// Where the jump or call that a change left in the code leads.
#[derive(Debug, Clone, PartialEq)]
pub struct Jump {
    pub to: u64,
    /// `None` for memory outside the modules.
    module: Option<String>,
}

#[derive(Debug, Default)]
pub struct Compared {
    /// By address.
    pub changes: Vec<CodeChange>,
    /// Whether there are more than the limit.
    pub more: bool,
    /// Code that the process doesn't let be read, which wasn't compared.
    pub unread: Vec<Range<u64>>,
}

impl Compared {
    /// Whether all the code was compared.
    fn whole(&self) -> bool {
        !self.more && self.unread.is_empty()
    }
}

/// The slots of the imports, which the loader fills, so they don't count when they sit in a code section.
pub(crate) fn slots(imports: &[Import], x64: bool) -> Vec<Range<u64>> {
    let word = if x64 { 8 } else { 4 };
    imports.iter().map(|i| i.slot..i.slot + word).collect()
}

/// Compares ranges of code of the file, laid out at the base of the process, with what the process has there now. `time`
/// is the one to list the modules.
pub(crate) fn compare(
    live: &Live,
    image: &Range<u64>,
    bits: u32,
    code: &[(u64, &[u8])],
    slots: &[Range<u64>],
    limit: usize,
    time: Duration,
) -> Result<Compared> {
    // Each change can ask about a few places
    let work = || differences(&live.process, image, bits, code, slots, limit, time);
    live.process.keep_regions(work)
}

fn differences(
    process: &Process,
    image: &Range<u64>,
    bits: u32,
    code: &[(u64, &[u8])],
    slots: &[Range<u64>],
    limit: usize,
    time: Duration,
) -> Result<Compared> {
    let mut found = Compared::default();
    for (start, file) in code {
        let end = start + file.len() as u64;
        let mut next = *start;
        for part in process.readable(*start..end)? {
            let mut memory = vec![0; (part.end - part.start) as usize];
            if process.read(part.start, &mut memory).is_err() {
                // The process changed since it was asked, and the gap says so
                continue;
            }
            if next < part.start {
                found.unread.push(next..part.start);
            }
            next = part.end;
            let same = file.get((part.start - start) as usize..);
            for change in code_changes(part.start, same.unwrap_or_default(), &memory, slots) {
                if found.changes.len() == limit.min(MAX_CHANGES) {
                    found.more = true;
                    break;
                }
                let place = instruction(*start, file, change.at, image, bits);
                let from = place
                    .checked_sub(part.start)
                    .and_then(|n| memory.get(n as usize..));
                let jump = target(process, from.unwrap_or_default(), place, bits);
                found.changes.push(CodeChange {
                    at: change.at,
                    file: change.file.into(),
                    memory: change.memory.into(),
                    jump: jump.map(|to| Jump { to, module: None }),
                });
            }
        }
        if next < end {
            found.unread.push(next..end);
        }
    }
    // Asked last, so a process that ended meanwhile is an error and not a list of what can't be read
    let modules = process.modules(time)?;
    for jump in found.changes.iter_mut().filter_map(|c| c.jump.as_mut()) {
        let mut to = jump.to;
        for _ in 0..HOPS {
            if let Some(module) = module_at(&modules, to) {
                *jump = Jump {
                    to,
                    module: Some(format!("{}+{:#x}", module.label(), to - module.base)),
                };
                break;
            }
            match target(process, &code_at(process, to), to, bits) {
                Some(next) => to = next,
                None => break,
            }
        }
    }
    Ok(found)
}

/// Where the instruction with a changed byte starts. Only the operand of a jump or call may have changed, and then it
/// is a few bytes before. In the file, that instruction leads to the image.
fn instruction(start: u64, code: &[u8], at: u64, image: &Range<u64>, bits: u32) -> u64 {
    let leads = |back: &u64| {
        let from = (at - start).checked_sub(*back)? as usize;
        let raw = code.get(from..)?;
        let raw = raw.get(..16).unwrap_or(raw);
        let i = Decoder::with_ip(bits, raw, at - back, DecoderOptions::NONE).decode();
        let to = near(&i).or_else(|| pointer(&i))?;
        (i.len() as u64 > *back && image.contains(&to)).then_some(())
    };
    let back = (1..6).find(|back| leads(back).is_some());
    at - back.unwrap_or(0)
}

/// Destination of a jump or call with five bytes or more. A shorter one can only be a change of the function itself, or
/// a constant that looks like one.
fn near(i: &Instruction) -> Option<u64> {
    let kind = matches!(
        i.flow_control(),
        FlowControl::UnconditionalBranch | FlowControl::Call
    );
    let near = matches!(i.op0_kind(), OpKind::NearBranch32 | OpKind::NearBranch64);
    (kind && near && i.len() >= 5).then(|| i.near_branch_target())
}

/// Address of the pointer that a jump or call goes through, when no register takes part.
fn pointer(i: &Instruction) -> Option<u64> {
    let fixed = matches!(i.memory_base(), Register::None | Register::RIP)
        && i.memory_index() == Register::None
        && i.memory_segment() == Register::DS;
    (indirect(i) && i.op0_kind() == OpKind::Memory && fixed).then(|| i.memory_displacement64())
}

fn indirect(i: &Instruction) -> bool {
    matches!(
        i.flow_control(),
        FlowControl::IndirectBranch | FlowControl::IndirectCall
    )
}

/// Enough bytes of the process for two instructions, fewer at the end of the memory.
fn code_at(process: &Process, at: u64) -> Vec<u8> {
    let mut raw = vec![0; 32];
    if process.read(at, &mut raw).is_err() {
        raw.truncate((PAGE - at % PAGE).min(32) as usize);
        if process.read(at, &mut raw).is_err() {
            raw.clear();
        }
    }
    raw
}

/// Where code of the process leads at once, in the forms that hooks use.
fn target(process: &Process, code: &[u8], at: u64, bits: u32) -> Option<u64> {
    let mut code = Decoder::with_ip(bits, code, at, DecoderOptions::NONE);
    let first = code.decode();
    if let Some(to) = near(&first) {
        return Some(to);
    }
    if let Some(at) = pointer(&first) {
        let mut to = [0; 8];
        process.read(at, &mut to[..bits as usize / 8]).ok()?;
        return Some(u64::from_le_bytes(to));
    }
    let next = code.decode();
    let through_register = first.mnemonic() == Mnemonic::Mov
        && indirect(&next)
        && next.op0_kind() == OpKind::Register
        && next.op0_register().full_register() == first.op0_register().full_register();
    let through_stack =
        first.mnemonic() == Mnemonic::Push && next.flow_control() == FlowControl::Return;
    let value = if through_register {
        first.try_immediate(1)
    } else if through_stack {
        first.try_immediate(0)
    } else {
        return None;
    };
    let value = value.ok()?;
    Some(if bits == 64 {
        value
    } else {
        value & 0xFFFF_FFFF
    })
}

/// The nearest name at or before an address.
fn function(names: &BTreeMap<u64, String>, at: u64) -> Option<(u64, &str)> {
    let (start, name) = names.range(..=at).next_back()?;
    (at - start < NEAR).then_some((*start, name.as_str()))
}

impl Jump {
    /// The destination for people to read. Inside the image it gets the name of the function.
    pub(crate) fn place(&self, image: &Range<u64>, names: &BTreeMap<u64, String>) -> String {
        let to = self.to;
        match (&self.module, function(names, to)) {
            _ if !image.contains(&to) => self
                .module
                .clone()
                .unwrap_or_else(|| format!("{to:#x}, outside any module")),
            (_, Some((start, name))) => {
                format!("{to:#x} {name}+{:#x}, in the same image", to - start)
            }
            _ => format!("{to:#x}, in the same image"),
        }
    }
}

fn counted(count: usize, what: &str) -> String {
    format!("{count} {what}{}", if count == 1 { "" } else { "s" })
}

/// Bytes for people to read, cut when there are many.
fn shown(bytes: &[u8]) -> String {
    let text: String = bytes
        .iter()
        .take(SHOWN)
        .map(|b| format!("{b:02x}"))
        .collect();
    if bytes.len() > SHOWN {
        format!("{text}... ({} bytes)", bytes.len())
    } else {
        text
    }
}

/// Text of `pe-emu diff`, and whether all the code was compared. `only` keeps the functions whose name or address has
/// the text.
pub(crate) fn report(
    live: &Live,
    image: &Image,
    names: &BTreeMap<u64, String>,
    only: Option<&str>,
    limit: usize,
    time: Duration,
) -> Result<(String, bool)> {
    let range = image.base..image.base + image.memory.len() as u64;
    let bits = if image.x64 { 64 } else { 32 };
    let part = |r: &Range<u64>| {
        let part = (r.start - image.base) as usize..(r.end - image.base) as usize;
        (r.start, image.memory.get(part).unwrap_or_default())
    };
    let code: Vec<_> = image.code.iter().map(part).collect();
    let skip = slots(&image.imports, image.x64);
    let found = compare(live, &range, bits, &code, &skip, MAX_CHANGES, time)?;
    Ok((listed(&found, &range, names, only, limit), found.whole()))
}

fn listed(
    found: &Compared,
    image: &Range<u64>,
    names: &BTreeMap<u64, String>,
    only: Option<&str>,
    limit: usize,
) -> String {
    // Changes come by address, so those of a function are together
    let owner = |c: &CodeChange| function(names, c.at).map_or(c.at, |(start, _)| start);
    let all: Vec<_> = found
        .changes
        .chunk_by(|a, b| owner(a) == owner(b))
        .collect();
    // A change can have equal bytes between the ones that differ
    let pairs = found
        .changes
        .iter()
        .flat_map(|c| c.file.iter().zip(&c.memory));
    let bytes = pairs.filter(|(old, new)| old != new).count();
    let mut lines = vec![if all.is_empty() {
        "no code differs".into()
    } else {
        let verb = if bytes == 1 { "differs" } else { "differ" };
        let (bytes, functions) = (counted(bytes, "byte"), counted(all.len(), "function"));
        format!("{bytes} of code {verb} in {functions}")
    }];
    let only = only.map(str::to_lowercase);
    let mut left_out = 0;
    let mut shown_functions = 0;
    for changes in &all {
        let Some(first) = changes.first() else {
            continue;
        };
        let start = owner(first);
        let title = match names.get(&start) {
            Some(name) => format!("{start:#x} {name}"),
            None => format!("{start:#x}"),
        };
        let wanted = |text: &String| {
            title.to_lowercase().contains(text)
                || changes
                    .iter()
                    .any(|c| format!("{:#x}", c.at).contains(text))
        };
        if !only.as_ref().is_none_or(wanted) {
            continue;
        }
        if shown_functions == limit {
            left_out += 1;
            continue;
        }
        shown_functions += 1;
        lines.push(format!("  {title}"));
        for change in changes.iter().take(SHOWN) {
            let jump = change.jump.as_ref().map(|j| j.place(image, names));
            lines.push(format!(
                "    {:#x}  {} -> {}{}",
                change.at,
                shown(&change.file),
                shown(&change.memory),
                jump.map_or(String::new(), |place| format!("  to {place}"))
            ));
        }
        if changes.len() > SHOWN {
            let more = counted(changes.len() - SHOWN, "more change");
            lines.push(format!("    and {more}"));
        }
    }
    if left_out > 0 {
        lines.push(format!(
            "  and {}, raise --limit or choose with --only",
            counted(left_out, "more function")
        ));
    }
    if shown_functions == 0 && !all.is_empty() && limit > 0 {
        lines.push("  none of them has the text of --only".into());
    }
    if found.more {
        lines.push(format!(
            "  and more, only the first {MAX_CHANGES} changes were compared"
        ));
    }
    lines.extend(unread(&found.unread));
    lines.join("\n") + "\n"
}

fn unread(ranges: &[Range<u64>]) -> Vec<String> {
    let line = |r: &Range<u64>| {
        let size = r.end - r.start;
        format!(
            "  not compared, the process doesn't let {size:#x} bytes at {:#x} be read",
            r.start
        )
    };
    let mut lines: Vec<_> = ranges.iter().take(SHOWN).map(line).collect();
    if ranges.len() > SHOWN {
        let more = counted(ranges.len() - SHOWN, "more range");
        lines.push(format!("  and {more}"));
    }
    lines
}

#[cfg(test)]
mod tests {
    use super::*;

    const IMAGE: Range<u64> = 0x40_0000..0x50_0000;

    fn first(code: &[u8], bits: u32) -> Instruction {
        Decoder::with_ip(bits, code, 0x40_1000, DecoderOptions::NONE).decode()
    }

    #[test]
    fn a_pointer_of_a_jump_has_no_register() {
        for (code, bits, at) in [
            (&[0xFF, 0x25, 0, 0x20, 0x40, 0][..], 32, Some(0x40_2000)),
            (&[0xFF, 0x15, 0, 0x20, 0x40, 0], 32, Some(0x40_2000)),
            (&[0xFF, 0x25, 0, 0x10, 0, 0], 64, Some(0x40_2006)),
            // jmp [eax], jmp [eax*4 + n], jmp fs:[n] and mov eax, [n]
            (&[0xFF, 0x20], 32, None),
            (&[0xFF, 0x24, 0x85, 0, 0x20, 0x40, 0], 32, None),
            (&[0x64, 0xFF, 0x25, 0, 0x20, 0x40, 0], 32, None),
            (&[0xA1, 0, 0x20, 0x40, 0], 32, None),
        ] {
            assert_eq!(pointer(&first(code, bits)), at, "{code:x?}");
        }
    }

    #[test]
    fn an_operand_that_changed_belongs_to_the_instruction_before() {
        // nop, call 0x401040, nop, call [0x402000], call far away
        let mut code = vec![0x90, 0xE8, 0x3A, 0, 0, 0, 0x90];
        code.extend([0xFF, 0x15, 0, 0x20, 0x40, 0]);
        code.extend([0xE8, 0, 0, 0, 0x40]);
        let start = |at: u64| instruction(0x40_1000, &code, 0x40_1000 + at, &IMAGE, 32) - 0x40_1000;
        for (at, from) in [
            (1, 1),
            (2, 1),
            (3, 1),
            (5, 1),
            (6, 6),
            (7, 7),
            (9, 7),
            (12, 7),
            (15, 15),
        ] {
            assert_eq!(start(at), from, "{at}");
        }
        assert_eq!(start(0), 0);
    }

    #[test]
    fn a_place_is_told_by_its_name() {
        let names = BTreeMap::from([(0x40_1000, "main".to_string())]);
        let place = |to, module: Option<&str>| {
            let module = module.map(String::from);
            Jump { to, module }.place(&IMAGE, &names)
        };
        assert_eq!(
            place(0x40_1010, Some("a.exe+0x1010")),
            "0x401010 main+0x10, in the same image"
        );
        assert_eq!(place(0x42_0000, None), "0x420000, in the same image");
        assert_eq!(place(0x50_0000, Some("b.dll+0x10")), "b.dll+0x10");
        assert_eq!(place(0x3F_0000, None), "0x3f0000, outside any module");
    }

    #[test]
    fn a_comparison_that_stopped_says_so() {
        let change = CodeChange {
            at: 0x40_1000,
            file: vec![1],
            memory: vec![2],
            jump: None,
        };
        let mut found = Compared {
            changes: vec![change],
            ..Compared::default()
        };
        let text = |found: &Compared| listed(found, &IMAGE, &BTreeMap::new(), None, 100);
        let all = "1 byte of code differs in 1 function\n  0x401000\n    0x401000  01 -> 02\n";
        assert_eq!(text(&found), all);
        assert!(found.whole());
        found.more = true;
        assert!(!found.whole());
        let more = "  and more, only the first 65536 changes were compared\n";
        assert_eq!(text(&found), format!("{all}{more}"));
    }

    #[test]
    fn only_the_bytes_that_differ_are_counted() {
        // The change of an operand, with two bytes that stay as they are in the middle
        let change = |at| CodeChange {
            at,
            file: vec![1, 5, 5, 1],
            memory: vec![2, 5, 5, 2],
            jump: None,
        };
        let title = |changes: &[u64]| {
            let found = Compared {
                changes: changes.iter().map(|at| change(*at)).collect(),
                ..Compared::default()
            };
            let text = listed(&found, &IMAGE, &BTreeMap::new(), None, 1);
            text.lines().map(String::from).collect::<Vec<_>>()
        };
        let one = title(&[0x40_1000]);
        assert_eq!(one[0], "2 bytes of code differ in 1 function");
        assert_eq!(one[2], "    0x401000  01050501 -> 02050502");
        let more = "raise --limit or choose with --only";
        let two = title(&[0x40_1000, 0x40_2000]);
        assert_eq!(two[0], "4 bytes of code differ in 2 functions");
        assert_eq!(two[3], format!("  and 1 more function, {more}"));
        let three = title(&[0x40_1000, 0x40_2000, 0x40_3000]);
        assert_eq!(three[3], format!("  and 2 more functions, {more}"));
    }

    #[test]
    fn long_lists_are_cut() {
        assert_eq!(shown(&[0xAB; 16]), "ab".repeat(16));
        assert_eq!(
            shown(&[1; 17]),
            format!("{}... (17 bytes)", "01".repeat(16))
        );
        let ranges: Vec<_> = (0..18).map(|i| i * 0x2000..i * 0x2000 + 0x1000).collect();
        let lines = unread(&ranges);
        assert_eq!(
            (lines.len(), lines[16].as_str()),
            (17, "  and 2 more ranges")
        );
        assert_eq!(unread(&ranges[..17])[16], "  and 1 more range");
        assert_eq!(unread(&ranges[..16]).len(), 16);
    }

    #[cfg(any(all(windows, target_pointer_width = "64"), target_os = "linux"))]
    #[test]
    fn the_forms_of_a_hook_give_their_destination() {
        let program = std::env::current_exe().expect("a path");
        let own = Process::open(std::process::id(), &program.to_string_lossy()).expect("it opens");
        let at = 0x40_1000;
        for (code, bits, to) in [
            (&[0xE9, 0xFB, 0x0F, 0, 0][..], 32, Some(0x40_2000)),
            (&[0xE8, 0xFB, 0x0F, 0, 0], 64, Some(0x40_2000)),
            // push n and ret, mov eax, n and jmp eax, mov rax, n and call rax
            (&[0x68, 0, 0x20, 0, 0x90, 0xC3], 32, Some(0x9000_2000)),
            (&[0xB8, 0, 0x20, 0, 0x90, 0xFF, 0xE0], 32, Some(0x9000_2000)),
            (
                &[0x48, 0xB8, 1, 2, 3, 4, 5, 6, 0, 0, 0xFF, 0xD0],
                64,
                Some(0x0605_0403_0201),
            ),
            // push -16, which takes the upper half in 32 bits
            (&[0x6A, 0xF0, 0xC3], 32, Some(0xFFFF_FFF0)),
            // Another register, no jump after it, and jumps that are too short
            (&[0xB8, 0, 0x20, 0, 0x90, 0xFF, 0xE1], 32, None),
            (&[0xB8, 0, 0x20, 0, 0x90, 0xC3], 32, None),
            (&[0x68, 0, 0x20, 0, 0x90, 0x90], 32, None),
            (&[0xEB, 0x10], 32, None),
            (&[0x74, 0x10], 32, None),
            (&[], 32, None),
        ] {
            assert_eq!(target(&own, code, at, bits), to, "{code:x?}");
        }
        // Through a pointer, which is read in the process
        let slot = Box::new(0x1122_3344_5566u64);
        let near = &raw const *slot as u64 - 0x100;
        let code = [0xFF, 0x25, 0xFA, 0, 0, 0];
        assert_eq!(target(&own, &code, near, 64), Some(*slot));
        assert_eq!(target(&own, &code, 0x10, 64), None);
    }
}
