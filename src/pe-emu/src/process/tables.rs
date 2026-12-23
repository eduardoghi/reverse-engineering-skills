//! Tables of Windows in the memory of a process, read through a function that fills a buffer from an address or answers
//! false. The process can write to all of them, so each list has a limit and an address only means something to `read`.

use std::collections::{BTreeMap, BTreeSet};

use super::{MAX_MODULES, base_name, printable};

pub type Reader<'a> = &'a mut dyn FnMut(u64, &mut [u8]) -> bool;

/// Longest name of a file in Windows, in bytes.
const MAX_NAME: usize = 2 * 255;

/// Where the fields are. The first ones are of the process block, then one of the data of the loader, and the last two of
/// a module in its list.
struct Offsets {
    word: usize,
    slots: u64,
    loader: u64,
    list: u64,
    base: usize,
    name: usize,
}

const X64: Offsets = Offsets {
    word: 8,
    slots: 0x80,
    loader: 0x18,
    list: 0x10,
    base: 0x30,
    name: 0x58,
};
const X86: Offsets = Offsets {
    word: 4,
    slots: 0x44,
    loader: 0x0C,
    list: 0x0C,
    base: 0x18,
    name: 0x2C,
};

/// A pointer in some bytes, with the size that the process has for it.
fn word(raw: &[u8], at: usize, size: usize) -> Option<u64> {
    let mut wide = [0; 8];
    wide.get_mut(..size)?
        .copy_from_slice(raw.get(at..at.checked_add(size)?)?);
    Some(u64::from_le_bytes(wide))
}

fn word_at(read: Reader, at: u64, size: usize) -> Option<u64> {
    let mut raw = [0; 8];
    let raw = raw.get_mut(..size)?;
    read(at, raw).then(|| word(raw, 0, size))?
}

/// The thread slots that the process has in use, one bit for each of the first 64.
pub fn thread_slots(read: Reader, block: u64, x64: bool) -> Option<u64> {
    let slots = if x64 { X64 } else { X86 }.slots;
    word_at(read, block.checked_add(slots)?, 8)
}

/// Names that the list of the loader gives to the modules at some addresses. It goes through the list once and stops
/// when it has them all, and what is past the limit has no name.
pub fn names(read: Reader, block: u64, x64: bool, wanted: &[u64]) -> BTreeMap<u64, String> {
    let mut found = BTreeMap::new();
    collect(read, block, x64, wanted, &mut found);
    found
}

fn collect(
    read: Reader,
    block: u64,
    x64: bool,
    wanted: &[u64],
    found: &mut BTreeMap<u64, String>,
) -> Option<()> {
    let Offsets {
        word: size,
        loader,
        list,
        base,
        name,
        ..
    } = if x64 { X64 } else { X86 };
    let mut wanted: BTreeSet<u64> = wanted.iter().copied().collect();
    let loader = word_at(read, block.checked_add(loader)?, size)?;
    let head = loader.checked_add(list)?;
    let mut at = word_at(read, head, size)?;
    // Up to the length of the name and the address of its text
    let mut entry = vec![0; name + 2 * size];
    for _ in 0..MAX_MODULES {
        if at == head || wanted.is_empty() || !read(at, &mut entry) {
            break;
        }
        let module = word(&entry, base, size)?;
        if wanted.remove(&module) {
            let length = word(&entry, name, 2)? as usize;
            let mut text = vec![0; length.min(MAX_NAME)];
            if length == text.len() && read(word(&entry, name + size, size)?, &mut text) {
                let (units, _) = text.as_chunks();
                let units: Vec<u16> = units.iter().map(|u| u16::from_le_bytes(*u)).collect();
                let text = String::from_utf16_lossy(&units);
                if !text.is_empty() {
                    found.insert(module, printable(base_name(&text)));
                }
            }
        }
        at = word(&entry, 0, size)?;
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const BLOCK: u64 = 0x1000;
    const LOADER: u64 = 0x2000;
    const FIRST: u64 = 0x1_0000;
    const STEP: u64 = 0x1000;

    /// A list where the module `index` is at `(index + 1) << 16` and is called after its order.
    fn list(count: u64, x64: bool) -> Vec<u8> {
        // Those of Windows, written again so that a wrong one above is noticed
        let (word, slots, loader, list, base, name) = if x64 {
            (8, 0x80, 0x18, 0x10, 0x30, 0x58)
        } else {
            (4, 0x44, 0x0C, 0x0C, 0x18, 0x2C)
        };
        let o = Offsets {
            word,
            slots,
            loader,
            list,
            base,
            name,
        };
        let mut memory = vec![0; (FIRST + (count + 1) * STEP) as usize];
        let mut put = |at: u64, value: u64, size: usize| {
            memory[at as usize..][..size].copy_from_slice(&value.to_le_bytes()[..size]);
        };
        let place = |index: u64| {
            if index == count {
                LOADER + o.list
            } else {
                FIRST + index * STEP
            }
        };
        put(BLOCK + o.loader, LOADER, o.word);
        put(LOADER + o.list, place(0), o.word);
        for index in 0..count {
            let (at, name) = (place(index), format!("m{index}.dll"));
            put(at, place(index + 1), o.word);
            put(at + o.base as u64, (index + 1) << 16, o.word);
            put(at + o.name as u64, 2 * name.len() as u64, 2);
            put(at + (o.name + o.word) as u64, at + 0x100, o.word);
            for (n, unit) in name.encode_utf16().enumerate() {
                put(at + 0x100 + 2 * n as u64, unit.into(), 2);
            }
        }
        memory
    }

    /// The names of some modules of a list, and how many reads it took.
    fn ask(memory: &[u8], x64: bool, wanted: &[u64]) -> (BTreeMap<u64, String>, usize) {
        let mut reads = 0;
        let mut read = |at: u64, into: &mut [u8]| {
            reads += 1;
            let from = usize::try_from(at).ok().and_then(|at| memory.get(at..));
            let from = from.and_then(|from| from.get(..into.len()));
            from.map(|from| into.copy_from_slice(from)).is_some()
        };
        (names(&mut read, BLOCK, x64, wanted), reads)
    }

    #[test]
    fn the_names_come_from_one_walk_over_the_list() {
        for x64 in [false, true] {
            // Two reads to find the list, and two for each module
            for count in [10, 1000] {
                let wanted: Vec<u64> = (1..=count).map(|index| index << 16).collect();
                let (found, reads) = ask(&list(count, x64), x64, &wanted);
                assert_eq!(found.len(), count as usize);
                assert_eq!(found[&0x3_0000], "m2.dll");
                assert_eq!(reads, 2 + 2 * count as usize);
            }
            let (found, reads) = ask(&list(1000, x64), x64, &[0x3_0000]);
            assert_eq!((found.len(), reads), (1, 2 + 3 + 1));
            let (found, reads) = ask(&list(10, x64), x64, &[0x3_0000, 7]);
            assert_eq!((found.len(), reads), (1, 2 + 10 + 1));
        }
    }

    #[test]
    fn the_thread_slots_are_in_the_block() {
        for (x64, at) in [(true, 0x80), (false, 0x44)] {
            let mut memory = vec![0xFF; 0x1100];
            memory[BLOCK as usize + at..][..8]
                .copy_from_slice(&0x0123_4567_89AB_CDEFu64.to_le_bytes());
            let mut read = |at: u64, into: &mut [u8]| {
                let from = memory.get(at as usize..at as usize + into.len());
                from.map(|from| into.copy_from_slice(from)).is_some()
            };
            assert_eq!(
                thread_slots(&mut read, BLOCK, x64),
                Some(0x0123_4567_89AB_CDEF)
            );
            assert_eq!(thread_slots(&mut read, 0x1100, x64), None);
            assert_eq!(thread_slots(&mut read, u64::MAX, x64), None);
        }
    }

    #[test]
    fn a_list_that_makes_no_sense_ends() {
        let mut memory = list(10, true);
        let mut put = |at: u64, value: u64| {
            memory[at as usize..][..8].copy_from_slice(&value.to_le_bytes());
        };
        // The third one leads to the first one, the second name is longer than any, and the first is nowhere
        put(FIRST + 2 * STEP, FIRST);
        put(FIRST + STEP + X64.name as u64, 0xFFFE);
        put(FIRST + X64.name as u64 + 8, u64::MAX);
        let (found, reads) = ask(&memory, true, &[0x1_0000, 0x2_0000, 0x3_0000, 0x4_0000]);
        assert_eq!(found, [(0x3_0000, "m2.dll".into())].into());
        assert_eq!(reads, 2 + MAX_MODULES + 2);
        let mut nowhere = list(1, true);
        nowhere[(LOADER + X64.list) as usize..][..8].copy_from_slice(&[0xFF; 8]);
        assert!(ask(&nowhere, true, &[0x1_0000]).0.is_empty());
        assert!(ask(&[], false, &[0x1_0000]).0.is_empty());
    }
}
