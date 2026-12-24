//! The transform that hides start.ax. Each byte is the difference from the last, hidden with two
//! keys.

use std::array;

use crate::bytes::u32_at;

pub const SCRIPT_ID: [u8; 4] = *b"HSP3";
/// The shortest header of a script.
pub const HEADER_SIZE: usize = 80;

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Key {
    xor: u8,
    subtract: u8,
    /// The runtime of HSP up to 3.2 subtracts before the xor, and later ones do it after.
    subtract_first: bool,
}

impl Key {
    /// The difference that a stored byte hides.
    pub fn undo(self, value: u8) -> u8 {
        if self.subtract_first {
            value.wrapping_sub(self.subtract) ^ self.xor
        } else {
            (value ^ self.xor).wrapping_sub(self.subtract)
        }
    }

    pub fn table(self) -> Table {
        array::from_fn(|value| self.undo(value as u8))
    }
}

/// The key that the runtime makes for a file from the one in its options, the low byte of the size
/// of all the files and the flag of the entry, as HSP up to 3.2 does and as later ones do.
///
/// The public source leaves this out. It was read in the code of official runtimes.
pub fn runtime_keys(key: u32, data_size: u8, flag: u32) -> [Key; 2] {
    let (xor_seed, seed) = if key == u32::MAX {
        (0xaa, 0x55)
    } else {
        let [a, b, c, d] = key.to_le_bytes().map(u32::from);
        let (xor_seed, seed) = ((a * c / 3) as u8, (b * d / 5) as u8);
        (xor_seed ^ data_size, seed ^ data_size ^ 0xaa)
    };
    let [a, b, c, d] = flag.to_le_bytes();
    [(0x55, 0xaa, true), (0x5a, 0xa5, false)].map(|(xor_step, step, subtract_first)| Key {
        xor: xor_seed.wrapping_add(a.wrapping_add(xor_step) ^ c),
        subtract: seed.wrapping_add(b.wrapping_add(step) ^ d),
        subtract_first,
    })
}

/// The difference that each stored byte hides.
pub type Table = [u8; 256];

/// Undoes the transform in bytes that come after the plain byte `last`, and returns the last one.
pub fn undo(data: &mut [u8], table: &Table, mut last: u8) -> u8 {
    for value in data {
        last = last.wrapping_add(table.get(usize::from(*value)).copied().unwrap_or_default());
        *value = last;
    }
    last
}

/// Keys for every way that a runtime can read a file. The others, which have the high bit of both
/// bytes flipped, read every byte like these. The Python version tries them in the same order.
pub fn every_key() -> impl Iterator<Item = Key> {
    let pairs = || (0..0x80).flat_map(|first| (0..=u8::MAX).map(move |second| (first, second)));
    let older = pairs().map(|(subtract, xor)| Key {
        xor,
        subtract,
        subtract_first: true,
    });
    older.chain(pairs().map(|(xor, subtract)| Key {
        xor,
        subtract,
        subtract_first: false,
    }))
}

/// The table of each key that turns these bytes into the ID of a script.
fn tables(stored: [u8; 4]) -> impl Iterator<Item = Table> {
    let ([first, ..], [id, ..]) = (stored, SCRIPT_ID);
    let keys = (0..=u8::MAX).flat_map(move |xor| {
        let after = (first ^ xor).wrapping_sub(id);
        let before = first.wrapping_sub(id ^ xor);
        [(after, false), (before, true)].map(|(subtract, subtract_first)| Key {
            xor,
            subtract,
            subtract_first,
        })
    });
    keys.filter(move |key| {
        let mut last = 0_u8;
        stored.iter().zip(SCRIPT_ID).all(|(value, id)| {
            last = last.wrapping_add(key.undo(*value));
            last == id
        })
    })
    .map(Key::table)
}

/// Whether these are the first bytes of a script, plain or scrambled.
pub fn starts_script(stored: &[u8]) -> bool {
    stored
        .first_chunk()
        .is_some_and(|stored| *stored == SCRIPT_ID || tables(*stored).next().is_some())
}

fn is_whole(header: &[u8; HEADER_SIZE], size: u64) -> bool {
    header.starts_with(&SCRIPT_ID) && u64::from(u32_at(header, 12)) == size
}

fn undone(mut header: [u8; HEADER_SIZE], table: &Table) -> [u8; HEADER_SIZE] {
    undo(&mut header, table, 0);
    header
}

/// Whether each key gives the runtime a script that declares `size` bytes from an entry that starts
/// with `stored`.
pub fn readers(stored: &[u8], size: u64, keys: [Key; 2]) -> [bool; 2] {
    let header = stored.first_chunk();
    keys.map(|key| header.is_some_and(|header| is_whole(&undone(*header, &key.table()), size)))
}

/// The same for an entry without a mark, which the runtime takes as it is.
pub fn is_script(stored: &[u8], size: u64) -> bool {
    stored
        .first_chunk()
        .is_some_and(|header| is_whole(header, size))
}

/// Whether the program reads as a script an .ax that decodes to one. It takes a file without the mark
/// as stored, and `keys` are missing when the runtime doesn't show its own. `makers` tells which of
/// the two it makes.
pub fn is_read_as_script(
    stored: &[u8],
    is_marked: bool,
    keys: Option<[Key; 2]>,
    makers: [bool; 2],
) -> bool {
    if !is_marked {
        return stored.starts_with(&SCRIPT_ID);
    }
    let reads = keys.map(|keys| readers(stored, stored.len() as u64, keys));
    reads.is_some_and(|reads| {
        reads
            .into_iter()
            .zip(makers)
            .any(|pair| pair == (true, true))
    })
}

/// Decodes a script in place, or says why it isn't one. The key is one of the runtime or, when none
/// of these decodes it, the one that the known start of the script gives.
///
/// The ID alone leaves a few candidates, so the size in the header has to match too.
pub fn decode(data: &mut [u8], keys: Option<[Key; 2]>) -> Result<(), &'static str> {
    let (Some(&header), Some(&start)) = (data.first_chunk::<HEADER_SIZE>(), data.first_chunk())
    else {
        return Err("the script is too short to hold a header");
    };
    if start == SCRIPT_ID {
        return Ok(());
    }
    let size = data.len() as u64;
    let fits = |table: &Table| is_whole(&undone(header, table), size);
    let of_runtime: Vec<_> = keys
        .into_iter()
        .flatten()
        .map(Key::table)
        .filter(fits)
        .collect();
    let tables: Vec<_> = if of_runtime.is_empty() {
        tables(start).filter(fits).collect()
    } else {
        of_runtime
    };
    let Some((table, others)) = tables.split_first() else {
        return Err("start.ax doesn't decode to an HSP3 script with this transform");
    };
    // Tables that differ in a byte of the script give two scripts.
    let differs = |other: &Table| {
        other != table && {
            let differs: [bool; 256] = array::from_fn(|at| table.get(at) != other.get(at));
            data.iter()
                .any(|value| differs.get(usize::from(*value)) == Some(&true))
        }
    };
    if others.iter().any(differs) {
        return Err(
            "start.ax decodes to more than one script, and this can't tell which of them the \
             runtime starts",
        );
    }
    undo(data, table, 0);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;

    /// A script of `size` bytes, where the ones after the size go up by `step`.
    fn script(size: u8, step: u8) -> Vec<u8> {
        let up = |at: u8| at.saturating_sub(15).wrapping_mul(step);
        let mut plain: Vec<_> = (0..size).map(up).collect();
        plain[..4].copy_from_slice(&SCRIPT_ID);
        plain[12..16].copy_from_slice(&u32::from(size).to_le_bytes());
        plain
    }

    fn hide(plain: &[u8], key: Key) -> Vec<u8> {
        let mut last = 0_u8;
        let hidden = plain.iter().map(|value| {
            let step = value.wrapping_sub(last);
            last = *value;
            (0..=255).find(|stored| key.undo(*stored) == step).unwrap()
        });
        hidden.collect()
    }

    #[test]
    fn every_kind_of_key_comes_back() {
        let plain = script(200, 8);
        for (xor, subtract) in (0..=255).flat_map(|xor| [(xor, 0), (xor, 77), (xor, 255)]) {
            for subtract_first in [false, true] {
                let key = Key {
                    xor,
                    subtract,
                    subtract_first,
                };
                let mut data = hide(&plain, key);
                assert!(starts_script(&data[..4]));
                assert_eq!(decode(&mut data, None), Ok(()));
                assert!(data == plain, "{xor} {subtract} {subtract_first}");
                data = hide(&plain[..199], key);
                assert!(
                    decode(&mut data, None)
                        .unwrap_err()
                        .contains("doesn't decode")
                );
            }
        }
        let error = decode(&mut script(200, 0)[..79], None).unwrap_err();
        assert!(error.contains("too short to hold a header"));
        assert!(!starts_script(b"HSP2") && !starts_script(b"HSP"));
    }

    #[test]
    fn a_script_that_two_keys_decode_needs_the_one_of_the_runtime() {
        let key = Key {
            xor: 7,
            subtract: 255,
            subtract_first: true,
        };
        let is_refused = |step| {
            let result = decode(&mut hide(&script(200, step), key), None);
            result.is_err_and(|error| error.contains("more than one script"))
        };
        // Both keys read a step of 8 alike, and not one of 7.
        assert!(is_refused(7));
        assert!(!is_refused(8));
        let plain = script(200, 7);
        let mut data = hide(&plain, key);
        let other = Key { xor: 0, ..key };
        assert_eq!(decode(&mut data, Some([other, key])), Ok(()));
        assert!(data == plain);
        data = hide(&plain, key);
        assert!(decode(&mut data, Some([other, other])).is_err());
    }

    #[test]
    fn the_runtime_decodes_only_what_is_marked() {
        let plain = script(200, 8);
        let key = |xor| Key {
            xor,
            subtract: 77,
            subtract_first: false,
        };
        let hidden = hide(&plain, key(7));
        assert!(is_script(&plain, 200) && !is_script(&hidden, 200));
        assert!(!is_script(&plain, 199) && !is_script(&plain[..79], 200));
        let keys = [key(8), key(7)];
        assert_eq!(readers(&hidden, 200, keys), [false, true]);
        assert_eq!(readers(&hidden, 200, [key(7), key(7)]), [true, true]);
        assert_eq!(readers(&hidden, 199, keys), [false, false]);
        assert_eq!(readers(&hidden[..79], 200, keys), [false, false]);
        assert_eq!(readers(&plain, 200, keys), [false, false]);
    }

    #[test]
    fn every_way_to_read_a_file_is_tried() {
        let tables: HashSet<_> = every_key().map(Key::table).collect();
        for (xor, subtract) in (0..=255).flat_map(|xor| [0, 1, 77, 255].map(|last| (xor, last))) {
            for subtract_first in [false, true] {
                let key = Key {
                    xor,
                    subtract,
                    subtract_first,
                };
                assert!(tables.contains(&key.table()));
            }
        }
    }

    #[test]
    fn keys_are_tried_in_the_order_of_the_other_version() {
        let keys: Vec<_> = every_key().collect();
        for (at, xor, subtract, subtract_first) in [
            (1, 1, 0, true),
            (256, 0, 1, true),
            (0x8001, 0, 1, false),
            (0x8100, 1, 0, false),
        ] {
            let key = &keys[at];
            assert_eq!(
                (key.xor, key.subtract, key.subtract_first),
                (xor, subtract, subtract_first)
            );
        }
    }

    #[test]
    fn the_key_of_the_runtime_is_made_as_its_code_does() {
        // The first is of a program that comes with HSP 3.1. A runtime without options has the key
        // of the last one.
        for (key, size, flag, at, expected) in [
            (0x67bd_8143, 2_351_791_u32, 0x7bf0_a806, 0, (125, 141)),
            (0xe97d_2555, 99186, 0x1f1a_0933, 1, (62, 21)),
            (u32::MAX, 99186, 1, 0, (0, 0xff)),
            (u32::MAX, 99186, 1, 1, (5, 0xfa)),
        ] {
            let key = runtime_keys(key, size as u8, flag)[at];
            assert_eq!((key.xor, key.subtract), expected);
            assert_eq!(key.subtract_first, at == 0);
        }
    }
}
