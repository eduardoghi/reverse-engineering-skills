//! The transform that hides start.ax. Each byte is the difference from the last, hidden with two
//! keys.

use std::array;

use crate::bytes::u32_at;

pub const SCRIPT_ID: [u8; 4] = *b"HSP3";
/// The shortest header of a script.
pub const HEADER_SIZE: usize = 80;

#[derive(Clone, Copy)]
struct Key {
    xor: u8,
    subtract: u8,
    /// The runtime of HSP up to 3.2 subtracts before the xor, and later ones do it after.
    subtract_first: bool,
}

impl Key {
    /// The difference that a stored byte hides.
    fn undo(self, value: u8) -> u8 {
        if self.subtract_first {
            value.wrapping_sub(self.subtract) ^ self.xor
        } else {
            (value ^ self.xor).wrapping_sub(self.subtract)
        }
    }
}

/// The difference that each stored byte hides.
type Table = [u8; 256];

fn undo(data: &mut [u8], table: &Table) {
    let mut last = 0_u8;
    for value in data {
        last = last.wrapping_add(table.get(usize::from(*value)).copied().unwrap_or_default());
        *value = last;
    }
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
    .map(|key| array::from_fn(|value| key.undo(value as u8)))
}

/// Whether these are the first bytes of a script, plain or scrambled.
pub fn starts_script(stored: &[u8]) -> bool {
    stored
        .first_chunk()
        .is_some_and(|stored| *stored == SCRIPT_ID || tables(*stored).next().is_some())
}

/// Recovers the key from the known start of the script and decodes it in place, or says why it
/// isn't a script.
///
/// The ID alone leaves a few candidates, so the size in the header has to match too.
pub fn decode(data: &mut [u8]) -> Result<(), &'static str> {
    let (Some(&header), Some(&start)) = (data.first_chunk::<HEADER_SIZE>(), data.first_chunk())
    else {
        return Err("the script is too short to hold a header");
    };
    if start == SCRIPT_ID {
        return Ok(());
    }
    let mut tables = tables(start).filter(|table| {
        let mut header = header;
        undo(&mut header, table);
        u32_at(&header, 12) as usize == data.len()
    });
    let Some(table) = tables.next() else {
        return Err("start.ax doesn't decode to an HSP3 script with this transform");
    };
    // Tables that differ in a byte of the script give two scripts.
    let differs = |other: &Table| {
        *other != table && {
            let differs: [bool; 256] = array::from_fn(|at| table.get(at) != other.get(at));
            data.iter()
                .any(|value| differs.get(usize::from(*value)) == Some(&true))
        }
    };
    if tables.any(|other| differs(&other)) {
        return Err(
            "start.ax decodes to more than one script, and this can't tell which of them the \
             runtime starts",
        );
    }
    undo(data, &table);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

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
                assert_eq!(decode(&mut data), Ok(()));
                assert!(data == plain, "{xor} {subtract} {subtract_first}");
                data = hide(&plain[..199], key);
                assert!(decode(&mut data).unwrap_err().contains("doesn't decode"));
            }
        }
        let error = decode(&mut script(200, 0)[..79]).unwrap_err();
        assert!(error.contains("too short to hold a header"));
        assert!(!starts_script(b"HSP2") && !starts_script(b"HSP"));
    }

    #[test]
    fn a_script_that_two_keys_decode_is_refused() {
        let key = Key {
            xor: 7,
            subtract: 255,
            subtract_first: true,
        };
        let is_refused = |step| {
            let result = decode(&mut hide(&script(200, step), key));
            result.is_err_and(|error| error.contains("more than one script"))
        };
        // Both keys read a step of 8 alike, and not one of 7.
        assert!(is_refused(7));
        assert!(!is_refused(8));
    }
}
