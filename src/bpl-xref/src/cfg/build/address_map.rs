//! A set of addresses of a flow, one bit per byte of the range it covers.

/// Addresses that one word holds. Clearing a word costs one unit of work.
const WORD_ADDRESSES: u32 = u64::BITS;

pub(super) struct AddressMap {
    first: u32,
    words: Vec<u64>,
}

impl AddressMap {
    /// Words of a map of the addresses `first..end`, which its caller charges
    /// as work, with their bytes as temporary memory, before the map is built.
    pub fn words(first: u32, end: u32) -> u64 {
        u64::from(end.saturating_sub(first).div_ceil(WORD_ADDRESSES))
    }

    pub fn bytes(words: u64) -> u64 {
        words * size_of::<u64>() as u64
    }

    /// An empty map of `words` words from `first` on.
    pub fn new(first: u32, words: u64) -> Self {
        Self {
            first,
            words: vec![0; words as usize],
        }
    }

    /// Adds `address`, unless the map does not cover it.
    pub fn insert(&mut self, address: u32) {
        self.insert_run(address, 1);
    }

    /// Adds the `len` addresses from `address` on, less than a word of them.
    /// The ones that the map does not cover are left out.
    pub fn insert_run(&mut self, address: u32, len: u32) {
        debug_assert!(len < WORD_ADDRESSES);
        let Some(offset) = address.checked_sub(self.first) else {
            return;
        };
        let word = (offset / WORD_ADDRESSES) as usize;
        let run = ((1u128 << len) - 1) << (offset % WORD_ADDRESSES);
        for (at, bits) in [(word, run as u64), (word + 1, (run >> 64) as u64)] {
            if let Some(word) = self.words.get_mut(at) {
                *word |= bits;
            }
        }
    }

    /// The last address of the set among the `within` ones before `address`,
    /// less than a word of them.
    pub fn last_before(&self, address: u32, within: u32) -> Option<u32> {
        debug_assert!(within < WORD_ADDRESSES);
        let offset = address.checked_sub(self.first)?;
        let word = (offset / WORD_ADDRESSES) as usize;
        let at = |word: Option<usize>| word.and_then(|it| self.words.get(it)).copied();
        // The word of `address` and the one before it, moved so that the
        // address before it is the top bit.
        let pair = u128::from(at(Some(word)).unwrap_or(0)) << WORD_ADDRESSES
            | u128::from(at(word.checked_sub(1)).unwrap_or(0));
        let before = pair << (WORD_ADDRESSES - offset % WORD_ADDRESSES);
        let distance = before.leading_zeros() + 1;
        (distance <= within).then(|| address - distance)
    }

    pub fn contains(&self, address: u32) -> bool {
        address.checked_sub(self.first).is_some_and(|offset| {
            self.words
                .get((offset / WORD_ADDRESSES) as usize)
                .is_some_and(|word| word >> (offset % WORD_ADDRESSES) & 1 != 0)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    #[test]
    fn a_map_holds_what_was_added_in_the_range_it_covers() {
        const FIRST: u32 = 0x1003;
        for end in [
            FIRST,
            FIRST + 1,
            FIRST + 63,
            FIRST + 64,
            FIRST + 65,
            FIRST + 200,
        ] {
            let words = AddressMap::words(FIRST, end);
            assert_eq!(words, u64::from((end - FIRST).div_ceil(64)));
            let covered = FIRST..FIRST + 64 * words as u32;
            assert!(end <= covered.end);
            for address in FIRST - 20..end + 80 {
                for len in [0, 1, 2, 14, 63] {
                    let mut map = AddressMap::new(FIRST, words);
                    map.insert_run(address, len);
                    // A run that starts below the range is left out whole.
                    let added: BTreeSet<u32> = (address..address + len)
                        .filter(|at| address >= FIRST && covered.contains(at))
                        .collect();
                    for at in FIRST - 100..end + 200 {
                        assert_eq!(
                            map.contains(at),
                            added.contains(&at),
                            "{address} {len} {at}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn the_last_address_before_another_is_found_within_the_distance() {
        const FIRST: u32 = 100;
        let mut map = AddressMap::new(FIRST, 3);
        let held = [100, 101, 163, 164, 180, 227, 228, 291];
        for address in held {
            map.insert(address);
        }
        for address in 0..400 {
            for within in [1, 2, 15, 63] {
                let expected = held.into_iter().rev().find(|&at| at < address);
                assert_eq!(
                    map.last_before(address, within),
                    expected.filter(|&at| address - at <= within),
                    "{address} {within}"
                );
            }
        }
    }

    #[test]
    fn additions_keep_the_ones_before_them() {
        let mut map = AddressMap::new(100, 2);
        for address in (100..228).step_by(3) {
            map.insert(address);
        }
        map.insert_run(160, 8);
        for address in 100..228 {
            let expected = (address - 100) % 3 == 0 || (160..168).contains(&address);
            assert_eq!(map.contains(address), expected, "{address}");
        }
        assert!(!map.contains(0));
        assert!(!map.contains(u32::MAX));
    }
}
