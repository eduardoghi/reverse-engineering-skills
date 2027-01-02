//! Byte mutations of a seed image, the same for the same seed, base and index.
//! Half of them aim at the fields that parsers follow.

/// SplitMix64.
pub struct Rng(u64);

impl Rng {
    pub fn new(base: u64, parts: &[u64]) -> Self {
        let state = parts.iter().fold(base, |hash, &part| {
            (hash ^ part).wrapping_mul(0x100_0000_01b3).rotate_left(17)
        });
        Self(state)
    }

    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A number below `limit`, 0 when there is none.
    pub fn below(&mut self, limit: u64) -> u64 {
        self.next().checked_rem(limit).unwrap_or(0)
    }
}

fn read(data: &[u8], at: usize, width: usize) -> u32 {
    let mut four = [0; 4];
    if let Some(bytes) = data.get(at..at + width) {
        four[..width].copy_from_slice(bytes);
    }
    u32::from_le_bytes(four)
}

/// A section as its header has it.
struct Section {
    rva: u32,
    size: u32,
    pointer: usize,
    code: bool,
}

/// Offsets and widths of the fields of a seed.
pub struct Fields {
    fields: Vec<(usize, usize)>,
    sections: Vec<Section>,
    base: u32,
}

impl Fields {
    /// The fields of the headers, every aligned dword of the sections, and in
    /// code also the addresses, the targets of the calls and what is after a
    /// form signature.
    pub fn of(data: &[u8]) -> Self {
        let nt = read(data, 0x3c, 4) as usize;
        let count = read(data, nt + 6, 2) as usize;
        let optional = nt + 24;
        let table = optional + read(data, nt + 20, 2) as usize;
        let mut fields = vec![(0x3c, 4), (nt + 6, 2), (nt + 20, 2)];
        fields.extend([28, 32, 36, 56, 60, 92].map(|at| (optional + at, 4)));
        fields.extend((0..32).map(|at| (optional + 96 + 4 * at, 4)));
        let mut sections = Vec::new();
        for index in 0..count.min(16) {
            let header = table + 40 * index;
            fields.extend([8, 12, 16, 20, 36].map(|at| (header + at, 4)));
            sections.push(Section {
                rva: read(data, header + 12, 4),
                size: read(data, header + 16, 4),
                pointer: read(data, header + 20, 4) as usize,
                code: read(data, header + 36, 4) & 0x2000_0000 != 0,
            });
        }
        let base = read(data, optional + 28, 4);
        for section in &sections {
            let end = data.len().min(section.pointer + section.size as usize);
            for at in section.pointer..end.saturating_sub(4) {
                let value = read(data, at, 4);
                let address = value.wrapping_sub(base) < 0x10_0000 && value >= base;
                if at % 4 == 0 && value != 0 {
                    fields.push((at, 4));
                }
                if section.code && address {
                    // The address and what a table has beside it.
                    fields.extend([(at, 4), (at + 4, 2), (at.saturating_sub(1), 1)]);
                } else if section.code && data[at] == 0xe8 {
                    fields.push((at + 1, 4));
                }
                if data[at..].starts_with(b"TPF0") {
                    fields.extend((4..200).map(|k| (at + k, 1)));
                }
            }
        }
        Self {
            fields,
            sections,
            base,
        }
    }

    /// A value that a parser may not expect in the field at `at`.
    fn value(&self, rng: &mut Rng, data: &[u8], at: usize, width: usize) -> u32 {
        let current = read(data, at, width);
        let section = &self.sections[rng.below(self.sections.len() as u64) as usize];
        let inside = section.rva + rng.below(u64::from(section.size) + 1) as u32;
        match rng.below(12) {
            0 => 0,
            1 => 1,
            2 => u32::MAX,
            3 => 0x7fff_ffff,
            4 => 0x8000_0000,
            5 => current.wrapping_add(1),
            6 => current.wrapping_sub(1),
            7 => inside,
            8 => self.base.wrapping_add(inside),
            // Another field, to make two structures one or a cycle.
            9 => {
                let (other, width) = self.fields[rng.below(self.fields.len() as u64) as usize];
                read(data, other, width)
            }
            10 => rng.below(0x40) as u32,
            _ => rng.next() as u32,
        }
    }

    /// The seed with each field of four bytes in turn at its largest value,
    /// with the offset of the field.
    pub fn extremes<'a>(&'a self, seed: &'a [u8]) -> impl Iterator<Item = (usize, Vec<u8>)> + 'a {
        let fields = self.fields.iter().filter(|field| field.1 == 4);
        fields.filter_map(move |&(at, _)| {
            let mut data = seed.to_vec();
            data.get_mut(at..at + 4)?.fill(0xff);
            (data != seed).then_some((at, data))
        })
    }

    /// The mutant `index` of `seed`.
    pub fn mutant(&self, seed: &[u8], base: u64, index: u64) -> Vec<u8> {
        let mut data = seed.to_vec();
        let mut rng = Rng::new(base, &[index]);
        let changes = match rng.below(8) {
            0..=4 => 1,
            5 | 6 => 2 + rng.below(4),
            _ => 8 + rng.below(32),
        };
        for _ in 0..changes {
            let (at, bytes) = if rng.below(2) == 0 {
                let (at, width) = self.fields[rng.below(self.fields.len() as u64) as usize];
                let value = self.value(&mut rng, seed, at, width);
                (at, value.to_le_bytes()[..width].to_vec())
            } else {
                let at = rng.below(seed.len() as u64) as usize;
                let bytes = match rng.below(4) {
                    0 => vec![seed[at] ^ (1 << rng.below(8))],
                    1 => vec![rng.next() as u8],
                    2 => vec![0; 1 + rng.below(32) as usize],
                    _ => vec![0xff; 1 + rng.below(8) as usize],
                };
                (at, bytes)
            };
            if let Some(target) = data.get_mut(at..at + bytes.len()) {
                target.copy_from_slice(&bytes);
            }
        }
        if rng.below(32) == 0 {
            data.truncate(rng.below(seed.len() as u64) as usize);
        }
        data
    }
}
