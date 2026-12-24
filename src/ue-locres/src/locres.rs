//! The .locres format. `parse` checks the whole file and keeps only where each string of the text table is, and
//! the entries are read again, one at a time, when they are printed.

const MAGIC: [u8; 16] = [
    0x0e, 0x14, 0x74, 0x75, 0x67, 0x4a, 0x03, 0xfc, 0x4a, 0x15, 0x90, 0x9d, 0xc3, 0x37, 0x7f, 0x1b,
];
const LATEST: u8 = 3;
/// Bytes of an entry with no key in version 1.
const SMALLEST: usize = 12;

/// Little endian reads that stop at the end of the data.
struct Reader<'a> {
    rest: &'a [u8],
    pos: usize,
    /// How many strings Unreal can't have written. Only counted when it starts as a number, since it looks at every
    /// byte of a string.
    odd: Option<u64>,
}

impl<'a> Reader<'a> {
    fn at(data: &'a [u8], pos: usize) -> Self {
        Reader {
            rest: data.get(pos..).unwrap_or_default(),
            pos,
            odd: None,
        }
    }

    fn take(&mut self, n: u64) -> Result<&'a [u8], String> {
        let split = usize::try_from(n)
            .ok()
            .and_then(|n| self.rest.split_at_checked(n));
        let Some((chunk, rest)) = split else {
            return Err(format!(
                "read of {n} bytes at {} runs past the end",
                self.pos
            ));
        };
        self.rest = rest;
        self.pos = self.pos.saturating_add(chunk.len());
        Ok(chunk)
    }

    fn array<const N: usize>(&mut self) -> Result<[u8; N], String> {
        let mut array = [0; N];
        array.copy_from_slice(self.take(N as u64)?);
        Ok(array)
    }

    fn u32(&mut self) -> Result<u32, String> {
        Ok(u32::from_le_bytes(self.array()?))
    }

    fn i32(&mut self) -> Result<i32, String> {
        Ok(i32::from_le_bytes(self.array()?))
    }

    /// A count that can't be larger than the bytes left, which stops garbage early.
    fn count(&mut self) -> Result<u32, String> {
        let at = self.pos;
        let n = self.u32()?;
        if u64::from(n) > self.rest.len() as u64 {
            return Err(format!(
                "count {n} at {at} is larger than the rest of the file"
            ));
        }
        Ok(n)
    }

    /// An FString, whose signed length counts the terminator and is negative for UTF-16.
    fn fstring(&mut self) -> Result<FStr<'a>, String> {
        let at = self.pos;
        let n = self.i32()?;
        let width = if n < 0 { 2 } else { 1 };
        let raw = self.take(u64::from(n.unsigned_abs()).saturating_mul(width as u64))?;
        // An empty string can also have a length of zero, with no terminator.
        let (body, end) = raw.split_at(raw.len().saturating_sub(width));
        if end.iter().any(|&b| b != 0) {
            return Err(format!("string at {at} has no terminator"));
        }
        let string = if n < 0 {
            FStr::Utf16(body)
        } else {
            FStr::Latin1(body)
        };
        if let Some(odd) = &mut self.odd
            && !string.is_sound()
        {
            *odd = odd.saturating_add(1);
        }
        Ok(string)
    }
}

/// An FString without its terminator, as the file stores it.
#[derive(Clone, Copy)]
pub enum FStr<'a> {
    Latin1(&'a [u8]),
    Utf16(&'a [u8]),
}

impl<'a> FStr<'a> {
    /// Whether Unreal can have written it. It keeps in 8 bits only what is ASCII.
    fn is_sound(self) -> bool {
        match self {
            FStr::Latin1(bytes) => bytes.is_ascii(),
            FStr::Utf16(bytes) => {
                let units = bytes.as_chunks::<2>().0.iter();
                // Few strings have a surrogate, and looking for one is much faster than decoding.
                !units.fold(false, |found, &[_, high]| found | (high & 0xf8 == 0xd8))
                    || self.chars().all(|c| c.is_ok())
            }
        }
    }

    /// The size in the file.
    pub fn len(self) -> usize {
        let (FStr::Latin1(bytes) | FStr::Utf16(bytes)) = self;
        bytes.len()
    }

    /// The characters, and the halves of surrogate pairs that stand alone.
    pub fn chars(self) -> impl Iterator<Item = Result<char, u16>> + use<'a> {
        let (narrow, wide): (&[u8], &[u8]) = match self {
            FStr::Latin1(bytes) => (bytes, &[]),
            FStr::Utf16(bytes) => (&[], bytes),
        };
        let units = wide.as_chunks::<2>().0.iter();
        let wide = char::decode_utf16(units.map(|&pair| u16::from_le_bytes(pair)));
        narrow
            .iter()
            .map(|&b| Ok(char::from(b)))
            .chain(wide.map(|c| c.map_err(|error| error.unpaired_surrogate())))
    }
}

pub enum Text<'a> {
    /// The legacy format stores the text in the entry.
    Inline(FStr<'a>),
    /// The other versions store an index in the text table, which may be past its end.
    Index(usize),
}

pub struct Entry<'a> {
    pub namespace: FStr<'a>,
    pub key: FStr<'a>,
    pub text: Text<'a>,
}

/// Reads the namespaces and their entries, and leaves `r` after the last one. Every entry takes at least twelve
/// bytes, so the work is bounded by the size of the data.
fn walk<'a, E: From<String>>(
    r: &mut Reader<'a>,
    version: u8,
    mut visit: impl FnMut(Entry<'a>) -> Result<(), E>,
) -> Result<(), E> {
    for _ in 0..r.count()? {
        if version >= 2 {
            r.u32()?; // namespace hash
        }
        let namespace = r.fstring()?;
        for _ in 0..r.count()? {
            if version >= 2 {
                r.u32()?; // key hash
            }
            let key = r.fstring()?;
            r.u32()?; // hash of the source string
            let text = if version >= 1 {
                // A negative index is past the end of any table.
                Text::Index(usize::try_from(r.i32()?).unwrap_or(usize::MAX))
            } else {
                Text::Inline(r.fstring()?)
            };
            visit(Entry {
                namespace,
                key,
                text,
            })?;
        }
    }
    Ok(())
}

pub struct Locres<'a> {
    data: &'a [u8],
    version: u8,
    entries_at: usize,
    /// Where each string of the text table is. 32 bits, as a file can have tens of millions of them.
    table: Vec<u32>,
    /// The reference count of each. Version 1 has none.
    references: Vec<i32>,
    /// The bytes between the entries and the text table.
    gap: &'a [u8],
    /// Whether the file says that it has more entries than the ones that were read.
    declares_more: bool,
    /// What doesn't add up in the file and doesn't keep it from being read.
    pub warnings: Vec<String>,
}

impl<'a> Locres<'a> {
    pub fn parse(data: &'a [u8]) -> Result<Self, String> {
        let magic = data.starts_with(&MAGIC);
        let mut r = Reader::at(data, if magic { MAGIC.len() } else { 0 });
        r.odd = Some(0);
        let mut version = 0;
        if magic {
            [version] = r.array()?;
            if version > LATEST {
                return Err(format!(
                    "locres version {version} is newer than this reader ({LATEST})"
                ));
            }
        }
        let offset = if version >= 1 {
            i64::from_le_bytes(r.array()?)
        } else {
            -1
        };
        let table_at = match usize::try_from(offset) {
            Ok(at) if at < data.len() => Some(at),
            _ if offset == -1 => None,
            _ => return Err(format!("string table offset {offset} is outside the file")),
        };
        let declared = if version >= 2 { Some(r.u32()?) } else { None };
        let entries_at = r.pos;
        let mut entries: u64 = 0;
        walk(&mut r, version, |_| {
            entries = entries.saturating_add(1);
            Ok::<_, String>(())
        })?;
        let mut warnings = Vec::new();
        // Unreal only uses the number to reserve memory.
        if let Some(declared) = declared
            && u64::from(declared) != entries
        {
            warnings.push(format!(
                "the file declares {declared} entries and has {entries}"
            ));
        }
        let mut table = Vec::new();
        let mut references = Vec::new();
        let mut gap: &[u8] = &[];
        if let Some(at) = table_at {
            let end = r.pos;
            // Unreal writes the text table right after the entries.
            if at < end {
                return Err(format!(
                    "string table offset {at} overlaps the entries, which end at {end}"
                ));
            }
            gap = data.get(end..at).unwrap_or_default();
            if !gap.is_empty() {
                let size = gap.len();
                warnings.push(format!(
                    "{size} bytes between the entries and the text table are ignored"
                ));
            }
            r = Reader {
                odd: r.odd,
                ..Reader::at(data, at)
            };
            for _ in 0..r.count()? {
                table.push(u32::try_from(r.pos).map_err(|error| error.to_string())?);
                r.fstring()?;
                if version >= 2 {
                    references.push(r.i32()?);
                }
            }
        }
        // Without a magic number nothing else says the file is a .locres, and a block of zeros reads as an
        // empty one.
        let trailing = r.rest.len();
        if trailing > 0 && !magic {
            return Err(format!(
                "{trailing} bytes are left after the entries of a file with no magic number"
            ));
        }
        if trailing > 0 {
            warnings.push(format!(
                "{trailing} bytes after the end of the data are ignored"
            ));
        }
        if let Some(odd @ 1..) = r.odd {
            warnings.push(format!(
                "{odd} strings are neither ASCII nor valid UTF-16, and print as Latin-1 or with escapes"
            ));
        }
        Ok(Locres {
            data,
            version,
            entries_at,
            table,
            references,
            gap,
            declares_more: declared.is_some_and(|declared| u64::from(declared) > entries),
            warnings,
        })
    }

    /// Calls `visit` with each entry, in the order of the file.
    pub fn for_each_entry<E: From<String>>(
        &self,
        visit: impl FnMut(Entry<'a>) -> Result<(), E>,
    ) -> Result<(), E> {
        walk(
            &mut Reader::at(self.data, self.entries_at),
            self.version,
            visit,
        )
    }

    /// The number of strings in the text table.
    pub fn table_len(&self) -> usize {
        self.table.len()
    }

    /// The string of the text table at `index`, if there is one.
    pub fn table_text(&self, index: usize) -> Option<FStr<'a>> {
        let at = usize::try_from(*self.table.get(index)?).ok()?;
        Reader::at(self.data, at).fstring().ok()
    }

    /// What the entries and the text table don't have of each other, from how many entries use each text.
    pub fn unmatched(&self, uses: &[u32]) -> Unmatched {
        let mut found = Unmatched::default();
        for (index, &uses) in uses.iter().enumerate() {
            let uses = i64::from(uses);
            let expected = self.references.get(index).copied().map_or(uses, i64::from);
            let kind = if uses < expected {
                &mut found.fewer
            } else if uses == 0 {
                &mut found.unused
            } else if uses > expected {
                &mut found.more
            } else {
                continue;
            };
            *kind = kind.saturating_add(1);
        }
        // In version 1 these bytes are the only sign of entries that share their texts with others.
        let uncounted = self.references.is_empty() && self.gap.len() >= SMALLEST;
        found.left_out = self.gap.iter().any(|&b| b != 0)
            && (found.fewer > 0 || found.unused > 0 || self.declares_more || uncounted);
        found
    }
}

/// How many texts of the table have a number of entries that doesn't match.
#[derive(Debug, Default, PartialEq)]
pub struct Unmatched {
    /// Texts with fewer entries than their reference count, so some are missing or point at another text.
    pub fewer: u64,
    /// Texts with more. Some tools write every count as 1.
    pub more: u64,
    /// Texts that no entry uses, as the file says or without a count.
    pub unused: u64,
    /// Whether the bytes before the text table look like entries that a damaged count left out.
    pub left_out: bool,
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A file of version 3, with 3 entries in 2 namespaces.
    const FILE: &[u8] =
        include_bytes!("../../../tests/fixtures/ue/locres/ue4.27/SomeDLC/en/SomeDLC.locres");
    const VERSION: usize = 16;
    const OFFSET: usize = 17;
    const NAMESPACES: usize = 29;

    /// `FILE` with `bytes` in place of the ones at `at`.
    fn patched(at: usize, bytes: &[u8]) -> Vec<u8> {
        let mut data = FILE.to_vec();
        data[at..][..bytes.len()].copy_from_slice(bytes);
        data
    }

    fn error(data: &[u8]) -> String {
        Locres::parse(data).err().unwrap_or_default()
    }

    #[test]
    fn every_truncation_is_refused() {
        // A namespace and a key, both empty, with the text "a".
        let legacy = b"\x01\0\0\0\0\0\0\0\x01\0\0\0\0\0\0\0\0\0\0\0\x02\0\0\0a\0";
        for data in [FILE, legacy] {
            assert_eq!(error(data), "");
            for end in 0..data.len() {
                assert_ne!(error(&data[..end]), "", "at {end}");
            }
        }
    }

    #[test]
    fn numbers_past_the_end_are_refused() {
        let count = error(&patched(NAMESPACES, &[0xff; 4]));
        assert_eq!(
            count,
            "count 4294967295 at 29 is larger than the rest of the file"
        );
        // The most negative length has no positive one in 32 bits, and its bytes don't fit in 32 bits either.
        let length = [&[1, 0, 0, 0][..], &i32::MIN.to_le_bytes()].concat();
        assert_eq!(
            error(&length),
            "read of 4294967296 bytes at 8 runs past the end"
        );
        let offset = error(&patched(OFFSET, &i64::MIN.to_le_bytes()));
        assert!(offset.ends_with("is outside the file"), "{offset}");
        let version = error(&patched(VERSION, &[4]));
        assert!(version.starts_with("locres version 4 is newer"));
    }
}
