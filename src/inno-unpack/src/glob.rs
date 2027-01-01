//! The patterns of `--only`. A name is read from the metadata as it is matched and never kept, because the one of a file that
//! isn't in the installer can be as long as the metadata.

use std::ops::RangeInclusive;
use std::sync::OnceLock;

use crate::output::fold_char;

/// UTF-16LE text as UTF-32 with no difference of case, nor on Windows between the two separators. Half of a pair stays what
/// it is, because no pattern can ask for it.
///
/// It is only a position, because a search copies it for each character of the name.
#[derive(Clone, Copy)]
pub struct Folded<'a> {
    units: &'a [[u8; 2]],
    /// How much of the lower case of the first character was given. A few characters have more than one there.
    given: u8,
}

impl<'a> Folded<'a> {
    pub fn new(raw: &'a [u8]) -> Self {
        Folded {
            units: raw.as_chunks().0,
            given: 0,
        }
    }

    /// The next one when the first unit isn't ASCII.
    fn next_wide(&mut self, unit: u16) -> Option<u32> {
        let mut size = 1;
        let mut lower = *lower_of(unit)?;
        if lower == NOTHING {
            let units = self.units.iter().map(|&unit| u16::from_le_bytes(unit));
            let Ok(char) = char::decode_utf16(units.take(2)).next()? else {
                self.advance(1);
                return Some(unit.into());
            };
            (size, lower) = (2, lower_case(char));
        }
        let mut left = lower.iter().skip(self.given.into());
        let value = *left.next()?;
        if left.next().is_some_and(|char| *char != '\0') {
            self.given += 1;
        } else {
            self.advance(size);
        }
        Some(value.into())
    }

    fn advance(&mut self, size: usize) {
        self.given = 0;
        self.units = self.units.get(size..).unwrap_or_default();
    }
}

/// The lower case of a character, which has at most three, with zeros after it.
type Lower = [char; 3];

const NOTHING: Lower = ['\0'; 3];

fn lower_case(char: char) -> Lower {
    let mut lower = NOTHING;
    for (place, char) in lower.iter_mut().zip(fold_char(char)) {
        *place = char;
    }
    lower
}

/// The lower case of a character that is a single unit, or nothing for half of a pair. The standard library searches its
/// tables for each character, which in a long name costs more than all the rest, so what it says is kept.
fn lower_of(unit: u16) -> Option<&'static Lower> {
    static PAGES: [OnceLock<Box<[Lower; 256]>>; 256] = [const { OnceLock::new() }; 256];
    let [page, place] = unit.to_be_bytes();
    let first = u32::from(page) << 8;
    let lower = |place: usize| char::from_u32(first + place as u32).map_or(NOTHING, lower_case);
    let page = PAGES.get(usize::from(page))?;
    page.get_or_init(|| Box::new(std::array::from_fn(lower)))
        .get(usize::from(place))
}

impl Iterator for Folded<'_> {
    type Item = u32;

    #[inline]
    fn next(&mut self) -> Option<u32> {
        let (&unit, rest) = self.units.split_first()?;
        let [low @ ..0x80, 0] = unit else {
            return self.next_wide(u16::from_le_bytes(unit));
        };
        self.units = rest;
        Some(match low {
            b'/' if cfg!(windows) => b'\\'.into(),
            _ => low.to_ascii_lowercase().into(),
        })
    }
}

/// What matches one character.
enum Item {
    Any,
    One(u32),
    Set {
        negated: bool,
        ranges: Vec<RangeInclusive<u32>>,
    },
}

impl Item {
    #[inline]
    fn matches(&self, char: u32) -> bool {
        match self {
            Item::Any => true,
            Item::One(one) => *one == char,
            Item::Set { negated, ranges } => {
                ranges.iter().any(|range| range.contains(&char)) != *negated
            }
        }
    }

    /// The set at the start of a text, which comes after its opening bracket, and the text after the set. A closing bracket
    /// that comes first is part of the set. Without another one there is no set.
    fn set(text: &[u32]) -> Option<(Self, &[u32])> {
        const NOT: u32 = '!' as u32;
        const DASH: u32 = '-' as u32;
        const CLOSE: u32 = ']' as u32;
        let positive = text.strip_prefix(&[NOT]);
        let (negated, text) = (positive.is_some(), positive.unwrap_or(text));
        let end = 1 + text.iter().skip(1).position(|char| *char == CLOSE)?;
        let (mut set, rest) = text.split_at_checked(end)?;
        let mut ranges = Vec::new();
        while let Some((&first, after)) = set.split_first() {
            let (last, after) = match after {
                [DASH, last, after @ ..] => (*last, after),
                _ => (first, after),
            };
            ranges.push(first..=last);
            set = after;
        }
        Some((Item::Set { negated, ranges }, rest.get(1..)?))
    }
}

/// Goes past the characters that match the items, one for each.
#[inline]
fn skip<N: Iterator<Item = u32>>(items: &[Item], mut name: N) -> Option<N> {
    for item in items {
        if !item.matches(name.next()?) {
            return None;
        }
    }
    Some(name)
}

/// A shell pattern that matches whole names in any case, the way fnmatch does it in Python, where `*` also crosses separators.
pub struct Glob {
    /// What the name starts with.
    start: Vec<Item>,
    /// What comes after each star.
    parts: Vec<Vec<Item>>,
}

impl Glob {
    pub fn new(pattern: &str) -> Self {
        const STAR: u32 = '*' as u32;
        const QUESTION: u32 = '?' as u32;
        const OPEN: u32 = '[' as u32;
        let units: Vec<u8> = pattern.encode_utf16().flat_map(u16::to_le_bytes).collect();
        let text: Vec<u32> = Folded::new(&units).collect();
        let mut text = text.as_slice();
        let mut glob = Glob {
            start: Vec::new(),
            parts: Vec::new(),
        };
        while let Some((&char, rest)) = text.split_first() {
            text = rest;
            let item = match char {
                STAR => {
                    glob.parts.push(Vec::new());
                    continue;
                }
                QUESTION => Item::Any,
                OPEN => match Item::set(rest) {
                    Some((set, rest)) => {
                        text = rest;
                        set
                    }
                    None => Item::One(char),
                },
                _ => Item::One(char),
            };
            glob.parts.last_mut().unwrap_or(&mut glob.start).push(item);
        }
        glob
    }

    pub fn matches(&self, name: impl Iterator<Item = u32> + Clone) -> bool {
        let Some(mut name) = skip(&self.start, name) else {
            return false;
        };
        let Some((last, parts)) = self.parts.split_last() else {
            return name.next().is_none();
        };
        for part in parts {
            // The first place is enough, because what is left after it holds what is left after any other.
            let Some((first, others)) = part.split_first() else {
                continue;
            };
            name = loop {
                match name.next() {
                    Some(char) if !first.matches(char) => {}
                    Some(_) => {
                        if let Some(after) = skip(others, name.clone()) {
                            break after;
                        }
                    }
                    None => return false,
                }
            };
        }
        if last.is_empty() {
            return true;
        }
        // Each item takes one character, so the last ones can only match the end of the name.
        let mut ahead = name.clone();
        if last.iter().any(|_| ahead.next().is_none()) {
            return false;
        }
        while ahead.next().is_some() {
            name.next();
        }
        skip(last, name).is_some()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::output::utf16;
    use std::cell::Cell;

    fn raw(text: &str) -> Vec<u8> {
        text.encode_utf16().flat_map(u16::to_le_bytes).collect()
    }

    #[test]
    fn globs_follow_fnmatch() {
        for (pattern, name, expected) in [
            ("*.e32", "{app}\\setup.e32", true),
            ("*.e32", "setup.e321", false),
            ("a*b*c", "axxbyyc", true),
            ("a*b*c", "axxbyy", false),
            ("a*b*c", "abc", true),
            ("a*b*b", "ab", false),
            ("*ab*", "aab", true),
            ("*aab", "aaab", true),
            ("a*a", "a", false),
            ("a?*", "a", false),
            ("[!a]?", "bc", true),
            ("[!a]?", "ac", false),
            ("[a-c]x", "bx", true),
            ("[c-a]", "b", false),
            ("[!c-a]", "b", true),
            ("[]]", "]", true),
            ("[!]]", "]", false),
            ("[*]", "*", true),
            ("[*]", "a", false),
            ("[x", "[x", true),
            ("[a-]", "-", true),
            ("SETUP.*", "setup.EXE", true),
            ("*Σ", "ΚΟΣ", true),
            // The lower case of this letter is two characters.
            ("İ", "i\u{307}", true),
            ("??", "İ", true),
            ("i*", "İx", true),
            ("*\u{1f600}?", "\u{1f600}a", true),
            ("", "", true),
            ("", "a", false),
            ("**", "", true),
        ] {
            let found = Glob::new(pattern).matches(Folded::new(&raw(name)));
            assert_eq!(found, expected, "{pattern} {name}");
        }
        // Half of a pair is any character, but not the one that is shown in its place.
        for (pattern, expected) in [
            ("?", true),
            ("*", true),
            ("[!a]", true),
            ("\u{fffd}", false),
        ] {
            let half = 0xD800u16.to_le_bytes();
            let found = Glob::new(pattern).matches(Folded::new(&half));
            assert_eq!(found, expected, "{pattern}");
        }
        // A name is only read as far as the pattern needs.
        assert!(!Glob::new("a").matches(std::iter::repeat(u32::from('b'))));
        assert!(Glob::new("b*").matches(std::iter::repeat(u32::from('b'))));
    }

    #[test]
    fn every_character_is_folded() {
        // Each half of a pair comes alone, then before each other character.
        let units = (0..=u16::MAX).flat_map(|unit| [unit, 0xD83D, unit, 0xDE00]);
        let raw: Vec<u8> = units.flat_map(u16::to_le_bytes).collect();
        let expected = utf16(&raw).flat_map(|char| {
            let half = char.err().map(u32::from);
            let lower = char.into_iter().flat_map(fold_char).map(|char| {
                let is_separator = cfg!(windows) && char == '/';
                u32::from(if is_separator { '\\' } else { char })
            });
            lower.chain(half)
        });
        assert!(Folded::new(&raw).eq(expected));
    }

    #[test]
    fn a_name_is_read_a_fixed_number_of_times() {
        let reads = Cell::new(0);
        let count = |pattern: &str, size| {
            reads.set(0);
            let name =
                std::iter::repeat_n(u32::from('x'), size).inspect(|_| reads.update(|n| n + 1));
            assert!(!Glob::new(pattern).matches(name));
            reads.get()
        };
        for (pattern, most) in [("*y*z", 1), ("*xy", 2), ("*x*x*xz", 2), ("x*xxxy*", 4)] {
            for size in [1_000, 10_000] {
                let read = count(pattern, size);
                assert!(read <= most * size + 10, "{pattern} read {read} of {size}");
            }
        }
    }
}
