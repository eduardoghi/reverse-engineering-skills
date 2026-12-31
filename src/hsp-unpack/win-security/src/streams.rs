//! The named streams of a file, read from the bytes of the list of `FILE_STREAM_INFO` that Windows
//! gives. Each offset and size in it is checked here.

use crate::descriptor::u32_at;

/// Where the size and the name of a stream are in its entry.
const SIZE: usize = 8;
const NAME: usize = 24;

/// A stream beside the content of a file.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Stream {
    /// In UTF-16 and as `:name:$DATA`, which goes right after the path of the file.
    pub name: Vec<u16>,
    pub size: u64,
}

/// The streams with a name, in order, or `None` for bytes that aren't such a list.
pub(crate) fn parse(mut bytes: &[u8]) -> Option<Vec<Stream>> {
    let mut found = Vec::new();
    loop {
        let name = bytes.get(NAME..)?.get(..u32_at(bytes, 4)?)?;
        let (name, rest) = name.as_chunks();
        if !rest.is_empty() {
            return None;
        }
        let name: Vec<_> = name.iter().map(|unit| u16::from_le_bytes(*unit)).collect();
        // A file with nothing in it still has the stream of its content, whose name is empty.
        if !name.is_empty() && !name.starts_with(&[u16::from(b':'); 2]) {
            let size = u64::from_le_bytes(*bytes.get(SIZE..)?.first_chunk()?);
            found.push(Stream { name, size });
        }
        match u32_at(bytes, 0)? {
            0 => break,
            // It always goes forward, so this ends.
            next => bytes = bytes.get(next..)?,
        }
    }
    found.sort();
    Some(found)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn entry(next: u32, name: &str, size: u64) -> Vec<u8> {
        let name: Vec<_> = name.encode_utf16().flat_map(u16::to_le_bytes).collect();
        let mut bytes = [next, name.len() as u32].map(u32::to_le_bytes).concat();
        bytes.extend(size.to_le_bytes());
        // How much the disk holds of it.
        bytes.extend(4096_u64.to_le_bytes());
        bytes.extend(name);
        bytes.resize(bytes.len().next_multiple_of(8), 0);
        bytes
    }

    /// The content and two streams.
    fn sample() -> Vec<u8> {
        let content = entry(40, "::$DATA", 3);
        let zone = entry(72, ":Zone.Identifier:$DATA", 26);
        [content, zone, entry(0, ":note:$DATA", 1 << 40)].concat()
    }

    fn told(streams: &[Stream]) -> Vec<(String, u64)> {
        let told = |one: &Stream| (String::from_utf16_lossy(&one.name), one.size);
        streams.iter().map(told).collect()
    }

    #[test]
    fn the_streams_with_a_name_are_read_in_order() {
        let expected = [
            (":Zone.Identifier:$DATA".to_owned(), 26),
            (":note:$DATA".to_owned(), 1 << 40),
        ];
        assert_eq!(told(&parse(&sample()).unwrap()), expected);
        assert_eq!(parse(&entry(0, "::$DATA", 9)), Some(Vec::new()));
        assert_eq!(parse(&entry(0, "", 0)), Some(Vec::new()));
        // Two files with the same streams in another order have the same ones.
        let swapped = [
            entry(56, ":note:$DATA", 1 << 40),
            entry(0, ":Zone.Identifier:$DATA", 26),
        ];
        let mut swapped = swapped.concat();
        swapped[0] = 48;
        assert_eq!(told(&parse(&swapped).unwrap()), expected);
    }

    #[test]
    fn bytes_that_are_not_such_a_list_are_refused() {
        let whole = sample();
        // The last entry ends with its name, and what is after it is filling.
        for end in 0..whole.len() - 2 {
            assert_eq!(parse(&whole[..end]), None, "{end} bytes");
        }
        for (at, value) in [(0, 8), (0, 23), (0, 255), (4, 13), (7, 255), (3, 255)] {
            let mut bytes = whole.clone();
            bytes[at] = value;
            assert_eq!(parse(&bytes), None, "{value} at {at}");
        }
    }
}
