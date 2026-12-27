//! Sizes of the records of each format, from the packed records in Shared.Struct.pas of the release that introduced its
//! ID. Releases that kept the format kept the ID, so 6.1.0 also covers 6.2, 6.7.0 covers up to 6.7.4 and 7.0.0.3 covers up
//! to 7.1.0. 6.4.0 only appeared in a prerelease.

/// A record as the compiler writes it, with the UTF-16 strings first, then the byte strings and the fixed part.
#[derive(Clone, Copy, Default)]
pub struct Shape {
    pub strings: usize,
    pub ansi: usize,
    pub fixed: usize,
}

pub const fn shape(strings: usize, ansi: usize, fixed: usize) -> Shape {
    Shape {
        strings,
        ansi,
        fixed,
    }
}

#[derive(Clone, Copy)]
pub struct Layout {
    /// Its numbers have one digit each, so versions compare as text.
    pub version: &'static str,
    pub header: Shape,
    /// Where the compression method is in the fixed part of the header.
    pub compress_offset: usize,
    pub language: Shape,
    pub component: Shape,
    pub task: Shape,
    pub file: Shape,
    pub icon: Shape,
    pub registry: Shape,
    pub run: Shape,
    pub location: usize,
}

const fn row(
    version: &'static str,
    header: (usize, usize),
    compress_offset: usize,
    sizes: [usize; 12],
) -> Layout {
    let [
        language_strings,
        language,
        component,
        task,
        file_strings,
        file_ansi,
        file,
        icon,
        registry,
        run_strings,
        run,
        location,
    ] = sizes;
    Layout {
        version,
        header: shape(header.0, 4, header.1),
        compress_offset,
        language: shape(language_strings, 4, language),
        component: shape(5, 0, component),
        task: shape(6, 0, task),
        file: shape(file_strings, file_ansi, file),
        icon: shape(13, 0, icon),
        registry: shape(9, 0, registry),
        run: shape(run_strings, 0, run),
        location,
    }
}

#[rustfmt::skip]
pub const LAYOUTS: [Layout; 16] = [
    row("5.5.7", (28, 157), 138, [6, 21, 42, 26, 10, 0, 43, 32, 29, 13, 27, 74]),
    row("6.0.0", (30, 167), 148, [6, 21, 42, 26, 10, 0, 43, 32, 29, 13, 27, 74]),
    row("6.1.0", (30, 167), 148, [6, 21, 42, 26, 10, 0, 43, 48, 29, 13, 27, 74]),
    row("6.3.0", (32, 166), 148, [6, 21, 42, 26, 10, 0, 43, 48, 29, 13, 27, 75]),
    row("6.4.0", (32, 177), 160, [6, 21, 42, 26, 10, 0, 43, 48, 29, 13, 27, 87]),
    row("6.4.0.1", (32, 177), 160, [6, 21, 42, 26, 10, 0, 43, 48, 29, 13, 27, 87]),
    row("6.4.2", (33, 177), 160, [6, 21, 42, 26, 10, 0, 43, 48, 29, 13, 27, 87]),
    row("6.4.3", (33, 177), 160, [6, 21, 42, 26, 10, 0, 43, 48, 29, 13, 27, 85]),
    row("6.5.0", (34, 133), 116, [6, 21, 42, 26, 15, 1, 77, 48, 29, 13, 27, 85]),
    row("6.5.2", (34, 141), 124, [6, 21, 42, 26, 15, 1, 77, 48, 29, 13, 27, 89]),
    row("6.6.0", (34, 149), 132, [4, 19, 42, 26, 15, 1, 77, 48, 29, 13, 27, 89]),
    row("6.6.1", (34, 150), 133, [4, 19, 42, 26, 15, 1, 77, 48, 29, 13, 27, 89]),
    row("6.7.0", (39, 162), 143, [4, 19, 39, 23, 15, 1, 80, 48, 29, 13, 27, 89]),
    row("7.0.0.1", (39, 162), 143, [4, 19, 39, 23, 15, 1, 80, 48, 29, 14, 27, 89]),
    row("7.0.0.3", (39, 166), 147, [4, 19, 39, 23, 15, 1, 81, 48, 30, 14, 28, 89]),
    row("7.1.1", (38, 166), 147, [4, 19, 39, 23, 15, 1, 81, 48, 30, 14, 28, 89]),
];

/// A fork of 6.4.2, recognized by its XXH32 checksums. The KDF salt grows from 16 to 64 bytes, which adds 48 to the
/// header, and the digest shrinks from 32 to 16 bytes.
#[rustfmt::skip]
pub const MODIFIED: Layout =
    row("6.4.2", (33, 225), 208, [6, 21, 42, 26, 10, 0, 43, 48, 29, 13, 27, 71]);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Method {
    Stored,
    Zip,
    Bzip2,
    Lzma,
    Lzma2,
}

impl Method {
    pub fn name(self) -> &'static str {
        match self {
            Method::Stored => "stored",
            Method::Zip => "zip",
            Method::Bzip2 => "bzip2",
            Method::Lzma => "lzma",
            Method::Lzma2 => "lzma2",
        }
    }
}

pub const COMPRESSION: [Method; 5] = [
    Method::Stored,
    Method::Zip,
    Method::Bzip2,
    Method::Lzma,
    Method::Lzma2,
];
/// The fork reorders the enum. Its first value is FastLZMA2, whose encoder writes plain LZMA2.
pub const MODIFIED_COMPRESSION: [Method; 6] = [
    Method::Lzma2,
    Method::Lzma,
    Method::Lzma2,
    Method::Zip,
    Method::Bzip2,
    Method::Stored,
];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn versions_compare_as_text() {
        assert!(LAYOUTS.is_sorted_by_key(|layout| layout.version));
        for number in LAYOUTS.iter().flat_map(|layout| layout.version.split('.')) {
            assert_eq!(number.len(), 1);
        }
    }
}
