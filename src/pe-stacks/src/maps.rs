//! The PE images of a copy of `/proc/PID/maps`.

use std::collections::HashMap;
use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};

use crate::TOOL;
use crate::common::{complain, escape_os};
use crate::pe::Image;

const SUFFIXES: [&[u8]; 5] = [b".dll", b".exe", b".bpl", b".ocx", b".drv"];
const MAX_IMAGES: usize = 4096;
/// The longest path that Linux opens.
const MAX_PATH: usize = 4096;
const MAX_EXPORTS: usize = 1 << 22;
/// What the maps add to the path of a file that was deleted or replaced since it was mapped.
const DELETED: &[u8] = b" (deleted)";

/// The file name of an image, as the maps had it before the file was deleted.
pub fn name_of(path: &Path) -> &OsStr {
    let name = path.file_name().unwrap_or_default().as_bytes();
    OsStr::from_bytes(name.strip_suffix(DELETED).unwrap_or(name))
}

/// Where a line maps the start of a file.
#[derive(Debug, PartialEq)]
struct Place {
    base: u32,
    length: u64,
}

/// The place and the path of a line that maps the start of a PE file below 4 GB.
fn image_line(line: &[u8]) -> Option<(Place, &[u8])> {
    let slash = line.iter().position(|&b| b == b'/')?;
    let (fields, path) = line.split_at_checked(slash)?;
    let mut fields = std::str::from_utf8(fields).ok()?.split_ascii_whitespace();
    let (range, offset) = (fields.next()?, fields.nth(1)?);
    let (base, end) = range.split_once('-')?;
    let path = path.trim_ascii_end();
    let name = path.strip_suffix(DELETED).unwrap_or(path);
    let suffix = name.get(name.len().checked_sub(4)?..)?;
    let starts_a_pe = SUFFIXES.iter().any(|s| suffix.eq_ignore_ascii_case(s))
        && u64::from_str_radix(offset, 16) == Ok(0);
    let base = u32::from_str_radix(base, 16).ok()?;
    let length = u64::from_str_radix(end, 16)
        .ok()?
        .checked_sub(base.into())?;
    starts_a_pe.then_some((Place { base, length }, path))
}

/// The addresses of a line that maps memory where code can run.
fn code_line(line: &[u8]) -> Option<(u64, u64)> {
    let mut fields = line.split(u8::is_ascii_whitespace);
    let (range, access) = (std::str::from_utf8(fields.next()?).ok()?, fields.next()?);
    let (start, end) = range.split_once('-')?;
    let address = |text| u64::from_str_radix(text, 16).ok();
    access
        .contains(&b'x')
        .then_some((address(start)?, address(end)?))
}

/// Loads each image at the base of its lines. A program can also map a file as data, so of a file with many lines only the ones
/// with code are images. In a program that isn't marked as compatible with NX, code can run in the data too. There, the line of
/// the data holds the whole file, and the one of an image stops where its memory differs from the file.
///
/// A file that can't be read as a PE image is left out, and a line on stderr counts them and names one, an .exe before any
/// other. Returns the images and the files left out.
pub fn load(maps: &[u8]) -> Result<(Vec<Image>, Vec<PathBuf>), String> {
    let lines = || maps.split(|&b| b == b'\n');
    let mut code: Vec<(u64, u64)> = lines().filter_map(code_line).collect();
    code.sort_unstable();
    // Only the first section, since the others can be past the end of a file mapped as data, where another image can be.
    let has_code = |image: &Image| {
        image.code().next().is_some_and(|(start, _)| {
            let after = code.partition_point(|range| range.0 <= start);
            let range = after.checked_sub(1).and_then(|i| code.get(i));
            range.is_some_and(|&(_, end)| start < end)
        })
    };
    let mut files: Vec<(&[u8], Vec<Place>)> = Vec::new();
    let mut numbers = HashMap::new();
    for (count, (place, path)) in lines().filter_map(image_line).enumerate() {
        if count >= MAX_IMAGES {
            return Err(format!("more than {MAX_IMAGES} PE images"));
        }
        if path.len() > MAX_PATH {
            return Err(format!("a path longer than {MAX_PATH} bytes"));
        }
        let number = *numbers.entry(path).or_insert(files.len());
        match files.get_mut(number) {
            Some((_, places)) => places.push(place),
            None => files.push((path, vec![place])),
        }
    }

    let mut images = Vec::new();
    let (mut exports, mut left_out) = (0, Vec::new());
    let count = files.len();
    for (path, places) in files {
        let path = Path::new(OsStr::from_bytes(path));
        let name = escape_os(path.file_name().unwrap_or_default());
        let mut mapped = Vec::new();
        for Place { base, length } in places {
            match Image::load(path, name.clone(), base) {
                Ok(image) => {
                    exports += image.export_count();
                    if exports > MAX_EXPORTS {
                        return Err(format!("more than {MAX_EXPORTS} exports in the PE images"));
                    }
                    let part = length < image.file_size;
                    mapped.push((image, part));
                }
                Err(_) => {
                    left_out.push(path.to_path_buf());
                    break;
                }
            }
        }
        // The maps can be from before the program made its code executable.
        if mapped.iter().any(|(image, _)| has_code(image)) {
            mapped.retain(|(image, _)| has_code(image));
        } else {
            mapped.truncate(1);
        }
        if mapped.iter().any(|&(_, part)| part) {
            mapped.retain(|&(_, part)| part);
        }
        images.extend(mapped.into_iter().map(|(image, _)| image));
    }
    // The file of a program says more than the ones of its libraries.
    let program = |path: &&PathBuf| {
        let name = name_of(path).as_bytes();
        let suffix = name.len().checked_sub(4).and_then(|at| name.get(at..));
        suffix.is_some_and(|suffix| suffix.eq_ignore_ascii_case(b".exe"))
    };
    if let Some(named) = left_out.iter().find(program).or(left_out.first()) {
        let (missing, named) = (left_out.len(), escape_os(named.as_os_str()));
        complain(
            TOOL,
            &format!(
                "couldn't read {missing} of the {count} images in the maps, so their frames are missing, among them {named}"
            ),
        );
    }
    Ok((images, left_out))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn takes_the_first_mapping_of_a_pe_below_4_gb() {
        assert_eq!(
            image_line(b"00400000-00401000 r--p 00000000 08:01 12   /tmp/a dir/App.EXE\r"),
            Some((
                Place {
                    base: 0x40_0000,
                    length: 0x1000
                },
                &b"/tmp/a dir/App.EXE"[..]
            ))
        );
        for line in [
            &b"00401000-00402000 r-xp 00001000 08:01 12 /a.exe"[..],
            b"100000000-100001000 r--p 00000000 08:01 12 /a.dll",
            b"7f00-7f01 r--p 00000000 08:01 12 /a.so",
            b"7f00-7f01 r--p zz 08:01 12 /a.dll",
            b"7f00-7f01 r--p 0 0 0 ",
        ] {
            assert_eq!(image_line(line), None);
        }
    }

    #[test]
    fn a_deleted_pe_is_still_an_image() {
        let line = b"00400000-00401000 r--p 00000000 08:01 12 /a.dll (deleted)";
        assert_eq!(image_line(line).unwrap().1, b"/a.dll (deleted)");
        assert_eq!(image_line(b"7f00-7f01 r--p 0 0 0 /a.so (deleted)"), None);
    }

    #[test]
    fn takes_the_memory_where_code_can_run() {
        assert_eq!(
            code_line(b"00401000-00402000 r-xp 00001000 08:01 12 /a.exe"),
            Some((0x40_1000, 0x40_2000))
        );
        for line in [&b"00401000-00402000 rw-p 0 0 0 /box.exe"[..], b"x", b""] {
            assert_eq!(code_line(line), None);
        }
    }
}
