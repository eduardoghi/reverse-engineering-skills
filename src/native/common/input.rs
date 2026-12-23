//! Reading the file that a tool is given.

use std::ffi::OsStr;
use std::fs::File;
use std::io::{self, Read};

/// The whole file, unless it is larger than `limit` bytes.
pub fn read_file(path: &OsStr, limit: u64) -> io::Result<Vec<u8>> {
    read_open(&File::open(path)?, limit)
}

/// The same for a file that is already open, since a pipe can't be opened twice.
pub fn read_open(file: &File, limit: u64) -> io::Result<Vec<u8>> {
    let too_large = || io::Error::other(format!("larger than {limit} bytes"));
    let size = file.metadata()?.len();
    if size > limit {
        return Err(too_large());
    }
    let mut data = Vec::new();
    data.try_reserve(usize::try_from(size).unwrap_or(0))?;
    // A device or a pipe has no size, so the read itself stops after the limit.
    file.take(limit.saturating_add(1)).read_to_end(&mut data)?;
    if data.len() as u64 > limit {
        return Err(too_large());
    }
    Ok(data)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_file_is_read_up_to_the_limit() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/Cargo.toml").as_ref();
        let size = std::fs::metadata(path).unwrap().len();
        assert_eq!(read_file(path, size).unwrap(), std::fs::read(path).unwrap());
        assert!(read_file(path, size.saturating_sub(1)).is_err());
    }

    #[cfg(unix)]
    #[test]
    fn a_device_that_never_ends_stops_at_the_limit() {
        let error = read_file("/dev/zero".as_ref(), 1000).unwrap_err();
        assert_eq!(error.to_string(), "larger than 1000 bytes");
    }
}
