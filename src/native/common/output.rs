//! Writing the files that a command asks for.

use std::fs::{self, File, OpenOptions};
use std::io;
use std::path::Path;

/// Where a tool prints. `io::Stdout` says that a write worked when stdout is only open for reading, and a file of its own says
/// that it failed. It has no buffer.
#[cfg(unix)]
pub fn stdout() -> io::Result<File> {
    use std::os::fd::AsFd;
    io::stdout().as_fd().try_clone_to_owned().map(File::from)
}

/// Where a tool prints. On Windows `io::Stdout` tells of that error, and only it writes UTF-8 to a console.
#[cfg(not(unix))]
pub fn stdout() -> io::Result<io::Stdout> {
    Ok(io::stdout())
}

/// Writes a file with what `fill` puts in it. When that fails, the file goes away, unless it was there before.
///
/// `input` is still read, so it can't be written over, by any of its names. `failed` turns an error of opening the file into the
/// one of the tool.
pub fn write_file<E>(
    path: &Path,
    input: &Path,
    failed: impl FnOnce(io::Error) -> E,
    fill: impl FnOnce(File) -> Result<(), E>,
) -> Result<(), E> {
    let is_new = path.symlink_metadata().is_err();
    let done = create(path, input).map_err(failed).and_then(fill);
    if done.is_err() && is_new {
        // There is nothing more to do about a file that can't be removed.
        let _ = fs::remove_file(path);
    }
    done
}

fn create(path: &Path, input: &Path) -> io::Result<File> {
    let mut options = OpenOptions::new();
    options.write(true).create(true).truncate(false);
    // Windows then refuses a file that is open, as the input is.
    #[cfg(windows)]
    std::os::windows::fs::OpenOptionsExt::share_mode(&mut options, 0);
    let file = options.open(path)?;
    if is_same(&file, input)? {
        return Err(io::Error::other("this is the file being read"));
    }
    // A device, such as NUL or /dev/null, can't be cut, and Windows has no metadata for one.
    let cut = file.set_len(0);
    if file.metadata().is_ok_and(|info| info.len() > 0) {
        cut?;
    }
    Ok(file)
}

#[cfg(unix)]
fn is_same(file: &File, input: &Path) -> io::Result<bool> {
    use std::os::unix::fs::MetadataExt;
    let (file, input) = (file.metadata()?, fs::metadata(input)?);
    Ok((file.dev(), file.ino()) == (input.dev(), input.ino()))
}

#[cfg(not(unix))]
fn is_same(_: &File, _: &Path) -> io::Result<bool> {
    Ok(false)
}

/// Whether Windows opens a device instead of a file with this name, which it does whatever comes after the first dot.
pub fn is_device(name: &str) -> bool {
    let stem = name.split('.').next().unwrap_or(name);
    let stem = stem.trim_end_matches(' ').to_uppercase();
    let port = stem
        .strip_prefix("COM")
        .or_else(|| stem.strip_prefix("LPT"));
    let port = port.and_then(|port| port.strip_prefix(|c| "0123456789¹²³".contains(c)));
    port == Some("") || matches!(&*stem, "CON" | "PRN" | "AUX" | "NUL" | "CONIN$" | "CONOUT$")
}

#[cfg(test)]
mod tests {
    use std::io::Write;
    use std::path::PathBuf;

    use super::*;

    /// A folder of one test, which is removed at the end.
    struct Folder(PathBuf);

    impl Folder {
        fn new(name: &str) -> Self {
            let path = std::env::temp_dir().join(format!("{}-{name}", std::process::id()));
            fs::create_dir(&path).unwrap();
            fs::write(path.join("input"), "input").unwrap();
            Folder(path)
        }

        fn write(&self, name: &str, text: &str, done: io::Result<()>) -> io::Result<()> {
            let input = self.0.join("input");
            // The tools keep it open.
            let _open = File::open(&input)?;
            write_file(
                &self.0.join(name),
                &input,
                |error| error,
                |mut file| file.write_all(text.as_bytes()).and(done),
            )
        }

        fn read(&self, name: &str) -> Option<String> {
            fs::read_to_string(self.0.join(name)).ok()
        }
    }

    impl Drop for Folder {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn nothing_is_left_of_what_was_there() {
        let folder = Folder::new("written");
        folder.write("output", "a long text", Ok(())).unwrap();
        folder.write("output", "short", Ok(())).unwrap();
        assert_eq!(folder.read("output").unwrap(), "short");
    }

    #[test]
    fn a_file_that_fails_goes_away_unless_it_was_there() {
        let folder = Folder::new("failed");
        let failure = || Err(io::Error::other("the input ended"));
        for old in [None, Some("old")] {
            if let Some(old) = old {
                fs::write(folder.0.join("output"), old).unwrap();
            }
            let error = folder.write("output", "part", failure()).unwrap_err();
            assert_eq!(error.to_string(), "the input ended");
            assert_eq!(folder.read("output").as_deref(), old.map(|_| "part"));
        }
    }

    #[test]
    fn the_input_is_not_written_over() {
        let folder = Folder::new("input");
        fs::hard_link(folder.0.join("input"), folder.0.join("linked")).unwrap();
        #[cfg(unix)]
        std::os::unix::fs::symlink("input", folder.0.join("symbolic")).unwrap();
        for name in ["input", "linked", "symbolic"] {
            if folder.0.join(name).exists() {
                let error = folder.write(name, "output", Ok(())).unwrap_err();
                assert!(cfg!(windows) || error.to_string() == "this is the file being read");
            }
            assert_eq!(folder.read("input").unwrap(), "input", "{name}");
        }
    }

    #[test]
    fn a_device_takes_the_output() {
        let folder = Folder::new("device");
        let name = if cfg!(windows) { "NUL" } else { "/dev/null" };
        folder.write(name, "output", Ok(())).unwrap();
    }

    #[test]
    fn devices_are_told_from_files() {
        for name in [
            "nul",
            "CON.txt",
            "aux .c",
            "com1",
            "LPT9.tar.gz",
            "COM¹",
            "conin$",
        ] {
            assert!(is_device(name), "{name}");
        }
        for name in ["null", "a.nul", "COM", "com10", "lpt.txt", "COMx", "", "."] {
            assert!(!is_device(name), "{name}");
        }
    }
}
