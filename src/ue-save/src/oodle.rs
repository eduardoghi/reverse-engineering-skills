//! The Oodle library that the user points at. It is the only code here that the compiler doesn't
//! check, because it calls into a library that this project neither has nor distributes.
#![allow(unsafe_code)]

use std::ffi::{OsStr, c_int, c_void};
use std::mem::ManuallyDrop;
use std::path::Path;
use std::ptr::{null, null_mut};

use libloading::Library;
#[cfg(not(windows))]
use libloading::os::unix;
#[cfg(windows)]
use libloading::os::windows;

use crate::common::{escape, escape_os};
use crate::error::{Error, Result, malformed};

/// `OodleLZ_Decompress` of oodle2.h. "system" is the convention of its OODEFFUNC.
type Decompress = unsafe extern "system" fn(
    compressed: *const c_void,
    compressed_size: isize,
    raw: *mut c_void,
    raw_size: isize,
    fuzz_safe: c_int,
    check_crc: c_int,
    verbosity: c_int,
    window: *mut c_void,
    window_size: isize,
    callback: *const c_void,
    callback_data: *mut c_void,
    memory: *mut c_void,
    memory_size: isize,
    thread_phase: c_int,
) -> isize;

const FUZZ_SAFE: c_int = 1;
const UNTHREADED: c_int = 3;
/// Bytes after the data of a block that show whether the library wrote too much.
const GUARD: [u8; 1024] = [0xA5; 1024];

pub struct Oodle {
    decompress: Decompress,
    /// The function is in it, so it is never unloaded.
    _library: ManuallyDrop<Library>,
}

impl Oodle {
    pub fn load(name: &OsStr) -> Result<Self> {
        let shown = escape_os(name);
        // The loader looks for a name without a folder only in the folders of the system.
        let bare = Path::new(name).components().count() == 1;
        let path = match std::path::absolute(name) {
            Ok(whole) if !bare => whole.into(),
            _ => name.to_owned(),
        };
        // SAFETY: loading runs the startup code of the library. The user named it as the one to run,
        // and nothing in the save chooses it. RTLD_NOW makes a function that it lacks an error here
        // instead of the end of the process at the call.
        #[cfg(not(windows))]
        let library = unsafe { unix::Library::open(Some(path), unix::RTLD_NOW | unix::RTLD_LOCAL) }
            .map(Library::from);
        // Without flags Windows also looks for the library, and for the ones it needs, in the current
        // folder, where a file that came with the save could be.
        #[cfg(windows)]
        let library = {
            let folder = if bare {
                0
            } else {
                windows::LOAD_LIBRARY_SEARCH_DLL_LOAD_DIR
            };
            let flags = windows::LOAD_LIBRARY_SEARCH_DEFAULT_DIRS | folder;
            // SAFETY: the same.
            unsafe { windows::Library::load_with_flags(path, flags) }.map(Library::from)
        };
        let library = library.map_err(|error| {
            // The reason that the system gives is in the source.
            let reason = std::error::Error::source(&error)
                .map_or(error.to_string(), |source| source.to_string());
            let reason = escape(&reason);
            let hint = if bare && Path::new(name).is_file() {
                let path = escape_os(Path::new(".").join(name).as_os_str());
                format!(
                    ". The one in the current folder may have come with the save, and loading it \
                     runs its code. If you trust it, write {path}"
                )
            } else {
                String::new()
            };
            Error::Fatal(format!(
                "can't load the Oodle library {shown}: {reason}{hint}"
            ))
        })?;
        // SAFETY: the type is the one that oodle2.h declares for this name. A library that exports
        // the name with another signature can't be told apart.
        let decompress =
            unsafe { library.get::<Decompress>(c"OodleLZ_Decompress") }.map(|symbol| *symbol);
        let decompress = decompress.map_err(|_| {
            Error::Fatal(format!(
                "{shown} isn't an Oodle library, it has no OodleLZ_Decompress"
            ))
        })?;
        Ok(Self {
            decompress,
            _library: ManuallyDrop::new(library),
        })
    }

    /// Appends the `size` bytes of data of one block to `out`.
    pub fn decompress(&self, block: &[u8], out: &mut Vec<u8>, size: usize) -> Result<()> {
        let start = out.len();
        out.resize(start + size, 0);
        out.extend(GUARD);
        let (_, raw) = out.split_at_mut(start);
        // SAFETY: both pointers come from slices that live through the call and don't overlap, with
        // the length of the first and less than the length of the second. FUZZ_SAFE asks Oodle to
        // stay in those bounds when the block is corrupt. The null window, callback and memory are
        // what oodle2.h documents as none. A library that writes further than the guard breaks
        // this process, and nothing on this side can prevent it.
        let written = unsafe {
            (self.decompress)(
                block.as_ptr().cast(),
                block.len().cast_signed(),
                raw.as_mut_ptr().cast(),
                size.cast_signed(),
                FUZZ_SAFE,
                0,
                0,
                null_mut(),
                0,
                null(),
                null_mut(),
                null_mut(),
                0,
                UNTHREADED,
            )
        };
        let inside = out.ends_with(&GUARD);
        out.truncate(start + size);
        if !inside {
            return Err(Error::Fatal(format!(
                "the Oodle library wrote past the {size} bytes of a block"
            )));
        }
        if written != size.cast_signed() {
            return Err(malformed!(
                "Oodle returned {written} bytes for a block of {size}"
            ));
        }
        Ok(())
    }
}
