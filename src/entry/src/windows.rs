//! What the standard library doesn't have of Windows.

use std::ffi::OsString;
use std::os::windows::ffi::OsStringExt;
use std::os::windows::io::AsRawHandle;
use std::process::Child;
use std::{ffi::c_void, mem, ptr, slice};

type Handle = *mut c_void;

#[link(name = "kernel32")]
unsafe extern "system" {
    fn GetCommandLineW() -> *const u16;
    fn SetConsoleCtrlHandler(
        handler: Option<unsafe extern "system" fn(u32) -> i32>,
        add: i32,
    ) -> i32;
    fn CreateJobObjectW(attributes: *const c_void, name: *const u16) -> Handle;
    fn SetInformationJobObject(
        job: Handle,
        class: i32,
        information: *const c_void,
        size: u32,
    ) -> i32;
    fn AssignProcessToJobObject(job: Handle, process: Handle) -> i32;
}

/// JOBOBJECT_EXTENDED_LIMIT_INFORMATION for a 64-bit system.
#[repr(C)]
#[derive(Default)]
struct Limits {
    times: [i64; 2],
    flags: u32,
    sets: [usize; 2],
    active: u32,
    affinity: usize,
    classes: [u32; 2],
    counters: [u64; 6],
    memory: [usize; 4],
}

const _: () = assert!(mem::size_of::<Limits>() == 144);
const EXTENDED_LIMITS: i32 = 9;
const BREAKAWAY_OK: u32 = 0x800;
const KILL_ON_JOB_CLOSE: u32 = 0x2000;

pub fn command_line() -> Vec<u16> {
    // SAFETY: the text ends with a zero and is never freed or written while the program runs.
    unsafe {
        let line = GetCommandLineW();
        let mut size = 0;
        while *line.add(size) != 0 {
            size += 1;
        }
        slice::from_raw_parts(line, size).to_vec()
    }
}

pub fn text(units: &[u16]) -> OsString {
    OsString::from_wide(units)
}

/// Leaves Ctrl+C and the like to the tool, which gets them too, and whose status is then given.
pub fn leave_interruptions() {
    unsafe extern "system" fn taken(_: u32) -> i32 {
        1
    }
    // SAFETY: the handler only returns. Passing None would make the tool ignore them as well.
    unsafe { SetConsoleCtrlHandler(Some(taken), 1) };
}

/// The job of the tool, which is never closed here, so it ends with this program.
pub struct Job(Handle);

/// Ends the tool, and what it started, when this program is ended. Without it they would go on. The job
/// lets no process leave it, because the runtime of bash asks to leave one that allows it, for every
/// program that it starts.
pub fn tie(child: &Child) -> Job {
    // SAFETY: a job without a name or attributes. One that can't be made is null, which the calls refuse.
    let job = Job(unsafe { CreateJobObjectW(ptr::null(), ptr::null()) });
    job.limit(KILL_ON_JOB_CLOSE);
    // SAFETY: both handles are open.
    unsafe { AssignProcessToJobObject(job.0, child.as_raw_handle()) };
    job
}

impl Job {
    /// Once the tool is done, what it left running goes on, as when the tool is run directly.
    pub fn release(&self) {
        self.limit(BREAKAWAY_OK);
    }

    fn limit(&self, flags: u32) {
        let limits = Limits {
            flags,
            ..Limits::default()
        };
        let size = mem::size_of::<Limits>() as u32;
        // SAFETY: the structure has the layout and the size that Windows has for this class.
        unsafe {
            SetInformationJobObject(self.0, EXTENDED_LIMITS, (&raw const limits).cast(), size)
        };
    }
}
