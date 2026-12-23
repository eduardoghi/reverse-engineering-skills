//! Stands in for the Oodle library in the tests. A block is 0xAA, a mode and the data.
#![crate_type = "cdylib"]
#![allow(
    non_snake_case,
    unused_imports,
    unreachable_code,
    clippy::too_many_arguments
)]

use std::ffi::c_void;
use std::ptr;
use std::slice;

#[unsafe(no_mangle)]
pub extern "system" fn OodleLZ_Other() {}

/// # Safety
/// The pointers have to be valid for the sizes that go with them.
#[cfg(not(no_function))]
#[unsafe(no_mangle)]
pub unsafe extern "system" fn OodleLZ_Decompress(
    packed: *const u8,
    packed_size: isize,
    raw: *mut u8,
    raw_size: isize,
    fuzz_safe: i32,
    check_crc: i32,
    verbosity: i32,
    window: *const c_void,
    window_size: isize,
    callback: *const c_void,
    callback_data: *const c_void,
    memory: *const c_void,
    memory_size: isize,
    thread_phase: i32,
) -> isize {
    #[cfg(needs_another)]
    {
        unsafe extern "C" {
            safe fn not_in_any_library() -> isize;
        }
        return not_in_any_library();
    }
    let nulls = [window, callback, callback_data, memory];
    let numbers = [fuzz_safe, check_crc, verbosity, thread_phase];
    if nulls != [ptr::null(); 4] || numbers != [1, 0, 0, 3] || (window_size, memory_size) != (0, 0)
    {
        return -99;
    }
    let packed = unsafe { slice::from_raw_parts(packed, packed_size as usize) };
    let [0xAA, mode, data @ ..] = packed else {
        return 0;
    };
    if data.len() as isize != raw_size {
        return -98;
    }
    unsafe { ptr::copy_nonoverlapping(data.as_ptr(), raw, data.len()) };
    match mode {
        b'=' => raw_size,
        b'-' => raw_size - 1,
        b'+' => raw_size + 1,
        // Eight bytes too many, and the size that was asked for.
        b'>' => {
            unsafe { ptr::write_bytes(raw.offset(raw_size), 0, 8) };
            raw_size
        }
        _ => 0,
    }
}
