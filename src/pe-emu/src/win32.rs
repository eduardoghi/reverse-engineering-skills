//! The functions of `kernel32.dll` that a program with the C library inside it calls: heaps, the last error, thread
//! and fiber slots, the locks of a single thread and a few helpers. Nothing here depends on the time, the machine,
//! files or the locale.
//!
//! The state is in memory that a snapshot covers. The last error and the thread slots are in the thread block, as in
//! Windows, the slots in use are in the bytes of the harness, and the fiber values are in a block of its heap.

use crate::libc::heap::{self, allocate};
use crate::libc::memory::{self, offset};
use crate::libc::{Crt, Function, Guest, Stop, Value};

const ERROR_SUCCESS: u32 = 0;
const ERROR_INVALID_HANDLE: u32 = 6;
const ERROR_NOT_ENOUGH_MEMORY: u32 = 8;
const ERROR_INVALID_PARAMETER: u32 = 87;
const ERROR_DISCARDED: u32 = 157;
const ERROR_NOT_LOCKED: u32 = 158;
const ERROR_INVALID_ADDRESS: u32 = 487;

/// `HEAP_GENERATE_EXCEPTIONS`.
const RAISE: u32 = 0x4;
/// `HEAP_ZERO_MEMORY`.
const ZERO: u32 = 0x8;
/// `GMEM_ZEROINIT` and `LMEM_ZEROINIT`.
const ZERO_INIT: u32 = 0x40;
/// `HEAP_REALLOC_IN_PLACE_ONLY`.
const IN_PLACE: u32 = 0x10;
/// `GMEM_MOVEABLE` and `LMEM_MOVEABLE`.
const MOVEABLE: u32 = 0x2;

const PAGE_EXECUTE_READ: u32 = 0x20;
const PAGE_EXECUTE_READWRITE: u32 = 0x40;
/// Every protection that lets a program write, `PAGE_READWRITE`, `PAGE_WRITECOPY` and the two that also run code.
const PAGE_WRITES: u32 = 0xCC;

/// The thread slots that the thread block holds itself.
const SLOTS: u32 = 64;
/// Where Windows stops taking a thread slot, past the ones it keeps elsewhere.
const THREAD_SLOTS_END: u32 = 1088;
/// Where Windows stops taking a fiber slot.
const FIBER_SLOTS_END: u32 = 4080;

/// Offsets in the bytes of the harness, after the seed of `rand` and `errno`.
pub(crate) const THREAD_SLOTS_USED: u64 = 8;
const FIBER_SLOTS_USED: u64 = 16;
const FIBER_CALLBACKS: u64 = 24;
const FIBER_VALUES: u64 = 32;

/// The function of that name and the number of its arguments, which `stdcall` takes off the stack on x86.
pub(crate) fn lookup(name: &str) -> Option<(u16, Function)> {
    Some(match name {
        "GetProcessHeap" => (0, get_process_heap),
        "HeapCreate" => (3, heap_create),
        "HeapDestroy" => (1, succeed),
        "HeapAlloc" => (3, heap_alloc),
        "HeapReAlloc" => (4, heap_realloc),
        "HeapFree" => (3, succeed),
        "HeapSize" => (3, heap_size),
        "LocalAlloc" => (2, local_alloc),
        "GlobalAlloc" => (2, global_alloc),
        "LocalFree" | "GlobalFree" => (1, global_free),
        "GlobalLock" => (1, global_lock),
        "GlobalUnlock" => (1, global_unlock),
        "GlobalSize" => (1, global_size),
        "VirtualProtect" => (4, virtual_protect),
        "GetLastError" => (0, get_last_error),
        "SetLastError" => (1, set_last_error),
        "TlsAlloc" => (0, tls_alloc),
        "TlsFree" => (1, tls_free),
        "TlsGetValue" => (1, tls_get_value),
        "TlsSetValue" => (2, tls_set_value),
        "FlsAlloc" => (1, fls_alloc),
        "FlsFree" => (1, fls_free),
        "FlsGetValue" => (1, fls_get_value),
        "FlsSetValue" => (2, fls_set_value),
        "InitializeCriticalSection" => (1, initialize_section),
        "InitializeCriticalSectionAndSpinCount" => (2, initialize_section_and_spin),
        "InitializeCriticalSectionEx" => (3, initialize_section_ex),
        "EnterCriticalSection" => (1, enter_section),
        "TryEnterCriticalSection" => (1, enter_section),
        "LeaveCriticalSection" => (1, leave_section),
        "DeleteCriticalSection" => (1, delete_section),
        "InitializeSRWLock" => (1, initialize_lock),
        "AcquireSRWLockExclusive" => (1, acquire_exclusive),
        "TryAcquireSRWLockExclusive" => (1, try_exclusive),
        "ReleaseSRWLockExclusive" => (1, release_exclusive),
        "AcquireSRWLockShared" => (1, acquire_shared),
        "TryAcquireSRWLockShared" => (1, try_shared),
        "ReleaseSRWLockShared" => (1, release_shared),
        "InterlockedIncrement" => (1, increment),
        "InterlockedDecrement" => (1, decrement),
        "InterlockedExchange" => (2, exchange),
        "InterlockedExchangeAdd" => (2, exchange_add),
        "InterlockedCompareExchange" => (3, compare_exchange),
        "EncodePointer" | "DecodePointer" => (1, same_pointer),
        "GetCurrentThreadId" => (0, current_thread),
        "GetCurrentProcessId" => (0, current_process),
        "lstrlenA" => (1, lstrlen::<1>),
        "lstrlenW" => (1, lstrlen::<2>),
        "MulDiv" => (3, mul_div),
        _ => return None,
    })
}

/// A `DWORD` or `LONG` argument, the low half of its slot.
fn dword_argument(guest: &mut dyn Guest, index: usize) -> Result<u32, Stop> {
    Ok(guest.int(index)? as u32)
}

fn read_dword(guest: &mut dyn Guest, at: u64) -> Result<u32, Stop> {
    let mut raw = [0; 4];
    guest.read(at, &mut raw)?;
    Ok(u32::from_le_bytes(raw))
}

fn write_dword(guest: &mut dyn Guest, at: u64, value: u32) -> Result<(), Stop> {
    guest.write(at, &value.to_le_bytes())
}

fn width(guest: &dyn Guest) -> usize {
    guest.pointer_size().clamp(4, 8)
}

fn read_pointer(guest: &mut dyn Guest, at: u64) -> Result<u64, Stop> {
    let mut raw = [0; 8];
    let size = width(guest);
    guest.read(at, raw.get_mut(..size).unwrap_or_default())?;
    Ok(u64::from_le_bytes(raw))
}

fn write_pointer(guest: &mut dyn Guest, at: u64, value: u64) -> Result<(), Stop> {
    let size = width(guest);
    guest.write(at, value.to_le_bytes().get(..size).unwrap_or_default())
}

/// The address of a field of the thread block, by its offsets on x86 and on x64.
fn field(guest: &dyn Guest, x86: u64, x64: u64) -> Result<u64, Stop> {
    let at = if width(guest) == 4 { x86 } else { x64 };
    offset(guest.thread_block(), at)
}

fn set_error(guest: &mut dyn Guest, code: u32) -> Result<(), Stop> {
    let at = field(guest, 0x34, 0x68)?;
    write_dword(guest, at, code)
}

/// Returns 0, `FALSE` or `NULL`, and leaves `code` as the last error.
fn fail(guest: &mut dyn Guest, code: u32) -> Result<Value, Stop> {
    set_error(guest, code)?;
    Ok(Value::Int(0))
}

/// A `LONG` result, sign extended to the width of a register.
fn long(value: u32) -> Value {
    Value::Int(i64::from(value as i32) as u64)
}

const DONE: Result<Value, Stop> = Ok(Value::Int(0));
const TRUE: Result<Value, Stop> = Ok(Value::Int(1));
const FALSE: Result<Value, Stop> = Ok(Value::Int(0));

fn succeed(_: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    TRUE
}

/// Any address that isn't NULL serves as the handle of the only heap.
fn get_process_heap(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    Ok(Value::Int(guest.seed()))
}

/// Another handle, over the same memory.
fn heap_create(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    Ok(Value::Int(allocate(guest, 8)?))
}

/// What a heap function does when there is no room.
fn no_room(guest: &mut dyn Guest, flags: u32, function: &str, size: u64) -> Result<Value, Stop> {
    if flags & RAISE != 0 {
        return Err(Stop::Refused(format!(
            "{function}, there is no room for {size} bytes and the flags ask for an exception"
        )));
    }
    fail(guest, ERROR_NOT_ENOUGH_MEMORY)
}

fn heap_alloc(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (flags, size) = (dword_argument(guest, 1)?, guest.int(2)?);
    match heap::resize(guest, 0, size, flags & ZERO != 0, "HeapAlloc")? {
        0 => no_room(guest, flags, "HeapAlloc", size),
        block => Ok(Value::Int(block)),
    }
}

fn heap_realloc(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let flags = dword_argument(guest, 1)?;
    let (at, size) = (guest.int(2)?, guest.int(3)?);
    if at == 0 {
        return fail(guest, ERROR_SUCCESS);
    }
    if flags & IN_PLACE != 0 {
        if size > heap::size_of(guest, at, "HeapReAlloc")? {
            return no_room(guest, flags, "HeapReAlloc", size);
        }
        heap::shrink(guest, at, size)?;
        return Ok(Value::Int(at));
    }
    match heap::resize(guest, at, size, flags & ZERO != 0, "HeapReAlloc")? {
        0 => no_room(guest, flags, "HeapReAlloc", size),
        block => Ok(Value::Int(block)),
    }
}

fn heap_size(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let at = guest.int(2)?;
    Ok(Value::Int(heap::size_of(guest, at, "HeapSize")?))
}

fn local_alloc(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (flags, size) = (dword_argument(guest, 0)?, guest.int(1)?);
    block_alloc(guest, flags, size)
}

/// A fixed block of no bytes has the size 1 for `GlobalSize`.
fn global_alloc(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (flags, size) = (dword_argument(guest, 0)?, guest.int(1)?);
    let size = if flags & MOVEABLE == 0 {
        size.max(1)
    } else {
        size
    };
    block_alloc(guest, flags, size)
}

/// The handle of a moveable block is its address, so that locking it has nothing to look up.
fn block_alloc(guest: &mut dyn Guest, flags: u32, size: u64) -> Result<Value, Stop> {
    let block = heap::resize(guest, 0, size, flags & ZERO_INIT != 0, "GlobalAlloc")?;
    if block == 0 {
        return fail(guest, ERROR_NOT_ENOUGH_MEMORY);
    }
    if flags & MOVEABLE != 0 {
        heap::set_locks(guest, block, 0)?;
    }
    Ok(Value::Int(block))
}

/// Freeing does nothing, and NULL says that it worked.
fn global_free(_: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    DONE
}

fn global_lock(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let at = guest.int(0)?;
    if at == 0 {
        return DONE;
    }
    if let Some(locks) = heap::locks(guest, at, "GlobalLock")? {
        if heap::size_of(guest, at, "GlobalLock")? == 0 {
            return fail(guest, ERROR_DISCARDED);
        }
        heap::set_locks(guest, at, locks.saturating_add(1))?;
    }
    Ok(Value::Int(at))
}

/// `TRUE` while a moveable block is still locked, and always for a fixed one.
fn global_unlock(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let at = guest.int(0)?;
    if at == 0 {
        return TRUE;
    }
    match heap::locks(guest, at, "GlobalUnlock")? {
        None => TRUE,
        Some(0) => fail(guest, ERROR_NOT_LOCKED),
        Some(1) => {
            heap::set_locks(guest, at, 0)?;
            fail(guest, ERROR_SUCCESS)
        }
        Some(locks) => {
            heap::set_locks(guest, at, locks - 1)?;
            TRUE
        }
    }
}

fn global_size(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let at = guest.int(0)?;
    if at == 0 {
        return fail(guest, ERROR_INVALID_HANDLE);
    }
    Ok(Value::Int(heap::size_of(guest, at, "GlobalSize")?))
}

/// Lets the program write where it asks to, and leaves it that way. The protection from before is the one of the first
/// page, and is only told by whether the program could write to it.
fn virtual_protect(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (at, size) = (guest.int(0)?, guest.int(1)?);
    let (new, old_at) = (dword_argument(guest, 2)?, guest.int(3)?);
    // The low byte has one protection, and what changes it is above
    if size == 0 || (new & 0xFF).count_ones() != 1 {
        return fail(guest, ERROR_INVALID_PARAMETER);
    }
    let old = match guest.can_write(at, size)? {
        None => return fail(guest, ERROR_INVALID_ADDRESS),
        Some(true) => PAGE_EXECUTE_READWRITE,
        Some(false) => PAGE_EXECUTE_READ,
    };
    if new & PAGE_WRITES != 0 {
        guest.unlock(at, size)?;
    }
    write_dword(guest, old_at, old)?;
    TRUE
}

fn get_last_error(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let at = field(guest, 0x34, 0x68)?;
    Ok(Value::Int(read_dword(guest, at)?.into()))
}

fn set_last_error(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let code = dword_argument(guest, 0)?;
    set_error(guest, code)?;
    DONE
}

/// The address of a thread slot, which the thread block holds.
fn thread_slot(guest: &dyn Guest, index: u32) -> Result<u64, Stop> {
    let index = u64::from(index);
    field(guest, 0xE10 + 4 * index, 0x1480 + 8 * index)
}

/// A 64 bit word of the bytes of the harness.
fn harness(guest: &mut dyn Guest, at: u64) -> Result<(u64, u64), Stop> {
    let address = offset(guest.seed(), at)?;
    let mut raw = [0; 8];
    guest.read(address, &mut raw)?;
    Ok((address, u64::from_le_bytes(raw)))
}

fn set_harness(guest: &mut dyn Guest, at: u64, value: u64) -> Result<(), Stop> {
    let address = offset(guest.seed(), at)?;
    guest.write(address, &value.to_le_bytes())
}

/// Whether the slot `index` is set in the bits.
fn set_in(bits: u64, index: u32) -> bool {
    index < SLOTS && bits >> index & 1 != 0
}

/// Takes the first slot from `first` on that isn't in use.
fn take_slot(guest: &mut dyn Guest, used: u64, first: u32, function: &str) -> Result<u32, Stop> {
    let (address, bits) = harness(guest, used)?;
    let index = (first..SLOTS)
        .find(|&index| !set_in(bits, index))
        .ok_or_else(|| Stop::Refused(format!("{function}, all {SLOTS} slots are taken")))?;
    guest.write(address, &(bits | 1 << index).to_le_bytes())?;
    Ok(index)
}

fn past_the_slots(function: &str, index: u32) -> Stop {
    Stop::Refused(format!(
        "{function}, the slot {index} is past the {SLOTS} of the harness"
    ))
}

fn tls_alloc(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    guest.knows_thread_slots()?;
    let index = take_slot(guest, THREAD_SLOTS_USED, 0, "TlsAlloc")?;
    let slot = thread_slot(guest, index)?;
    write_pointer(guest, slot, 0)?;
    Ok(Value::Int(index.into()))
}

fn tls_free(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let index = dword_argument(guest, 0)?;
    guest.knows_thread_slots()?;
    let (address, bits) = harness(guest, THREAD_SLOTS_USED)?;
    if !set_in(bits, index) {
        return fail(guest, ERROR_INVALID_PARAMETER);
    }
    guest.write(address, &(bits & !(1 << index)).to_le_bytes())?;
    let slot = thread_slot(guest, index)?;
    write_pointer(guest, slot, 0)?;
    TRUE
}

/// Any slot can be read, taken or not, and reading one clears the last error.
fn tls_get_value(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let index = dword_argument(guest, 0)?;
    if index >= THREAD_SLOTS_END {
        return fail(guest, ERROR_INVALID_PARAMETER);
    }
    set_error(guest, ERROR_SUCCESS)?;
    if index >= SLOTS {
        return DONE;
    }
    let slot = thread_slot(guest, index)?;
    Ok(Value::Int(read_pointer(guest, slot)?))
}

fn tls_set_value(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (index, value) = (dword_argument(guest, 0)?, guest.int(1)?);
    if index >= THREAD_SLOTS_END {
        return fail(guest, ERROR_INVALID_PARAMETER);
    }
    if index >= SLOTS {
        return Err(past_the_slots("TlsSetValue", index));
    }
    let slot = thread_slot(guest, index)?;
    write_pointer(guest, slot, value)?;
    TRUE
}

/// The address of the value of a fiber slot, in a block that the first one to ask for it allocates.
fn fiber_slot(guest: &mut dyn Guest, index: u32) -> Result<u64, Stop> {
    let (_, mut block) = harness(guest, FIBER_VALUES)?;
    if block == 0 {
        block = allocate(guest, 8 * u64::from(SLOTS))?;
        if block == 0 {
            return Err(Stop::Refused("there is no room for the fiber slots".into()));
        }
        set_harness(guest, FIBER_VALUES, block)?;
    }
    offset(block, 8 * u64::from(index))
}

/// Slot 0 is never given.
fn fls_alloc(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let callback = guest.int(0)?;
    let index = take_slot(guest, FIBER_SLOTS_USED, 1, "FlsAlloc")?;
    let slot = fiber_slot(guest, index)?;
    write_pointer(guest, slot, 0)?;
    let (_, bits) = harness(guest, FIBER_CALLBACKS)?;
    let bit = 1 << index;
    let bits = if callback == 0 {
        bits & !bit
    } else {
        bits | bit
    };
    set_harness(guest, FIBER_CALLBACKS, bits)?;
    Ok(Value::Int(index.into()))
}

fn fls_free(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let index = dword_argument(guest, 0)?;
    let (_, used) = harness(guest, FIBER_SLOTS_USED)?;
    if !set_in(used, index) {
        return fail(guest, ERROR_INVALID_PARAMETER);
    }
    let slot = fiber_slot(guest, index)?;
    let (_, callbacks) = harness(guest, FIBER_CALLBACKS)?;
    if set_in(callbacks, index) && read_pointer(guest, slot)? != 0 {
        return Err(Stop::Refused(format!(
            "FlsFree would run the callback of the slot {index}, which the harness doesn't do"
        )));
    }
    write_pointer(guest, slot, 0)?;
    set_harness(guest, FIBER_SLOTS_USED, used & !(1 << index))?;
    TRUE
}

fn fls_get_value(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let index = dword_argument(guest, 0)?;
    if index == 0 || index >= FIBER_SLOTS_END {
        return fail(guest, ERROR_INVALID_PARAMETER);
    }
    set_error(guest, ERROR_SUCCESS)?;
    if index >= SLOTS {
        return DONE;
    }
    let slot = fiber_slot(guest, index)?;
    Ok(Value::Int(read_pointer(guest, slot)?))
}

fn fls_set_value(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (index, value) = (dword_argument(guest, 0)?, guest.int(1)?);
    if index == 0 || index >= FIBER_SLOTS_END {
        return fail(guest, ERROR_INVALID_PARAMETER);
    }
    if index >= SLOTS {
        return Err(past_the_slots("FlsSetValue", index));
    }
    let slot = fiber_slot(guest, index)?;
    write_pointer(guest, slot, value)?;
    TRUE
}

/// The fields of a `CRITICAL_SECTION`: `DebugInfo`, `LockCount`, `RecursionCount`, `OwningThread`, `LockSemaphore`
/// and `SpinCount`.
#[derive(Clone, Copy)]
struct Section {
    lock: u64,
    recursion: u64,
    owner: u64,
    size: u64,
}

impl Section {
    fn at(guest: &mut dyn Guest) -> Result<(u64, Section), Stop> {
        let at = guest.int(0)?;
        let pointer = width(guest) as u64;
        let layout = Section {
            lock: offset(at, pointer)?,
            recursion: offset(at, pointer + 4)?,
            owner: offset(at, pointer + 8)?,
            size: 4 * pointer + 8,
        };
        Ok((at, layout))
    }
}

fn initialize(guest: &mut dyn Guest, spin: u32) -> Result<(), Stop> {
    let (at, section) = Section::at(guest)?;
    memory::fill(guest, at, 0, section.size)?;
    write_pointer(guest, at, u64::MAX)?;
    write_dword(guest, section.lock, u32::MAX)?;
    let spin_at = offset(at, section.size - width(guest) as u64)?;
    write_pointer(guest, spin_at, spin.into())
}

/// The default spin count of Windows, with the flag that lets it adjust.
const DEFAULT_SPIN: u32 = 0x0200_07D0;
/// The largest spin count. The bits above are flags.
const MOST_SPIN: u32 = 0x00FF_FFFF;
/// `CRITICAL_SECTION_NO_DEBUG_INFO`, which stays with the spin count.
const NO_DEBUG_INFO: u32 = 0x0100_0000;
/// `RTL_CRITICAL_SECTION_FLAG_DYNAMIC_SPIN`.
const DYNAMIC_SPIN: u32 = 0x0200_0000;

fn initialize_section(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    initialize(guest, DEFAULT_SPIN)?;
    DONE
}

/// A count of 0 asks for the default.
fn or_default(spin: u32) -> u32 {
    if spin == 0 { DEFAULT_SPIN } else { spin }
}

/// `InitializeCriticalSectionAndSpinCount` drops the bits above the count.
fn initialize_section_and_spin(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let spin = dword_argument(guest, 1)? & MOST_SPIN;
    initialize(guest, or_default(spin))?;
    TRUE
}

/// `InitializeCriticalSectionEx` refuses a count with bits above it.
fn initialize_section_ex(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (spin, flags) = (dword_argument(guest, 1)?, dword_argument(guest, 2)?);
    if spin > MOST_SPIN {
        return fail(guest, ERROR_INVALID_PARAMETER);
    }
    let spin = if flags & DYNAMIC_SPIN != 0 {
        DEFAULT_SPIN
    } else {
        or_default(spin)
    };
    initialize(guest, spin | flags & NO_DEBUG_INFO)?;
    TRUE
}

/// `EnterCriticalSection` and `TryEnterCriticalSection`. With one thread the section is always free to take, even one
/// that nothing initialized.
fn enter_section(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (_, section) = Section::at(guest)?;
    let recursion = read_dword(guest, section.recursion)?;
    let thread = field(guest, 0x24, 0x48)?;
    let thread = read_dword(guest, thread)?;
    write_dword(guest, section.lock, -2i32 as u32)?;
    write_dword(guest, section.recursion, recursion.wrapping_add(1))?;
    write_pointer(guest, section.owner, thread.into())?;
    TRUE
}

/// Leaving a section that isn't held does nothing.
fn leave_section(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (_, section) = Section::at(guest)?;
    let recursion = read_dword(guest, section.recursion)? as i32;
    if recursion > 0 {
        write_dword(guest, section.recursion, (recursion - 1) as u32)?;
        if recursion == 1 {
            write_dword(guest, section.lock, u32::MAX)?;
            write_pointer(guest, section.owner, 0)?;
        }
    }
    DONE
}

fn delete_section(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (at, section) = Section::at(guest)?;
    memory::fill(guest, at, 0, section.size)?;
    DONE
}

/// The word of a free SRW lock is 0, of one held exclusively 1, and of a shared one 1 and 16 for each holder.
const EXCLUSIVE: u64 = 1;
const HOLDER: u64 = 16;

fn lock_word(guest: &mut dyn Guest) -> Result<(u64, u64), Stop> {
    let at = guest.int(0)?;
    Ok((at, read_pointer(guest, at)?))
}

/// Whether the word is one of a lock held by readers.
fn is_shared(word: u64) -> bool {
    word > HOLDER && word % HOLDER == EXCLUSIVE
}

/// A thread that waits for a lock that it holds itself never goes on.
fn forever(function: &str, at: u64) -> Stop {
    Stop::Refused(format!(
        "{function}, the lock at {at:#x} is already held and no other thread can release it"
    ))
}

fn not_held(function: &str, at: u64) -> Stop {
    Stop::Refused(format!(
        "{function}, the lock at {at:#x} is not held that way"
    ))
}

fn initialize_lock(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let at = guest.int(0)?;
    write_pointer(guest, at, 0)?;
    DONE
}

fn acquire_exclusive(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (at, word) = lock_word(guest)?;
    if word != 0 {
        return Err(forever("AcquireSRWLockExclusive", at));
    }
    write_pointer(guest, at, EXCLUSIVE)?;
    DONE
}

fn try_exclusive(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (at, word) = lock_word(guest)?;
    if word != 0 {
        return FALSE;
    }
    write_pointer(guest, at, EXCLUSIVE)?;
    TRUE
}

fn release_exclusive(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (at, word) = lock_word(guest)?;
    if word != EXCLUSIVE {
        return Err(not_held("ReleaseSRWLockExclusive", at));
    }
    write_pointer(guest, at, 0)?;
    DONE
}

/// Takes the lock for one more reader, unless a writer has it.
fn share(guest: &mut dyn Guest) -> Result<(u64, bool), Stop> {
    let (at, word) = lock_word(guest)?;
    let next = if word == 0 {
        HOLDER + EXCLUSIVE
    } else if is_shared(word) {
        word.saturating_add(HOLDER)
    } else {
        return Ok((at, false));
    };
    write_pointer(guest, at, next)?;
    Ok((at, true))
}

fn acquire_shared(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    match share(guest)? {
        (_, true) => DONE,
        (at, false) => Err(forever("AcquireSRWLockShared", at)),
    }
}

fn try_shared(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    Ok(Value::Int(share(guest)?.1.into()))
}

fn release_shared(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (at, word) = lock_word(guest)?;
    if !is_shared(word) {
        return Err(not_held("ReleaseSRWLockShared", at));
    }
    let left = word - HOLDER;
    write_pointer(guest, at, if left == EXCLUSIVE { 0 } else { left })?;
    DONE
}

/// Replaces the `LONG` that the first argument points to with what `change` makes of it, and returns the old and the
/// new one.
fn interlocked(guest: &mut dyn Guest, change: impl FnOnce(u32) -> u32) -> Result<(u32, u32), Stop> {
    let at = guest.int(0)?;
    let old = read_dword(guest, at)?;
    let new = change(old);
    write_dword(guest, at, new)?;
    Ok((old, new))
}

fn increment(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    Ok(long(interlocked(guest, |value| value.wrapping_add(1))?.1))
}

fn decrement(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    Ok(long(interlocked(guest, |value| value.wrapping_sub(1))?.1))
}

fn exchange(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let value = dword_argument(guest, 1)?;
    Ok(long(interlocked(guest, |_| value)?.0))
}

fn exchange_add(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let value = dword_argument(guest, 1)?;
    Ok(long(interlocked(guest, |old| old.wrapping_add(value))?.0))
}

fn compare_exchange(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (value, expected) = (dword_argument(guest, 1)?, dword_argument(guest, 2)?);
    let change = |old| if old == expected { value } else { old };
    Ok(long(interlocked(guest, change)?.0))
}

/// `EncodePointer` and `DecodePointer`, whose secret is nothing here.
fn same_pointer(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    Ok(Value::Int(guest.int(0)?))
}

fn current_thread(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let at = field(guest, 0x24, 0x48)?;
    Ok(Value::Int(read_dword(guest, at)?.into()))
}

fn current_process(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let at = field(guest, 0x20, 0x40)?;
    Ok(Value::Int(read_dword(guest, at)?.into()))
}

/// `lstrlenA` and `lstrlenW` give 0 for NULL and for a string that can't be read.
fn lstrlen<const W: usize>(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let at = guest.int(0)?;
    if at == 0 {
        return DONE;
    }
    match memory::length::<W>(guest, at, u64::MAX) {
        Ok(length) => Ok(Value::Int(length)),
        Err(Stop::BadPointer(_)) => DONE,
        Err(stop) => Err(stop),
    }
}

/// `a * b / c`, rounded half away from zero. -1 for a division by zero, for a result that isn't within an `int` and
/// its negative, and for a product that isn't zero with the smallest `int` as `a` or `b`.
fn mul_div(guest: &mut dyn Guest, _: Crt) -> Result<Value, Stop> {
    let (a, b) = (dword_argument(guest, 0)?, dword_argument(guest, 1)?);
    let (a, b) = (i64::from(a as i32), i64::from(b as i32));
    let c = i64::from(dword_argument(guest, 2)? as i32);
    let product = a * b;
    let divisor = c.unsigned_abs();
    let magnitude = (product.unsigned_abs() + divisor / 2)
        .checked_div(divisor)
        .filter(|_| product == 0 || a != i64::from(i32::MIN) && b != i64::from(i32::MIN))
        .and_then(|magnitude| i32::try_from(magnitude).ok());
    let negative = (product < 0) != (c < 0);
    let result = magnitude.map_or(
        -1,
        |magnitude| {
            if negative { -magnitude } else { magnitude }
        },
    );
    Ok(long(result as u32))
}
