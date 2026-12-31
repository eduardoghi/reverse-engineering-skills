//! Counting allocator of the unit tests. It compares, at every allocation and
//! reallocation of the current thread, the heap requested since a probe
//! started with the bytes the budgets had charged for live memory by then.
//!
//! The library mirrors its charges with [`charge`] in test builds, and every
//! release is also an event, so a release before the destruction of the
//! memory it covered shows as heap above the charge. A
//! reallocation counts the old and the new buffer together, since both are
//! live while the contents are copied. Sizes are the requested layouts, so
//! allocator rounding is outside the comparison.

#![allow(unsafe_code)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::panic::Location;

struct Counting;

#[global_allocator]
static ALLOCATOR: Counting = Counting;

thread_local! {
    static LIVE: Cell<i64> = const { Cell::new(0) };
    static CHARGED: Cell<i64> = const { Cell::new(0) };
    static ACTIVE: Cell<bool> = const { Cell::new(false) };
    static BASE_LIVE: Cell<i64> = const { Cell::new(0) };
    static BASE_CHARGED: Cell<i64> = const { Cell::new(0) };
    static EVENTS: Cell<u64> = const { Cell::new(0) };
    static REALLOCS: Cell<u64> = const { Cell::new(0) };
    static PEAK_REAL: Cell<i64> = const { Cell::new(0) };
    static WORST: Cell<i64> = const { Cell::new(i64::MIN) };
    static WORST_SIZE: Cell<i64> = const { Cell::new(0) };
    static WORST_SITE: Cell<Option<&'static Location<'static>>> = const { Cell::new(None) };
    static LAST_SITE: Cell<Option<&'static Location<'static>>> = const { Cell::new(None) };
    static FINISH_ACTIVE: Cell<bool> = const { Cell::new(false) };
    static FINISH_BASE: Cell<i64> = const { Cell::new(0) };
    static FINISH_PEAK: Cell<i64> = const { Cell::new(0) };
    static FOLLOW_BUDGET: Cell<bool> = const { Cell::new(false) };
}

/// Starts measuring the real heap peak of one `finish` above the heap at its
/// start, independently of a probe.
pub(crate) fn finish_begin() {
    FINISH_BASE.set(LIVE.get());
    FINISH_PEAK.set(0);
    FINISH_ACTIVE.set(true);
}

/// Ends the measurement of `finish_begin` and returns the peak.
pub(crate) fn finish_end() -> i64 {
    FINISH_ACTIVE.set(false);
    FINISH_PEAK.get()
}

fn observe(requested: i64) {
    observe_at(requested, None);
}

fn observe_at(requested: i64, site: Option<&'static Location<'static>>) {
    let _ = FINISH_ACTIVE.try_with(|active| {
        if active.get() {
            let real = LIVE.get() - FINISH_BASE.get() + requested;
            FINISH_PEAK.set(FINISH_PEAK.get().max(real));
        }
    });
    let _ = ACTIVE.try_with(|active| {
        if !active.get() {
            return;
        }
        let real = LIVE.get() - BASE_LIVE.get() + requested;
        let charged = CHARGED.get() - BASE_CHARGED.get();
        EVENTS.set(EVENTS.get() + 1);
        PEAK_REAL.set(PEAK_REAL.get().max(real));
        if real - charged > WORST.get() {
            WORST.set(real - charged);
            WORST_SIZE.set(requested);
            WORST_SITE.set(site.or(LAST_SITE.get()));
        }
    });
}

fn add_live(bytes: i64) {
    let _ = LIVE.try_with(|live| live.set(live.get() + bytes));
}

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        observe(layout.size() as i64);
        let pointer = unsafe { System.alloc(layout) };
        if !pointer.is_null() {
            add_live(layout.size() as i64);
        }
        pointer
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        observe(layout.size() as i64);
        let pointer = unsafe { System.alloc_zeroed(layout) };
        if !pointer.is_null() {
            add_live(layout.size() as i64);
        }
        pointer
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        unsafe { System.dealloc(pointer, layout) };
        add_live(-(layout.size() as i64));
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let _ = REALLOCS.try_with(|reallocs| reallocs.set(reallocs.get() + 1));
        observe(new_size as i64);
        let result = unsafe { System.realloc(pointer, layout, new_size) };
        if !result.is_null() {
            add_live(new_size as i64 - layout.size() as i64);
        }
        result
    }
}

/// Mirrors a charge (positive) or a release (negative) of live memory.
#[track_caller]
pub(crate) fn charge(bytes: i64) {
    let _ = CHARGED.try_with(|charged| charged.set(charged.get() + bytes));
    let caller = Location::caller();
    if bytes > 0 {
        let _ = LAST_SITE.try_with(|site| site.set(Some(caller)));
    } else {
        // A release must follow the destruction of what it covered, so the
        // heap still fits the lowered charge.
        observe_at(0, Some(caller));
    }
}

/// Result of one probe.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Report {
    /// Largest heap requested above the charged bytes at one event. Zero or
    /// less means every event was covered.
    pub worst_excess: i64,
    pub worst_size: i64,
    pub worst_site: Option<&'static Location<'static>>,
    pub events: u64,
    pub reallocs: u64,
    pub peak_real: i64,
}

/// [`start`], mirroring too the memory that each [`crate::Budget`] of this
/// thread charges until [`stop`].
pub(crate) fn start_following_budget() {
    start();
    FOLLOW_BUDGET.set(true);
}

/// Called by `Budget` for every memory charge it accepts.
pub(crate) fn budget_charged(bytes: u64) {
    if FOLLOW_BUDGET.try_with(Cell::get).unwrap_or(false) {
        charge(bytes as i64);
    }
}

/// Starts comparing the heap of this thread with the mirrored charges.
pub(crate) fn start() {
    BASE_LIVE.set(LIVE.get());
    BASE_CHARGED.set(CHARGED.get());
    EVENTS.set(0);
    REALLOCS.set(0);
    PEAK_REAL.set(0);
    WORST.set(i64::MIN);
    WORST_SIZE.set(0);
    WORST_SITE.set(None);
    ACTIVE.set(true);
}

pub(crate) fn stop() -> Report {
    FOLLOW_BUDGET.set(false);
    ACTIVE.set(false);
    Report {
        worst_excess: if EVENTS.get() == 0 { 0 } else { WORST.get() },
        worst_size: WORST_SIZE.get(),
        worst_site: WORST_SITE.get(),
        events: EVENTS.get(),
        reallocs: REALLOCS.get(),
        peak_real: PEAK_REAL.get(),
    }
}
