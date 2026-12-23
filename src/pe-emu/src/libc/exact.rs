//! The guest that the built-in functions see. A read or a write of a block fails as a whole, and this one tells the
//! first address that can't be used, which the start of the block can be far from.

use super::{Guest, Stop};

const PAGE: u64 = 0x1000;

pub(super) struct Exact<'a, 'b>(pub(super) &'a mut (dyn Guest + 'b));

/// Why `size` bytes at `at` can't be read, or written when `writing`, or `None` when they can.
pub(super) fn failure(guest: &dyn Guest, at: u64, size: u64, writing: bool) -> Option<Stop> {
    let end = at.saturating_add(size);
    let mut next = at;
    while next < end {
        match guest.can_write(next, 1) {
            Ok(None) | Err(_) => return Some(Stop::BadPointer(next)),
            Ok(Some(false)) if writing => {
                return Some(Stop::Refused(format!("{next:#x} is read-only")));
            }
            _ => {}
        }
        next = (next | (PAGE - 1)).checked_add(1)?;
    }
    None
}

impl Guest for Exact<'_, '_> {
    fn pointer_size(&self) -> usize {
        self.0.pointer_size()
    }

    fn read(&mut self, at: u64, into: &mut [u8]) -> Result<(), Stop> {
        let result = self.0.read(at, into);
        result.map_err(|stop| failure(self.0, at, into.len() as u64, false).unwrap_or(stop))
    }

    fn write(&mut self, at: u64, from: &[u8]) -> Result<(), Stop> {
        let result = self.0.write(at, from);
        result.map_err(|stop| failure(self.0, at, from.len() as u64, true).unwrap_or(stop))
    }

    fn alloc(&mut self, size: u64) -> Result<u64, Stop> {
        self.0.alloc(size)
    }

    fn can_write(&self, at: u64, size: u64) -> Result<Option<bool>, Stop> {
        self.0.can_write(at, size)
    }

    fn unlock(&mut self, at: u64, size: u64) -> Result<(), Stop> {
        self.0.unlock(at, size)
    }

    fn int(&mut self, index: usize) -> Result<u64, Stop> {
        self.0.int(index)
    }

    fn f32(&mut self, index: usize) -> Result<f32, Stop> {
        self.0.f32(index)
    }

    fn f64(&mut self, index: usize) -> Result<f64, Stop> {
        self.0.f64(index)
    }

    fn rest(&mut self, index: usize) -> Result<u64, Stop> {
        self.0.rest(index)
    }

    fn seed(&self) -> u64 {
        self.0.seed()
    }

    fn thread_block(&self) -> u64 {
        self.0.thread_block()
    }

    fn knows_thread_slots(&self) -> Result<(), Stop> {
        self.0.knows_thread_slots()
    }

    fn print_options(&mut self) -> Result<u64, Stop> {
        self.0.print_options()
    }

    fn rounding(&self) -> u8 {
        self.0.rounding()
    }

    fn call(&mut self, function: u64, args: &[u64]) -> Result<u64, Stop> {
        self.0.call(function, args)
    }
}
