//! Refuses to open a process on a system that `pe-emu` doesn't know how to read one safely.

use std::convert::Infallible;
use std::ops::Range;

use super::{Hole, Module, Region};
use crate::{Error, Result};

/// Nothing can create it, so what comes after `open` never runs.
pub struct System(Infallible);

impl System {
    pub fn open(_: u32, _: &str) -> Result<Self> {
        Err(Error::Refused(
            "a process can only be read on 64-bit Windows and on Linux".into(),
        ))
    }

    pub fn regions(
        &self,
        _: u64,
    ) -> impl Iterator<Item = std::result::Result<Region, String>> + '_ {
        std::iter::from_fn(|| match self.0 {})
    }

    pub fn keep_regions<T>(&self, _: impl FnOnce() -> T) -> T {
        match self.0 {}
    }

    pub fn read(&self, _: u64, _: &mut [u8]) -> std::result::Result<Vec<Range<u64>>, Hole> {
        match self.0 {}
    }

    /// Wine keeps them as Windows does, in a block whose address the system doesn't know.
    pub fn thread_slots(&self, _: bool) -> std::result::Result<u64, &'static str> {
        Err("only Windows gives the address of the block of a process")
    }

    pub fn modules(&self, _: &dyn Fn() -> bool) -> Result<Vec<Module>> {
        match self.0 {}
    }

    pub fn ended(&self) -> bool {
        match self.0 {}
    }
}
