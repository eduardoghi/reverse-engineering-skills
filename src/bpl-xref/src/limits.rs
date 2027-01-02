use std::mem::size_of;

use crate::{Error, Result};

#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub file_bytes: u64,
    /// Bytes reserved for file I/O, including EOF checks.
    pub read_bytes: u64,
    pub memory_bytes: u64,
    pub work: u64,
}

impl Limits {
    /// Size-scaled limits for an analysis with a known aggregate input size.
    /// Absolute ceilings still apply to large inputs and to the entire session.
    pub fn for_input_bytes(total: u64) -> Self {
        let caps = Self::default();
        let scaled = |factor: u64, slack: u64, ceiling| {
            total
                .saturating_mul(factor)
                .saturating_add(slack)
                .min(ceiling)
        };
        Self {
            file_bytes: caps.file_bytes,
            read_bytes: scaled(1, 64 << 10, caps.read_bytes),
            memory_bytes: scaled(3, 16 << 20, caps.memory_bytes),
            work: scaled(24, 4 << 20, caps.work),
        }
    }

    /// Plan one budget from the declared sizes of all inputs. Opening inputs
    /// still charges the actual size and an EOF probe to the shared budget.
    pub fn for_inputs(sizes: impl IntoIterator<Item = u64>) -> Result<Self> {
        let caps = Self::default();
        let mut total = 0u64;
        let mut io = 0u64;
        for size in sizes {
            if size > caps.file_bytes {
                return Err(Error::Limit("file size"));
            }
            total = total.checked_add(size).ok_or(Error::Limit("file I/O"))?;
            io = io.checked_add(size + 1).ok_or(Error::Limit("file I/O"))?;
            if io > caps.read_bytes {
                return Err(Error::Limit("file I/O"));
            }
        }
        let mut limits = Self::for_input_bytes(total);
        limits.read_bytes = limits.read_bytes.max(io);
        Ok(limits)
    }
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            file_bytes: 256 << 20,
            read_bytes: 512 << 20,
            memory_bytes: 768 << 20,
            work: 2 << 30,
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counters {
    /// Bytes reserved for file I/O, including EOF checks.
    pub read_bytes: u64,
    pub memory_bytes: u64,
    pub work: u64,
}

impl Counters {
    pub(crate) fn add(&mut self, other: Self) {
        self.read_bytes = self.read_bytes.saturating_add(other.read_bytes);
        self.memory_bytes = self.memory_bytes.saturating_add(other.memory_bytes);
        self.work = self.work.saturating_add(other.work);
    }
}

/// A cumulative budget for one analysis. Charges are retained after failures and
/// after a buffer is released. Memory counts requested application-owned capacity.
pub struct Budget {
    limits: Limits,
    used: Counters,
}

impl Budget {
    pub fn new(limits: Limits) -> Self {
        Self {
            limits,
            used: Counters::default(),
        }
    }

    pub fn used(&self) -> Counters {
        self.used
    }

    pub fn remaining_work(&self) -> u64 {
        self.limits.work.saturating_sub(self.used.work)
    }

    pub fn remaining_memory(&self) -> u64 {
        self.limits
            .memory_bytes
            .saturating_sub(self.used.memory_bytes)
    }

    pub fn limits(&self) -> Limits {
        self.limits
    }

    /// A budget with what is left of this one, to count what a piece of work
    /// charges before this one pays it ([`Budget::charge_trial`]).
    pub(crate) fn trial(&self) -> Self {
        Self::of(Counters {
            read_bytes: 0,
            memory_bytes: self.remaining_memory(),
            work: self.remaining_work(),
        })
    }

    /// A budget with exactly `paid`, for work that was paid before.
    pub(crate) fn of(paid: Counters) -> Self {
        Self::new(Limits {
            file_bytes: u64::MAX,
            read_bytes: u64::MAX,
            memory_bytes: paid.memory_bytes,
            work: paid.work,
        })
    }

    /// Charges what `trial` counted, which fits since it was counted within
    /// what was left.
    pub(crate) fn charge_trial(&mut self, trial: &Self) -> Result<()> {
        self.work(trial.used.work)?;
        self.reserve(trial.used.memory_bytes)
    }

    pub(crate) fn check_file(&self, size: u64) -> Result<()> {
        if size > self.limits.file_bytes {
            return Err(Error::Limit("file size"));
        }
        Ok(())
    }

    pub(crate) fn reserve_io(&mut self, bytes: u64) -> Result<()> {
        charge(
            &mut self.used.read_bytes,
            bytes,
            self.limits.read_bytes,
            "file I/O",
        )
    }

    pub fn work(&mut self, units: u64) -> Result<()> {
        charge(&mut self.used.work, units, self.limits.work, "work")
    }

    /// Charges derived memory before a caller builds a buffer of that size.
    pub(crate) fn reserve(&mut self, bytes: u64) -> Result<()> {
        charge(
            &mut self.used.memory_bytes,
            bytes,
            self.limits.memory_bytes,
            "memory",
        )
    }

    pub(crate) fn sort(&mut self, entries: usize) -> Result<()> {
        let levels = entries.max(1).ilog2() + 1;
        let units = (entries as u64)
            .checked_mul(u64::from(levels))
            .ok_or(Error::Limit("work"))?;
        self.work(units)
    }

    pub(crate) fn allocate<T>(&mut self, vec: &mut Vec<T>, capacity: usize) -> Result<()> {
        if capacity <= vec.capacity() {
            return Ok(());
        }
        // Reallocation may hold both the previous and the new buffers.
        let bytes = capacity
            .checked_mul(size_of::<T>())
            .ok_or(Error::Limit("memory"))?;
        charge(
            &mut self.used.memory_bytes,
            bytes as u64,
            self.limits.memory_bytes,
            "memory",
        )?;
        vec.try_reserve_exact(capacity - vec.len())
            .map_err(|_| Error::Allocation)?;
        if vec.capacity() > capacity {
            let excess = (vec.capacity() - capacity)
                .checked_mul(size_of::<T>())
                .ok_or(Error::Limit("memory"))?;
            charge(
                &mut self.used.memory_bytes,
                excess as u64,
                self.limits.memory_bytes,
                "memory",
            )?;
        }
        Ok(())
    }

    pub(crate) fn push<T>(&mut self, vec: &mut Vec<T>, item: T) -> Result<()> {
        if vec.len() == vec.capacity() {
            let next = vec
                .capacity()
                .checked_mul(2)
                .ok_or(Error::Limit("memory"))?;
            self.allocate(vec, next.max(4))?;
        }
        vec.push(item);
        Ok(())
    }
}

impl Default for Budget {
    fn default() -> Self {
        Self::new(Limits::default())
    }
}

fn charge(used: &mut u64, units: u64, limit: u64, resource: &'static str) -> Result<()> {
    if units > limit - *used {
        return Err(Error::Limit(resource));
    }
    *used += units;
    #[cfg(test)]
    if resource == "memory" {
        crate::test_alloc::budget_charged(units);
    }
    Ok(())
}
