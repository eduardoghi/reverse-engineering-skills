//! What the tables of `HashMap` and `HashSet` allocate.
//!
//! The standard library does not promise this layout. It is the one of the
//! `hashbrown` of the pinned toolchain, where `b` buckets of entries of `t`
//! bytes, aligned to 16 at most, take `t * b` rounded up to 16, then `b + 16`
//! bytes. The entries charged through here, or others of their size, have
//! counting allocator tests at every size up to 14,337, which fail if a
//! toolchain changes it.

use std::mem::size_of;

use crate::{Budget, Result};

/// The smallest capacity of a table that holds `entries`, for entries of 4
/// bytes or more.
fn capacity_for(entries: u64) -> u64 {
    match entries {
        0 => 0,
        1..=3 => 3,
        4..=7 => 7,
        8..=14 => 14,
        _ => (entries.saturating_mul(8) / 7)
            .checked_next_power_of_two()
            .map_or(u64::MAX, |buckets| buckets / 8 * 7),
    }
}

/// An upper bound of the bytes of the table of a `HashSet<T>`, or of a
/// `HashMap<K, V>` with `T` as `(K, V)`, that was asked to hold `entries` or
/// whose `capacity()` is `entries`. It counts the table only, not what an
/// entry owns. It does not hold for a table that removed entries, whose
/// `capacity()` may be below that of its buckets.
pub(crate) fn table_bytes<T>(entries: usize) -> u64 {
    // Smaller entries start at a larger table.
    const { assert!(size_of::<T>() >= 4, "entry below 4 bytes") };
    let capacity = capacity_for(entries as u64);
    if capacity == 0 {
        return 0;
    }
    // At least as many as the buckets of the table.
    let buckets = capacity.saturating_add(capacity / 7 + 1);
    (size_of::<T>() as u64 + 1)
        .saturating_mul(buckets)
        .saturating_add(32)
}

/// Charges the table that a map or set of `len` entries and `capacity`
/// allocates to take a key it does not hold, before it does. The old table
/// stays charged while both live. The caller makes sure the key is new, since
/// `insert` grows a full table even for a key it holds.
pub(crate) fn charge_growth<T>(budget: &mut Budget, len: usize, capacity: usize) -> Result<()> {
    if len == capacity {
        budget.reserve(table_bytes::<T>(len.saturating_add(1)))?;
    }
    Ok(())
}

/// Sizes that the counting allocator tests go up to.
#[cfg(test)]
pub(crate) const TESTED_ENTRIES: usize = 14_337;

/// Compares a `HashMap<K, V>`, or a set when `V` is `()`, with what is charged
/// for it, at every size up to [`TESTED_ENTRIES`], made at once and grown one
/// entry at a time.
#[cfg(test)]
pub(crate) fn assert_covers_every_size<K: Eq + std::hash::Hash, V>(
    entry: impl Fn(usize) -> (K, V),
) {
    use std::collections::HashMap;

    use crate::{Limits, test_alloc};

    for size in 1..=TESTED_ENTRIES {
        test_alloc::start();
        test_alloc::charge(table_bytes::<(K, V)>(size) as i64);
        let map = HashMap::<K, V>::with_capacity(size);
        let report = test_alloc::stop();
        assert!(report.worst_excess <= 0, "{size} {report:?}");
        // The capacity it reports gives the same table.
        assert_eq!(
            table_bytes::<(K, V)>(map.capacity()),
            table_bytes::<(K, V)>(size),
            "{size}"
        );
    }

    let entries: Vec<_> = (0..TESTED_ENTRIES).map(entry).collect();
    let mut budget = Budget::new(Limits {
        memory_bytes: u64::MAX,
        ..Limits::default()
    });
    let mut map = HashMap::new();
    for (at, (key, value)) in entries.into_iter().enumerate() {
        // Each step is compared alone, the old table being live already.
        test_alloc::start_following_budget();
        charge_growth::<(K, V)>(&mut budget, map.len(), map.capacity()).unwrap();
        map.insert(key, value);
        let report = test_alloc::stop();
        assert!(report.worst_excess <= 0, "{at} {report:?}");
    }
    assert_eq!(map.len(), TESTED_ENTRIES);
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;
    use std::rc::Rc;

    use super::{assert_covers_every_size, table_bytes};
    use crate::{Va, test_alloc};

    #[test]
    fn tables_of_odd_sizes_are_covered_at_every_size() {
        // The entries of a table round up to 16 bytes, which an entry of 5
        // bytes does not do by itself.
        assert_covers_every_size(|at| ((at as u32).to_le_bytes(), 0u8));
    }

    #[test]
    fn tables_of_addresses_are_covered_at_every_size() {
        assert_covers_every_size(|at| (at as u64, ()));
    }

    #[test]
    fn tables_of_names_are_covered_at_every_size() {
        assert_covers_every_size(|at| (format!("n{at}"), ()));
    }

    #[test]
    fn tables_of_borrowed_names_are_covered_at_every_size() {
        let names: Vec<_> = (0..super::TESTED_ENTRIES)
            .map(|at| &*format!("n{at}").leak())
            .collect();
        assert_covers_every_size(|at| (names[at], at));
        assert_covers_every_size(|at| (names[at], ()));
    }

    #[test]
    fn tables_of_shared_values_are_covered_at_every_size() {
        assert_covers_every_size(|at| (format!("n{at}"), Rc::new(Vec::<Va>::new())));
    }

    #[test]
    fn tables_of_lists_are_covered_at_every_size() {
        assert_covers_every_size(|at| (format!("n{at}"), Vec::<usize>::new()));
        assert_covers_every_size(|at| ((format!("c{at}"), String::new()), Vec::<usize>::new()));
    }

    #[test]
    fn a_copy_of_a_table_is_covered_by_the_capacity_of_its_source() {
        for size in [1, 3, 4, 7, 8, 14, 15, 28, 29, 1_000] {
            let set: HashSet<u64> = (0..size).collect();
            test_alloc::start();
            test_alloc::charge(table_bytes::<u64>(set.capacity()) as i64);
            let copy = set.clone();
            let report = test_alloc::stop();
            assert_eq!(copy.len(), set.len());
            assert!(report.worst_excess <= 0, "{size} {report:?}");
        }
    }
}
