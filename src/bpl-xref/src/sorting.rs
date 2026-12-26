//! The sort whose comparisons [`Budget::sort`] pays for.
//!
//! The sorts of the standard library promise no number of comparisons, and an
//! order made for them takes several times that charge. A merge of two halves
//! takes no more comparisons than the items that it joins, so `n` items take
//! at most `n * (log2(n) + 1)`, with the logarithm rounded down, in any order.

use std::cell::RefCell;
use std::convert::Infallible;

use crate::{Budget, Error, Result};

/// Half of the longest list that is sorted without memory of its own.
const ROOM: usize = 16;

/// Sorts `items` by `key`, keeping the order of the equal ones. The caller
/// paid with [`Budget::sort`], and a list that is not in order takes the
/// memory of half of it here.
pub(crate) fn sort_by_key<T: Copy, K: Ord>(
    items: &mut [T],
    budget: &mut Budget,
    key: impl Fn(&T) -> K,
) -> Result<()> {
    sort_with(
        items,
        |a, b| key(a) < key(b),
        |room, half| budget.allocate(room, half),
    )
}

/// [`sort_by_key`] for items that own memory, which moves each one once, with
/// four bytes more for each. A list of more than `u32::MAX` items is refused.
pub(crate) fn sort_moving_by_key<T, K: Ord>(
    items: &mut [T],
    budget: &mut Budget,
    key: impl Fn(&T) -> K,
) -> Result<()> {
    let count = u32::try_from(items.len()).map_err(|_| Error::Limit("items to sort"))?;
    let mut order = Vec::new();
    budget.allocate(&mut order, items.len())?;
    order.extend(0..count);
    sort_with(
        &mut order,
        |&a, &b| key(&items[a as usize]) < key(&items[b as usize]),
        |room, half| budget.allocate(room, half),
    )?;
    // Each place takes its item, and the one that was there goes to where it
    // came from, until the cycle closes.
    for first in 0..order.len() {
        let mut at = first;
        loop {
            let from = std::mem::replace(&mut order[at], at as u32) as usize;
            if from == first {
                break;
            }
            items.swap(at, from);
            at = from;
        }
    }
    Ok(())
}

/// Sorts `items`, keeping the order of those of which none is `less`, and pays
/// for each comparison before it is made, one unit and the `width` of the two.
/// What costs more to compare than a number is sorted so.
pub(crate) fn sort_paying<T: Copy>(
    items: &mut [T],
    budget: &mut Budget,
    width: impl Fn(&T, &T) -> u64,
    less: impl Fn(&T, &T) -> bool,
) -> Result<()> {
    let budget = RefCell::new(budget);
    let less = |a: &T, b: &T| {
        budget.borrow_mut().work(1 + width(a, b))?;
        Ok(less(a, b))
    };
    let grow = |room: &mut Vec<T>, half| budget.borrow_mut().allocate(room, half);
    sort_with_room(items, less, grow)
}

/// The bytes that [`sort_held`] takes to sort `count` items.
pub(crate) fn sort_room<T>(count: usize) -> u64 {
    if count <= 2 * ROOM + 1 {
        return 0;
    }
    ((count / 2) * size_of::<T>()) as u64
}

/// Sorts `items`, whose caller already holds [`sort_room`] for them.
pub(crate) fn sort_held<T: Copy + Ord>(items: &mut [T]) {
    sort_held_by_key(items, |&item| item);
}

/// [`sort_held`] by `key`, keeping the order of the equal ones. Returns the
/// comparisons made.
pub(crate) fn sort_held_by_key<T: Copy, K: Ord>(items: &mut [T], key: impl Fn(&T) -> K) -> u64 {
    let mut compared = 0;
    let less = |a: &T, b: &T| {
        compared += 1;
        key(a) < key(b)
    };
    let grow = |room: &mut Vec<T>, half| {
        room.reserve_exact(half);
        Ok(())
    };
    let Ok(()) = sort_with::<_, Infallible>(items, less, grow);
    compared
}

/// Sorts `items`, keeping the order of those of which none is `less`. `grow`
/// gives a vector the room that it asks for, at most once and only for a list
/// that is long and out of order. After an error the items are all there, in
/// some order.
pub(crate) fn sort_with<T: Copy, E>(
    items: &mut [T],
    mut less: impl FnMut(&T, &T) -> bool,
    grow: impl FnOnce(&mut Vec<T>, usize) -> std::result::Result<(), E>,
) -> std::result::Result<(), E> {
    sort_with_room(items, |a, b| Ok(less(a, b)), grow)
}

/// [`sort_with`] for a comparison that may be refused.
fn sort_with_room<T: Copy, E>(
    items: &mut [T],
    mut less: impl FnMut(&T, &T) -> std::result::Result<bool, E>,
    grow: impl FnOnce(&mut Vec<T>, usize) -> std::result::Result<(), E>,
) -> std::result::Result<(), E> {
    let Some(&any) = items.first() else {
        return Ok(());
    };
    let mut room = Room {
        small: [any; ROOM],
        large: Vec::new(),
        grow: Some(grow),
        most: items.len() / 2,
    };
    let mut less = |a: &T, b: &T| {
        crate::look();
        less(a, b)
    };
    sort_halves(items, &mut room, &mut less)
}

/// Where the first half of a merge waits.
struct Room<T, G> {
    small: [T; ROOM],
    large: Vec<T>,
    grow: Option<G>,
    /// The longest half.
    most: usize,
}

impl<T: Copy, G> Room<T, G> {
    fn keep<E>(&mut self, half: &[T]) -> std::result::Result<&[T], E>
    where
        G: FnOnce(&mut Vec<T>, usize) -> std::result::Result<(), E>,
    {
        if let Some(small) = self.small.get_mut(..half.len()) {
            small.copy_from_slice(half);
            return Ok(small);
        }
        if let Some(grow) = self.grow.take() {
            grow(&mut self.large, self.most)?;
        }
        self.large.clear();
        self.large.extend_from_slice(half);
        Ok(&self.large)
    }
}

/// Joining two halves takes one comparison to see whether they are in order,
/// and then at most one for each item but the last.
fn sort_halves<T: Copy, E, G>(
    items: &mut [T],
    room: &mut Room<T, G>,
    less: &mut impl FnMut(&T, &T) -> std::result::Result<bool, E>,
) -> std::result::Result<(), E>
where
    G: FnOnce(&mut Vec<T>, usize) -> std::result::Result<(), E>,
{
    let middle = items.len() / 2;
    if middle == 0 {
        return Ok(());
    }
    sort_halves(&mut items[..middle], room, less)?;
    sort_halves(&mut items[middle..], room, less)?;
    if !less(&items[middle], &items[middle - 1])? {
        return Ok(());
    }
    let first = room.keep(&items[..middle])?;
    let (mut left, mut right) = (0, middle);
    for at in 0..items.len() {
        if left == first.len() {
            break;
        }
        let after = right < items.len()
            && match less(&items[right], &first[left]) {
                Ok(after) => after,
                Err(error) => {
                    // What waits goes back to the places that are free.
                    items[at..right].copy_from_slice(&first[left..]);
                    return Err(error);
                }
            };
        if after {
            items[at] = items[right];
            right += 1;
        } else {
            items[at] = first[left];
            left += 1;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Limits, test_alloc};

    fn paid(items: usize) -> u64 {
        let mut budget = Budget::default();
        budget.sort(items).unwrap();
        budget.used().work
    }

    /// Sorts pairs by the first number and checks the order, that the equal
    /// ones keep theirs, the comparisons and the memory.
    fn check(keys: &[u32]) -> u64 {
        let list: Vec<(u32, usize)> = keys.iter().copied().zip(0..).collect();
        let mut expected = list.clone();
        expected.sort_by_key(|item| item.0);
        let mut found = list.clone();
        let mut budget = Budget::default();
        crate::LOOKED.set(0);
        test_alloc::start_following_budget();
        sort_by_key(&mut found, &mut budget, |item| item.0).unwrap();
        let report = test_alloc::stop();
        let looked = crate::LOOKED.get();
        assert!(looked <= paid(keys.len()), "{} {looked}", keys.len());
        assert_eq!(found, expected);
        assert_eq!(report.worst_excess.max(0), 0);
        let half = keys.len() / 2;
        let bytes = if half > ROOM && !keys.is_sorted() {
            assert!(budget.used().memory_bytes > 0);
            half * size_of::<(u32, usize)>()
        } else {
            0
        };
        assert!(budget.used().memory_bytes <= bytes as u64);

        let mut owned: Vec<(u32, Box<usize>)> =
            list.iter().map(|&(key, at)| (key, Box::new(at))).collect();
        crate::LOOKED.set(0);
        let before = budget.used().memory_bytes;
        sort_moving_by_key(&mut owned, &mut budget, |item| item.0).unwrap();
        assert!(crate::LOOKED.get() <= paid(keys.len()));
        assert!(budget.used().memory_bytes - before >= 4 * keys.len() as u64);
        assert!(
            owned
                .iter()
                .map(|(key, at)| (*key, **at))
                .eq(expected.iter().copied())
        );
        looked
    }

    fn permutations(rest: &mut Vec<u32>, taken: &mut Vec<u32>, visit: &mut impl FnMut(&[u32])) {
        if rest.is_empty() {
            return visit(taken);
        }
        for at in 0..rest.len() {
            let key = rest.remove(at);
            taken.push(key);
            permutations(rest, taken, visit);
            taken.pop();
            rest.insert(at, key);
        }
    }

    #[test]
    fn every_order_of_a_short_list_is_sorted_for_what_was_paid() {
        for count in 0..=7u32 {
            for keys in [
                (0..count).collect::<Vec<_>>(),
                (0..count).map(|at| at / 2).collect(),
            ] {
                permutations(&mut keys.clone(), &mut Vec::new(), &mut |keys| {
                    check(keys);
                });
            }
        }
    }

    #[test]
    fn long_lists_are_sorted_for_what_was_paid() {
        let mut seed = 1u32;
        let mut random = || {
            seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            seed >> 8
        };
        for count in [
            31u32, 32, 33, 34, 63, 64, 65, 127, 129, 1_000, 1_025, 20_000,
        ] {
            assert_eq!(check(&(0..count).collect::<Vec<_>>()), u64::from(count) - 1);
            check(&(0..count).rev().collect::<Vec<_>>());
            check(&(0..count).map(|_| random()).collect::<Vec<_>>());
            check(&(0..count).map(|_| random() % 5).collect::<Vec<_>>());
            check(&(0..count).map(|at| at * 7 % count).collect::<Vec<_>>());
        }
    }

    /// The order that takes the most comparisons, with the halves of each
    /// merge alternating to the end.
    #[test]
    fn the_worst_order_takes_no_more_than_what_was_paid() {
        fn worst(sorted: &[u32], out: &mut Vec<u32>) {
            if sorted.len() < 2 {
                return out.extend(sorted);
            }
            // The two largest items go to different halves.
            let first = sorted.len() / 2;
            let odd = usize::from(sorted.len() - 2 * first == 1);
            let half = |from: usize| -> Vec<u32> {
                let taken = sorted[odd..].iter().skip(from).step_by(2).copied();
                taken.collect()
            };
            let mut second = sorted[..odd].to_vec();
            second.extend(half(0));
            worst(&half(1), out);
            worst(&second, out);
        }
        for count in [2usize, 3, 5, 8, 33, 64, 100, 1_024, 5_000] {
            let sorted: Vec<u32> = (0..count as u32).collect();
            let mut keys = Vec::new();
            worst(&sorted, &mut keys);
            let looked = check(&keys);
            assert!(looked + count as u64 >= paid(count) * 3 / 4, "{count}");
        }
    }

    /// Each comparison is paid for before it is made, and a quota that ends in
    /// any of them leaves the items all there.
    #[test]
    fn a_sort_that_pays_as_it_goes_stops_before_what_it_cannot_pay() {
        let width = |a: &u32, b: &u32| u64::from(a.min(b) % 7);
        let list: Vec<u32> = (0..70).map(|at| at * 37 % 71).collect();
        let sort = |work| {
            let mut items = list.clone();
            let mut budget = Budget::new(Limits {
                work,
                ..Limits::default()
            });
            let compared = std::cell::Cell::new(0);
            let done = sort_paying(&mut items, &mut budget, width, |a, b| {
                compared.set(compared.get() + 1 + width(a, b));
                a < b
            });
            assert_eq!(budget.used().work, compared.get());
            (items, compared.get(), done.is_ok())
        };
        let (items, all, done) = sort(u64::MAX);
        assert!(done && items.is_sorted());
        for work in 0..=all {
            let (mut items, compared, done) = sort(work);
            assert!(compared <= work);
            assert_eq!(done, work == all);
            items.sort_unstable();
            assert!(items.is_sorted_by(|a, b| a < b) && items.len() == list.len());
        }
    }

    #[test]
    fn a_long_list_without_room_is_refused_with_its_items() {
        let mut items: Vec<u32> = (0..100).rev().collect();
        let mut budget = Budget::new(Limits {
            memory_bytes: 50 * 4 - 1,
            ..Limits::default()
        });
        let refused = sort_by_key(&mut items, &mut budget, |&item| item);
        assert!(matches!(refused, Err(Error::Limit("memory"))));
        items.sort_unstable();
        assert!(items.iter().copied().eq(0..100));
    }
}
