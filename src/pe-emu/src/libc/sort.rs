//! `qsort` and `bsearch`, which call a comparator of the program.
//!
//! The `qsort` of Microsoft is not stable, and programs come to rely on the order it leaves equal elements in. The
//! comparisons and swaps here are the ones that `msvcrt.dll` and `ucrtbase.dll` make, in their order, as seen from a
//! comparator. No comparator, however inconsistent, takes an element outside of the array or keeps the sort going
//! for ever.

use super::memory::{BLOCK, offset, word};
use super::{Crt, Guest, Stop, Value};

/// The most elements and bytes `qsort` takes on, and the most comparisons it makes.
const MAX_ELEMENTS: u64 = 1 << 18;
const MAX_ARRAY: u64 = 64 << 20;
const MAX_COMPARISONS: u64 = 1 << 23;
/// Parts of up to this many elements are sorted by selection.
const SMALL: i64 = 8;

/// Whether the runtime does anything with these arguments. `msvcrt.dll` ignores the invalid ones, and the runtimes
/// after it end the program.
fn accepted(
    crt: Crt,
    function: &str,
    base: u64,
    count: u64,
    width: u64,
    compare: u64,
) -> Result<bool, Stop> {
    let reason = if width == 0 {
        "the element size is 0"
    } else if base == 0 && count != 0 {
        "the array is NULL"
    } else if compare == 0 {
        "the comparator is NULL"
    } else {
        return Ok(true);
    };
    match crt {
        Crt::Msvcrt => Ok(false),
        _ => Err(Stop::Refused(format!("{function}, {reason}"))),
    }
}

/// The result of a comparator, which is a 32 bit `int` also on x64.
fn compare(guest: &mut dyn Guest, function: u64, first: u64, second: u64) -> Result<i32, Stop> {
    Ok(guest.call(function, &[first, second])? as u32 as i32)
}

/// The array that `qsort` sorts, whose elements it names by their index.
struct Array<'a> {
    guest: &'a mut dyn Guest,
    base: u64,
    width: u64,
    compare: u64,
    comparisons: u64,
}

impl Array<'_> {
    fn element(&self, index: i64) -> Result<u64, Stop> {
        offset(self.base, (index as u64).wrapping_mul(self.width))
    }

    fn order(&mut self, first: i64, second: i64) -> Result<i32, Stop> {
        self.comparisons += 1;
        if self.comparisons > MAX_COMPARISONS {
            return Err(Stop::Refused(format!(
                "qsort made {MAX_COMPARISONS} comparisons and was not done"
            )));
        }
        let (first, second) = (self.element(first)?, self.element(second)?);
        compare(self.guest, self.compare, first, second)
    }

    fn swap(&mut self, first: i64, second: i64) -> Result<(), Stop> {
        if first == second {
            return Ok(());
        }
        let (first, second) = (self.element(first)?, self.element(second)?);
        let (mut here, mut there) = ([0; BLOCK], [0; BLOCK]);
        let mut done = 0;
        while done < self.width {
            let length = (self.width - done).min(BLOCK as u64) as usize;
            let here = here.get_mut(..length).unwrap_or_default();
            let there = there.get_mut(..length).unwrap_or_default();
            let (a, b) = (offset(first, done)?, offset(second, done)?);
            self.guest.read(a, here)?;
            self.guest.read(b, there)?;
            self.guest.write(a, there)?;
            self.guest.write(b, here)?;
            done += length as u64;
        }
        Ok(())
    }

    /// Takes the largest element of what is left to the end of it, one after the other.
    fn selection(&mut self, low: i64, high: i64) -> Result<(), Stop> {
        for last in (low + 1..=high).rev() {
            let mut largest = low;
            for index in low + 1..=last {
                if self.order(index, largest)? > 0 {
                    largest = index;
                }
            }
            self.swap(largest, last)?;
        }
        Ok(())
    }

    /// A quicksort whose pivot is the median of the first, middle and last elements. The pivot stays in the array
    /// and is followed when it moves.
    fn sort(&mut self, count: i64) -> Result<(), Stop> {
        let mut pending = vec![(0, count - 1)];
        while let Some((low, high)) = pending.pop() {
            if high - low < SMALL {
                self.selection(low, high)?;
                continue;
            }
            let mut pivot = low + (high - low + 1) / 2;
            for (first, second) in [(low, pivot), (low, high), (pivot, high)] {
                if self.order(first, second)? > 0 {
                    self.swap(first, second)?;
                }
            }
            let (mut up, mut down) = (low, high);
            loop {
                if pivot > up {
                    up += 1;
                    while up < pivot && self.order(up, pivot)? <= 0 {
                        up += 1;
                    }
                }
                if pivot <= up {
                    up += 1;
                    while up <= high && self.order(up, pivot)? <= 0 {
                        up += 1;
                    }
                }
                down -= 1;
                while down > pivot && self.order(down, pivot)? > 0 {
                    down -= 1;
                }
                if down < up {
                    break;
                }
                self.swap(up, down)?;
                if pivot == down {
                    pivot = up;
                }
            }
            // The elements equal to the pivot that touch the lower part are already in place
            down += 1;
            if pivot < down {
                down -= 1;
                while down > pivot && self.order(down, pivot)? == 0 {
                    down -= 1;
                }
            }
            if pivot >= down {
                down -= 1;
                while down > low && self.order(down, pivot)? == 0 {
                    down -= 1;
                }
            }
            // The larger part waits and the smaller one goes first, so little ever waits
            let (lower, upper) = ((low, down), (up, high));
            let parts = if down - low >= high - up {
                [lower, upper]
            } else {
                [upper, lower]
            };
            pending.extend(parts.into_iter().filter(|(low, high)| low < high));
        }
        Ok(())
    }
}

pub(super) fn qsort(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    let (base, count) = (word(guest, 0)?, word(guest, 1)?);
    let (width, function) = (word(guest, 2)?, word(guest, 3)?);
    if !accepted(crt, "qsort", base, count, width, function)? || count < 2 {
        return Ok(Value::Int(0));
    }
    let size = count
        .checked_mul(width)
        .filter(|&size| size <= MAX_ARRAY && count <= MAX_ELEMENTS);
    let Some(size) = size else {
        return Err(Stop::Refused(format!(
            "qsort of {count} elements of {width} bytes is too large"
        )));
    };
    // The far end has to be there before the program runs a single comparison
    guest.read(offset(base, size - 1)?, &mut [0])?;
    let mut array = Array {
        guest,
        base,
        width,
        compare: function,
        comparisons: 0,
    };
    array.sort(count as i64)?;
    Ok(Value::Int(0))
}

/// Looks only at the elements it asks about, so it takes any count.
pub(super) fn bsearch(guest: &mut dyn Guest, crt: Crt) -> Result<Value, Stop> {
    let (key, base, count) = (word(guest, 0)?, word(guest, 1)?, word(guest, 2)?);
    let (width, function) = (word(guest, 3)?, word(guest, 4)?);
    if !accepted(crt, "bsearch", base, count, width, function)? {
        return Ok(Value::Int(0));
    }
    let element = |index: i128| {
        let at = u64::try_from(index)
            .ok()
            .and_then(|index| index.checked_mul(width));
        offset(base, at.ok_or(Stop::BadPointer(base))?)
    };
    let (mut low, mut high, mut left) = (0i128, i128::from(count) - 1, i128::from(count));
    while low <= high {
        let half = left / 2;
        if half > 0 {
            let odd = left % 2 != 0;
            let middle = low + if odd { half } else { half - 1 };
            let at = element(middle)?;
            let result = compare(guest, function, key, at)?;
            if result == 0 {
                return Ok(Value::Int(at));
            }
            if result < 0 {
                high = middle - 1;
                left = if odd { half } else { half - 1 };
            } else {
                low = middle + 1;
                left = half;
            }
        } else if left > 0 {
            let at = element(low)?;
            let found = compare(guest, function, key, at)? == 0;
            return Ok(Value::Int(if found { at } else { 0 }));
        } else {
            break;
        }
    }
    Ok(Value::Int(0))
}
