//! Names of the RTL routines that exception frames and their exits use.
//!
//! The code index resolves the export names once and keeps one routine per
//! address, so the identification of a call target does not depend on how many
//! names it has nor on how long they are.

use super::budgeted_sort;
use crate::{Budget, Result, Va};

/// RTL routines that exception frames and their exits use.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Routine {
    HandleFinally,
    HandleAnyException,
    HandleOnException,
    HandleAutoException,
    DoneExcept,
    RaiseExcept,
    RaiseAgain,
    TryFinallyExit,
}

/// Decorated names of the Delphi 5 packages measured, `@System@@<name>$...`.
const NAMES: [(&[u8], Routine); 8] = [
    (b"HandleFinally", Routine::HandleFinally),
    (b"HandleAnyException", Routine::HandleAnyException),
    (b"HandleOnException", Routine::HandleOnException),
    (b"HandleAutoException", Routine::HandleAutoException),
    (b"DoneExcept", Routine::DoneExcept),
    (b"RaiseExcept", Routine::RaiseExcept),
    (b"RaiseAgain", Routine::RaiseAgain),
    (b"TryFinallyExit", Routine::TryFinallyExit),
];

/// Start of the decorated name of every routine.
const PREFIX: &[u8] = b"@System@@";

/// Bytes after `PREFIX` that hold the longest name of `NAMES` and its `$`.
pub(crate) const NAME_WINDOW: usize = "HandleAutoException$".len();

/// An export named after a routine, with its address.
pub(super) type RoutineExport<'a> = (Va, &'a [u8], Routine);

/// The routine of a decorated name `@System@@<name>$...`. At most
/// `NAME_WINDOW` bytes after the prefix are read, so the cost does not grow
/// with the name. A `$` further on would end a name longer than any known one.
pub(crate) fn routine_by_name(name: &[u8]) -> Option<Routine> {
    let rest = name.strip_prefix(PREFIX)?;
    let rest = &rest[..rest.len().min(NAME_WINDOW)];
    let end = rest.iter().position(|&byte| {
        crate::look();
        byte == b'$'
    })?;
    NAMES
        .iter()
        .find(|(known, _)| *known == &rest[..end])
        .map(|&(_, routine)| routine)
}

/// [`routine_by_name`] for the index. A name with the prefix is charged before
/// it is read further, one unit per byte of the window and one per routine
/// compared with it. The prefix is part of the unit per byte that the index
/// charges for every name.
pub(super) fn charged_routine_by_name(name: &[u8], budget: &mut Budget) -> Result<Option<Routine>> {
    let Some(rest) = name.strip_prefix(PREFIX) else {
        return Ok(None);
    };
    budget.work((rest.len().min(NAME_WINDOW) + NAMES.len()) as u64)?;
    Ok(routine_by_name(name))
}

/// Keeps the export with the smallest name at each address, the one that a
/// search of the exports, ordered by address and name, would find first.
pub(super) fn first_per_address(
    routines: &mut Vec<RoutineExport<'_>>,
    budget: &mut Budget,
) -> Result<()> {
    budgeted_sort(
        routines,
        budget,
        |a, b| (a.1.len().min(b.1.len()) + 1) as u64,
        |a, b| (a.0.0, a.1).cmp(&(b.0.0, b.1)),
    )?;
    budget.work(routines.len() as u64)?;
    routines.dedup_by_key(|&mut (va, _, _)| va);
    Ok(())
}

/// The routine of `va` in a table that [`first_per_address`] left, by one
/// binary search.
pub(super) fn find(routines: &[RoutineExport<'_>], va: Va) -> Option<Routine> {
    let at = routines
        .binary_search_by_key(&va.0, |&(key, _, _)| {
            crate::look();
            key.0
        })
        .ok()?;
    Some(routines[at].2)
}

#[cfg(test)]
#[allow(clippy::duplicate_mod)]
#[path = "../../tests/support/locate_images.rs"]
mod locate_images;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ClassIndex, CodeIndex, ExportTable, ImportTable, Limits, PeView};

    use super::locate_images::{BASE, Pe, TEXT_RVA};

    /// Result of `run` and the looks it made.
    fn looked<T>(run: impl FnOnce() -> T) -> (T, u64) {
        crate::LOOKED.with(|looked| looked.set(0));
        let value = run();
        (value, crate::LOOKED.with(std::cell::Cell::get))
    }

    /// The whole name read up to its first `$`.
    fn whole(name: &[u8]) -> Option<Routine> {
        let rest = name.strip_prefix(PREFIX)?;
        let end = rest.iter().position(|&byte| byte == b'$')?;
        NAMES
            .iter()
            .find(|(known, _)| *known == &rest[..end])
            .map(|&(_, routine)| routine)
    }

    #[test]
    fn the_window_gives_the_answer_of_the_whole_name() {
        let mut stems: Vec<Vec<u8>> = vec![Vec::new()];
        for (known, _) in NAMES {
            assert!(known.len() < NAME_WINDOW && !known.contains(&b'$'));
            stems.push(known.to_vec());
            stems.push(known[..known.len() - 1].to_vec());
            stems.push([known, b"X"].concat());
        }
        stems.extend((1..3 * NAME_WINDOW).map(|len| vec![b'a'; len]));
        let mut known = 0;
        for stem in &stems {
            for tail in [&b""[..], b"$", b"$qqrv", b"X$qqrv"] {
                let name = [PREFIX, stem, tail].concat();
                assert_eq!(routine_by_name(&name), whole(&name), "{name:?}");
                known += usize::from(whole(&name).is_some());
            }
        }
        assert_eq!(known, 2 * NAMES.len());
    }

    /// A prefixed name is paid before it is read, by the bytes of the window
    /// and the routines compared, and one unit less refuses without a look.
    #[test]
    fn a_prefixed_name_is_charged_before_it_is_read() {
        let long = [PREFIX, &[b'a'; 4000]].concat();
        for (name, units) in [
            (&b"@System@@RaiseExcept$qqrv"[..], 16 + NAMES.len()),
            (&long, NAME_WINDOW + NAMES.len()),
            (b"@System@@", NAMES.len()),
            (b"@Systex@@RaiseExcept$qqrv", 0),
        ] {
            let mut budget = Budget::default();
            let (_, read) = looked(|| charged_routine_by_name(name, &mut budget).unwrap());
            assert_eq!(budget.used().work, units as u64);
            assert!(read <= NAME_WINDOW as u64, "{read}");
            if units == 0 {
                continue;
            }
            let mut budget = Budget::new(Limits {
                work: units as u64 - 1,
                ..Limits::default()
            });
            let (refused, read) = looked(|| charged_routine_by_name(name, &mut budget));
            assert!(refused.is_err());
            assert_eq!(read, 0);
        }
    }

    /// `count` exports of the same routine, at one address each `apart` bytes,
    /// in descending order of address and name.
    fn routine_exports(names: &[Vec<u8>], apart: u64) -> Vec<RoutineExport<'_>> {
        names
            .iter()
            .enumerate()
            .rev()
            .map(|(at, name)| (Va(apart * at as u64), name.as_slice(), Routine::DoneExcept))
            .collect()
    }

    /// The table charges its sort and then one unit per entry, before the
    /// entries are dropped, and a lookup is one binary search of it.
    #[test]
    fn the_routine_table_charges_its_work_and_is_searched_in_log_steps() {
        for count in [16usize, 4096] {
            let names: Vec<Vec<u8>> = (0..count)
                .map(|at| format!("@System@@DoneExcept${at:05}").into_bytes())
                .collect();
            for (apart, kept) in [(0, 1), (16, count)] {
                let mut routines = routine_exports(&names, apart);
                let mut sorting = Budget::default();
                budgeted_sort(
                    &mut routines.clone(),
                    &mut sorting,
                    |a, b| (a.1.len().min(b.1.len()) + 1) as u64,
                    |a, b| (a.0.0, a.1).cmp(&(b.0.0, b.1)),
                )
                .unwrap();
                let mut budget = Budget::default();
                first_per_address(&mut routines, &mut budget).unwrap();
                assert_eq!(budget.used().work, sorting.used().work + count as u64);
                assert_eq!(routines.len(), kept);
                assert_eq!(routines[0].1, names[0]);
                let (found, read) = looked(|| find(&routines, Va(apart * (kept as u64 - 1))));
                assert_eq!(found, Some(Routine::DoneExcept));
                assert!(read <= u64::from(kept.ilog2()) + 2, "{kept}: {read}");
            }
        }
    }

    /// At every address the index answers as a search of all its exports, in
    /// their order, for the first one named after a routine.
    #[test]
    fn the_routine_of_an_address_is_that_of_its_first_routine_export() {
        let names = [
            "@System@@RaiseExcept$qqrv",
            "@System@@DoneExcept$qqrv",
            "@System@@HandleFinally$qqrv",
            "@System@@Aaa$qqrv",
            "@System@@TryFinallyExit$qqrv",
            "@Aaa@@RaiseAgain$qqrv",
            "@System@@RaiseAgain@",
            "Plain",
        ];
        let mut pe = Pe::new();
        let mut at = 0;
        // every ordered pair of names at its own address
        for first in names {
            for second in names {
                let rva = TEXT_RVA + 4 * at;
                pe.code(rva, &[0xc3]);
                pe.export(first, rva);
                pe.export(second, rva);
                at += 1;
                if at == 16 {
                    check(&pe);
                    pe = Pe::new();
                    at = 0;
                }
            }
        }
        check(&pe);
    }

    fn check(pe: &Pe) {
        let data = pe.build();
        let mut budget = Budget::default();
        let image = PeView::parse(&data, &mut budget).unwrap();
        let exports = ExportTable::parse(&image, &mut budget).unwrap();
        let imports = ImportTable::parse(&image, &mut budget).unwrap();
        let classes = ClassIndex::discover(&image, &mut budget).unwrap();
        let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
        assert_eq!(index.exports().len(), pe.exports.len());
        for rva in (TEXT_RVA..TEXT_RVA + 68).step_by(2) {
            let va = Va(BASE + u64::from(rva));
            let searched = index
                .exports()
                .iter()
                .filter(|export| export.va == va)
                .find_map(|export| whole(export.name));
            assert_eq!(index.routine_at(va), searched, "{va:?}");
        }
    }
}
