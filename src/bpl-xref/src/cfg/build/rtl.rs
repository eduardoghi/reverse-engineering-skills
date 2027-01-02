//! Identity of the Delphi RTL routines used by exception frames and calls.
//!
//! A routine is identified by the name of an export at its address, by the
//! name of the import behind a `jmp dword [slot]` thunk or a `call dword
//! [slot]`, or, without a name, by a byte signature measured on one generation
//! of the RTL. A signature never stands alone for a frame. The recognizer still
//! checks the whole frame form around the stub.
//!
//! The export names are resolved by the code index, and of an import name only
//! a window of bytes is read, so identifying a target costs the same whatever
//! the number and the length of the names.

use super::*;
pub(super) use crate::code_index::Routine;
use crate::code_index::{CodeIndex, routine_by_name};
use crate::symbols::{ImportTable, ImportTarget};

/// How a routine was identified.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum Evidence {
    Name,
    Signature,
}

/// Bytes at the start of a routine. `wildcards` lists `(offset, len)` spans
/// that hold relocated addresses or call displacements. Branches inside the
/// routine keep their displacements, so a routine of another RTL version does
/// not match.
struct Signature {
    routine: Routine,
    bytes: &'static [u8],
    wildcards: &'static [(usize, usize)],
}

/// Signatures measured on the executables of Inno Setup 5.5.8 to 7.1.1, built
/// with Delphi 2009, 10.3, 11 and 12. Every routine has the same bytes in those
/// generations. `HandleAutoException` was found only in Delphi 12 builds.
/// `DoneExcept` and `RaiseAgain` also have these bytes in the Delphi 5 runtime
/// package measured, whose routines are identified by name. Delphi 5
/// `HandleFinally` has the bytes of an internal Delphi 2009 routine with
/// another role, so it has no signature.
const SIGNATURES: [Signature; 8] = [
    Signature {
        routine: Routine::HandleFinally,
        bytes: &[
            0x8b, 0x44, 0x24, 0x04, 0xf7, 0x40, 0x04, 0x06, 0x00, 0x00, 0x00, 0x0f, 0x84, 0x8f,
            0x00, 0x00, 0x00, 0x53, 0x31, 0xdb, 0x56, 0x57, 0x55, 0x55, 0x68, 0x00, 0x00, 0x00,
            0x00, 0x64, 0xff, 0x33, 0x64, 0x89, 0x23, 0x64, 0x8b, 0x1b, 0x8b, 0x50, 0x18, 0x8b,
            0x48, 0x14, 0x53, 0x50, 0x52, 0x51, 0x8b, 0x7c, 0x24, 0x34,
        ],
        wildcards: &[(25, 4)],
    },
    Signature {
        routine: Routine::HandleAnyException,
        bytes: &[
            0x8b, 0x44, 0x24, 0x04, 0xf7, 0x40, 0x04, 0x06, 0x00, 0x00, 0x00, 0x0f, 0x85, 0x13,
            0x01, 0x00, 0x00, 0x81, 0x38, 0xde, 0xfa, 0xed, 0x0e, 0x8b, 0x50, 0x18, 0x8b, 0x48,
            0x14, 0x74, 0x6e, 0xfc, 0xe8, 0x00, 0x00, 0x00, 0x00, 0x8b, 0x15, 0x00, 0x00, 0x00,
            0x00, 0x85, 0xd2, 0x0f, 0x84, 0xf1, 0x00, 0x00, 0x00,
        ],
        wildcards: &[(33, 4), (39, 4)],
    },
    Signature {
        routine: Routine::HandleOnException,
        bytes: &[
            0x8b, 0x44, 0x24, 0x04, 0xf7, 0x40, 0x04, 0x06, 0x00, 0x00, 0x00, 0x0f, 0x85, 0x6f,
            0x01, 0x00, 0x00, 0x81, 0x38, 0xde, 0xfa, 0xed, 0x0e, 0x74, 0x1f, 0xfc, 0xe8, 0x00,
            0x00, 0x00, 0x00, 0x8b, 0x15, 0x00, 0x00, 0x00, 0x00, 0x85, 0xd2, 0x0f, 0x84, 0x53,
            0x01, 0x00, 0x00,
        ],
        wildcards: &[(27, 4), (33, 4)],
    },
    Signature {
        routine: Routine::HandleAutoException,
        bytes: &[
            0x8b, 0x44, 0x24, 0x04, 0xf7, 0x40, 0x04, 0x06, 0x00, 0x00, 0x00, 0x0f, 0x85, 0xab,
            0x00, 0x00, 0x00, 0x81, 0x38, 0xde, 0xfa, 0xed, 0x0e, 0xfc, 0xe8, 0x00, 0x00, 0x00,
            0x00, 0x74, 0x27, 0x80, 0x3d, 0x00, 0x00, 0x00, 0x00, 0x00, 0x76, 0x1e, 0x80, 0x3d,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x77, 0x15,
        ],
        wildcards: &[(25, 4), (33, 4), (42, 4)],
    },
    Signature {
        routine: Routine::DoneExcept,
        bytes: &[
            0xe8, 0x00, 0x00, 0x00, 0x00, 0x8b, 0x90, 0x00, 0x00, 0x00, 0x00, 0x8b, 0x0a, 0x89,
            0x88, 0x00, 0x00, 0x00, 0x00, 0x8b, 0x42, 0x08, 0xe8, 0x00, 0x00, 0x00, 0x00, 0x5a,
            0x8b, 0x64, 0x24, 0x2c, 0x31, 0xc0, 0x59, 0x64, 0x89, 0x08, 0x58, 0x5d, 0xe8, 0x00,
            0x00, 0x00, 0x00, 0xff, 0xe2,
        ],
        wildcards: &[(1, 4), (23, 4), (41, 4)],
    },
    Signature {
        routine: Routine::RaiseExcept,
        bytes: &[
            0x09, 0xc0, 0x75, 0x0a, 0xb8, 0xd8, 0x00, 0x00, 0x00, 0xe8, 0x00, 0x00, 0x00, 0x00,
            0x5a, 0x54, 0x55, 0x57, 0x56, 0x53, 0x50, 0x52, 0x89, 0xe0, 0x54, 0x6a, 0x07, 0x6a,
            0x01, 0x68, 0xde, 0xfa, 0xed, 0x0e, 0x52,
        ],
        wildcards: &[(10, 4)],
    },
    Signature {
        routine: Routine::RaiseAgain,
        bytes: &[
            0x8b, 0x44, 0x24, 0x30, 0xc7, 0x40, 0x04, 0x00, 0x00, 0x00, 0x00, 0xe8, 0x00, 0x00,
            0x00, 0x00, 0x8b, 0x90, 0x00, 0x00, 0x00, 0x00, 0x8b, 0x0a, 0x89, 0x88, 0x00, 0x00,
            0x00, 0x00, 0x8b, 0x42, 0x0c, 0x83, 0x60, 0x04, 0xfd, 0x81, 0x38, 0xde, 0xfa, 0xed,
            0x0e,
        ],
        wildcards: &[(7, 4), (12, 4)],
    },
    Signature {
        routine: Routine::TryFinallyExit,
        bytes: &[
            0x31, 0xd2, 0x8b, 0x4c, 0x24, 0x08, 0x8b, 0x44, 0x24, 0x04, 0x83, 0xc1, 0x05, 0x64,
            0x89, 0x02, 0xff, 0xd1, 0xc2, 0x0c, 0x00,
        ],
        wildcards: &[],
    },
];

impl Signature {
    fn matches(&self, bytes: &[u8]) -> bool {
        let Some(bytes) = bytes.get(..self.bytes.len()) else {
            return false;
        };
        bytes
            .iter()
            .zip(self.bytes)
            .enumerate()
            .all(|(offset, (&byte, &expected))| {
                byte == expected
                    || self
                        .wildcards
                        .iter()
                        .any(|&(start, len)| start <= offset && offset < start + len)
            })
    }
}

/// The routine imported through the slot at `slot`.
pub(super) fn routine_by_slot(imports: &ImportTable<'_>, slot: u32) -> Option<Routine> {
    match imports.by_slot(Rva(slot)) {
        Some((_, import)) => match import.target {
            ImportTarget::Name { name, .. } => routine_by_name(name),
            ImportTarget::Ordinal(_) => None,
        },
        None => None,
    }
}

/// Identifies the routine that starts at `rva`. An export name at the
/// address wins, the first in the order of the exports of the index,
/// then a `jmp dword [slot]` thunk to a named import, then a signature.
pub(super) fn identify(
    image: &PeView<'_>,
    index: &CodeIndex<'_>,
    imports: &ImportTable<'_>,
    rva: u32,
) -> Option<(Routine, Evidence)> {
    let va = image.image_base().0.checked_add(u64::from(rva))?;
    if let Some(routine) = index.routine_at(Va(va)) {
        return Some((routine, Evidence::Name));
    }
    let bytes = image.tail(Rva(rva)).ok()?;
    if let [0xff, 0x25, a, b, c, d, ..] = *bytes {
        let slot = image.va_to_rva(Va(u64::from(u32::from_le_bytes([a, b, c, d]))))?;
        return routine_by_slot(imports, slot.0).map(|routine| (routine, Evidence::Name));
    }
    SIGNATURES
        .iter()
        .find(|signature| signature.matches(bytes))
        .map(|signature| (signature.routine, Evidence::Signature))
}

/// The routine that starts at `rva`, as [`identify`] finds it.
pub(crate) fn routine_at(
    image: &PeView<'_>,
    index: &CodeIndex<'_>,
    imports: &ImportTable<'_>,
    rva: u32,
) -> Option<Routine> {
    identify(image, index, imports, rva).map(|(routine, _)| routine)
}

/// Mark of a call to an RTL routine with a known effect on the flow.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub(super) enum Mark {
    None,
    /// `push ebp` that starts the opening of an exception frame.
    FrameOpen,
    /// A call to `RaiseExcept` or `RaiseAgain`, which do not return.
    NoReturn,
    /// A call to `DoneExcept`, which ends an except or on handler.
    DoneExcept,
    /// A call to `TryFinallyExit`, which runs the innermost finally body.
    TryFinallyExit,
    /// A write to memory through `fs`, which links or unlinks an exception
    /// frame.
    FrameLink,
    /// A `ret` right before a stub that jumps to `HandleFinally`, the byte
    /// form of a finally terminal.
    FinallyReturn,
}

/// Mark of a call whose target or import slot was resolved.
pub(super) fn call_mark(
    image: &PeView<'_>,
    index: &CodeIndex<'_>,
    imports: &ImportTable<'_>,
    kind: CallKind,
    target: Option<u32>,
) -> Mark {
    let Some(target) = target else {
        return Mark::None;
    };
    let routine = match kind {
        CallKind::Local => identify(image, index, imports, target).map(|(routine, _)| routine),
        CallKind::ImportUnambiguous => routine_by_slot(imports, target),
        CallKind::ImportAmbiguous | CallKind::Unresolved(_) => None,
    };
    match routine {
        Some(Routine::RaiseExcept | Routine::RaiseAgain) => Mark::NoReturn,
        Some(Routine::DoneExcept) => Mark::DoneExcept,
        Some(Routine::TryFinallyExit) => Mark::TryFinallyExit,
        _ => Mark::None,
    }
}

/// Signature bytes of every routine at the start address it is placed at in
/// generated test text, `0x1600 + 0x40 * routine`.
#[cfg(test)]
pub(super) fn signatures() -> impl Iterator<Item = (u32, &'static [u8])> {
    SIGNATURES
        .iter()
        .map(|signature| (0x1600 + 0x40 * signature.routine as u32, signature.bytes))
}

#[cfg(test)]
#[allow(clippy::duplicate_mod)]
#[path = "../../../tests/support/locate_images.rs"]
mod locate_images;

#[cfg(test)]
mod tests {
    use super::*;

    use super::locate_images::{BASE, DATA_RVA, Pe, TEXT_RVA};
    use crate::Budget;
    use crate::code_index::NAME_WINDOW;

    #[test]
    fn signatures_differ_and_wildcards_fit() {
        for (position, signature) in SIGNATURES.iter().enumerate() {
            for &(start, len) in signature.wildcards {
                assert!(start + len <= signature.bytes.len());
            }
            for other in &SIGNATURES[position + 1..] {
                assert!(!signature.matches(other.bytes) && !other.matches(signature.bytes));
            }
        }
    }

    #[test]
    fn decorated_names_need_the_system_prefix_and_a_suffix() {
        assert_eq!(
            routine_by_name(b"@System@@HandleFinally$qqrv"),
            Some(Routine::HandleFinally)
        );
        assert_eq!(routine_by_name(b"@System@@HandleFinallyX$qqrv"), None);
        assert_eq!(routine_by_name(b"@System@@HandleFinally"), None);
        assert_eq!(routine_by_name(b"@Sysutils@@RaiseExcept$qqrv"), None);
    }

    /// The identification of the target at `rva` of `pe`, and the looks it
    /// made, at the table of the index, the sections of the image, the slots
    /// of the imports and the bytes of names.
    fn identified(pe: &Pe, rva: u32) -> (Option<(Routine, Evidence)>, u64) {
        let data = pe.build();
        let mut budget = Budget::default();
        let image = PeView::parse(&data, &mut budget).unwrap();
        let exports = crate::symbols::ExportTable::parse(&image, &mut budget).unwrap();
        let imports = ImportTable::parse(&image, &mut budget).unwrap();
        let classes = crate::ClassIndex::discover(&image, &mut budget).unwrap();
        let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
        crate::LOOKED.with(|looked| looked.set(0));
        let found = identify(&image, &index, &imports, rva);
        (found, crate::LOOKED.with(std::cell::Cell::get))
    }

    /// The names at the target of a call are resolved by the index, so an
    /// identification reads none of them, whatever their number.
    #[test]
    fn an_identification_reads_no_export_name() {
        for routine in [None, Some(Routine::DoneExcept)] {
            let counts: Vec<u64> = [1u32, 40]
                .into_iter()
                .map(|aliases| {
                    let mut pe = Pe::new();
                    pe.code(TEXT_RVA, &[0xc3]);
                    for alias in 0..aliases {
                        pe.export(&format!("@System@@Zzzz{alias:03}$qqrv"), TEXT_RVA);
                    }
                    if routine.is_some() {
                        pe.export("@System@@DoneExcept$qqrv", TEXT_RVA);
                    }
                    let (found, count) = identified(&pe, TEXT_RVA);
                    assert_eq!(found, routine.map(|routine| (routine, Evidence::Name)));
                    count
                })
                .collect();
            assert_eq!(counts[0], counts[1], "{routine:?}");
            // the searches of the sections of the image
            assert!(counts[1] <= 8, "{counts:?}");
        }
    }

    /// The one name read for a call, that of an import, is read up to the
    /// window.
    #[test]
    fn a_long_import_name_is_read_up_to_the_window() {
        let counts: Vec<u64> = [40usize, 1500]
            .into_iter()
            .map(|len| {
                let mut pe = Pe::new();
                let slot = DATA_RVA + 0x20;
                pe.import = Some((format!("@System@@{}", "a".repeat(len)), slot));
                let mut thunk = vec![0xff, 0x25];
                thunk.extend_from_slice(&(BASE as u32 + slot).to_le_bytes());
                pe.code(TEXT_RVA, &thunk);
                let (found, count) = identified(&pe, TEXT_RVA);
                assert_eq!(found, None);
                count
            })
            .collect();
        assert_eq!(counts[0], counts[1]);
        // the window of the name and the searches of the slot and the sections
        assert!(counts[1] <= NAME_WINDOW as u64 + 8, "{counts:?}");
    }
}
