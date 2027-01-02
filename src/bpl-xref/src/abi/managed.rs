//! The routines of the RTL that clear, initialize or copy strings, interfaces and the like, by
//! their names, and the size of the types that they take.
//!
//! The compiler calls them with the address of a variable in EAX. The name says how much one
//! takes, and the record of the type, in EDX or in ECX, says it for the others.

use crate::dataflow::frame::cleanup::{Extent, Managed, ManagedType, TypeAt};
use crate::symbols::ImportTable;
use crate::{PeView, Rva, Va};

/// The routines, sorted by the last part of the name.
const ROUTINES: [(&[u8], Managed); 18] = [
    (b"AddRefArray", Managed::Change(Extent::Types)),
    (b"AddRefRecord", Managed::Change(Extent::Type)),
    (b"CopyArray", Managed::Copy(Extent::Types)),
    (b"CopyRecord", Managed::Copy(Extent::Type)),
    (b"DynArrayClear", Managed::Clear(Extent::Bytes(4))),
    (b"FinalizeArray", Managed::Clear(Extent::Types)),
    (b"FinalizeRecord", Managed::Clear(Extent::Type)),
    (b"InitializeArray", Managed::Change(Extent::Types)),
    (b"InitializeRecord", Managed::Change(Extent::Type)),
    (b"IntfClear", Managed::Clear(Extent::Bytes(4))),
    (b"LStrArrayClr", Managed::Clear(Extent::Dwords)),
    (b"LStrClr", Managed::Clear(Extent::Bytes(4))),
    (b"UStrArrayClr", Managed::Clear(Extent::Dwords)),
    (b"UStrClr", Managed::Clear(Extent::Bytes(4))),
    (b"VarClear", Managed::Clear(Extent::Bytes(16))),
    (b"VarClr", Managed::Clear(Extent::Bytes(16))),
    (b"WStrArrayClr", Managed::Clear(Extent::Dwords)),
    (b"WStrClr", Managed::Clear(Extent::Bytes(4))),
];

/// What the routine with this decorated name does, when it is one of [`ROUTINES`] in the unit
/// `System`, or in `Variants`, where the later compilers have those of the variants. The names of
/// the last ones have the scope of that unit too.
pub(super) fn managed(name: &[u8]) -> Option<Managed> {
    let routine = [&b"@System@Variants@"[..], b"@System@", b"@Variants@"]
        .iter()
        .find_map(|unit| name.strip_prefix(*unit))?;
    // The compiler does not let a program name the ones with two marks.
    let routine = routine.strip_prefix(b"@").unwrap_or(routine);
    let end = routine.iter().take(20).position(|&byte| byte == b'$')?;
    let (routine, rest) = routine.split_at(end);
    let at = ROUTINES.binary_search_by(|(one, _)| (*one).cmp(routine));
    let at = at.ok().filter(|_| rest.starts_with(b"$qqr"))?;
    Some(ROUTINES[at].1)
}

/// What the record of a type tells. `None` when it is of another module, or when what is there is
/// no record of a type that a variable may have.
pub(crate) fn managed_type(
    image: &PeView<'_>,
    imports: &ImportTable<'_>,
    at: TypeAt,
) -> Option<ManagedType> {
    // The records and the cells that lead to them are among the code, where nothing writes.
    let read = |address: u32| -> Option<(Rva, &[u8])> {
        let va = Va(address.into());
        let rva = image.is_code_extent(va).then(|| image.va_to_rva(va))??;
        Some((rva, image.tail(rva).ok()?))
    };
    let dword = |bytes: &[u8]| Some(u32::from_le_bytes(*bytes.first_chunk()?));
    let record = match at {
        TypeAt::Record(address) => address,
        TypeAt::Cell(address) => {
            let (cell, bytes) = read(address)?;
            if imports.by_slot(cell).is_some() {
                return None;
            }
            dword(bytes)?
        }
    };
    let (_, bytes) = read(record)?;
    let [kind, name, rest @ ..] = bytes else {
        return None;
    };
    let (size, record) = match kind {
        // Strings, interfaces and dynamic arrays.
        10 | 11 | 15 | 17 | 18 => (4, false),
        12 => (16, false),
        // An array, a record and one with its own routines.
        13 | 14 | 22 => (dword(rest.get(usize::from(*name)..)?)?, true),
        _ => return None,
    };
    let valid = *name > 0 && size > 0 && size <= i32::MAX as u32;
    valid.then_some(ManagedType { size, record })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_routines_are_sorted_and_read_by_their_names() {
        assert!(ROUTINES.is_sorted_by(|one, other| one.0 < other.0));
        let bytes = |bytes| Some(Managed::Clear(Extent::Bytes(bytes)));
        for (name, found) in [
            ("@System@@LStrClr$qqrpv", bytes(4)),
            ("@System@@LStrClr$qqrr17System@AnsiString", bytes(4)),
            ("@Variants@@VarClr$qqrr8TVarData", bytes(16)),
            ("@System@Variants@@VarClr$qqrr8TVarData", bytes(16)),
            ("@System@@VarClr$qqrv", bytes(16)),
            (
                "@System@FinalizeArray$qqrpvt1ui",
                Some(Managed::Clear(Extent::Types)),
            ),
            (
                "@System@@WStrArrayClr$qqrpvi",
                Some(Managed::Clear(Extent::Dwords)),
            ),
            (
                "@System@@CopyRecord$qqrv",
                Some(Managed::Copy(Extent::Type)),
            ),
            // Another routine, unit or convention, and a name without an end.
            ("@System@@LStrClrs$qqrpv", None),
            ("@System@@LStrAsg$qqrpv", None),
            ("@Unit@@LStrClr$qqrpv", None),
            ("@Unit@Variants@@VarClr$qqrr8TVarData", None),
            ("@System@TText@LStrClr$qqrpv", None),
            ("@System@@LStrClr$qqspv", None),
            ("@System@@LStrClr", None),
            ("LStrClr", None),
        ] {
            assert_eq!(managed(name.as_bytes()), found, "{name}");
        }
        for (name, routine) in ROUTINES {
            let name = [b"@System@@", name, b"$qqrv"].concat();
            assert_eq!(managed(&name), Some(routine));
        }
    }
}
