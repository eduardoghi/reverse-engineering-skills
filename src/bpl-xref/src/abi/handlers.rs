//! Bytes of the RTL handlers that give a handler of an exception frame its EBP.
//!
//! `HandleFinally`, `HandleAnyException`, `HandleOnException` and `HandleAutoException` put the
//! word that the function pushed as it opened the frame back in EBP, and only then give control
//! to the finally body, the except body, the `on` handler or the safecall body. The bytes that
//! identify a routine without a name (`cfg`) stop before that instruction, so such a routine is
//! checked here from its first byte to the jump, or the call, that gives control to the handler.
//!
//! The spans were measured on public images, the packages of Delphi 6, 2006 and 2010 and the
//! executables of Inno Setup 5.5.8 to 7.1.1. The digests are the only trace of the bytes.

use super::rtl_table::hex32;
use crate::cfg::FrameKind;
use crate::sha256::Sha256;
use crate::{Budget, Error, PeView, Rva};

/// The bytes of one routine up to where it gives control to the handler.
struct Handler {
    kind: FrameKind,
    span: u32,
    /// Offsets of the 4-byte fields that hold a relocated address or the displacement of a
    /// call. The digests take them as zero.
    fields: &'static [u16],
    digests: &'static [[u8; 32]],
}

const HANDLERS: [Handler; 4] = [
    Handler {
        kind: FrameKind::Finally,
        span: 92,
        fields: &[25, 53, 78, 86],
        digests: &[hex32(
            "ec05350dcba18ff2912c2e568208224ee4a62114843f6a6085e9d3d923ca8789",
        )],
    },
    Handler {
        kind: FrameKind::Except,
        span: 260,
        fields: &[
            33, 39, 78, 84, 93, 107, 143, 152, 168, 205, 212, 221, 246, 254,
        ],
        digests: &[hex32(
            "9d75afd72618a4549e142b31a2a6577c98c4ef2aa18b48543266b48af9a426c8",
        )],
    },
    Handler {
        kind: FrameKind::On,
        span: 352,
        fields: &[
            27, 33, 123, 173, 182, 188, 197, 211, 238, 247, 263, 297, 304, 314, 336, 345,
        ],
        // The three differ in offsets of the VMT and of the stack.
        digests: &[
            hex32("8ff345506a9c8ed709695c24fe6e14b819780c54ed7a37d925d987989465aa6f"),
            hex32("851f4e05bcfb098fd34bddba8788415ea534d81f8eb3e68fb30fffe6c87e75c9"),
            hex32("5ddbae4314b32b35033a2616ebde8564ef55390cbcfa14e4670dded11a351089"),
        ],
    },
    Handler {
        kind: FrameKind::SafeCall,
        span: 188,
        fields: &[25, 33, 42, 55, 72, 81, 103, 110, 166],
        digests: &[hex32(
            "eba1655df6137b20afb708cf80631d65776be8b0751a2141af47c26509f15436",
        )],
    },
];

/// SHA-256 of `bytes` with each field as zero.
fn digest(bytes: &[u8], fields: &[u16]) -> [u8; 32] {
    let mut hash = Sha256::new();
    let mut from = 0;
    for &field in fields {
        let field = usize::from(field);
        hash.update(&bytes[from..field]);
        hash.update(&[0; 4]);
        from = field + 4;
    }
    hash.update(&bytes[from..]);
    hash.finish()
}

/// Whether the routine at `rva` has the measured bytes of the one that serves the frames of
/// `kind`. Reading and hashing are charged as work of `budget`, one unit per byte each.
pub(super) fn gives_frame_pointer(
    kind: FrameKind,
    image: &PeView<'_>,
    rva: Rva,
    budget: &mut Budget,
) -> Result<bool, Error> {
    let Some(handler) = HANDLERS.iter().find(|handler| handler.kind == kind) else {
        return Ok(false);
    };
    let bytes = match image.read(rva, handler.span, budget) {
        Ok(bytes) => bytes,
        Err(Error::Malformed(_)) => return Ok(false),
        Err(error) => return Err(error),
    };
    budget.work(u64::from(handler.span))?;
    Ok(handler.digests.contains(&digest(bytes, handler.fields)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_fields_are_apart_and_lie_in_the_span() {
        for handler in &HANDLERS {
            assert!(handler.fields.windows(2).all(|two| two[0] + 4 <= two[1]));
            let last = handler.fields.last().unwrap();
            assert!(u32::from(*last) + 4 <= handler.span);
        }
    }

    #[test]
    fn only_the_fields_may_differ() {
        let bytes: Vec<u8> = (0..32).collect();
        let expected = digest(&bytes, &[4, 20]);
        for at in 0..bytes.len() {
            let mut other = bytes.clone();
            other[at] ^= 0xff;
            let field = (4..8).contains(&at) || (20..24).contains(&at);
            assert_eq!(digest(&other, &[4, 20]) == expected, field, "{at}");
        }
    }

    /// The exception code that `HandleAnyException` compares and the result that
    /// `HandleAutoException` loads are constants of the code, so another one is another routine.
    #[test]
    fn a_constant_of_a_routine_is_no_field() {
        for (kind, constant) in [(FrameKind::Except, 71), (FrameKind::SafeCall, 122)] {
            let handler = HANDLERS.iter().find(|handler| handler.kind == kind);
            let handler = handler.unwrap();
            let bytes = vec![0x5a; handler.span as usize];
            let expected = digest(&bytes, handler.fields);
            for at in constant..constant + 4 {
                let mut other = bytes.clone();
                other[at] ^= 0xff;
                assert_ne!(digest(&other, handler.fields), expected, "{kind:?} {at}");
            }
        }
    }
}
