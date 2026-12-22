#![forbid(unsafe_code)]

//! What bounds a jump table, from the bytes to the answers of the commands.
//!
//! The limit of a selector is the size of its table only when the program can
//! reach every value below it. A mask below a tighter test, the width of a
//! narrow register and a chain that another transfer enters all fall short of
//! that. A table read with too many entries takes the code after it for data,
//! and `calls` then drops true sites there.

use bpl_xref::analysis::Analysis;
use bpl_xref::case::{CaseOutcome, case_maps};
use bpl_xref::cfg::UnresolvedReason;
use bpl_xref::claim::Weakness;
use bpl_xref::fingerprint::{Cause, Fingerprint, Fingerprinter};
use bpl_xref::{Budget, PeView, Va};

#[path = "support/locate_images.rs"]
mod locate_images;
use locate_images::*;

const START: u32 = 0x1180;
const END: u32 = 0x11d0;
const CALLEE: u32 = 0x11e0;
const BODIES: u32 = 0x1200;
const TABLE: u32 = 0x1300;
/// `ja rel8`.
const JA: u8 = 0x77;

fn va(rva: u32) -> Va {
    Va(BASE + u64::from(rva))
}

/// Code written from one address on.
struct Code<'p> {
    pe: &'p mut Pe,
    at: u32,
}

impl Code<'_> {
    fn bytes(&mut self, bytes: &[u8]) -> &mut Self {
        self.pe.code(self.at, bytes);
        self.at += bytes.len() as u32;
        self
    }

    /// Bytes given as pairs of hexadecimal digits, with spaces between
    /// instructions.
    fn raw(&mut self, digits: &str) -> &mut Self {
        let digits: Vec<char> = digits.chars().filter(|digit| *digit != ' ').collect();
        let bytes: Vec<u8> = digits
            .chunks(2)
            .map(|pair| u8::from_str_radix(&String::from_iter(pair), 16).unwrap())
            .collect();
        self.bytes(&bytes)
    }

    /// `jcc rel8` or `jmp rel8`.
    fn short(&mut self, opcode: u8, target: u32) -> &mut Self {
        let delta = i64::from(target) - i64::from(self.at + 2);
        self.bytes(&[opcode, i8::try_from(delta).unwrap() as u8])
    }

    /// `call rel32` or `jmp rel32`.
    fn near(&mut self, opcode: u8, target: u32) -> &mut Self {
        let delta = target.wrapping_sub(self.at + 5).to_le_bytes();
        self.bytes(&[opcode]).bytes(&delta)
    }

    /// `jmp [eax*4 + TABLE]`. Returns its address.
    fn dispatch(&mut self) -> u32 {
        let site = self.at;
        self.raw("ff2485")
            .bytes(&(va(TABLE).0 as u32).to_le_bytes());
        site
    }
}

/// An image without relocations, with `entries` entries in the address table
/// and what `write` puts at `START`, which returns the jump.
fn program(entries: u32, write: impl FnOnce(&mut Code<'_>) -> u32) -> (Pe, u32) {
    let mut pe = Pe::new();
    let site = write(&mut Code {
        pe: &mut pe,
        at: START,
    });
    for entry in 0..entries {
        let target = va(BODIES + entry % 8).0 as u32;
        pe.code(TABLE + 4 * entry, &target.to_le_bytes());
    }
    pe.code(BODIES, &[0xc3; 8]);
    pe.code(END, &[0xc3]);
    pe.code(CALLEE, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    (pe, site)
}

fn outcome(data: &[u8], site: u32) -> CaseOutcome {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let mut report = case_maps(&mut analysis, &[va(site)]).unwrap();
    report.outcomes.remove(0)
}

/// Selector values of the map, `None` when `case` gives none.
fn values(data: &[u8], site: u32) -> Option<u32> {
    match outcome(data, site) {
        CaseOutcome::Map(map) => Some(map.bound),
        CaseOutcome::Refused { reason, .. } => {
            assert_eq!(reason, UnresolvedReason::JumpTableAmbiguousBound);
            None
        }
        CaseOutcome::NotRecovered { .. } => None,
        other => panic!("{other:?}"),
    }
}

/// [`values`] for the jump of a function that the image exports, so that its
/// flow answers, and for the same bytes where no flow covers them, so that
/// the runs decoded before the jump do.
fn in_a_flow_and_in_bytes(
    entries: u32,
    write: impl Fn(&mut Code<'_>) -> u32,
) -> (Option<u32>, Option<u32>) {
    let (mut pe, site) = program(entries, write);
    let bytes = values(&pe.build(), site);
    pe.export("Dispatch", START);
    (values(&pe.build(), site), bytes)
}

/// Checks the table of a jump on `eax` for each list of steps after
/// `mov eax, [ebx]`. A `ja END` follows every step but the last, which is the
/// zero extension.
fn check_extensions(cases: &[(&str, &[&str], Option<u32>)]) {
    for &(text, steps, table) in cases {
        let (extension, comparisons) = steps.split_last().unwrap();
        let write = |code: &mut Code<'_>| {
            code.raw("8b03");
            for comparison in comparisons {
                code.raw(comparison).short(JA, END);
            }
            code.raw(extension).dispatch()
        };
        assert_eq!(in_a_flow_and_in_bytes(256, write), (table, table), "{text}");
    }
}

#[test]
fn the_width_of_a_narrow_register_gives_no_table() {
    check_extensions(&[
        ("cmp eax, 5; movzx eax, al", &["83f805", "0fb6c0"], Some(6)),
        // The byte still takes any value after the last comparison.
        (
            "cmp al, 5; cmp eax, 1000; movzx eax, al",
            &["3c05", "3de8030000", "0fb6c0"],
            None,
        ),
        (
            "cmp eax, 256; movzx eax, al",
            &["3d00010000", "0fb6c0"],
            None,
        ),
        (
            "cmp eax, 255; movzx eax, al",
            &["3dff000000", "0fb6c0"],
            Some(256),
        ),
        // A byte is never above 255.
        (
            "cmp eax, 5; cmp al, 255; movzx eax, al",
            &["83f805", "3cff", "0fb6c0"],
            None,
        ),
        ("cmp al, 254; movzx eax, al", &["3cfe", "0fb6c0"], Some(255)),
    ]);
}

#[test]
fn the_high_byte_of_a_compared_register_gives_no_table() {
    check_extensions(&[
        // The high byte of a value up to 5 is zero.
        ("cmp eax, 5; movzx eax, ah", &["83f805", "0fb6c4"], None),
        ("cmp ah, 5; movzx eax, ah", &["80fc05", "0fb6c4"], Some(6)),
        // movzx eax, byte [eax + 0x4012f0]
        (
            "cmp eax, 5; index; movzx eax, al",
            &["83f805", "0fb680f0124000 0fb6c0"],
            Some(6),
        ),
        (
            "cmp eax, 5; index; movzx eax, ah",
            &["83f805", "0fb680f0124000 0fb6c4"],
            None,
        ),
    ]);
}

/// An exported function that bounds its selector and jumps through a table,
/// or runs `other` when a parameter is zero. `other` receives the address of
/// the jump. Returns the image and the jump.
fn chain_beside(other: impl Fn(&mut Code<'_>, u32)) -> (Pe, u32) {
    let bounded = START + 0x10;
    let jump = bounded + 7;
    let (mut pe, site) = program(3, |code| {
        // test edx, edx; jne bounded
        code.raw("85d2").short(0x75, bounded);
        other(code, jump);
        // At bounded, mov eax, [ebx]; cmp eax, 2; ja END
        code.at = bounded;
        code.raw("8b03 83f802").short(JA, END).dispatch()
    });
    assert_eq!(site, jump);
    pe.export("Dispatch", START);
    (pe, site)
}

/// Why the function at `START` is not known whole, `None` when it is.
fn doubt(data: &[u8]) -> Option<Cause> {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let mut fingerprinter = Fingerprinter::new(0);
    match fingerprinter.fingerprint(&mut analysis, va(START)).unwrap() {
        Fingerprint::Digest(_) => None,
        Fingerprint::Partial(partial) => Some(partial.cause),
        Fingerprint::NotAStart => panic!("no function at the start"),
    }
}

#[test]
fn a_transfer_to_another_function_inside_the_chain_leaves_no_bound() {
    // The name of a function, which a jump to its start leaves for.
    const INNER: &str = "@Unit@Inner$qqrv";
    let open = Some(Cause::Flow(Weakness::OpenPath {
        edge: Some(UnresolvedReason::JumpTableAmbiguousBound),
    }));
    // call jump; ret
    let (pe, site) = chain_beside(|code, jump| {
        code.near(0xe8, jump).raw("c3");
    });
    let data = pe.build();
    assert_eq!((values(&data, site), doubt(&data)), (None, open));
    // jmp jump, where another function starts
    let (mut pe, site) = chain_beside(|code, jump| {
        code.short(0xeb, jump);
    });
    pe.export(INNER, site);
    assert_eq!(doubt(&pe.build()), open);
    // Only the bounded path reaches that function.
    let (mut pe, site) = chain_beside(|code, _| {
        code.raw("c3");
    });
    pe.export(INNER, site);
    assert_eq!(doubt(&pe.build()), None);
    // call CALLEE; ret
    let (pe, site) = chain_beside(|code, _| {
        code.near(0xe8, CALLEE).raw("c3");
    });
    let data = pe.build();
    assert_eq!((values(&data, site), doubt(&data)), (Some(3), None));
}
