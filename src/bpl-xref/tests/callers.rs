#![forbid(unsafe_code)]
//! Who enters a function, over generated images. The names are synthetic.

use bpl_xref::analysis::Analysis;
use bpl_xref::callers::{CLOSED, CallerState, EdgeKind, OpenCause};
use bpl_xref::cfg::CfgLimits;
use bpl_xref::program::{ProgramSet, Supposition};
use bpl_xref::{Budget, Counters, Limits, PeView, Va};

#[path = "support/locate_images.rs"]
mod locate_images;
use locate_images::*;

const F: u32 = 0x1200;
const G: u32 = 0x1100;
const H: u32 = 0x1140;
const K: u32 = 0x1180;

fn va(rva: u32) -> Va {
    Va(BASE + u64::from(rva))
}

/// The instruction `opcode rel32` at `site` to `target`.
fn branch(opcode: &[u8], site: u32, target: u32) -> Vec<u8> {
    let end = site + opcode.len() as u32 + 4;
    let mut bytes = opcode.to_vec();
    bytes.extend_from_slice(&target.wrapping_sub(end).to_le_bytes());
    bytes
}

fn put(pe: &mut Pe, at: u32, parts: &[&[u8]]) -> u32 {
    let mut rva = at;
    for part in parts {
        pe.code(rva, part);
        rva += part.len() as u32;
    }
    rva
}

/// `mov eax, 5; <branch>; ret`, exported. The branch is at `at + 5`.
fn enters(pe: &mut Pe, at: u32, branch: &[u8]) {
    put(pe, at, &[&[0xb8, 5, 0, 0, 0], branch, &[0xc3]]);
    pe.export(&format!("@Unit@At{at:x}$qqrv"), at);
}

/// An image where a relocation names no function, F is `mov ecx, eax; ret`
/// and the exported G calls it.
fn image() -> Pe {
    let mut pe = Pe::new();
    pe.relocations.push(0x4010);
    pe.data[0x10..0x14].copy_from_slice(&(BASE as u32 + 0x4020).to_le_bytes());
    pe.code(F, &[0x89, 0xc1, 0xc3]);
    enters(&mut pe, G, &branch(&[0xe8], G + 5, F));
    pe
}

/// Four functions right before F, so that the flows before them are no
/// neighbours of F.
fn fence(pe: &mut Pe) {
    for at in [0x11c0, 0x11d0, 0x11e0, 0x11f0] {
        pe.code(at, &[0xc3])
            .export(&format!("@Unit@B{at:x}$qqrv"), at);
    }
}

type Edges = Vec<(u32, u32, EdgeKind)>;

fn answer(analysis: &mut Analysis<'_, '_>, function: u32) -> (CallerState, Edges) {
    let set = analysis.callers(va(function)).unwrap();
    let rva = |va: Va| (va.0 - BASE) as u32;
    let edges = set.known().iter();
    let edges: Edges = edges
        .map(|caller| (rva(caller.function), rva(caller.site), caller.kind))
        .collect();
    let closed = set.state() == CallerState::Closed;
    assert_eq!(set.every(CLOSED).is_some(), closed);
    for one in CLOSED.iter() {
        assert_eq!(set.every(ProgramSet::of(one)), None);
    }
    (set.state(), edges)
}

fn asked(data: &[u8], function: u32) -> (CallerState, Edges) {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let found = answer(&mut analysis, function);
    // A kept answer is the same one, and costs a search.
    let before = analysis.budget().used();
    assert_eq!(answer(&mut analysis, function), found);
    let after = analysis.budget().used();
    assert!(after.work - before.work <= 4 && after.memory_bytes == before.memory_bytes);
    found
}

const CALLED: (u32, u32, EdgeKind) = (G, G + 5, EdgeKind::Call);

fn closed(pe: &Pe, edges: &[(u32, u32, EdgeKind)]) {
    assert_eq!(asked(&pe.build(), F), (CallerState::Closed, edges.to_vec()));
}

fn open(data: &[u8], cause: OpenCause) -> Edges {
    let (state, edges) = asked(data, F);
    assert_eq!(state, CallerState::Open(cause));
    edges
}

#[test]
fn the_callers_of_a_function_that_nothing_else_names_are_all_of_them() {
    let mut pe = image();
    closed(&pe, &[CALLED]);
    enters(&mut pe, H, &branch(&[0xe8], H + 5, F));
    closed(&pe, &[CALLED, (H, H + 5, EdgeKind::Call)]);
}

#[test]
fn every_form_of_branch_is_an_entry() {
    let short = |opcode: u8| vec![opcode, (F.wrapping_sub(0x11a0 + 7)) as u8];
    let near = |opcode: &[u8]| branch(opcode, 0x11a0 + 5, F);
    let forms = [
        (near(&[0xe8]), EdgeKind::Call),
        (near(&[0xe9]), EdgeKind::Tail),
        (near(&[0x0f, 0x84]), EdgeKind::Tail),
        (short(0xeb), EdgeKind::Tail),
        (short(0x75), EdgeKind::Tail),
        (short(0xe0), EdgeKind::Loop),
        (short(0xe1), EdgeKind::Loop),
        (short(0xe2), EdgeKind::Loop),
        (short(0xe3), EdgeKind::Tail),
    ];
    for (bytes, kind) in forms {
        let mut pe = image();
        // Far enough before F for the flow of the caller to be another one.
        enters(&mut pe, 0x11a0, &bytes);
        let (state, edges) = asked(&pe.build(), F);
        let entry = (0x11a0, 0x11a5, kind);
        if kind == EdgeKind::Call {
            assert_eq!((state, edges), (CallerState::Closed, vec![CALLED, entry]));
        } else {
            // F has no evidence of its own that ends the flow of a jump.
            assert_eq!(
                state,
                CallerState::Open(OpenCause::HeldElsewhere),
                "{bytes:x?}"
            );
        }
    }
}

/// Starts between the caller and F leave the caller out of those that are
/// examined for F, so a jump there is a caller of a closed list.
#[test]
fn a_jump_from_afar_is_a_caller() {
    let between = |pe: &mut Pe| {
        for at in [0x11c0, 0x11d0, 0x11e0, 0x11f0] {
            pe.code(at, &[0xc3])
                .export(&format!("@Unit@B{at:x}$qqrv"), at);
        }
    };
    let short = |opcode: u8| vec![opcode, (F - (K + 7)) as u8];
    let near = |opcode: &[u8]| branch(opcode, K + 5, F);
    let forms = [
        (near(&[0xe9]), EdgeKind::Tail),
        (near(&[0x0f, 0x8f]), EdgeKind::Tail),
        (short(0xeb), EdgeKind::Tail),
        (short(0x70), EdgeKind::Tail),
        (short(0xe0), EdgeKind::Loop),
        (short(0xe1), EdgeKind::Loop),
        (short(0xe2), EdgeKind::Loop),
        (short(0xe3), EdgeKind::Tail),
    ];
    for (bytes, kind) in forms {
        let mut pe = image();
        between(&mut pe);
        enters(&mut pe, K, &bytes);
        closed(&pe, &[CALLED, (K, K + 5, kind)]);
    }
}

/// The scan finds the opcode, which lies inside the instruction, and an
/// omission would hide the caller.
#[test]
fn a_prefix_does_not_hide_a_branch() {
    for prefixes in [&[0x3e][..], &[0xf2], &[0x2e, 0xf3]] {
        let mut pe = image();
        let mut bytes = prefixes.to_vec();
        bytes.extend(branch(&[0xe8], H + 5 + prefixes.len() as u32, F));
        enters(&mut pe, H, &bytes);
        closed(&pe, &[CALLED, (H, H + 5, EdgeKind::Call)]);
    }
}

/// The bytes of a call inside the immediate of another instruction.
#[test]
fn a_branch_inside_an_instruction_is_no_caller() {
    let mut pe = image();
    // `mov dword ptr [esi], imm32; add al, al` has `E8 rel32` from its third
    // byte on, with the last byte of the displacement in the second one.
    let site = H + 5 + 2;
    let mut bytes = vec![0xc7, 0x06];
    bytes.extend(branch(&[0xe8], site, F));
    bytes.push(0xc0);
    enters(&mut pe, H, &bytes);
    let (state, edges) = asked(&pe.build(), F);
    assert_eq!((state, edges), (CallerState::Closed, vec![CALLED]));
}

#[test]
fn an_address_that_others_may_have_leaves_the_list_open() {
    let mut pe = image();
    pe.export("@Unit@F$qqrv", F);
    assert_eq!(open(&pe.build(), OpenCause::Exported), []);

    let mut pe = image();
    pe.pointer(0x1300, F);
    open(&pe.build(), OpenCause::Pointed);

    // `push offset F; ret`.
    let mut pe = image();
    pe.code(H, &[0x68]).code(H + 5, &[0xc3]);
    pe.export("@Unit@H$qqrv", H).pointer(H + 1, F);
    open(&pe.build(), OpenCause::Pointed);

    let mut pe = image();
    pe.relocations.clear();
    open(&pe.build(), OpenCause::PointersUnknown);

    let mut data = image().build();
    put32(&mut data, OPTIONAL + 16, F);
    open(&data, OpenCause::LoaderEntry);

    let data = image().build();
    assert_eq!(
        asked(&data, F + 1),
        (CallerState::Open(OpenCause::NotAStart), vec![])
    );
    assert_eq!(
        asked(&data, 0x0fff_0000).0,
        CallerState::Open(OpenCause::NotAStart)
    );
}

/// An export may have only an ordinal.
#[test]
fn an_export_without_a_name_leaves_the_list_open() {
    let mut pe = image();
    pe.export("@Unit@F$qqrv", F);
    let mut data = pe.build();
    let header = HEADERS + TEXT_RAW + (EXPORT_RVA - DATA_RVA) as usize;
    let named = u32::from_le_bytes(data[header + 24..][..4].try_into().unwrap());
    // F is the last by name too, `@Unit@At1100` comes before it.
    put32(&mut data, header + 24, named - 1);
    open(&data, OpenCause::Exported);
}

#[test]
fn a_damaged_table_of_exports_leaves_the_list_open() {
    let mut data = image().build();
    let header = HEADERS + TEXT_RAW + (EXPORT_RVA - DATA_RVA) as usize;
    put32(&mut data, header + 20, 0x00ff_ffff);
    open(&data, OpenCause::ExportsUnknown);
}

/// One entry changes a dword in part, so none proves an address.
#[test]
fn relocations_that_overlap_leave_the_list_open() {
    let mut pe = image();
    pe.relocations.push(0x4012);
    open(&pe.build(), OpenCause::PointersUnknown);
}

#[test]
fn the_callbacks_of_the_loader_are_entries() {
    // The directory at 4C00 has its list of callbacks at 4C40.
    let tls = |list: u32, callbacks: &[u32]| {
        let mut pe = image();
        pe.data[0xc0c..0xc10].copy_from_slice(&list.to_le_bytes());
        for (n, callback) in callbacks.iter().enumerate() {
            pe.data[0xc40 + 4 * n..][..4].copy_from_slice(&callback.to_le_bytes());
        }
        let mut data = pe.build();
        put32(&mut data, OPTIONAL + 96 + 9 * 8, 0x4c00);
        put32(&mut data, OPTIONAL + 96 + 9 * 8 + 4, 24);
        data
    };
    let list = BASE as u32 + 0x4c40;
    let (g, f) = (BASE as u32 + G, BASE as u32 + F);
    open(&tls(list, &[g, f]), OpenCause::LoaderEntry);
    for data in [tls(list, &[g, 0, f]), tls(list, &[]), tls(0, &[f])] {
        assert_eq!(asked(&data, F), (CallerState::Closed, vec![CALLED]));
    }
    open(
        &tls(BASE as u32 + 0x00ff_0000, &[]),
        OpenCause::LoaderUnknown,
    );
    let mut data = tls(list, &[]);
    put32(&mut data, OPTIONAL + 96 + 9 * 8, 0x00ff_0000);
    open(&data, OpenCause::LoaderUnknown);
    let mut data = tls(list, &[]);
    put32(&mut data, OPTIONAL + 96 + 9 * 8, 0);
    open(&data, OpenCause::LoaderUnknown);
}

/// Code before F that runs into it enters it, whatever its own evidence.
#[test]
fn code_that_runs_into_the_start_leaves_the_list_open() {
    let mut pe = image();
    pe.code(F - 8, &[0xb8, 9, 0, 0, 0, 0x90, 0x90, 0x90]);
    pe.export("@Unit@H$qqrv", F - 8);
    open(&pe.build(), OpenCause::HeldElsewhere);

    let mut pe = image();
    pe.code(F - 16, &[0x90; 16]);
    enters(&mut pe, K, &branch(&[0xe8], K + 5, F - 16));
    open(&pe.build(), OpenCause::HeldElsewhere);
    // And the other way, F runs into the function after it.
    let mut pe = image();
    pe.code(F, &[0x90; 16]).code(F + 16, &[0xc3]);
    enters(&mut pe, K, &branch(&[0xe8], K + 5, F + 16));
    closed(&pe, &[CALLED]);
}

/// The code before F ends at a jump through a register, which may lead to F.
#[test]
fn a_neighbour_with_an_open_path_leaves_the_list_open() {
    let mut pe = image();
    enters(&mut pe, H, &[0xff, 0xe0]);
    open(&pe.build(), OpenCause::NeighbourUnsettled);
    // As does one before the caller.
    let mut pe = image();
    enters(&mut pe, 0x10c0, &[0xff, 0xe0]);
    fence(&mut pe);
    assert_eq!(open(&pe.build(), OpenCause::NeighbourUnsettled), [CALLED]);
}

/// `test edx, edx; je +2; jmp eax; <code>`. The flow holds the code and is
/// not exact, so it proves neither that F is entered there nor that it is
/// not.
#[test]
fn a_flow_with_an_open_path_proves_no_entry() {
    let weak = [0x85, 0xd2, 0x74, 2, 0xff, 0xe0];
    let mut pe = image();
    put(&mut pe, F - 8, &[&weak, &[0x90, 0x90]]);
    pe.export("@Unit@H$qqrv", F - 8);
    assert!(open(&pe.build(), OpenCause::HeldElsewhere).is_empty());
    let mut pe = image();
    fence(&mut pe);
    put(&mut pe, H, &[&weak, &branch(&[0xe8], H + 6, F), &[0xc3]]);
    pe.export("@Unit@H$qqrv", H);
    assert_eq!(open(&pe.build(), OpenCause::SiteUnverified), [CALLED]);
}

/// One start reads the call and the start before it reads the same bytes as
/// the end of a `mov` and an `add`.
#[test]
fn a_branch_that_two_starts_read_apart_leaves_the_list_open() {
    let mut pe = image();
    let call = branch(&[0xe8], H + 1, F);
    put(&mut pe, H, &[&[0xb8], &call, &[0xc3, 0xc3]]);
    pe.export("@Unit@H$qqrv", H);
    pe.export("@Unit@I$qqrv", H + 1);
    let edges = open(&pe.build(), OpenCause::SiteUnverified);
    assert!(edges.contains(&(H + 1, H + 1, EdgeKind::Call)), "{edges:?}");
}

/// Bytes that no flow holds may be code of a function that the index lacks.
#[test]
fn bytes_that_no_flow_holds_leave_the_list_open() {
    let mut pe = image();
    pe.code(0x1500, &branch(&[0xe8], 0x1500, F));
    assert_eq!(open(&pe.build(), OpenCause::SiteUnverified), [CALLED]);
    // Past the declared size of the section, where no flow goes.
    let mut pe = image();
    pe.text_virtual = 0x1400;
    pe.code(0x2500, &branch(&[0xe9], 0x2500, F));
    assert_eq!(open(&pe.build(), OpenCause::SiteUnverified), [CALLED]);
}

/// Both flows hold the call, and an owner claim would name only one.
#[test]
fn each_flow_that_holds_a_branch_is_a_caller() {
    let mut pe = image();
    // H, reached by a call, is `mov eax, 5; call F; ret`, and the exported
    // code before it jumps past the first instruction.
    put(
        &mut pe,
        H,
        &[&[0xb8, 5, 0, 0, 0], &branch(&[0xe8], H + 5, F), &[0xc3]],
    );
    enters(&mut pe, K, &branch(&[0xe8], K + 5, H));
    enters(&mut pe, 0x1120, &branch(&[0xe9], 0x1125, H + 5));
    let (state, mut edges) = asked(&pe.build(), F);
    edges.sort_unstable();
    let both = [
        CALLED,
        (0x1120, H + 5, EdgeKind::Call),
        (H, H + 5, EdgeKind::Call),
    ];
    assert_eq!((state, edges), (CallerState::Closed, both.to_vec()));
}

/// A call of F to itself enters it. A jump of F to its start is a loop.
#[test]
fn a_function_may_call_itself() {
    let mut pe = image();
    put(
        &mut pe,
        F,
        &[&[0x85, 0xc0, 0x74, 5], &branch(&[0xe8], F + 4, F), &[0xc3]],
    );
    closed(&pe, &[CALLED, (F, F + 4, EdgeKind::Call)]);
    let mut pe = image();
    put(&mut pe, F, &[&[0x48, 0x75, 0xfd, 0xc3]]);
    closed(&pe, &[CALLED]);
}

#[test]
fn a_function_that_nothing_enters_has_no_closed_list() {
    let mut pe = Pe::new();
    pe.relocations.push(0x4010);
    // The two bytes of a prologue make F a start.
    pe.code(F, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    pe.export("@Unit@G$qqrv", G).code(G, &[0xc3]);
    open(&pe.build(), OpenCause::NoCaller);
}

/// Every branch of 16 bits goes to the low half of the address, so only an
/// image loaded at zero has one to a function.
#[test]
fn a_branch_of_16_bits_is_an_entry() {
    let mut pe = image();
    let mut bytes = vec![0x66, 0xe8];
    bytes.extend(((F - (H + 9)) as u16).to_le_bytes());
    enters(&mut pe, H, &bytes);
    let mut data = pe.build();
    put32(&mut data, OPTIONAL + 28, 0);
    put32(&mut data, HEADERS + TEXT_RAW + 0x10, 0x4020);
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let set = analysis.callers(Va(u64::from(F))).unwrap();
    let sites: Vec<u64> = set.known().iter().map(|caller| caller.site.0).collect();
    assert_eq!(sites, [u64::from(G + 5), u64::from(H + 5)]);
}

/// Whatever quota ends the search, the answer is the whole one or a refusal.
#[test]
fn a_quota_never_gives_a_shorter_list() {
    let mut pe = image();
    enters(&mut pe, H, &branch(&[0xe8], H + 5, F));
    let data = pe.build();
    let whole = asked(&data, F);
    let ask = |limits: Limits, session: Option<CfgLimits>| {
        let mut budget = Budget::new(limits);
        let view = PeView::parse(&data, &mut budget).unwrap();
        let before = budget.used();
        let mut analysis = match session {
            Some(session) => Analysis::with_session_limits(&view, &mut budget, session),
            None => Analysis::new(&view, &mut budget),
        };
        let found = answer(&mut analysis, F);
        // The same quota refuses the same question again.
        if let (CallerState::Refused(_), _) = found {
            assert!(matches!(
                answer(&mut analysis, F).0,
                CallerState::Refused(_)
            ));
        }
        (found, before, analysis.budget().used())
    };
    let (_, before, after) = ask(Limits::default(), None);
    let mut refused = 0;
    let mut check = |(found, ..): ((CallerState, Edges), Counters, Counters)| {
        if found != whole {
            assert!(matches!(found.0, CallerState::Refused(_)), "{found:?}");
            refused += 1;
        }
    };
    for work in (before.work..after.work).step_by(211) {
        check(ask(
            Limits {
                work,
                ..Limits::default()
            },
            None,
        ));
    }
    for memory_bytes in (before.memory_bytes..after.memory_bytes).step_by(509) {
        check(ask(
            Limits {
                memory_bytes,
                ..Limits::default()
            },
            None,
        ));
    }
    let limits = CfgLimits::for_budget(&Budget::default(), u64::from(IMAGE_SIZE));
    for work in 1..60 {
        check(ask(
            Limits::default(),
            Some(CfgLimits {
                flow_work: work,
                ..limits
            }),
        ));
        check(ask(
            Limits::default(),
            Some(CfgLimits {
                session_work: 4 * work,
                ..limits
            }),
        ));
    }
    assert!(refused > 100, "{refused}");
}

/// The answers do not depend on the order of the questions.
#[test]
fn an_answer_does_not_depend_on_those_before_it() {
    let mut pe = image();
    enters(&mut pe, H, &branch(&[0xe8], H + 5, F));
    pe.code(0x1300, &[0xc3])
        .code(0x1500, &branch(&[0xe8], 0x1500, 0x1300));
    enters(&mut pe, K, &branch(&[0xe8], K + 5, 0x1300));
    let data = pe.build();
    let functions = [F, G, 0x1300, H, F + 1];
    let alone = functions.map(|function| asked(&data, function));
    for turn in 0..functions.len() {
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        for step in 0..2 * functions.len() {
            let at = (turn + step * 3) % functions.len();
            assert_eq!(answer(&mut analysis, functions[at]), alone[at]);
        }
        assert_eq!(analysis.builds().branches, 1);
    }
}

/// The branches to a function are asked by lots, so an open one ends the
/// search, and a closed list costs as many times more as it is longer.
#[test]
fn a_reason_ends_the_search_at_its_lot() {
    let spent = |calls: u32, orphan: bool| {
        let mut pe = image();
        let mut code = Vec::new();
        for n in 0..calls {
            code.extend(branch(&[0xe8], 0x1300 + 5 + 5 * n, F));
        }
        enters(&mut pe, 0x1300, &code);
        if orphan {
            pe.code(G + 0x20, &branch(&[0xe8], G + 0x20, F));
        }
        let data = pe.build();
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        // What is read once for the image.
        analysis.callers(va(0x1300)).unwrap();
        analysis.branches().unwrap();
        let (state, edges) = answer(&mut analysis, F);
        let stats = analysis.session_stats().unwrap().0;
        (
            state,
            edges.len(),
            stats.construction_work + stats.query_work,
        )
    };
    let (state, edges, long) = spent(600, false);
    assert_eq!((state, edges), (CallerState::Closed, 601));
    let (state, edges, short) = spent(600, true);
    assert_eq!(state, CallerState::Open(OpenCause::SiteUnverified));
    assert!(edges < 128 && short < long, "{edges} {short} {long}");
}

#[test]
fn a_closed_list_supposes_what_the_files_do_not_say() {
    let both = [Supposition::KnownAddresses, Supposition::IndexedOwners];
    assert_eq!(CLOSED.iter().collect::<Vec<_>>(), both);
    assert_eq!(
        both.map(Supposition::as_str),
        ["known-addresses", "indexed-owners"]
    );
}
