#![forbid(unsafe_code)]
//! Who enters a function, over generated images. The names are synthetic.

use bpl_xref::analysis::Analysis;
use bpl_xref::callers::{CLOSED, CallerState, EdgeKind, OpenCause};
use bpl_xref::cfg::{CfgLimits, CfgResource};
use bpl_xref::locate::Exhaustion;
use bpl_xref::program::{ProgramSet, Supposition};
use bpl_xref::{Budget, Counters, Limits, PeView, Va};

#[path = "support/constructor_images.rs"]
mod constructor_images;
#[path = "support/locate_images.rs"]
mod locate_images;
use constructor_images::{Code, closes_a_frame, opens_a_frame};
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

/// `call edx; jmp <target>` at `at`. The call may not give the control back, so only the exact
/// flow of a function shows that the jump runs.
fn past_a_call(at: u32, target: u32) -> Vec<u8> {
    [&[0xff, 0xd2][..], &branch(&[0xe9], at + 2, target)].concat()
}

/// One more caller of F for the bytes at `at`, `CALLER` bytes from there and as [`enters`] writes
/// one. Four starts before it leave the flows before them no neighbours of it.
fn caller(pe: &mut Pe, at: u32) -> Vec<u8> {
    let start = at + CALLER;
    let mut code = [[0xc3].as_slice(), &[0xcc; 15]].concat().repeat(4);
    code.extend([0xb8, 5, 0, 0, 0]);
    code.extend(branch(&[0xe8], start + 5, F));
    code.push(0xc3);
    for start in (at..=start).step_by(16) {
        pe.export(&format!("@Unit@At{start:x}$qqrv"), start);
    }
    code
}

const CALLER: u32 = 0x40;
/// A caller after the other functions, so a flow that goes on to its call may be exact.
const LATE: u32 = 0x2400;
const LATE_CALL: u32 = LATE + 5;

fn with_late_caller(mut pe: Pe) -> Pe {
    let code = caller(&mut pe, LATE - CALLER);
    pe.code(LATE - CALLER, &code);
    pe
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

#[track_caller]
fn closed(pe: &Pe, edges: &[(u32, u32, EdgeKind)]) {
    assert_eq!(asked(&pe.build(), F), (CallerState::Closed, edges.to_vec()));
}

#[track_caller]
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
    // `@Unit@At1100` comes before F.
    unname_the_last(&mut data);
    open(&data, OpenCause::Exported);
}

/// Leaves the last name of the exports out of their table.
fn unname_the_last(data: &mut [u8]) {
    let header = HEADERS + TEXT_RAW + (EXPORT_RVA - DATA_RVA) as usize;
    let named = u32::from_le_bytes(data[header + 24..][..4].try_into().unwrap());
    put32(data, header + 24, named - 1);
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
    // Only relocations of size 0 are none, so the callbacks stay.
    let mut data = tls(list, &[g, f]);
    put32(&mut data, OPTIONAL + 96 + 9 * 8 + 4, 0);
    open(&data, OpenCause::LoaderEntry);
    for data in [tls(list, &[g, 0, f]), tls(list, &[]), tls(0, &[f])] {
        assert_eq!(asked(&data, F), (CallerState::Closed, vec![CALLED]));
    }
    // One in the middle of a caller, and the entry point there.
    let inside = OpenCause::InsideLoader;
    assert_eq!(open(&tls(list, &[g + 5]), inside), [CALLED]);
    let mut data = image().build();
    put32(&mut data, OPTIONAL + 16, G + 5);
    assert_eq!(open(&data, inside), [CALLED]);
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

    // A jump of F to its own start is no loop of its flow, which leaves it.
    let mut pe = image();
    let mut bytes = vec![0x89, 0xc1, 0x4a, 0x66, 0x0f, 0x85];
    bytes.extend((0u16.wrapping_sub(8)).to_le_bytes());
    bytes.push(0xc3);
    pe.code(F, &bytes);
    let mut data = pe.build();
    put32(&mut data, OPTIONAL + 28, 0);
    put32(&mut data, HEADERS + TEXT_RAW + 0x10, 0x4020);
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let set = analysis.callers(Va(u64::from(F))).unwrap();
    let sites: Vec<u64> = set.known().iter().map(|caller| caller.site.0).collect();
    assert_eq!(sites, [u64::from(G + 5), u64::from(F + 3)]);
}

/// Whatever quota ends the search, the answer is the whole one or a refusal.
#[test]
fn a_quota_never_gives_a_shorter_list() {
    // Without its only caller the list would be open for having none.
    cut_everywhere(&image().build(), CallerState::Closed, 1);

    let mut pe = image();
    enters(&mut pe, H, &branch(&[0xe8], H + 5, F));
    cut_everywhere(&pe.build(), CallerState::Closed, 2);

    // Bytes of a call that no flow has, which prove that the list is open, and
    // a longer caller after them, all in one lot.
    let mut pe = image();
    pe.code(G + 0x20, &branch(&[0xe8], G + 0x20, F));
    let long = [&[0x90; 40][..], &branch(&[0xe8], H + 45, F)].concat();
    enters(&mut pe, H, &long);
    fence(&mut pe);
    let state = CallerState::Open(OpenCause::SiteUnverified);
    cut_everywhere(&pe.build(), state, 2);

    // A long function before F, which only the question about F reads.
    let mut pe = image();
    pe.code(H, &[0x90; 0xbf]).code(F - 1, &[0xc3]);
    pe.export("@Unit@H$qqrv", H);
    cut_everywhere(&pe.build(), CallerState::Closed, 1);
}

/// Without a `call` to the function no later question meets the quota again, so
/// the one that ended the look at who holds its start is the answer.
#[test]
fn a_quota_never_says_that_a_function_has_no_caller() {
    // push ebp; mov ebp, esp; pop ebp; ret
    let body = [0x55, 0x8b, 0xec, 0x5d, 0xc3];
    // G no longer calls F.
    let mut alone = image();
    alone.code(G, &[0xc3; 11]);
    alone.code(F - 1, &[0xc3]).code(F, &body);
    let mut held = image();
    held.code(G, &[0xc3; 11]);
    held.code(F - 4, &[0x90; 4]).code(F, &body);
    held.export("@Unit@Before$qqrv", F - 4);
    for (pe, cause) in [
        (alone, OpenCause::NoCaller),
        (held, OpenCause::HeldElsewhere),
    ] {
        cut_everywhere(&pe.build(), CallerState::Open(cause), 0);
    }
}

/// Asks for the callers of F, which are `callers`, under quotas that stop the
/// search at every point.
fn cut_everywhere(data: &[u8], state: CallerState, callers: usize) {
    let whole = asked(data, F);
    assert_eq!((whole.0, whole.1.len()), (state, callers));
    let ask = |limits: Limits, session: Option<CfgLimits>| {
        let mut budget = Budget::new(limits);
        let view = PeView::parse(data, &mut budget).unwrap();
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
                temp_live_bytes: 1024 * work,
                ..limits
            }),
        ));
    }
    for session_work in 1..240 {
        check(ask(
            Limits::default(),
            Some(CfgLimits {
                session_work,
                ..limits
            }),
        ));
    }
    assert!(refused > 100, "{refused}");
}

/// Only a call says that the function starts, after constants. They are no end of
/// another function, so the list has the caller and does not close.
#[test]
fn the_list_of_a_start_that_only_a_call_gives_never_closes() {
    const START: u32 = 0x1310;
    let list = |before: &[u8]| {
        let mut pe = image();
        pe.code(START - 4, before);
        // push ebp; mov ebp, esp; pop ebp; ret
        pe.code(START, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
        enters(&mut pe, 0x1400, &branch(&[0xe8], 0x1405, START));
        asked(&pe.build(), START)
    };
    let edges = vec![(0x1400, 0x1405, EdgeKind::Call)];
    let open = CallerState::Open(OpenCause::CalledOnly);
    assert_eq!(list(&[0x11, 0x22, 0x33, 0x44]), (open, edges.clone()));
    // ret; nop; nop; nop
    assert_eq!(
        list(&[0xc3, 0x90, 0x90, 0x90]),
        (CallerState::Closed, edges)
    );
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

const ZEROED_DATA: u32 = 0xc000_0040;

/// The loader puts sections side by side and completes the last page of each
/// with zeros, so a branch may start in one and end in what comes after it.
#[test]
fn a_branch_that_goes_on_past_its_section_leaves_the_list_open() {
    // `mov eax, 7; jmp F`, with two bytes of the distance in the next section.
    let mut pe = image();
    let jump = branch(&[0xe9], 0x2ffd, F);
    put(&mut pe, 0x2ff8, &[&[0xb8, 7, 0, 0, 0], &jump[..3]]);
    pe.export("@Unit@H$qqrv", 0x2ff8);
    let mut next = vec![0xcc; 0x1000];
    next[..2].copy_from_slice(&jump[3..]);
    for flags in [CODE, ZEROED_DATA] {
        let data = with_section(pe.build(), 0x3000, &next, 0x1000, flags);
        open(&data, OpenCause::NeighbourUnsettled);
    }
    // Without it the bytes are of no branch.
    next[0] ^= 1;
    let data = with_section(pe.build(), 0x3000, &next, 0x1000, CODE);
    assert_eq!(asked(&data, F), (CallerState::Closed, vec![CALLED]));

    // The two bytes are zeros of the page, with the function after it.
    let far = 0x6000;
    let mut pe = image();
    enters(&mut pe, G, &branch(&[0xe8], G + 5, far));
    pe.export("@Unit@H$qqrv", 0x31f8);
    let jump = branch(&[0xe9], 0x31fd, far);
    assert_eq!(jump[3..], [0, 0]);
    let mut first = vec![0xcc; 0x200];
    first[0x1f8..0x1fd].copy_from_slice(&[0xb8, 7, 0, 0, 0]);
    first[0x1fd..].copy_from_slice(&jump[..3]);
    let mut second = vec![0xcc; 0x200];
    second[..3].copy_from_slice(&[0x89, 0xc1, 0xc3]);
    let data = with_section(pe.build(), 0x3000, &first, 0x1000, CODE);
    let data = with_section(data, far, &second, 0x200, CODE);
    let (state, _) = asked(&data, far);
    assert_eq!(state, CallerState::Open(OpenCause::NeighbourUnsettled));
}

/// The farthest of the four starts examined for F has an open path.
#[test]
fn each_neighbour_is_looked_at() {
    let mut pe = image();
    // `jmp eax`.
    pe.code(H, &[0xff, 0xe0]).export("@Unit@H$qqrv", H);
    for at in [0x11e0, 0x11f0] {
        pe.code(at, &[0xc3])
            .export(&format!("@Unit@B{at:x}$qqrv"), at);
    }
    open(&pe.build(), OpenCause::NeighbourUnsettled);
}

/// H is `call RaiseExcept` right before F, which starts where that call would
/// return.
#[test]
fn what_follows_a_call_that_does_not_return_is_held() {
    let mut pe = image();
    let raise = 0x1300;
    pe.code(raise, &[0xc3])
        .export("@System@@RaiseExcept$qqrv", raise);
    pe.code(F - 5, &branch(&[0xe8], F - 5, raise));
    pe.export("@Unit@H$qqrv", F - 5);
    open(&pe.build(), OpenCause::HeldElsewhere);
}

/// The RTL goes to the second jump of the stub of a finally, 5 bytes after
/// the only address that the file has.
#[test]
fn the_stub_of_a_frame_is_entered_by_the_rtl() {
    // The target of a call is a start only when it is aligned.
    let framed = |padding| {
        let mut code = Code::default();
        // push ebp; mov ebp, esp
        code.place("start").put(&[0x55, 0x8b, 0xec]);
        opens_a_frame(&mut code, "handler of start");
        code.put(&vec![0x90; padding]);
        closes_a_frame(&mut code, ["handler of start", "body", "next"]);
        code.put(&[0x5d, 0xc3]);
        code.runtime("handler", &[0xc3], &[0xc3]);
        code
    };
    let aligned = |code: &Code| (code.at("handler of start") + 5).is_multiple_of(4);
    let code = (0..4).map(framed).find(aligned).unwrap();
    let mut pe = code.image(true);
    pe.relocations.extend(code.addresses());
    let body = code.at("handler of start") + 5;
    let caller = 0x1f00;
    enters(&mut pe, caller, &branch(&[0xe8], caller + 5, body));
    let edge = (caller, caller + 5, EdgeKind::Call);
    let expected = CallerState::Open(OpenCause::HeldElsewhere);
    let (state, edges) = asked(&pe.build(), body);
    assert_eq!(state, expected);
    assert!(edges.is_empty() || edges == [edge], "{edges:?}");
}

/// `mov eax, 7; <code>` at H, exported, before G.
fn before(pe: &mut Pe, code: &[u8]) -> u32 {
    let at = 0x10f0;
    put(pe, at, &[&[0xb8, 7, 0, 0, 0], code]);
    pe.export("@Unit@H$qqrv", at);
    at + 5
}

/// Relocates the dword at 0x404014, with the address of `target`.
fn point(pe: &mut Pe, target: u32) {
    pe.data[0x14..0x18].copy_from_slice(&(BASE as u32 + target).to_le_bytes());
    pe.relocations.push(0x4014);
}

/// `call [0x404014]; ret`.
const BY_POINTER: [u8; 7] = [0xff, 0x15, 0x14, 0x40, 0x40, 0, 0xc3];

/// The caller gives EAX a value before the call, and code that enters it after
/// that gives another one.
#[test]
fn a_way_into_the_middle_of_a_caller_leaves_the_list_open() {
    let pointed = |target| {
        let mut pe = image();
        let site = before(&mut pe, &BY_POINTER);
        pe.relocations.push(site + 2);
        point(&mut pe, target);
        pe
    };
    let inside = OpenCause::InsidePointed;
    assert_eq!(open(&pointed(G + 5).build(), inside), [CALLED]);
    // Its start is no other way in.
    closed(&pointed(G), &[CALLED]);
    // `push offset G + 5; ret`.
    let mut pe = image();
    let site = before(&mut pe, &[0x68, 0, 0, 0, 0, 0xc3]);
    pe.pointer(site + 1, G + 5);
    assert_eq!(open(&pe.build(), inside), [CALLED]);
    // The caller has no name.
    let mut pe = pointed(H + 5);
    enters(&mut pe, G, &branch(&[0xe8], G + 5, H));
    let call = branch(&[0xe8], H + 5, F);
    put(&mut pe, H, &[&[0xb8, 5, 0, 0, 0], &call, &[0xc3]]);
    let edge = (H, H + 5, EdgeKind::Call);
    assert_eq!(open(&pe.build(), inside), [edge]);

    let mut pe = image();
    let call = branch(&[0xe8], 0x10f5, G + 5);
    before(&mut pe, &[&call[..], &[0xc3]].concat());
    assert_eq!(open(&pe.build(), OpenCause::InsideCalled), [CALLED]);
    // No flow has the call.
    let mut pe = image();
    pe.code(0x1800, &branch(&[0xe8], 0x1800, G + 5));
    assert_eq!(open(&pe.build(), OpenCause::InsideCalled), [CALLED]);
    // `mov esi, imm32; add al, al` has it from its second byte on.
    let mut pe = image();
    before(
        &mut pe,
        &[&[0xbe][..], &branch(&[0xe8], 0x10f6, G + 5), &[0xc0, 0xc3]].concat(),
    );
    closed(&pe, &[CALLED]);
    // `mov esi, imm32; inc eax` has it, and `test edx, edx; je +2; jmp eax;
    // jmp` to it is a flow that is not whole.
    let mut pe = image();
    let code = [&[0xbe][..], &branch(&[0xe8], 0x1821, G + 5), &[0xc0, 0xc3]].concat();
    pe.code(0x1820, &code).export("@Unit@Whole$qqrv", 0x1820);
    closed(&pe, &[CALLED]);
    let weak = [0x85, 0xd2, 0x74, 2, 0xff, 0xe0, 0xeb, 0x19];
    pe.code(0x1800, &weak).export("@Unit@Weak$qqrv", 0x1800);
    assert_eq!(open(&pe.build(), OpenCause::InsideCalled), [CALLED]);

    // An address in the middle that is a start too is a caller of its own, and
    // so counts as one, by whatever it is entered.
    let mut pe = pointed(G + 5);
    pe.export("@Unit@Inner$qqrv", G + 5);
    let inner = (G + 5, G + 5, EdgeKind::Call);
    let (state, mut edges) = asked(&pe.build(), F);
    edges.sort_unstable();
    assert_eq!((state, edges), (CallerState::Closed, vec![CALLED, inner]));
}

/// A long function has the bytes of a call to the middle of G in a `mov`. A quota that
/// cuts its flow short leaves open whether they are one, and is told.
#[test]
fn a_quota_never_turns_bytes_into_a_call_to_the_middle_of_a_caller() {
    let mut pe = image();
    let at = 0x1800;
    let mov = [
        &[0xbe][..],
        &branch(&[0xe8], at + 101, G + 5),
        &[0xc0, 0xc3],
    ]
    .concat();
    pe.code(at, &[&[0x90; 100][..], &mov].concat())
        .export("@Unit@Long$qqrv", at);
    let data = pe.build();
    let limits = CfgLimits::for_budget(&Budget::default(), u64::from(IMAGE_SIZE));
    let mut seen = [0; 2];
    for flow_work in (0..20_000).step_by(20) {
        let session = CfgLimits {
            flow_work,
            ..limits
        };
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::with_session_limits(&view, &mut budget, session);
        match answer(&mut analysis, F).0 {
            CallerState::Closed => seen[1] += 1,
            CallerState::Refused(_) => seen[0] += 1,
            state => panic!("{flow_work}: {state:?}"),
        }
    }
    assert!(seen.iter().all(|&count| count > 50), "{seen:?}");
}

/// A function at `at` whose two tables take each other away until the rounds end. Past
/// one of them it runs `code`, which no flow under that fixed limit has.
fn rounds(pe: &mut Pe, at: u32, code: impl FnOnce(u32) -> Vec<u8>) {
    unnamed_rounds(pe, at, code);
    pe.export(&format!("@Unit@Rounds{at:x}$qqrv"), at);
}

fn unnamed_rounds(pe: &mut Pe, at: u32, code: impl FnOnce(u32) -> Vec<u8>) {
    let table = |pe: &mut Pe, site: u32, table: u32, entries: &[u32]| {
        pe.code(site, &[0xff, 0x24, 0x85]).pointer(site + 3, table);
        for (slot, &entry) in (table..).step_by(4).zip(entries) {
            pe.pointer(slot, entry);
        }
    };
    let (end, first, second) = (at + 0x300, at + 0x80, at + 0x200);
    let code = code(end);
    // `and eax, 3; jmp [eax*4 + second]`.
    pe.code(at, &[0x83, 0xe0, 3]);
    table(pe, at + 3, second, &[first, first]);
    // `cmp eax, 1; ja -0dh; jmp [eax*4 + second + 8]`, whose table is the end of
    // the other one.
    pe.code(first, &[0x83, 0xf8, 1, 0x77, 0xf3]);
    table(pe, first + 5, second + 8, &[end, end + code.len() as u32]);
    pe.code(at + 0x78, &[0xc3]);
    put(pe, end, &[&code, &[0xc3]]);
}

const LIMIT: CallerState = limited(CfgResource::RecoveryRounds);

const fn limited(by: CfgResource) -> CallerState {
    CallerState::Refused(Exhaustion::Cfg(by))
}

/// A function that a fixed limit cuts short jumps to the middle of G. That limit is
/// told as a quota is, when only the whole flow would show that the jump runs.
#[test]
fn a_fixed_limit_of_a_flow_that_may_enter_a_caller_is_told() {
    let mut pe = image();
    rounds(&mut pe, 0x1800, |at| past_a_call(at, G + 5));
    assert_eq!(asked(&pe.build(), F).0, LIMIT);
    let mut pe = image();
    rounds(&mut pe, 0x1800, |at| branch(&[0xe9], at, G + 5));
    assert_eq!(open(&pe.build(), OpenCause::InsideJumped), [CALLED]);
}

/// What a limit left open is worth something only when nothing else opens the list, in
/// the same caller or in one after it, and when it leads to the branch.
#[test]
fn a_limit_of_the_code_before_a_function_hides_no_other_reason() {
    // The flow right before the function ends at a limit, so it may run into it.
    let function = 0x1b10;
    let image = || {
        let mut pe = image();
        rounds(&mut pe, 0x1800, |_| Vec::new());
        pe.code(function, &[0x89, 0xc1, 0xc3]);
        enters(&mut pe, H, &branch(&[0xe8], H + 5, function));
        pe
    };
    let found = |pe: &Pe| asked(&pe.build(), function).0;
    assert_eq!(found(&image()), LIMIT);
    let mut pe = image();
    enters(&mut pe, K, &branch(&[0xe8], K + 5, H + 5));
    assert_eq!(found(&pe), CallerState::Open(OpenCause::InsideCalled));
    // No flow has this call.
    let mut pe = image();
    pe.code(0x1700, &branch(&[0xe8], 0x1700, function));
    assert_eq!(found(&pe), CallerState::Open(OpenCause::SiteUnverified));
}

#[test]
fn a_limit_adds_nothing_to_a_call_that_its_flow_leaves_open() {
    // `test eax, eax; je over; jmp eax` before what reaches the limit. Without it the call is as
    // open as its bytes are.
    let blocks = limited(CfgResource::Blocks);
    for (opcode, before, state) in [
        (0xe8, &[][..], CallerState::Open(OpenCause::InsideCalled)),
        (0xe9, &[], CallerState::Open(OpenCause::InsideJumped)),
        // `call edx`
        (0xe9, &[0xff, 0xd2], blocks),
    ] {
        let mut code = vec![0x85, 0xc0, 0x74, 2, 0xff, 0xe0];
        code.extend(BLOCK.repeat(33_000));
        code.extend(before);
        let site = LARGE + code.len() as u32;
        code.extend(branch(&[opcode], site, G + 5));
        code.push(0xc3);
        assert_eq!(asked(&large(&mut image(), &code), F).0, state);
    }
}

#[test]
fn a_way_that_is_certain_needs_nothing_from_a_limit() {
    let cut = |target: u32| {
        let mut pe = image();
        rounds(&mut pe, 0x1800, |at| past_a_call(at, target));
        pe
    };
    assert_eq!(asked(&cut(G + 5).build(), F).0, LIMIT);
    // `mov eax, 5; test edx, edx; je +5; call F; ret`, whose `je` is the way to H + 14.
    let mut pe = cut(H + 14);
    let call = branch(&[0xe8], H + 9, F);
    put(
        &mut pe,
        H,
        &[&[0xb8, 5, 0, 0, 0, 0x85, 0xd2, 0x74, 5], &call, &[0xc3]],
    );
    pe.export("@Unit@Around$qqrv", H);
    let edges = [CALLED, (H, H + 9, EdgeKind::Call)];
    closed(&pe, &edges);

    // To the same address, to another one, and into another caller.
    for at in [G + 5, G + 3] {
        let mut pe = cut(G + 5);
        point(&mut pe, at);
        assert_eq!(open(&pe.build(), OpenCause::InsidePointed), [CALLED]);
    }
    let mut pe = cut(G + 5);
    enters(&mut pe, H, &branch(&[0xe8], H + 5, F));
    point(&mut pe, H + 5);
    let edges = [CALLED, (H, H + 5, EdgeKind::Call)];
    assert_eq!(open(&pe.build(), OpenCause::InsidePointed), edges);
}

/// Where a function that does not fit in the first section starts.
const LARGE: u32 = 0x10000;

/// The image of `pe` with `code` at [`LARGE`], exported. It is so large that the limit
/// of a flow comes before the quota of the session.
fn large(pe: &mut Pe, code: &[u8]) -> Vec<u8> {
    pe.export("@Unit@Large$qqrv", LARGE);
    with_section(pe.build(), LARGE, code, 0x80_0000, CODE)
}

/// `je +0`, a block of two bytes.
const BLOCK: [u8; 2] = [0x74, 0];

/// Each fixed limit of one flow that cuts short a function before or past its way into
/// the middle of a caller, which comes past a call.
#[test]
fn each_limit_of_a_flow_that_may_enter_a_caller_is_told() {
    for (opcode, count, state) in [
        (0xe8, 33_000, limited(CfgResource::Blocks)),
        (0xe8, 30_000, CallerState::Open(OpenCause::InsideCalled)),
        (0xe9, 33_000, limited(CfgResource::Blocks)),
        (0xe9, 30_000, CallerState::Open(OpenCause::InsideJumped)),
    ] {
        let mut pe = image();
        let late = LARGE + 0x1_1000;
        let mut code = BLOCK.repeat(count);
        // `call edx`
        code.extend([0xff, 0xd2]);
        let site = LARGE + code.len() as u32;
        code.extend(branch(&[opcode], site, late + CALLER + 5));
        code.push(0xc3);
        code.resize((late - LARGE) as usize, 0xcc);
        code.extend(caller(&mut pe, late));
        assert_eq!(asked(&large(&mut pe, &code), F).0, state);
    }

    // `jmp far`, the jump to G, and more bytes than a flow spans before the one back.
    let long = [0x81, 0xbc, 0x24, 0, 1, 0, 0, 0, 0, 0, 0];
    let mut code = branch(&[0xe9], LARGE, LARGE + 12);
    code.extend(past_a_call(LARGE + 5, G + 5));
    code.extend(long.repeat(23_900));
    let site = LARGE + code.len() as u32;
    code.extend(branch(&[0xe9], site, LARGE + 5));
    let state = asked(&large(&mut image(), &code), F).0;
    assert_eq!(state, limited(CfgResource::Span));

    // `cmp ecx, 3999; ja next; jmp [table + ecx*4]`, 17 times for one table.
    let (tables, entries) = (17, 4000);
    let mut pe = image();
    let targets = LARGE + 19 * tables + 7;
    let table = (targets + entries).next_multiple_of(4);
    let mut code = Vec::new();
    for _ in 0..tables {
        code.extend([0x81, 0xf9, 0x9f, 0x0f, 0, 0, 0x0f, 0x87, 7, 0, 0, 0]);
        code.extend([0xff, 0x24, 0x8d]);
        pe.relocations.push(LARGE + code.len() as u32);
        code.extend((BASE as u32 + table).to_le_bytes());
    }
    code.extend(past_a_call(LARGE + 19 * tables, G + 5));
    code.resize((table - LARGE) as usize, 0xc3);
    for entry in 0..entries {
        pe.relocations.push(table + 4 * entry);
        code.extend((BASE as u32 + targets + entry).to_le_bytes());
    }
    let state = asked(&large(&mut pe, &code), F).0;
    assert_eq!(state, limited(CfgResource::Edges));
}

/// A jump past the span of a flow is under that limit only when it stays in the section.
/// Past the end of the section no limit lets the flow go on, so the jump to the middle of G
/// after a call counts as in an exact flow, also when a `jmp ecx` leaves another path open. Before
/// any call it runs all the same.
#[test]
fn a_jump_to_another_section_is_under_no_limit() {
    let (span, end) = (0x4_0000, 0x5_0000);
    let jumped = CallerState::Open(OpenCause::InsideJumped);
    let span_ends = limited(CfgResource::Span);
    for (to, past, open) in [
        (LARGE + span, span_ends, span_ends),
        (LARGE + end, jumped, jumped),
        (LARGE + end + 0x10, jumped, jumped),
    ] {
        let jump = LARGE + 8;
        // `je +2; jmp ecx`.
        let opens = [&[0x74, 2, 0xff, 0xe1][..], &past_a_call(jump + 4, G + 5)].concat();
        for (jump, state) in [
            (branch(&[0xe9], jump, G + 5), jumped),
            (past_a_call(jump, G + 5), past),
            (opens, open),
        ] {
            // `test edx, edx; je <to>; <jump>`.
            let mut code = [&[0x85, 0xd2][..], &branch(&[0x0f, 0x84], LARGE + 2, to)].concat();
            code.extend(jump);
            code.resize(end as usize, 0x90);
            let mut pe = image();
            pe.export("@Unit@Large$qqrv", LARGE);
            let data = with_section(pe.build(), LARGE, &code, end, CODE);
            let data = with_section(data, LARGE + end, &[0xc3; 0x1000], 0x1000, CODE);
            assert_eq!(asked(&data, F).0, state, "{to:x}");
        }
    }
    // The last instruction of the section goes nowhere, so the flow leaves more than a jump out, and
    // the second search finds the jump.
    let last = LARGE + 0xfff;
    let mut code = [&[0x85, 0xd2][..], &branch(&[0x0f, 0x84], LARGE + 2, last)].concat();
    code.extend(past_a_call(LARGE + 8, G + 5));
    code.resize(0x1000, 0x90);
    let mut pe = image();
    pe.export("@Unit@Large$qqrv", LARGE);
    let data = with_section(pe.build(), LARGE, &code, 0x1000, CODE);
    assert_eq!(asked(&data, F).0, jumped);
}

/// A function before the caller jumps past its span, which may lead to that call. The limit
/// is all that leaves it open.
#[test]
fn a_neighbour_that_the_span_cuts_is_told_as_a_limit() {
    for (to, state) in [
        (LARGE + 0x4_0000, limited(CfgResource::Span)),
        (LARGE + 0x20, CallerState::Closed),
    ] {
        let mut code = branch(&[0xe9], LARGE, to);
        code.resize(0x10, 0xcc);
        code.extend([0xb8, 5, 0, 0, 0]);
        code.extend(branch(&[0xe8], LARGE + 0x15, F));
        code.push(0xc3);
        code.resize(0x20, 0xcc);
        code.resize(0x5_0000, 0xc3);
        let mut pe = image();
        pe.export("@Unit@Next$qqrv", LARGE + 0x10);
        assert_eq!(asked(&large(&mut pe, &code), F).0, state, "{to:x}");
    }
}

/// `count` exception frames, each one in the one before, at `at`. The handler of the
/// last one jumps to the middle of the late caller past a call.
fn handles(count: usize) -> Pe {
    let mut pe = with_late_caller(image());
    let (handle, done, at) = (0x1700, 0x1710, 0x1800);
    pe.code(handle, &[0xc3]).code(done, &[0xc3]);
    pe.export("@System@@HandleAnyException$qqrv", handle);
    pe.export("@System@@DoneExcept$qqrv", done);
    // xor eax, eax
    let mut code = vec![0x31, 0xc0];
    let mut handlers = Vec::new();
    for _ in 0..count {
        // push ebp; push handler; push dword fs:[eax]; mov fs:[eax], esp
        code.extend([0x55, 0x68]);
        handlers.push(code.len());
        code.extend([0, 0, 0, 0, 0x64, 0xff, 0x30, 0x64, 0x89, 0x20]);
    }
    code.push(0x90);
    let here = |code: &Vec<u8>| at + code.len() as u32;
    for (depth, &field) in handlers.iter().enumerate().rev() {
        // xor eax, eax; pop edx; pop ecx; pop ecx; mov fs:[eax], edx; jmp next
        code.extend([0x31, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10]);
        let site = here(&code);
        let last = depth + 1 == count;
        code.extend(branch(&[0xe9], site, site + if last { 22 } else { 15 }));
        let handler = BASE as u32 + here(&code);
        code[field..field + 4].copy_from_slice(&handler.to_le_bytes());
        pe.relocations.push(at + field as u32);
        let site = here(&code);
        code.extend(branch(&[0xe9], site, handle));
        if last {
            // mov eax, 5
            code.extend([0xb8, 5, 0, 0, 0]);
            code.extend(past_a_call(site + 10, LATE_CALL));
        } else {
            code.extend(branch(&[0xe8], site + 5, done));
        }
    }
    code.push(0xc3);
    pe.code(at, &code).export("@Unit@Handles$qqrv", at);
    pe
}

#[test]
fn the_depth_of_the_frames_of_a_flow_that_may_enter_a_caller_is_told() {
    let whole = asked(&handles(32).build(), F).0;
    assert_eq!(whole, CallerState::Open(OpenCause::InsideJumped));
    let cut = asked(&handles(33).build(), F).0;
    assert_eq!(cut, limited(CfgResource::ExceptionDepth));
}

/// An exception frame whose `on` table has `count` clauses. Their handler jumps to the
/// middle of the late caller past a call.
fn handles_on(count: u32) -> Pe {
    let mut pe = with_late_caller(image());
    let (handle, at) = (0x1700, 0x1800);
    pe.code(handle, &[0xc3]);
    pe.export("@System@@HandleOnException$qqrv", handle);
    // xor eax, eax; push ebp; push handler; push dword fs:[eax]; mov fs:[eax], esp; nop
    let stub = at + 0x20;
    put(
        &mut pe,
        at,
        &[
            &[0x31, 0xc0, 0x55, 0x68, 0, 0, 0, 0],
            &[0x64, 0xff, 0x30, 0x64, 0x89, 0x20, 0x90],
            // xor eax, eax; pop edx; pop ecx; pop ecx; mov fs:[eax], edx; ret
            &[0x31, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10, 0xc3],
        ],
    );
    pe.pointer(at + 4, stub);
    let table = stub + 5;
    put(
        &mut pe,
        stub,
        &[&branch(&[0xe9], stub, handle), &count.to_le_bytes()],
    );
    let handler = table + 4 + 8 * count;
    for entry in (table + 4..handler).step_by(8) {
        pe.pointer(entry, 0x4020).pointer(entry + 4, handler);
    }
    // mov eax, 5
    let jump = past_a_call(handler + 5, LATE_CALL);
    put(&mut pe, handler, &[&[0xb8, 5, 0, 0, 0], &jump]);
    pe.export("@Unit@Handles$qqrv", at);
    pe
}

#[test]
fn the_clauses_of_a_frame_that_may_enter_a_caller_are_told() {
    let whole = asked(&handles_on(64).build(), F).0;
    assert_eq!(whole, CallerState::Open(OpenCause::InsideJumped));
    let cut = asked(&handles_on(65).build(), F).0;
    assert_eq!(cut, limited(CfgResource::OnEntries));
}

/// Instructions that overlap, each of whose bands is settled by one round of repairs, and
/// a jump to the middle of a caller. Another round may give back an instruction that leads
/// there past a call. The overlaps leave the flow open, so that call may not return.
#[test]
fn the_repairs_of_a_flow_that_may_enter_a_caller_are_told() {
    let jumped = CallerState::Open(OpenCause::InsideJumped);
    let repairs = limited(CfgResource::OverlapRepairs);
    let past: fn(u32, u32) -> Vec<u8> = past_a_call;
    for (last, jump, state) in [
        (16, past, jumped),
        (17, past, repairs),
        (17, |at, to| branch(&[0xe9], at, to), jumped),
    ] {
        let bands = |band: u32| LARGE + 0x200 + 4 * (last - band);
        let (mut pe, late) = (image(), LARGE + 0x400);
        let mut code = Vec::new();
        for band in (0..=last).rev() {
            for inside in [1, 2] {
                let at = LARGE + code.len() as u32;
                code.extend(branch(&[0x0f, 0x84], at, bands(band) + inside));
            }
        }
        code.extend(jump(LARGE + code.len() as u32, late + CALLER + 5));
        code.resize(0x200, 0xcc);
        for band in (0..=last).rev() {
            // `mov al, 0c2h` over `ret imm16` over `jmp` to the band before this one.
            let next = if band == last { 4 * last + 4 } else { 0xf8 };
            let first = if band == 0 { 0xcc } else { 0xb0 };
            code.extend([first, 0xc2, 0xeb, next as u8]);
        }
        code.resize(0x400, 0xcc);
        code.extend(caller(&mut pe, late));
        assert_eq!(asked(&large(&mut pe, &code), F).0, state, "{last}");
    }
}

/// `mov eax, 5; jmp first; first: jmp second; second: call F; ret` in G, where a
/// function that a limit cuts short jumps to one of the two and H calls the other one. Neither
/// is aligned as a start would be.
#[test]
fn a_certain_way_wins_at_any_address() {
    let (first, second) = (G + 9, G + 13);
    for (certain, left) in [(first, second), (second, first)] {
        let mut pe = image();
        let call = branch(&[0xe8], second, F);
        pe.code(G, &[0xb8, 5, 0, 0, 0, 0xeb, 2, 0xcc, 0xcc]);
        put(&mut pe, first, &[&[0xeb, 2, 0xcc, 0xcc], &call, &[0xc3]]);
        enters(&mut pe, H, &branch(&[0xe8], H + 5, certain));
        let mut code = BLOCK.repeat(33_000);
        code.extend(branch(&[0xe9], LARGE + 66_000, left));
        code.push(0xc3);
        let edges = open(&large(&mut pe, &code), OpenCause::InsideCalled);
        assert_eq!(edges, [(G, second, EdgeKind::Call)]);
    }
}

/// Another function has the address of the table of G, which leads to the call, and a
/// limit cuts short the one that jumps to the same place.
#[test]
fn who_else_has_the_table_of_a_caller_wins_over_a_limit() {
    let mut pe = image();
    // `cmp ecx, 1; ja end; jmp [table + ecx*4]; nop; nop; jmp +1; int3; call F; ret`
    let (table, call) = (G + 0x30, G + 17);
    pe.code(G, &[0x83, 0xf9, 1, 0x77, 0x15, 0xff, 0x24, 0x8d])
        .pointer(G + 8, table);
    put(
        &mut pe,
        G + 12,
        &[
            &[0x90, 0x90, 0xeb, 1, 0xcc],
            &branch(&[0xe8], call, F),
            &[0xc3; 5],
        ],
    );
    pe.pointer(table, G + 12).pointer(table + 4, G + 26);
    rounds(&mut pe, 0x1800, |at| past_a_call(at, call));
    let edge = (G, call, EdgeKind::Call);
    assert_eq!(asked(&pe.build(), F), (LIMIT, vec![edge]));
    // `mov eax, table`.
    pe.code(K, &[0xb8])
        .pointer(K + 1, table)
        .code(K + 5, &[0xc3]);
    pe.export("@Unit@Has$qqrv", K);
    assert_eq!(open(&pe.build(), OpenCause::InsidePointed), [edge]);
}

/// A dword has the address of `nop` right before the prologue of code that runs into a
/// part of G. The four starts before the `nop` are other ones than the four before the
/// part, and one of them may be a function that a limit cuts short, which may have it. The second
/// search finds the function with the prologue in both cases.
#[test]
fn code_with_a_prologue_before_a_part_runs_into_it() {
    for whole in [true, false] {
        let mut pe = image();
        let part = 0x1c34;
        pe.code(
            G,
            &[&[0x85, 0xc9][..], &branch(&[0x0f, 0x84], G + 2, part)].concat(),
        );
        put(&mut pe, G + 8, &[&branch(&[0xe8], G + 8, F), &[0xc3]]);
        if whole {
            pe.code(0x1800, &[0xc3]).export("@Unit@Short$qqrv", 0x1800);
        } else {
            rounds(&mut pe, 0x1800, |_| vec![0x90]);
        }
        for start in [0x1c00, 0x1c10, 0x1c20] {
            pe.code(start, &[0xc3])
                .export(&format!("@Unit@S{start:x}$qqrv"), start);
        }
        // nop; nop; nop; nop; push ebp; mov ebp, esp; pop ebp, and then `inc ebx; jmp`.
        pe.code(part - 8, &[0x90, 0x90, 0x90, 0x90, 0x55, 0x8b, 0xec, 0x5d]);
        put(&mut pe, part, &[&[0x43], &branch(&[0xe9], part + 1, G + 8)]);
        point(&mut pe, part - 8);
        let state = CallerState::Open(OpenCause::InsideJumped);
        assert_eq!(asked(&pe.build(), F).0, state, "{whole}");
    }
}

/// A function that a limit cuts short may have the call to F of the one after it. The list
/// is open all the same when something else goes into that one for certain, or when that
/// function, or the one before another caller, has a `jmp eax`.
#[test]
fn a_limit_of_who_may_have_the_call_is_told_when_nothing_opens_the_list() {
    let unsettled = CallerState::Open(OpenCause::NeighbourUnsettled);
    // `test edx, edx; je +2; jmp eax`.
    let register: &[u8] = &[0x85, 0xd2, 0x74, 2, 0xff, 0xe0];
    for (jumps, first, near, state) in [
        (false, &[][..], false, limited(CfgResource::Blocks)),
        (true, &[], false, CallerState::Open(OpenCause::InsideJumped)),
        (false, register, false, unsettled),
        (false, &[], true, unsettled),
    ] {
        let mut code = [first, &BLOCK.repeat(33_000)].concat();
        code.push(0xc3);
        code.resize(code.len().next_multiple_of(16), 0xcc);
        let at = LARGE + code.len() as u32;
        code.extend([0xb8, 5, 0, 0, 0]);
        code.extend(branch(&[0xe8], at + 5, F));
        code.push(0xc3);
        code.resize(code.len().next_multiple_of(16), 0xcc);
        let after = LARGE + code.len() as u32;
        code.extend([0xb8, 5, 0, 0, 0]);
        code.extend(branch(&[0xe9], after + 5, at + 5));
        let mut pe = image();
        pe.export("@Unit@Next$qqrv", at);
        if jumps {
            pe.export("@Unit@Jumps$qqrv", after);
        }
        if near {
            enters(&mut pe, 0x10c0, &[0xff, 0xe0]);
            fence(&mut pe);
        }
        assert_eq!(asked(&large(&mut pe, &code), F).0, state, "{jumps} {near}");
    }
}

/// More rounds may settle the `jmp eax` as well, as when they give its block to another
/// table, so that jump is no reason of its own.
#[test]
fn a_flow_whose_rounds_end_is_told_whatever_else_it_leaves_open() {
    let mut pe = image();
    unnamed_rounds(&mut pe, 0x1802, |_| vec![0x90]);
    // `cmp eax, 3; ja +6bh` for the `and` before its first table, with `jmp eax` there.
    pe.code(0x1800, &[0x83, 0xf8, 3, 0x77, 0x6b]);
    pe.code(0x1870, &[0xff, 0xe0]);
    pe.export("@Unit@Rounds$qqrv", 0x1800);
    enters(&mut pe, 0x1c00, &branch(&[0xe8], 0x1c05, F));
    assert_eq!(asked(&pe.build(), F).0, LIMIT);
}

/// `test ecx, ecx; je part; call F; ret`, whose part comes right after a `ret` that only
/// a function that a limit cuts short has. Who jumps to the part for certain needs
/// nothing from that limit.
#[test]
fn a_limit_of_who_may_fall_into_a_part_is_told() {
    let blocks = limited(CfgResource::Blocks);
    let jumped = CallerState::Open(OpenCause::InsideJumped);
    let (call, whole) = (LARGE + 8, LARGE + 0x20);
    for (count, jumps, state) in [
        (1_000, false, CallerState::Closed),
        (33_000, false, blocks),
        (33_000, true, jumped),
    ] {
        let part = whole + 2 * count + 1;
        let mut code = vec![0x85, 0xc9];
        code.extend(branch(&[0x0f, 0x84], LARGE + 2, part));
        code.extend(branch(&[0xe8], call, F));
        code.push(0xc3);
        code.resize(0x10, 0xcc);
        code.extend(branch(&[0xe9], LARGE + 0x10, part));
        code.resize(0x20, 0xcc);
        code.extend(BLOCK.repeat(count as usize));
        code.extend([0xc3, 0x43]);
        code.extend(branch(&[0xe9], part + 1, call));
        let mut pe = image();
        pe.export("@Unit@Long$qqrv", whole);
        if jumps {
            pe.export("@Unit@Jumps$qqrv", LARGE + 0x10);
        }
        let (found, edges) = asked(&large(&mut pe, &code), F);
        assert_eq!(found, state, "{count} {jumps}");
        assert!(edges.contains(&(LARGE, call, EdgeKind::Call)));
    }
}

/// `nop` right before F, which runs into it. Who goes there by an exact flow is a
/// caller that the list does not have.
#[test]
fn who_goes_to_the_bytes_before_the_function_leaves_the_list_open() {
    let image = || {
        let mut pe = image();
        fence(&mut pe);
        pe.code(F - 2, &[0xc3, 0x90]);
        pe
    };
    closed(&image(), &[CALLED]);
    for opcode in [&[0xe8][..], &[0xe9], &[0x0f, 0x84]] {
        for at in [H, 0x1800] {
            let mut pe = image();
            enters(&mut pe, at, &branch(opcode, at + 5, F - 1));
            let edges = open(&pe.build(), OpenCause::EnteredBefore);
            assert_eq!(edges, [CALLED], "{at:x} {opcode:x?}");
            // It does not get to F from the `ret`.
            let mut pe = image();
            enters(&mut pe, at, &branch(opcode, at + 5, F - 2));
            closed(&pe, &[CALLED]);
        }
        // No flow has the branch, and the address may be the one of data.
        let mut pe = image();
        pe.code(0x1800, &branch(opcode, 0x1800, F - 1));
        closed(&pe, &[CALLED]);
    }
    let mut pe = image();
    point(&mut pe, F - 1);
    closed(&pe, &[CALLED]);
    let mut pe = image();
    rounds(&mut pe, 0x1800, |at| past_a_call(at, F - 1));
    let entered = CallerState::Open(OpenCause::EnteredBefore);
    assert_eq!(asked(&pe.build(), F).0, entered);
}

/// The address of the `nop` right before F in a dword may be the one of data. It is code
/// when an exact flow calls by that dword.
#[test]
fn who_calls_by_a_dword_the_bytes_before_the_function_leaves_the_list_open() {
    let image = |opcode: &[u8], named: bool| {
        let mut pe = image();
        fence(&mut pe);
        pe.code(F - 2, &[0xc3, 0x90]);
        point(&mut pe, F - 1);
        put(&mut pe, 0x1800, &[opcode, &BY_POINTER[2..]]);
        pe.relocations.push(0x1802);
        if named {
            pe.export("@Unit@By$qqrv", 0x1800);
        }
        pe
    };
    let edges = open(
        &image(&[0xff, 0x15], true).build(),
        OpenCause::EnteredBefore,
    );
    assert_eq!(edges, [CALLED]);
    // `push [dword]; ret` goes there too, and `mov ecx, [dword]; ret` only reads the address.
    let edges = open(
        &image(&[0xff, 0x35], true).build(),
        OpenCause::EnteredBefore,
    );
    assert_eq!(edges, [CALLED]);
    closed(&image(&[0x8b, 0x0d], true), &[CALLED]);
    // No flow has the instruction.
    closed(&image(&[0xff, 0x15], false), &[CALLED]);
}

/// The name of an export right before F may say that it is of data, and one with only an
/// ordinal says nothing.
#[test]
fn an_export_of_the_bytes_before_the_function_leaves_the_list_open_without_a_name() {
    let mut pe = image();
    fence(&mut pe);
    pe.code(F - 2, &[0xc3, 0x90]);
    pe.export("@Unit@Z@", F - 1);
    let mut data = pe.build();
    assert_eq!(asked(&data, F), (CallerState::Closed, vec![CALLED]));
    unname_the_last(&mut data);
    assert_eq!(open(&data, OpenCause::EnteredBefore), [CALLED]);
}

/// Only a call tells of the routine that jumps to the middle of G, and none of the
/// starts that are asked about its address is it.
#[test]
fn a_routine_that_is_called_enters_a_caller() {
    let image = |call: Option<u32>| {
        let mut pe = image();
        let at = 0x1800;
        put(&mut pe, at, &[&branch(&[0xe9], at, G + 5)]);
        if let Some(site) = call {
            pe.code(site, &branch(&[0xe8], site, at));
        }
        pe
    };
    closed(&image(None), &[CALLED]);
    // No flow has the call. The routine is a start by it, whose flow lacks only what is out of it.
    let mut pe = image(Some(0x1900));
    assert_eq!(open(&pe.build(), OpenCause::InsideJumped), [CALLED]);
    // `je +2; jmp ecx` leaves another path of it open.
    let jump = branch(&[0xe9], 0x1804, G + 5);
    put(&mut pe, 0x1800, &[&[0x74, 2, 0xff, 0xe1], &jump]);
    closed(&pe, &[CALLED]);
    let mut pe = image(None);
    enters(&mut pe, H, &branch(&[0xe8], H + 5, 0x1800));
    assert_eq!(open(&pe.build(), OpenCause::InsideJumped), [CALLED]);
    // A limit cuts the routine short before its jump.
    let mut pe = self::image();
    fence(&mut pe);
    for start in [0x1a00, 0x1a10, 0x1a20, 0x1a30] {
        pe.code(start, &[0xc3])
            .export(&format!("@Unit@S{start:x}$qqrv"), start);
    }
    unnamed_rounds(&mut pe, 0x1800, |at| past_a_call(at, G + 5));
    closed(&pe, &[CALLED]);
    enters(&mut pe, H, &branch(&[0xe8], H + 5, 0x1800));
    assert_eq!(asked(&pe.build(), F).0, LIMIT);
}

/// Code that jumps to the call of G brings another value there.
/// The work of one question about F, whose state is `state`.
#[track_caller]
fn work_of(pe: &Pe, state: CallerState) -> u64 {
    let data = pe.build();
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    // What every question of the image needs is not counted.
    answer(&mut analysis, H);
    let before = analysis.budget().used().work;
    assert_eq!(answer(&mut analysis, F).0, state);
    analysis.budget().used().work - before
}

/// The work of `count`, 2 * `count` and 3 * `count` grows by the same steps, or nearly.
#[track_caller]
fn grows_in_line(count: u32, work: impl Fn(u32) -> u64) {
    let [one, two, three] = [1, 2, 3].map(|times| work(times * count));
    let (first, second) = (two - one, three - two);
    assert!(second < first + first / 4, "{one}, {two}, {three}");
}

#[test]
fn the_calls_of_one_block_are_looked_at_in_one_pass() {
    // Every call goes to the second one, in the middle of the block that calls F.
    grows_in_line(250, |count| {
        let mut pe = image();
        let mut at = 0x1800;
        for _ in 0..count {
            pe.code(at, &branch(&[0xe8], at, 0x1805));
            at += 5;
        }
        put(&mut pe, at, &[&branch(&[0xe8], at, F), &[0xc3]]);
        pe.export("@Unit@Many$qqrv", 0x1800);
        work_of(&pe, CallerState::Open(OpenCause::InsideCalled))
    });
}

#[test]
fn a_jump_into_the_middle_of_a_caller_leaves_the_list_open() {
    let to = |at: u32, opcode: &[u8], target: u32| {
        let mut pe = image();
        fence(&mut pe);
        enters(&mut pe, at, &branch(opcode, at + 5, target));
        pe
    };
    // From after G, and from far before it, with other starts in between.
    for at in [K, 0x1600, 0x1020] {
        for opcode in [&[0xe9][..], &[0x0f, 0x84]] {
            let mut pe = to(at, opcode, G + 5);
            for start in [0x10a0, 0x10b0, 0x10c0, 0x10d0] {
                pe.code(start, &[0xc3])
                    .export(&format!("@Unit@C{start:x}$qqrv"), start);
            }
            assert_eq!(
                open(&pe.build(), OpenCause::InsideJumped),
                [CALLED],
                "{at:x} {opcode:x?}"
            );
            // `call edx` before the jump, and then `je +2; jmp ecx` before both.
            let past = |at| [&[0xff, 0xd2], &branch(opcode, at + 2, G + 5)[..]].concat();
            enters(&mut pe, at, &past(at + 5));
            let edges = open(&pe.build(), OpenCause::InsideJumped);
            assert_eq!(edges, [CALLED], "{at:x} {opcode:x?}");
            if at > G {
                enters(
                    &mut pe,
                    at,
                    &[&[0x74, 2, 0xff, 0xe1][..], &past(at + 9)].concat(),
                );
                let edges = open(&pe.build(), OpenCause::InsideJumped);
                assert_eq!(edges, [CALLED], "{at:x} {opcode:x?}");
            }
        }
    }
    // Two bytes, `jmp` and `jne`.
    for opcode in [0xeb, 0x75] {
        let mut pe = image();
        fence(&mut pe);
        enters(&mut pe, H, &[opcode, (G + 5).wrapping_sub(H + 7) as u8]);
        assert_eq!(open(&pe.build(), OpenCause::InsideJumped), [CALLED]);
    }
    // `dec edx; jne +2; nop; nop; ret` after the call. The `nop` does not go back
    // to it.
    let mut pe = to(K, &[0xe9], G + 13);
    pe.code(G + 10, &[0x4a, 0x75, 2, 0x90, 0x90, 0xc3]);
    closed(&pe, &[CALLED]);
    // The second byte of its `mov`.
    assert_eq!(
        open(&to(K, &[0xe9], G + 1).build(), OpenCause::InsideJumped),
        [CALLED]
    );

    // No flow has the jump, which `indexed-owners` then speaks of.
    let mut pe = image();
    fence(&mut pe);
    pe.code(0x1800, &branch(&[0xe9], 0x1800, G + 5));
    closed(&pe, &[CALLED]);
    // Only a call says that this one starts there, and it is certain.
    enters(&mut pe, 0x1700, &branch(&[0xe8], 0x1705, 0x1800));
    assert_eq!(open(&pe.build(), OpenCause::InsideJumped), [CALLED]);
    // `mov esi, imm32; add al, al` has it from its second byte on.
    let mut pe = image();
    fence(&mut pe);
    let code = [&[0xbe][..], &branch(&[0xe9], K + 6, G + 5), &[0xc0]].concat();
    enters(&mut pe, K, &code);
    closed(&pe, &[CALLED]);
}

/// The index of the code has no start for this one.
#[test]
fn an_export_without_a_name_in_the_middle_of_a_caller_counts() {
    let mut data = image().export("Zebra", G + 5).build();
    let header = HEADERS + TEXT_RAW + (EXPORT_RVA - DATA_RVA) as usize;
    put32(&mut data, header + 24, 1);
    assert_eq!(open(&data, OpenCause::InsideNamed), [CALLED]);
}

/// `test edx, edx; je +2; jmp eax; jmp` to the call of G leaves a path open, and
/// the flow follows its jump.
#[test]
fn a_jump_of_an_open_flow_leaves_the_list_open() {
    let mut pe = image();
    let code = [0x85, 0xd2, 0x74, 2, 0xff, 0xe0];
    enters(
        &mut pe,
        0x1020,
        &[&code[..], &branch(&[0xe9], 0x102b, G + 5)].concat(),
    );
    for start in [0x10a0, 0x10b0, 0x10c0, 0x10d0] {
        pe.code(start, &[0xc3])
            .export(&format!("@Unit@C{start:x}$qqrv"), start);
    }
    assert_eq!(open(&pe.build(), OpenCause::InsideJumped), [CALLED]);
}

/// `test edx, edx; je part; ret`, and the part, which calls F right after `ret
/// 9090h` of another function.
#[test]
fn a_jump_into_the_instruction_that_guards_a_part_leaves_the_list_open() {
    let part = G + 0x20;
    let edge = (G, part, EdgeKind::Call);
    // The byte before the `ret` is `mov eax`, which takes it in.
    for inside in [0, 1, 2, u32::MAX] {
        let mut pe = image();
        fence(&mut pe);
        pe.code(G, &[0x85, 0xd2, 0x74, 0x1c, 0xc3])
            .code(G + 5, &[0xcc; 6]);
        put(&mut pe, part, &[&branch(&[0xe8], part, F), &[0xc3]]);
        pe.code(part - 4, &[0xb8, 0xc2, 0x90, 0x90])
            .export("@Unit@Before$qqrv", part - 3);
        enters(
            &mut pe,
            K,
            &branch(&[0xe9], K + 5, (part - 3).wrapping_add(inside)),
        );
        if inside == 0 {
            closed(&pe, &[edge]);
        } else {
            assert_eq!(open(&pe.build(), OpenCause::InsideJumped), [edge]);
        }
    }
}

/// `cmp eax, 1; ja exit; jmp [eax*4 + table]; exit: ret`, with the table after it
/// and then the call of F. The first address in the table is `jmp` to the call
/// when it is read as code. Who else reads the table may jump by it, and who
/// goes to it runs the `jmp`.
#[test]
fn who_else_uses_a_table_of_a_caller_leaves_the_list_open() {
    let (table, part) = (G + 0x10, G + 0x24);
    let edge = (G, part, EdgeKind::Call);
    let switch = || {
        let mut pe = image();
        pe.code(G, &[0x83, 0xf8, 1, 0x77, 7, 0xff, 0x24, 0x85]);
        pe.pointer(G + 8, table).code(G + 12, &[0xc3]);
        pe.pointer(table, 0x12eb).pointer(table + 4, part);
        pe.code(0x12eb, &[0xc3]);
        put(&mut pe, part, &[&branch(&[0xe8], part, F), &[0xc3]]);
        pe
    };
    closed(&switch(), &[edge]);
    let mut pe = switch();
    pe.code(0x1800, &[0xff, 0x24, 0x85]).pointer(0x1803, table);
    pe.export("@Unit@Reader$qqrv", 0x1800);
    assert_eq!(open(&pe.build(), OpenCause::InsidePointed), [edge]);
    let mut pe = switch();
    enters(&mut pe, 0x1020, &branch(&[0xe9], 0x1025, table));
    let (state, _) = asked(&pe.build(), F);
    assert!(matches!(state, CallerState::Open(_)));
}

/// `mov eax, 5; call F; ret` at the end of a section, and `jmp` to the call in the
/// next one.
#[test]
fn a_short_jump_from_another_section_leaves_the_list_open() {
    let at = 0x2ff0;
    let mut pe = image();
    enters(&mut pe, at, &branch(&[0xe8], at + 5, F));
    pe.export("@Unit@Next$qqrv", 0x3000);
    let mut next = vec![0xcc; 0x200];
    next[..2].copy_from_slice(&[0xeb, 0xf3]);
    let data = with_section(pe.build(), 0x3000, &next, 0x1000, CODE);
    let edge = (at, at + 5, EdgeKind::Call);
    assert_eq!(open(&data, OpenCause::InsideJumped), [CALLED, edge]);
    next[1] = 0xee;
    let data = with_section(pe.build(), 0x3000, &next, 0x1000, CODE);
    assert_eq!(asked(&data, F), (CallerState::Closed, vec![CALLED, edge]));
}

/// The flow of G2 goes through the call of G, so it is a caller by the same call
/// and what it brings there is read in it. The one of K leaves its own code to
/// go there, so it is no caller.
#[test]
fn a_jump_that_another_caller_by_the_same_branch_follows_is_no_way_in() {
    let before = G - 0x20;
    let mut pe = image();
    fence(&mut pe);
    enters(&mut pe, before, &branch(&[0xe9], before + 5, G + 5));
    let (state, mut edges) = asked(&pe.build(), F);
    edges.sort_unstable();
    let both = vec![(before, G + 5, EdgeKind::Call), CALLED];
    assert_eq!((state, edges), (CallerState::Closed, both.clone()));
    enters(&mut pe, K, &branch(&[0xe9], K + 5, G + 5));
    let mut edges = open(&pe.build(), OpenCause::InsideJumped);
    edges.sort_unstable();
    assert_eq!(edges, both);
}

/// `test edx, edx; je part; ret`, and the part with the call after padding.
#[test]
fn a_jump_to_the_padding_before_a_part_of_a_caller_leaves_the_list_open() {
    let part = G + 0x20;
    let caller = |goes_on: bool| {
        let mut pe = image();
        fence(&mut pe);
        pe.code(G, &[0x85, 0xd2, 0x74, 0x1c, 0xc3, 0x90]);
        let target = if goes_on { F } else { 0x1a00 };
        pe.code(0x1a00, &[0xc3]);
        put(
            &mut pe,
            part - 3,
            &[&[0x90; 3], &branch(&[0xe8], part, target), &[0xc3]],
        );
        // The call that the list has when the part has another one.
        pe.code(G + 4, &branch(&[0xe8], G + 4, F))
            .code(G + 9, &[0xc3]);
        enters(&mut pe, K, &branch(&[0xe9], K + 5, part - 2));
        pe.build()
    };
    let first = (G, G + 4, EdgeKind::Call);
    let second = (G, part, EdgeKind::Call);
    assert_eq!(
        open(&caller(true), OpenCause::InsideJumped),
        [first, second]
    );
    // From the part no edge leads to the call.
    assert_eq!(asked(&caller(false), F), (CallerState::Closed, vec![first]));
}

/// `call F; dec edx; jne end; <code>; ret` in G. Who enters after the call
/// matters when it goes back to it.
#[test]
fn what_enters_after_the_branch_counts_when_it_goes_back() {
    let after = G + 13;
    // `jmp` to the call, and `nop; nop`.
    for (code, goes_back) in [([0xeb, 0xf6], true), ([0x90, 0x90], false)] {
        let mut pe = image();
        let call = branch(&[0xe8], G + 5, F);
        let rest = [&[0x4a, 0x75, 2][..], &code, &[0xc3]].concat();
        put(&mut pe, G, &[&[0xb8, 5, 0, 0, 0], &call, &rest]);
        fence(&mut pe);
        closed(&pe, &[CALLED]);
        pe.export("@Unit@Again$qqrv", after);
        if goes_back {
            assert_eq!(open(&pe.build(), OpenCause::InsideNamed), [CALLED]);
        } else {
            closed(&pe, &[CALLED]);
        }
    }
}

/// K jumps to F, so that the flow of K has the code of F, and F has other
/// callers. When F goes back to the jump, what they give it goes there too.
#[test]
fn a_function_that_goes_back_into_a_caller_leaves_the_list_open() {
    // `mov ecx, eax; inc eax; dec edx; jne to the jump; ret`.
    let jne = branch(&[0x0f, 0x85], F + 4, K + 5);
    let f = [&[0x89, 0xc1, 0x40, 0x4a][..], &jne, &[0xc3]].concat();
    let mut pe = image();
    pe.code(F, &f);
    fence(&mut pe);
    enters(&mut pe, K, &branch(&[0xe9], K + 5, F));
    let edges = [CALLED, (K, K + 5, EdgeKind::Tail)];
    assert_eq!(open(&pe.build(), OpenCause::InsideCalled), edges);
}

/// What enters the function past its start matters only when it goes back to
/// the start.
#[test]
fn a_way_into_the_middle_of_the_function_counts_when_it_goes_back() {
    let pointed = |code: &[u8]| {
        let mut pe = image();
        pe.code(F, code);
        let site = before(&mut pe, &BY_POINTER);
        pe.relocations.push(site + 2);
        point(&mut pe, F + 2);
        pe.build()
    };
    // `mov ecx, eax; dec edx; ret` and `mov ecx, eax; dec edx; jne F; ret`.
    let ends = pointed(&[0x89, 0xc1, 0x4a, 0xc3]);
    assert_eq!(asked(&ends, F), (CallerState::Closed, vec![CALLED]));
    let goes_back = pointed(&[0x89, 0xc1, 0x4a, 0x75, 0xfb, 0xc3]);
    assert_eq!(open(&goes_back, OpenCause::InsidePointed), [CALLED]);
}

/// The image of `code`, which calls `function` and so holds it, with what the
/// frames need.
fn called(code: &mut Code) -> Pe {
    let apart = ["one", "two", "three", "four"];
    for name in apart {
        code.align().place(name).put(&[0xc3]);
    }
    code.align().place("function").put(&[0x89, 0xc1, 0xc3]);
    code.runtime("handler", &[0xc3], &[0xc3]);
    let mut pe = code.image(true);
    pe.relocations.extend(code.addresses());
    for name in apart {
        pe.export(&format!("@Unit1@{name}$qqrv"), code.at(name));
    }
    pe
}

type Writes<'a> = &'a dyn Fn(&mut Code);

/// A caller with a finally frame before its call.
fn framed(code: &mut Code) {
    // push ebp; mov ebp, esp
    code.put(&[0x55, 0x8b, 0xec]);
    opens_a_frame(code, "handler of start");
    code.put(&[0x90]);
    // The address of `next` is where the finally body returns to.
    closes_a_frame(code, ["handler of start", "body", "next"]);
    code.place("site").call("function").put(&[0x5d, 0xc3]);
}

/// The addresses in the code of an exception frame and those of a jump table
/// lead to the middle of the caller, and its flow counts with them.
#[test]
fn the_frames_and_the_tables_of_a_caller_are_no_other_way_in() {
    let tabled = |code: &mut Code| {
        // cmp eax, 1; ja last; jmp [4 * eax + table]
        code.put(&[0x83, 0xf8, 1]).short(0x77, "last");
        code.address(&[0xff, 0x24, 0x85], "table");
        code.place("table")
            .address(&[], "first")
            .address(&[], "last");
        code.place("first").put(&[0x90]).place("last");
        code.place("site").call("function").put(&[0xc3]);
    };
    let bodies: [(Writes<'_>, _); 2] = [(&framed, "next"), (&tabled, "first")];
    for (body, inner) in bodies {
        for (named, place) in [(true, inner), (false, inner), (false, "site")] {
            let mut code = Code::default();
            code.place("start");
            body(&mut code);
            let mut pe = called(&mut code);
            if !named {
                // The same address in a dword of the data.
                point(&mut pe, code.at(place));
            }
            let expected = if named {
                CallerState::Closed
            } else {
                CallerState::Open(OpenCause::InsidePointed)
            };
            let edge = (code.at("start"), code.at("site"), EdgeKind::Call);
            let found = asked(&pe.build(), code.at("function"));
            assert_eq!(found, (expected, vec![edge]), "{named}");
        }
    }
}

/// `mov dword [0x404020], next` in a caller with a `try/finally` gives someone
/// else the address of what follows it.
#[test]
fn an_address_of_a_frame_that_the_caller_keeps_leaves_the_list_open() {
    let mut code = Code::default();
    code.place("start");
    code.address(&[0xc7, 0x05, 0x20, 0x40, 0x40, 0], "next");
    framed(&mut code);
    let pe = called(&mut code);
    let edge = (code.at("start"), code.at("site"), EdgeKind::Call);
    assert_eq!(
        asked(&pe.build(), code.at("function")),
        (CallerState::Open(OpenCause::InsidePointed), vec![edge])
    );
}

/// The function is the first of its section, and the last instruction of the one
/// before is `mov eax, 9` or ends in a `ret`.
#[test]
fn code_that_runs_into_the_function_from_another_section_leaves_the_list_open() {
    let function = 0x3000;
    let edge = (G, G + 5, EdgeKind::Call);
    for (last, expected) in [
        (
            &[0xb8, 9, 0, 0, 0],
            CallerState::Open(OpenCause::NeighbourUnsettled),
        ),
        (&[0x31, 0xc0, 0x40, 0x40, 0xc3], CallerState::Closed),
    ] {
        let mut pe = image();
        enters(&mut pe, G, &branch(&[0xe8], G + 5, function));
        pe.code(0x2ffb, last).export("@Unit@Last$qqrv", 0x2ffb);
        let data = with_section(pe.build(), function, &[0x89, 0xc1, 0xc3], 0x1000, CODE);
        let (state, edges) = asked(&data, function);
        assert_eq!(state, expected);
        assert!(edges.is_empty() || edges == [edge]);
    }
}

/// Programs that enter F with another value in EAX and whose list is closed.
/// Each one breaks what [`CLOSED`] says of the program.
#[test]
fn a_closed_list_does_not_show_what_it_supposes() {
    let same = |data: &[u8]| assert_eq!(asked(data, F), (CallerState::Closed, vec![CALLED]));
    let other = [0xb8, 7, 0, 0, 0];

    // `known-addresses`. The code runs in the data and in the headers.
    let mut pe = image();
    pe.data[0x40..0x45].copy_from_slice(&other);
    pe.data[0x45..0x4a].copy_from_slice(&branch(&[0xe9], 0x4045, F));
    same(&pe.build());
    let mut data = image().build();
    data[0x300..0x305].copy_from_slice(&other);
    data[0x305..0x30a].copy_from_slice(&branch(&[0xe9], 0x305, F));
    same(&data);
    // `push F; ret` with an address that no relocation shows.
    let mut pe = image();
    let mut push = vec![0x68];
    push.extend((BASE as u32 + F).to_le_bytes());
    put(&mut pe, H, &[&other, &push, &[0xc3]]);
    pe.export("@Unit@H$qqrv", H);
    same(&pe.build());

    // `jmp 23h:F` and `xbegin F`, which no scan looks for.
    let mut far = vec![0xea];
    far.extend((BASE as u32 + F).to_le_bytes());
    far.extend([0x23, 0]);
    for code in [far, branch(&[0xc7, 0xf8], H + 5, F)] {
        let mut pe = image();
        put(&mut pe, H, &[&other, &code, &[0xc3]]);
        pe.export("@Unit@H$qqrv", H);
        fence(&mut pe);
        same(&pe.build());
    }

    // `mov edx, F - 71; dec edx; jmp edx`, to code that falls into F.
    let mut pe = image();
    let address = [&[0xba][..], &(BASE as u32 + F - 71).to_le_bytes()].concat();
    put(&mut pe, H, &[&other, &address, &[0x4a, 0xff, 0xe2]]);
    pe.export("@Unit@H$qqrv", H);
    for at in [0x1180, 0x1188, 0x1190, 0x1198] {
        pe.code(at, &[0xc3])
            .export(&format!("@Unit@B{at:x}$qqrv"), at);
    }
    pe.code(F - 72, &[0x90; 72]);
    same(&pe.build());
    // The second search finds a jump there, however far it is.
    put(&mut pe, H, &[&other, &branch(&[0xe9], H + 5, F - 72)]);
    assert_eq!(open(&pe.build(), OpenCause::EnteredBefore), [CALLED]);

    // `indexed-owners`.
    // Code after F, which goes back to its start, jumps past it. No flow has
    // that code until it has a name.
    let mut pe = image();
    pe.code(F, &[0x89, 0xc1, 0x4a, 0x75, 0xfb, 0xc3]);
    put(&mut pe, 0x1240, &[&other, &branch(&[0xe9], 0x1245, F + 2)]);
    same(&pe.build());
    pe.export("@Unit@H$qqrv", 0x1240);
    assert_eq!(open(&pe.build(), OpenCause::InsideJumped), [CALLED]);
    // One jumps into `test eax, imm32`, whose number has `jmp F`.
    let mut pe = image();
    let within = [0xa9, 0xeb, (F - (K + 8)) as u8, 0, 0];
    put(&mut pe, K, &[&[0xb8, 1, 0, 0, 0], &within, &[0xc3]]);
    pe.export("@Unit@K$qqrv", K);
    put(&mut pe, 0x1240, &[&other, &branch(&[0xe9], 0x1245, K + 6)]);
    pe.export("@Unit@H$qqrv", 0x1240);
    same(&pe.build());
}

/// The work, the memory and the session work that each of `asked` costs, one
/// after the other in the same session.
#[cfg(target_pointer_width = "64")]
fn costs(data: &[u8], limits: Option<CfgLimits>, asked: &[Option<u64>]) -> Vec<[u64; 3]> {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = match limits {
        Some(limits) => Analysis::with_session_limits(&view, &mut budget, limits),
        None => Analysis::new(&view, &mut budget),
    };
    analysis.prepare_locator().unwrap();
    let mut read = |function: &Option<u64>| {
        let used = |analysis: &mut Analysis<'_, '_>| {
            let used = analysis.budget().used();
            let session = analysis
                .session_stats()
                .map_or(0, |(stats, _)| stats.construction_work + stats.query_work);
            [used.work, used.memory_bytes, session]
        };
        let before = used(&mut analysis);
        match *function {
            None => drop(analysis.branches().unwrap()),
            Some(function) => drop(analysis.callers(Va(function)).unwrap()),
        }
        let after = used(&mut analysis);
        [0, 1, 2].map(|at| after[at] - before[at])
    };
    asked.iter().map(&mut read).collect()
}

/// A quota that ends while the registers of the function or of its caller are read refuses the list.
#[test]
fn a_quota_never_hides_a_call_by_a_register() {
    let found = CallerState::Open(OpenCause::CalledByRegister);
    let (pe, _) = image_with(&computes(F));
    cut_everywhere(&pe.build(), found, 1);
    let mut pe = image();
    put(&mut pe, F, &[&[0x90; 40], &computes(F), &[0xc3]]);
    cut_everywhere(&pe.build(), found, 1);
    let mut pe = image();
    put(&mut pe, F, &[&computes(G + 5), &[0xc3]]);
    cut_everywhere(&pe.build(), found, 1);
}

/// The registers of a caller are read once for every function that it calls.
#[test]
fn a_caller_of_two_functions_has_its_registers_read_once() {
    let second = F + 0x40;
    let work = |by_register: [u8; 4]| {
        let mut pe = image();
        pe.code(second, &[0x89, 0xc1, 0xc3]);
        let mut code = vec![0x90; 3000];
        code.extend(by_register);
        for to in [F, second] {
            code.extend(branch(&[0xe8], 0x1900 + code.len() as u32, to));
        }
        code.push(0xc3);
        pe.code(0x1900, &code).export("@Unit@Big$qqrv", 0x1900);
        let data = pe.build();
        for function in [F, second] {
            assert_eq!(asked(&data, function).0, CallerState::Closed);
        }
        let [_, first, second] = costs(&data, None, &[None, Some(va(F).0), Some(va(second).0)])[..]
        else {
            unreachable!()
        };
        [first[0], second[0]]
    };
    // xor ecx, ecx, and then call ecx or two `nop`
    let (with, without) = (
        work([0x31, 0xc9, 0xff, 0xd1]),
        work([0x31, 0xc9, 0x90, 0x90]),
    );
    assert!(with[0] > without[0] + 3000, "{with:?} {without:?}");
    assert!(with[1] < without[1] + 100, "{with:?} {without:?}");
}

/// What a scan and a question cost, to the unit, so that nothing is read or
/// kept without its charge.
#[cfg(target_pointer_width = "64")]
#[test]
fn the_costs_of_the_callers() {
    // Everything that a list looks at. Two callers, a TLS directory with two
    // callbacks, a relocated address and a `call` in the middle of one.
    let mut pe = image();
    let site = before(&mut pe, &BY_POINTER);
    pe.relocations.push(site + 2);
    // `dec edx; jne +1; nop; ret` after the call of G. Who enters at the `nop`
    // does not go back to it.
    pe.code(G + 10, &[0x4a, 0x75, 1, 0x90, 0xc3]);
    point(&mut pe, G + 13);
    enters(&mut pe, K, &branch(&[0xe8], K + 5, F));
    // One call to an address is enough, so the other is not read.
    pe.code(0x1800, &branch(&[0xe8], 0x1800, G + 13));
    pe.code(0x1810, &branch(&[0xe8], 0x1810, G + 13));
    pe.data[0xc0c..0xc10].copy_from_slice(&(BASE as u32 + 0x4c40).to_le_bytes());
    for (at, callback) in [(0xc40, 0x1700), (0xc44, 0x1704)] {
        pe.data[at..at + 4].copy_from_slice(&(BASE as u32 + callback).to_le_bytes());
    }
    let mut data = pe.build();
    put32(&mut data, OPTIONAL + 96 + 9 * 8, 0x4c00);
    put32(&mut data, OPTIONAL + 96 + 9 * 8 + 4, 24);
    let f = Some(BASE + u64::from(F));
    let g = Some(BASE + u64::from(G));
    assert_eq!(asked(&data, F).0, CallerState::Closed);
    let mut found = vec![costs(&data, None, &[None, f, f, g])];

    // An image at zero, where a branch may have 16 bits.
    let mut pe = image();
    pe.code(
        H,
        &[0x66, 0xe8, 0, 0, 0x66, 0x70, 0, 0x66, 0x0f, 0x80, 0, 0],
    );
    let mut data = pe.build();
    put32(&mut data, OPTIONAL + 28, 0);
    put32(&mut data, HEADERS + TEXT_RAW + 0x10, 0x4020);
    found.push(costs(&data, None, &[None]));

    // A caller with a frame.
    let mut code = Code::default();
    framed(code.place("start"));
    let data = called(&mut code).build();
    let function = Some(BASE + u64::from(code.at("function")));
    found.push(costs(&data, None, &[None, function]));

    // A refusal is kept when the same question would give it again, and not
    // when it is of the whole session.
    let data = image().build();
    let limits = CfgLimits::for_budget(&Budget::default(), u64::from(IMAGE_SIZE));
    let flow = CfgLimits {
        flow_work: 8,
        ..limits
    };
    let session = CfgLimits {
        session_work: 90,
        ..limits
    };
    for limits in [flow, session] {
        found.push(costs(&data, Some(limits), &[None, f, f]));
    }
    let expected: [&[[u64; 3]]; 5] = [
        &[[24719, 48, 0], [22540, 49205, 776], [2, 0, 0], [9, 64, 0]],
        &[[32980, 48, 0]],
        &[[24752, 144, 0], [17043, 53140, 800]],
        &[[24672, 48, 0], [134, 32075, 49], [2, 0, 0]],
        &[[24672, 48, 0], [130, 32011, 45], [71, 0, 25]],
    ];
    assert_eq!(found, expected);
}

/// What the dwords with one address cost grows with their number.
#[test]
fn each_dword_with_an_address_is_paid_for_once() {
    let work = |count: u32| {
        let mut pe = image();
        let first = 0x1a00;
        for slot in 0..count {
            pe.pointer(first + 4 * slot, G + 5);
        }
        let data = pe.build();
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        // It reads the tables that the search needs, and has no caller.
        answer(&mut analysis, 0x1000);
        let before = analysis.budget().used().work;
        assert_eq!(
            answer(&mut analysis, F).0,
            CallerState::Open(OpenCause::InsidePointed)
        );
        analysis.budget().used().work - before
    };
    let [few, some, many] = [32, 64, 128].map(work);
    assert!(many - some <= 3 * (some - few), "{few} {some} {many}");
}

/// `mov ecx, F - 1; inc ecx; call ecx`, whose address no relocation shows.
fn computes(to: u32) -> Vec<u8> {
    let number = (BASE as u32 + to - 1).to_le_bytes();
    [&[0xb9][..], &number, &[0x41, 0xff, 0xd1]].concat()
}

/// G with `code` before its branch to F.
fn image_with(code: &[u8]) -> (Pe, (u32, u32, EdgeKind)) {
    let mut pe = image();
    let site = put(&mut pe, G, &[code]);
    put(&mut pe, site, &[&branch(&[0xe8], site, F), &[0xc3]]);
    (pe, (G, site, EdgeKind::Call))
}

#[test]
fn a_call_by_a_register_with_the_address_opens_the_list() {
    let cause = OpenCause::CalledByRegister;
    let (pe, caller) = image_with(&computes(F));
    assert_eq!(open(&pe.build(), cause), [caller]);
    // In each of the registers, but ESP. `lea reg, [disp32]`, after `push` of those that a call
    // keeps.
    for number in [0u8, 1, 2, 3, 5, 6, 7] {
        let address = (BASE as u32 + F).to_le_bytes();
        let load = [&[0x8d, 0x05 | number << 3][..], &address].concat();
        let code = [&load[..], &[0xff, 0xd0 | number]].concat();
        let (pe, caller) = image_with(&code);
        assert_eq!(open(&pe.build(), cause), [caller], "{number}");
    }
    // With the prefixes of segments before.
    let code = [&computes(F)[..6], &[0x3e, 0x2e, 0xff, 0xd1]].concat();
    let (pe, caller) = image_with(&code);
    assert_eq!(open(&pe.build(), cause), [caller]);
    // By the function itself.
    let mut pe = image();
    put(&mut pe, F, &[&computes(F), &[0xc3]]);
    assert_eq!(open(&pe.build(), cause), [CALLED]);
    // Through the stack by ESP, whatever is there. push ecx; call [esp]; pop ecx, and then
    // call [esp+4] and call [esp+eax*4+256]
    let stack: [&[u8]; 3] = [
        &[0x51, 0xff, 0x14, 0x24, 0x59],
        &[0xff, 0x54, 0x24, 4],
        &[0xff, 0x94, 0x84, 0, 1, 0, 0],
    ];
    for code in stack {
        let (pe, caller) = image_with(code);
        assert_eq!(open(&pe.build(), cause), [caller], "{code:x?}");
    }
}

/// The registers of a function that loses track of its stack are not stated, so its calls through
/// one may enter any function.
#[test]
fn a_call_by_a_register_of_a_function_without_values_opens_the_list() {
    let lost: [&[u8]; 3] = [
        // mov eax, esp; xor eax, 5
        &[0x8b, 0xc4, 0x83, 0xf0, 5],
        // mov eax, [esp]; mov [edx], eax
        &[0x8b, 0x04, 0x24, 0x89, 0x02],
        // lea eax, [esp-4], where the call puts its return address
        &[0x8d, 0x44, 0x24, 0xfc],
    ];
    for code in lost {
        let (pe, caller) = image_with(code);
        closed(&pe, &[caller]);
        for to in [F, H] {
            let (pe, caller) = image_with(&[code, &computes(to)].concat());
            let found = open(&pe.build(), OpenCause::CalledByRegister);
            assert_eq!(found, [caller], "{code:x?}");
        }
    }
}

/// An address past the start of the function enters it too, and one past the start of a caller may
/// go on to its branch.
#[test]
fn a_call_by_a_register_past_a_start_opens_the_list() {
    let cause = OpenCause::CalledByRegister;
    // To the second byte of the function, by which it is not read, and to its last one.
    for to in [F + 1, F + 2] {
        let (pe, caller) = image_with(&computes(to));
        assert_eq!(open(&pe.build(), cause), [caller], "{to:x}");
    }
    let (pe, caller) = image_with(&computes(F + 3));
    closed(&pe, &[caller]);
    // The function has a call to the branch of its caller, to the instruction before it, or to the
    // start of the caller.
    for (to, state) in [
        (G + 5, CallerState::Open(cause)),
        (G + 1, CallerState::Open(cause)),
        (G, CallerState::Closed),
        (G - 1, CallerState::Closed),
    ] {
        let mut pe = image();
        put(&mut pe, F, &[&computes(to), &[0xc3]]);
        assert_eq!(asked(&pe.build(), F), (state, vec![CALLED]), "{to:x}");
    }
    // `dec edx; jne +1; nop; ret` after the branch of the caller. Who enters at the `nop` does not
    // go back to it.
    let mut pe = image();
    pe.code(G + 10, &[0x4a, 0x75, 1, 0x90, 0xc3]);
    enters(&mut pe, K, &branch(&[0xe8], K + 5, F));
    put(&mut pe, F, &[&computes(G + 13), &[0xc3]]);
    let edges = [CALLED, (K, K + 5, EdgeKind::Call)];
    closed(&pe, &edges);
    // What the function jumps over is not of it. jmp +1; nop; ret
    let (mut pe, caller) = image_with(&computes(F + 2));
    pe.code(F, &[0xeb, 1, 0x90, 0xc3]);
    closed(&pe, &[caller]);
    // Each caller is asked, and only of the addresses that are in it.
    let mut pe = image();
    enters(&mut pe, K, &branch(&[0xe8], K + 5, F));
    put(&mut pe, F, &[&computes(K + 5), &[0xc3]]);
    assert_eq!(open(&pe.build(), cause), edges);
    // Two callers of two functions. One calls the block of the other between its two branches, from
    // which it goes on only to the second.
    let (big, second) = (0x1900, F + 0x40);
    let mut pe = image();
    pe.code(second, &[0x89, 0xc1, 0xc3]);
    let site = put(&mut pe, K, &[&computes(big + 8)]);
    let next = put(&mut pe, site, &[&branch(&[0xe8], site, F)]);
    put(&mut pe, next, &[&branch(&[0xe8], next, second), &[0xc3]]);
    pe.export("@Unit@Both$qqrv", K);
    let first = [&branch(&[0xe8], big, F)[..], &[0x4a, 0x75, 1, 0x90]];
    let other = put(&mut pe, big, &first);
    put(&mut pe, other, &[&branch(&[0xe8], other, second), &[0xc3]]);
    pe.export("@Unit@Big$qqrv", big);
    let data = pe.build();
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    assert_eq!(answer(&mut analysis, second).0, CallerState::Open(cause));
    assert_eq!(answer(&mut analysis, F).0, CallerState::Closed);
}

#[test]
fn a_call_by_a_register_with_another_value_leaves_the_list_closed() {
    // call ecx, of which nothing is known, and call [ecx]
    for code in [
        &[0xff, 0xd1][..],
        &[0xff, 0x11],
        &computes(H),
        // call [ebx+eax*4], which is not of the stack
        &[0xff, 0x14, 0x83],
    ] {
        let (pe, caller) = image_with(code);
        closed(&pe, &[caller]);
    }
    // The address on only one of two ways, `test edx, edx; jne past; mov ecx, 5; past: call ecx`.
    let number = (BASE as u32 + F).to_le_bytes();
    let ways = [
        &[0x8d, 0x0d][..],
        &number,
        &[0x85, 0xd2, 0x75, 5, 0xb9, 5, 0, 0, 0, 0xff, 0xd1],
    ];
    let (pe, caller) = image_with(&ways.concat());
    closed(&pe, &[caller]);
    // Kept by a call of which nothing is known, `mov ebx, F - 1; inc ebx; call [ecx]; call ebx`.
    let number = (BASE as u32 + F - 1).to_le_bytes();
    let first = [&[0xbb][..], &number, &[0x43]].concat();
    let (pe, caller) = image_with(&[&first[..], &[0xff, 0x11, 0xff, 0xd3]].concat());
    closed(&pe, &[caller]);
    // The caller of another function.
    let mut pe = image();
    put(&mut pe, 0x1800, &[&computes(F), &[0xc3]]);
    pe.export("@Unit@Far$qqrv", 0x1800);
    closed(&pe, &[CALLED]);
}

/// The registers are read in functions with so many instructions in all, by address. One that is
/// left out may have the call, so the list is refused, but for one that another opens.
#[test]
fn the_calls_by_a_register_are_read_up_to_a_count_of_instructions() {
    // The caller at 0x1900 has `nops`, `code`, the call and `ret`.
    let build = |nops: u32, code: Vec<u8>| {
        let mut pe = image();
        let mut big = vec![0x90; nops as usize];
        big.extend(code);
        let site = 0x1900 + big.len() as u32;
        big.extend(branch(&[0xe8], site, F));
        big.push(0xc3);
        pe.code(0x1900, &big).export("@Unit@Big$qqrv", 0x1900);
        (pe, [CALLED, (0x1900, site, EdgeKind::Call)])
    };
    // `mov`, `inc`, two calls and `ret`.
    let own = 5;
    let (pe, edges) = build(4096 - own, computes(F));
    assert_eq!(open(&pe.build(), OpenCause::CalledByRegister), edges);
    for to in [F, F + 1] {
        let (pe, _) = build(4096 - own + 1, computes(to));
        let instructions = Exhaustion::Cfg(CfgResource::Instructions);
        let (state, _) = asked(&pe.build(), F);
        assert_eq!(state, CallerState::Refused(instructions));
    }
    // A function with no such call is not read, however long.
    let (pe, edges) = build(5000, Vec::new());
    closed(&pe, &edges);
}
