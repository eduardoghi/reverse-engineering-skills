//! What the file shows entering a part of a function, over generated images.

use super::*;
use crate::Limits;
use crate::cfg::{CfgLimits, CfgResource};

#[allow(clippy::duplicate_mod)]
#[path = "../../tests/support/constructor_images.rs"]
mod constructor_images;
#[allow(clippy::duplicate_mod)]
#[path = "../../tests/support/locate_images.rs"]
mod locate_images;
use constructor_images::{Code, closes_a_frame, opens_a_frame};
use locate_images::{BASE, DATA_RVA, EXPORT_RVA, HEADERS, OPTIONAL, Pe, TEXT_RAW, put32};

/// `mov eax, 5; mov ecx, 6; ret`, exported. The part looked at is the second
/// instruction, `G + 5..G + 10`.
const G: u32 = 0x1200;
const PART: [(u32, u32); 1] = [(G + 5, G + 10)];

fn va(rva: u32) -> Va {
    Va(BASE + u64::from(rva))
}

fn image() -> Pe {
    let mut pe = Pe::new();
    pe.relocations.push(0x4010);
    pe.data[0x10..0x14].copy_from_slice(&(BASE as u32 + 0x4020).to_le_bytes());
    pe.code(G, &[0xb8, 5, 0, 0, 0, 0xb9, 6, 0, 0, 0, 0xc3]);
    pe.export("@Unit@G$qqrv", G);
    pe
}

/// `opcode rel32` at `site` to `target`.
fn long(opcode: &[u8], site: u32, target: u32) -> Vec<u8> {
    let end = site + opcode.len() as u32 + 4;
    let relative = target.wrapping_sub(end).to_le_bytes();
    [opcode, &relative].concat()
}

/// `(at, kind, from, confirmed)`, with `from` 0 for none.
type Ways = Vec<(u32, WayKind, u32, bool)>;

fn search(
    analysis: &mut Analysis<'_, '_>,
    part: &[(u32, u32)],
    found: &mut Vec<WayIn>,
) -> Result<Searched, Stop> {
    search_in(analysis, G, part, found)
}

/// [`search`] for a part of the function at `start`.
fn search_in(
    analysis: &mut Analysis<'_, '_>,
    start: u32,
    part: &[(u32, u32)],
    found: &mut Vec<WayIn>,
) -> Result<Searched, Stop> {
    let mut session = std::mem::take(&mut analysis.callers);
    let mut places = FlowPlaces::default();
    let image = analysis.image();
    let read = analysis.with_exact_flow(va(start), |_, flow, cfg| {
        exact(flow).and_then(|flow| Ok(places.read(image, flow, cfg.parent_mut())?))
    });
    let part: Vec<_> = part.iter().map(|&(from, to)| va(from)..va(to)).collect();
    let searched = match read {
        Ok(Ok(())) => analysis.ways_into(&mut session, &places, &part, found),
        Ok(Err(stop)) => Err(stop),
        Err(error) => Err(error.into()),
    };
    analysis.callers = session;
    searched
}

fn all_of(data: &[u8], part: &[(u32, u32)]) -> (Searched, Vec<WayIn>) {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let mut found = Vec::new();
    let Ok(searched) = search(&mut analysis, part, &mut found) else {
        panic!("the search stopped");
    };
    assert!(
        found
            .iter()
            .all(|way| !way.confirmed || way.doubt.is_none())
    );
    (searched, found)
}

fn rva(va: Va) -> u32 {
    (va.0 - BASE) as u32
}

/// The ways that are not in doubt.
fn ways_of(data: &[u8], part: &[(u32, u32)]) -> (Searched, Ways) {
    let (searched, found) = all_of(data, part);
    let ways = found.iter().filter(|way| way.doubt.is_none()).map(|way| {
        let from = way.from.map_or(0, rva);
        (rva(way.at), way.kind, from, way.confirmed)
    });
    (searched, ways.collect())
}

/// `(at, into, from, why)` of the ways that are in doubt, with `from` 0 for none.
fn doubts_of(data: &[u8], part: &[(u32, u32)]) -> Vec<(u32, u32, u32, Doubt)> {
    let (_, found) = all_of(data, part);
    let doubts = found.iter().filter_map(|way| {
        let from = way.from.map_or(0, rva);
        Some((rva(way.at), rva(way.into), from, way.doubt?))
    });
    doubts.collect()
}

fn ways(pe: &Pe) -> Ways {
    ways_in(pe, PART[0])
}

fn ways_in(pe: &Pe, part: (u32, u32)) -> Ways {
    let (searched, ways) = ways_of(&pe.build(), &[part]);
    assert_eq!((searched.pointers, searched.tables), (Pointers::Read, true));
    ways
}

#[test]
fn each_way_into_the_part_is_found_with_where_the_file_shows_it() {
    assert_eq!(ways(&image()), []);

    let mut pe = image();
    pe.export("@Unit@Middle$qqrv", G + 5);
    assert_eq!(ways(&pe), [(G + 5, WayKind::Named, 0, true)]);

    let mut data = image().build();
    put32(&mut data, OPTIONAL + 16, G + 5);
    let loader = (G + 5, WayKind::Loader, 0, true);
    assert_eq!(ways_of(&data, &PART).1, [loader]);

    let mut pe = image();
    pe.data[0x14..0x18].copy_from_slice(&(BASE as u32 + G + 5).to_le_bytes());
    pe.relocations.push(0x4014);
    assert_eq!(ways(&pe), [(G + 5, WayKind::Pointed, 0x4014, true)]);

    let far = 0x1100;
    let forms: [(&[u8], WayKind); 4] = [
        (&[0xe8], WayKind::Called),
        (&[0xe9], WayKind::Jumped),
        (&[0x0f, 0x84], WayKind::Jumped),
        (&[0x3e, 0x0f, 0x8f], WayKind::Jumped),
    ];
    for (opcode, kind) in forms {
        let mut pe = image();
        pe.code(far, &[&long(opcode, far, G + 5)[..], &[0xc3]].concat());
        pe.export("@Unit@Far$qqrv", far);
        let from = far + u32::from(opcode[0] == 0x3e);
        assert_eq!(ways(&pe), [(G + 5, kind, from, true)], "{opcode:x?}");
    }
}

/// The short ones are read around the part, up to the last byte that they
/// reach on each side.
#[test]
fn a_short_branch_is_found_as_far_as_it_reaches() {
    for opcode in [0xeb, 0x74, 0xe2, 0xe3] {
        for (site, relative) in [(G + 5 - 129, 0x7f), (G + 5 + 126, 0x80), (G + 0x20, 0xe3)] {
            let mut pe = image();
            pe.code(site, &[opcode, relative, 0xc3]);
            pe.export("@Unit@Near$qqrv", site);
            assert_eq!(
                ways(&pe),
                [(G + 5, WayKind::Jumped, site, true)],
                "{opcode:x} {site:x}"
            );
        }
    }
}

#[test]
fn only_the_bytes_of_the_part_count_and_an_address_inside_an_instruction_does() {
    for (target, counts) in [(4, false), (5, true), (7, true), (9, true), (10, false)] {
        let mut pe = image();
        pe.code(0x1100, &long(&[0xe9], 0x1100, G + target));
        pe.export("@Unit@Far$qqrv", 0x1100);
        let way = (G + target, WayKind::Jumped, 0x1100, true);
        assert_eq!(ways(&pe), Vec::from_iter(counts.then_some(way)), "{target}");
    }
    let mut pe = image();
    pe.code(0x1100, &long(&[0xe9], 0x1100, G + 10));
    pe.export("@Unit@Far$qqrv", 0x1100);
    let two = [(G + 1, G + 2), (G + 10, G + 11)];
    let far = (G + 10, WayKind::Jumped, 0x1100, true);
    assert_eq!(ways_of(&pe.build(), &two).1, [far]);
}

/// `test edx, edx; jne part; mov eax, 5; part: ...`. The flow has the edge, and
/// so has a way back from below.
#[test]
fn an_edge_of_the_flow_is_no_way_in() {
    let mut pe = image();
    let part = G + 9;
    let code = [
        0x85, 0xd2, 0x75, 5, 0xb8, 5, 0, 0, 0, 0xb9, 6, 0, 0, 0, 0x4a, 0x75, 0xf8, 0x0f, 0x84,
    ];
    pe.code(G, &code);
    pe.code(G + 17, &long(&[0x0f, 0x84], G + 17, part));
    pe.code(G + 23, &[0xc3]);
    let (_, found) = all_of(&pe.build(), &[(part, part + 5)]);
    assert_eq!(found, []);

    // `call part` is one, which nothing in the edges tells.
    pe.code(
        G + 17,
        &[&long(&[0xe8], G + 17, part)[..], &[0xc3]].concat(),
    );
    let called = (part, WayKind::Called, G + 17, true);
    assert_eq!(ways_of(&pe.build(), &[(part, part + 5)]).1, [called]);
}

/// `lea ecx, [ecx + part]` holds an address of the part, and the flow does not
/// follow it.
#[test]
fn an_address_that_the_function_itself_holds_is_a_way_in() {
    let mut pe = image();
    pe.code(G + 10, &[0x8d, 0x89, 0, 0, 0, 0, 0xff, 0xd1, 0xc3]);
    pe.pointer(G + 12, G + 5);
    assert_eq!(ways(&pe), [(G + 5, WayKind::Pointed, G + 12, true)]);
}

/// A call that no flow has comes first.
#[test]
fn a_call_that_is_certain_is_found_after_one_that_is_not() {
    let mut pe = image();
    pe.code(0x1080, &long(&[0xe8], 0x1080, G + 5));
    pe.code(
        0x1100,
        &[&long(&[0xe8], 0x1100, G + 5)[..], &[0xc3]].concat(),
    );
    pe.export("@Unit@Far$qqrv", 0x1100);
    let called = |from, certain| (G + 5, WayKind::Called, from, certain);
    assert_eq!(ways(&pe), [called(0x1080, false), called(0x1100, true)]);
}

/// A larger quota may give another answer and no budget changes a fixed limit, so the
/// quota is told whichever comes first.
#[test]
fn a_quota_is_told_before_a_fixed_limit() {
    let quota = Exhaustion::Cfg(CfgResource::FlowWork);
    let [blocks, edges] = [CfgResource::Blocks, CfgResource::Edges].map(Exhaustion::Cfg);
    for (causes, told) in [
        ([blocks, quota], quota),
        ([quota, blocks], quota),
        ([blocks, edges], blocks),
    ] {
        let mut doubts = Doubts::default();
        causes.into_iter().for_each(|cause| doubts.stop(cause));
        assert_eq!(doubts.stopped, Some(told));
    }
}

/// The function calls the address right after the call, as one that reads where it is
/// does. That says nothing of the calls after it.
#[test]
fn a_call_to_the_next_instruction_hides_no_other_call() {
    let own = (G + 10, WayKind::Called, G + 5, true);
    let next = (G + 10, G + 11);
    let shape = || {
        let mut pe = image();
        pe.code(G + 5, &[0xe8, 0, 0, 0, 0, 0xc3]);
        pe
    };
    assert_eq!(ways_in(&shape(), next), [own]);
    for (at, found) in [(0x1100, 1), (0x1300, 2)] {
        let mut pe = shape();
        pe.export("@Unit@Other$qqrv", at)
            .code(at, &long(&[0xe8], at, G + 10))
            .code(at + 5, &[0xc3]);
        let other = (G + 10, WayKind::Called, at, true);
        assert_eq!(ways_in(&pe, next), [own, other][2 - found..]);
    }
}

/// The function has a call into the part, far from its start and near others.
#[test]
fn a_far_call_of_the_function_is_certain() {
    let (part, far) = (G + 8, G + 0x200);
    let mut pe = image();
    // test eax, eax; je to the call; nop; ret
    pe.code(G, &[0x85, 0xc0])
        .code(G + 2, &long(&[0x0f, 0x84], G + 2, far))
        .code(part, &[0x90, 0xc3]);
    for start in (G + 0x100..far).step_by(0x10) {
        pe.export(&format!("@Unit@S{start:x}$qqrv"), start)
            .code(start, &[0xc3]);
    }
    pe.code(far, &long(&[0xe8], far, part))
        .code(far + 5, &[0xc3]);
    let own = (part, WayKind::Called, far, true);
    assert_eq!(ways_in(&pe, (part, part + 2)), [own]);
}

#[test]
fn a_short_jump_to_the_end_of_the_part_is_no_way_in() {
    for (relative, enters) in [(0xe7, true), (0xe8, false)] {
        let mut pe = image();
        pe.code(G + 0x20, &[0xeb, relative]);
        pe.export("@Unit@Near$qqrv", G + 0x20);
        let way = (G + 9, WayKind::Jumped, G + 0x20, true);
        assert_eq!(ways(&pe), Vec::from_iter(enters.then_some(way)));
    }
}

/// The directory of the exports or of the TLS, or the list of the callbacks, is
/// out of the image.
#[test]
fn a_table_that_is_not_read_whole_is_told() {
    let far = 0x7fff_0000;
    let tls = OPTIONAL + 96 + 9 * 8;
    let damages: [fn(&mut Vec<u8>, usize, u32); 3] = [
        |data, _, far| put32(data, OPTIONAL + 96, far),
        |data, tls, far| {
            put32(data, tls, far);
            put32(data, tls + 4, 24);
        },
        |data, tls, far| {
            put32(data, tls, 0x4080);
            put32(data, tls + 4, 24);
            put32(data, HEADERS + TEXT_RAW + 0x80 + 12, far);
        },
    ];
    let mut sound = image().build();
    // The entry point keeps G as a start without the exports.
    put32(&mut sound, OPTIONAL + 16, G);
    assert!(ways_of(&sound, &PART).0.tables);
    for damage in damages {
        let mut data = sound.clone();
        damage(&mut data, tls, far);
        let (searched, found) = ways_of(&data, &PART);
        assert_eq!((found, searched.tables), (vec![], false));
    }
}

/// A long function has the branch at its end, and a quota for each flow cuts it
/// short. The answer never says that there is nothing without the quota.
#[test]
fn a_quota_that_cuts_short_the_flow_around_a_branch_is_told() {
    for opcode in [0xe8, 0xe9] {
        let mut pe = image();
        let (at, len) = (0x1400, 0x200);
        pe.code(at, &vec![0x90; len as usize]);
        pe.code(at + len, &long(&[opcode], at + len, G + 5));
        pe.code(at + len + 5, &[0xc3]);
        pe.export("@Unit@Long$qqrv", at);
        let data = pe.build();
        let mut told = 0;
        for flow_work in (0..20_000).step_by(100) {
            let mut budget = Budget::default();
            let view = PeView::parse(&data, &mut budget).unwrap();
            let image_size = u64::from(view.image_size());
            let mut limits = crate::cfg::CfgLimits::for_budget(&budget, image_size);
            limits.flow_work = flow_work;
            let mut analysis = Analysis::with_session_limits(&view, &mut budget, limits);
            let mut found = Vec::new();
            match search(&mut analysis, &PART, &mut found) {
                Ok(_) if found.iter().all(|way| way.cut.is_none()) => {
                    assert!(found.len() == 1 && found[0].confirmed, "{flow_work}");
                }
                Ok(_) => {
                    assert!(found.len() == 1 && !found[0].confirmed);
                    told += 1;
                }
                Err(Stop::Quota(_)) => told += 1,
                // The flow of G is cut short too.
                Err(Stop::Failed(_)) => {}
            }
        }
        assert!(told > 10 && told < 200, "{told}");
    }
}

/// Nothing knows the code before the jump, so its bytes may be no instruction.
#[test]
fn the_bytes_of_a_branch_that_no_flow_has_are_not_certain() {
    let mut pe = image();
    pe.code(0x1100, &long(&[0xe9], 0x1100, G + 5));
    assert_eq!(ways(&pe), [(G + 5, WayKind::Jumped, 0x1100, false)]);
}

#[test]
fn a_branch_inside_an_instruction_is_in_doubt() {
    // `mov dword ptr [esi], imm32; add al, al`, as in another function.
    let mut pe = image();
    let jump = long(&[0xe9], 0x1102, G + 5);
    pe.code(0x1100, &[&[0xc7, 0x06], &jump[..], &[0xc0, 0xc3]].concat());
    pe.export("@Unit@Far$qqrv", 0x1100);
    let data = pe.build();
    assert_eq!(ways_of(&data, &PART).1, []);
    let of_far = (G + 5, G + 5, 0x1102, Doubt::Inside);
    assert_eq!(doubts_of(&data, &PART), [of_far]);

    // `mov edx, 0xf9eb` of the function itself, whose `jmp -7` goes to the part.
    let mut pe = image();
    pe.code(G + 10, &[0xba, 0xeb, 0xf9, 0, 0, 0xc3]);
    let data = pe.build();
    assert_eq!(ways_of(&data, &PART).1, []);
    let own = (G + 6, G + 6, G + 11, Doubt::Inside);
    assert_eq!(doubts_of(&data, &PART), [own]);
}

/// `call -1fh` has the bytes of `loope -1`. Whoever asks is told where they are,
/// since they add nothing to a stretch that has the `call`. A quota leaves
/// nothing that is in doubt.
#[test]
fn a_branch_in_the_distance_of_a_call_says_where_its_bytes_are() {
    let mut pe = image();
    pe.code(G + 10, &[0xe8, 0xe1, 0xff, 0xff, 0xff, 0xc3]);
    pe.code(G - 0x10, &[0xc3])
        .export("@Unit@Called$qqrv", G - 0x10);
    let data = pe.build();
    let looped = (G + 12, G + 12, G + 11, Doubt::Inside);
    for part in [(G + 5, G + 15), (G + 12, G + 15)] {
        assert_eq!(ways_of(&data, &[part]).1, []);
        assert_eq!(doubts_of(&data, &[part]), [looped]);
    }
    assert_eq!(doubts_of(&data, &PART), []);

    let run = |limits: Limits| {
        let mut budget = Budget::new(limits);
        let view = PeView::parse(&data, &mut budget).ok()?;
        let mut analysis = Analysis::new(&view, &mut budget);
        let mut found = Vec::new();
        let searched = search(&mut analysis, &[(G + 5, G + 15)], &mut found);
        Some((searched.is_ok(), found.len(), analysis.budget().used()))
    };
    let (_, _, whole) = run(Limits::default()).unwrap();
    let mut stopped = 0;
    for step in 0..=200 {
        for work in [true, false] {
            let mut limits = Limits::default();
            if work {
                limits.work = whole.work * step / 200;
            } else {
                limits.memory_bytes = whole.memory_bytes * step / 200;
            }
            if let Some((all, found, _)) = run(limits) {
                assert_eq!(found, usize::from(all));
                stopped += u32::from(!all);
            }
        }
    }
    assert!(stopped > 10, "{stopped}");
}

#[test]
fn without_relocations_the_addresses_are_not_read_and_the_rest_is() {
    let mut pe = image();
    pe.relocations.clear();
    pe.data[0x14..0x18].copy_from_slice(&(BASE as u32 + G + 5).to_le_bytes());
    pe.code(0x1100, &long(&[0xe9], 0x1100, G + 5));
    pe.export("@Unit@Far$qqrv", 0x1100);
    let (searched, found) = ways_of(&pe.build(), &PART);
    assert_eq!(searched.pointers, Pointers::Unknown);
    assert_eq!(found, [(G + 5, WayKind::Jumped, 0x1100, true)]);
}

/// A flow does not follow a jump to below its start. That the function gets to
/// the jump is certain, unless a call comes before it and the flow leaves more
/// than that out.
#[test]
fn a_jump_by_which_a_flow_leaves_its_span_is_certain() {
    let at = G + 0x100;
    let from = at + 6;
    let jump = long(&[0xe9], from, G + 5);
    let image = |before: [u8; 6]| {
        let mut pe = image();
        // The byte before is the end of another function.
        pe.code(at - 1, &[0xc3]);
        pe.code(at, &[&before[..], &jump].concat());
        pe
    };
    let named = |before| {
        let mut pe = image(before);
        pe.export("@Unit@After$qqrv", at);
        ways(&pe)
    };
    let certain = [(G + 5, WayKind::Jumped, from, true)];
    let bytes = [(G + 5, WayKind::Jumped, from, false)];
    assert_eq!(named([0xb8, 5, 0, 0, 0, 0x90]), certain);
    // `je +4; jmp eax; ...` leaves another path open.
    assert_eq!(named([0x74, 4, 0xff, 0xe0, 0x90, 0x90]), certain);
    // No path gets to the jump after `jmp eax`.
    assert_eq!(named([0xff, 0xe0, 0x90, 0x90, 0x90, 0x90]), bytes);
    // Past a call the jump counts while it is all that the flow leaves out.
    assert_eq!(named([0xff, 0xd0, 0x90, 0x90, 0x90, 0x90]), certain);
    assert_eq!(named([0x74, 2, 0xff, 0xd0, 0x90, 0x90]), certain);
    // `je +2; jmp ecx` leaves another path open, before the call and after it.
    assert_eq!(named([0x74, 2, 0xff, 0xe1, 0xff, 0xd0]), bytes);
    assert_eq!(named([0xff, 0xd0, 0x74, 2, 0xff, 0xe1]), bytes);
    // Only a call tells of the start, whose prologue is the one of a function. No flow
    // has the call before the function that holds it has a name.
    let mut pe = image([0x55, 0x8b, 0xec, 0x90, 0x90, 0x90]);
    pe.code(0x1100, &[&long(&[0xe8], 0x1100, at)[..], &[0xc3]].concat());
    assert_eq!(ways(&pe), certain);
    // `je +2; jmp ecx` after the prologue leaves another path open.
    let from = at + 7;
    let open = [
        &[0x55, 0x8b, 0xec, 0x74, 2, 0xff, 0xe1][..],
        &long(&[0xe9], from, G + 5),
    ]
    .concat();
    pe.code(at, &open);
    assert_eq!(ways(&pe), [(G + 5, WayKind::Jumped, from, false)]);
    let certain = [(G + 5, WayKind::Jumped, from, true)];
    pe.export("@Unit@Far$qqrv", 0x1100);
    assert_eq!(ways(&pe), certain);
    let mut data = pe.build();
    put32(&mut data, OPTIONAL + 16, at);
    assert_eq!(ways_of(&data, &PART).1, certain);
}

/// Where the first branch of [`from_one_flow`] is.
const FIRST: u32 = 14;

/// The search over `G` with `count` branches to its part, each one `before` and
/// then `opcode` with 32 bits, in one exported function whose flow is not exact.
/// Gives the ways and how many flows that no cache keeps were built.
fn from_one_flow(before: &[u8], opcode: &[u8], count: u32) -> (Ways, u64) {
    let at = G + 0x100;
    let mut pe = image();
    pe.export("@Unit@After$qqrv", at);
    // `test eax, eax; je G+10; jg` to a `jmp ecx` after the branches. The flow leaves its span by
    // the first one, so no cache keeps it.
    let size = (before.len() + opcode.len() + 4) as u32;
    let end = at + FIRST + count * size;
    let leaves = long(&[0x0f, 0x84], at + 2, G + 10);
    let opens = long(&[0x0f, 0x8f], at + 8, end + 1);
    let mut code = [&[0x85, 0xc0][..], &leaves, &opens].concat();
    for _ in 0..count {
        code.extend_from_slice(before);
        let site = at + code.len() as u32;
        code.extend(long(opcode, site, G + 5));
    }
    code.extend([0xc3, 0xff, 0xe1]);
    pe.code(at, &code);
    let data = pe.build();
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let mut found = Vec::new();
    assert!(search(&mut analysis, &PART, &mut found).is_ok());
    let ways = found.iter().map(|way| {
        let from = way.from.map_or(0, |from| (from.0 - BASE) as u32);
        ((way.at.0 - BASE) as u32, way.kind, from, way.confirmed)
    });
    let (_, cache) = analysis.session_stats().unwrap();
    (ways.collect(), cache.uncached)
}

/// The cache keeps no flow that is not exact, so the search builds the one
/// around the branches once for all of them.
#[test]
fn a_flow_that_is_not_exact_is_built_as_often_for_one_jump_as_for_many() {
    for count in [1, 20, 200] {
        let (ways, built) = from_one_flow(&[0x85, 0xc0], &[0x0f, 0x84], count);
        let from = |at| G + 0x100 + FIRST + 8 * at + 2;
        let jump = |at| (G + 5, WayKind::Jumped, from(at), true);
        assert_eq!(ways, (0..count).map(jump).collect::<Vec<_>>());
        assert_eq!(built, 1, "{count}");
    }
    // The first call runs, and then the others to the same address tell nothing more.
    for count in [1, 20, 200] {
        let (ways, built) = from_one_flow(&[], &[0xe8], count);
        assert_eq!(ways, [(G + 5, WayKind::Called, G + 0x100 + FIRST, true)]);
        assert_eq!(built, 1, "{count}");
    }
    // Of the calls each one counts while none is certain, as past `call edx`. They are
    // asked about 1, 2, 4 and so on at a time, and the search back asks once more.
    for (count, batches) in [(1, 1), (20, 5), (200, 8)] {
        let (ways, built) = from_one_flow(&[0xff, 0xd2], &[0xe8], count);
        assert_eq!(ways.len(), count as usize);
        assert!(ways.iter().all(|way| !way.3));
        assert_eq!(built, batches + 1, "{count}");
    }
}

/// `test edx, edx; je part; ret`, with the part past other bytes, which end
/// where it starts. Gives where these begin, past a `ret`, the ways in and how
/// many parts nothing guards.
fn loose(before: &[u8], more: impl FnOnce(&mut Pe, u32)) -> (u32, Ways, u64) {
    let (first, searched, ways, _) = searched_loose(before, more);
    (first, ways, searched.unguarded)
}

fn searched_loose(before: &[u8], more: impl FnOnce(&mut Pe, u32)) -> (u32, Searched, Ways, u32) {
    let part = G + 0x80;
    let mut pe = image();
    let je = long(&[0x0f, 0x84], G + 2, part);
    pe.code(G, &[&[0x85, 0xd2], &je[..], &[0xc3]].concat());
    let first = part - before.len() as u32;
    pe.code(first, before);
    pe.code(part, &[0xb9, 6, 0, 0, 0, 0xc3]);
    more(&mut pe, first);
    let (data, of_part) = (pe.build(), [(part, part + 5)]);
    let doubts = doubts_of(&data, &of_part);
    let before = |doubt: &(u32, u32, u32, Doubt)| {
        (first..part).contains(&doubt.0) && (doubt.1, doubt.3) == (part, Doubt::Before)
    };
    assert!(doubts.iter().all(before), "{doubts:x?}");
    let (searched, ways) = ways_of(&data, &of_part);
    (first, searched, ways, doubts.len() as u32)
}

#[test]
fn only_a_jump_or_a_return_of_an_exact_flow_guards_a_part() {
    let named = |pe: &mut Pe, at| {
        pe.export("@Unit@Before$qqrv", at);
    };
    let nothing = |_: &mut Pe, _| ();
    // How many there are, and whether the exported one before runs into the part.
    let unguarded = |before: &[u8], named_there: bool| {
        let (first, ways, unguarded) = if named_there {
            loose(before, named)
        } else {
            loose(before, nothing)
        };
        let runs = [(first, WayKind::Named, 0, true)];
        assert!(ways.is_empty() || ways == runs, "{before:x?}");
        (unguarded, !ways.is_empty())
    };
    let mov = [0xb8, 5, 0, 0, 0];
    for padding in [&[][..], &[0x90], &[0xcc; 7], &[0; 3], &[0x8d, 0x40, 0]] {
        let ends = |end: &[u8]| [&mov[..], end, padding].concat();
        assert_eq!(unguarded(&ends(&[0xc3]), true), (0, false), "{padding:x?}");
        assert_eq!(
            unguarded(&ends(&[0xc2, 4, 0]), true),
            (0, false),
            "{padding:x?}"
        );
        // `jmp $`, whose last bytes are zeros or not.
        assert_eq!(
            unguarded(&ends(&[0xeb, 0xfe]), true),
            (0, false),
            "{padding:x?}"
        );
        // `int3` may stop who runs into it, and the last zero and the part are
        // `add [ecx+6], bh`, which passes the part.
        let runs = !padding.contains(&0xcc) && padding != [0; 3];
        // No flow has the `ret`, or it is the end of another instruction.
        assert_eq!(unguarded(&ends(&[0xc3]), false), (1, false), "{padding:x?}");
        assert_eq!(
            unguarded(&ends(&[0x8b, 0xc3]), false),
            (1, false),
            "{padding:x?}"
        );
        assert_eq!(
            unguarded(&ends(&[0x8b, 0xc3]), true),
            (1, runs),
            "{padding:x?}"
        );
        // `int3` only stops who does not go on.
        assert_eq!(unguarded(&ends(&[0xcc]), true), (1, false), "{padding:x?}");
    }
    // `jmp` with a displacement that ends in zeros.
    let far = |pe: &mut Pe, at| {
        named(pe, at);
        pe.code(at, &long(&[0xe9], at, 0x1800))
            .code(0x1800, &[0xc3]);
    };
    assert_eq!(loose(&[0; 5], far).2, 0);
    // The end of `mov eax, 0xcc000000` is no padding.
    assert_eq!(unguarded(&[0xb8, 0, 0, 0, 0xcc], true), (1, true));
}

/// Who handles a trap of the function may go on after it.
#[test]
fn a_trap_of_the_function_before_the_padding_guards_nothing() {
    for (trap, unknown) in [(&[0xcc][..], 1), (&[0x0f, 0x0b], 1), (&[0xc3], 0)] {
        let mut pe = image();
        // `test edx, edx; je part`, the trap, `nop` and the part.
        let part = G + 4 + trap.len() as u32 + 1;
        let je = [0x85, 0xd2, 0x74, trap.len() as u8 + 1];
        pe.code(
            G,
            &[&je[..], trap, &[0x90, 0xb9, 6, 0, 0, 0, 0xc3]].concat(),
        );
        let (searched, ways) = ways_of(&pe.build(), &[(part, part + 5)]);
        assert_eq!((ways, searched.unguarded), (vec![], unknown), "{trap:x?}");
    }
}

/// Past the padding that is looked through, what guards the part is not known,
/// and nothing else changes.
#[test]
fn only_so_much_padding_is_looked_through() {
    let most = MAX_PADDING as usize;
    for (len, unknown) in [(most, 0), (most + 1, 1)] {
        let before = [&[0xc3][..], &vec![0x90; len]].concat();
        let (_, ways, unguarded) = loose(&before, |pe, at| {
            pe.export("@Unit@Before$qqrv", at);
        });
        assert_eq!((ways, unguarded), (vec![], unknown), "{len}");
    }
}

/// Who goes to the padding runs into the part.
#[test]
fn a_way_into_the_padding_before_a_part_is_one_into_it() {
    // The flow of the jump has the padding and runs into the part.
    for padding in [&[0x90; 3][..], &[0x0f, 0x1f, 0]] {
        let (first, ways, unguarded) = loose(padding, |pe, at| {
            pe.code(at - 1, &[0xc3]);
            pe.code(0x1100, &[&long(&[0xe9], 0x1100, at)[..], &[0xc3]].concat());
            pe.export("@Unit@Far$qqrv", 0x1100);
        });
        assert_eq!(ways, [(first, WayKind::Jumped, 0x1100, true)]);
        assert_eq!(unguarded, 1);
    }
    let (_, ways, _) = loose(&[0xc3, 0x90], |pe, at| {
        pe.code(0x1100, &[&long(&[0xe9], 0x1100, at)[..], &[0xc3]].concat());
        pe.export("@Unit@Far$qqrv", 0x1100);
    });
    assert_eq!(ways, []);
}

/// `mov ecx, 0xb8000000; ret` and three `nop`. From the last byte of the `mov`
/// they are `mov eax, 0x909090c3`, which ends where the part starts.
#[test]
fn code_that_takes_in_the_instruction_that_guards_a_part_is_a_way_in() {
    for (inside, enters) in [(0, false), (4, true), (5, false), (6, true)] {
        let before = [0xb9, 0, 0, 0, 0xb8, 0xc3, 0x90, 0x90, 0x90];
        let (first, ways, unguarded) = loose(&before, |pe, at| {
            pe.export("@Unit@Before$qqrv", at);
            let jump = long(&[0xe9], 0x1100, at + inside);
            pe.code(0x1100, &jump).export("@Unit@Far$qqrv", 0x1100);
        });
        let way = (first + inside, WayKind::Jumped, 0x1100, true);
        assert_eq!(ways, Vec::from_iter(enters.then_some(way)), "{inside}");
        assert_eq!(unguarded, u64::from(enters));
    }
}

/// What has a name or an address before the part may be data, as a string that ends
/// right where the part starts, and `int3` may stop who goes to it.
#[test]
fn who_may_not_get_to_the_part_is_in_doubt() {
    let search = |before: &[u8], more: fn(&mut Pe, u32)| {
        let (first, searched, ways, doubts) = searched_loose(before, |pe, at| {
            pe.export("@Unit@Before$qqrv", at);
            more(pe, at);
        });
        let way = ways.first().map(|way| (way.0 - first, way.1));
        assert!(ways.len() < 2, "{ways:x?}");
        (way, doubts, searched.unguarded)
    };
    let pointed = |pe: &mut Pe, at: u32| {
        pe.data[0x14..0x18].copy_from_slice(&(BASE as u32 + at + 1).to_le_bytes());
        pe.relocations.push(0x4014);
    };
    let jumped = |pe: &mut Pe, at: u32| {
        pe.code(0x1100, &long(&[0xe9], 0x1100, at + 1));
        pe.export("@Unit@Far$qqrv", 0x1100);
    };
    let padding = [0xc3, 0x90, 0x90, 0x90];
    assert_eq!(search(&padding, |_, _| ()), (None, 0, 0));
    assert_eq!(search(&padding, pointed), (None, 1, 0));
    // `mov eax, imm32` takes in the first bytes of the part, and no flow has it.
    let longer = [0xc3, 0xb8, 0, 0];
    assert_eq!(search(&longer, pointed), (None, 1, 1));
    assert_eq!(search(&longer, jumped), (Some((1, WayKind::Jumped)), 0, 1));
    // The flow of the jump has the `int3`, so it is no padding.
    assert_eq!(search(&[0xc3, 0xcc, 0x90], jumped), (None, 1, 1));
}

/// An exact flow has the `nop` before the part that has a name. A quota that ends
/// while it is read again gives no answer, and not one in which the name is in
/// doubt.
#[test]
fn a_quota_never_puts_in_doubt_who_gets_to_the_part() {
    type Limit = fn(&mut CfgLimits, u64);
    let part = G + 0x80;
    let mut pe = image();
    let je = long(&[0x0f, 0x84], G + 2, part);
    pe.code(G, &[&[0x85, 0xd2], &je[..], &[0xc3]].concat());
    pe.code(part - 4, &[0xc3, 0x90, 0x90, 0x90, 0xb9, 6, 0, 0, 0, 0xc3]);
    pe.export("@Unit@Before$qqrv", part - 3);
    let data = pe.build();
    let run = |limit: Limit, value: u64| {
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut limits = CfgLimits::for_budget(&budget, u64::from(view.image_size()));
        limit(&mut limits, value);
        let mut analysis = Analysis::with_session_limits(&view, &mut budget, limits);
        let mut found = Vec::new();
        match search(&mut analysis, &[(part, part + 5)], &mut found) {
            Ok(_) => Some(found),
            Err(Stop::Quota(_)) => None,
            Err(Stop::Failed(error)) => panic!("{error:?}"),
        }
    };
    let named = WayIn {
        into: va(part),
        confirmed: true,
        ..WayIn::to(va(part - 3), WayKind::Named, None)
    };
    let limits: [Limit; 2] = [
        |limits, value| limits.redecode_work = value,
        |limits, value| limits.session_work = value,
    ];
    for (which, limit) in limits.into_iter().enumerate() {
        let enough = (0..100_000).find(|&value| {
            let found = run(limit, value);
            let whole = found.as_ref().is_some_and(|found| *found == [named]);
            // Without a doubt, but with the quota that left it open.
            let open = |found: &Vec<WayIn>| {
                let [way] = found[..] else { return false };
                let same = WayIn {
                    confirmed: true,
                    cut: None,
                    ..way
                };
                way.cut.is_some() && !way.confirmed && same == named
            };
            assert!(
                whole || found.as_ref().is_none_or(open),
                "{which} {value}: {found:x?}"
            );
            whole
        });
        assert!(enough.is_some_and(|value| value > 0), "{which}: {enough:?}");
    }
}

/// What follows a `try/finally` comes right after the handler of its frame, whose
/// two `jmp` no flow has. With another byte in between, nothing is known.
#[test]
fn the_handler_of_a_frame_of_the_function_guards_what_comes_after_it() {
    let mut code = Code::default();
    // push ebp; mov ebp, esp
    code.place("start").put(&[0x55, 0x8b, 0xec]);
    opens_a_frame(&mut code, "handler of start");
    code.put(&[0x90]);
    closes_a_frame(&mut code, ["handler of start", "body", "next"]);
    code.put(&[0x5d, 0xc3]);
    code.runtime("handler", &[0xc3], &[0xc3]);
    let mut pe = code.image(true);
    pe.relocations.extend(code.addresses());
    let data = pe.build();
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let (start, next) = (code.at("start"), code.at("next"));
    // The second one begins inside of the handler.
    for (from, unknown) in [(next, 0), (next - 1, 1)] {
        let mut found = Vec::new();
        let part = [(from, next + 1)];
        let Ok(searched) = search_in(&mut analysis, start, &part, &mut found) else {
            panic!("the search stopped");
        };
        assert_eq!((found, searched.unguarded), (vec![], unknown), "{from:x}");
    }
}

/// The frame gives the address of what follows it to the RTL by a `push`, and
/// `mov` gives it to someone else.
#[test]
fn an_address_of_a_frame_counts_when_another_instruction_has_it_too() {
    for kept in [false, true] {
        let mut code = Code::default();
        code.place("start").put(&[0x55, 0x8b, 0xec]);
        if kept {
            // mov dword [0x404020], next
            code.place("kept");
            code.address(&[0xc7, 0x05, 0x20, 0x40, 0x40, 0], "next");
        }
        opens_a_frame(&mut code, "handler of start");
        code.put(&[0x90]);
        closes_a_frame(&mut code, ["handler of start", "body", "next"]);
        code.put(&[0x5d, 0xc3]);
        code.runtime("handler", &[0xc3], &[0xc3]);
        let mut pe = code.image(true);
        pe.relocations.extend(code.addresses());
        let data = pe.build();
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        let next = code.at("next");
        let mut found = Vec::new();
        let part = [(next, next + 1)];
        assert!(search_in(&mut analysis, code.at("start"), &part, &mut found).is_ok());
        let from = found.iter().map(|way| (way.at, way.kind, way.from));
        let by = kept.then(|| (va(next), WayKind::Pointed, Some(va(code.at("kept") + 6))));
        assert_eq!(from.collect::<Vec<_>>(), Vec::from_iter(by));
    }
}

/// The part comes right after the table of the function, and no code is there.
#[test]
fn the_table_of_the_function_guards_what_comes_after_it() {
    let mut pe = image();
    // `cmp eax, 1; ja +7; jmp [eax*4 + table]; ret`.
    let table = G + 0x10;
    pe.code(G, &[0x83, 0xf8, 1, 0x77, 7, 0xff, 0x24, 0x85]);
    pe.pointer(G + 8, table).code(G + 12, &[0xc3]);
    let part = table + 8;
    pe.pointer(table, part).pointer(table + 4, G + 12);
    pe.code(part, &[0xb9, 6, 0, 0, 0, 0xc3]);
    let (searched, ways) = ways_of(&pe.build(), &[(part, part + 5)]);
    assert_eq!((ways, searched.unguarded), (vec![], 0));
}

/// `jmp eax` leaves a path open in each of these, and the flow follows the jump
/// ahead, so that it does not leave its span by it.
#[test]
fn a_jump_that_an_open_flow_follows_is_certain_when_no_call_comes_before() {
    let at = 0x1100;
    let named = |code: &[u8]| {
        let mut pe = image();
        let jump = long(&[0xe9], at + 6, G + 5);
        // `test edx, edx; je`, two bytes, and the jump.
        pe.code(
            at,
            &[&[0x85, 0xd2, 0x74][..], code, &jump, &[0xff, 0xe0]].concat(),
        );
        pe.export("@Unit@Far$qqrv", at);
        ways(&pe)
    };
    // The `je` goes around `jmp eax` to the jump.
    assert_eq!(
        named(&[2, 0xff, 0xe0]),
        [(G + 5, WayKind::Jumped, at + 6, true)]
    );
    // Only `call edx` leads to it, and the `je` to the `jmp eax` after it.
    assert_eq!(
        named(&[7, 0xff, 0xd2]),
        [(G + 5, WayKind::Jumped, at + 6, false)]
    );
}

/// The index of the code has no start for these.
#[test]
fn an_export_counts_whatever_its_name_is() {
    let named = [(G + 5, WayKind::Named, 0, true)];
    for name in ["Plain", "@Unit@Data", "@Unit@Middle$qqrv"] {
        let mut pe = image();
        pe.export(name, G + 5);
        assert_eq!(ways(&pe), named, "{name}");
        // A second one at the same address says nothing more.
        pe.export("Zebra", G + 5);
        assert_eq!(ways(&pe), named, "{name}");
        // Without the name of the last one.
        let mut data = image().export("Zebra", G + 5).build();
        let header = HEADERS + TEXT_RAW + (EXPORT_RVA - DATA_RVA) as usize;
        put32(&mut data, header + 24, 1);
        assert_eq!(ways_of(&data, &PART).1, named);
    }
}

/// The last bytes of the instruction that guards a part may be others when code
/// goes to them, and these run into the part.
#[test]
fn a_way_into_the_instruction_that_guards_a_part_is_one_into_it() {
    // `ret 9090h`, alone and with padding after it.
    for before in [&[0xc2, 0x90, 0x90][..], &[0xc2, 0x90, 0x90, 0x90]] {
        for inside in 0..3 {
            let (first, ways, unguarded) = loose(before, |pe, at| {
                pe.export("@Unit@Before$qqrv", at);
                let jump = long(&[0xe9], 0x1100, at + inside);
                pe.code(0x1100, &jump).export("@Unit@Far$qqrv", 0x1100);
            });
            let way = (first + inside, WayKind::Jumped, 0x1100, true);
            assert_eq!(ways, Vec::from_iter((inside > 0).then_some(way)));
            // The flow of the jump reads the last byte otherwise.
            assert_eq!(unguarded, u64::from(inside > 0));
        }
    }
}

/// A dword with the address of a table of the function, out of its code, is of
/// someone else that reads it and may jump by it, which is not certain.
#[test]
fn who_else_reads_a_table_that_leads_to_the_part_is_counted() {
    let mut pe = image();
    // `cmp eax, 1; ja +7; jmp [eax*4 + table]; ret`.
    let table = G + 0x10;
    pe.code(G, &[0x83, 0xf8, 1, 0x77, 7, 0xff, 0x24, 0x85]);
    pe.pointer(G + 8, table).code(G + 12, &[0xc3]);
    let part = table + 8;
    pe.pointer(table, G + 12).pointer(table + 4, part);
    pe.code(part, &[0xb9, 6, 0, 0, 0, 0xc3]);
    let of_part = [(part, part + 5)];
    assert_eq!(ways_of(&pe.build(), &of_part).1, []);
    // `jmp [eax*4 + table + 4]`.
    pe.code(0x1100, &[0xff, 0x24, 0x85])
        .pointer(0x1103, table + 4);
    let read = [(part, WayKind::Pointed, 0x1103, false)];
    assert_eq!(ways_of(&pe.build(), &of_part).1, read);
    // The table does not lead to this part.
    assert_eq!(ways_of(&pe.build(), &[(part + 5, part + 6)]).1, []);
}

/// The function gives the address of its table to someone else, as `mov edx,
/// table`, `push table` or `mov [data], table`.
#[test]
fn a_function_that_gives_its_table_away_is_counted() {
    let (table, part) = (G + 0x20, G + 0x28);
    for (opcode, end) in [
        (&[0xba][..], &[0xc3][..]),
        (&[0x68], &[0x59, 0xc3]),
        (&[0xc7, 0x05, 0x10, 0x40, 0x40, 0], &[0xc3]),
    ] {
        let mut pe = image();
        // `cmp eax, 1; ja +7; jmp [eax*4 + table]`.
        pe.code(G, &[0x83, 0xf8, 1, 0x77, 7, 0xff, 0x24, 0x85]);
        pe.pointer(G + 8, table).code(G + 12, opcode);
        let operand = G + 12 + opcode.len() as u32;
        pe.pointer(operand, table).code(operand + 4, end);
        pe.pointer(table, G + 12).pointer(table + 4, part);
        pe.code(part, &[0xb9, 6, 0, 0, 0, 0xc3]);
        let given = [(part, WayKind::Pointed, operand, false)];
        let ways = ways_of(&pe.build(), &[(part, part + 5)]).1;
        assert_eq!(ways, given, "{opcode:x?}");
    }
}

/// The first entry of the table is `jmp +12h` when it is read as code.
#[test]
fn a_branch_in_the_bytes_of_a_table_of_the_function_is_in_doubt() {
    let mut pe = image();
    // `cmp eax, 1; ja +7; jmp [eax*4 + table]; ret`.
    let table = G + 0x40;
    pe.code(G, &[0x83, 0xf8, 1, 0x77, 7, 0xff, 0x24, 0x85]);
    pe.pointer(G + 8, table).code(G + 12, &[0xc3]);
    let (entry, part) = (G + 0xeb, table + 0x14);
    pe.pointer(table, entry).pointer(table + 4, part);
    pe.code(entry, &[0xc3])
        .code(part, &[0xb9, 6, 0, 0, 0, 0xc3]);
    let data = pe.build();
    let doubt = (part, part, table, Doubt::Inside);
    assert_eq!(ways_of(&data, &[(part, part + 5)]).1, []);
    assert_eq!(doubts_of(&data, &[(part, part + 5)]), [doubt]);
    assert_eq!(all_of(&data, &[(part + 1, part + 5)]).1, []);
}

/// Each budget gives the ways that a larger one gives first. All these are
/// certain.
#[test]
fn a_quota_leaves_the_ways_found_before_it() {
    let mut pe = image();
    pe.export("@Unit@Middle$qqrv", G + 5);
    pe.data[0x14..0x18].copy_from_slice(&(BASE as u32 + G + 5).to_le_bytes());
    pe.relocations.push(0x4014);
    pe.code(0x1100, &long(&[0xe9], 0x1100, G + 5));
    pe.export("@Unit@Far$qqrv", 0x1100);
    pe.code(G + 0x20, &[0xeb, 0xe3]);
    pe.export("@Unit@Near$qqrv", G + 0x20);
    let data = pe.build();
    let earlier = WayIn {
        at: va(1),
        into: va(1),
        kind: WayKind::Named,
        from: None,
        confirmed: true,
        doubt: None,
        cut: None,
    };
    let run = |limits: Limits| {
        let mut budget = Budget::new(limits);
        let view = PeView::parse(&data, &mut budget).ok()?;
        let mut analysis = Analysis::new(&view, &mut budget);
        let mut found = vec![earlier];
        let searched = search(&mut analysis, &PART, &mut found);
        let all = match searched {
            Ok(_) => true,
            Err(Stop::Quota(_)) => false,
            Err(Stop::Failed(error)) => panic!("{error:?}"),
        };
        Some((all, found, analysis.budget().used()))
    };
    let (_, ways, whole) = run(Limits::default()).unwrap();
    assert_eq!(ways.len(), 5);
    let mut seen = [0; 3];
    for step in 0..=200 {
        for work in [true, false] {
            let mut limits = Limits::default();
            if work {
                limits.work = whole.work * step / 200;
            } else {
                limits.memory_bytes = whole.memory_bytes * step / 200;
            }
            if let Some((all, found, _)) = run(limits) {
                assert!(ways.starts_with(&found) && (!all || found.len() == 5));
                let some = !all && found.len() > 1;
                seen[2 * usize::from(all) + usize::from(some)] += 1;
            }
        }
    }
    assert!(seen[0] > 20 && seen[1] > 0 && seen[2] >= 2, "{seen:?}");
}
