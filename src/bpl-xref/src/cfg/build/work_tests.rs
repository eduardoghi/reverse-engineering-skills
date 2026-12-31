//! What the sorts, the searches and the passes of a round charge, in units of
//! work and at two sizes or more. No test measures time.

use super::exceptions::{FrameRecord, FrameSet, PointRole};
use super::region::MAX_FLOW_WORK;
use super::rounds::{
    Addresses, Candidates, KeptAt, MAX_INSTRUCTION_BYTES, Resolution, StructureState, with_maps,
};
use super::tables::{TableRecord, TableSet};
use super::tests::fixture;
use super::*;
use crate::code_index::sort_bound;
use crate::strings::counted_sort_bound;
use crate::x86::Register;
use crate::{Budget, ClassIndex, ExportTable};

const START: u32 = 0x1000;
const END: u32 = 0x2000;

/// Runs `body` on the image of `text`, with a budget for its flows.
fn with_image<T>(
    text: &[u8],
    body: impl FnOnce(&PeView<'_>, &CodeIndex<'_>, &ImportTable<'_>, &mut CfgBudget<'_>) -> T,
) -> T {
    let data = fixture(text);
    let mut parent = Budget::default();
    let view = PeView::parse(&data, &mut parent).unwrap();
    let exports = ExportTable::parse(&view, &mut parent).unwrap();
    let imports = ImportTable::parse(&view, &mut parent).unwrap();
    let classes = ClassIndex::discover(&view, &mut parent).unwrap();
    let index = CodeIndex::build(&view, &exports, &imports, &classes, &mut parent).unwrap();
    let limits = CfgLimits::for_budget(&parent, u64::from(END - START));
    let mut budget = CfgBudget::new(&mut parent, limits);
    budget.reset_flow_work();
    body(&view, &index, &imports, &mut budget)
}

/// Runs `body` on the flow of `text`, decoded without structures.
fn with_decoded<T>(
    text: &[u8],
    body: impl FnOnce(&mut Builder<'_, '_, '_>, &mut Decoder<'_>) -> T,
) -> T {
    with_image(text, |view, index, imports, budget| {
        let options = FlowOptions {
            include_jump_tables: true,
            include_exceptions: true,
            ..FlowOptions::default()
        };
        let mut builder = Builder::new(view, index, imports, options, START, END, budget);
        builder.enqueue(START);
        let Ok(mut decoder) = builder.budget.lend_decoder(view) else {
            panic!("the decoder is lent");
        };
        builder.decode(&mut decoder, WorkKind::InitialDecode);
        body(&mut builder, &mut decoder)
    })
}

/// [`with_decoded`] with the flow resolved too.
fn with_resolved<T>(
    text: &[u8],
    body: impl FnOnce(&mut Builder<'_, '_, '_>, Resolution) -> T,
) -> T {
    with_decoded(text, |builder, _| {
        let structure = builder.structure(&StructureState::default()).unwrap();
        let resolution = builder.resolve_kept(&structure).unwrap();
        builder.release_structure(structure);
        body(builder, resolution)
    })
}

/// The work that `body` charges.
fn paid<T>(
    builder: &mut Builder<'_, '_, '_>,
    body: impl FnOnce(&mut Builder<'_, '_, '_>) -> Result<T, CfgStop>,
) -> u64 {
    let before = builder.budget.flow_work();
    assert!(body(builder).is_ok());
    builder.budget.flow_work() - before
}

/// The work that `body` charges and the comparisons that it makes.
fn paid_and_looked<T>(
    builder: &mut Builder<'_, '_, '_>,
    body: impl FnOnce(&mut Builder<'_, '_, '_>) -> Result<T, CfgStop>,
) -> (u64, u64) {
    crate::LOOKED.set(0);
    let work = paid(builder, body);
    (work, crate::LOOKED.get())
}

/// Orders that make a sort work (the reverse one, two halves that alternate,
/// and one with every other value equal).
fn orders(count: u32) -> [Vec<u32>; 3] {
    [
        (0..count).rev().collect(),
        (0..count).map(|at| at / 2 + (at % 2) * count).collect(),
        (0..count).rev().map(|at| at * (at % 2)).collect(),
    ]
}

/// `count` instructions of one byte, the last one a `ret`.
fn nops(count: usize) -> Vec<u8> {
    let mut text = vec![0x90; count];
    text[count - 1] = 0xc3;
    text
}

/// `count` tables of two entries past the instructions, with the targets
/// `first` and `first + 1`.
fn tables(count: usize, first: u32) -> TableSet {
    let mut set = TableSet::default();
    for position in 0..count as u32 {
        set.records.push(TableRecord {
            site: 0x1800 + position,
            reason: None,
            limit: None,
            table_rva: 0x1900 + 8 * position,
            index_rva: 0,
            bound: 2,
            entries: 2,
            default_rva: START,
            chain_rva: 0x1800 + position,
            selector: Register::EAX,
            first: 2 * position,
            count: 2,
            confirmed: false,
        });
        set.targets.extend([first, first + 1]);
    }
    set
}

/// `count` frames of one handler target.
fn frames(count: usize) -> FrameSet {
    let mut set = FrameSet::default();
    for position in 0..count as u32 {
        set.records.push(FrameRecord {
            site: START + position,
            link: START,
            link_end: START,
            reason: None,
            limit: None,
            kind: None,
            flags: 0,
            cont_issue: false,
            table_overlap: false,
            handler: START,
            body: START,
            cont: START,
            terminal: START,
            region_end: START,
            table_end: 0,
            first: position,
            count: 1,
            entry_first: 0,
            entry_count: 0,
        });
        set.targets.push(START);
    }
    set
}

#[test]
fn a_list_in_order_pays_one_pass_and_another_pays_its_sort_too() {
    with_resolved(&nops(4), |builder, _| {
        for count in [0u32, 1, 2, 10, 100] {
            let pass = if count < 2 { 0 } else { u64::from(count) };
            let mut list: Vec<u32> = (0..count).collect();
            assert_eq!(paid(builder, |it| it.sort_unless_sorted(&mut list)), pass);
            list.reverse();
            let sort = sort_bound(list.len()).unwrap();
            assert_eq!(
                paid(builder, |it| it.sort_unless_sorted(&mut list)),
                pass + sort
            );
            assert!(list.is_sorted());
        }
    });
}

/// A list pays the comparisons that sort it, and starts to be sorted only
/// under quotas that would pay the most it may make.
#[test]
fn a_counted_sort_pays_what_it_compares_and_starts_under_its_worst_case() {
    with_resolved(&nops(4), |builder, _| {
        for count in [2u32, 3, 4, 20, 32, 33, 500] {
            let pass = u64::from(count) - 1;
            let worst = pass + sort_bound(count as usize).unwrap();
            for list in [(0..count).collect()].into_iter().chain(orders(count)) {
                let mut sorted = list.clone();
                let (work, looked) = paid_and_looked(builder, |it| it.sort_counted(&mut sorted));
                assert!(sorted.is_sorted());
                assert_eq!(work, looked, "{count}");
                assert!((pass..=worst).contains(&work), "{count}: {work}");
                // Two items take one comparison in any order.
                assert_eq!(work == pass, list.is_sorted() || count == 2, "{count}");

                let limit = builder.budget.limits.flow_work;
                let left = limit - builder.budget.flow_work();
                builder
                    .budget
                    .set_finish_reserve(left - worst + 1, 0)
                    .unwrap();
                let mut refused = list.clone();
                crate::LOOKED.set(0);
                let stop = builder.sort_counted(&mut refused).unwrap_err();
                assert!(matches!(
                    stop,
                    CfgStop::Resource(CfgResource::SessionWork | CfgResource::FlowWork)
                ));
                assert_eq!((refused, crate::LOOKED.get()), (list.clone(), 0));
                builder.budget.set_finish_reserve(left - worst, 0).unwrap();
                builder.sort_counted(&mut list.clone()).unwrap();
                builder.budget.set_finish_reserve(0, 0).unwrap();
            }
        }
    });
}

#[test]
fn the_scan_of_a_round_pays_one_pass_and_the_maps_that_the_tables_need() {
    for count in [4usize, 64, 65, 512] {
        with_resolved(&nops(count), |builder, resolution| {
            // Three records and six targets.
            let current = StructureState {
                tables: tables(3, START),
                ..StructureState::default()
            };
            let pass = count as u64 + 9;
            let words = count.div_ceil(64) as u64;
            for (table_sites, frame_sites, maps) in [(1, 0, 2), (1, 1, 2), (0, 1, 0)] {
                builder.candidates = Candidates {
                    table_sites,
                    frame_sites,
                    jumps: 0,
                    ways: 0,
                };
                let work = paid(builder, |it| {
                    let scan = it.scan_kept(&resolution, &current)?;
                    it.drop_scan(scan);
                    Ok(())
                });
                assert_eq!(work, pass + maps * words, "{count} {table_sites}");
            }
        });
    }
}

/// `count` instructions of one byte, a `jmp` over `gap` bytes that do not
/// decode, and a `ret`.
fn apart(count: usize, gap: usize) -> Vec<u8> {
    let mut text = nops(count);
    text[count - 1] = 0xe9;
    text.extend_from_slice(&(gap as u32).to_le_bytes());
    text.resize(text.len() + gap, 0xff);
    text.push(0xc3);
    text
}

/// A scan builds the maps when clearing them costs at most the pass or the
/// searches of the ways in, and searches each one otherwise.
#[test]
fn the_scan_of_a_round_searches_the_ways_in_when_the_blocks_are_far_apart() {
    let mut forms = [0; 4];
    for (count, targets, first) in [
        (16usize, 0usize, START),
        (60, 0, START),
        (4, 1, START),
        (4, 40, START),
        // Before the flow and past its last instruction, which costs nothing.
        (4, 1, START - 1),
        (4, 1, END - 1),
    ] {
        let mut set = tables(1, first);
        set.targets = vec![first; targets];
        set.records[0].count = targets as u32;
        let current = StructureState {
            tables: set,
            ..StructureState::default()
        };
        for gap in (0..0xe00).step_by(32) {
            let text = apart(count, gap);
            with_resolved(&text, |builder, resolution| {
                assert_eq!(resolution.keys.len(), count + 1);
                assert_eq!(builder.candidates.ways, 1);
                builder.candidates.table_sites = 1;
                let pass = (count + 1 + 1 + targets) as u64;
                let maps = 2 * text.len().div_ceil(64) as u64;
                // The entry, the target of the `jmp`, and the record and its
                // targets twice.
                let search = search_work(count + 1);
                let searches = (4 + 2 * targets) as u64 * search;
                let by_map = maps <= pass || maps <= searches;
                let mut marked = false;
                let work = paid(builder, |it| {
                    let scan = it.scan_kept(&resolution, &current)?;
                    marked = matches!(scan.addresses, Addresses::Marks(_));
                    it.drop_scan(scan);
                    Ok(())
                });
                let inside = if first == START { targets } else { 0 };
                let form = if by_map {
                    maps
                } else {
                    (2 + inside) as u64 * search
                };
                assert_eq!((marked, work), (!by_map, pass + form), "{count} {gap}");
                forms[0] += u32::from(maps == pass);
                forms[1] += u32::from(maps == searches);
                forms[2] += u32::from(by_map && maps > pass);
                forms[3] += u32::from(marked);
            });
        }
    }
    assert!(forms.iter().all(|&count| count > 0), "{forms:?}");
}

/// Both forms of the addresses of a scan, asked about every address of the
/// flow and around it, against a plain reading of the kept instructions.
#[test]
fn the_maps_and_the_marks_of_a_scan_give_the_same_answers() {
    // `je +1` into the immediate of a `mov`, whose candidates overlap, and a
    // `push` of 11 bytes, whose last bytes are the immediate.
    let mut text = [0x74, 0x01, 0xb8, 0x90, 0x90, 0x90, 0x90].repeat(4);
    text.extend_from_slice(&[
        0x2e, 0x2e, 0x2e, 0x2e, 0x2e, 0x2e, 0x68, 0x03, 0x10, 0x40, 0,
    ]);
    text.extend_from_slice(&apart(4, 0x400));
    let (mut found, mut entries) = ([0; 3], 0);
    with_resolved(&text, |builder, resolution| {
        assert!(resolution.excluded.contains(&true));
        let ways = resolution.records.iter().filter_map(Decoded::way_in);
        assert_eq!(builder.candidates.ways, ways.count());
        assert_ne!(builder.candidates.ways, builder.candidates.jumps);
        builder.candidates.table_sites = 1;
        let current = StructureState {
            tables: tables(2, START + 9),
            ..StructureState::default()
        };
        let kept: Vec<(u32, Decoded)> = (0..resolution.keys.len())
            .filter(|&index| resolution.kept[index])
            .map(|index| (resolution.keys[index], resolution.records[index]))
            .collect();
        let starts: Vec<u32> = kept.iter().map(|&(start, _)| start).collect();
        let count = search_work(resolution.keys.len());
        for maps in [true, false] {
            let before = builder.temp_bytes;
            let scan = with_maps(maps, || builder.scan_kept(&resolution, &current));
            let scan = scan.ok().unwrap();
            assert_eq!(matches!(scan.addresses, Addresses::Maps { .. }), maps);
            // Two maps with a bit per address, or a byte per candidate, and
            // the list of the one table site.
            let last = resolution.keys.last().unwrap();
            let words = AddressMap::words(START, last + 1);
            let marks = resolution.keys.len() as u64;
            let held = if maps { 2 * 8 * words } else { marks };
            let bytes = builder.temp_bytes - before;
            assert_eq!(bytes, held + size_of::<usize>() as u64);
            for (index, &key) in resolution.keys.iter().enumerate() {
                let entry = key == START
                    || current.targets().any(|target| target == key)
                    || kept.iter().any(|(_, record)| record.way_in() == Some(key));
                assert_eq!(scan.is_entry(&resolution, index), entry, "{maps} {key:x}");
                entries += u32::from(entry);
            }
            for address in START - 20..START + text.len() as u32 + 20 {
                let holder = kept
                    .iter()
                    .rfind(|&&(start, record)| start <= address && address < record.end(start));
                let expected = match holder {
                    Some(&(start, _)) if start == address => KeptAt::Start,
                    Some(_) => KeptAt::Inside,
                    None => KeptAt::Outside,
                };
                let near = |keys: &[u32], within: u32| {
                    let mut keys = keys.iter();
                    keys.any(|&key| key <= address && address - key < within)
                };
                let work = if maps {
                    let near = near(&starts, MAX_INSTRUCTION_BYTES + 1);
                    u64::from(expected != KeptAt::Start && near) * count
                } else {
                    let near = near(&resolution.keys, MAX_INSTRUCTION_BYTES);
                    let walk = u64::from(expected != KeptAt::Start && near);
                    count + walk * u64::from(MAX_INSTRUCTION_BYTES)
                };
                let mut answer = None;
                let units = paid(builder, |it| {
                    answer = Some(it.kept_at(&resolution, &scan, address)?);
                    Ok(())
                });
                assert_eq!(
                    (answer, units),
                    (Some(expected), work),
                    "{maps} {address:x}"
                );
                found[expected as usize] += 1;
            }
            builder.drop_scan(scan);
        }
    });
    assert!(found.iter().all(|&count| count > 0), "{found:?}");
    assert!(entries > 2, "{entries}");
}

/// The lists that a scan of the second phase has more, one of the jumps into
/// the instructions and one of the other addresses where they are entered.
#[test]
fn the_ways_into_a_region_pay_for_the_lists_that_hold_them() {
    let mut alone = None;
    for (branches, held, targets, handlers) in [
        (0usize, 0usize, 0usize, 0usize),
        (9, 0, 0, 0),
        (0, 17, 0, 0),
        (0, 0, 33, 0),
        (0, 0, 0, 65),
        (9, 17, 33, 65),
    ] {
        let context = format!("{branches} {held} {targets} {handlers}");
        // je +0 / mov edx, START / jmp [ecx*4+T]
        let mut text = [0x74, 0x00].repeat(branches);
        text.extend([0xba, 0x00, 0x10, 0x40, 0x00].repeat(held));
        text.extend([0xff, 0x24, 0x8d, 0x00, 0x19, 0x40, 0x00]);
        with_resolved(&text, |builder, resolution| {
            let count = branches + held + 1;
            assert_eq!(resolution.keys.len(), count);
            let mut set = tables(1, START);
            set.records[0].site = START;
            set.records[0].count = targets as u32;
            set.targets = vec![START; targets];
            let current = StructureState {
                tables: set,
                frames: frames(handlers),
            };
            let [without, with] = [None, Some(MAX_FLOW_WORK)].map(|region_work| {
                builder.region_work = region_work;
                let before = builder.temp_bytes;
                let mut bytes = 0;
                let work = paid(builder, |it| {
                    let scan = it.scan_kept(&resolution, &current)?;
                    bytes = it.temp_bytes - before;
                    it.drop_scan(scan);
                    Ok(())
                });
                assert_eq!(builder.temp_bytes, before, "{context}");
                (work, bytes)
            });
            let (jumps, entered) = (branches + targets, held + handlers);
            // Two units for each instruction and item, the search for the site
            // of the table, and the two sorts.
            let pass = 2 * (count as u64 + current.items()) + search_work(count);
            let sorts = sort_bound(jumps).unwrap() + sort_bound(entered).unwrap();
            assert_eq!(with.0 - without.0, pass + sorts, "{context}");
            // Each list grows to a power of two, from four. The rest is the
            // same for every flow.
            let grown = |len: usize| match len {
                0 => 0,
                _ => len.next_power_of_two().max(4) as u64,
            };
            let lists = 8 * grown(jumps) + 4 * grown(entered);
            let rest = with.1 - without.1 - lists;
            assert_eq!(rest, *alone.get_or_insert(rest), "{context}");
        });
    }
}

/// The set of a round gives back what it took for the bounds of its regions,
/// and the flow keeps them in its bytes.
#[test]
fn a_set_and_a_flow_hold_the_bytes_of_what_a_region_proved() {
    // `mov ecx, [eax] / test ecx, ecx / jl X / cmp ecx, 1 / jg X /`
    // `jmp [ecx*4+T] / X: ret / T: X, X`
    let text = [
        0x8b, 0x08, 0x85, 0xc9, 0x7c, 0x0c, 0x83, 0xf9, 0x01, 0x7f, 0x07, 0xff, 0x24, 0x8d, 0x14,
        0x10, 0x40, 0x00, 0xc3, 0xcc, 0x12, 0x10, 0x40, 0x00, 0x12, 0x10, 0x40, 0x00,
    ];
    with_decoded(&text, |builder, decoder| {
        builder.region_work = Some(MAX_FLOW_WORK);
        let before = builder.temp_bytes;
        let round = builder.recognize_round(&StructureState::default(), decoder);
        let (state, resolution) = round.ok().unwrap();
        builder.release_resolution(resolution);
        assert_eq!(state.tables.bounds.len(), 1);
        assert!(builder.temp_bytes > before);
        builder.drop_state(state);
        assert_eq!(builder.temp_bytes, before);
    });
    with_image(&text, |view, index, imports, budget| {
        let mut extension = Extension::default();
        let start = Va(view.image_base().0 + u64::from(START));
        let (options, kind) = (FlowOptions::EXTENDED, BuildKind::InitialDecode);
        let asked = Some(&mut extension);
        let flow = build_flow_accounted(
            view, index, imports, start, options, budget, kind, None, asked,
        );
        let flow = flow.unwrap();
        assert_eq!(extension.bounds.len(), 1);
        let held = retained_with(&flow, &mut extension.bounds);
        assert_eq!(flow.live_bytes, held);
        let bounds = extension.bounds.capacity() * size_of::<RegionBound>();
        let ranges = extension.bounds[0].held_bytes();
        assert!(ranges > 0);
        let own = retained_with(&flow, &mut Vec::new());
        assert_eq!(held, own + bounds as u64 + ranges);
    });
}

#[test]
fn the_mark_of_the_held_addresses_pays_the_searches_or_the_map() {
    for (count, nops, by_map) in [
        (1u32, 0usize, false),
        // Both cost the same.
        (2, 0, false),
        (3, 0, true),
        (3, 1000, false),
        (64, 0, true),
        (300, 0, true),
    ] {
        // `mov eax, address`, where every other address is one byte into the
        // instruction that holds it.
        let mut text = Vec::new();
        for position in 0..count {
            let at = START + 5 * position + position % 2;
            text.push(0xb8);
            text.extend_from_slice(&(0x40_0000 + at).to_le_bytes());
        }
        text.resize(text.len() + nops, 0x90);
        text.push(0xc3);
        with_resolved(&text, |builder, _| {
            let (held, instructions) = (u64::from(count), count as usize + nops + 1);
            let searches = held * search_work(instructions);
            let mapped = (text.len().div_ceil(64) + instructions) as u64 + held;
            assert_eq!(mapped < searches, by_map, "{mapped} {searches}");
            // An instruction to mark pays one search more.
            let marked = held / 2 * search_work(instructions);
            let work = mapped.min(searches) + marked;
            let temp = builder.temp_bytes;
            assert_eq!(paid(builder, |it| it.mark_inside()), work);
            assert_eq!(builder.temp_bytes, temp);
            for (position, record) in builder.decoded.values().enumerate() {
                let inside = position < count as usize && position % 2 == 1;
                assert_eq!(record.inside, inside, "{position} of {count}");
            }
        });
    }
}

/// The counts that size a scan follow the instructions that go out.
#[test]
fn the_candidates_are_the_ones_of_the_instructions_that_stay() {
    // `je +1` into the immediate of a `mov`, which holds a `jmp +0`.
    let mut text = [0x74, 0x01, 0xb8, 0xeb, 0x00, 0x90, 0x90].repeat(8);
    text.push(0xc3);
    with_resolved(&text, |builder, resolution| {
        let count = |builder: &Builder<'_, '_, '_>| {
            let mut found = Candidates::default();
            for record in builder.decoded.values() {
                found.add(record, builder.options);
            }
            found
        };
        let before = builder.candidates;
        assert_eq!((before, before.jumps), (count(builder), 8));
        builder.apply_kept(&resolution).ok().unwrap();
        assert_eq!(builder.candidates, count(builder));
        assert_ne!(builder.candidates, before);
    });
}

#[test]
fn a_set_kept_whole_is_applied_for_nothing_and_another_pays_its_passes() {
    for count in [4usize, 64, 512] {
        with_resolved(&nops(count), |builder, resolution| {
            assert_eq!(paid(builder, |it| it.apply_kept(&resolution)), 0);
            assert_eq!(builder.decoded.len(), count);
        });
    }
    // `je +1` into the immediate of a `mov`, whose candidates overlap.
    for count in [4usize, 32] {
        let mut text = [0x74, 0x01, 0xb8, 0x90, 0x90, 0x90, 0x90].repeat(count);
        text.push(0xc3);
        with_resolved(&text, |builder, resolution| {
            let rejected = resolution.excluded.iter().filter(|&&out| out).count();
            assert_eq!(rejected, count);
            let work = 2 * resolution.keys.len() as u64 + rejected as u64 * search_work(rejected);
            assert_eq!(paid(builder, |it| it.apply_kept(&resolution)), work);
            let kept = resolution.kept.iter().filter(|&&kept| kept).count();
            assert_eq!(builder.decoded.len(), kept);
            let excluded = resolution.keys.iter().zip(&resolution.excluded);
            let excluded = excluded.filter(|&(_, &out)| out).map(|(key, _)| key);
            assert!(builder.rejected.iter().eq(excluded));
        });
    }
}

#[test]
fn what_two_states_share_pays_a_search_for_each_record_and_its_items() {
    with_resolved(&nops(4), |builder, _| {
        for (left, right) in [(1usize, 1usize), (10, 3), (3, 100), (100, 100)] {
            let (one, other) = (tables(left, START), tables(right, START));
            let work = paid(builder, |it| {
                let shared = it.intersect_tables(&one, &other)?;
                assert_eq!(shared.records.len(), left.min(right));
                it.drop_table_set(shared);
                Ok(())
            });
            assert_eq!(work, left as u64 * (search_work(right) + 3));
            let (one, other) = (frames(left), frames(right));
            let work = paid(builder, |it| {
                let shared = it.intersect_frames(&one, &other)?;
                assert_eq!(shared.records.len(), left.min(right));
                it.drop_frame_set(shared);
                Ok(())
            });
            assert_eq!(work, left as u64 * (search_work(right) + 2));
        }
    });
}

#[test]
fn a_reduction_pays_its_round_two_intersections_and_the_comparison() {
    for entries in [2u8, 40] {
        // cmp eax, entries - 1; ja body; jmp [eax*4 + table]; `entries` bodies
        // of one `ret`, and the table.
        let body = START + 12;
        let table = body + u32::from(entries);
        let mut text = vec![0x83, 0xf8, entries - 1, 0x77, 0x07, 0xff, 0x24, 0x85];
        text.extend_from_slice(&(0x40_0000 + table).to_le_bytes());
        text.resize(text.len() + usize::from(entries), 0xc3);
        for target in body..table {
            text.extend_from_slice(&(0x40_0000 + target).to_le_bytes());
        }
        with_decoded(&text, |builder, decoder| {
            let mut state = StructureState::default();
            // The second round confirms the table.
            for _ in 0..2 {
                let (next, resolution) = builder.recognize_round(&state, decoder).ok().unwrap();
                builder.release_resolution(resolution);
                builder.enqueue_roots(&next);
                builder.decode(decoder, WorkKind::InitialDecode);
                state = next;
            }
            assert_eq!(state.items(), 1 + u64::from(entries));
            let round = paid(builder, |it| {
                let (same, resolution) = it.recognize_round(&state, decoder)?;
                it.release_resolution(resolution);
                assert_eq!(same, state);
                Ok(())
            });
            let mut copies = Vec::new();
            let shared = paid(builder, |it| {
                copies.push(it.intersect(&state, &state)?);
                Ok(())
            });
            let next = copies.pop().unwrap();
            let items = state.items();
            let work = paid(builder, |it| {
                it.reduce(state, next, decoder);
                Ok(())
            });
            assert_eq!(work, round + 2 * shared + items);
        });
    }
}

#[test]
fn a_target_that_does_not_decode_refuses_its_table() {
    with_resolved(&nops(16), |builder, resolution| {
        builder.candidates.table_sites = 1;
        let scan = builder.scan_kept(&resolution, &StructureState::default());
        let scan = scan.ok().unwrap();
        for (failure, refused) in [(None, false), (Some(Failure::Invalid), true)] {
            builder.failed.extend(failure.map(|it| (START + 0x400, it)));
            let mut set = tables(1, START + 0x400);
            let none = TableSet::default();
            let checked = builder.check_conflicts(&resolution, &none, &scan, &mut set);
            assert!(checked.is_ok());
            let reason = refused.then_some(UnresolvedReason::JumpTableTargetInvalid);
            assert_eq!(set.records[0].reason, reason);
        }
    });
}

#[test]
fn the_conflicts_pay_every_sort_and_every_search() {
    for (count, instructions) in [(1usize, 16usize), (10, 16), (10, 256), (60, 256)] {
        with_resolved(&nops(instructions), |builder, resolution| {
            builder.candidates.table_sites = 1;
            let none = StructureState::default();
            let scan = builder.scan_kept(&resolution, &none).ok().unwrap();
            let records = count as u64;
            let key = search_work(instructions);
            let range = search_work(count);
            // Each record four times, its two targets, its range twice, and a
            // search of the data near its targets.
            let fixed = records * (8 + range) + sort_bound(count).unwrap();
            let none = TableSet::default();
            let work = |builder: &mut Builder<'_, '_, '_>, current: &TableSet, first: u32| {
                let mut set = tables(count, first);
                paid(builder, |it| {
                    it.check_conflicts(&resolution, current, &scan, &mut set)
                })
            };
            let kept = fixed + records * (key + search_work(0));
            assert_eq!(work(builder, &none, START), kept);
            // A table of the round before looks for the instructions near it,
            // at least the last one below.
            let again = fixed + records * (key + range + 2 * key + 1);
            assert_eq!(work(builder, &tables(count, START), START), again);
            // A target that is not kept is looked for among the failed decodes,
            // after the instruction that starts right before it.
            let apart = 2 * records * search_work(0);
            assert_eq!(work(builder, &none, START + 0x400), kept + apart);
            let end = START + instructions as u32;
            let near = apart + 2 * records * key;
            assert_eq!(work(builder, &none, end), kept + near);
            let past = end + MAX_INSTRUCTION_BYTES - 1;
            assert_eq!(work(builder, &none, past), kept + near - records * key);
            // The second target is the first byte of a table.
            let inside = apart + 2 * records * range;
            assert_eq!(work(builder, &none, 0x18ff), kept + inside);
            // The first target is the last byte of the tables, which ends the
            // check of its record.
            let first = records * (range + search_work(0));
            let last_byte = 0x1900 + 8 * count as u32 - 1;
            assert_eq!(work(builder, &none, last_byte), kept + first);
        });
    }
}

/// `frames` with the bodies and the handlers that `body` gives, each opened
/// after the one before.
fn frames_of(kind: FrameKind, bodies: &[u32]) -> FrameSet {
    let mut set = frames(bodies.len());
    for (record, &body) in set.records.iter_mut().zip(bodies) {
        record.kind = Some(kind);
        record.body = body;
        record.link = body;
        record.terminal = 0;
    }
    set
}

#[test]
fn the_continuations_pay_the_sort_of_the_bodies() {
    with_resolved(&nops(16), |builder, resolution| {
        for count in [3u32, 40, 300] {
            let sorted: Vec<u32> = (0..count).collect();
            let work = |builder: &mut Builder<'_, '_, '_>, bodies: &[u32]| {
                let bodies: Vec<u32> = bodies.iter().map(|body| START + body).collect();
                let mut set = frames_of(FrameKind::Finally, &bodies);
                paid_and_looked(builder, |it| {
                    it.read_continuations(&resolution, &mut Vec::new(), &mut set)
                })
            };
            let mut reversed = sorted.clone();
            reversed.reverse();
            let (first, one_pass) = work(builder, &sorted);
            let (last, looked) = work(builder, &reversed);
            let sort = sort_bound(count as usize).unwrap();
            assert_eq!(last - first, looked - one_pass, "{count}");
            assert!(
                (one_pass + 1..=one_pass + sort).contains(&looked),
                "{count}"
            );

            // A refused sort ends the pass, and nothing is read or charged after it.
            let before = builder.budget.flow_work();
            let left = builder.budget.limits.flow_work - before;
            let worst = u64::from(count) - 1 + sort;
            let reserve = left - worst + 1;
            builder.budget.set_finish_reserve(reserve, 0).unwrap();
            let bodies: Vec<u32> = reversed.iter().map(|body| START + body).collect();
            let mut set = frames_of(FrameKind::Finally, &bodies);
            crate::LOOKED.set(0);
            let stop = builder.read_continuations(&resolution, &mut Vec::new(), &mut set);
            assert!(stop.is_err());
            let work = builder.budget.flow_work() - before;
            assert_eq!((work, crate::LOOKED.get()), (0, 0), "{count}");
            builder.budget.set_finish_reserve(0, 0).unwrap();
        }
    });
}

/// `count` times `je` over `mov fs:[eax], edx; push CONT; jmp body`, then the
/// bodies, each a `ret`. The continuation of the body `at` is `START + at`, and
/// the jumps go to the bodies from the first to the last or, when `backward`,
/// from the last to the first.
fn closings(count: u32, backward: bool) -> (Vec<u8>, Vec<u32>) {
    let mut text = Vec::new();
    for unit in 0..count {
        let body = if backward { count - 1 - unit } else { unit };
        text.extend([0x74, 0x0d, 0x64, 0x89, 0x10, 0x68]);
        text.extend((0x40_0000 + START + body).to_le_bytes());
        text.push(0xe9);
        // Past the units and the `ret` that ends them.
        let offset = 15 * (count - unit - 1) + 1 + body;
        text.extend(offset.to_le_bytes());
    }
    text.resize(text.len() + count as usize + 1, 0xc3);
    let bodies = (0..count).map(|body| START + 15 * count + 1 + body);
    (text, bodies.collect())
}

/// Only the continuations of `finally` frames read the jumps, and they see them
/// in the order of their targets, whatever the order of the scan.
#[test]
fn the_continuations_sort_the_jumps_that_they_read_and_no_other_frame_does() {
    for count in [3u32, 40, 200] {
        for backward in [false, true] {
            let (text, bodies) = closings(count, backward);
            with_resolved(&text, |builder, resolution| {
                builder.candidates.frame_sites = 1;
                let state = StructureState::default();
                let pass = resolution.keys.len() as u64;
                let mut scans = Vec::new();
                let scan = paid_and_looked(builder, |it| {
                    scans.push(it.scan_kept(&resolution, &state)?);
                    Ok(())
                });
                assert_eq!(scan, (pass, 0), "the scan sorts nothing");
                let mut scan = scans.pop().unwrap();
                assert_eq!(scan.jumps.len(), count as usize);
                assert_eq!(scan.jumps.is_sorted(), !backward);

                let mut other = frames_of(FrameKind::Except, &bodies);
                let none = paid_and_looked(builder, |it| {
                    it.read_continuations(&resolution, &mut scan.jumps, &mut other)
                });
                assert_eq!(none, (0, 0));

                // Jumps to before and after the bodies, which none of them needs.
                scan.jumps.insert(0, (u32::MAX, START));
                scan.jumps.push((0, START));
                let mut set = frames_of(FrameKind::Finally, &bodies);
                let work = paid(builder, |it| {
                    it.read_continuations(&resolution, &mut scan.jumps, &mut set)
                });
                for (at, record) in (0..).zip(&set.records) {
                    assert_eq!(record.cont, START + at, "{count} {backward}");
                }
                // A pass over every jump, the order of the bodies and of the
                // jumps that go to them, and each body with its one jump.
                assert_eq!(scan.jumps.len(), count as usize);
                let count = u64::from(count);
                let work = work - (count + 2);
                let least = 2 * (count - 1);
                let most = least + sort_bound(scan.jumps.len()).unwrap();
                let search = search_work(scan.jumps.len());
                let order = work - count * (search + 2 * CONTINUATION_PROBE_WORK);
                assert!((least..=most).contains(&order), "{count}: {order}");
                assert_eq!(order == least, !backward, "{count}");
                builder.drop_scan(scan);
            });
        }
    }
}

#[test]
fn the_points_of_the_frames_pay_their_sort_from_the_work_held_for_finish() {
    with_resolved(&nops(4), |builder, _| {
        for count in [1u32, 2, 40, 300] {
            for (order, bodies) in orders(count).into_iter().enumerate() {
                builder.structures.frames = frames_of(FrameKind::Except, &bodies);
                let points = 2 * count as usize;
                let (work, looked) = paid_and_looked(builder, |it| {
                    let found = it.frame_points()?;
                    assert_eq!(found.len(), points + count as usize);
                    // The searches find every handler and every link.
                    assert_eq!(found.at(START).count(), count as usize);
                    assert!(bodies.iter().all(|&at| found.has(at, PointRole::Link)));
                    it.release_points(found);
                    Ok(())
                });
                // Two passes over them, and the comparisons that sort them.
                assert_eq!(work, 2 * points as u64 + looked, "{count} {order}");
                let sort = sort_bound(points).unwrap();
                assert!(looked < points as u64 + sort, "{count} {order}");
                // One frame has its opening before its handler.
                assert_eq!(looked == points as u64 - 1, count == 1, "{count}");

                // A walk over the addresses finds at each one what a search finds.
                let found = builder.frame_points().unwrap();
                let mut reached = 0;
                for rva in START - 1..=START + count {
                    let sought = found.seek(&mut reached, rva).iter();
                    let sought = sought.map(|&(_, role, record)| (role, record as usize));
                    assert!(sought.eq(found.at(rva)), "{count} {order} {rva:#x}");
                }
                builder.release_points(found);
            }
            let state = StructureState {
                frames: frames_of(FrameKind::Except, &orders(count)[0]),
                ..StructureState::default()
            };
            builder.set_structure_reserve(&state).unwrap();
            let points = 2 * count as usize;
            let frame = FINISH_WORK_PER_FRAME + 2 * EDGE_WORK;
            let held = u64::from(count) * frame + 3 * points as u64 + sort_bound(points).unwrap();
            // Each frame may have a data range too.
            let ranges = counted_sort_bound(count as usize).unwrap();
            assert_eq!(builder.structure_finish.0, held + ranges);
        }
        builder.structures = StructureState::default();
    });
}

/// The `on` tables and the jump tables pay their sorts, and a search for each
/// range and for each target that is looked for in the others.
#[test]
fn the_conflicts_of_the_on_tables_pay_every_sort_and_every_search() {
    with_resolved(&nops(4), |builder, _| {
        for (count, others) in [(1usize, 0usize), (1, 1), (10, 40), (300, 40), (40, 300)] {
            for bodies in orders(count as u32) {
                let mut on = frames_of(FrameKind::On, &bodies);
                for record in &mut on.records {
                    record.body = 0x10_0000 + 16 * record.body;
                    record.table_end = record.body + 16;
                }
                let mut state = StructureState {
                    tables: tables(others, START),
                    frames: on,
                };
                state.tables.records.reverse();
                let (work, looked) =
                    paid_and_looked(builder, |it| it.structure_conflicts(&mut state));
                // No table touches another, but equal ones are the same.
                assert!(state.frames.records.iter().all(|it| it.reason.is_none()));
                assert!(state.tables.records.iter().all(|it| it.reason.is_none()));
                let (on, jump) = (count as u64, 2 * others as u64);
                // The least and the most that a sort compares.
                let sort = |items: usize, in_order: bool| {
                    let least = items.saturating_sub(1) as u64;
                    let most = if in_order {
                        0
                    } else {
                        sort_bound(items).unwrap()
                    };
                    [least, least + most]
                };
                // One handler for each frame, and two targets for each table.
                let targets = on + jump;
                let expected = on
                    + jump
                    + targets
                    + (on + on) * search_work(2 * others)
                    + (jump + targets) * search_work(count);
                let sorts = [sort(count, bodies.is_sorted()), sort(others, others < 2)];
                let [least, most] = [0, 1].map(|side| expected + sorts[0][side] + sorts[1][side]);
                assert!((least..=most).contains(&work), "{count} {others}: {work}");
                assert!(looked <= work - (on + jump + targets), "{looked} {work}");
            }
        }
    });
}

/// The two data ranges of each table and the one of each frame are sorted from
/// the work held for `finish`. Of the tables of one address and kind the
/// longest one stays.
#[test]
fn the_data_ranges_pay_their_sort_from_the_work_held_for_finish() {
    with_resolved(&nops(4), |builder, _| {
        for (tables_of, frames_of) in [(0usize, 0usize), (1, 0), (3, 0), (40, 5)] {
            let state = StructureState {
                tables: tables(tables_of, START),
                frames: frames(frames_of),
            };
            builder.set_structure_reserve(&state).unwrap();
            let table = FINISH_WORK_PER_TABLE + 2 * EDGE_WORK;
            let frame = FINISH_WORK_PER_FRAME + 2 * EDGE_WORK;
            let points = state
                .frames
                .active()
                .map(FrameRecord::points)
                .sum::<usize>();
            let ranges = counted_sort_bound(2 * tables_of + frames_of).unwrap();
            let held = tables_of as u64 * table
                + frames_of as u64 * frame
                + 3 * points as u64
                + sort_bound(points).unwrap()
                + ranges;
            assert_eq!(builder.structure_finish.0, held, "{tables_of} {frames_of}");
        }
        let range = |start_rva, len, kind| DataRange {
            start_rva,
            len,
            kind,
        };
        let (address, index) = (DataKind::AddressTable, DataKind::IndexTable);
        let mut ranges = vec![
            range(8, 4, address),
            range(4, 2, index),
            range(4, 8, address),
            range(4, 16, address),
        ];
        builder.sort_counted(&mut ranges).unwrap();
        let sorted = [
            range(4, 16, address),
            range(4, 8, address),
            range(4, 2, index),
            range(8, 4, address),
        ];
        assert_eq!(ranges, sorted);
    });
}

#[test]
fn a_quota_is_no_refusal_of_an_extended_flow() {
    with_image(&nops(2), |view, index, imports, budget| {
        let options = FlowOptions::EXTENDED;
        let key = FlowKey {
            image_id: view.id(),
            start: Va(u64::from(START)),
            options,
        };
        // How the extension ends for a flow of `status` with a reference that
        // it does not follow, and the status that the flow is left with.
        let mut checked = |status: FlowStatus, flow_work: u64| {
            let mut extension = Extension {
                ended: Ended::Accepted,
                ..Extension::default()
            };
            let mut flow = Flow::empty(key, status);
            flow.unresolved.push(UnresolvedEdge {
                site_rva: START,
                target_rva: 0,
                target_known: false,
                reason: UnresolvedReason::Indirect,
                limit: None,
            });
            budget.limits.flow_work = flow_work;
            let mut builder = Builder::new(view, index, imports, options, START, END, budget);
            builder.extension = Some(&mut extension);
            builder.check_extended(&mut flow);
            drop(builder);
            (extension.ended, flow.status)
        };
        let stopped = |quota| FlowStatus::Partial(PartialReason::Resource(quota));
        let whole = FlowStatus::Complete;
        assert_eq!(checked(whole, 1_000), (Ended::Refused, whole));
        // A quota that stopped the flow before, and one that ends here.
        let before = stopped(CfgResource::SessionWork);
        assert_eq!(checked(before, 1_000), (Ended::Accepted, before));
        let here = stopped(CfgResource::FlowWork);
        assert_eq!(checked(whole, 0), (Ended::Accepted, here));
    });
}
