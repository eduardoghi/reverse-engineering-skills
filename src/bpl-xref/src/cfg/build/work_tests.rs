//! What the sorts, the searches and the passes of a round charge, in units of
//! work and at two sizes or more. No test measures time.

use super::exceptions::{FrameRecord, FrameSet};
use super::rounds::{
    Addresses, Candidates, KeptAt, MAX_INSTRUCTION_BYTES, Resolution, StructureState, with_maps,
};
use super::tables::{TableRecord, TableSet};
use super::tests::fixture;
use super::*;
use crate::code_index::sort_bound;
use crate::x86::Register;
use crate::{Budget, ClassIndex, ExportTable};

const START: u32 = 0x1000;
const END: u32 = 0x2000;

/// Runs `body` on the flow of `text`, decoded without structures.
fn with_decoded<T>(
    text: &[u8],
    body: impl FnOnce(&mut Builder<'_, '_, '_>, &mut Decoder<'_>) -> T,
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
    let options = FlowOptions {
        include_jump_tables: true,
        include_exceptions: true,
        ..FlowOptions::default()
    };
    let mut builder = Builder::new(&view, &index, &imports, options, START, END, &mut budget);
    builder.enqueue(START);
    let Ok(mut decoder) = builder.budget.lend_decoder(&view) else {
        panic!("the decoder is lent");
    };
    builder.decode(&mut decoder, WorkKind::InitialDecode);
    body(&mut builder, &mut decoder)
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
