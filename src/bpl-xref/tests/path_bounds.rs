#![forbid(unsafe_code)]

//! The bound of a jump table from every path into its jump, over a region of
//! an extended flow, on the shapes that compilers write and on programs made
//! to break the proof.

use bpl_xref::analysis::Analysis;
use bpl_xref::case::{CaseOutcome, run_case};
use bpl_xref::cfg::{
    BasicBlock, CfgBudget, CfgLimits, CfgResource, DataKind, EDGE_TABLE_CASE, ExtensionStats, Flow,
    FlowCache, FlowOptions, FlowStatus, JumpTable, PartialReason, RegionBound, Unfollowed,
    UnresolvedReason,
};
use bpl_xref::locate::Exhaustion;
use bpl_xref::{Budget, ClassIndex, CodeIndex, ExportTable, ImportTable, PeView, Va};

#[path = "support/exception_images.rs"]
mod exception_images;
#[path = "support/held_addresses.rs"]
mod held_addresses;
#[path = "support/locate_images.rs"]
mod locate_images;
#[path = "support/table_images.rs"]
mod table_images;
use table_images::*;

#[derive(Debug)]
struct Out {
    status: FlowStatus,
    exhaustive: bool,
    unfollowed: Option<Unfollowed>,
    tables: Vec<JumpTable>,
    bounds: Vec<RegionBound>,
    cases: Vec<u32>,
    /// Where the blocks start.
    blocks: Vec<u32>,
    /// `(start, bytes)` of the tables of addresses.
    data: Vec<(u32, u32)>,
    /// Where the blocks start in the flow that a refused extension followed.
    followed: Vec<u32>,
    /// The limit that the extension came to.
    limit: Option<CfgResource>,
    /// The jumps of the tables refused for their bound.
    without: Vec<u32>,
    stats: ExtensionStats,
}

impl Out {
    fn bound(&self, table: &JumpTable) -> Option<&RegionBound> {
        self.bounds
            .iter()
            .find(|bound| bound.site_rva == table.site_rva)
    }

    /// `(low, entries, exits)` of the only table, with 3 for more than two
    /// exits.
    fn only(&self) -> (i32, u32, usize) {
        let [table] = &self.tables[..] else {
            panic!("one table expected in {self:?}");
        };
        self.bound(table).map_or((0, table.bound, 0), |bound| {
            let exits = bound.exits.iter().filter(|&&exit| exit != 0).count();
            (
                bound.low,
                table.bound,
                exits + usize::from(bound.more_exits),
            )
        })
    }

    fn regional(&self) -> usize {
        self.bounds.len()
    }

    /// Extensions that ran, whatever came of them.
    fn tried(&self) -> u64 {
        let stats = self.stats;
        stats.accepted + stats.refused + stats.stopped
    }
}

fn block_starts(flow: &Flow) -> Vec<u32> {
    flow.blocks.iter().map(|block| block.start_rva).collect()
}

fn flow_with(data: &[u8], limits: Option<CfgLimits>, options: FlowOptions) -> Out {
    flows_with(data, &[TEXT_RVA], limits, options).remove(0)
}

/// The flows of `starts` in one session, with its counters after each one.
fn flows_with(
    data: &[u8],
    starts: &[u32],
    limits: Option<CfgLimits>,
    options: FlowOptions,
) -> Vec<Out> {
    let mut parent = Budget::default();
    let view = PeView::parse(data, &mut parent).unwrap();
    let exports = ExportTable::parse(&view, &mut parent).unwrap();
    let imports = ImportTable::parse(&view, &mut parent).unwrap();
    let classes = ClassIndex::discover(&view, &mut parent).unwrap();
    let index = CodeIndex::build(&view, &exports, &imports, &classes, &mut parent).unwrap();
    let limits = limits.unwrap_or_else(|| CfgLimits::for_budget(&parent, TEXT_RAW as u64));
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    let mut outs = Vec::new();
    for &start in starts {
        let start = Va(u64::from(BASE + start));
        let mut followed = Vec::new();
        let (flow, bounds) = cache
            .get_extended(
                &view,
                &index,
                &imports,
                start,
                options,
                &mut budget,
                &mut |refused, _| followed = block_starts(refused),
            )
            .unwrap();
        let mut cases: Vec<u32> = flow
            .edges
            .iter()
            .filter(|edge| edge.kind == EDGE_TABLE_CASE)
            .map(|edge| edge.target_rva)
            .collect();
        cases.sort_unstable();
        let apart = |pair: &[BasicBlock]| {
            let [block, next] = pair else {
                return true;
            };
            block.start_rva + u32::from(block.len) <= next.start_rva
        };
        assert!(flow.blocks.windows(2).all(apart), "{:?}", flow.blocks);
        let mut out = Out {
            status: flow.status,
            exhaustive: flow.exhaustive(),
            unfollowed: flow.unfollowed(),
            tables: flow.jump_tables.clone(),
            bounds: bounds.to_vec(),
            cases,
            blocks: block_starts(flow),
            data: flow
                .data_ranges
                .iter()
                .filter(|range| range.kind == DataKind::AddressTable)
                .map(|range| (range.start_rva, range.len))
                .collect(),
            followed,
            limit: None,
            without: flow
                .unresolved
                .iter()
                .filter(|edge| {
                    matches!(
                        edge.reason,
                        UnresolvedReason::JumpTableNoBound
                            | UnresolvedReason::JumpTableAmbiguousBound
                    )
                })
                .map(|edge| edge.site_rva)
                .collect(),
            stats: ExtensionStats::default(),
        };
        out.stats = cache.stats.extensions;
        out.limit = cache.extension_limit();
        // A region needs every way into its jump. Of what a flow does not
        // follow, only another function that it jumps to is taken not to come
        // back into it.
        if out.regional() > 0 {
            assert!(out.exhaustive, "{out:?}");
            let left = matches!(out.unfollowed, None | Some(Unfollowed::OtherFunction));
            assert!(left, "{out:?}");
        }
        outs.push(out);
    }
    assert_eq!(budget.temp_bytes(), 0, "temporary bytes leak");
    assert_eq!(budget.retained_bytes(), cache.retained_bytes());
    cache.clear(&mut budget).unwrap();
    assert_eq!(budget.retained_bytes(), 0);
    assert!(budget.accounting_consistent());
    outs
}

fn flow(data: &[u8]) -> Out {
    flow_with(data, None, FlowOptions::EXTENDED)
}

/// `count` bodies of one `ret`, from `rva`.
fn bodies(text: &mut Text, rva: u32, count: u32) -> Vec<u32> {
    let bodies: Vec<u32> = (0..count).map(|case| rva + case).collect();
    for &body in &bodies {
        text.at(body, &[0xc3]);
    }
    bodies
}

#[test]
fn both_tails_of_a_shifted_range_leave_nine_entries_from_minus_eight() {
    let mut text = Text::new();
    // cmp ecx, 0x20 / ja X / sub ecx, 8 / jg Y / jmp [ecx*4+T]
    text.at(0x1000, &[0x83, 0xf9, 0x20]);
    text.short(0x1003, 0x77, 0x1030);
    text.at(0x1005, &[0x83, 0xe9, 0x08]);
    text.short(0x1008, 0x7f, 0x1032);
    text.table_jump(0x100a, 0x8d, 0x1060);
    text.at(0x1030, &[0xc3, 0xcc, 0xc3]);
    let cases = bodies(&mut text, 0x1080, 9);
    text.table(0x1040, &cases);
    let out = flow(&image(&text, None));
    assert_eq!(out.only(), (-8, 9, 2));
    assert_eq!(out.tables[0].table_rva, 0x1040);
    assert_eq!(out.cases, cases);
    assert!(out.exhaustive);
    assert_eq!(out.stats.accepted, 1);
}

#[test]
fn signed_tests_and_a_shift_leave_seventeen_entries() {
    let mut text = Text::new();
    // test edx, edx / jle Z / mov ch, cl / cmp edx, 0x20 / jg Y / shr edx, 1 / jmp [edx*4+T]
    text.at(0x1000, &[0x85, 0xd2]);
    text.short(0x1002, 0x7e, 0x1030);
    text.at(0x1004, &[0x88, 0xcd, 0x83, 0xfa, 0x20]);
    text.short(0x1009, 0x7f, 0x1032);
    text.at(0x100b, &[0xd1, 0xea]);
    text.table_jump(0x100d, 0x95, 0x1040);
    text.at(0x1030, &[0xc3, 0xcc, 0xc3]);
    let cases = bodies(&mut text, 0x10a0, 17);
    text.table(0x1040, &cases);
    let out = flow(&image(&text, None));
    assert_eq!(out.only(), (0, 17, 2));
    assert_eq!(out.cases, cases);
    assert!(out.exhaustive);
}

#[test]
fn two_guards_that_share_a_jump_give_one_bound() {
    let mut text = Text::new();
    // `test eax, eax / je B`
    // `A: mov ecx, [edx] / cmp ecx, 3 / ja D / jmp J`
    // `B: mov ecx, [ebx] / cmp ecx, 3 / jbe J / D: ret`
    // `J: jmp [ecx*4+T]`
    text.at(0x1000, &[0x85, 0xc0]);
    text.short(0x1002, 0x74, 0x100d);
    text.at(0x1004, &[0x8b, 0x0a, 0x83, 0xf9, 0x03]);
    text.short(0x1009, 0x77, 0x1014);
    text.short(0x100b, 0xeb, 0x1016);
    text.at(0x100d, &[0x8b, 0x0b, 0x83, 0xf9, 0x03]);
    text.short(0x1012, 0x76, 0x1016);
    text.at(0x1014, &[0xc3, 0xcc]);
    text.table_jump(0x1016, 0x8d, 0x1040);
    let cases = bodies(&mut text, 0x1080, 4);
    text.table(0x1040, &cases);
    let out = flow(&image(&text, None));
    assert_eq!(out.only(), (0, 4, 1));
    assert_eq!(out.cases, cases);
    assert!(out.exhaustive);
}

/// `shr eax, 0x14 / mov ecx, eax / and cl, 7 / cmp cl, 5 / ja D /
/// mov cx, 0xa / and eax, 7 / jmp [eax*4+T]`, with a second table right
/// after the six entries that the comparison leaves.
fn bit_field(overlapped: bool) -> Vec<u8> {
    let mut text = Text::new();
    text.at(
        0x1000,
        &[
            0xc1, 0xe8, 0x14, 0x89, 0xc1, 0x80, 0xe1, 0x07, 0x80, 0xf9, 0x05,
        ],
    );
    text.short(0x100b, 0x77, 0x1030);
    text.at(0x100d, &[0x66, 0xb9, 0x0a, 0x00, 0x83, 0xe0, 0x07]);
    text.table_jump(0x1014, 0x85, 0x1040);
    text.at(0x1030, &[0xc3]);
    let mut cases = bodies(&mut text, 0x1080, 6);
    if overlapped {
        // Case 0 is `mov eax, [ebx] / cmp eax, 1 / ja D / jmp [eax*4+T2]`.
        text.at(0x1090, &[0x8b, 0x03, 0x83, 0xf8, 0x01]);
        text.short(0x1095, 0x77, 0x1030 + 0x40);
        text.at(0x1070, &[0xc3]);
        text.table_jump(0x1097, 0x85, 0x1058);
        cases[0] = 0x1090;
        text.at(0x10b0, &[0xc3, 0xc3]);
        text.table(0x1058, &[0x10b0, 0x10b1]);
    } else {
        text.table(0x1058, &[0x10b0, 0x10b1]);
        text.at(0x10b0, &[0xc3, 0xc3]);
    }
    text.table(0x1040, &cases);
    image(&text, None)
}

#[test]
fn a_test_above_a_mask_bounds_the_table_that_the_mask_would_widen() {
    // Without the comparison the mask would give eight entries, two of them
    // in no execution.
    let out = flow(&bit_field(false));
    assert_eq!(out.only(), (0, 6, 1));
    assert_eq!(out.cases, (0x1080..0x1086).collect::<Vec<u32>>());
    assert!(out.exhaustive);
    // The two extra entries belong to a table that case 0 reaches.
    let out = flow(&bit_field(true));
    assert_eq!(out.tables.len(), 2, "{out:?}");
    assert_eq!(out.tables[0].bound, 6);
    assert_eq!(out.tables[1].bound, 2);
    assert!(out.exhaustive);
}

#[test]
fn a_mask_that_the_chain_bounds_stays_as_it_is() {
    let shape = |load: &[u8]| {
        let mut text = Text::new();
        // and eax, 3 / jmp [eax*4+T]
        text.at(0x1000, load);
        text.at(0x1000 + load.len() as u32, &[0x83, 0xe0, 0x03]);
        text.table_jump(0x1003 + load.len() as u32, 0x85, 0x1040);
        let cases = bodies(&mut text, 0x1080, 4);
        text.table(0x1040, &cases);
        flow(&image(&text, None))
    };
    let out = shape(&[]);
    assert_eq!(out.only(), (0, 4, 0));
    assert_eq!((out.regional(), out.tried()), (0, 0));
    // mov eax, [ecx]. Neither of the two takes the mask then.
    refused(&shape(&[0x8b, 0x01]));
}

/// `mov ecx, [eax] / cmp ecx, 0x20 / ja X / sub ecx, 8 / jg Y /
/// jmp [ecx*4+T]`, with `extra` before the jump and a prologue that may
/// enter in the middle.
fn shifted(prologue: &dyn Fn(&mut Text), extra: &[u8]) -> Out {
    let mut text = Text::new();
    text.at(0x1000, &[0x90; 0x10]);
    prologue(&mut text);
    text.at(0x1010, &[0x8b, 0x08, 0x83, 0xf9, 0x20]);
    text.short(0x1015, 0x77, 0x1030);
    text.at(0x1017, &[0x83, 0xe9, 0x08]);
    text.short(0x101a, 0x7f, 0x1032);
    text.at(0x101c, extra);
    text.table_jump(0x101c + extra.len() as u32, 0x8d, 0x1060);
    text.at(0x1030, &[0xc3, 0xcc, 0xc3]);
    let cases = bodies(&mut text, 0x1080, 9);
    text.table(0x1040, &cases);
    flow(&image(&text, None))
}

/// Refused for what the code does, and not by a limit.
fn refused(out: &Out) {
    assert_eq!(out.limit, None);
    assert!(out.tables.is_empty(), "{out:?}");
    assert!(!out.exhaustive);
    assert_eq!(
        out.status,
        FlowStatus::Partial(PartialReason::UnresolvedTarget)
    );
}

/// The image with a function at 0x1ff0 that calls the one at 0x1000.
fn called(data: &[u8]) -> Vec<u8> {
    let mut data = data.to_vec();
    let call = [0x55, 0x8b, 0xec, 0xe8, 0x08, 0xf0, 0xff, 0xff, 0x5d, 0xc3];
    data[HEADERS + 0xff0..][..call.len()].copy_from_slice(&call);
    data
}

/// The flow at 0x1000 of an image that only `limit` leaves without its tables.
/// The next request knows it too, and `case` names it for each of the jumps.
fn limited(data: &[u8], limit: CfgResource) {
    let data = called(data);
    let outs = flows_with(&data, &[0x1000; 2], None, FlowOptions::EXTENDED);
    for out in &outs {
        assert_eq!((out.stats.accepted, out.limit), (0, Some(limit)));
    }
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let sites: Vec<(String, Va)> = outs[0]
        .without
        .iter()
        .map(|&site| Va(u64::from(BASE + site)))
        .map(|site| (format!("{:x}", site.0), site))
        .collect();
    assert!(!sites.is_empty());
    let mut text = Vec::new();
    let report = run_case(&mut text, &mut analysis, &sites).unwrap();
    let cause = Exhaustion::Cfg(limit);
    for outcome in report.outcomes() {
        assert_eq!(outcome, &CaseOutcome::NotAnalyzed(cause));
    }
    assert_eq!(report.not_analyzed, sites.len() as u64);
    assert_eq!(report.stopped_at, Some((sites[0].1, cause)));
    let line =
        |(argument, _): &(String, Va)| format!("{argument}: not analyzed (limit {limit:?})\n");
    let lines: String = sites.iter().map(line).collect();
    assert_eq!(String::from_utf8(text).unwrap(), lines);
}

#[test]
fn the_shifted_range_stands_after_a_load_and_harmless_code() {
    let out = shifted(&|_| {}, &[0x90]);
    assert_eq!(out.only(), (-8, 9, 2));
    // mov eax, [ebx] / lea esi, [esi+ecx] write no register of the proof.
    let out = shifted(&|_| {}, &[0x8b, 0x03, 0x8d, 0x34, 0x0e]);
    assert_eq!(out.only(), (-8, 9, 2));
}

#[test]
fn a_branch_into_the_chain_joins_the_region() {
    // test edx, edx / jne 0x1017. The value of ecx at the entry is free, so
    // the region that starts at the entry sees no test of the low side.
    let out = shifted(
        &|text| {
            text.at(0x1000, &[0x85, 0xd2]);
            text.short(0x1002, 0x75, 0x1017);
        },
        &[],
    );
    refused(&out);
    // mov ecx, value / test edx, edx / jne 0x1017. The value enters below
    // the first test and only the second one looks at it. 3 becomes -5 and
    // 12 becomes 4, which `jg` takes away. The way from the entry to the
    // load is an exit of the region.
    for value in [3, 12] {
        let out = shifted(
            &|text| {
                text.at(0x1000, &[0xb9, value, 0x00, 0x00, 0x00, 0x85, 0xd2]);
                text.short(0x1007, 0x75, 0x1017);
            },
            &[],
        );
        assert_eq!(out.only(), (-8, 9, 3), "{out:?}");
    }
    // `jg` after a subtraction compares the value from before it, so
    // 0x8000_0000 passes and reaches the jump as 0x7fff_fff8, far from the
    // others. -1 passes as -9, whose entry is not a relocated address.
    for value in [0x8000_0000u32, u32::MAX] {
        let out = shifted(
            &|text| {
                let mut code = vec![0xb9];
                code.extend_from_slice(&value.to_le_bytes());
                code.extend_from_slice(&[0x85, 0xd2]);
                text.at(0x1000, &code);
                text.short(0x1007, 0x75, 0x1017);
            },
            &[],
        );
        refused(&out);
        // No table came of it, so nothing of the first phase changes.
        assert_eq!(out.stats.refused, 1);
    }
}

#[test]
fn a_call_or_a_partial_write_after_the_tests_refuses() {
    // call 0x1032 changes ecx.
    let mut text = Text::new();
    text.at(0x1000, &[0x90; 0x10]);
    let out = shifted(&|_| {}, &{
        let mut bytes = vec![0xe8];
        bytes.extend_from_slice(&(0x1032i32 - 0x1021).to_le_bytes());
        bytes
    });
    refused(&out);
    // mov cl, [eax]
    refused(&shifted(&|_| {}, &[0x8a, 0x08]));
    // xchg ecx, edx
    refused(&shifted(&|_| {}, &[0x87, 0xd1]));
    // cmovne ecx, edx
    refused(&shifted(&|_| {}, &[0x0f, 0x45, 0xca]));
    // popad
    refused(&shifted(&|_| {}, &[0x61]));
}

/// Bytes, and the opcode and the target of a short branch after them.
type Piece<'c> = (&'c [u8], Option<(u8, u32)>);

/// `mov ecx, [eax]`, then `code`, then `jmp [ecx*4+T]` with four entries.
fn guarded(code: &[Piece<'_>]) -> Out {
    let mut text = Text::new();
    text.at(0x1000, &[0x8b, 0x08]);
    let mut pc = 0x1002;
    for &(bytes, branch) in code {
        text.at(pc, bytes);
        pc += bytes.len() as u32;
        if let Some((opcode, target)) = branch {
            text.short(pc, opcode, target);
            pc += 2;
        }
    }
    text.table_jump(pc, 0x8d, 0x1048);
    text.at(0x1030, &[0xc3, 0xcc, 0xc3]);
    let cases = bodies(&mut text, 0x1080, 8);
    text.table(0x1040, &cases);
    flow(&image(&text, None))
}

#[test]
fn flags_that_another_instruction_changed_bound_nothing() {
    let low: (&[u8], Option<(u8, u32)>) = (&[0x85, 0xc9], Some((0x7c, 0x1030)));
    // test ecx, ecx / jl X / cmp ecx, 3 / jg Y
    let out = guarded(&[low, (&[0x83, 0xf9, 0x03], Some((0x7f, 0x1032)))]);
    assert_eq!(out.only(), (0, 4, 2));
    // inc edx between the comparison and the branch
    refused(&guarded(&[
        low,
        (&[0x83, 0xf9, 0x03, 0x42], Some((0x7f, 0x1032))),
    ]));
    // neg edx, which a region does not follow
    refused(&guarded(&[
        low,
        (&[0x83, 0xf9, 0x03, 0xf7, 0xda], Some((0x7f, 0x1032))),
    ]));
    // cmp edx, 3 bounds another register
    refused(&guarded(&[
        low,
        (&[0x83, 0xfa, 0x03], Some((0x7f, 0x1032))),
    ]));
    // cmp cx, 3 says nothing of the high half
    refused(&guarded(&[
        low,
        (&[0x66, 0x83, 0xf9, 0x03], Some((0x7f, 0x1032))),
    ]));
    // cmp ecx, 3 / jg alone leaves every negative value
    refused(&guarded(&[(&[0x83, 0xf9, 0x03], Some((0x7f, 0x1032)))]));
    // jp reads a flag that no comparison explains
    refused(&guarded(&[
        low,
        (&[0x83, 0xf9, 0x03], Some((0x7a, 0x1032))),
    ]));
}

#[test]
fn a_write_of_part_of_the_selector_is_not_a_write_of_all_of_it() {
    // and cl, 3
    refused(&guarded(&[(&[0x80, 0xe1, 0x03], None)]));
    // mov cl, 3
    refused(&guarded(&[(&[0xb1, 0x03], None)]));
    // cmp ecx, 4 / dec ecx / ja X. The carry is still the one of `cmp`.
    refused(&guarded(&[(
        &[0x83, 0xf9, 0x04, 0x49],
        Some((0x77, 0x1030)),
    )]));
}

#[test]
fn a_subtraction_tests_the_value_that_it_finds() {
    // mov edx, ecx / sub edx, 3 / ja X
    let whole: Piece<'_> = (&[0x89, 0xca, 0x83, 0xea, 0x03], Some((0x77, 0x1030)));
    assert_eq!(guarded(&[whole]).only(), (0, 4, 1));
    // One of 8 or 16 bits is not followed, though it would do here.
    // movzx ecx, cl / mov edx, ecx / sub dl, 3 / ja X
    let byte = [0x0f, 0xb6, 0xc9, 0x89, 0xca, 0x80, 0xea, 0x03];
    refused(&guarded(&[(&byte, Some((0x77, 0x1030)))]));
    // movzx ecx, cx / mov edx, ecx / sub dx, 3 / ja X
    let word = [0x0f, 0xb7, 0xc9, 0x89, 0xca, 0x66, 0x83, 0xea, 0x03];
    refused(&guarded(&[(&word, Some((0x77, 0x1030)))]));
}

#[test]
fn a_zero_extension_moves_the_values() {
    // mov ecx, [eax] / cmp ecx, top / jge X / cmp ecx, -4 / jl Y / movzx ecx, cl
    let shape = |top: u8, entries: usize| {
        let mut text = Text::new();
        text.at(0x1000, &[0x8b, 0x08, 0x83, 0xf9, top]);
        text.short(0x1005, 0x7d, 0x1030);
        text.at(0x1007, &[0x83, 0xf9, 0xfc]);
        text.short(0x100a, 0x7c, 0x1032);
        text.at(0x100c, &[0x0f, 0xb6, 0xc9]);
        text.table_jump(0x100f, 0x8d, 0x1040 - 4 * 252);
        text.at(0x1030, &[0xc3, 0xcc, 0xc3]);
        let cases = bodies(&mut text, 0x1080, 4);
        text.table(0x1040, &cases[..entries]);
        flow(&image(&text, None))
    };
    let out = shape(0xff, 3);
    assert_eq!(out.only(), (252, 3, 2));
    // With 255 the values end at the greatest one of a byte, which is what
    // the width alone would give.
    refused(&shape(0x00, 4));
}

#[test]
fn a_test_of_another_value_in_the_region_refuses() {
    // test ecx, ecx / jl X / cmp ecx, 3 / jg Y
    let own: [Piece<'_>; 2] = [
        (&[0x85, 0xc9], Some((0x7c, 0x1030))),
        (&[0x83, 0xf9, 0x03], Some((0x7f, 0x1032))),
    ];
    // Nothing, mov edx, [ebx] or mov edx, [esi*4+0x401060], and then
    // cmp edx, 2 / ja X.
    for load in [
        &[][..],
        &[0x8b, 0x13],
        &[0x8b, 0x14, 0xb5, 0x60, 0x10, 0x40, 0x00],
    ] {
        let other: [Piece<'_>; 2] = [(load, None), (&[0x83, 0xfa, 0x02], Some((0x77, 0x1030)))];
        // Below the tests of the selector the two may be one value.
        refused(&guarded(&[&own[..], &other].concat()));
        // Above them the region does not get there.
        let out = guarded(&[&other[..], &own].concat());
        assert_eq!(out.only(), (0, 4, 2), "{load:x?}");
    }
}

#[test]
fn a_hole_in_the_values_refuses() {
    // test ecx, ecx / jl X / cmp ecx, 3 / jg Y / cmp ecx, 2 / je X
    refused(&guarded(&[
        (&[0x85, 0xc9], Some((0x7c, 0x1030))),
        (&[0x83, 0xf9, 0x03], Some((0x7f, 0x1032))),
        (&[0x83, 0xf9, 0x02], Some((0x74, 0x1030))),
    ]));
}

#[test]
fn a_comparison_whose_two_ways_lead_to_the_jump_tests_nothing() {
    let mut text = Text::new();
    // `mov ecx, [eax] / test ecx, ecx / jl X / cmp ecx, 3 / jg J / J: jmp`
    text.at(0x1000, &[0x8b, 0x08, 0x85, 0xc9]);
    text.short(0x1004, 0x7c, 0x1030);
    text.at(0x1006, &[0x83, 0xf9, 0x03]);
    text.short(0x1009, 0x7f, 0x100b);
    text.table_jump(0x100b, 0x8d, 0x1040);
    text.at(0x1030, &[0xc3]);
    let cases = bodies(&mut text, 0x1080, 4);
    text.table(0x1040, &cases);
    refused(&flow(&image(&text, None)));
}

#[test]
fn a_value_that_two_loads_bring_is_not_followed() {
    let mut text = Text::new();
    // `mov ecx, [eax] / cmp ecx, 1 / ja X / mov edx, ecx`
    // `mov ecx, [eax] / cmp ecx, 1 / ja B / jmp J`
    // `B: mov ecx, edx / and ecx, 3 / J: jmp [ecx*4+T]`
    text.at(0x1000, &[0x8b, 0x08, 0x83, 0xf9, 0x01]);
    text.short(0x1005, 0x77, 0x1030);
    text.at(0x1007, &[0x89, 0xca, 0x8b, 0x08, 0x83, 0xf9, 0x01]);
    text.short(0x100e, 0x77, 0x1012);
    text.short(0x1010, 0xeb, 0x1017);
    text.at(0x1012, &[0x89, 0xd1, 0x83, 0xe1, 0x03]);
    text.table_jump(0x1017, 0x8d, 0x1040);
    text.at(0x1030, &[0xc3]);
    let cases = bodies(&mut text, 0x1080, 4);
    text.table(0x1040, &cases);
    // The jump gets 0 or 1. The way by B has the first load, which the second
    // comparison does not test.
    refused(&flow(&image(&text, None)));
}

#[test]
fn a_region_that_does_not_fit_is_refused_and_not_cut() {
    // `cmp ecx, 5 / ja X / jmp N / N: nops / jmp [ecx*4+T]`
    let shape = |nops: usize| {
        let mut text = Text::new();
        text.at(0x1000, &[0x83, 0xf9, 0x05]);
        text.short(0x1003, 0x77, 0x1070);
        text.short(0x1005, 0xeb, 0x1007);
        text.at(0x1007, &vec![0x90; nops]);
        text.table_jump(0x1007 + nops as u32, 0x8d, 0x1080);
        text.at(0x1070, &[0xc3]);
        let cases = bodies(&mut text, 0x10a0, 6);
        text.table(0x1080, &cases);
        image(&text, None)
    };
    // A region has at most 32 instructions, and four are not a `nop`.
    assert_eq!(flow(&shape(28)).only(), (0, 6, 1));
    limited(&shape(29), CfgResource::BoundSearch);
}

#[test]
fn a_look_that_runs_out_of_states_gives_nothing() {
    // `mov ecx, 1 / test edx, edx / jne L / mov ecx, 0`, then at L tests of
    // edx whose two ways meet and `jmp [ecx*4+T]`
    let shape = |tests: u32| {
        let mut text = Text::new();
        text.at(0x1000, &[0xb9, 0x01, 0x00, 0x00, 0x00, 0x85, 0xd2]);
        text.short(0x1007, 0x75, 0x100e);
        text.at(0x1009, &[0xb9, 0x00, 0x00, 0x00, 0x00]);
        let mut pc = 0x100e;
        for test in 0..tests {
            // cmp edx, 5 * n / jg to the next instruction
            text.at(pc, &[0x83, 0xfa, 5 * (1 + test as u8)]);
            text.short(pc + 3, 0x7f, pc + 5);
            pc += 5;
        }
        text.table_jump(pc, 0x8d, 0x1080);
        let cases = bodies(&mut text, 0x10a0, 2);
        text.table(0x1080, &cases);
        image(&text, None)
    };
    // A look keeps at most 128 states, and each test splits the ones of edx.
    assert_eq!(flow(&shape(6)).only(), (0, 2, 0));
    limited(&shape(7), CfgResource::BoundSearch);
}

#[test]
fn a_search_that_runs_out_of_steps_gives_nothing() {
    // `cmp eax, 6 / ja X / jmp N / N: nops / test eax, eax / jne J / mov eax, 0`
    // `L: add eax, 1 / seven nops / J: jmp [eax*4+T]`, and cases 1 to 5 are L.
    let shape = |nops: usize| {
        let mut text = Text::new();
        let above = vec![0x90; nops];
        let split = 0x1007 + nops as u32;
        let site = split + 19;
        let end = pieces(
            &mut text,
            0x1000,
            &[
                (&[0x83, 0xf8, 0x06], Some((0x77, 0x1070))),
                (&[], Some((0xeb, 0x1007))),
                (&above, None),
                (&[0x85, 0xc0], Some((0x75, site))),
                (&[0xb8, 0x00, 0x00, 0x00, 0x00], None),
                (&[0x83, 0xc0, 0x01], None),
                (&[0x90; 7], None),
            ],
        );
        assert_eq!(end, site);
        text.table_jump(site, 0x85, 0x1080 - 4);
        text.at(0x1070, &[0xc3]);
        let mut cases = [split + 9; 6];
        cases[5] = 0x1070;
        text.table(0x1080, &cases);
        image(&text, None)
    };
    // The constants go around the loop first, in every region that ends at a
    // `nop`, and then the free value asks for one more instruction. All the
    // regions of a site have 1,024 steps, which are fewer units here than the
    // site may do.
    assert_eq!(flow(&shape(16)).only(), (1, 6, 1));
    limited(&shape(17), CfgResource::BoundSearch);
}

#[test]
fn a_search_with_too_many_holes_in_its_values_ends_there() {
    // `mov ecx, eax / cmp ecx, 54538 / jb X`
    // `and eax, 65535 / lea edx, [eax-8] / cmp edx, 57342 / ja X`
    // `and eax, 8191 / lea edx, [eax-6] / cmp edx, 6142 / ja X`
    // `and eax, 2047 / lea edx, [eax-4] / cmp edx, 1534 / ja X`
    // `and eax, 511 / lea edx, [eax-2] / cmp edx, 270 / ja X`
    // `cmp ecx, 65544 / ja J / and eax, 15 / and ecx, 15 / cmp ecx, 10`
    // `L: lea eax, [eax+12] / ja X / J: jmp [eax*4+T] / X: ret`
    // The first `turns` cases are L.
    let shape = |turns: u32| {
        let (l, j, x) = (0x105b, 0x1060, 0x1067);
        let above = Some((0x77, x));
        let mut text = Text::new();
        let site = pieces(
            &mut text,
            0x1000,
            &[
                (
                    &[0x89, 0xc1, 0x81, 0xf9, 0x0a, 0xd5, 0x00, 0x00],
                    Some((0x72, x)),
                ),
                (&[0x25, 0xff, 0xff, 0x00, 0x00], None),
                (
                    &[0x8d, 0x50, 0xf8, 0x81, 0xfa, 0xfe, 0xdf, 0x00, 0x00],
                    above,
                ),
                (&[0x25, 0xff, 0x1f, 0x00, 0x00], None),
                (
                    &[0x8d, 0x50, 0xfa, 0x81, 0xfa, 0xfe, 0x17, 0x00, 0x00],
                    above,
                ),
                (&[0x25, 0xff, 0x07, 0x00, 0x00], None),
                (
                    &[0x8d, 0x50, 0xfc, 0x81, 0xfa, 0xfe, 0x05, 0x00, 0x00],
                    above,
                ),
                (&[0x25, 0xff, 0x01, 0x00, 0x00], None),
                (
                    &[0x8d, 0x50, 0xfe, 0x81, 0xfa, 0x0e, 0x01, 0x00, 0x00],
                    above,
                ),
                (&[0x81, 0xf9, 0x08, 0x00, 0x01, 0x00], Some((0x77, j))),
                (&[0x83, 0xe0, 0x0f, 0x83, 0xe1, 0x0f], None),
                (&[0x83, 0xf9, 0x0a, 0x8d, 0x40, 0x0c], above),
            ],
        );
        assert_eq!(site, j);
        text.table_jump(site, 0x85, 0x1100);
        text.at(x, &[0xc3]);
        let cases: Vec<u32> = (0..273)
            .map(|value| if value < turns { l } else { x })
            .collect();
        text.table(0x1100, &cases);
        image(&text, None)
    };
    // The jump to J brings 2 to 272, and does not go on after L. The other way
    // is followed first, with 12, 14, 16, 18, 20 and 22, and twelve more at
    // each turn. Here it ends with 266, the last of 128 runs, and the jump
    // fills the holes.
    assert_eq!(flow(&shape(256)).only(), (2, 271, 1));
    // With one case more it brings 268 too.
    limited(&shape(257), CfgResource::BoundSearch);
}

#[test]
fn a_path_with_one_test_more_than_it_remembers_ends_the_search() {
    // `cmp eax, 5 / ja X`, tests of a field one bit narrower each and
    // `jmp J / J: jmp [eax*4+T]`
    let shape = |tests: u32| {
        let mut text = Text::new();
        text.at(0x1000, &[0x83, 0xf8, 0x05]);
        text.short(0x1003, 0x77, 0x1080);
        let mut pc = 0x1005;
        for field in 1..tests {
            // and eax, 0x7fffffff.. / cmp eax, 0x100000 / ja X
            text.at(pc, &[0x25]);
            text.dword(pc + 1, u32::MAX >> field);
            text.at(pc + 5, &[0x3d, 0x00, 0x00, 0x10, 0x00]);
            text.short(pc + 10, 0x77, 0x1080);
            pc += 12;
        }
        text.short(pc, 0xeb, pc + 2);
        text.table_jump(pc + 2, 0x85, 0x10a0);
        text.at(0x1080, &[0xc3]);
        let cases = bodies(&mut text, 0x10c0, 6);
        text.table(0x10a0, &cases);
        image(&text, None)
    };
    let out = flow(&shape(8));
    assert_eq!((out.limit, out.only()), (None, (0, 6, 1)));
    limited(&shape(9), CfgResource::BoundSearch);
}

#[test]
fn a_table_with_more_entries_than_one_may_have_names_that_limit() {
    // `cmp eax, n / ja X` and the jump right after it or behind a `jmp`
    let shape = |last: u32, apart: bool| {
        let mut text = Text::new();
        text.at(0x1000, &[0x3d]);
        text.dword(0x1001, last);
        text.short(0x1005, 0x77, 0x1030);
        text.short(0x1007, 0xeb, 0x1009);
        text.table_jump(if apart { 0x1009 } else { 0x1007 }, 0x85, 0x1040);
        text.at(0x1030, &[0xc3]);
        image(&text, None)
    };
    // With 4,096 entries the table does not fit the file.
    for (entries, limit) in [(4_096, None), (4_097, Some(CfgResource::TableEntries))] {
        assert_eq!(flow(&shape(entries - 1, true)).limit, limit);
    }
    limited(&shape(4_096, true), CfgResource::TableEntries);
    // No table has entries for these values.
    refused(&flow(&shape(0x7fff_ffff, true)));
    // The flow says it of the chain by itself, and has nothing to extend.
    let out = flow(&shape(4_096, false));
    assert_eq!((out.limit, out.tried()), (None, 0));
}

#[test]
fn a_search_that_runs_out_of_work_says_so() {
    // The search of one jump, and the ones of all the jumps of a flow.
    for sites in [1, 60] {
        limited(&behind_a_table(100, sites, 12), CfgResource::BoundSearch);
    }
}

#[test]
fn a_table_that_alternates_more_ways_than_the_states_names_that_limit() {
    limited(&behind_a_table(256, 1, 0), CfgResource::BoundSearch);
}

#[test]
fn a_jump_with_more_ways_in_than_a_region_has_names_that_limit() {
    let shape = |ways: u32| {
        let mut text = Text::new();
        // `cmp ecx, 1 / ja X / test edx, edx / as many jz J / X: ret / J: jmp [ecx*4+T]`
        let (x, jump) = (0x1007 + 6 * ways, 0x1100);
        text.at(0x1000, &[0x83, 0xf9, 0x01, 0x0f, 0x87]);
        text.dword(0x1005, x + 4 - 0x1009);
        text.at(0x1009, &[0x85, 0xd2]);
        for way in 0..ways {
            let pc = 0x100b + 6 * way;
            text.at(pc, &[0x0f, 0x84]);
            text.dword(pc + 2, jump - pc - 6);
        }
        text.at(x + 4, &[0xc3]);
        text.table_jump(jump, 0x8d, 0x1140);
        let cases = bodies(&mut text, 0x1180, 2);
        text.table(0x1140, &cases);
        image(&text, None)
    };
    refused(&flow(&shape(4)));
    limited(&shape(33), CfgResource::BoundSearch);
}

#[test]
fn a_mask_with_the_entry_past_the_chain_names_that_limit() {
    let shape = |nops: usize| {
        let mut text = Text::new();
        text.at(0x1000, &vec![0x90; nops]);
        let pc = 0x1000 + nops as u32;
        // and eax, 1 / jmp [eax*4+T]
        text.at(pc, &[0x83, 0xe0, 0x01]);
        text.table_jump(pc + 3, 0x85, 0x1040);
        let cases = bodies(&mut text, 0x1080, 2);
        text.table(0x1040, &cases);
        image(&text, None)
    };
    // The mask and the jump are two of the 32.
    assert_eq!(flow(&shape(30)).only(), (0, 2, 0));
    limited(&shape(31), CfgResource::BoundSearch);
}

/// The search over every path ends at a load of the selector for what it is.
/// The chain goes on over an index table, and only its own limit ends it.
#[test]
fn a_chain_with_an_index_table_past_its_limit_names_it() {
    let shape = |nops: usize| {
        let mut text = Text::new();
        // cmp eax, 1 / ja X / nops / movzx eax, byte [eax+I] / jmp [eax*4+T]
        text.at(0x1000, &[0x83, 0xf8, 0x01]);
        text.short(0x1003, 0x77, 0x1050);
        text.at(0x1005, &vec![0x90; nops]);
        let pc = 0x1005 + nops as u32;
        text.at(pc, &[0x0f, 0xb6, 0x80]);
        text.dword(pc + 3, BASE + 0x1060);
        text.table_jump(pc + 7, 0x85, 0x1040);
        text.at(0x1050, &[0xc3]);
        text.at(0x1060, &[0x01, 0x00]);
        let cases = bodies(&mut text, 0x1080, 2);
        text.table(0x1040, &cases);
        image(&text, None)
    };
    // The comparison, its branch, the load and the jump are four of the 32.
    assert_eq!(flow(&shape(28)).only(), (0, 2, 0));
    limited(&shape(29), CfgResource::BoundSearch);
}

/// The same above a mask, where only the chain goes on over an instruction that
/// gives the control to other code.
#[test]
fn a_mask_with_the_entry_past_the_chain_alone_names_its_limit() {
    let shape = |nops: usize| {
        let mut text = Text::new();
        text.at(0x1000, &vec![0x90; nops]);
        let pc = 0x1000 + nops as u32;
        // hlt / and eax, 1 / jmp [eax*4+T]
        text.at(pc, &[0xf4, 0x83, 0xe0, 0x01]);
        text.table_jump(pc + 4, 0x85, 0x1040);
        let cases = bodies(&mut text, 0x1080, 2);
        text.table(0x1040, &cases);
        image(&text, None)
    };
    assert_eq!(flow(&shape(29)).only(), (0, 2, 0));
    limited(&shape(30), CfgResource::BoundSearch);
}

/// The table behind another one is only in the extended flow.
#[test]
fn a_table_above_the_entries_behind_another_one_names_that_limit() {
    let shape = |last: u32| {
        let mut text = Text::new();
        // `cmp ecx, 1 / ja X / jmp N / N: jmp [ecx*4+T]`
        text.at(0x1000, &[0x83, 0xf9, 0x01]);
        text.short(0x1003, 0x77, 0x1030);
        text.short(0x1005, 0xeb, 0x1007);
        text.table_jump(0x1007, 0x8d, 0x1040);
        text.at(0x1030, &[0xc3]);
        text.table(0x1040, &[0x1030, 0x1050]);
        // cmp edx, last / ja X / jmp [edx*4+T]
        text.at(0x1050, &[0x81, 0xfa]);
        text.dword(0x1052, last);
        text.short(0x1056, 0x77, 0x1030);
        text.table_jump(0x1058, 0x95, 0x1080);
        text.table(0x1080, &[0x1030, 0x1030]);
        image(&text, None)
    };
    let out = flow(&shape(1));
    assert_eq!((out.limit, out.tables.len(), out.regional()), (None, 2, 1));
    limited(&shape(4_096), CfgResource::TableEntries);
}

#[test]
fn a_test_that_leaves_too_many_values_sends_the_search_to_the_one_above() {
    let mut text = Text::new();
    // `cmp ecx, 5 / ja X / cmp ecx, 4999 / ja X / jmp J / J: jmp [ecx*4+T]`
    let x = 0x1070;
    pieces(
        &mut text,
        0x1000,
        &[
            (&[0x83, 0xf9, 0x05], Some((0x77, x))),
            (&[0x81, 0xf9, 0x87, 0x13, 0x00, 0x00], Some((0x77, x))),
            (&[], Some((0xeb, 0x1010))),
        ],
    );
    text.table_jump(0x1010, 0x8d, 0x1040);
    text.at(x, &[0xc3]);
    let cases = bodies(&mut text, 0x1080, 6);
    text.table(0x1040, &cases);
    assert_eq!(flow(&image(&text, None)).only(), (0, 6, 1));
}

#[test]
fn a_bound_instruction_between_the_test_and_the_jump_refuses() {
    // `cmp eax, 7 / ja X / then / jmp J / J: jmp [eax*4+T]`. `bound` may take
    // out some of the values that the test leaves, and no branch shows it.
    let shape = |then: &[u8]| {
        let mut text = Text::new();
        let end = pieces(
            &mut text,
            0x1000,
            &[
                (&[0x83, 0xf8, 0x07], Some((0x77, 0x1070))),
                (then, Some((0xeb, 0x1020))),
            ],
        );
        assert!(end <= 0x1020);
        text.table_jump(0x1020, 0x85, 0x1040);
        text.at(0x1070, &[0xc3]);
        let cases = bodies(&mut text, 0x1080, 8);
        text.table(0x1040, &cases);
        flow(&image(&text, None))
    };
    refused(&shape(&[0x62, 0x03]));
    // mov ecx, [ebx]
    assert_eq!(shape(&[0x8b, 0x0b]).only(), (0, 8, 1));
}

#[test]
fn a_way_that_differs_only_by_the_last_comparison_is_followed_too() {
    let mut text = Text::new();
    // `cmp ecx, 20 / ja X / cmp ecx, 10 / N: jb A / jmp [ecx*4+T]`
    // `A: cmp ecx, 5 / jmp N`. The way back to N has the values below 10, which
    // the first one had as well, and `jb` now takes the ones below 5.
    text.at(0x1000, &[0x83, 0xf9, 0x14]);
    text.short(0x1003, 0x77, 0x1038);
    text.at(0x1005, &[0x83, 0xf9, 0x0a]);
    text.short(0x1008, 0x72, 0x1030);
    text.table_jump(0x100a, 0x8d, 0x1040 - 20);
    text.at(0x1030, &[0x83, 0xf9, 0x05]);
    text.short(0x1033, 0xeb, 0x1008);
    text.at(0x1038, &[0xc3]);
    let cases = bodies(&mut text, 0x1080, 16);
    text.table(0x1040, &cases);
    let out = flow(&image(&text, None));
    assert_eq!(out.only(), (5, 16, 1));
    assert_eq!(out.cases, cases);
}

#[test]
fn tests_of_fields_that_cross_are_not_joined() {
    // mov ecx, eax / and eax, 3 / cmp eax, 3 / je X / shr ecx, 1 / and ecx, 3 /
    // cmp ecx, 0 / jne X / jmp [eax*4+T]. Bits 1 and 2 are zero, so only
    // 0 and 1 arrive, and the test of the selector alone leaves 2 as well.
    let mut text = Text::new();
    text.at(0x1000, &[0x89, 0xc1, 0x83, 0xe0, 0x03, 0x83, 0xf8, 0x03]);
    text.short(0x1008, 0x74, 0x1030);
    text.at(0x100a, &[0xd1, 0xe9, 0x83, 0xe1, 0x03, 0x83, 0xf9, 0x00]);
    text.short(0x1012, 0x75, 0x1030);
    text.table_jump(0x1014, 0x85, 0x1040);
    text.at(0x1030, &[0xc3]);
    let cases = bodies(&mut text, 0x1080, 4);
    text.table(0x1040, &cases);
    refused(&flow(&image(&text, None)));
}

#[test]
fn a_table_on_a_copy_of_the_tested_register_is_read_where_the_two_are_one() {
    let mut text = Text::new();
    // `mov edx, ecx / cmp ecx, 5 / ja X / jmp [edx*4+K]`, and four of its cases
    // are `J: jmp [ecx*4+T]`
    text.at(0x1000, &[0x89, 0xca, 0x83, 0xf9, 0x05]);
    text.short(0x1005, 0x77, 0x1070);
    text.table_jump(0x1007, 0x95, 0x1040);
    text.table_jump(0x1010, 0x8d, 0x1060);
    text.at(0x1070, &[0xc3]);
    text.table(0x1040, &[0x1010, 0x1010, 0x1010, 0x1010, 0x1070, 0x1070]);
    let cases = bodies(&mut text, 0x1080, 4);
    text.table(0x1060, &cases);
    let out = flow(&image(&text, None));
    assert!(out.exhaustive);
    let found: Vec<_> = out.tables.iter().map(|t| (t.site_rva, t.entries)).collect();
    assert_eq!(found, [(0x1007, 6), (0x1010, 4)]);
}

#[test]
fn a_loop_around_the_selector_is_not_followed_without_end() {
    let mut text = Text::new();
    // `mov ecx, [eax]`
    // `L: test ecx, ecx / jl X / cmp ecx, 3 / jg Y / jmp [ecx*4+T]`
    // `case 0: dec ecx / jmp L`
    text.at(0x1000, &[0x8b, 0x08, 0x85, 0xc9]);
    text.short(0x1004, 0x7c, 0x1030);
    text.at(0x1006, &[0x83, 0xf9, 0x03]);
    text.short(0x1009, 0x7f, 0x1032);
    text.table_jump(0x100b, 0x8d, 0x1040);
    text.at(0x1030, &[0xc3, 0xcc, 0xc3]);
    text.at(0x1060, &[0x49]);
    text.short(0x1061, 0xeb, 0x1002);
    let mut cases = bodies(&mut text, 0x1090, 4);
    cases[0] = 0x1060;
    text.table(0x1040, &cases);
    let out = flow(&image(&text, None));
    assert_eq!(out.only(), (0, 4, 2));
    assert!(out.exhaustive);
}

#[test]
fn a_start_that_the_flow_comes_back_to_enters_with_any_value() {
    // `F: guard / je B / jmp J`, `B: mov eax, 3 / jmp F`, `J: jmp [eax*4+T]`
    let shape = |guard: &[Piece<'_>]| {
        let mut text = Text::new();
        let back = pieces(&mut text, 0x1000, guard);
        text.short(back, 0x74, back + 4);
        text.short(back + 2, 0xeb, 0x1020);
        text.at(back + 4, &[0xb8, 0x03, 0x00, 0x00, 0x00]);
        text.short(back + 9, 0xeb, 0x1000);
        text.table_jump(0x1020, 0x85, 0x1040);
        text.at(0x1070, &[0xc3]);
        let cases = bodies(&mut text, 0x1080, 8);
        text.table(0x1040, &cases);
        flow(&image(&text, None))
    };
    // and eax, 7. The jump back brings 3, and the callers anything.
    refused(&shape(&[(&[0x83, 0xe0, 0x07], None)]));
    // cmp eax, 7 / ja X / test eax, eax ends both.
    let ja = Some((0x77, 0x1070));
    let out = shape(&[(&[0x83, 0xf8, 0x07], ja), (&[0x85, 0xc0], None)]);
    assert_eq!(out.only(), (1, 7, 2));
}

#[test]
fn a_case_that_enters_the_proof_with_a_wider_value_refuses() {
    let mut text = Text::new();
    // The same guard, and case 0 is `mov ecx, 9 / jmp J` with J the jump.
    // Every table that the first bound gives is false.
    text.at(0x1000, &[0x8b, 0x08, 0x85, 0xc9]);
    text.short(0x1004, 0x7c, 0x1030);
    text.at(0x1006, &[0x83, 0xf9, 0x03]);
    text.short(0x1009, 0x7f, 0x1032);
    text.table_jump(0x100b, 0x8d, 0x1040);
    text.at(0x1030, &[0xc3, 0xcc, 0xc3]);
    text.at(0x1080, &[0xb9, 0x09, 0x00, 0x00, 0x00]);
    text.short(0x1085, 0xeb, 0x100b);
    let mut cases = bodies(&mut text, 0x1090, 4);
    cases[0] = 0x1080;
    text.table(0x1040, &cases);
    let out = flow(&image(&text, None));
    refused(&out);
    assert_eq!(out.stats.refused, 1);
    // Without the jump back the same code is accepted.
    text.short(0x1085, 0xeb, 0x1030);
    assert_eq!(flow(&image(&text, None)).only(), (0, 4, 2));
}

#[test]
fn a_mask_that_a_path_reaches_without_a_test_ends_no_table() {
    let mut text = Text::new();
    // `test edx, edx / je M / mov ecx, [eax] / cmp ecx, 1 / ja X`
    // `M: and ecx, 3 / jmp [ecx*4+T]`
    text.at(0x1000, &[0x85, 0xd2]);
    text.short(0x1002, 0x74, 0x100b);
    text.at(0x1004, &[0x8b, 0x08, 0x83, 0xf9, 0x01]);
    text.short(0x1009, 0x77, 0x1030);
    text.at(0x100b, &[0x83, 0xe1, 0x03]);
    text.table_jump(0x100e, 0x8d, 0x1040);
    text.at(0x1030, &[0xc3]);
    let cases = bodies(&mut text, 0x1080, 4);
    text.table(0x1040, &cases);
    // The path that skips the comparison carries any value of ecx, and only
    // the mask stops it at 3.
    refused(&flow(&image(&text, None)));
}

#[test]
fn a_load_narrower_than_the_register_is_not_a_bound() {
    let mut text = Text::new();
    // movzx ecx, byte [eax] / jmp [ecx*4+T]
    text.at(0x1000, &[0x0f, 0xb6, 0x08]);
    text.table_jump(0x1003, 0x8d, 0x1040);
    let cases = bodies(&mut text, 0x1080, 4);
    text.table(0x1040, &cases);
    refused(&flow(&image(&text, None)));
}

#[test]
fn a_whole_byte_of_an_argument_is_not_a_bound() {
    let mut text = Text::new();
    // movzx ecx, cl / jmp [ecx*4+T], and the 256 entries are there.
    text.at(0x1000, &[0x0f, 0xb6, 0xc9]);
    text.table_jump(0x1003, 0x8d, 0x1400);
    text.at(0x1080, &[0xc3]);
    text.table(0x1400, &[0x1080; 256]);
    refused(&flow(&image(&text, None)));
    // shr ecx, 28 leaves 16 values, which says as little of the table.
    text.at(0x1000, &[0xc1, 0xe9, 0x1c]);
    refused(&flow(&image(&text, None)));
}

#[test]
fn a_negative_bound_of_one_byte_is_signed() {
    // cmp ecx, -3 / jl X / cmp ecx, 0 / jg Y. T - 12 is the first entry.
    let mut text = Text::new();
    text.at(0x1000, &[0x8b, 0x08, 0x83, 0xf9, 0xfd]);
    text.short(0x1005, 0x7c, 0x1030);
    text.at(0x1007, &[0x83, 0xf9, 0x00]);
    text.short(0x100a, 0x7f, 0x1032);
    text.table_jump(0x100c, 0x8d, 0x104c);
    text.at(0x1030, &[0xc3, 0xcc, 0xc3]);
    let cases = bodies(&mut text, 0x1080, 4);
    text.table(0x1040, &cases);
    let out = flow(&image(&text, None));
    assert_eq!(out.only(), (-3, 4, 2));
    assert_eq!(out.cases, cases);
}

#[test]
fn a_path_that_is_impossible_gives_no_entry() {
    // and ecx, 3 / cmp ecx, 0 / jcc X / cmp ecx, 3 / jcc X / and ecx, 3
    let shape = |opcode| {
        guarded(&[
            (
                &[0x83, 0xe1, 0x03, 0x83, 0xf9, 0x00],
                Some((opcode, 0x1030)),
            ),
            (&[0x83, 0xf9, 0x03], Some((opcode, 0x1030))),
            (&[0x83, 0xe1, 0x03], None),
        ])
    };
    // The last mask lets a 7 through as a 3, so the region goes up to the
    // first one. je leaves 1 and 2 there, and jne leaves no value.
    assert_eq!(shape(0x74).only(), (1, 2, 1));
    refused(&shape(0x75));
}

#[test]
fn a_call_into_the_chain_enters_with_any_value() {
    let shape = |target: u32| {
        shifted(
            &|text| {
                // test edx, edx / je 0x1010 / call target / ret
                text.at(0x1000, &[0x85, 0xd2]);
                text.short(0x1002, 0x74, 0x1010);
                let mut call = vec![0xe8];
                call.extend_from_slice(&(target as i32 - 0x1009).to_le_bytes());
                call.push(0xc3);
                text.at(0x1004, &call);
            },
            &[],
        )
    };
    // At the subtraction the value has not passed the first test.
    refused(&shape(0x1017));
    // At the load nothing is known yet.
    assert_eq!(shape(0x1010).only(), (-8, 9, 2));
}

#[test]
fn a_table_edge_into_the_proof_joins_the_region() {
    // cmp eax, 1 / ja X / jmp [eax*4+T1], and case 0 is the guarded jump.
    // Case 1 is `ret`, or the second comparison of the guard.
    let shape = |second: u32| {
        let mut text = Text::new();
        text.at(0x1000, &[0x83, 0xf8, 0x01]);
        text.short(0x1003, 0x77, 0x1030);
        text.table_jump(0x1005, 0x85, 0x1010);
        text.table(0x1010, &[0x1040, second]);
        text.at(0x1030, &[0xc3, 0xcc, 0xc3]);
        // mov ecx, [eax] / test ecx, ecx / jl X / cmp ecx, 3 / jg Y / jmp [ecx*4+T2]
        text.at(0x1040, &[0x8b, 0x08, 0x85, 0xc9]);
        text.short(0x1044, 0x7c, 0x1030);
        text.at(0x1046, &[0x83, 0xf9, 0x03]);
        text.short(0x1049, 0x7f, 0x1032);
        text.table_jump(0x104b, 0x8d, 0x1060);
        let cases = bodies(&mut text, 0x1080, 4);
        text.table(0x1060, &cases);
        flow(&image(&text, None))
    };
    let out = shape(0x1032);
    assert_eq!(out.tables.len(), 2, "{out:?}");
    assert!(out.exhaustive);
    // The edge of the table enters below the test of the low side.
    let out = shape(0x1046);
    assert_eq!(out.tables.len(), 1, "{out:?}");
    assert_eq!(out.regional(), 0);
    assert!(!out.exhaustive);
}

#[test]
fn a_region_reads_the_edges_of_another_table_with_its_own_values() {
    let mut text = Text::new();
    // The shifted range, whose nine entries lead to
    // cmp ecx, -4 / jl X / jmp [ecx*4+T2].
    text.at(0x1000, &[0x8b, 0x08, 0x83, 0xf9, 0x20]);
    text.short(0x1005, 0x77, 0x1030);
    text.at(0x1007, &[0x83, 0xe9, 0x08]);
    text.short(0x100a, 0x7f, 0x1032);
    text.table_jump(0x100c, 0x8d, 0x1060);
    text.table(0x1040, &[0x1080; 9]);
    text.at(0x1030, &[0xc3, 0xcc, 0xc3]);
    text.at(0x1080, &[0x83, 0xf9, 0xfc]);
    text.short(0x1083, 0x7c, 0x10a0);
    text.table_jump(0x1085, 0x8d, 0x10c0);
    text.at(0x10a0, &[0xc3]);
    let cases = bodies(&mut text, 0x10d0, 5);
    text.table(0x10b0, &cases);
    let out = flow(&image(&text, None));
    let bounds: Vec<(i32, u32)> = out
        .tables
        .iter()
        .map(|table| (out.bound(table).unwrap().low, table.bound))
        .collect();
    assert_eq!(bounds, [(-8, 9), (-4, 5)], "{out:?}");
    assert!(out.exhaustive);
}

/// `mov ecx, [eax] / test ecx, ecx / jl X / cmp ecx, last / jg X /
/// jmp [ecx*4+table]` at `rva`, 18 bytes, with X at 0x1030.
fn both_signs(text: &mut Text, rva: u32, last: u8, table: u32) {
    text.at(rva, &[0x8b, 0x08, 0x85, 0xc9]);
    text.short(rva + 4, 0x7c, 0x1030);
    text.at(rva + 6, &[0x83, 0xf9, last]);
    text.short(rva + 9, 0x7f, 0x1030);
    text.table_jump(rva + 11, 0x8d, table);
}

#[test]
fn a_new_table_over_one_of_the_first_phase_refuses_everything_new() {
    let mut text = Text::new();
    // mov eax, [ebx] / cmp eax, 2 / ja 0x1010 / jmp [eax*4+U], and the other
    // table would take the first two entries of U for its last two.
    text.at(0x1000, &[0x8b, 0x03, 0x83, 0xf8, 0x02]);
    text.short(0x1005, 0x77, 0x1010);
    text.table_jump(0x1007, 0x85, 0x1048);
    both_signs(&mut text, 0x1010, 3, 0x1040);
    text.at(0x1030, &[0xc3]);
    let cases = bodies(&mut text, 0x1080, 5);
    text.table(0x1040, &cases);
    let out = flow(&image(&text, None));
    assert_eq!(out.only().1, 3, "{out:?}");
    assert_eq!(out.regional(), 0);
    // The two tables reject each other in the first round of the phase.
    assert_eq!(out.stats.refused, 1);
}

#[test]
fn a_table_of_the_first_phase_does_not_change_even_its_evidence() {
    // `test edx, edx / je R / cmp eax, 3 / M: ja X / J: jmp [eax*4+U]`
    // R is a region, whose case 0 is mov eax, 2 / jmp to `into`.
    let shape = |into: u32| {
        let mut text = Text::new();
        text.at(0x1000, &[0x85, 0xd2]);
        text.short(0x1002, 0x74, 0x1010);
        text.at(0x1004, &[0x83, 0xf8, 0x03]);
        text.short(0x1007, 0x77, 0x1030);
        text.table_jump(0x1009, 0x85, 0x1050);
        both_signs(&mut text, 0x1010, 1, 0x1040);
        text.at(0x1030, &[0xc3]);
        text.at(0x1070, &[0xb8, 0x02, 0x00, 0x00, 0x00]);
        text.short(0x1075, 0xeb, into);
        text.table(0x1040, &[0x1070, 0x1030]);
        let cases = bodies(&mut text, 0x1080, 4);
        text.table(0x1050, &cases);
        flow(&image(&text, None))
    };
    // A region gives the same four entries to the first table, which has
    // then another proof.
    let out = shape(0x1009);
    assert_eq!(out.only().1, 4, "{out:?}");
    assert_eq!(out.regional(), 0);
    assert_eq!(out.stats.refused, 1);
    // Above the comparison, and out of the chain, both stand as they were.
    for into in [0x1004, 0x1030] {
        let whole = shape(into);
        assert_eq!((whole.tables.len(), whole.regional()), (2, 1), "{whole:?}");
        assert_eq!(whole.tables[0], out.tables[0]);
    }
}

#[test]
fn a_case_that_enters_a_mask_of_the_first_phase_keeps_its_table() {
    let mut text = Text::new();
    // `nop / M: and eax, 3 / jmp [eax*4+U]`, whose case 0 is a region. The case
    // 0 of that one is mov eax, 2 / jmp M.
    text.at(0x1000, &[0x90, 0x83, 0xe0, 0x03]);
    text.table_jump(0x1004, 0x85, 0x1050);
    both_signs(&mut text, 0x1010, 1, 0x1040);
    text.at(0x1030, &[0xc3]);
    text.at(0x1070, &[0xb8, 0x02, 0x00, 0x00, 0x00]);
    text.short(0x1075, 0xeb, 0x1001);
    text.table(0x1040, &[0x1070, 0x1030]);
    let mut cases = bodies(&mut text, 0x1080, 4);
    cases[0] = 0x1010;
    text.table(0x1050, &cases);
    let out = flow(&image(&text, None));
    // Every value that the mask admits still reaches it from the entry.
    assert_eq!((out.tables.len(), out.regional()), (2, 1), "{out:?}");
    assert_eq!((out.tables[0].bound, out.tables[0].chain_rva), (4, 0x1001));
}

#[test]
fn a_state_that_loses_a_table_ends_the_second_phase() {
    let mut text = Text::new();
    // Two regions. A case of the second one enters the first with 9.
    text.at(0x1000, &[0x85, 0xd2]);
    text.short(0x1002, 0x74, 0x1050);
    both_signs(&mut text, 0x1004, 3, 0x1040);
    text.at(0x1030, &[0xc3]);
    both_signs(&mut text, 0x1050, 1, 0x1068);
    // The jumps of the second region to X do not fit in `both_signs`.
    text.short(0x1054, 0x7c, 0x1030);
    text.short(0x1059, 0x7f, 0x1030);
    text.at(0x1070, &[0xb9, 0x09, 0x00, 0x00, 0x00]);
    text.short(0x1075, 0xeb, 0x100f);
    text.table(0x1068, &[0x1070, 0x1030]);
    let cases = bodies(&mut text, 0x1080, 4);
    text.table(0x1040, &cases);
    let out = flow(&image(&text, None));
    refused(&out);
    assert_eq!(out.stats.refused, 1);
    text.short(0x1075, 0xeb, 0x1030);
    assert_eq!(flow(&image(&text, None)).tables.len(), 2);
}

#[test]
fn a_table_that_another_one_crosses_is_followed_in_no_round() {
    // jmp [ecx*4+T] at two sites, for -8 to 0 and for 0 and 1, and one of
    // jmp [ecx*4+T-4] for 0 and 1. A fourth table has nothing over it.
    let mut text = Text::new();
    text.short(0x1000, 0x74, 0x1048);
    text.short(0x1002, 0x78, 0x1060);
    text.short(0x1004, 0x7a, 0x1078);
    both_signs(&mut text, 0x1006, 1, 0x10d0);
    text.at(0x1030, &[0xc3]);
    // mov ecx, [eax] / cmp ecx, 0x20 / ja X / sub ecx, 8 / jg X
    text.at(0x1048, &[0x8b, 0x08, 0x83, 0xf9, 0x20]);
    text.short(0x104d, 0x77, 0x1030);
    text.at(0x104f, &[0x83, 0xe9, 0x08]);
    text.short(0x1052, 0x7f, 0x1030);
    text.table_jump(0x1054, 0x8d, 0x10c0);
    both_signs(&mut text, 0x1060, 1, 0x10bc);
    both_signs(&mut text, 0x1078, 1, 0x10c0);
    let cases = bodies(&mut text, 0x1100, 2);
    text.table(0x10a0, &[0x1030; 9]);
    // Only the second site at T has this entry.
    text.table(0x10c4, &[cases[0]]);
    text.table(0x10d0, &[cases[1], 0x1030]);
    let out = flow(&image(&text, None));
    refused(&out);
    assert_eq!(out.stats.refused, 1);
    assert!(out.followed.contains(&cases[1]), "{out:?}");
    assert!(!out.followed.contains(&cases[0]), "{out:?}");
}

#[test]
fn a_refused_flow_has_what_a_table_led_to_before_it_was_lost() {
    // The case 0 of a region has a table over the one that leads to it, so the
    // next round rejects both. Without them it would find the first one again,
    // so what a flow of all the rounds has depends on where they began.
    for tables_above in [0, 1] {
        let mut text = Text::new();
        text.short(0x1000, 0xeb, 0x1010);
        if tables_above == 1 {
            // cmp edx, 1 / ja X / jmp [edx*4+U]
            text.at(0x1000, &[0x83, 0xfa, 0x01]);
            text.short(0x1003, 0x77, 0x1030);
            text.table_jump(0x1005, 0x95, 0x1050);
            text.table(0x1050, &[0x1010, 0x1030]);
        }
        both_signs(&mut text, 0x1010, 1, 0x1040);
        text.at(0x1030, &[0xc3]);
        text.table(0x1040, &[0x1080, 0x1030, 0x1030]);
        // mov eax, [ebx] / cmp eax, 1 / ja Y / jmp [eax*4+T+4]
        text.at(0x1080, &[0x8b, 0x03, 0x83, 0xf8, 0x01]);
        text.short(0x1085, 0x77, 0x10a0);
        text.table_jump(0x1087, 0x85, 0x1044);
        text.at(0x10a0, &[0xc3]);
        let out = flow(&image(&text, None));
        assert_eq!((out.tables.len(), out.regional()), (tables_above, 0));
        assert_eq!(out.stats.refused, 1);
        assert!(!out.blocks.contains(&0x1080), "{out:?}");
        assert!(out.followed.contains(&0x1080), "{tables_above} {out:?}");
    }
}

/// A region that goes to `case`, where a frame opens, and to a table that a
/// chain bounds, so the round that finds the frame finds the `targets` of the
/// table too.
fn frame_beside_a_table(code: &mut exception_images::Code, case: u32, targets: [u32; 2]) {
    // mov ecx, [eax] / test ecx, ecx / jl X / cmp ecx, 1 / jg X /
    // jmp [ecx*4+T]
    code.at(0x1000, &[0x8b, 0x08, 0x85, 0xc9]);
    code.short(0x1004, 0x7c, 0x1030);
    code.at(0x1006, &[0x83, 0xf9, 0x01]);
    code.short(0x1009, 0x7f, 0x1030);
    code.at(0x100b, &[0xff, 0x24, 0x8d]);
    code.dword(0x100e, BASE + 0x1038);
    code.at(0x1030, &[0xc3]);
    code.dword(0x1038, BASE + case);
    code.dword(0x103c, BASE + 0x1090);
    // mov edx, [ebx] / cmp edx, 1 / ja X / jmp [edx*4+U]
    code.at(0x1090, &[0x8b, 0x13, 0x83, 0xfa, 0x01]);
    code.at(0x1095, &[0x0f, 0x87]);
    code.dword(0x1097, 0x1030u32.wrapping_sub(0x109b));
    code.at(0x109b, &[0xff, 0x24, 0x95]);
    code.dword(0x109e, BASE + 0x10b0);
    code.dword(0x10b0, BASE + targets[0]);
    code.dword(0x10b4, BASE + targets[1]);
}

#[test]
fn a_refused_flow_has_what_a_frame_led_to_before_it_was_lost() {
    use exception_images::{Code, Mode, Rtl, except};
    let mut code = Code::new(Mode::Signature);
    // The opening is past the first byte of a mov eax, imm32 that covers it.
    // The table goes to that mov and to what follows the opening.
    let nop = |code: &mut Code, pc| code.at(pc, &[0x90]);
    let layout = except(&mut code, 0x1100, Rtl::HandleAnyException, nop, nop);
    code.at(layout.cont, &[0xc3]);
    code.at(0x1080, &[0x31, 0xc0]);
    code.jmp(0x1082, layout.open);
    code.at(layout.open - 1, &[0xb8]);
    frame_beside_a_table(&mut code, 0x1080, [layout.open - 1, layout.open + 12]);
    let out = flow(&exception_images::image(&code, None));
    refused(&out);
    assert_eq!(out.stats.refused, 1);
    assert!(out.followed.contains(&layout.body), "{layout:?} {out:?}");
}

#[test]
fn a_refused_flow_has_what_a_frame_led_to_before_it_changed() {
    use exception_images::{Code, Mode, Terminal, finally};
    let mut code = Code::new(Mode::Signature);
    let nop = |code: &mut Code, pc| code.at(pc, &[0x90]);
    let layout = finally(&mut code, 0x1100, Terminal::Ret, nop);
    code.at(layout.cont, &[0xc3]);
    // The table goes to another closing that enters the finally body, with
    // another continuation, so the one of the frame is not known any more.
    let push = code.close(0x1160);
    code.push(push, 0x1180);
    code.jmp(push + 5, layout.body);
    code.at(0x1180, &[0xc3]);
    frame_beside_a_table(&mut code, 0x1100, [0x1160, 0x1030]);
    let out = flow(&exception_images::image(&code, None));
    refused(&out);
    assert_eq!(out.stats.refused, 1);
    assert!(out.followed.contains(&layout.cont), "{layout:?} {out:?}");
}

#[test]
fn a_table_that_would_shrink_ends_the_second_phase() {
    // `mov ecx, [eax] / cmp ecx, 3 / ja X / cmp ecx, 7 / ja X / jmp J`,
    // with `and ecx, 7` above `J: jmp [ecx*4+T]`.
    let shape = |last: u32| {
        let mut text = Text::new();
        text.at(0x1000, &[0x8b, 0x08, 0x83, 0xf9, 0x03]);
        text.short(0x1005, 0x77, 0x1030);
        text.at(0x1007, &[0x83, 0xf9, 0x07]);
        text.short(0x100a, 0x77, 0x1030);
        text.short(0x100c, 0xeb, 0x1020);
        text.at(0x101d, &[0x83, 0xe1, 0x07]);
        text.table_jump(0x1020, 0x8d, 0x1040);
        text.at(0x1030, &[0xc3]);
        let mut cases = bodies(&mut text, 0x1080, 8);
        cases[7] = last;
        text.table(0x1040, &cases);
        flow(&image(&text, None))
    };
    // Case 7 comes back through the mask, so the test of 7 is no end of the
    // table any more and the one of 3 is. Without case 7 it is one again.
    let out = shape(0x101d);
    refused(&out);
    assert_eq!(out.stats.refused, 1);
    let kept = shape(0x1030);
    assert_eq!(kept.only(), (0, 8, 1));
    // It ends in the round that sees that, which is the one that confirms
    // the other flow, and not after all the rounds.
    assert!(out.stats.work < 2 * kept.stats.work);
}

#[test]
fn a_table_that_would_lose_its_first_entry_ends_the_second_phase() {
    // `mov ecx, [eax] / test ecx, ecx / jl X / cmp ecx, -1 / jl X /`
    // `cmp ecx, 3 / jg X / jmp J`, with `and ecx, 7` above `J: jmp [ecx*4+T]`.
    let shape = |first: u32| {
        let mut text = Text::new();
        text.at(0x1000, &[0x8b, 0x08, 0x85, 0xc9]);
        text.short(0x1004, 0x7c, 0x1030);
        text.at(0x1006, &[0x83, 0xf9, 0xff]);
        text.short(0x1009, 0x7c, 0x1030);
        text.at(0x100b, &[0x83, 0xf9, 0x03]);
        text.short(0x100e, 0x7f, 0x1030);
        text.short(0x1010, 0xeb, 0x1020);
        text.at(0x101d, &[0x83, 0xe1, 0x07]);
        text.table_jump(0x1020, 0x8d, 0x1044);
        text.at(0x1030, &[0xc3]);
        let mut cases = bodies(&mut text, 0x1080, 5);
        cases[0] = first;
        text.table(0x1040, &cases);
        flow(&image(&text, None))
    };
    // The case of -1 comes back through the mask with 7, its greatest value,
    // so the test above counts, and it leaves 0 to 3.
    let out = shape(0x101d);
    refused(&out);
    assert_eq!(out.stats.refused, 1);
    let kept = shape(0x1030);
    assert_eq!(kept.only(), (-1, 5, 1));
    assert!(out.stats.work < 2 * kept.stats.work);
}

#[test]
fn a_chain_of_tables_longer_than_the_rounds_refuses() {
    // Each stage is a guarded jump whose case 0 is the next one, so a round
    // finds one table.
    let chain = |stages: u32| {
        let mut text = Text::new();
        for stage in 0..stages {
            let at = 0x1000 + 0x20 * stage;
            let out = at + 0x18;
            text.at(at, &[0x8b, 0x08, 0x85, 0xc9]);
            text.short(at + 4, 0x7c, out);
            text.at(at + 6, &[0x83, 0xf9, 0x01]);
            text.short(at + 9, 0x7f, out);
            text.table_jump(at + 11, 0x8d, 0x1800 + 8 * stage);
            text.at(out, &[0xc3]);
            let next = if stage + 1 < stages { at + 0x20 } else { out };
            text.table(0x1800 + 8 * stage, &[next, out]);
        }
        image(&text, None)
    };
    // The first phase takes two rounds of the sixteen, and the last one
    // finds the same tables again.
    for stages in 1..=13 {
        let out = flow(&chain(stages));
        assert_eq!(out.tables.len(), stages as usize);
        assert!(out.exhaustive);
    }
    for stages in [14, 15, 20] {
        let data = chain(stages);
        assert_eq!(flow(&data).stats.refused, 1);
        limited(&data, CfgResource::RecoveryRounds);
    }
}

#[test]
fn a_table_over_its_own_proof_refuses_everything_new() {
    // mov ecx, [eax] / test ecx, ecx / jne R / mov ebx, 0x401030 /
    // jmp [ecx*4+table]. At 0x401007 the only entry is the immediate of the
    // move, and the table that R bounds is of another jump.
    let shape = |table: u32| {
        let mut text = Text::new();
        text.at(0x1000, &[0x8b, 0x08, 0x85, 0xc9]);
        text.short(0x1004, 0x75, 0x1012);
        text.at(0x1006, &[0xbb]);
        text.dword(0x1007, BASE + 0x1030);
        text.table_jump(0x100b, 0x8d, table);
        both_signs(&mut text, 0x1012, 1, 0x1040);
        text.at(0x1030, &[0xc3]);
        let cases = bodies(&mut text, 0x1080, 2);
        text.table(0x1040, &cases);
        text.table(0x1050, &[0x1030]);
        flow(&image(&text, None))
    };
    assert_eq!(shape(0x1050).tables.len(), 2);
    let out = shape(0x1007);
    refused(&out);
    assert_eq!(out.stats.refused, 1);
}

#[test]
fn a_trap_in_a_case_refuses() {
    let shape = |body: &[u8]| {
        let mut text = Text::new();
        both_signs(&mut text, 0x1000, 1, 0x1040);
        text.at(0x1030, &[0xc3]);
        text.at(0x1080, body);
        text.table(0x1040, &[0x1080, 0x1030]);
        flow(&image(&text, None))
    };
    // int3 / ret and into / ret, whose handler may come back anywhere.
    for trap in [0xcc, 0xce] {
        let out = shape(&[trap, 0xc3]);
        refused(&out);
        assert_eq!(out.stats.refused, 1);
    }
    assert_eq!(shape(&[0x90, 0xc3]).only().1, 2);
}

#[test]
fn a_case_that_displaces_an_instruction_of_the_first_phase_refuses() {
    // The case begins one byte below X, and its `cmp eax, imm32` covers X.
    let mut text = Text::new();
    both_signs(&mut text, 0x1000, 1, 0x1040);
    text.at(0x102c, &[0x3d, 0xc3, 0xcc, 0xcc, 0xcc, 0xc3]);
    text.at(0x1080, &[0xc3]);
    text.table(0x1040, &[0x102c, 0x1080]);
    let out = flow(&image(&text, None));
    refused(&out);
    assert_eq!(out.stats.refused, 1);
    // The case begins inside the instruction at X, which stays.
    let mut text = Text::new();
    both_signs(&mut text, 0x1000, 1, 0x1040);
    text.at(0x1030, &[0xb8, 0xc3, 0xc3, 0xc3, 0xc3, 0xc3]);
    text.at(0x1080, &[0xc3]);
    text.table(0x1040, &[0x1031, 0x1080]);
    refused(&flow(&image(&text, None)));
}

#[test]
fn a_case_whose_instruction_runs_into_the_table_refuses() {
    // The case begins one byte below the table, and its `mov eax, imm32`
    // reads the first entry. The data wins, so the target is not kept.
    let mut text = Text::new();
    both_signs(&mut text, 0x1000, 1, 0x1040);
    text.at(0x1030, &[0xc3]);
    text.at(0x103f, &[0xb8]);
    text.at(0x1080, &[0xc3]);
    text.table(0x1040, &[0x103f, 0x1080]);
    let out = flow(&image(&text, None));
    refused(&out);
    assert_eq!(out.stats.refused, 1);
}

#[test]
fn an_exit_to_another_function_is_in_the_list() {
    let mut pe = locate_images::Pe::new();
    pe.export("@Unit@F1$qqrv", 0x1000)
        .export("@Unit@F2$qqrv", 0x1100);
    // mov ecx, [eax] / cmp ecx, 0x20 / ja F2 / sub ecx, 8 / jg X / jmp [ecx*4+T]
    pe.code(0x1000, &[0x8b, 0x08, 0x83, 0xf9, 0x20, 0x0f, 0x87]);
    pe.code(0x1007, &(0x1100i32 - 0x100b).to_le_bytes());
    pe.code(0x100b, &[0x83, 0xe9, 0x08, 0x7f, 0x1e, 0xff, 0x24, 0x8d]);
    pe.pointer(0x1013, 0x1060);
    pe.code(0x102e, &[0xc3]).code(0x1100, &[0xc3]);
    for entry in 0..9 {
        pe.pointer(0x1040 + 4 * entry, 0x102e);
    }
    let out = flow(&pe.build());
    // F2 is no instruction of this flow, and it is still where the values
    // above go.
    assert_eq!(out.only(), (-8, 9, 2), "{out:?}");
    assert_eq!(out.unfollowed, Some(Unfollowed::OtherFunction));
}

/// `sub ecx, 8 / jg Y / jmp [ecx*4+T]` at `rva`, with nine entries at `T - 32`.
/// Everything leads to `out`.
fn lower_half(code: &mut exception_images::Code, rva: u32, out: u32) -> u32 {
    code.at(rva, &[0x83, 0xe9, 0x08]);
    code.short(rva + 3, 0x7f, out);
    let mut jump = vec![0xff, 0x24, 0x8d];
    jump.extend_from_slice(&(BASE + 0x1820).to_le_bytes());
    let end = code.at(rva + 5, &jump);
    for entry in 0..9 {
        code.dword(0x1800 + 4 * entry, BASE + out);
    }
    end
}

/// `mov ecx, [eax] / cmp ecx, 0x20 / jbe target`, the other half.
fn upper_half(code: &mut exception_images::Code, rva: u32, target: u32) -> u32 {
    code.at(rva, &[0x8b, 0x08, 0x83, 0xf9, 0x20]);
    code.short(rva + 5, 0x76, target)
}

#[test]
fn a_handler_in_the_proof_enters_with_any_value() {
    use exception_images::{Code, Mode, Rtl, except};
    // The protected body tests one side and jumps to the lower half, which
    // is the body of the handler or a copy of it outside the frame.
    let shape = |inside: bool| {
        let mut code = Code::new(Mode::Signature);
        let layout = except(
            &mut code,
            TEXT_RVA,
            Rtl::HandleAnyException,
            |code, pc| upper_half(code, pc, if inside { 0x1027 } else { 0x1060 }),
            |code, pc| {
                if inside {
                    lower_half(code, pc, pc + 12)
                } else {
                    pc
                }
            },
        );
        assert_eq!(layout.body, 0x1027);
        code.at(layout.cont, &[0xc3]);
        if !inside {
            lower_half(&mut code, 0x1060, layout.cont);
        }
        flow(&exception_images::image(&code, None))
    };
    let out = shape(false);
    assert_eq!(out.only(), (-8, 9, 2), "{out:?}");
    refused(&shape(true));
}

#[test]
fn a_continuation_in_the_proof_enters_with_any_value() {
    use exception_images::{Code, Mode, Terminal, finally};
    // The protected body jumps to the lower half, which is where the
    // finally body returns to, or code after it.
    let shape = |inside: bool| {
        let mut code = Code::new(Mode::Signature);
        let layout = finally(&mut code, TEXT_RVA, Terminal::Ret, |code, pc| {
            upper_half(code, pc, if inside { 0x102b } else { 0x1060 })
        });
        assert_eq!(layout.cont, 0x102b);
        code.at(0x1050, &[0xc3]);
        if inside {
            lower_half(&mut code, layout.cont, 0x1050);
        } else {
            code.short(layout.cont, 0xeb, 0x1050);
            lower_half(&mut code, 0x1060, 0x1050);
        }
        flow(&exception_images::image(&code, None))
    };
    let out = shape(false);
    assert_eq!(out.only(), (-8, 9, 2), "{out:?}");
    refused(&shape(true));
}

#[test]
fn a_start_in_the_proof_that_others_enter_does_with_any_value() {
    let shape = |exported: bool, entry: u32| {
        let mut pe = locate_images::Pe::new();
        pe.export("@Unit@First$qqrv", 0x1000);
        if exported {
            pe.export("@Unit@Middle$qqrv", 0x1007);
        }
        // mov ecx, [eax] / cmp ecx, 0x20 / ja X / sub ecx, 8 / jg X / jmp [ecx*4+T]
        pe.code(
            0x1000,
            &[
                0x8b, 0x08, 0x83, 0xf9, 0x20, 0x77, 0x27, 0x83, 0xe9, 0x08, 0x7f, 0x22,
            ],
        );
        pe.code(0x100c, &[0xff, 0x24, 0x8d]).pointer(0x100f, 0x1060);
        pe.code(0x102e, &[0xc3]);
        for entry in 0..9 {
            pe.pointer(0x1040 + 4 * entry, 0x102e);
        }
        let mut data = pe.build();
        // The entry point of the image, which the loader calls.
        locate_images::put32(&mut data, locate_images::OPTIONAL + 16, entry);
        flow(&data)
    };
    // Entered at its start or after the jump, the function keeps the bound.
    for entry in [0, 0x1000, 0x102e] {
        assert_eq!(shape(false, entry).only(), (-8, 9, 1), "{entry:x}");
    }
    for (exported, entry) in [(true, 0), (false, 0x1007), (false, 0x100c)] {
        let out = shape(exported, entry);
        assert!(out.tables.is_empty(), "{entry:x} {out:?}");
        assert!(!out.exhaustive);
    }
}

#[test]
fn without_frames_an_extension_is_refused() {
    let mut text = Text::new();
    text.at(0x1000, &[0x83, 0xf9, 0x20]);
    text.short(0x1003, 0x77, 0x1030);
    text.at(0x1005, &[0x83, 0xe9, 0x08]);
    text.short(0x1008, 0x7f, 0x1032);
    text.table_jump(0x100a, 0x8d, 0x1060);
    text.at(0x1030, &[0xc3, 0xcc, 0xc3]);
    let cases = bodies(&mut text, 0x1080, 9);
    text.table(0x1040, &cases);
    let out = flow_with(
        &image(&text, None),
        None,
        FlowOptions {
            include_exceptions: false,
            ..FlowOptions::EXTENDED
        },
    );
    refused(&out);
    assert_eq!(out.stats.refused, 1);
}

/// A dense switch that the chain bounds, whose case 0 is the shape that only
/// a region bounds. As many pairs of instructions as `overlaps` lie one over
/// the other before it.
fn two_phases(overlaps: u32) -> Vec<u8> {
    let mut text = Text::new();
    // je L / mov eax, imm32, and L is the first of its last four bytes.
    for pair in 0..overlaps {
        let rva = 0x1000 + 7 * pair;
        text.at(rva, &[0x74, 0x01, 0xb8, 0x90, 0x90, 0x90, 0x90]);
    }
    let at = 0x1000 + 7 * overlaps;
    text.at(at, &[0x83, 0xf8, 0x01]);
    text.short(at + 3, 0x77, at + 0x30);
    text.table_jump(at + 5, 0x85, at + 0x10);
    text.table(at + 0x10, &[at + 0x40, at + 0x32]);
    text.at(at + 0x30, &[0xc3, 0xcc, 0xc3]);
    text.at(at + 0x40, &[0x8b, 0x08, 0x83, 0xf9, 0x20]);
    text.short(at + 0x45, 0x77, at + 0x30);
    text.at(at + 0x47, &[0x83, 0xe9, 0x08]);
    text.short(at + 0x4a, 0x7f, at + 0x32);
    text.table_jump(at + 0x4c, 0x8d, at + 0x80);
    let cases = bodies(&mut text, at + 0xa0, 9);
    text.table(at + 0x60, &cases);
    image(&text, None)
}

#[test]
fn an_extension_with_too_many_instructions_gives_no_flow_to_follow() {
    // Nine of its twenty instructions are the cases of the region.
    let data = two_phases(0);
    let most = |max_instructions: u32| {
        let options = FlowOptions {
            max_instructions,
            ..FlowOptions::EXTENDED
        };
        flow_with(&data, None, options)
    };
    assert_eq!(most(20).tables.len(), 2);
    // An instruction that is left out may cover the ones that are not, so they
    // do not show where the start goes.
    let out = most(19);
    assert_eq!((out.tables.len(), out.stats.refused), (1, 1), "{out:?}");
    assert!(out.followed.is_empty(), "{out:?}");
}

/// Asks for the extended flow of `data` under every quota of `values`. The
/// extension ends as without the quota and for the same work, or the flow says
/// which quota stopped it. Returns how many were each.
fn sweep(
    data: &[u8],
    values: impl Iterator<Item = u64>,
    limit: impl Fn(&mut CfgLimits, u64),
) -> (u32, u32) {
    let whole = flow(data);
    let (mut ended, mut stopped) = (0, 0);
    for value in values {
        let mut limits = CfgLimits::for_budget(&Budget::default(), TEXT_RAW as u64);
        limit(&mut limits, value);
        let out = flow_with(data, Some(limits), FlowOptions::EXTENDED);
        if out.stats.accepted + out.stats.refused > 0 {
            assert_eq!(out.stats, whole.stats, "{value} {out:?}");
        }
        // After a refusal, it may be the flow without the extension.
        if matches!(out.status, FlowStatus::Partial(PartialReason::Resource(_))) {
            stopped += 1;
            continue;
        }
        ended += 1;
        assert_eq!(out.stats, whole.stats, "{value} {out:?}");
        assert_eq!(out.status, whole.status, "{value} {out:?}");
        assert_eq!(out.tables, whole.tables, "{value}");
        assert_eq!(out.bounds, whole.bounds, "{value}");
        assert_eq!(out.cases, whole.cases, "{value}");
    }
    (ended, stopped)
}

#[test]
fn every_quota_gives_the_end_of_the_extension_or_its_name() {
    type Knob = fn(&mut CfgLimits, u64);
    let knobs: [(&str, Knob, u64, usize); 6] = [
        (
            "flow_work",
            |limits, value| limits.flow_work = value,
            40_000,
            37,
        ),
        (
            "session_work",
            |limits, value| limits.session_work = value,
            40_000,
            37,
        ),
        (
            "temp_live_bytes",
            |limits, value| limits.temp_live_bytes = value,
            2_000_000,
            1_999,
        ),
        (
            "total_live_bytes",
            |limits, value| limits.total_live_bytes = value,
            2_000_000,
            1_999,
        ),
        (
            "cache_live_bytes",
            |limits, value| limits.cache_live_bytes = value,
            40_000,
            97,
        ),
        (
            "single_flow_bytes",
            |limits, value| limits.single_flow_bytes = value,
            4_000,
            7,
        ),
    ];
    // Instructions that overlap refuse the extension.
    for (overlaps, tables) in [(0, 2), (6, 1)] {
        let data = two_phases(overlaps);
        let whole = flow(&data);
        assert_eq!(whole.tables.len(), tables);
        for (name, knob, end, step) in knobs {
            let (ended, stopped) = sweep(&data, (0..end).step_by(step), knob);
            assert!(ended > 0 && stopped > 0, "{name} {ended} {stopped}");
        }
        // Each value where an extension ends, which is where its flow is
        // checked.
        let end = whole.stats.work;
        let (_, stopped) = sweep(&data, end - 64..end, |limits, value| {
            limits.session_work = value;
        });
        assert_eq!(stopped, 64);
    }
}

/// The guard of these programs, `mov eax, [ebx] / cmp eax, 5 / ja X`
/// with X at 0x1100, then `code` and the jump over `entries` entries whose
/// first one is of the value `low`. The entries lead to `ret`s, or `cases`
/// replaces the first ones.
fn after_a_test(code: &[Piece<'_>], low: i32, entries: u32, cases: &[u32]) -> (Text, Out) {
    let mut text = Text::new();
    text.at(0x1000, &[0x8b, 0x03, 0x83, 0xf8, 0x05]);
    text.short(0x1005, 0x77, 0x1070);
    let jump = pieces(&mut text, 0x1007, code);
    text.table_jump(jump, 0x85, 0x1100u32.wrapping_sub(4 * low as u32));
    text.at(0x1070, &[0xc3]);
    let mut targets = vec![0x10f0; entries as usize];
    for entry in 0..entries.min(8) {
        text.at(0x10e0 + entry, &[0xc3]);
        targets[entry as usize] = 0x10e0 + entry;
    }
    text.at(0x10f0, &[0xc3]);
    targets[..cases.len()].copy_from_slice(cases);
    text.table(0x1100, &targets);
    let out = flow(&image(&text, None));
    (text, out)
}

/// `code` by address, over T at 0x1200, whose first four entries lead to four
/// `ret`s and the others to a fifth. F, a `ret` too, is at 0x1078. `more`
/// writes what is left, and `jmp [eax*4+T]` is at `jump`.
fn over_four_cases(
    code: &[(u32, &[Piece<'_>])],
    jump: u32,
    more: impl FnOnce(&mut Text),
) -> Vec<(u32, u32)> {
    sites(&flow_over_four_cases(code, jump, more))
}

fn flow_over_four_cases(
    code: &[(u32, &[Piece<'_>])],
    jump: u32,
    more: impl FnOnce(&mut Text),
) -> Out {
    let mut text = Text::new();
    let cases = [0x1100, 0x1104, 0x1108, 0x110c, 0x1110];
    for rva in cases.into_iter().chain([0x1078]) {
        text.at(rva, &[0xc3]);
    }
    text.table(0x1200, &cases);
    text.table(0x1214, &[0x1110; 7]);
    for &(rva, code) in code {
        pieces(&mut text, rva, code);
    }
    text.table_jump(jump, 0x85, 0x1200);
    more(&mut text);
    flow(&image(&text, None))
}

/// `(site, entries)` of the tables of `out`, which all start at zero.
fn sites(out: &Out) -> Vec<(u32, u32)> {
    let site = |table: &JumpTable| {
        assert_eq!(out.bound(table).map_or(0, |bound| bound.low), 0);
        (table.site_rva, table.bound)
    };
    out.tables.iter().map(site).collect()
}

/// `cmp eax, 3 / ja F`
const TO_3: Piece<'static> = (&[0x83, 0xf8, 0x03], Some((0x77, 0x1078)));

/// `cmp eax, 1 / je target`, a branch that leaves both sides in a region.
fn beside_1(target: u32) -> Piece<'static> {
    (&[0x83, 0xf8, 0x01], Some((0x74, target)))
}

const NOP: Piece<'static> = (&[0x90], None);

#[test]
fn a_branch_into_a_region_is_an_edge_and_a_held_address_a_way_in() {
    // S, the jump, is where the `je` goes.
    let code = [TO_3, beside_1(0x100b), NOP];
    let found = over_four_cases(&[(0x1000, &code)], 0x100b, |_| {});
    assert_eq!(found, [(0x100b, 4)]);
    // It goes to mov edx, eax, and the jump is jmp [edx*4+T].
    let code = [TO_3, beside_1(0x100b), NOP, (&[0x8b, 0xd0], None)];
    let found = over_four_cases(&[(0x1000, &code)], 0x100d, |text| {
        text.table_jump(0x100d, 0x95, 0x1200);
    });
    assert_eq!(found, [(0x100d, 4)]);
    // The entries of another table go to S and to the `nop` before it.
    let code: [(u32, &[Piece<'_>]); 2] = [(0x1000, &[TO_3]), (0x1040, &[NOP])];
    let found = over_four_cases(&code, 0x1041, |text| {
        text.table_jump(0x1005, 0x85, 0x1280);
        text.table(0x1280, &[0x1040, 0x1041, 0x1040, 0x1041]);
        text.table(0x1290, &[0x1078; 4]);
    });
    assert_eq!(found, [(0x1005, 4), (0x1041, 4)]);
    // mov esi, L, with L the `nop` before S.
    let held: Piece<'_> = (&[0xbe, 0x0a, 0x10, 0x40, 0x00], None);
    let found = over_four_cases(&[(0x1000, &[held, TO_3, NOP])], 0x100b, |_| {});
    assert_eq!(found, []);
    // mov esi, C0, outside of the region.
    let held: Piece<'_> = (&[0xbe, 0x00, 0x11, 0x40, 0x00], None);
    let code = [held, TO_3, (&[0x90], Some((0xeb, 0x1060)))];
    let found = over_four_cases(&[(0x1000, &code)], 0x1060, |_| {});
    assert_eq!(found, [(0x1060, 4)]);
}

#[test]
fn every_kind_of_jump_into_a_region_is_followed_back() {
    // cmp eax, 7 / ja S, over the test that bounds S.
    let to_7 = |target| (&[0x83, 0xf8, 0x07][..], Some((0x77, target)));
    let code = [to_7(0x100a), TO_3];
    let found = over_four_cases(&[(0x1000, &code)], 0x100a, |_| {});
    assert_eq!(found, []);
    // cmp ecx, 1 / ja F / jmp [ecx*4+U], with an entry over that test too.
    let to_1: Piece<'_> = (&[0x83, 0xf9, 0x01], Some((0x77, 0x1078)));
    let code: [(u32, &[Piece<'_>]); 2] = [(0x1000, &[to_1]), (0x100c, &[TO_3])];
    let found = over_four_cases(&code, 0x1011, |text| {
        text.table_jump(0x1005, 0x8d, 0x1280);
        text.table(0x1280, &[0x1011, 0x100c]);
        text.table(0x1288, &[0x1078; 6]);
    });
    assert_eq!(found, [(0x1005, 2)]);
    // `cmp eax, 7 / ja M`, with `M: nop / jmp S`.
    let around: Piece<'_> = (&[0x90], Some((0xeb, 0x100a)));
    let code: [(u32, &[Piece<'_>]); 2] = [(0x1000, &[to_7(0x1040), TO_3]), (0x1040, &[around])];
    assert_eq!(over_four_cases(&code, 0x100a, |_| {}), []);
    // The bound comes by a jump, and then by a branch.
    let bounded: [&[Piece<'_>]; 2] = [
        &[TO_3, (&[], Some((0xeb, 0x1040)))],
        &[(&[0x83, 0xf8, 0x03], Some((0x76, 0x1040))), (&[0xc3], None)],
    ];
    for code in bounded {
        let found = over_four_cases(&[(0x1000, code), (0x1040, &[NOP])], 0x1041, |_| {});
        assert_eq!(found, [(0x1041, 4)]);
    }
}

/// `test ebx, ebx / je D / mov ecx, 0x90909090` at `rva`, with D inside the
/// last instruction.
fn displaced(rva: u32) -> [Piece<'static>; 2] {
    [
        (&[0x85, 0xdb], Some((0x74, rva + 5))),
        (&[0xb9, 0x90, 0x90, 0x90, 0x90], None),
    ]
}

#[test]
fn an_extension_over_two_readings_of_the_same_bytes_is_refused() {
    let conflict = |out: &Out| {
        assert_eq!((out.tables.len(), out.stats.refused), (0, 1), "{out:x?}");
        assert_eq!(
            out.status,
            FlowStatus::Partial(PartialReason::StructuralConflict)
        );
    };
    // Before the table, and the extension would add code after it.
    let [test, mov] = displaced(0x1000);
    let code = [test, mov, TO_3, beside_1(0x1014), NOP];
    conflict(&flow_over_four_cases(&[(0x1000, &code)], 0x1014, |_| {}));
    // The extension would add code on both sides.
    let [test, mov] = displaced(0x1070);
    let below: Piece<'_> = (&[0x83, 0xf8, 0x03], Some((0x77, 0x10d0)));
    let code: [(u32, &[Piece<'_>]); 4] = [
        (0x1000, &[(&[], Some((0xeb, 0x1070)))]),
        (0x1064, &[(&[0xc3], None)]),
        (0x1070, &[test, mov, below, beside_1(0x1084), NOP]),
        (0x10d0, &[(&[0xc3], None)]),
    ];
    conflict(&flow_over_four_cases(&code, 0x1084, |text| {
        text.table(0x1200, &[0x1064, 0x1104, 0x1108, 0x1064]);
    }));
    // Only the first case has two readings, so the flow without the extension
    // has none.
    let [test, mov] = displaced(0x1160);
    let code: [(u32, &[Piece<'_>]); 2] = [
        (0x1000, &[TO_3, beside_1(0x100b), NOP]),
        (0x1160, &[test, mov, (&[0xc3], None)]),
    ];
    let out = flow_over_four_cases(&code, 0x100b, |text| text.table(0x1200, &[0x1160]));
    refused(&out);
    assert_eq!(out.stats.refused, 1);
}

#[test]
fn an_extended_flow_leaves_out_what_only_an_earlier_round_reached() {
    // `cmp ecx, 3 / ja F / cmp ecx, 7 / ja M / S: jmp [ecx*4+0x1260]`
    // `M: cmp edx, 1 / ja F / jmp [edx*4+0x1240]`, whose first case is C.
    let above = |value: &'static [u8], to: u32| -> Piece<'static> { (value, Some((0x77, to))) };
    let far = [0x1102, 0x1106, 0x110a, 0x1118];
    let flow = |c: Piece<'_>, last: &[u8]| {
        let entry = [
            above(&[0x83, 0xf9, 0x03], 0x1078),
            above(&[0x83, 0xf9, 0x07], 0x1020),
        ];
        let code: [(u32, &[Piece<'_>]); 4] = [
            (0x1000, &entry),
            (0x1020, &[above(&[0x83, 0xfa, 0x01], 0x1078)]),
            (0x1030, &[c]),
            (0x1040, &[TO_3, beside_1(0x104b), NOP]),
        ];
        flow_over_four_cases(&code, 0x104b, |text| {
            text.table_jump(0x100a, 0x8d, 0x1260);
            text.table_jump(0x1025, 0x95, 0x1240);
            text.table(0x1240, &[0x1030, 0x1078]);
            text.table(0x1260, &[0x1040, 0x1078, 0x1078, 0x1078]);
            text.table(0x1270, &far);
            for rva in far {
                text.at(rva, &[0xc3]);
            }
            text.at(far[3], last);
        })
    };
    let reaches = |out: &Out, rvas: &[u32]| rvas.iter().all(|rva| out.blocks.contains(rva));
    // The nearest comparison gives eight entries to S while nothing else goes
    // there.
    let out = flow((&[0xc3], None), &[0xc3]);
    assert_eq!(sites(&out), [(0x100a, 8), (0x1025, 2), (0x104b, 4)]);
    assert!(reaches(&out, &far), "{out:x?}");
    // When C does, the way by M takes the region up to the first comparison,
    // which leaves four. A `jmp 0x104b` in the last of the others goes out
    // too, and is no way into the region of that table.
    for last in [&[0xc3][..], &[0xe9, 0x2e, 0xff, 0xff, 0xff]] {
        let out = flow((&[], Some((0xeb, 0x100a))), last);
        assert_eq!(sites(&out), [(0x100a, 4), (0x1025, 2), (0x104b, 4)]);
        assert!(out.exhaustive);
        assert!(
            reaches(&out, &[0x1030, 0x1040, 0x1100, 0x1104, 0x1108, 0x110c]),
            "{out:x?}"
        );
        assert!(!far.iter().any(|&rva| reaches(&out, &[rva])), "{out:x?}");
    }
}

/// Writes `code` from `pc` and returns where it ends.
fn pieces(text: &mut Text, mut pc: u32, code: &[Piece<'_>]) -> u32 {
    for &(bytes, branch) in code {
        text.at(pc, bytes);
        pc += bytes.len() as u32;
        if let Some((opcode, target)) = branch {
            text.short(pc, opcode, target);
            pc += 2;
        }
    }
    pc
}

#[test]
fn a_test_that_takes_only_the_zero_does_not_end_a_table() {
    let je = Some((0x74, 0x1070));
    // and eax, 7 / je X. Only 1 to 5 happen, and the entries of 6 and 7 are
    // there too.
    let (_, out) = after_a_test(&[(&[0x83, 0xe0, 0x07], je)], 1, 7, &[]);
    assert_eq!(out.only(), (1, 5, 1));
    assert!(out.exhaustive);
    // movzx eax, al / test eax, eax / je X, with an entry for every byte.
    let byte: &[u8] = &[0x0f, 0xb6, 0xc0, 0x85, 0xc0];
    let (_, out) = after_a_test(&[(byte, je)], 1, 255, &[]);
    assert_eq!(out.only(), (1, 5, 1));
    // and eax, 7 / inc eax / cmp eax, 1 / je X. The mask ends at 8 now.
    let (_, out) = after_a_test(
        &[(&[0x83, 0xe0, 0x07, 0x40, 0x83, 0xf8, 0x01], je)],
        2,
        7,
        &[],
    );
    assert_eq!(out.only(), (2, 5, 1));
}

#[test]
fn the_entries_past_the_test_stay_with_their_own_table() {
    let mut pe = locate_images::Pe::new();
    pe.export("@Unit@A$qqrv", 0x1000)
        .export("@Unit@B$qqrv", 0x1080);
    // mov eax, [ebx] / cmp eax, 5 / ja X / and eax, 7 / je X / jmp [eax*4+T-4]
    pe.code(0x1000, &[0x8b, 0x03, 0x83, 0xf8, 0x05, 0x77, 0x67]);
    pe.code(0x1007, &[0x83, 0xe0, 0x07, 0x74, 0x62, 0xff, 0x24, 0x85]);
    pe.pointer(0x100f, 0x1040 - 4).code(0x106e, &[0xc3]);
    for entry in 0..5 {
        pe.pointer(0x1040 + 4 * entry, 0x1060 + entry);
        pe.code(0x1060 + entry, &[0xc3]);
    }
    // `B: mov ecx, [ebx] / cmp ecx, 1 / ja X / jmp [ecx*4+U]`, and U follows.
    pe.pointer(0x1054, 0x10a0).pointer(0x1058, 0x10a8);
    pe.code(0x1080, &[0x8b, 0x0b, 0x83, 0xf9, 0x01, 0x77, 0xe7]);
    pe.code(0x1087, &[0xff, 0x24, 0x8d]).pointer(0x108a, 0x1054);
    pe.code(0x10a0, &[0xc3]).code(0x10a8, &[0xc3]);
    let out = flow(&pe.build());
    assert_eq!(out.only(), (1, 5, 1), "{out:?}");
    assert_eq!(out.cases, (0x1060..0x1065).collect::<Vec<u32>>());
    assert!(out.exhaustive);
}

#[test]
fn a_test_of_zero_does_not_make_the_width_of_a_byte_a_bound() {
    // movzx eax, al, then `test` and `je X`.
    let shape = |test: &[u8], low: u32| {
        let mut text = Text::new();
        text.at(0x1000, &[0x0f, 0xb6, 0xc0]);
        let jump = pieces(&mut text, 0x1003, &[(test, Some((0x74, 0x1070)))]);
        text.table_jump(jump, 0x85, 0x1100 - 4 * low);
        text.at(0x1070, &[0xc3]);
        text.table(0x1100, &[0x1070; 255]);
        flow(&image(&text, None))
    };
    // test eax, eax / je X leaves 1 to 255, and only the byte ends them.
    refused(&shape(&[0x85, 0xc0], 1));
    // cmp eax, 255 / je X leaves 0 to 254, and the test ends them.
    let out = shape(&[0x3d, 0xff, 0x00, 0x00, 0x00], 0);
    assert_eq!(out.only(), (0, 255, 1));
}

#[test]
fn each_path_to_the_jump_needs_an_end_of_its_own() {
    let mut text = Text::new();
    // `mov eax, [ebx] / cmp eax, 6 / ja X / cmp eax, 5 / jbe J / and eax, 7`
    // `J: jmp [eax*4+T]`. The path of the mask brings only 6.
    text.at(0x1000, &[0x8b, 0x03]);
    let jump = pieces(
        &mut text,
        0x1002,
        &[
            (&[0x83, 0xf8, 0x06], Some((0x77, 0x1070))),
            (&[0x83, 0xf8, 0x05], Some((0x76, 0x100f))),
            (&[0x83, 0xe0, 0x07], None),
        ],
    );
    assert_eq!(jump, 0x100f);
    text.table_jump(jump, 0x85, 0x1100);
    text.at(0x1070, &[0xc3]);
    let cases = bodies(&mut text, 0x1080, 8);
    text.table(0x1100, &cases);
    let out = flow(&image(&text, None));
    assert_eq!(out.only(), (0, 7, 1));
    assert_eq!(out.cases, cases[..7]);
}

#[test]
fn a_table_is_no_test_of_its_own_selector() {
    // and eax, 7 / mov esi, ebx / mov edi, ebx / mov ebp, ebx, and case 0 is
    // inc eax / jmp J. The way back brings one value of the function that
    // the mask gives, which says nothing of the first arrival.
    let mask: &[u8] = &[0x83, 0xe0, 0x07, 0x89, 0xde, 0x89, 0xdf, 0x89, 0xdd];
    let jump = 0x1007 + mask.len() as u32;
    for entries in [8, 6] {
        let (mut text, _) = after_a_test(&[(mask, None)], 0, entries, &[0x10d0]);
        // Past six entries there is text, which is no table.
        text.at(0x1100 + 4 * entries, b"no table");
        text.at(0x10d0, &[0x40]);
        text.short(0x10d1, 0xeb, 0x10b0);
        text.at(0x10b0, &[0xe9]);
        text.dword(0x10b1, jump.wrapping_sub(0x10b5));
        let out = flow(&image(&text, None));
        assert_eq!(out.only(), (0, 6, 1), "{entries} {out:?}");
        assert!(out.exhaustive);
    }
}

#[test]
fn an_address_that_the_flow_pushes_neither_opens_nor_joins_a_region() {
    // `mov eax, [ebx] / cmp eax, 5 / ja X / M: and eax, 7 / jmp`, and X is
    // push M, then `end`.
    let shape = |pushed: u32, end: &[u8]| {
        let (mut text, _) = after_a_test(&[(&[0x83, 0xe0, 0x07], None)], 0, 8, &[]);
        text.at(0x1070, &[0x68]);
        text.dword(0x1071, BASE + pushed);
        text.at(0x1075, end);
        flow(&image(&text, None))
    };
    // pop ecx / ret. The address is never used, and the test above M cannot
    // be seen, so nothing ends the table.
    refused(&shape(0x1007, &[0x59, 0xc3]));
    // ret, which goes back to M with any value.
    refused(&shape(0x1007, &[0xc3]));
    // Outside the region the address changes nothing, whether it is used or
    // not. Neither does the entry of the flow.
    for pushed in [0x1000, 0x1070, 0x1100] {
        let out = shape(pushed, &[0x59, 0xc3]);
        assert_eq!(out.only(), (0, 6, 1), "{pushed:x}");
        assert!(out.exhaustive);
    }
}

/// `test edx, edx / jne W / mov eax, [ebx] / cmp eax, 3 / jg X / test eax, eax /`
/// `jl X / M: nop / J: jmp [eax*4+T]`, where W is `other`.
fn beside_a_region(other: &[u8]) -> Out {
    beside_a_region_with(&[0x90], other)
}

/// [`beside_a_region`] with `middle` at M.
fn beside_a_region_with(middle: &[u8], other: &[u8]) -> Out {
    let mut text = Text::new();
    text.at(0x1000, &[0x85, 0xd2]);
    text.short(0x1002, 0x75, 0x1040);
    text.at(0x1004, &[0x8b, 0x03, 0x83, 0xf8, 0x03]);
    text.short(0x1009, 0x7f, 0x1030);
    text.at(0x100b, &[0x85, 0xc0]);
    text.short(0x100d, 0x7c, 0x1030);
    text.at(0x100f, middle);
    text.table_jump(0x100f + middle.len() as u32, 0x85, 0x1100);
    text.at(0x1030, &[0xc3]);
    text.at(0x1040, other);
    let cases = bodies(&mut text, 0x1080, 4);
    text.table(0x1100, &cases);
    flow(&image(&text, None))
}

#[test]
fn an_address_that_the_flow_holds_is_a_way_into_a_region() {
    let shape = |address: u32| held_addresses::holders(BASE + address);
    for (text, code) in shape(0x100f) {
        let out = beside_a_region(&code);
        assert!(out.tables.is_empty(), "{text} {out:?}");
        assert!(!out.exhaustive, "{text}");
    }
    // In whatever order the flow holds more than one.
    let mut code: Vec<u8> = [0x100f, 0x1004, 0x1000]
        .into_iter()
        .flat_map(|address: u32| [&[0xba], &(BASE + address).to_le_bytes()[..]].concat())
        .collect();
    code.push(0xc3);
    assert!(beside_a_region(&code).tables.is_empty());
    // Above the tests, and out of the region, the address changes nothing.
    for address in [0x1004, 0x1030] {
        for (text, code) in shape(address) {
            let out = beside_a_region(&code);
            assert_eq!(out.only(), (0, 4, 1), "{address:x} {text}");
            assert!(out.exhaustive, "{text}");
        }
    }
}

/// `call address / ret` at `at`.
fn call_from(at: u32, address: u32) -> Vec<u8> {
    let relative = address.wrapping_sub(at + 5).to_le_bytes();
    [&[0xe8], &relative[..], &[0xc3]].concat()
}

#[test]
fn an_address_inside_an_instruction_of_a_region_refuses() {
    // `M: mov edi, 0x90909090`. The jump runs after the last bytes of it, with
    // any value.
    let shape = |other: &[u8]| beside_a_region_with(&[0xbf, 0x90, 0x90, 0x90, 0x90], other);
    for address in 0x1010..0x1014 {
        let mut others = held_addresses::holders(BASE + address);
        others.push(("call address / ret", call_from(0x1040, address)));
        for (text, code) in others {
            let out = shape(&code);
            refused(&out);
            assert_eq!(out.stats.refused, 1, "{address:x} {text}");
        }
    }
    // Where M or the jump starts it is one more way in, and no table is left.
    for address in [0x100f, 0x1014] {
        for (text, code) in held_addresses::holders(BASE + address) {
            assert!(shape(&code).tables.is_empty(), "{address:x} {text}");
        }
    }
    assert!(shape(&[0xc3]).exhaustive);
}

#[test]
fn the_last_instruction_of_a_flow_is_a_way_into_its_region_too() {
    // `test edx, edx / je L`, `other`, `X: ret`, the bodies and
    // `L: cmp eax, 3 / jg X / test eax, eax / jl X / jmp [eax*4+T]`.
    let shape = |other: &[u8]| {
        let mut text = Text::new();
        text.at(0x1000, &[0x85, 0xd2]);
        text.short(0x1002, 0x74, 0x1040);
        text.at(0x1004, other);
        text.at(0x1030, &[0xc3]);
        let cases = bodies(&mut text, 0x1038, 4);
        text.at(0x1040, &[0x83, 0xf8, 0x03]);
        text.short(0x1043, 0x7f, 0x1030);
        text.at(0x1045, &[0x85, 0xc0]);
        text.short(0x1047, 0x7c, 0x1030);
        text.table_jump(0x1049, 0x85, 0x1100);
        text.table(0x1100, &cases);
        flow(&image(&text, None))
    };
    let mut others = held_addresses::holders(BASE + 0x1049);
    others.push(("call address / ret", call_from(0x1004, 0x1049)));
    for (text, code) in others {
        let out = shape(&code);
        assert!(out.tables.is_empty(), "{text} {out:?}");
        assert!(!out.exhaustive, "{text}");
    }
    for (text, code) in held_addresses::holders(BASE + 0x1030) {
        assert_eq!(shape(&code).only(), (0, 4, 1), "{text}");
    }
}

#[test]
fn a_jump_through_a_far_pointer_refuses_the_regions_of_its_flow() {
    // jmp 0x23:address. What it reaches is not explored, as the `jmp M` at
    // 0x1060, which enters the region below its tests. With `before`, the flow
    // has another jump that it does not follow, je +6 / jmp [0x401500].
    let shape = |address: u32, before: &[u8]| {
        let far = [&[0xea], &(BASE + address).to_le_bytes()[..], &[0x23, 0x00]].concat();
        let code = [before, &far].concat();
        let mut other = vec![0xcc; 0x30];
        other[..code.len()].copy_from_slice(&code);
        // At 0x1060, jmp M.
        other[0x20..0x22].copy_from_slice(&[0xeb, 0xad]);
        beside_a_region(&other)
    };
    for before in [&[][..], &[0x74, 0x06, 0xff, 0x25, 0x00, 0x15, 0x40, 0x00]] {
        for address in [0x100f, 0x1060, 0x1030] {
            let out = shape(address, before);
            assert!(out.tables.is_empty(), "{address:x} {out:?}");
            assert!(!out.exhaustive);
            assert_eq!(out.stats.refused, 1, "{address:x}");
        }
    }
}

#[test]
fn an_instruction_that_hands_over_the_control_ends_what_a_region_knows() {
    // mov ebp, [ebx] / cmp ebp, 3 / jg X / test ebp, ebp / jl X / `code` /
    // jmp [ebp*4+T]. No `code` here writes ebp in the tables of iced.
    let shape = |code: &[u8]| {
        let mut text = Text::new();
        text.at(0x1000, &[0x8b, 0x2b, 0x83, 0xfd, 0x03]);
        text.short(0x1005, 0x7f, 0x1030);
        text.at(0x1007, &[0x85, 0xed]);
        text.short(0x1009, 0x7c, 0x1030);
        text.at(0x100b, code);
        text.table_jump(0x100b + code.len() as u32, 0xad, 0x1100);
        text.at(0x1030, &[0xc3]);
        let cases = bodies(&mut text, 0x1080, 4);
        text.table(0x1100, &cases);
        flow(&image(&text, None))
    };
    let over: [(&str, &[u8]); 34] = [
        ("getsec", &[0x0f, 0x37]),
        ("enclu", &[0x0f, 0x01, 0xd7]),
        ("encls", &[0x0f, 0x01, 0xcf]),
        ("enclv", &[0x0f, 0x01, 0xc0]),
        ("vmfunc", &[0x0f, 0x01, 0xd4]),
        ("montmul", &[0xf3, 0x0f, 0xa6, 0xc0]),
        ("xsha1", &[0xf3, 0x0f, 0xa6, 0xc8]),
        ("xsha256", &[0xf3, 0x0f, 0xa6, 0xd0]),
        ("xsha512, the other form", &[0xf3, 0x0f, 0xa6, 0xd8]),
        ("xsha512", &[0xf3, 0x0f, 0xa6, 0xe0]),
        ("ccs_hash", &[0xf3, 0x0f, 0xa6, 0xe8]),
        ("undocumented", &[0xf3, 0x0f, 0xa6, 0xf0]),
        ("undocumented too", &[0xf3, 0x0f, 0xa6, 0xf8]),
        ("xstore", &[0x0f, 0xa7, 0xc0]),
        ("xcryptecb", &[0xf3, 0x0f, 0xa7, 0xc8]),
        ("xcryptcbc", &[0xf3, 0x0f, 0xa7, 0xd0]),
        ("xcryptctr", &[0xf3, 0x0f, 0xa7, 0xd8]),
        ("xcryptcfb", &[0xf3, 0x0f, 0xa7, 0xe0]),
        ("xcryptofb", &[0xf3, 0x0f, 0xa7, 0xe8]),
        ("ccs_encrypt", &[0xf3, 0x0f, 0xa7, 0xf0]),
        ("xstore, the other form", &[0xf3, 0x0f, 0xa7, 0xf8]),
        ("in eax, dx", &[0xed]),
        ("in al, 0x60", &[0xe4, 0x60]),
        ("out dx, eax", &[0xef]),
        ("insd", &[0x6d]),
        ("outsd", &[0x6f]),
        ("hlt", &[0xf4]),
        ("cli", &[0xfa]),
        ("sti", &[0xfb]),
        ("rdmsr", &[0x0f, 0x32]),
        ("wrmsr", &[0x0f, 0x30]),
        ("mov cr0, ebx", &[0x0f, 0x22, 0xc3]),
        ("mov ebx, cr0", &[0x0f, 0x20, 0xc3]),
        ("bound ecx, [ebx]", &[0x62, 0x0b]),
    ];
    for (text, code) in over {
        let out = shape(code);
        assert!(out.tables.is_empty(), "{text} {out:?}");
        assert!(!out.exhaustive, "{text}");
    }
    // Others write what the tables say, or nothing.
    let known: [(&str, &[u8]); 8] = [
        ("nop", &[0x90]),
        ("cpuid", &[0x0f, 0xa2]),
        ("rdtsc", &[0x0f, 0x31]),
        ("rdpmc", &[0x0f, 0x33]),
        ("emms", &[0x0f, 0x77]),
        ("vmovaps ymm0, ymm1", &[0xc5, 0xfc, 0x28, 0xc1]),
        ("vmovaps zmm0, zmm1", &[0x62, 0xf1, 0x7c, 0x48, 0x28, 0xc1]),
        ("mov ds, ebx", &[0x8e, 0xdb]),
    ];
    for (text, code) in known {
        let out = shape(code);
        assert_eq!(out.only(), (0, 4, 1), "{text}");
        assert!(out.exhaustive, "{text}");
    }
}

#[test]
fn a_mask_ends_a_table_where_the_flow_starts_and_nowhere_else() {
    // `mov ecx, [eax] / cmp ecx, 5 / ja X / M: and ecx, 7 / jmp [ecx*4+T]`, and
    // X is `end`. The test above M is not seen when M is entered otherwise.
    let shape = |middle: Option<&str>, end: &[u8]| {
        let mut pe = locate_images::Pe::new();
        pe.export("@Unit@First$qqrv", 0x1000);
        if let Some(name) = middle {
            pe.export(name, 0x1007);
        }
        pe.code(0x1000, &[0x8b, 0x08, 0x83, 0xf9, 0x05, 0x77, 0x27]);
        pe.code(0x1007, &[0x83, 0xe1, 0x07, 0xff, 0x24, 0x8d]);
        pe.pointer(0x100d, 0x1040).code(0x102e, end);
        for entry in 0..8 {
            pe.pointer(0x1040 + 4 * entry, 0x1034);
        }
        pe.code(0x1034, &[0xc3]);
        flow(&pe.build())
    };
    assert_eq!(shape(None, &[0xc3]).only(), (0, 6, 1));
    // call M / ret, which runs M with a value that the flow has already
    // tested or not.
    refused(&shape(None, &[0xe8, 0xd4, 0xff, 0xff, 0xff, 0xc3]));
    // Another function starts at M.
    refused(&shape(Some("@Unit@Middle$qqrv"), &[0xc3]));
    // The flow of that function starts at the mask, and its callers bring
    // any value.
    let mut text = Text::new();
    text.at(0x1000, &[0x83, 0xe1, 0x07]);
    text.table_jump(0x1003, 0x8d, 0x1040);
    text.table(0x1040, &[0x1034; 8]);
    text.at(0x1034, &[0xc3]);
    assert_eq!(flow(&image(&text, None)).only(), (0, 8, 0));
}

#[test]
fn the_end_of_a_finally_body_does_not_stand_for_the_tests_above_it() {
    use exception_images::{Code, Mode, Terminal, finally};
    // The protected body is mov ecx, [eax] / cmp ecx, 5 / jbe M, and M, which
    // is and ecx, 7 / jmp [ecx*4+T], is where the finally body returns to or
    // code after it.
    let shape = |inside: bool| {
        let mut code = Code::new(Mode::Signature);
        let to = if inside { 0x102b } else { 0x1060 };
        let layout = finally(&mut code, TEXT_RVA, Terminal::Ret, |code, pc| {
            code.at(pc, &[0x8b, 0x08, 0x83, 0xf9, 0x05]);
            code.short(pc + 5, 0x76, to)
        });
        assert_eq!(layout.cont, 0x102b);
        if !inside {
            code.short(layout.cont, 0xeb, 0x1050);
        }
        let mut jump = vec![0x83, 0xe1, 0x07, 0xff, 0x24, 0x8d];
        jump.extend_from_slice(&(BASE + 0x1800).to_le_bytes());
        code.at(to, &jump);
        for entry in 0..8 {
            code.dword(0x1800 + 4 * entry, BASE + 0x1050);
        }
        code.at(0x1050, &[0xc3]);
        flow(&exception_images::image(&code, None))
    };
    assert_eq!(shape(false).only(), (0, 6, 1));
    refused(&shape(true));
}

#[test]
fn a_return_to_a_pushed_address_of_the_proof_refuses() {
    // `test edx, edx / je A / push J / ret`, and A is the guard of `both_signs`.
    let shape = |pushed: u32| {
        let mut text = Text::new();
        text.at(0x1000, &[0x85, 0xd2]);
        text.short(0x1002, 0x74, 0x1010);
        text.at(0x1004, &[0x68]);
        text.dword(0x1005, BASE + pushed);
        text.at(0x1009, &[0xc3]);
        both_signs(&mut text, 0x1010, 2, 0x1040);
        text.at(0x1030, &[0xc3]);
        let cases = bodies(&mut text, 0x1080, 3);
        text.table(0x1040, &cases);
        flow(&image(&text, None))
    };
    refused(&shape(0x101b));
    assert_eq!(shape(0x1030).only(), (0, 3, 1));
}

/// `mov eax, [ebx] / test eax, eax / jl X / cmp eax, 5 / jg X /`
/// `J: jmp [eax*4+T]`, whose eight entries lead to `K: jmp [eax*4+U]`, whose
/// eight entries lead back to J. Only 0 to 5 happen. With `both`, `cmp eax, 1 /
/// jb K` comes before J, and the first phase reaches the two.
fn two_tables_in_a_ring(both: bool) -> Out {
    let mut text = Text::new();
    text.at(0x1000, &[0x8b, 0x03, 0x85, 0xc0]);
    text.short(0x1004, 0x7c, 0x1070);
    text.at(0x1006, &[0x83, 0xf8, 0x05]);
    text.short(0x1009, 0x7f, 0x1070);
    let mut site = 0x100b;
    if both {
        text.at(site, &[0x83, 0xf8, 0x01]);
        text.short(site + 3, 0x72, 0x1021);
        site += 5;
    }
    text.table_jump(site, 0x85, 0x1100);
    text.at(0x1070, &[0xc3]);
    text.table(0x1100, &[0x1020; 8]);
    // nop / K / nop / jmp J
    text.at(0x1020, &[0x90]);
    text.table_jump(0x1021, 0x85, 0x1140);
    text.table(0x1140, &[0x1030; 8]);
    text.at(0x1030, &[0x90]);
    text.short(0x1031, 0xeb, site);
    flow(&image(&text, None))
}

#[test]
fn two_tables_do_not_hold_each_other_up() {
    // With eight values each, the two would pass every check of the last round,
    // because each one limits what reaches the other.
    let found = [false, true].map(|both| {
        let out = two_tables_in_a_ring(both);
        let bounds: Vec<u32> = out.tables.iter().map(|table| table.bound).collect();
        (bounds, out.exhaustive)
    });
    assert_eq!(found, [(vec![6, 6], true), (vec![6, 6], true)]);
}

/// The mangled name of a routine that raises, in the slot that a call reads.
fn raising() -> locate_images::Pe {
    let mut pe = locate_images::Pe::new();
    pe.export("@Unit@First$qqrv", 0x1000);
    pe.import = Some(("@System@@RaiseExcept$qqrv".to_owned(), 0x1900));
    pe
}

#[test]
fn a_call_that_the_flow_takes_as_never_returning_refuses_the_extension() {
    // mov ecx, [eax] / test ecx, ecx / jl X / cmp ecx, 1 / jg X /
    // jmp [ecx*4+T], and the call is at X, or in case 1, or nowhere.
    let shape = |calls: &[u32]| {
        let mut pe = raising();
        pe.code(0x1000, &[0x8b, 0x08, 0x85, 0xc9, 0x7c, 0x2a]);
        pe.code(0x1006, &[0x83, 0xf9, 0x01, 0x7f, 0x25]);
        pe.code(0x100b, &[0xff, 0x24, 0x8d]).pointer(0x100e, 0x1040);
        pe.pointer(0x1040, 0x1050).pointer(0x1044, 0x1060);
        for rva in [0x1030, 0x1050, 0x1060] {
            if calls.contains(&rva) {
                pe.code(rva, &[0xff, 0x15]).pointer(rva + 2, 0x1900);
            } else {
                pe.code(rva, &[0xc3]);
            }
        }
        flow(&pe.build())
    };
    assert_eq!(shape(&[]).only(), (0, 2, 1));
    // In the first phase already.
    refused(&shape(&[0x1030]));
    // Only the table shows it.
    let out = shape(&[0x1060]);
    refused(&out);
    assert_eq!(out.stats.refused, 1);
}

#[test]
fn a_frame_that_the_flow_does_not_know_refuses_the_extension() {
    use exception_images::{Code, Mode};
    // Case 0 opens a frame whose handler is a routine of no known kind.
    let shape = |opens: bool| {
        let mut code = Code::new(Mode::Signature);
        code.at(0x1000, &[0x8b, 0x08, 0x85, 0xc9]);
        code.short(0x1004, 0x7c, 0x1030);
        code.at(0x1006, &[0x83, 0xf9, 0x01]);
        code.short(0x1009, 0x7f, 0x1030);
        let mut jump = vec![0xff, 0x24, 0x8d];
        jump.extend_from_slice(&(BASE + 0x1040).to_le_bytes());
        code.at(0x100b, &jump);
        code.at(0x1030, &[0xc3]);
        code.dword(0x1040, BASE + 0x1050);
        code.dword(0x1044, BASE + 0x1030);
        if opens {
            // xor eax, eax / push ebp / push 0x401080 / push dword fs:[eax] /
            // mov fs:[eax], esp / ret
            code.at(0x1050, &[0x33, 0xc0, 0x55, 0x68]);
            code.dword(0x1054, BASE + 0x1080);
            code.at(0x1058, &[0x64, 0xff, 0x30, 0x64, 0x89, 0x20, 0xc3]);
            code.at(0x1080, &[0x90, 0xc3]);
        } else {
            code.at(0x1050, &[0xc3]);
        }
        flow(&exception_images::image(&code, None))
    };
    assert_eq!(shape(false).only(), (0, 2, 1));
    let out = shape(true);
    refused(&out);
    assert_eq!(out.stats.refused, 1);
}

#[test]
fn a_table_that_two_jumps_read_at_different_entries_is_one_range() {
    // mov ecx, [eax] / cmp ecx, 0x20 / ja X / sub ecx, 8 / jg X /
    // jmp [ecx*4+T] reads -8 to 0, and its case 0 is mov edx, [eax] /
    // cmp edx, `last` / ja X / sub edx, 3 / jmp [edx*4+T], from -3 on.
    let shape = |last: u8| {
        let mut text = Text::new();
        text.at(0x1000, &[0x8b, 0x08, 0x83, 0xf9, 0x20]);
        text.short(0x1005, 0x77, 0x1040);
        text.at(0x1007, &[0x83, 0xe9, 0x08]);
        text.short(0x100a, 0x7f, 0x1040);
        text.table_jump(0x100c, 0x8d, 0x1100);
        text.at(0x1020, &[0x8b, 0x10, 0x83, 0xfa, last]);
        text.short(0x1025, 0x77, 0x1040);
        text.at(0x1027, &[0x83, 0xea, 0x03]);
        text.table_jump(0x102a, 0x95, 0x1100);
        text.at(0x1040, &[0xc3]);
        text.table(0x1100 - 32, &[0x1040; 16]);
        text.table(0x1100, &[0x1020]);
        flow(&image(&text, None))
    };
    // The second one ends inside the first, right at its end or after it.
    for (last, bytes) in [(2, 36), (3, 36), (6, 48)] {
        let out = shape(last);
        assert!(out.exhaustive, "{out:?}");
        assert_eq!(out.regional(), 2);
        assert_eq!(out.data, [(0x1100 - 32, bytes)], "{last}");
    }
}

#[test]
fn two_tables_that_only_touch_are_two_ranges() {
    let mut text = Text::new();
    // `test eax, eax / je Y / cmp eax, 3 / ja X / jmp [eax*4+T] /`
    // `Y: cmp edx, 3 / ja X / jmp [edx*4+T+16]`
    text.at(0x1000, &[0x85, 0xc0]);
    text.short(0x1002, 0x74, 0x1010);
    text.at(0x1004, &[0x83, 0xf8, 0x03]);
    text.short(0x1007, 0x77, 0x1040);
    text.table_jump(0x1009, 0x85, 0x1100);
    text.at(0x1010, &[0x83, 0xfa, 0x03]);
    text.short(0x1013, 0x77, 0x1040);
    text.table_jump(0x1015, 0x95, 0x1110);
    text.at(0x1040, &[0xc3]);
    text.table(0x1100, &[0x1040; 8]);
    let out = flow(&image(&text, None));
    assert!(out.exhaustive, "{out:?}");
    assert_eq!(out.data, [(0x1100, 16), (0x1110, 16)]);
}

/// `code`, then `and eax, 7 / jmp J / J: jmp [eax*4+T]`, which is no chain, with
/// eight entries. There is a `ret` at 0x1070 and at 0x1072, and a routine that
/// never ends at 0x1074.
fn masked(code: &[Piece<'_>]) -> Out {
    let mut text = Text::new();
    let mask = pieces(&mut text, 0x1000, code);
    let jump = mask + 5;
    pieces(
        &mut text,
        mask,
        &[(&[0x83, 0xe0, 0x07], Some((0xeb, jump)))],
    );
    text.table_jump(jump, 0x85, 0x1040);
    text.at(0x1070, &[0xc3, 0xcc, 0xc3, 0xcc, 0xeb, 0xfe]);
    let cases = bodies(&mut text, 0x1080, 8);
    text.table(0x1040, &cases);
    flow(&image(&text, None))
}

#[test]
fn a_mask_or_a_width_ends_no_table_of_a_region() {
    let entry = |code: &[u8]| masked(&[(code, None)]);
    for code in [
        &[][..],
        // mov edx, [ebx]
        &[0x8b, 0x13],
        // mov eax, [ebx]
        &[0x8b, 0x03],
        // shr eax, 0x1c, whose next bit the mask cuts, and shr eax, 0x1d
        &[0xc1, 0xe8, 0x1c],
        &[0xc1, 0xe8, 0x1d],
        // movzx eax, ax / shr eax, 0xd
        &[0x0f, 0xb7, 0xc0, 0xc1, 0xe8, 0x0d],
        // movzx eax, al / shr eax, 5
        &[0x0f, 0xb6, 0xc0, 0xc1, 0xe8, 0x05],
    ] {
        let out = entry(code);
        assert!(out.tables.is_empty(), "{code:x?} {out:?}");
        assert!(!out.exhaustive, "{code:x?}");
    }
    // mov eax, 3 and xor eax, eax have one value whatever the mask is.
    assert_eq!(entry(&[0xb8, 3, 0, 0, 0]).only(), (3, 1, 0));
    assert_eq!(entry(&[0x33, 0xc0]).only(), (0, 1, 0));
}

#[test]
fn a_value_that_the_region_does_not_follow_gives_no_bound() {
    // cmp eax, 5 / ja X / `code`, and then the mask.
    let tested = |code: &[u8]| masked(&[(&[0x83, 0xf8, 0x05], Some((0x77, 0x1070))), (code, None)]);
    // mov edx, [ebx] / nop leave eax as it was.
    assert_eq!(tested(&[0x8b, 0x13, 0x90]).only(), (0, 6, 1));
    for code in [
        // and eax, 5 / or eax, 1 / add eax, eax / shl eax, 1
        &[0x83, 0xe0, 0x05][..],
        &[0x83, 0xc8, 0x01],
        &[0x03, 0xc0],
        &[0xd1, 0xe0],
        // pop eax / xchg eax, ecx / mov eax, [ebx]
        &[0x58],
        &[0x91],
        &[0x8b, 0x03],
        // movzx eax, ah / mov al, cl / sub eax, 3
        &[0x0f, 0xb6, 0xc4],
        &[0x8a, 0xc1],
        &[0x83, 0xe8, 0x03],
    ] {
        let out = tested(code);
        assert!(out.tables.is_empty(), "{code:x?} {out:?}");
    }
}

#[test]
fn a_mask_is_no_end_for_a_value_that_may_be_tested_elsewhere() {
    let ja = Some((0x77, 0x1070));
    // A call that ends at `at`.
    let call_to = |routine: u32, at: u32| {
        let to = routine.wrapping_sub(at).to_le_bytes();
        [0xe8, to[0], to[1], to[2], to[3]]
    };
    let call = |at: u32| call_to(0x1072, at);
    let forms: [(&str, &[Piece<'_>]); 18] = [
        (
            "cmp dword [ebx], 5 / ja X / mov eax, [ebx]",
            &[(&[0x83, 0x3b, 0x05], ja), (&[0x8b, 0x03], None)],
        ),
        (
            "mov ecx, [ebx] / cmp ecx, 5 / ja X / mov eax, [ebx]",
            &[(&[0x8b, 0x0b, 0x83, 0xf9, 0x05], ja), (&[0x8b, 0x03], None)],
        ),
        (
            "cmp eax, 5 / ja X / mov [esp-4], eax / mov eax, [esp-4]",
            &[
                (&[0x83, 0xf8, 0x05], ja),
                (&[0x89, 0x44, 0x24, 0xfc, 0x8b, 0x44, 0x24, 0xfc], None),
            ],
        ),
        (
            "mov eax, [T+0x40]",
            &[(&[0xa1, 0x80, 0x10, 0x40, 0x00], None)],
        ),
        (
            "cmp eax, 5 / jbe M / call N, which never ends",
            &[
                (&[0x83, 0xf8, 0x05], Some((0x76, 0x100a))),
                (&call_to(0x1074, 0x100a), None),
            ],
        ),
        (
            "cmp eax, 5 / ja X / call H",
            &[(&[0x83, 0xf8, 0x05], ja), (&call(0x100a), None)],
        ),
        (
            "cmp ebx, 5 / ja X / call H / mov eax, ebx",
            &[
                (&[0x83, 0xfb, 0x05], ja),
                (&call(0x100a), None),
                (&[0x89, 0xd8], None),
            ],
        ),
        (
            "mov [ebx], eax / cmp dword [ebx], 5 / ja X",
            &[(&[0x89, 0x03, 0x83, 0x3b, 0x05], ja)],
        ),
        (
            "mov [ebx], eax / mov ecx, [ebx] / cmp ecx, 5 / ja X",
            &[(&[0x89, 0x03, 0x8b, 0x0b, 0x83, 0xf9, 0x05], ja)],
        ),
        (
            "push eax / mov ecx, [esp] / cmp ecx, 5 / ja X",
            &[(&[0x50, 0x8b, 0x0c, 0x24, 0x83, 0xf9, 0x05], ja)],
        ),
        (
            "cmp byte [eax+T+0x40], 0 / je X",
            &[(
                &[0x80, 0xb8, 0x80, 0x10, 0x40, 0x00, 0x00],
                Some((0x74, 0x1070)),
            )],
        ),
        ("cmp ecx, 5 / ja X", &[(&[0x83, 0xf9, 0x05], ja)]),
        ("cmp eax, 0x20 / ja X", &[(&[0x83, 0xf8, 0x20], ja)]),
        (
            "cmp eax, 0x20 / ja X / mov [ebx], eax / cmp dword [ebx], 5 / ja X",
            &[
                (&[0x83, 0xf8, 0x20], ja),
                (&[0x89, 0x03, 0x83, 0x3b, 0x05], ja),
            ],
        ),
        (
            "cmp eax, 6 / ja X / mov ecx, [ebx] / cmp ecx, 5 / ja X",
            &[
                (&[0x83, 0xf8, 0x06], ja),
                (&[0x8b, 0x0b, 0x83, 0xf9, 0x05], ja),
            ],
        ),
        ("bound eax, [ebx]", &[(&[0x62, 0x03], None)]),
        ("mov eax, esp", &[(&[0x89, 0xe0], None)]),
        ("lea eax, [esp+8]", &[(&[0x8d, 0x44, 0x24, 0x08], None)]),
    ];
    for (name, code) in forms {
        let out = masked(code);
        assert!(out.tables.is_empty(), "{name} {out:?}");
        assert!(!out.exhaustive, "{name}");
    }
    // mov eax, [ebx] / cmp eax, 5 / ja X tests the loaded value.
    let out = masked(&[(&[0x8b, 0x03, 0x83, 0xf8, 0x05], ja)]);
    assert_eq!(out.only(), (0, 6, 1));
    // mov ecx, eax / cmp ecx, 5 / ja X tests a copy that no memory keeps.
    let out = masked(&[(&[0x89, 0xc1, 0x83, 0xf9, 0x05], ja)]);
    assert_eq!(out.only(), (0, 6, 1));
    // call H / cmp eax, 5 / ja X tests what the call returned.
    let tested: Piece<'_> = (&[0x83, 0xf8, 0x05], ja);
    assert_eq!(masked(&[(&call(0x1005), None), tested]).only(), (0, 6, 1));
}

#[test]
fn a_mask_is_no_end_after_a_call_to_an_import() {
    // `cmp eax, 5 / jbe M / call [slot] / M: and eax, 7 / jmp J /`
    // `J: jmp [eax*4+T]`. The flow takes the call as one that returns, and only
    // the name says that it does not. With `tested`, M starts with
    // cmp eax, 5 / ja X.
    let shape = |name: &str, tested: bool| {
        let mut pe = locate_images::Pe::new();
        pe.export("@Unit@First$qqrv", 0x1000);
        pe.import = Some((name.to_owned(), 0x1900));
        pe.code(0x1000, &[0x83, 0xf8, 0x05, 0x76, 0x06, 0xff, 0x15]);
        pe.pointer(0x1007, 0x1900);
        let mut at = 0x100b;
        if tested {
            pe.code(at, &[0x83, 0xf8, 0x05, 0x77, (0x1070 - at - 5) as u8]);
            at += 5;
        }
        pe.code(at, &[0x83, 0xe0, 0x07, 0xeb, 0x00, 0xff, 0x24, 0x85]);
        pe.pointer(at + 8, 0x1040);
        pe.code(0x1070, &[0xc3]);
        for case in 0..8 {
            pe.pointer(0x1040 + 4 * case, 0x1080 + case);
            pe.code(0x1080 + case, &[0xc3]);
        }
        flow(&pe.build())
    };
    for name in [
        "@System@@BoundErr$qqrv",
        "@System@@Halt0$qqrv",
        "@Unit@Check$qqri",
    ] {
        let out = shape(name, false);
        assert!(out.tables.is_empty(), "{name} {out:?}");
        assert!(!out.exhaustive, "{name}");
        assert_eq!(shape(name, true).only(), (0, 6, 1), "{name}");
    }
}

#[test]
fn a_branch_that_counts_a_register_down_refuses() {
    // `mov ecx, [eax] / test ecx, ecx / jl X / cmp ecx, 5 / jg X /`
    // `loopne J / X: ret / J: jmp [ecx*4+T]`. J gets -1, 1, 2 and 3.
    let shape = |opcode| {
        guarded(&[
            (&[0x85, 0xc9], Some((0x7c, 0x1030))),
            (&[0x83, 0xf9, 0x05], Some((0x7f, 0x1030))),
            (&[], Some((opcode, 0x1010))),
            (&[0xc3, 0x90, 0x90], None),
        ])
    };
    refused(&shape(0xe0));
    // jne J in its place leaves 0 to 4.
    assert_eq!(shape(0x75).only().1, 5);
}

#[test]
fn a_table_behind_an_index_table_in_the_way_refuses() {
    let mut text = Text::new();
    // cmp eax, 3 / ja X / movzx ecx, byte [eax+I] / jmp [ecx*4+T]
    text.at(0x1000, &[0x83, 0xf8, 0x03]);
    text.short(0x1003, 0x77, 0x1030);
    text.at(0x1005, &[0x0f, 0xb6, 0x88]);
    text.dword(0x1008, BASE + 0x1038);
    text.table_jump(0x100c, 0x8d, 0x1040);
    text.at(0x1030, &[0xc3]);
    // No byte names the entry 1, which has the target of the entry 0.
    text.at(0x1038, &[0, 2, 0, 2]);
    text.table(0x1040, &[0x1050, 0x1050, 0x1030]);
    // nop / jmp [ecx*4+U]. Only 0 gets here.
    text.at(0x1050, &[0x90]);
    text.table_jump(0x1051, 0x8d, 0x1060);
    let cases = bodies(&mut text, 0x1080, 2);
    text.table(0x1060, &cases);
    let out = flow(&image(&text, None));
    assert_eq!(out.tables.len(), 1, "{out:?}");
    assert_eq!((out.tables[0].bound, out.regional()), (4, 0));
    assert!(!out.exhaustive);
}

#[test]
fn the_exits_are_the_ones_of_every_instruction_of_the_final_region() {
    // cmp eax, 2 / ja X / cmp eax, 4 / ja X / jmp [eax*4+T]
    let mut text = Text::new();
    text.at(0x1000, &[0x83, 0xf8, 0x02]);
    text.short(0x1003, 0x77, 0x1030);
    text.at(0x1005, &[0x83, 0xf8, 0x04]);
    text.short(0x1008, 0x77, 0x1030);
    text.table_jump(0x100a, 0x85, 0x1060);
    text.at(0x1030, &[0xc3, 0xcc, 0xc3]);
    // Four entries lead to J and the last one leaves.
    text.table(0x1060, &[0x1040, 0x1041, 0x1040, 0x1041, 0x1032]);
    text.at(0x1040, &[0x90, 0x90]);
    // `J: and eax, 3 / jmp [eax*4+U]`
    text.at(0x1042, &[0x83, 0xe0, 0x03]);
    text.table_jump(0x1045, 0x85, 0x1080);
    let cases = bodies(&mut text, 0x1090, 4);
    text.table(0x1080, &cases);
    let out = flow(&image(&text, None));
    let exits = |out: &Out| out.bounds[0].exits;
    let region = out.bounds[0].low;
    assert_eq!((out.regional(), region, out.tables[1].bound), (1, 0, 3));
    assert_eq!(exits(&out), [0x1030, 0x1032]);
    assert!(out.exhaustive);

    // mov ecx, [eax] / test ecx, ecx / jl X / cmp ecx, last / jg X
    let guard = |text: &mut Text, rva: u32, last: u8, out: u32| {
        text.at(rva, &[0x8b, 0x08, 0x85, 0xc9]);
        text.short(rva + 4, 0x7c, out);
        text.at(rva + 6, &[0x83, 0xf9, last]);
        text.short(rva + 9, 0x7f, out);
    };
    // The case 3 loads another value and brings it to the jump through tests
    // of its own. The values stay 0 to 5, and Y is one more way out.
    let shape = |case: u32| {
        let mut text = Text::new();
        guard(&mut text, 0x1000, 5, 0x1030);
        text.table_jump(0x100b, 0x8d, 0x1060);
        text.at(0x1030, &[0xc3, 0xcc, 0xc3]);
        guard(&mut text, 0x1040, 5, 0x1032);
        text.short(0x104b, 0xeb, 0x100b);
        text.table(0x1060, &[0x1030, 0x1030, 0x1030, case, 0x1030, 0x1030]);
        flow(&image(&text, None))
    };
    assert_eq!(exits(&shape(0x1030)), [0x1030, 0]);
    let out = shape(0x1040);
    assert_eq!(out.only(), (0, 6, 2), "{out:?}");
    assert_eq!(exits(&out), [0x1030, 0x1032]);

    // One round accepts both tables, which lead to nothing new. An entry of
    // the second one goes to the `nop` before the first jump, and the other
    // one leaves by Y.
    let mut text = Text::new();
    // test ebx, ebx / je B
    text.at(0x1000, &[0x85, 0xdb]);
    text.short(0x1002, 0x74, 0x1040);
    guard(&mut text, 0x1004, 5, 0x1030);
    text.at(0x100f, &[0x90]);
    text.table_jump(0x1010, 0x8d, 0x1060);
    text.table(0x1060, &[0x1030; 6]);
    text.at(0x1030, &[0xc3, 0xcc, 0xc3]);
    guard(&mut text, 0x1040, 1, 0x1032);
    text.table_jump(0x104b, 0x8d, 0x1080);
    text.table(0x1080, &[0x100f, 0x1032]);
    let out = flow(&image(&text, None));
    assert_eq!((out.tables.len(), out.regional()), (2, 2), "{out:?}");
    assert_eq!(exits(&out), [0x1030, 0x1032]);
}

#[test]
fn a_refusal_is_known_the_next_time_and_costs_no_extension() {
    let data = behind_a_table(128, 1, 0);
    let outs = flows_with(&data, &[0x1000, 0x1000], None, FlowOptions::EXTENDED);
    let [first, second] = &outs[..] else {
        panic!("two flows expected");
    };
    assert_eq!((first.stats.refused, first.stats.remembered), (1, 0));
    assert_eq!((second.stats.refused, second.stats.remembered), (1, 1));
    assert_eq!(second.stats.work, first.stats.work);
    assert_eq!(second.tables, first.tables);
    assert_eq!(second.status, first.status);
}

#[test]
fn the_bound_of_a_table_with_a_bad_entry_gives_no_flow_to_follow() {
    let mut text = Text::new();
    // cmp ecx, 0x20 / ja X / sub ecx, 8 / jg X / jmp [ecx*4+T], with the null
    // address in the entry of -3.
    text.at(0x1000, &[0x83, 0xf9, 0x20]);
    text.short(0x1003, 0x77, 0x1030);
    text.at(0x1005, &[0x83, 0xe9, 0x08]);
    text.short(0x1008, 0x7f, 0x1030);
    text.table_jump(0x100a, 0x8d, 0x1060);
    text.at(0x1030, &[0xc3]);
    text.table(0x1040, &[0x1030; 9]);
    text.at(0x1054, &[0; 4]);
    let outs = flows_with(
        &image(&text, None),
        &[0x1000; 2],
        None,
        FlowOptions::EXTENDED,
    );
    for (out, remembered) in outs.iter().zip(0..) {
        refused(out);
        assert_eq!(out.followed, []);
        assert_eq!((out.stats.refused, out.stats.remembered), (1, remembered));
    }
}

#[test]
fn the_oldest_refusal_is_forgotten_when_the_list_is_full() {
    let mut text = Text::new();
    // Flows of one jmp [eax*4+T] each, one more than the 128 that the list
    // holds.
    let starts: Vec<u32> = (0..129).map(|site| 0x1000 + 8 * site).collect();
    for &start in &starts {
        text.table_jump(start, 0x85, 0x1f00);
    }
    let asked: Vec<u32> = starts
        .iter()
        .chain([&starts[1], &starts[0]])
        .copied()
        .collect();
    let outs = flows_with(&image(&text, None), &asked, None, FlowOptions::EXTENDED);
    let counts = outs[128..]
        .iter()
        .map(|out| (out.stats.refused, out.stats.remembered));
    assert!(counts.eq([(129, 0), (129, 1), (130, 1)]));
}

/// A table of `entries` entries that alternate between two ways to the same
/// code, and `sites` jumps there through a mask of the same selector. The test
/// that ends them is above that table, with `gap` `nop`s between the two.
/// Another function starts at 0x1340.
fn behind_a_table(entries: u32, sites: u32, gap: u32) -> Vec<u8> {
    let mut text = Text::new();
    // cmp eax, 2 / ja X
    text.at(0x1000, &[0x83, 0xf8, 0x02]);
    text.short(0x1003, 0x77, 0x1040);
    text.at(0x1005, &vec![0x90; gap as usize]);
    // cmp eax, n-1 / ja X / jmp [eax*4+T]
    let pc = 0x1005 + gap;
    text.at(pc, &[0x3d]);
    text.dword(pc + 1, entries - 1);
    text.short(pc + 5, 0x77, 0x1040);
    text.table_jump(pc + 7, 0x85, 0x1380);
    text.at(0x1040, &[0xc3]);
    text.short(0x1044, 0xeb, 0x1048);
    text.short(0x1046, 0xeb, 0x1048);
    // je next / and eax, 3 / jmp [eax*4+U]
    for site in 0..sites {
        let pc = 0x1048 + 12 * site;
        text.short(pc, 0x74, pc + 12);
        text.at(pc + 2, &[0x83, 0xe0, 0x03]);
        text.table_jump(pc + 5, 0x85, 0x1360);
    }
    text.at(0x1048 + 12 * sites, &[0xc3]);
    text.at(0x1340, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    text.table(0x1360, &[0x1040; 4]);
    let ways: Vec<u32> = (0..entries).map(|entry| 0x1044 + 2 * (entry % 2)).collect();
    text.table(0x1380, &ways);
    image(&text, None)
}

/// What the extension of the flow of [`behind_a_table`] did, with the flow of
/// the next function asked after it in the same session.
fn after_the_table(entries: u32, sites: u32, gap: u32) -> ExtensionStats {
    let data = behind_a_table(entries, sites, gap);
    let outs = flows_with(&data, &[0x1000, 0x1340], None, FlowOptions::EXTENDED);
    let [large, next] = &outs[..] else {
        panic!("two flows expected");
    };
    assert_eq!(next.status, FlowStatus::Complete, "{entries} {sites} {gap}");
    large.stats
}

#[test]
fn a_large_table_in_the_way_of_many_sites_leaves_the_session_to_the_others() {
    for entries in [2, 16, 64, 100, 128, 256, 800] {
        for sites in [1, 3, 60] {
            for gap in [0, 12] {
                let stats = after_the_table(entries, sites, gap);
                // Up to 100 entries a search answers while it may still work,
                // and 128 entries are more ways than it may follow. No value
                // gets to the second site, which refuses the whole extension.
                let answers = sites == 1 && (entries < 64 || (entries <= 100 && gap == 0));
                let expected = if answers { (1, 0) } else { (0, 1) };
                assert_eq!((stats.accepted, stats.refused), expected);
                // The searches of one site do at most 65,536 units of work in
                // a round, and an answer takes two rounds. The ones of a flow
                // do 524,288. The rest is the rounds over the few instructions
                // of this one.
                let most = if sites == 1 { 140_000 } else { 600_000 };
                assert!(stats.work < most, "{entries} {sites} {gap}");
            }
        }
    }
    // Both ceilings are reached.
    assert!(after_the_table(100, 1, 12).work > 65_536);
    assert!(after_the_table(100, 60, 12).work > 500_000);
}

/// A jump below as many tests as a path remembers, each one of a field one bit
/// narrower than the one before. Only the first of them ends the table. With
/// `through`, the last one is of another table in the way.
fn below_eight_tests(through: bool) -> Vec<u8> {
    let mut text = Text::new();
    // cmp eax, 2 / ja X
    text.at(0x1000, &[0x83, 0xf8, 0x02]);
    text.short(0x1003, 0x77, 0x1070);
    // and eax, 0x7fffffff.. / cmp eax, 0x64 / je X
    for field in 1..8 {
        let pc = 0x0ffb + 10 * field;
        text.at(pc, &[0x25]);
        text.dword(pc + 1, u32::MAX >> field);
        text.at(pc + 5, &[0x83, 0xf8, 0x64]);
        text.short(pc + 8, 0x74, 0x1070);
    }
    if through {
        // cmp eax, 3 / ja X / jmp [eax*4+U], where U has two ways to S
        text.at(0x1046, &[0x83, 0xf8, 0x03]);
        text.short(0x1049, 0x77, 0x1070);
        text.table_jump(0x104b, 0x85, 0x1100);
        text.short(0x1052, 0xeb, 0x1056);
        text.short(0x1054, 0xeb, 0x1056);
        text.table(0x1100, &[0x1052, 0x1054, 0x1052, 0x1054]);
        // `S: and eax, 3`
        text.at(0x1056, &[0x83, 0xe0, 0x03]);
    }
    // jmp [eax*4+T]
    text.table_jump(if through { 0x1059 } else { 0x104b }, 0x85, 0x1120);
    text.table(0x1120, &[0x1070; 4]);
    text.at(0x1070, &[0xc3]);
    image(&text, None)
}

#[test]
fn a_state_with_many_facts_pays_for_each_one() {
    let [direct, through] = [false, true].map(|through| flow(&below_eight_tests(through)));
    for (out, tables) in [(&direct, 1), (&through, 2)] {
        assert_eq!(out.status, FlowStatus::Complete);
        assert_eq!(out.tables.len(), tables, "{:?}", out.tables);
        let site = out.tables.iter().max_by_key(|table| table.site_rva);
        assert_eq!(site.map(|table| table.bound), Some(3));
    }
    let work = [direct.stats.work, through.stats.work];
    assert_eq!(work, [123_562, 71_532]);
}

#[test]
fn the_work_of_an_extension_is_the_sum_of_what_its_parts_charge() {
    // Every kind of charge is in these sums, so one that is lost changes
    // them. A constant that changes does too.
    let sums = [
        after_the_table(2, 1, 0).work,
        after_the_table(16, 3, 12).work,
        flow(&two_phases(0)).stats.work,
    ];
    assert_eq!(sums, [7_650, 114_952, 8_124]);
}
