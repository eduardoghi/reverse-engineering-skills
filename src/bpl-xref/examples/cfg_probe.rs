//! Internal CFG probe. Not a public command.
//!
//! `build FILE [LIMIT]` builds metadata flows through the cache and prints one
//! JSON line per flow plus a session summary. `alternate FILE [FLOWS] [ROUNDS]`
//! repeats the same flows to expose cache reconstructions. `dump FILE COUNT
//! [START,START,...]` prints detailed blocks, edges, calls, unresolved targets
//! and instruction boundaries for differential comparison.
//!
//! `BPL_XREF_CFG_TABLES=1` enables `include_jump_tables`. `dump` then also
//! prints the jump tables and data ranges of each flow. `tables FILE [LIMIT]`
//! prints one line per table site with its table or reason, and `cover FILE
//! COUNT ADDRESS,...` builds the flow of the closest indexed start below each
//! address and prints its tables and case targets.
//!
//! `BPL_XREF_CFG_EXCEPTIONS=1` enables `include_exceptions`. `dump` then also
//! prints block and edge flags, exception frames and `on` entries. `frames
//! FILE [LIMIT]` prints one line per recognized frame and per frame site with
//! a reason, then one summary line per flow.
//!
//! `exhaustive FILE [LIMIT]` prints one line per flow with its status,
//! whether it is exhaustive, and every cause that prevents it (options,
//! status, frame transitions of frames the flow does not hold, traps, and the
//! unresolved references that are neither calls nor jumps to another
//! function, by reason). `BPL_XREF_CFG_LOCATE=1` builds with
//! `FlowOptions::LOCATE` in every mode.

use std::env;
use std::path::Path;
use std::time::Instant;

use bpl_xref::cfg::{
    CfgBudget, CfgLimits, EDGE_EXC_HANDLER, EDGE_EXC_RETURN, Flow, FlowCache, FlowOptions,
    FlowStatus, UnresolvedReason, WorkKind,
};
use bpl_xref::code_index::CodeIndex;
use bpl_xref::x86::Decoder;
use bpl_xref::{Budget, ClassIndex, ExportTable, ImageBytes, ImportTable, PeView, Va};

fn json_string(value: &str) -> String {
    value.replace('\\', "\\\\").replace('"', "\\\"")
}

fn main() {
    let mut args = env::args().skip(1);
    let mode = args.next().unwrap_or_else(|| "build".to_owned());
    let path = args.next().unwrap_or_else(|| {
        eprintln!(
            "usage: cfg_probe build|alternate|dump|tables|frames|exhaustive|cover FILE [COUNT] [ROUNDS|LIST]"
        );
        std::process::exit(2);
    });
    let count: usize = args
        .next()
        .and_then(|value| value.parse().ok())
        .unwrap_or(200);
    let rounds: usize = args
        .next()
        .and_then(|value| value.parse().ok())
        .unwrap_or(4);
    let path = Path::new(&path);
    let size = std::fs::metadata(path).unwrap().len();
    let mut limits = bpl_xref::Limits::for_inputs([size]).unwrap();
    if let Ok(value) = std::env::var("BPL_XREF_MEMORY_LIMIT") {
        limits.memory_bytes = value.parse().unwrap();
    }
    if let Ok(value) = std::env::var("BPL_XREF_WORK_LIMIT") {
        limits.work = value.parse().unwrap();
    }
    let mut budget = Budget::new(limits);
    let bytes = ImageBytes::open(path, &mut budget).unwrap();
    let image = PeView::parse(bytes.as_slice(), &mut budget).unwrap();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let classes = ClassIndex::discover(&image, &mut budget).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    let mut cfg_limits = CfgLimits::for_budget(&budget, u64::from(image.image_size()));
    // Whole-image sweeps exceed the session quota sized for one command.
    if let Ok(value) = std::env::var("BPL_XREF_CFG_SESSION_WORK") {
        cfg_limits.session_work = value.parse().unwrap();
    }
    let mut cfg = CfgBudget::new(&mut budget, cfg_limits);
    let mut cache = FlowCache::new();
    let tables = env::var("BPL_XREF_CFG_TABLES").is_ok_and(|value| value == "1");
    let exceptions = env::var("BPL_XREF_CFG_EXCEPTIONS").is_ok_and(|value| value == "1");
    let options = if env::var("BPL_XREF_CFG_LOCATE").is_ok_and(|value| value == "1") {
        FlowOptions::LOCATE
    } else {
        FlowOptions {
            include_jump_tables: tables,
            include_exceptions: exceptions,
            ..FlowOptions::default()
        }
    };
    let started = Instant::now();
    if mode == "cover" {
        // For each requested address, the flow of the closest indexed start
        // at or below it, and the tables of that flow.
        let requested: Vec<u64> = env::args()
            .nth(4)
            .map(|list| {
                list.split(',')
                    .filter_map(|item| u64::from_str_radix(item.trim_start_matches("0x"), 16).ok())
                    .collect()
            })
            .unwrap_or_default();
        for address in requested {
            let Some(start) = index
                .starts()
                .iter()
                .map(|start| start.va)
                .filter(|va| va.0 <= address)
                .max_by_key(|va| va.0)
            else {
                continue;
            };
            let flow = cache
                .get(&image, &index, &imports, start, options, &mut cfg)
                .unwrap();
            let base = image.image_base().0;
            let tables: Vec<String> = flow
                .jump_tables
                .iter()
                .map(|table| {
                    format!(
                        "{{\"site\":\"{:#x}\",\"table\":\"{:#x}\",\"index\":\"{:#x}\",\"bound\":{},\"entries\":{},\"default\":\"{:#x}\"}}",
                        base + u64::from(table.site_rva),
                        base + u64::from(table.table_rva),
                        if table.index_table_rva == 0 { 0 } else { base + u64::from(table.index_table_rva) },
                        table.bound,
                        table.entries,
                        if table.default_rva == 0 { 0 } else { base + u64::from(table.default_rva) }
                    )
                })
                .collect();
            let targets: Vec<String> = flow
                .blocks
                .iter()
                .flat_map(|block| {
                    let first = block.edge_first as usize;
                    flow.edges[first..first + usize::from(block.edge_count)]
                        .iter()
                        .filter(|edge| edge.kind == bpl_xref::cfg::EDGE_TABLE_CASE)
                        .map(|edge| format!("\"{:#x}\"", base + u64::from(edge.target_rva)))
                })
                .collect();
            println!(
                "{{\"address\":\"{address:#x}\",\"start\":\"{:#x}\",\"status\":\"{:?}\",\"tables\":[{}],\"case_targets\":[{}]}}",
                start.0,
                flow.status,
                tables.join(","),
                targets.join(",")
            );
        }
        return;
    }
    if mode == "dump" {
        let requested = env::args()
            .nth(4)
            .map(|list| {
                list.split(',')
                    .filter_map(|item| u64::from_str_radix(item.trim_start_matches("0x"), 16).ok())
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();
        let starts: Vec<Va> = if requested.is_empty() {
            index
                .metadata_starts()
                .take(count)
                .map(|start| start.va)
                .collect()
        } else {
            requested.into_iter().map(Va).collect()
        };
        for start in starts {
            let flow = cache
                .get(&image, &index, &imports, start, options, &mut cfg)
                .unwrap();
            let status = format!("{:?}", flow.status);
            let mut blocks = Vec::new();
            let mut instructions = Vec::new();
            for block in &flow.blocks {
                let first = block.edge_first as usize;
                let end = first + usize::from(block.edge_count);
                let edges: Vec<String> = flow.edges[first..end]
                    .iter()
                    .map(|edge| {
                        let flags = if exceptions {
                            format!(",\"flags\":{}", edge.flags)
                        } else {
                            String::new()
                        };
                        format!(
                            "{{\"target\":{},\"kind\":{},\"condition\":{}{flags}}}",
                            edge.target_rva, edge.kind, edge.condition
                        )
                    })
                    .collect();
                let flags = if exceptions {
                    format!(",\"flags\":{}", block.flags)
                } else {
                    String::new()
                };
                blocks.push(format!(
                    "{{\"start\":{},\"len\":{},\"instructions\":{},\"edges\":[{}]{flags}}}",
                    block.start_rva,
                    block.len,
                    block.instruction_count,
                    edges.join(",")
                ));
                let mut detail_budget = Budget::default();
                let mut decoder = Decoder::new(&image, &mut detail_budget).unwrap();
                let mut pc = block.start_rva;
                let block_end = block.start_rva + u32::from(block.len);
                while pc < block_end {
                    let va = Va(image.image_base().0 + u64::from(pc));
                    match decoder.decode(va, &mut detail_budget) {
                        Ok(instruction) => {
                            instructions.push(format!(
                                "{{\"address\":{},\"length\":{}}}",
                                pc, instruction.len
                            ));
                            pc += u32::from(instruction.len);
                        }
                        Err(_) => break,
                    }
                }
            }
            let calls: Vec<String> = flow
                .calls
                .iter()
                .map(|call| {
                    format!(
                        "{{\"site\":{},\"target\":{},\"kind\":\"{:?}\"}}",
                        call.site_rva,
                        call.target()
                            .map_or_else(|| "null".to_owned(), |value| value.to_string()),
                        call.kind
                    )
                })
                .collect();
            let unresolved: Vec<String> = flow
                .unresolved
                .iter()
                .map(|edge| {
                    format!(
                        "{{\"site\":{},\"target\":{},\"reason\":\"{:?}\"}}",
                        edge.site_rva,
                        edge.target()
                            .map_or_else(|| "null".to_owned(), |value| value.to_string()),
                        edge.reason
                    )
                })
                .collect();
            let structures = if tables {
                let jump_tables: Vec<String> = flow
                    .jump_tables
                    .iter()
                    .map(|table| {
                        format!(
                            "{{\"site\":{},\"table\":{},\"index\":{},\"bound\":{},\"entries\":{},\"default\":{}}}",
                            table.site_rva,
                            table.table_rva,
                            table.index_table_rva,
                            table.bound,
                            table.entries,
                            table.default_rva
                        )
                    })
                    .collect();
                let ranges: Vec<String> = flow
                    .data_ranges
                    .iter()
                    .map(|range| {
                        format!(
                            "{{\"start\":{},\"len\":{},\"kind\":\"{:?}\"}}",
                            range.start_rva, range.len, range.kind
                        )
                    })
                    .collect();
                format!(
                    ",\"jump_tables\":[{}],\"data_ranges\":[{}],\"rounds\":{}",
                    jump_tables.join(","),
                    ranges.join(","),
                    flow.metrics.recovery_rounds
                )
            } else {
                String::new()
            };
            let frames = if exceptions {
                // With tables on, data ranges and rounds are already printed.
                let shared = if tables {
                    String::new()
                } else {
                    let ranges: Vec<String> = flow
                        .data_ranges
                        .iter()
                        .map(|range| {
                            format!(
                                "{{\"start\":{},\"len\":{},\"kind\":\"{:?}\"}}",
                                range.start_rva, range.len, range.kind
                            )
                        })
                        .collect();
                    format!(
                        ",\"data_ranges\":[{}],\"rounds\":{}",
                        ranges.join(","),
                        flow.metrics.recovery_rounds
                    )
                };
                let entries: Vec<String> = flow
                    .on_entries
                    .iter()
                    .map(|entry| {
                        format!(
                            "{{\"cell\":{},\"handler\":{}}}",
                            entry.class_cell_rva, entry.handler_rva
                        )
                    })
                    .collect();
                format!(
                    ",\"exception_frames\":[{}],\"on_entries\":[{}]{}",
                    frame_lines(flow).join(","),
                    entries.join(","),
                    shared
                )
            } else {
                String::new()
            };
            println!(
                "{{\"start\":{},\"status\":\"{}\",\"blocks\":[{}],\"instructions\":[{}],\"calls\":[{}],\"unresolved\":[{}],\"live_bytes\":{}{}{}}}",
                start.0,
                status,
                blocks.join(","),
                instructions.join(","),
                calls.join(","),
                unresolved.join(","),
                flow.live_bytes,
                structures,
                frames
            );
        }
        return;
    }
    let mut starts: Vec<Va> = index
        .metadata_starts()
        .map(|start| start.va)
        .take(count)
        .collect();
    // `BPL_XREF_CFG_ALL_STARTS=1` uses every indexed start, not only the
    // metadata starts.
    if starts.is_empty() || env::var("BPL_XREF_CFG_ALL_STARTS").is_ok_and(|value| value == "1") {
        starts = index
            .starts()
            .iter()
            .take(count)
            .map(|start| start.va)
            .collect();
    }
    if mode == "exhaustive" {
        for &start in &starts {
            let flow = cache
                .get(&image, &index, &imports, start, options, &mut cfg)
                .unwrap();
            println!(
                "{{\"start\":{},\"status\":\"{:?}\",\"exhaustive\":{},\"causes\":[{}],\"instructions\":{},\"frames\":{},\"tables\":{}}}",
                start.0,
                flow.status,
                flow.exhaustive(),
                exhaustive_causes(flow).join(","),
                flow.metrics.instructions,
                flow.metrics.exception_frames,
                flow.metrics.jump_tables
            );
        }
    } else if mode == "frames" {
        // One line per recognized frame, one per frame site with a reason,
        // then one summary line per flow.
        for &start in &starts {
            let flow = cache
                .get(&image, &index, &imports, start, options, &mut cfg)
                .unwrap();
            for line in frame_lines(flow) {
                println!("{{\"start\":{},\"frame\":{line}}}", start.0);
            }
            for edge in &flow.unresolved {
                if matches!(
                    edge.reason,
                    UnresolvedReason::ExceptionStub
                        | UnresolvedReason::ExceptionTable
                        | UnresolvedReason::FinallyContinuation
                        | UnresolvedReason::ExceptionDepth
                        | UnresolvedReason::ExceptionOpening
                        | UnresolvedReason::StructureUnsettled
                ) {
                    println!(
                        "{{\"start\":{},\"site\":{},\"target\":{},\"outcome\":\"{:?}\",\"status\":\"{:?}\"}}",
                        start.0,
                        edge.site_rva,
                        edge.target()
                            .map_or_else(|| "null".to_owned(), |value| value.to_string()),
                        edge.reason,
                        flow.status
                    );
                }
            }
            let mut handler_edges = 0;
            let mut return_edges = 0;
            for edge in &flow.edges {
                handler_edges += usize::from(edge.kind == EDGE_EXC_HANDLER);
                return_edges += usize::from(edge.kind == EDGE_EXC_RETURN);
            }
            let block_flags: Vec<String> = flow
                .blocks
                .iter()
                .filter(|block| block.flags != 0)
                .map(|block| format!("[{},{}]", block.start_rva, block.flags))
                .collect();
            println!(
                "{{\"start\":{},\"flow\":\"{:?}\",\"frame_sites\":{},\"frames\":{},\"handler_edges\":{handler_edges},\"return_edges\":{return_edges},\"rounds\":{},\"instructions\":{},\"unresolved\":{},\"block_flags\":[{}]}}",
                start.0,
                flow.status,
                flow.metrics.frame_sites,
                flow.metrics.exception_frames,
                flow.metrics.recovery_rounds,
                flow.metrics.instructions,
                flow.unresolved.len(),
                block_flags.join(",")
            );
        }
    } else if mode == "tables" {
        // One line per kept table site with a table or a reason, then one
        // summary line per flow.
        for &start in &starts {
            let flow = cache
                .get(&image, &index, &imports, start, options, &mut cfg)
                .unwrap();
            for table in &flow.jump_tables {
                // Distinct targets as the flow carries them, edges of the
                // site's block and unresolved targets of the site.
                let mut targets: Vec<u32> = flow
                    .unresolved
                    .iter()
                    .filter(|edge| edge.site_rva == table.site_rva)
                    .filter_map(|edge| edge.target())
                    .collect();
                if let Some(block) = flow.blocks.iter().find(|block| {
                    block.start_rva <= table.site_rva
                        && table.site_rva < block.start_rva + u32::from(block.len)
                }) {
                    let first = block.edge_first as usize;
                    targets.extend(
                        flow.edges[first..first + usize::from(block.edge_count)]
                            .iter()
                            .filter(|edge| edge.kind == bpl_xref::cfg::EDGE_TABLE_CASE)
                            .map(|edge| edge.target_rva),
                    );
                }
                targets.sort_unstable();
                let targets: Vec<String> = targets.iter().map(u32::to_string).collect();
                println!(
                    "{{\"start\":{},\"site\":{},\"outcome\":\"table\",\"table\":{},\"index\":{},\"entries\":{},\"bound\":{},\"default\":{},\"two_level\":{},\"rounds\":{},\"targets\":[{}]}}",
                    start.0,
                    table.site_rva,
                    table.table_rva,
                    table.index_table_rva,
                    table.entries,
                    table.bound,
                    table.default_rva,
                    table.index_table_rva != 0,
                    flow.metrics.recovery_rounds,
                    targets.join(",")
                );
            }
            for edge in &flow.unresolved {
                if edge.target().is_none() && edge.reason != UnresolvedReason::Indirect {
                    println!(
                        "{{\"start\":{},\"site\":{},\"outcome\":\"{:?}\",\"status\":\"{:?}\",\"rounds\":{}}}",
                        start.0,
                        edge.site_rva,
                        edge.reason,
                        flow.status,
                        flow.metrics.recovery_rounds
                    );
                }
            }
            println!(
                "{{\"start\":{},\"flow\":\"{:?}\",\"table_sites\":{},\"tables\":{},\"rounds\":{}}}",
                start.0,
                flow.status,
                flow.metrics.table_sites,
                flow.metrics.jump_tables,
                flow.metrics.recovery_rounds
            );
        }
    } else if mode == "alternate" {
        for round in 0..rounds {
            for &start in &starts {
                let flow = cache
                    .get(&image, &index, &imports, start, options, &mut cfg)
                    .unwrap();
                let _ = flow.metrics.instructions;
            }
            if round == 0 {
                eprintln!("round 0 flows {}", starts.len());
            }
        }
    } else {
        for &start in &starts {
            let flow = cache
                .get(&image, &index, &imports, start, options, &mut cfg)
                .unwrap();
            let status = format!("{:?}", flow.status);
            println!(
                concat!(
                    "{{\"start\":{},\"status\":\"{}\",\"blocks\":{},\"edges\":{},\"calls\":{},",
                    "\"unresolved\":{},\"instructions\":{},\"live_bytes\":{},\"work\":{}}}"
                ),
                start.0,
                status,
                flow.blocks.len(),
                flow.edges.len(),
                flow.calls.len(),
                flow.unresolved.len(),
                flow.metrics.instructions,
                flow.live_bytes,
                flow.metrics.initial_decode_work
                    + flow.metrics.reconstruction_work
                    + flow.metrics.construction_work
            );
        }
    }
    let elapsed = started.elapsed();
    let stats = cfg.stats();
    println!(
        concat!(
            "{{\"file\":\"{}\",\"mode\":\"{}\",\"flows\":{},\"elapsed_ms\":{:.3},",
            "\"cache_entries\":{},\"hits\":{},\"misses\":{},\"evictions\":{},",
            "\"reconstructions\":{},\"uncached\":{},",
            "\"session_work\":{},\"redecode_work\":{},\"live_bytes\":{},",
            "\"retained_bytes\":{},\"temp_bytes\":{},\"peak_live_bytes\":{},\"cumulative_bytes\":{},",
            "\"construction_work\":{},\"query_work\":{},\"limits\":{{",
            "\"session_work\":{},\"flow_work\":{},\"cache_live_bytes\":{},",
            "\"temp_live_bytes\":{},\"total_live_bytes\":{},",
            "\"single_flow_bytes\":{},\"redecode_work\":{}}}}}"
        ),
        json_string(&path.display().to_string()),
        mode,
        starts.len(),
        elapsed.as_secs_f64() * 1000.0,
        cache.len(),
        cache.stats.hits,
        cache.stats.misses,
        cache.stats.evictions,
        cache.stats.reconstructions,
        cache.stats.uncached,
        cfg.session_work(),
        cfg.redecode_work(),
        cfg.live_bytes(),
        cfg.retained_bytes(),
        cfg.temp_bytes(),
        cfg.peak_live_bytes(),
        cfg.cumulative_bytes(),
        stats.construction_work,
        stats.query_work,
        cfg.limits.session_work,
        cfg.limits.flow_work,
        cfg.limits.cache_live_bytes,
        cfg.limits.temp_live_bytes,
        cfg.limits.total_live_bytes,
        cfg.limits.single_flow_bytes,
        cfg.limits.redecode_work,
    );
    let _ = FlowStatus::Complete;
    let _ = WorkKind::InitialDecode;
}

/// Every cause that keeps a flow from being exhaustive, as JSON strings.
/// Unresolved references are counted by reason.
fn exhaustive_causes(flow: &Flow) -> Vec<String> {
    let mut causes = Vec::new();
    let options = flow.key.options;
    if !(options.include_exceptions && options.include_jump_tables) {
        causes.push("\"options\"".to_owned());
    }
    if flow.status != FlowStatus::Complete {
        causes.push(format!("\"status:{:?}\"", flow.status));
    }
    if flow.metrics.frame_orphans != 0 {
        causes.push("\"frame_orphans\"".to_owned());
    }
    if flow.metrics.traps != 0 {
        causes.push("\"traps\"".to_owned());
    }
    let mut reasons: Vec<String> = flow
        .unresolved
        .iter()
        .filter(|edge| {
            edge.reason != UnresolvedReason::TargetFunction
                && flow
                    .calls
                    .binary_search_by_key(&edge.site_rva, |call| call.site_rva)
                    .is_err()
        })
        .map(|edge| format!("\"reason:{:?}\"", edge.reason))
        .collect();
    reasons.sort();
    reasons.dedup();
    causes.extend(reasons);
    causes
}

/// JSON objects of the exception frames of a flow.
fn frame_lines(flow: &Flow) -> Vec<String> {
    flow.exception_frames
        .iter()
        .map(|frame| {
            let entries: Vec<String> = flow.on_entries[frame.entries_first as usize
                ..frame.entries_first as usize + usize::from(frame.entries_len)]
                .iter()
                .map(|entry| format!("[{},{}]", entry.class_cell_rva, entry.handler_rva))
                .collect();
            format!(
                "{{\"open\":{},\"kind\":\"{:?}\",\"handler\":{},\"body\":{},\"cont\":{},\"terminal\":{},\"region\":[{},{}],\"parent\":{},\"flags\":{},\"entries\":[{}]}}",
                frame.open_rva,
                frame.kind,
                frame.handler_rva,
                frame.body_rva,
                frame.cont_rva,
                frame.terminal_rva,
                frame.region_start,
                frame.region_end,
                if frame.parent == bpl_xref::cfg::NO_PARENT {
                    -1
                } else {
                    i64::from(frame.parent)
                },
                frame.flags,
                entries.join(",")
            )
        })
        .collect()
}
