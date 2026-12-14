//! Internal CFG probe. Not a public command.
//!
//! `build FILE [LIMIT]` builds metadata flows through the cache and prints one
//! JSON line per flow plus a session summary. `alternate FILE [FLOWS] [ROUNDS]`
//! repeats the same flows to expose cache reconstructions. `dump FILE
//! START,START,...` prints detailed blocks, edges, calls, unresolved targets
//! and instruction boundaries for differential comparison.

use std::env;
use std::path::Path;
use std::time::Instant;

use bpl_xref::cfg::{CfgBudget, CfgLimits, FlowCache, FlowOptions, FlowStatus, WorkKind};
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
        eprintln!("usage: cfg_probe build|alternate|dump FILE [COUNT] [ROUNDS]");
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
    let cfg_limits = CfgLimits::for_budget(&budget, u64::from(image.image_size()));
    let mut cfg = CfgBudget::new(&mut budget, cfg_limits);
    let mut cache = FlowCache::new();
    let started = Instant::now();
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
                .get(
                    &image,
                    &index,
                    &imports,
                    start,
                    FlowOptions::default(),
                    &mut cfg,
                )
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
                        format!(
                            "{{\"target\":{},\"kind\":{},\"condition\":{}}}",
                            edge.target_rva, edge.kind, edge.condition
                        )
                    })
                    .collect();
                blocks.push(format!(
                    "{{\"start\":{},\"len\":{},\"instructions\":{},\"edges\":[{}]}}",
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
            println!(
                "{{\"start\":{},\"status\":\"{}\",\"blocks\":[{}],\"instructions\":[{}],\"calls\":[{}],\"unresolved\":[{}],\"live_bytes\":{}}}",
                start.0,
                status,
                blocks.join(","),
                instructions.join(","),
                calls.join(","),
                unresolved.join(","),
                flow.live_bytes
            );
        }
        return;
    }
    let mut starts: Vec<Va> = index
        .metadata_starts()
        .map(|start| start.va)
        .take(count)
        .collect();
    if starts.is_empty() {
        starts = index
            .starts()
            .iter()
            .take(count)
            .map(|start| start.va)
            .collect();
    }
    if mode == "alternate" {
        for round in 0..rounds {
            for &start in &starts {
                let flow = cache
                    .get(
                        &image,
                        &index,
                        &imports,
                        start,
                        FlowOptions::default(),
                        &mut cfg,
                    )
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
                .get(
                    &image,
                    &index,
                    &imports,
                    start,
                    FlowOptions::default(),
                    &mut cfg,
                )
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
