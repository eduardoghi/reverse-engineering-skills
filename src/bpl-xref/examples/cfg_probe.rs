//! Internal CFG probe. Not a public command.
//!
//! `build FILE [LIMIT]` builds flows from metadata starts through the cache and
//! prints one JSON line per flow plus a session summary. `alternate FILE
//! [FLOWS] [ROUNDS]` repeatedly queries the same flows to separate distinct
//! flows from cache reconstructions.

use std::env;
use std::path::Path;
use std::time::Instant;

use bpl_xref::cfg::{CfgBudget, CfgLimits, FlowCache, FlowOptions};
use bpl_xref::code_index::CodeIndex;
use bpl_xref::{Budget, ClassIndex, ExportTable, ImageBytes, ImportTable, PeView, Va};

fn main() {
    let mut args = env::args().skip(1);
    let mode = args.next().unwrap_or_else(|| "build".to_owned());
    let path = args.next().unwrap_or_else(|| {
        eprintln!("usage: cfg_probe build|alternate FILE [COUNT] [ROUNDS]");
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
    let cfg_limits = CfgLimits::for_budget(&budget, u64::from(image.image_size()));
    let mut cfg = CfgBudget::new(&mut budget, cfg_limits);
    let mut cache = FlowCache::new();
    let started = Instant::now();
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
    println!(
        concat!(
            "{{\"file\":\"{}\",\"mode\":\"{}\",\"flows\":{},\"elapsed_ms\":{:.3},",
            "\"cache_entries\":{},\"hits\":{},\"misses\":{},\"evictions\":{},",
            "\"reconstructions\":{},\"uncached\":{},",
            "\"session_work\":{},\"redecode_work\":{},\"live_bytes\":{},",
            "\"peak_live_bytes\":{},\"cumulative_bytes\":{},\"limits\":{{",
            "\"session_work\":{},\"flow_work\":{},\"cache_live_bytes\":{},",
            "\"single_flow_bytes\":{},\"redecode_work\":{}}}}}"
        ),
        path.display(),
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
        cfg.peak_live_bytes(),
        cfg.cumulative_bytes(),
        cfg.limits.session_work,
        cfg.limits.flow_work,
        cfg.limits.cache_live_bytes,
        cfg.limits.single_flow_bytes,
        cfg.limits.redecode_work,
    );
}
