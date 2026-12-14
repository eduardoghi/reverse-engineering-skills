//! Internal code-index probe. Not a public command.
//!
//! `summary` prints counts by evidence and state. `dump` prints every start as
//! `address<TAB>evidence<TAB>boundary` for differential comparison.

use std::env;
use std::path::Path;
use std::time::Instant;

use bpl_xref::code_index::{CodeIndex, StartEvidence};
use bpl_xref::x86::ir_sizes;
use bpl_xref::{Budget, ClassIndex, ExportTable, ImageBytes, ImportTable, PeView, Va};

fn main() {
    let mut args = env::args().skip(1);
    let mode = args.next().unwrap_or_else(|| "summary".to_owned());
    let path = args.next().unwrap_or_else(|| {
        eprintln!("usage: code_index_probe summary|dump FILE");
        std::process::exit(2);
    });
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
    let started = Instant::now();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let after_exports = budget.used().memory_bytes;
    let classes = ClassIndex::discover(&image, &mut budget).unwrap();
    let after_classes = budget.used().memory_bytes;
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    let after_index = budget.used().memory_bytes;
    let elapsed = started.elapsed();

    if mode == "dump" {
        for start in index.starts() {
            println!(
                "{:08x}\t{:02x}\t{}",
                start.va.0,
                start.evidence.bits(),
                u8::from(start.boundary)
            );
        }
        return;
    }
    if mode == "query" {
        let count = 1_000_000u64;
        let started = Instant::now();
        let mut found = 0u64;
        for step in 0..count {
            let rva = (step.wrapping_mul(2_654_435_761) % u64::from(image.image_size())) as u32;
            let va = Va(image.image_base().0 + u64::from(rva));
            let previous = index.previous_start(va).map_or(0, |start| start.va.0);
            let next = index.next_start(va).map_or(0, |start| start.va.0);
            found = found.wrapping_add(previous ^ next);
        }
        let elapsed = started.elapsed();
        println!(
            "{{\"file\":\"{}\",\"queries\":{},\"elapsed_ns\":{},\"per_query_ns\":{},\"found\":{}}}",
            path.display(),
            count,
            elapsed.as_nanos(),
            elapsed.as_nanos() as f64 / count as f64,
            found
        );
        return;
    }
    if mode == "exports" {
        for export in index.exports() {
            println!(
                "{:08x}\t{:?}\t{}",
                export.va.0,
                export.kind,
                String::from_utf8_lossy(export.name)
            );
        }
        return;
    }

    let resident_kib = std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|text| {
            text.lines()
                .find(|line| line.starts_with("VmHWM:"))
                .and_then(|line| line.split_whitespace().nth(1))
                .and_then(|value| value.parse::<u64>().ok())
        })
        .unwrap_or(0);
    let export_starts = index
        .starts()
        .iter()
        .filter(|start| start.evidence.contains(StartEvidence::EXPORT))
        .count();
    let export_unknown_starts = index
        .starts()
        .iter()
        .filter(|start| start.evidence.contains(StartEvidence::EXPORT_UNKNOWN))
        .count();
    let section_start_starts = index
        .starts()
        .iter()
        .filter(|start| start.evidence.contains(StartEvidence::SECTION_START))
        .count();
    let data_exports = index
        .exports()
        .iter()
        .filter(|export| export.kind == bpl_xref::ExportKind::Data)
        .count();
    let published_starts = index
        .starts()
        .iter()
        .filter(|start| start.evidence.contains(StartEvidence::PUBLISHED_METHOD))
        .count();
    let vmt_starts = index
        .starts()
        .iter()
        .filter(|start| start.evidence.contains(StartEvidence::VMT_SLOT))
        .count();
    let call_starts = index
        .starts()
        .iter()
        .filter(|start| start.evidence.contains(StartEvidence::DIRECT_CALL))
        .count();
    let prologue_starts = index
        .starts()
        .iter()
        .filter(|start| start.evidence.contains(StartEvidence::PROLOGUE))
        .count();
    let candidates = index.candidates();
    let state = index.state();
    println!(
        "{{\"file\":\"{}\",\"starts\":{},\"metadata\":{},\"candidates\":{},\"export_starts\":{},\"export_unknown_starts\":{},\"section_start_starts\":{},\"data_exports\":{},\"published_starts\":{},\"vmt_starts\":{},\"call_starts\":{},\"prologue_starts\":{},\"exports\":{},\"classes\":{},\"export_state\":\"{}\",\"import_state\":\"{}\",\"class_source\":\"{:?}\",\"relocation_state\":\"{}\",\"published_absent\":{},\"published_complete\":{},\"published_partial\":{},\"published_invalid\":{},\"vmt_without_end\":{},\"target_import_slot\":{},\"target_unbacked\":{},\"target_outside\":{},\"scan_sections\":{},\"scan_truncated\":{},\"scan_unreadable\":{},\"scan_bytes\":{},\"direct_calls\":{},\"prologues\":{},\"accepted\":{},\"outside_code\":{},\"unbacked_code\":{},\"import_slot\":{},\"unaligned\":{},\"no_file_byte\":{},\"no_room_before\":{},\"cross_region\":{},\"section_start\":{},\"no_boundary\":{},\"elapsed_ns\":{},\"resident_kib\":{},\"budget_memory\":{},\"budget_work\":{},\"memory_after_exports\":{},\"memory_after_classes\":{},\"memory_after_index\":{},\"ir\":{{{}}}}}",
        path.display(),
        index.starts().len(),
        index.metadata_starts().count(),
        index.candidate_starts().count(),
        export_starts,
        export_unknown_starts,
        section_start_starts,
        data_exports,
        published_starts,
        vmt_starts,
        call_starts,
        prologue_starts,
        index.exports().len(),
        classes.classes().len(),
        state.export_state.as_str(),
        state.import_state.as_str(),
        state.class_source,
        state.relocation_state.as_str(),
        state.published_methods.absent,
        state.published_methods.complete,
        state.published_methods.partial,
        state.published_methods.invalid,
        state.vmt_without_end,
        state.export_targets.import_slot
            + state.published_targets.import_slot
            + state.vmt_targets.import_slot,
        state.export_targets.unbacked_code
            + state.published_targets.unbacked_code
            + state.vmt_targets.unbacked_code,
        state.export_targets.outside_code
            + state.published_targets.outside_code
            + state.vmt_targets.outside_code,
        state.scan.sections,
        state.scan.truncated_sections,
        state.scan.unreadable_sections,
        state.scan.bytes,
        candidates.direct_calls,
        candidates.prologues,
        candidates.accepted,
        candidates.outside_code,
        candidates.unbacked_code,
        candidates.import_slot,
        candidates.unaligned,
        candidates.no_file_byte,
        candidates.no_room_before,
        candidates.cross_region,
        candidates.section_start,
        candidates.no_boundary,
        elapsed.as_nanos(),
        resident_kib,
        budget.used().memory_bytes,
        budget.used().work,
        after_exports,
        after_classes,
        after_index,
        ir_sizes()
            .into_iter()
            .map(|(name, bytes)| format!("\"{name}\":{bytes}"))
            .collect::<Vec<_>>()
            .join(",")
    );
}
