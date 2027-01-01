//! Measurements of the local dataflow. Not a public command.
//!
//! `dataflow_probe FILE LABEL [SAMPLE]` builds the flow of every indexed
//! start (one in `SAMPLE`) with `FlowOptions::LOCATE` through the cache, under
//! the session limits of the commands, and analyses each flow with
//! `ConservativeEffects` in a second session without quotas, so the cost of
//! the analysis is measured apart from the quotas of construction. Each flow
//! is also audited (visit orders, idempotence, monotonicity) without
//! ceilings. It prints one JSON summary to stdout, with `LABEL` as the only
//! name of the file, and one CSV line per flow to `BPL_XREF_LINES` when set.
//!
//! `BPL_XREF_MEMORY_LIMIT`, `BPL_XREF_WORK_LIMIT` and
//! `BPL_XREF_CFG_SESSION_WORK` replace the limits of the first session, for
//! the measurements under a larger budget.
//!
//! With `BPL_XREF_EFFECTS=abi` the calls take the effects of `abi`, prepared
//! before each analysis in a third session without work quotas, whose cost
//! is reported apart. Each line also counts the calls of an exact flow and
//! those with a known ESP before and after the call, read by
//! `Solution::state_before` outside the measured work.

use std::collections::BTreeMap;
use std::env;
use std::io::Write;
use std::path::Path;

use bpl_xref::abi::EffectCache;
use bpl_xref::cfg::{CfgBudget, CfgLimits, CfgResource, FlowCache, FlowOptions, FlowStatus};
use bpl_xref::code_index::CodeIndex;
use bpl_xref::dataflow::{
    self, ConservativeEffects, DataflowOptions, DataflowResult, DegradeCause, FlowEvidence,
    Hypothesis, Preservation, StackDelta, VisitOrder,
};
use bpl_xref::locate::Exhaustion;
use bpl_xref::{Budget, ClassIndex, ExportTable, ImageBytes, ImportTable, Limits, PeView, Va};

fn env_u64(name: &str) -> Option<u64> {
    env::var(name).ok().and_then(|value| value.parse().ok())
}

fn cause_name(cause: DegradeCause) -> String {
    match cause {
        DegradeCause::Flow(weakness) => {
            let name = format!("{weakness:?}");
            format!("flow-{}", name.split([' ', '{', '(']).next().unwrap_or(""))
        }
        DegradeCause::Profile => "profile".into(),
        DegradeCause::FrameOrphans => "frame-orphans".into(),
        DegradeCause::Traps => "traps".into(),
        DegradeCause::FarBranch => "far-branch".into(),
        DegradeCause::FrameLinkedByCall => "frame-linked-by-call".into(),
        DegradeCause::StackConflict => "stack-conflict".into(),
        DegradeCause::ReturnsElsewhere => "returns-elsewhere".into(),
        DegradeCause::ReturnKept => "return-kept".into(),
        DegradeCause::FrameLost => "frame-lost".into(),
        DegradeCause::CalledByRegister => "called-by-register".into(),
        DegradeCause::HandlerReplaced(_) => "handler-replaced".into(),
    }
}

fn exhaustion_name(exhaustion: Exhaustion) -> String {
    match exhaustion {
        Exhaustion::Cfg(CfgResource::Dataflow) => "dataflow-ceiling".into(),
        Exhaustion::Cfg(resource) => format!("cfg-{resource:?}"),
        other => format!("{other:?}"),
    }
}

fn main() {
    let mut args = env::args().skip(1);
    let (Some(path), Some(label)) = (args.next(), args.next()) else {
        eprintln!("usage: dataflow_probe FILE LABEL [SAMPLE]");
        std::process::exit(2);
    };
    let sample: usize = args
        .next()
        .and_then(|value| value.parse().ok())
        .unwrap_or(1)
        .max(1);
    let path = Path::new(&path);
    let size = std::fs::metadata(path).unwrap().len();
    let mut limits = Limits::for_inputs([size]).unwrap();
    if let Some(value) = env_u64("BPL_XREF_MEMORY_LIMIT") {
        limits.memory_bytes = value;
    }
    if let Some(value) = env_u64("BPL_XREF_WORK_LIMIT") {
        limits.work = value;
    }
    let mut budget = Budget::new(limits);
    let bytes = ImageBytes::open(path, &mut budget).unwrap();
    let image = PeView::parse(bytes.as_slice(), &mut budget).unwrap();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let classes = ClassIndex::discover(&image, &mut budget).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    let mut cfg_limits = CfgLimits::for_budget(&budget, u64::from(image.image_size()));
    if let Some(value) = env_u64("BPL_XREF_CFG_SESSION_WORK") {
        cfg_limits.session_work = value;
    }
    let session_limit = cfg_limits.session_work;
    let mut cfg = CfgBudget::new(&mut budget, cfg_limits);
    let mut cache = FlowCache::new();
    // The second session has no quota of its own. The ceilings of each flow
    // still apply.
    let mut free_parent = Budget::new(Limits {
        file_bytes: 0,
        read_bytes: 0,
        memory_bytes: 1 << 40,
        work: 1 << 62,
    });
    let mut free = CfgBudget::new(
        &mut free_parent,
        CfgLimits {
            session_work: 1 << 62,
            flow_work: 1 << 62,
            cache_live_bytes: 1 << 38,
            temp_live_bytes: 1 << 38,
            total_live_bytes: 1 << 39,
            single_flow_bytes: 1 << 36,
            redecode_work: 1 << 62,
        },
    );
    // `abi` prepares the effects in a third session without quotas of work, `abi-limits` in
    // one with the limits of the commands, as the caller session has
    let mode = env::var("BPL_XREF_EFFECTS").unwrap_or_default();
    let limited = mode == "abi-limits";
    let abi = mode == "abi" || limited;
    let mut effects_parent = Budget::new(if limited {
        limits
    } else {
        Limits {
            file_bytes: 0,
            read_bytes: 0,
            memory_bytes: 1 << 40,
            work: 1 << 62,
        }
    });
    let mut effects_cfg = CfgBudget::new(
        &mut effects_parent,
        if limited {
            cfg_limits
        } else {
            CfgLimits {
                session_work: 1 << 62,
                flow_work: 1 << 62,
                cache_live_bytes: 1 << 28,
                temp_live_bytes: 1 << 34,
                total_live_bytes: 1 << 35,
                single_flow_bytes: 1 << 28,
                redecode_work: 1 << 62,
            }
        },
    );
    let mut effects_flows = FlowCache::new();
    let mut effects = EffectCache::new();
    let mut lines = env::var("BPL_XREF_LINES")
        .ok()
        .map(|path| std::io::BufWriter::new(std::fs::File::create(path).unwrap()));
    if let Some(lines) = &mut lines {
        writeln!(
            lines,
            "class,detail,instr,blocks,edges,steps,visits,max_visits,joins,work,decode_work,\
             state_bytes,audit_steps,audit_max_visits,order_div,mono_checks,mono_viol,\
             idempotent,hypotheses,frame_orphans,traps,unreached,calls,esp_before_call,\
             esp_after_call,unknown_returns,unknown_entries,p1_steps,p1_visits,\
             p1_max_visits,p1_joins,p1_work,key_work,found_keys,keys,loop_heads,sets,\
             peak_bytes,points,esp_unknown,esp_any,escaped,frame_accesses,outside_keys,\
             values,abi_values,alpha_losses,finally_frames,start"
        )
        .unwrap();
    }
    let starts: Vec<Va> = index.starts().iter().map(|start| start.va).collect();
    let mut classes: BTreeMap<String, u64> = BTreeMap::new();
    let mut hypotheses = [0u64; Hypothesis::ALL.len()];
    let mut needs_return = 0u64;
    let mut flows = 0u64;
    let mut failed = 0u64;
    let mut order_divergences = 0u64;
    let mut monotone_violations = 0u64;
    let mut not_idempotent = 0u64;
    let mut preservation = [0u64; 5];
    let mut audited = 0u64;
    let mut sound_flows = 0u64;
    let mut orphan_flows = 0u64;
    let mut trap_flows = 0u64;
    let mut dataflow_work = 0u64;
    let mut decode_work = 0u64;
    for (position, &start) in starts.iter().enumerate() {
        if position % sample != 0 {
            continue;
        }
        let Ok(flow) = cache.get(
            &image,
            &index,
            &imports,
            start,
            FlowOptions::LOCATE,
            &mut cfg,
        ) else {
            failed += 1;
            continue;
        };
        if matches!(flow.status, FlowStatus::Failed(_)) || flow.blocks.is_empty() {
            failed += 1;
            continue;
        }
        flows += 1;
        // Flows exact under the rule of every claim, and what of them the
        // dataflow loses by frame orphans and by traps.
        if bpl_xref::claim::flow_doubt(flow).is_none() {
            sound_flows += 1;
            orphan_flows += u64::from(flow.metrics.frame_orphans > 0);
            trap_flows += u64::from(flow.metrics.frame_orphans == 0 && flow.metrics.traps > 0);
        }
        let evidence = dataflow::flow_evidence(flow);
        if abi {
            effects
                .prepare(
                    &image,
                    &index,
                    &exports,
                    &imports,
                    &mut effects_flows,
                    &mut effects_cfg,
                    &flow.calls,
                )
                .unwrap();
            let stubs: Vec<_> = EffectCache::handler_stubs(flow).collect();
            effects
                .prepare_handlers(&image, &mut effects_cfg, &stubs)
                .unwrap();
        }
        let before = (free.stats().dataflow_work, free.redecode_work());
        let options = DataflowOptions {
            diagnostics: true,
            order: VisitOrder::ReversePostorder,
        };
        let (result, census) = if abi {
            effects.analyse_census(&mut free, &image, flow, options)
        } else {
            dataflow::analyse_census(&mut free, &image, flow, &ConservativeEffects, options)
        }
        .unwrap();
        dataflow_work += free.stats().dataflow_work - before.0;
        decode_work += free.redecode_work() - before.1;
        let (class, detail) = match &result {
            DataflowResult::Exact(_) => ("exact", String::new()),
            DataflowResult::Degraded { cause, .. } => ("degraded", cause_name(*cause)),
            DataflowResult::Incomplete(exhaustion) => ("incomplete", exhaustion_name(*exhaustion)),
        };
        *classes.entry(format!("{class}:{detail}")).or_default() += 1;
        if let DataflowResult::Exact(solution) = &result {
            for (at, hypothesis) in Hypothesis::ALL.iter().enumerate() {
                hypotheses[at] += u64::from(solution.hypotheses().contains(*hypothesis));
            }
            needs_return += u64::from(solution.metrics().needs_return_blocks > 0);
        }
        // The audit runs on every flow the evidence lets the dataflow read,
        // and on the diagnostics, without ceilings.
        let audit = match evidence {
            FlowEvidence::Incomplete(_) => None,
            _ if abi => effects
                .audit(&mut free, &image, flow, 0x9e37_79b9 ^ position as u64)
                .unwrap(),
            _ => dataflow::audit(
                &mut free,
                &image,
                flow,
                &ConservativeEffects,
                0x9e37_79b9 ^ position as u64,
            )
            .unwrap(),
        };
        if let Some(audit) = audit {
            audited += 1;
            order_divergences += u64::from(audit.order_divergences);
            monotone_violations += audit.monotone_violations;
            not_idempotent += u64::from(!audit.idempotent);
        }
        // ESP before and after each call of an exact flow, outside the measured work.
        let (mut esp_before, mut esp_after) = (0u64, 0u64);
        if let DataflowResult::Exact(solution) = &result {
            let base = image.image_base().0;
            for call in &flow.calls {
                if abi {
                    // EBX, ESI, EDI and EBP at every call of an exact flow
                    for field in effects.effect_of(flow, call).unwrap().fields.preserved {
                        preservation[match field.value {
                            Some(Preservation::Measured) => 0,
                            Some(Preservation::BodyProven) => 1,
                            Some(Preservation::BodyProvenUnderAbi) => 2,
                            Some(Preservation::Assumed) => 3,
                            None => 4,
                        }] += 1;
                    }
                }
                let view = solution
                    .state_before(&mut free, &image, flow, Va(base + u64::from(call.site_rva)))
                    .unwrap();
                if !view.reached() || !view.reg(dataflow::ESP).is_atom() {
                    continue;
                }
                esp_before += 1;
                let stack = if abi {
                    effects.effect_of(flow, call).unwrap().summary().stack
                } else {
                    ConservativeEffects::SUMMARY.stack
                };
                esp_after += u64::from(stack != StackDelta::Unknown);
            }
        }
        if let Some(lines) = &mut lines {
            let metrics = result.solution().map(|solution| *solution.metrics());
            let instructions: u64 = flow
                .blocks
                .iter()
                .map(|block| u64::from(block.instruction_count))
                .sum();
            let m = metrics.unwrap_or_default();
            let a = audit.unwrap_or_default();
            let c = census.unwrap_or_default();
            let p = m.phases;
            let finally_frames = flow
                .exception_frames
                .iter()
                .filter(|frame| frame.kind == bpl_xref::cfg::FrameKind::Finally)
                .count();
            writeln!(
                lines,
                "{class},{detail},{instructions},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},\
                 {},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{:#x}",
                flow.blocks.len(),
                flow.edges.len(),
                m.counts.steps,
                m.counts.block_visits,
                m.counts.max_block_visits,
                m.counts.joins,
                m.work,
                m.decode_work,
                m.state_bytes,
                a.counts.steps,
                a.counts.max_block_visits,
                a.order_divergences,
                a.monotone_checks,
                a.monotone_violations,
                u8::from(audit.is_none_or(|audit| audit.idempotent)),
                result.solution().map_or(0, |solution| solution.hypotheses().len()),
                flow.metrics.frame_orphans,
                flow.metrics.traps,
                m.unreached_blocks,
                if result.facts().is_some() { flow.calls.len() } else { 0 },
                esp_before,
                esp_after,
                m.stack.unknown_returns,
                m.stack.unknown_entries,
                p.first.steps,
                p.first.block_visits,
                p.first.max_block_visits,
                p.first.joins,
                p.first.work,
                p.key_work,
                p.found_keys,
                p.keys,
                p.loop_heads,
                p.sets,
                p.peak_bytes,
                c.points,
                c.esp_unknown,
                c.esp_any,
                c.escaped,
                c.frame_accesses,
                c.outside_keys,
                c.values,
                c.abi_values,
                c.alpha_losses,
                finally_frames,
                start.0 - image.image_base().0,
            )
            .unwrap();
        }
    }
    let prepared = effects.stats();
    let effects_refused = effects
        .refused()
        .map_or(String::from("null"), |cause| format!("\"{cause:?}\""));
    let effects_work = (
        effects_cfg.session_work(),
        effects_cfg.redecode_work(),
        effects_cfg.stats().construction_work,
    );
    drop(effects_flows);
    drop(effects_cfg);
    let effects_parent_work = effects_parent.used().work;
    let stats = cfg.stats();
    let classes: Vec<String> = classes
        .iter()
        .map(|(class, count)| format!("\"{class}\":{count}"))
        .collect();
    let hypotheses = Hypothesis::ALL.iter().zip(hypotheses);
    let hypotheses: Vec<String> = hypotheses
        .map(|(hypothesis, count)| format!("\"{}\":{count}", hypothesis.as_str()))
        .collect();
    println!(
        "{{\"file\":\"{label}\",\"sample\":{sample},\"starts\":{},\"flows\":{flows},\
         \"failed\":{failed},\"classes\":{{{}}},\"audited\":{audited},\
         \"order_divergences\":{order_divergences},\"monotone_violations\":{monotone_violations},\
         \"not_idempotent\":{not_idempotent},\"sound_flows\":{sound_flows},\
         \"frame_orphan_flows\":{orphan_flows},\"trap_flows\":{trap_flows},\
         \"hypotheses\":{{{}}},\"needs_return\":{needs_return},\
         \"dataflow_work\":{dataflow_work},\"decode_work\":{decode_work},\
         \"construction_session_work\":{},\"session_limit\":{session_limit},\
         \"construction_work\":{},\"effects\":\"{}\",\"effect_targets\":{},\
         \"effect_flows\":{},\"effects_session_work\":{},\"effects_redecode\":{},\
         \"effects_construction\":{},\"effects_parent_work\":{effects_parent_work},\
         \"effects_refused\":{effects_refused},\"preservation\":{{\"measured\":{},         \"body-proven\":{},\"body-under-abi\":{},\"assumed\":{},\"destroyed\":{}}},\
         \"measured_body\":{{\"proven\":{},\"unproven\":{},\"disagree\":{},         \"without_body\":{},\"exhausted\":{}}}}}",
        starts.len(),
        classes.join(","),
        hypotheses.join(","),
        cfg.session_work(),
        stats.construction_work,
        if limited {
            "abi-limits"
        } else if abi {
            "abi"
        } else {
            "conservative"
        },
        prepared.targets,
        prepared.flows,
        effects_work.0,
        effects_work.1,
        effects_work.2,
        preservation[0],
        preservation[1],
        preservation[2],
        preservation[3],
        preservation[4],
        prepared.measured_body_proven,
        prepared.measured_body_unproven,
        prepared.measured_body_disagree,
        prepared.measured_without_body,
        prepared.measured_body_exhausted,
    );
}
