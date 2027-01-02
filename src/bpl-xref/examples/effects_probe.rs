//! Measurements of the call effects of `abi`. Not a public command. Prints counts only, never
//! names other than those of the RTL helpers.
//!
//! `effects_probe FILE LABEL` builds the flow of every indexed start with
//! `FlowOptions::LOCATE` under the session limits of the commands, as the dataflow probe does,
//! and prepares the effects of its calls in a session of their own, then counts per call site
//! the source of the stack and of the flow and the causes of the default. It also reads every
//! exported function with a decorated name, compares the stack of the name with the body, and
//! settles the reading of Self. The session of the effects has the limits of the commands, or
//! no quota with `BPL_XREF_EFFECTS_FREE=1`. One JSON summary goes to stdout.
//!
//! `effects_probe FILE LABEL table` measures the `@System@@` helpers exported by FILE by the
//! rules of `abi::rtl_table` and prints one line per helper (name, span, SHA-256 of the span,
//! bytes removed, kept and unrestored registers) or the reason it gives no row.

use std::collections::BTreeMap;
use std::env;
use std::path::Path;

use bpl_xref::abi::{
    BodyInfo, CallEffect, EffectCache, EffectEvidence, NameInfo, SelfKind, SigCompleteness,
    StackKnowledge, TableInfo, Target, read_body, rtl_table, settle_self, signature,
};
use bpl_xref::cfg::{CallKind, CfgBudget, CfgLimits, FlowCache, FlowOptions, FlowStatus};
use bpl_xref::code_index::CodeIndex;
use bpl_xref::dataflow::{CallFlow, StackDelta};
use bpl_xref::{
    Budget, ClassIndex, ExportKind, ExportTable, ImageBytes, ImportTable, Limits, PeView, Va,
};

fn env_u64(name: &str) -> Option<u64> {
    env::var(name).ok().and_then(|value| value.parse().ok())
}

fn free_limits() -> CfgLimits {
    CfgLimits {
        session_work: 1 << 62,
        flow_work: 1 << 62,
        cache_live_bytes: 1 << 31,
        temp_live_bytes: 1 << 34,
        total_live_bytes: 1 << 35,
        single_flow_bytes: 1 << 31,
        redecode_work: 1 << 62,
    }
}

fn free_parent() -> Budget {
    Budget::new(Limits {
        file_bytes: 0,
        read_bytes: 0,
        memory_bytes: 1 << 40,
        work: 1 << 62,
    })
}

fn source(evidence: EffectEvidence) -> &'static str {
    match evidence {
        EffectEvidence::RtlTable { .. } => "table",
        EffectEvidence::BodyProven => "body",
        EffectEvidence::DecoratedName(_) => "name",
        EffectEvidence::AbiAssumed => "convention",
        EffectEvidence::BodyUnderAbi => "body-under-abi",
        EffectEvidence::Unknown => "unknown",
    }
}

/// Why the stack of an effect is unknown.
fn stack_cause(effect: &CallEffect) -> String {
    if let Some(exhaustion) = effect.refused {
        return format!("quota-{exhaustion:?}");
    }
    let name = match effect.name {
        NameInfo::None => "no-name",
        NameInfo::Ordinal => "ordinal",
        NameInfo::Bound => "name-bound",
        NameInfo::Signature { helper: true, .. } => "rtl-helper-name",
        NameInfo::Signature {
            completeness: SigCompleteness::Complete,
            stack: StackKnowledge::Range { .. },
            ..
        } => "name-range",
        NameInfo::Signature {
            completeness: SigCompleteness::Complete,
            ..
        } => "name-unknown-stack",
        NameInfo::Signature { completeness, .. } => match completeness {
            SigCompleteness::Truncated => "name-truncated",
            SigCompleteness::Malformed => "name-malformed",
            _ => "name-not-function",
        },
    };
    let body = match effect.body {
        BodyInfo::NotLocal => String::from("import"),
        BodyInfo::Thunk => String::from("thunk"),
        BodyInfo::InvalidStart => String::from("invalid-start"),
        BodyInfo::Refused(refusal) => {
            let text = format!("{refusal:?}");
            text.split([' ', '{', '('])
                .take(2)
                .collect::<Vec<_>>()
                .join("-")
        }
        BodyInfo::Facts(facts) if facts.pops_conflict => String::from("body-rets-disagree"),
        BodyInfo::Facts(facts) if facts.returns == 0 => String::from("body-no-ret"),
        BodyInfo::Facts(facts) if facts.tails > 0 => String::from("body-tail"),
        BodyInfo::Facts(_) => String::from("body-other"),
    };
    let table = match effect.table {
        TableInfo::Unverified(_) => "+row-unverified",
        TableInfo::OtherVersion(_) => "+row-other-version",
        _ => "",
    };
    format!("{body}/{name}{table}")
}

fn bump(counts: &mut BTreeMap<String, u64>, key: impl Into<String>) {
    *counts.entry(key.into()).or_default() += 1;
}

fn json(counts: &BTreeMap<String, u64>) -> String {
    let items: Vec<String> = counts
        .iter()
        .map(|(key, value)| format!("\"{key}\":{value}"))
        .collect();
    format!("{{{}}}", items.join(","))
}

fn main() {
    let mut args = env::args().skip(1);
    let (Some(path), Some(label)) = (args.next(), args.next()) else {
        eprintln!("usage: effects_probe FILE LABEL [table]");
        std::process::exit(2);
    };
    let table_mode = args.next().as_deref() == Some("table");
    let path = Path::new(&path);
    let size = std::fs::metadata(path).unwrap().len();
    let limits = Limits::for_inputs([size]).unwrap();
    let mut budget = Budget::new(limits);
    let bytes = ImageBytes::open(path, &mut budget).unwrap();
    let image = PeView::parse(bytes.as_slice(), &mut budget).unwrap();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let classes = ClassIndex::discover(&image, &mut budget).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    if table_mode {
        table(&image, &index, &imports);
        return;
    }
    let cfg_limits = CfgLimits::for_budget(&budget, u64::from(image.image_size()));
    let mut cfg = CfgBudget::new(&mut budget, cfg_limits);
    let mut cache = FlowCache::new();
    let free = env::var("BPL_XREF_EFFECTS_FREE").is_ok_and(|value| value == "1");
    let mut effects_parent = if free {
        free_parent()
    } else {
        Budget::new(Limits::for_inputs([size]).unwrap())
    };
    let effects_limits = if free {
        free_limits()
    } else {
        CfgLimits::for_budget(&effects_parent, u64::from(image.image_size()))
    };
    let effects_session_limit = effects_limits.session_work;
    let mut effects_cfg = CfgBudget::new(&mut effects_parent, effects_limits);
    let mut effects_flows = FlowCache::new();
    let mut effects = EffectCache::new();
    let mut sites: BTreeMap<String, u64> = BTreeMap::new();
    let mut causes: BTreeMap<String, u64> = BTreeMap::new();
    let mut flows = 0u64;
    let mut exact_callers = 0u64;
    let mut calls = 0u64;
    let starts: Vec<Va> = index.starts().iter().map(|start| start.va).collect();
    let sample = env_u64("BPL_XREF_SAMPLE").unwrap_or(1).max(1) as usize;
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
            continue;
        };
        if matches!(flow.status, FlowStatus::Failed(_)) || flow.blocks.is_empty() {
            continue;
        }
        flows += 1;
        let exact =
            bpl_xref::dataflow::flow_evidence(flow) == bpl_xref::dataflow::FlowEvidence::Exact;
        exact_callers += u64::from(exact);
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
        for call in &flow.calls {
            calls += 1;
            let effect = effects.effect_of(flow, call).unwrap();

            let kind = match (call.kind, effect.target, effect.body) {
                (CallKind::Local, Target::Local(_), BodyInfo::Thunk) => "thunk",
                (CallKind::Local, _, _) => "local",
                (CallKind::ImportUnambiguous, _, _) => "import",
                (CallKind::ImportAmbiguous, _, _) => "import-ambiguous",
                (CallKind::Unresolved(_), _, _) => "unresolved",
            };
            let scope = if exact { "exact" } else { "any" };
            let stack = match effect.fields.stack.value {
                StackDelta::CalleePops(_) => source(effect.fields.stack.source),
                StackDelta::Unknown | StackDelta::LinksFrame => "unknown",
            };
            for scope in ["all", scope] {
                if scope == "any" {
                    continue;
                }
                bump(&mut sites, format!("{scope}.{kind}.stack.{stack}"));
                bump(&mut sites, format!("{scope}.{kind}"));
                if effect.fields.flow.value == CallFlow::NoReturn {
                    bump(&mut sites, format!("{scope}.{kind}.flow.no-return"));
                }
                let measured = effect
                    .fields
                    .preserved
                    .iter()
                    .filter(|field| field.value == Some(bpl_xref::dataflow::Preservation::Measured))
                    .count();
                if measured > 0 {
                    bump(&mut sites, format!("{scope}.{kind}.preserved-measured"));
                }
                if effect
                    .fields
                    .preserved
                    .iter()
                    .any(|field| field.value.is_none())
                {
                    bump(&mut sites, format!("{scope}.{kind}.saved-destroyed"));
                }
                if let TableInfo::Applied(_) = effect.table {
                    bump(&mut sites, format!("{scope}.{kind}.table-applied"));
                }
                if let TableInfo::Unverified(_) = effect.table {
                    bump(&mut sites, format!("{scope}.{kind}.table-unverified"));
                }
                if let TableInfo::OtherVersion(_) = effect.table {
                    bump(&mut sites, format!("{scope}.{kind}.table-other-version"));
                }
                if effect.conflicts.0 != 0 {
                    bump(
                        &mut sites,
                        format!("{scope}.{kind}.conflict.{}", effect.conflicts.0),
                    );
                }
                if stack == "unknown"
                    && matches!(call.kind, CallKind::Local | CallKind::ImportUnambiguous)
                {
                    bump(
                        &mut causes,
                        format!("{scope}.{kind}.{}", stack_cause(&effect)),
                    );
                }
            }
        }
    }
    let prepare_stats = effects.stats();
    let version = effects.version().map_or(String::from("null"), |version| {
        format!(
            "{{\"borland_stamp\":{},\"delphi5_exports\":{},\"later_exports\":{},\"delphi5\":{}}}",
            version.borland_stamp,
            version.delphi5_exports,
            version.later_exports,
            version.delphi5()
        )
    });
    let effects_session_work = effects_cfg.session_work();
    let effects_redecode = effects_cfg.redecode_work();
    let effects_construction = effects_cfg.stats().construction_work;
    drop(effects_flows);
    drop(effects_cfg);
    let effects_parent_work = effects_parent.used().work;
    let refused = effects
        .refused()
        .map(|exhaustion| format!("{exhaustion:?}"));
    // The stack of the name of each exported function against its body, and the reading of Self.
    let mut free_budget = free_parent();
    let mut free_cfg = CfgBudget::new(&mut free_budget, free_limits());
    let mut free_flows = FlowCache::new();
    let mut names: BTreeMap<String, u64> = BTreeMap::new();
    let functions: Vec<_> = index
        .exports()
        .iter()
        .filter(|export| export.kind == ExportKind::Function && export.name.starts_with(b"@"))
        .map(|export| (export.va, export.name))
        .collect();
    for (va, name) in functions {
        let Ok(sig) = signature(name, free_cfg.parent_mut()) else {
            bump(&mut names, "stop");
            continue;
        };
        let Ok(flow) = free_flows.get(
            &image,
            &index,
            &imports,
            va,
            FlowOptions::LOCATE,
            &mut free_cfg,
        ) else {
            bump(&mut names, "flow-error");
            continue;
        };
        let facts = match read_body(&mut free_cfg, &image, flow).unwrap() {
            Ok(facts) => facts,
            Err(refusal) => {
                let text = format!("{refusal:?}");
                bump(
                    &mut names,
                    format!(
                        "body-refused.{}",
                        text.split([' ', '{', '(']).next().unwrap_or("")
                    ),
                );
                continue;
            }
        };
        bump(&mut names, "body-exact");
        if facts.no_return {
            bump(&mut names, "body-no-return");
        }
        if facts.returns == 0 && !facts.no_return {
            bump(&mut names, "body-no-ret-not-proven");
        }
        if facts.unrestored.0 != 0 {
            bump(&mut names, "body-unrestored-saved");
        }
        if facts.pops_conflict {
            bump(&mut names, "body-rets-disagree");
        }
        let Some(pops) = facts.pops else {
            continue;
        };
        bump(&mut names, "body-pops");
        if sig.completeness() != SigCompleteness::Complete {
            bump(&mut names, format!("pops.name-{:?}", sig.completeness()));
            continue;
        }
        let verdict = match sig.stack() {
            StackKnowledge::Exact(dwords) if u32::from(dwords) * 4 == u32::from(pops) => "equal",
            StackKnowledge::Exact(dwords) if u32::from(dwords) * 4 < u32::from(pops) => "body-more",
            StackKnowledge::Exact(_) => "body-less",
            StackKnowledge::Range { min, max }
                if (u32::from(min) * 4..=u32::from(max) * 4).contains(&u32::from(pops)) =>
            {
                "in-range"
            }
            StackKnowledge::Range { .. } => "outside-range",
            StackKnowledge::Unknown => "name-unknown",
        };
        bump(&mut names, format!("pops.{verdict}"));

        if sig.self_kind() == SelfKind::Ambiguous && sig.components() >= 3 {
            let settled = settle_self(&sig, name, pops, free_cfg.parent_mut()).unwrap();
            bump(&mut names, format!("self.{:?}->{settled:?}", sig.marker()));
        }
    }
    let rows_applied = sites
        .iter()
        .filter(|(key, _)| key.starts_with("all.") && key.ends_with(".table-applied"))
        .map(|(_, count)| count)
        .sum::<u64>();
    println!(
        "{{\"file\":\"{label}\",\"free\":{free},\"flows\":{flows},\"exact_callers\":{exact_callers},\
         \"calls\":{calls},\"sites\":{},\"unknown_stack_causes\":{},\"exports\":{},\
         \"targets\":{},\"target_flows\":{},\"bodies\":{},\"names\":{},\"rows_checked\":{},\
         \"rows_applied_sites\":{rows_applied},\"cache_bytes\":{},\"refused\":{},\
         \"effects_session_work\":{effects_session_work},\
         \"effects_session_limit\":{effects_session_limit},\
         \"effects_redecode\":{effects_redecode},\"effects_construction\":{effects_construction},\
         \"effects_parent_work\":{effects_parent_work},\"caller_session_work\":{},\
         \"version\":{version}}}",
        json(&sites),
        json(&causes),
        json(&names),
        prepare_stats.targets,
        prepare_stats.flows,
        prepare_stats.bodies,
        prepare_stats.names,
        prepare_stats.rows_checked,
        prepare_stats.bytes,
        refused.map_or(String::from("null"), |text| format!("\"{text}\"")),
        cfg.session_work(),
    );
}

/// Measures every `@System@@` helper the image exports.
fn table<'a>(image: &'a PeView<'a>, index: &CodeIndex<'a>, imports: &ImportTable<'a>) {
    let mut parent = free_parent();
    let mut cfg = CfgBudget::new(&mut parent, free_limits());
    let mut flows = FlowCache::new();
    let helpers: Vec<_> = index
        .exports()
        .iter()
        .filter(|export| export.name.starts_with(b"@System@@"))
        .map(|export| (export.va, export.name))
        .collect();
    for (va, name) in helpers {
        let text = String::from_utf8_lossy(name);
        let flow = match flows.get(image, index, imports, va, FlowOptions::LOCATE, &mut cfg) {
            Ok(flow) => flow,
            Err(error) => {
                println!("{text} none flow-{error:?}");
                continue;
            }
        };
        let evidence = format!("{:?}", bpl_xref::dataflow::flow_evidence(flow));
        let shape = match read_body(&mut cfg, image, flow).unwrap() {
            Ok(facts) => format!(
                "returns={} tails={} disagree={} no_return={}",
                facts.returns, facts.tails, facts.pops_conflict, facts.no_return
            ),
            Err(_) => String::from("returns=? tails=?"),
        };
        match rtl_table::measure(&mut cfg, image, flow).unwrap() {
            Ok(row) => {
                let digest: String = row
                    .digest
                    .iter()
                    .map(|byte| format!("{byte:02x}"))
                    .collect();
                println!(
                    "{text} row span={} digest={digest} pops={:?} kept={:x} unrestored={:x} \
                     calls={} evidence={} {shape}",
                    row.span,
                    row.pops,
                    row.kept,
                    row.unrestored,
                    flow.calls.len(),
                    evidence.split([' ', '{', '(']).next().unwrap_or(""),
                );
            }
            Err(reason) => println!("{text} none {reason:?} evidence={evidence}"),
        }
    }
}
