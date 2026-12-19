//! Measurements of the value queries. Not a public command.
//!
//! `values_probe FILE LABEL MODE [SAMPLE]` asks, for every indexed start
//! (one in `SAMPLE`), the ESP before each block and before and after each
//! call of its flow, through `Analysis::values` in one session. The points
//! come from the flows of a separate session without quotas, outside the
//! measured work. `MODE` is `integral`, a session without quotas, or
//! `limits`, the limits of the commands. The queries go in chunks of whole
//! functions, in the order of the starts.
//!
//! It prints one JSON summary to stdout, with `LABEL` as the only name of the
//! file, and one CSV line per function to `BPL_XREF_LINES` when set, with a
//! digest of its proven answers, so that two runs can be compared. With
//! `BPL_XREF_CHECK_BODIES=1` every body that the analysis of its own function
//! kept is compared with `read_body` over the flow of the separate session.
//! `BPL_XREF_MEMORY_LIMIT` replaces the memory of the parent budget of the
//! measured session, which also holds the queries and their answers. Once
//! the parent refuses a query, every later function counts as refused.
//! `BPL_XREF_SESSION_LIMITS`, the seven fields of `CfgLimits` separated by
//! commas, replaces the limits that the session would derive from the parent,
//! so a run with more parent memory can keep those of the commands.
//! `BPL_XREF_STARTS` names a CSV whose last column holds the RVAs of the
//! starts to ask, in hexadecimal, such as the lines of `dataflow_probe`.

use std::collections::BTreeMap;
use std::env;
use std::io::Write;
use std::path::Path;

use bpl_xref::abi::read_body;
use bpl_xref::analysis::Analysis;
use bpl_xref::cfg::{
    CfgBudget, CfgLimits, CfgResource, FlowCache, FlowFailure, FlowOptions, FlowStatus,
};
use bpl_xref::code_index::CodeIndex;
use bpl_xref::dataflow::{self, DegradeCause, ESP, FlowEvidence};
use bpl_xref::locate::Exhaustion;
use bpl_xref::values::{Evidence, Location, NotAnalyzed, Point, Value, ValueAnswer, ValueQuery};
use bpl_xref::{Budget, ClassIndex, ExportTable, ImageBytes, ImportTable, Limits, PeView, Va};

/// Queries asked at once, at least, in whole functions.
const CHUNK: usize = 4096;

fn free_limits() -> Limits {
    Limits {
        file_bytes: 1 << 40,
        read_bytes: 1 << 40,
        memory_bytes: 1 << 40,
        work: 1 << 62,
    }
}

fn free_session() -> CfgLimits {
    CfgLimits {
        session_work: 1 << 62,
        flow_work: 1 << 62,
        cache_live_bytes: 1 << 28,
        temp_live_bytes: 1 << 34,
        total_live_bytes: 1 << 35,
        single_flow_bytes: 1 << 28,
        redecode_work: 1 << 62,
    }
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
        DegradeCause::StackConflict => "stack-conflict".into(),
    }
}

fn exhaustion_name(exhaustion: Exhaustion) -> String {
    match exhaustion {
        Exhaustion::Cfg(CfgResource::Dataflow) => "dataflow-ceiling".into(),
        Exhaustion::Cfg(resource) => format!("cfg-{resource:?}"),
        other => format!("{other:?}"),
    }
}

/// The points of one function, with what each query measures.
struct Function {
    start: Va,
    /// Evidence of the flow of the separate session.
    evidence: FlowEvidence,
    /// No flow starts there.
    invalid_start: bool,
    blocks: usize,
    calls: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    Block,
    BeforeCall,
    AfterCall,
}

/// An ESP is known when it is proven to be a constant or a register at the
/// entry plus a constant, as `dataflow_probe` and the stack check count it.
fn known(answer: &ValueAnswer) -> bool {
    matches!(answer.assert(), Some(Value::Entry { .. } | Value::Const(_)))
}

/// FNV-1a over the bytes of the debug form of the proven answers.
fn digest(state: &mut u64, text: &str) {
    for byte in text.bytes() {
        *state ^= u64::from(byte);
        *state = state.wrapping_mul(0x0100_0000_01b3);
    }
}

#[derive(Default)]
struct Totals {
    functions: u64,
    classes: BTreeMap<String, u64>,
    calls: u64,
    esp_before: u64,
    esp_after: u64,
    blocks: u64,
    blocks_unknown: u64,
    answers: u64,
    /// Answers whose evidence does not follow the flow of the separate
    /// session (criterion 11.4), which should stay zero.
    evidence_mismatch: u64,
    degraded_with_flow_cause: u64,
    incomplete: u64,
}

fn main() {
    let mut args = env::args().skip(1);
    let (Some(path), Some(label), Some(mode)) = (args.next(), args.next(), args.next()) else {
        eprintln!("usage: values_probe FILE LABEL integral|limits [SAMPLE]");
        std::process::exit(2);
    };
    let integral = match mode.as_str() {
        "integral" => true,
        "limits" => false,
        _ => {
            eprintln!("usage: values_probe FILE LABEL integral|limits [SAMPLE]");
            std::process::exit(2);
        }
    };
    let sample: usize = args
        .next()
        .and_then(|value| value.parse().ok())
        .unwrap_or(1)
        .max(1);
    let check_bodies = env::var("BPL_XREF_CHECK_BODIES").is_ok_and(|value| value == "1");
    let path = Path::new(&path);
    let size = std::fs::metadata(path).unwrap().len();

    // The separate session that lists the points.
    let mut list_budget = Budget::new(free_limits());
    let bytes = ImageBytes::open(path, &mut list_budget).unwrap();
    let image = PeView::parse(bytes.as_slice(), &mut list_budget).unwrap();
    let exports = ExportTable::parse(&image, &mut list_budget).unwrap();
    let imports = ImportTable::parse(&image, &mut list_budget).unwrap();
    let classes = ClassIndex::discover(&image, &mut list_budget).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut list_budget).unwrap();
    let mut list_cfg = CfgBudget::new(&mut list_budget, free_session());
    let mut list_cache = FlowCache::new();

    // The measured session.
    let mut limits = if integral {
        free_limits()
    } else {
        Limits::for_inputs([size]).unwrap()
    };
    if let Some(memory) = env::var("BPL_XREF_MEMORY_LIMIT")
        .ok()
        .and_then(|value| value.parse().ok())
    {
        limits.memory_bytes = memory;
    }
    let mut budget = Budget::new(limits);
    let measured = PeView::parse(bytes.as_slice(), &mut budget).unwrap();
    let given = env::var("BPL_XREF_SESSION_LIMITS").ok().map(|value| {
        let fields: Vec<u64> = value
            .split(',')
            .map(|field| field.parse().unwrap())
            .collect();
        CfgLimits {
            session_work: fields[0],
            flow_work: fields[1],
            cache_live_bytes: fields[2],
            temp_live_bytes: fields[3],
            total_live_bytes: fields[4],
            single_flow_bytes: fields[5],
            redecode_work: fields[6],
        }
    });
    let mut analysis = match (integral, given) {
        (true, _) => Analysis::with_session_limits(&measured, &mut budget, free_session()),
        (false, Some(limits)) => Analysis::with_session_limits(&measured, &mut budget, limits),
        (false, None) => Analysis::new(&measured, &mut budget),
    };

    let mut lines = env::var("BPL_XREF_LINES")
        .ok()
        .map(|path| std::io::BufWriter::new(std::fs::File::create(path).unwrap()));
    if let Some(lines) = &mut lines {
        writeln!(
            lines,
            "class,detail,blocks,reached,blocks_unknown,calls,esp_before,esp_after,proven,digest,start"
        )
        .unwrap();
    }
    let base = image.image_base().0;
    let mut starts: Vec<Va> = index.starts().iter().map(|start| start.va).collect();
    if let Ok(list) = env::var("BPL_XREF_STARTS") {
        let wanted: std::collections::BTreeSet<u64> = std::fs::read_to_string(list)
            .unwrap()
            .lines()
            .filter_map(|line| line.rsplit(',').next())
            .filter_map(|field| u64::from_str_radix(field.trim_start_matches("0x"), 16).ok())
            .collect();
        starts.retain(|start| wanted.contains(&(start.0 - base)));
    }
    let mut totals = Totals::default();
    let mut failed = 0u64;
    let mut first_refusal: Option<String> = None;
    let mut parent_refusal: Option<String> = None;
    let mut refusal_at: Option<u64> = None;
    let mut body_checks = 0u64;
    let mut body_mismatches = 0u64;
    let mut queries: Vec<ValueQuery> = Vec::new();
    let mut roles: Vec<Role> = Vec::new();
    let mut functions: Vec<Function> = Vec::new();
    let mut flush = |queries: &mut Vec<ValueQuery>,
                     roles: &mut Vec<Role>,
                     functions: &mut Vec<Function>,
                     analysis: &mut Analysis<'_, '_>,
                     totals: &mut Totals,
                     first_refusal: &mut Option<String>,
                     refusal_at: &mut Option<u64>,
                     parent_refusal: &mut Option<String>| {
        if queries.is_empty() {
            return;
        }
        let values = match parent_refusal {
            Some(_) => None,
            None => match analysis.values(queries) {
                Ok(values) => Some(values),
                Err(error) => {
                    *parent_refusal = Some(format!("{error}"));
                    None
                }
            },
        };
        let Some(values) = values else {
            for _ in functions.drain(..) {
                totals.functions += 1;
                *totals.classes.entry("refused:parent".into()).or_default() += 1;
            }
            queries.clear();
            roles.clear();
            return;
        };
        if first_refusal.is_none()
            && let Some((query, cause)) = values.first_refusal
            && matches!(cause, Exhaustion::Cfg(resource) if !matches!(resource, CfgResource::FlowWork | CfgResource::Dataflow))
        {
            *first_refusal = Some(exhaustion_name(cause));
            *refusal_at = Some(query.function.0 - base);
        }
        let mut at = 0usize;
        for function in functions.drain(..) {
            let count = function.blocks + 2 * function.calls;
            let answers = &values.answers[at..at + count];
            let kinds = &roles[at..at + count];
            at += count;
            totals.functions += 1;
            // The class of the function, from the answer at its entry block.
            let entry = answers[0].evidence();
            let (class, detail) = match entry {
                Evidence::Proven { .. } => ("exact", String::new()),
                Evidence::Degraded(cause) => ("degraded", cause_name(cause)),
                Evidence::Incomplete(cause) => ("incomplete", exhaustion_name(cause)),
                Evidence::NotAnalyzed(cause) => ("not-analyzed", format!("{cause:?}")),
                _ => ("other", String::new()),
            };
            *totals
                .classes
                .entry(format!("{class}:{detail}"))
                .or_default() += 1;
            let mut state = 0xcbf2_9ce4_8422_2325u64;
            let mut proven = 0u64;
            let (mut reached, mut unknown, mut before, mut after) = (0u64, 0u64, 0u64, 0u64);
            let dump = env::var("BPL_XREF_DUMP")
                .ok()
                .and_then(|value| u64::from_str_radix(value.trim_start_matches("0x"), 16).ok())
                == Some(function.start.0 - base);
            for (n, (answer, role)) in answers.iter().zip(kinds).enumerate() {
                if dump {
                    eprintln!("{:?} {answer:?}", queries[at - count + n].point);
                }
                totals.answers += 1;
                // The answer follows the flow, or a quota of the session (plan 11.4).
                let evidence = answer.evidence();
                let follows = match (function.evidence, evidence) {
                    // a start where no flow begins is not analyzed
                    _ if function.invalid_start => {
                        evidence == Evidence::NotAnalyzed(NotAnalyzed::InvalidStart)
                    }
                    // without quotas only the ceiling of the dataflow refuses
                    (_, Evidence::Incomplete(cause)) => {
                        !integral || cause == Exhaustion::Cfg(CfgResource::Dataflow)
                    }
                    (FlowEvidence::Degraded(cause), Evidence::Degraded(found)) => cause == found,
                    (FlowEvidence::Degraded(_), _) => false,
                    (FlowEvidence::Incomplete(_), _) => false,
                    (FlowEvidence::Exact, Evidence::Degraded(found)) => {
                        found == DegradeCause::StackConflict
                    }
                    (FlowEvidence::Exact, _) => true,
                };
                totals.evidence_mismatch += u64::from(!follows);
                totals.degraded_with_flow_cause += u64::from(matches!(
                    (function.evidence, evidence),
                    (FlowEvidence::Degraded(cause), Evidence::Degraded(found)) if cause == found
                ));
                totals.incomplete += u64::from(matches!(evidence, Evidence::Incomplete(_)));
                // The proven answers with their place among the queries of
                // the function, so two runs compare where both proved.
                if let Some(value) = answer.assert() {
                    proven += 1;
                    digest(&mut state, &format!("{n}{value:?}{evidence:?}"));
                }
                if class != "exact" {
                    continue;
                }
                match role {
                    Role::Block => {
                        if !matches!(evidence, Evidence::NotAnalyzed(NotAnalyzed::Unreached)) {
                            reached += 1;
                            unknown += u64::from(!known(answer));
                        }
                    }
                    Role::BeforeCall => before += u64::from(known(answer)),
                    Role::AfterCall => after += u64::from(known(answer)),
                }
            }
            if class == "exact" {
                totals.calls += function.calls as u64;
                totals.esp_before += before;
                totals.esp_after += after;
                totals.blocks += reached;
                totals.blocks_unknown += unknown;
            }
            if let Some(lines) = &mut lines {
                writeln!(
                    lines,
                    "{class},{detail},{},{reached},{unknown},{},{before},{after},{proven},{state:016x},{:#x}",
                    function.blocks,
                    function.calls,
                    function.start.0 - base,
                )
                .unwrap();
            }
        }
        queries.clear();
        roles.clear();
    };

    for (position, &start) in starts.iter().enumerate() {
        if position % sample != 0 {
            continue;
        }
        let Ok(flow) = list_cache.get(
            &image,
            &index,
            &imports,
            start,
            FlowOptions::LOCATE,
            &mut list_cfg,
        ) else {
            failed += 1;
            continue;
        };
        if matches!(flow.status, FlowStatus::Failed(_)) || flow.blocks.is_empty() {
            failed += 1;
            continue;
        }
        let query = |point| ValueQuery {
            function: start,
            point,
            location: Location::Reg(ESP),
        };
        for block in &flow.blocks {
            queries.push(query(Point::Before(Va(base + u64::from(block.start_rva)))));
            roles.push(Role::Block);
        }
        for call in &flow.calls {
            let site = Va(base + u64::from(call.site_rva));
            queries.push(query(Point::Before(site)));
            roles.push(Role::BeforeCall);
            queries.push(query(Point::After(site)));
            roles.push(Role::AfterCall);
        }
        functions.push(Function {
            start,
            evidence: dataflow::flow_evidence(flow),
            invalid_start: flow.status == FlowStatus::Failed(FlowFailure::InvalidStart),
            blocks: flow.blocks.len(),
            calls: flow.calls.len(),
        });
        if queries.len() >= CHUNK {
            flush(
                &mut queries,
                &mut roles,
                &mut functions,
                &mut analysis,
                &mut totals,
                &mut first_refusal,
                &mut refusal_at,
                &mut parent_refusal,
            );
        }
    }
    flush(
        &mut queries,
        &mut roles,
        &mut functions,
        &mut analysis,
        &mut totals,
        &mut first_refusal,
        &mut refusal_at,
        &mut parent_refusal,
    );

    // The bodies kept by the analysis of their own function against
    // `read_body` over the flow of the separate session.
    if check_bodies {
        for &start in starts.iter().step_by(sample) {
            let rva = (start.0 - base) as u32;
            let Some(&kept) = analysis.effects().kept_body(rva) else {
                continue;
            };
            let flow = list_cache
                .get(
                    &image,
                    &index,
                    &imports,
                    start,
                    FlowOptions::LOCATE,
                    &mut list_cfg,
                )
                .unwrap();
            body_checks += 1;
            let read = read_body(&mut list_cfg, &image, flow).unwrap();
            body_mismatches += u64::from(read != Ok(kept));
        }
    }

    let stats = analysis.value_stats();
    let effects = analysis.effect_stats();
    let (cfg_stats, cache_stats) = analysis.session_stats().unwrap_or_default();
    let cfg = analysis.session_budget();
    let session_work = cfg.map_or(0, CfgBudget::session_work);
    let redecode_work = cfg.map_or(0, CfgBudget::redecode_work);
    let peak_live = cfg.map_or(0, CfgBudget::peak_live_bytes);
    let fact_bytes = analysis.flow_cache().map_or(0, FlowCache::fact_bytes);
    let session_limit = cfg.map_or(0, |cfg| cfg.limits.session_work);
    let session_limits = cfg.map_or(String::from("null"), |cfg| {
        let l = cfg.limits;
        format!(
            "[{},{},{},{},{},{},{}]",
            l.session_work,
            l.flow_work,
            l.cache_live_bytes,
            l.temp_live_bytes,
            l.total_live_bytes,
            l.single_flow_bytes,
            l.redecode_work
        )
    });
    let parent_refusal =
        parent_refusal.map_or(String::from("null"), |error| format!("\"{error}\""));
    let refused = analysis
        .effects()
        .refused()
        .map_or(String::from("null"), |cause| {
            format!("\"{}\"", exhaustion_name(cause))
        });
    let parent = analysis.budget().used();
    let classes: Vec<String> = totals
        .classes
        .iter()
        .map(|(class, count)| format!("\"{class}\":{count}"))
        .collect();
    println!(
        "{{\"file\":\"{label}\",\"mode\":\"{mode}\",\"sample\":{sample},\"starts\":{},\
         \"functions\":{},\"failed\":{failed},\"classes\":{{{}}},\"calls\":{},\
         \"esp_before\":{},\"esp_after\":{},\"blocks\":{},\"blocks_unknown\":{},\
         \"answers\":{},\"evidence_mismatch\":{},\"degraded_with_flow_cause\":{},\
         \"incomplete_answers\":{},\"first_refusal\":{},\"refusal_at\":{},\
         \"effects_refused\":{refused},\
         \"batches\":{},\"asked_functions\":{},\"proven\":{},\"degraded\":{},\
         \"incomplete\":{},\"not_analyzed\":{},\"analyses\":{},\"facts_reused\":{},\
         \"facts_kept\":{},\"refetched\":{},\"flow_work\":{},\"prepare_work\":{},\
         \"analysis_work\":{},\"point_work\":{},\"analysis_redecode\":{},\
         \"point_redecode\":{},\"refused_flow\":{},\"refused_effects\":{},\
         \"refused_decoding\":{},\"refused_fixpoint\":{},\"refused_points\":{},\"refusals_kept\":{},\
         \"effect_targets\":{},\"effect_flows\":{},\
         \"effect_bodies\":{},\"bodies_kept\":{},\"bodies_reused\":{},\
         \"body_redecode\":{},\"effect_flow_work\":{},\"effect_bodies_refused\":{},\"effect_bytes\":{},\
         \"session_work\":{session_work},\"session_limit\":{session_limit},\
         \"session_limits\":{session_limits},\"parent_refusal\":{parent_refusal},\
         \"redecode_work\":{redecode_work},\"construction_work\":{},\"query_work\":{},\
         \"dataflow_work\":{},\"initial_decodes\":{},\"reconstructions\":{},\
         \"cache_hits\":{},\"cache_misses\":{},\"cache_evictions\":{},\
         \"cache_reconstructions\":{},\"cache_uncached\":{},\"facts_evicted\":{},\
         \"fact_bytes\":{fact_bytes},\"peak_live_bytes\":{peak_live},\
         \"parent_work\":{},\"parent_memory\":{},\"body_checks\":{body_checks},\
         \"body_mismatches\":{body_mismatches}}}",
        starts.len(),
        totals.functions,
        classes.join(","),
        totals.calls,
        totals.esp_before,
        totals.esp_after,
        totals.blocks,
        totals.blocks_unknown,
        totals.answers,
        totals.evidence_mismatch,
        totals.degraded_with_flow_cause,
        totals.incomplete,
        first_refusal.map_or(String::from("null"), |name| format!("\"{name}\"")),
        refusal_at.map_or(String::from("null"), |rva| rva.to_string()),
        stats.batches,
        stats.functions,
        stats.proven,
        stats.degraded,
        stats.incomplete,
        stats.not_analyzed,
        stats.analyses,
        stats.facts_reused,
        stats.facts_kept,
        stats.refetched,
        stats.flow_work,
        stats.prepare_work,
        stats.analysis_work,
        stats.point_work,
        stats.analysis_redecode,
        stats.point_redecode,
        stats.refused_flow,
        stats.refused_effects,
        stats.refused_decoding,
        stats.refused_fixpoint,
        stats.refused_points,
        stats.refusals_kept,
        effects.targets,
        effects.flows,
        effects.bodies,
        effects.bodies_kept,
        effects.bodies_reused,
        effects.body_redecode,
        effects.flow_work,
        effects.bodies_refused,
        effects.bytes,
        cfg_stats.construction_work,
        cfg_stats.query_work,
        cfg_stats.dataflow_work,
        cfg_stats.initial_decodes,
        cfg_stats.reconstructions,
        cache_stats.hits,
        cache_stats.misses,
        cache_stats.evictions,
        cache_stats.reconstructions,
        cache_stats.uncached,
        cache_stats.facts_evicted,
        parent.work,
        parent.memory_bytes,
    );
}
