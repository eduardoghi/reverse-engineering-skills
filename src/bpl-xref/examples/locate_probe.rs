//! Internal location probe. Not a public command.
//!
//! `query FILE ADDRESSES [CHUNK]` reads one hexadecimal address per line and
//! prints one JSON line per address with its place, `decoded_at`, owner,
//! surrounding exports and, for `Start` and `Inside`, the block that holds the
//! address in the flow behind the answer. Each chunk of addresses (200 by
//! default) runs in a new session and is answered by `decoded_at_many` and
//! `owner_of_many`. `bench FILE ADDRESSES` prints operation counts of a batch
//! and of single queries for growing prefixes of the address list. `session
//! FILE ADDRESSES` answers single `decoded_at` queries in order in one
//! session and prints a summary with the answers by kind, the position of the
//! first `Budget` answer and of the first refusal by the parent budget, and
//! the session counters.
//! `BPL_XREF_WORK_LIMIT` and `BPL_XREF_MEMORY_LIMIT` replace the parent work
//! and memory limits, and `BPL_XREF_SESSION_WORK` the CFG session work of
//! each session. A batch whose answers the parent refuses is reported with
//! `"refused"` and its error.

use std::env;
use std::fmt::Write as _;
use std::path::Path;

use bpl_xref::cfg::{CfgBudget, CfgError, CfgLimits, CfgStats, FlowCache, FlowOptions};
use bpl_xref::code_index::{CodeIndex, ExportFunction};
use bpl_xref::locate::{Coverage, DecodedAt, Exhaustion, Locator, Observation, Owner, Place, Via};
use bpl_xref::{Budget, ClassIndex, ExportTable, ImageBytes, ImportTable, Limits, PeView, Rva, Va};

fn safe(bytes: &[u8]) -> String {
    let mut text = String::new();
    for &byte in bytes {
        if byte == b'"' || byte == b'\\' {
            text.push('\\');
            text.push(char::from(byte));
        } else if (b' '..=b'~').contains(&byte) {
            text.push(char::from(byte));
        } else {
            let _ = write!(text, "\\\\x{byte:02x}");
        }
    }
    text
}

fn place_json(place: Place) -> String {
    match place {
        Place::OutsideImage => "{\"kind\":\"outside\"}".to_owned(),
        Place::Headers => "{\"kind\":\"headers\"}".to_owned(),
        Place::Unmapped => "{\"kind\":\"unmapped\"}".to_owned(),
        Place::Data { name, .. } => format!(
            "{{\"kind\":\"data\",\"section\":\"{}\"}}",
            safe(name.split(|&byte| byte == 0).next().unwrap_or_default())
        ),
        Place::KnownData { name, evidence, .. } => format!(
            "{{\"kind\":\"known_data\",\"section\":\"{}\",\"evidence\":\"{evidence:?}\"}}",
            safe(name.split(|&byte| byte == 0).next().unwrap_or_default())
        ),
        Place::Code { name, backed, .. } => format!(
            "{{\"kind\":\"code\",\"section\":\"{}\",\"backed\":{backed}}}",
            safe(name.split(|&byte| byte == 0).next().unwrap_or_default())
        ),
    }
}

fn via_json(via: &Via) -> String {
    format!(
        "{{\"start\":{},\"evidence\":{},\"status\":\"{:?}\",\"exhaustive\":{}}}",
        via.flow.start.0,
        via.evidence.bits(),
        via.status,
        via.exhaustive
    )
}

fn observation_json(observation: &Observation) -> String {
    let coverage = match observation.coverage {
        Coverage::Start { len } => format!("\"start\",\"len\":{len}"),
        Coverage::Inside { start, len } => {
            format!("\"inside\",\"insn\":{},\"len\":{len}", start.0)
        }
        Coverage::Data { start, len, kind } => {
            format!(
                "\"data\",\"range\":{},\"len\":{len},\"data\":\"{kind:?}\"",
                start.0
            )
        }
    };
    format!(
        "{{\"kind\":{coverage},\"via\":{}}}",
        via_json(&observation.via)
    )
}

fn decoded_json(answer: &DecodedAt) -> String {
    match answer {
        DecodedAt::Start { len, via } => {
            format!(
                "{{\"kind\":\"start\",\"len\":{len},\"via\":{}}}",
                via_json(via)
            )
        }
        DecodedAt::Inside { start, len, via } => format!(
            "{{\"kind\":\"inside\",\"insn\":{},\"len\":{len},\"via\":{}}}",
            start.0,
            via_json(via)
        ),
        DecodedAt::Data {
            start,
            len,
            kind,
            via,
        } => format!(
            "{{\"kind\":\"data\",\"range\":{},\"len\":{len},\"data\":\"{kind:?}\",\"via\":{}}}",
            start.0,
            via_json(via)
        ),
        DecodedAt::Absent { via } => {
            format!("{{\"kind\":\"absent\",\"via\":{}}}", via_json(via))
        }
        DecodedAt::NotRecovered { candidates } => {
            format!("{{\"kind\":\"not_recovered\",\"candidates\":{candidates}}}")
        }
        DecodedAt::Insufficient(observation) => format!(
            "{{\"kind\":\"insufficient\",\"observation\":{}}}",
            observation_json(observation)
        ),
        DecodedAt::Conflict { first, second } => format!(
            "{{\"kind\":\"conflict\",\"first\":{},\"second\":{}}}",
            observation_json(first),
            observation_json(second)
        ),
        DecodedAt::Budget(exhaustion) => {
            format!("{{\"kind\":\"budget\",\"resource\":\"{exhaustion:?}\"}}")
        }
        DecodedAt::NotCode(place) => {
            format!("{{\"kind\":\"not_code\",\"place\":{}}}", place_json(*place))
        }
    }
}

fn owner_json(owner: &Owner) -> String {
    match owner {
        Owner::Verified { via } => format!("{{\"kind\":\"verified\",\"via\":{}}}", via_json(via)),
        Owner::Ambiguous { first, second } => format!(
            "{{\"kind\":\"ambiguous\",\"first\":{},\"second\":{}}}",
            observation_json(first),
            observation_json(second)
        ),
        Owner::Insufficient(observation) => format!(
            "{{\"kind\":\"insufficient\",\"observation\":{}}}",
            observation_json(observation)
        ),
        Owner::NotRecovered { nearest } => format!(
            "{{\"kind\":\"not_recovered\",\"nearest\":{},\"evidence\":{}}}",
            nearest.map_or_else(|| "null".to_owned(), |start| start.va.0.to_string()),
            nearest.map_or(0, |start| start.evidence.bits())
        ),
        Owner::Budget(exhaustion) => {
            format!("{{\"kind\":\"budget\",\"resource\":\"{exhaustion:?}\"}}")
        }
        Owner::NotCode(place) => {
            format!("{{\"kind\":\"not_code\",\"place\":{}}}", place_json(*place))
        }
    }
}

fn export_json(export: Option<ExportFunction<'_>>) -> String {
    export.map_or_else(
        || "null".to_owned(),
        |export| {
            format!(
                "{{\"va\":{},\"name\":\"{}\"}}",
                export.va.0,
                safe(export.name)
            )
        },
    )
}

fn stats_json(stats: CfgStats, budget: &CfgBudget<'_>, cache: &FlowCache) -> String {
    format!(
        concat!(
            "{{\"session_work\":{},\"redecode_work\":{},\"query_work\":{},",
            "\"construction_work\":{},\"initial_decodes\":{},\"boundary_queries\":{},",
            "\"redecoded_instructions\":{},\"misses\":{},\"hits\":{},\"uncached\":{},",
            "\"peak_live_bytes\":{},\"cumulative_bytes\":{}}}"
        ),
        budget.session_work(),
        budget.redecode_work(),
        stats.query_work,
        stats.construction_work,
        stats.initial_decodes,
        stats.boundary_queries,
        stats.redecoded_instructions,
        cache.stats.misses,
        cache.stats.hits,
        cache.stats.uncached,
        budget.peak_live_bytes(),
        budget.cumulative_bytes(),
    )
}

fn main() {
    let mut args = env::args().skip(1);
    let mode = args.next().unwrap_or_default();
    let (Some(path), Some(list)) = (args.next(), args.next()) else {
        eprintln!("usage: locate_probe query|bench|session FILE ADDRESSES [CHUNK]");
        std::process::exit(2);
    };
    let chunk: usize = args
        .next()
        .and_then(|value| value.parse().ok())
        .unwrap_or(200);
    let addresses: Vec<Va> = std::fs::read_to_string(&list)
        .unwrap()
        .lines()
        .filter_map(|line| u64::from_str_radix(line.trim().trim_start_matches("0x"), 16).ok())
        .map(Va)
        .collect();
    let path = Path::new(&path);
    let size = std::fs::metadata(path).unwrap().len();
    let mut limits = Limits::for_inputs([size]).unwrap();
    if let Ok(value) = env::var("BPL_XREF_WORK_LIMIT") {
        limits.work = value.parse().unwrap();
    }
    if let Ok(value) = env::var("BPL_XREF_MEMORY_LIMIT") {
        limits.memory_bytes = value.parse().unwrap();
    }
    let session_work: Option<u64> = env::var("BPL_XREF_SESSION_WORK")
        .ok()
        .map(|value| value.parse().unwrap());
    let mut budget = Budget::new(limits);
    let bytes = ImageBytes::open(path, &mut budget).unwrap();
    let image = PeView::parse(bytes.as_slice(), &mut budget).unwrap();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let classes = ClassIndex::discover(&image, &mut budget).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    let locator = Locator::new(&image, &exports, &imports, &classes, &index, &mut budget).unwrap();
    let session_limits = |parent: &Budget| {
        let mut cfg = CfgLimits::for_budget(parent, u64::from(image.image_size()));
        if let Some(work) = session_work {
            cfg.session_work = work.min(parent.remaining_work());
            cfg.redecode_work = cfg.session_work / 2;
        }
        cfg
    };
    if mode == "session" {
        let mut parent = Budget::new(limits);
        let cfg_limits = session_limits(&parent);
        let mut cfg = CfgBudget::new(&mut parent, cfg_limits);
        let mut cache = FlowCache::new();
        let mut kinds = std::collections::BTreeMap::<String, usize>::new();
        let mut first_budget = None;
        let mut first_parent = None;
        for (position, &va) in addresses.iter().enumerate() {
            let kind = match locator.decoded_at(&mut cache, &mut cfg, va) {
                Ok(answer) => {
                    let json = decoded_json(&answer);
                    let kind = json.split('"').nth(3).unwrap_or_default().to_owned();
                    if let DecodedAt::Budget(exhaustion) = answer {
                        first_budget.get_or_insert(position);
                        if matches!(
                            exhaustion,
                            Exhaustion::Cfg(
                                bpl_xref::cfg::CfgResource::ParentWork
                                    | bpl_xref::cfg::CfgResource::ParentMemory
                            )
                        ) {
                            first_parent.get_or_insert(position);
                        }
                        format!("budget:{exhaustion:?}")
                    } else {
                        kind
                    }
                }
                Err(error) => {
                    first_budget.get_or_insert(position);
                    first_parent.get_or_insert(position);
                    format!("refused:{error:?}")
                }
            };
            *kinds.entry(kind).or_default() += 1;
        }
        let kinds: Vec<String> = kinds
            .iter()
            .map(|(kind, count)| format!("\"{kind}\":{count}"))
            .collect();
        println!(
            "{{\"queries\":{},\"kinds\":{{{}}},\"first_budget\":{},\"first_parent\":{},\"stats\":{}}}",
            addresses.len(),
            kinds.join(","),
            first_budget.map_or_else(|| "null".to_owned(), |at| at.to_string()),
            first_parent.map_or_else(|| "null".to_owned(), |at| at.to_string()),
            stats_json(cfg.stats(), &cfg, &cache)
        );
        return;
    }
    if mode == "bench" {
        for size in [1usize, 10, 100, 250, 1000] {
            let sample = &addresses[..size.min(addresses.len())];
            for batch in [true, false] {
                let mut parent = Budget::new(limits);
                let cfg_limits = session_limits(&parent);
                let mut cfg = CfgBudget::new(&mut parent, cfg_limits);
                let mut cache = FlowCache::new();
                // A query whose answers the parent refuses counts as refused.
                let mut refused = 0usize;
                let answers: Vec<DecodedAt> = if batch {
                    match locator.decoded_at_many(&mut cache, &mut cfg, sample) {
                        Ok(answers) => answers,
                        Err(CfgError::Exhausted(_)) => {
                            refused = sample.len();
                            Vec::new()
                        }
                        Err(error) => panic!("{error:?}"),
                    }
                } else {
                    sample
                        .iter()
                        .filter_map(|&va| match locator.decoded_at(&mut cache, &mut cfg, va) {
                            Ok(answer) => Some(answer),
                            Err(CfgError::Exhausted(_)) => {
                                refused += 1;
                                None
                            }
                            Err(error) => panic!("{error:?}"),
                        })
                        .collect()
                };
                let count = |batch_flows: bool| {
                    answers
                        .iter()
                        .filter(|answer| match answer {
                            DecodedAt::Budget(Exhaustion::BatchFlows) => batch_flows,
                            DecodedAt::Budget(Exhaustion::Cfg(_)) => !batch_flows,
                            _ => false,
                        })
                        .count()
                };
                println!(
                    concat!(
                        "{{\"addresses\":{},\"mode\":\"{}\",\"budget_answers\":{},",
                        "\"batch_flow_answers\":{},\"refused\":{},\"stats\":{}}}"
                    ),
                    sample.len(),
                    if batch { "batch" } else { "single" },
                    count(false),
                    count(true),
                    refused,
                    stats_json(cfg.stats(), &cfg, &cache)
                );
            }
        }
        return;
    }
    let mut sessions = 0;
    for part in addresses.chunks(chunk.max(1)) {
        sessions += 1;
        let mut parent = Budget::new(limits);
        let cfg_limits = session_limits(&parent);
        let mut cfg = CfgBudget::new(&mut parent, cfg_limits);
        let mut cache = FlowCache::new();
        let (answers, owners) = match (
            locator.decoded_at_many(&mut cache, &mut cfg, part),
            locator.owner_of_many(&mut cache, &mut cfg, part),
        ) {
            (Ok(answers), Ok(owners)) => (answers, owners),
            (answers, owners) => {
                println!(
                    "{{\"refused\":{},\"decoded\":\"{:?}\",\"owner\":\"{:?}\"}}",
                    part.len(),
                    answers.err(),
                    owners.err()
                );
                continue;
            }
        };
        for ((&va, answer), owner) in part.iter().zip(&answers).zip(owners) {
            let around = locator.exports_around(va);
            let via = match answer {
                DecodedAt::Start { via, .. } | DecodedAt::Inside { via, .. } => Some(*via),
                _ => None,
            };
            let block = via.and_then(|via| {
                let flow = cache
                    .get(
                        &image,
                        &index,
                        &imports,
                        via.flow.start,
                        FlowOptions::LOCATE,
                        &mut cfg,
                    )
                    .ok()?;
                let rva = image.va_to_rva(va)?;
                flow.block_at(Rva(rva.0))
                    .map(|block| image.image_base().0 + u64::from(block.start_rva))
            });
            println!(
                concat!(
                    "{{\"va\":{},\"place\":{},\"decoded\":{},\"owner\":{},",
                    "\"prev\":{},\"next\":{},\"block\":{}}}"
                ),
                va.0,
                place_json(locator.place(va)),
                decoded_json(answer),
                owner_json(&owner),
                export_json(around.prev),
                export_json(around.next),
                block.map_or_else(|| "null".to_owned(), |block| block.to_string()),
            );
        }
        eprintln!(
            "{{\"session\":{sessions},\"addresses\":{},\"stats\":{}}}",
            part.len(),
            stats_json(cfg.stats(), &cfg, &cache)
        );
    }
}
