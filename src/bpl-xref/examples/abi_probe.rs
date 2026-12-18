//! Internal probe of `abi::signature` over the exported and imported names of a PE file. Not a
//! public command. Prints counts only, never names.
//!
//! `abi_probe FILE [PER_NAME_FILE]` writes, when asked, one line per decorated name with an
//! FNV-1a hash of the name, the grammar outcome, the completeness, the parameter count and the
//! stack the callee removes, so the audit scripts can compare decoders name by name without
//! keeping the names.

use std::collections::BTreeMap;
use std::io::Write;
use std::path::Path;

use bpl_xref::abi::{
    CallConv, Loc, Marker, Mods, SelfKind, SigCompleteness, StackKnowledge, Stop, Ty, signature,
};
use bpl_xref::{Budget, ExportTable, ImageBytes, ImportTable, ImportTarget, Limits, PeView};

fn main() {
    let mut args = std::env::args().skip(1);
    let path = args.next().unwrap_or_else(|| {
        eprintln!("usage: abi_probe FILE [PER_NAME_FILE]");
        std::process::exit(2);
    });
    let mut per_name = args
        .next()
        .map(|out| std::io::BufWriter::new(std::fs::File::create(out).unwrap()));
    let path = Path::new(&path);
    let limits = Limits::for_inputs([path.metadata().unwrap().len()]).unwrap();
    let mut budget = Budget::new(limits);
    let file = ImageBytes::open(path, &mut budget).unwrap();
    let image = PeView::parse(file.as_slice(), &mut budget).unwrap();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let mut names: Vec<(&str, &[u8])> = exports.names().iter().map(|n| ("exp", n.name)).collect();
    for (_, import) in imports.entries() {
        if let ImportTarget::Name { name, .. } = import.target {
            names.push(("imp", name));
        }
    }
    let base = budget.used();
    let mut counts = BTreeMap::<String, u64>::new();
    let mut bump = |key: String| *counts.entry(key).or_default() += 1;
    let mut max_work = 0u64;
    let mut over_bound = 0u64;
    let mut decorated_bytes = 0u64;
    for (side, name) in &names {
        let before = budget.used().work;
        let result = signature(name, &mut budget);
        let work = budget.used().work - before;
        max_work = max_work.max(work);
        if work > 4 * name.len() as u64 + 64 {
            over_bound += 1;
        }
        let sig = match result {
            Ok(sig) => sig,
            Err(Stop::Budget(_)) => {
                bump(format!("{side}.stop_budget"));
                continue;
            }
            Err(Stop::Bound) => {
                bump(format!("{side}.stop_bound"));
                continue;
            }
        };
        if !name.starts_with(b"@") {
            bump(format!("{side}.nao_arroba"));
            continue;
        }
        decorated_bytes += name.len() as u64;
        bump(format!("{side}.arroba"));
        let completeness = sig.completeness();
        bump(format!("{side}.{completeness:?}"));
        bump(format!("{side}.gramatica.{:?}", sig.grammar()));
        if name.len() >= 253 {
            bump(format!("{side}.longo.{:?}.{completeness:?}", sig.grammar()));
        }
        if let Some(out) = per_name.as_mut() {
            writeln!(
                out,
                "{side} {:016x} {:?} {completeness:?} {} {}",
                fnv1a(name),
                sig.grammar(),
                sig.params().len(),
                match sig.stack() {
                    StackKnowledge::Exact(n) => format!("E{n}"),
                    StackKnowledge::Range { min, max } => format!("R{min}-{max}"),
                    StackKnowledge::Unknown => "U".to_owned(),
                }
            )
            .unwrap();
        }
        if completeness != SigCompleteness::Complete {
            continue;
        }
        let conv = match sig.conv() {
            Some(CallConv::Register) => "register",
            Some(CallConv::Stdcall) => "stdcall",
            Some(CallConv::Cdecl) => "cdecl",
            Some(_) => "outra",
            None => "desconhecida",
        };
        bump(format!("{side}.completo.{conv}"));
        bump(format!("{side}.marcador.{:?}", sig.marker()));
        bump(format!("{side}.self.{:?}", sig.self_kind()));
        if sig.helper() {
            bump(format!("{side}.auxiliar_do_compilador"));
        }
        if sig.marker() == Marker::Function && sig.components() >= 3 && !sig.helper() {
            let class = name[1..]
                .split(|&b| b == b'@')
                .nth(sig.components() as usize - 2)
                .unwrap_or(b"");
            if !class.starts_with(b"T") {
                bump(format!("{side}.membro_classe_sem_T"));
            }
        }
        let stack = match sig.stack() {
            StackKnowledge::Exact(_) => "exata",
            StackKnowledge::Range { .. } => "faixa",
            StackKnowledge::Unknown => "desconhecida",
        };
        bump(format!("{side}.pilha.{conv}.{stack}"));
        let all_known = sig.params().iter().all(|p| p.loc() != Loc::Unknown);
        bump(format!(
            "{side}.locais.{conv}.{}",
            if all_known {
                "todos"
            } else {
                "algum_desconhecido"
            }
        ));
        if sig.self_kind() == SelfKind::Ambiguous
            && sig.marker() != Marker::Constructor
            && sig.params().len() > 1
            && sig.params()[1..].iter().any(|p| p.loc() != Loc::Unknown)
        {
            bump(format!("{side}.ambiguo_com_local_conhecido"));
        }
        let params = sig.params();
        if params.iter().any(|p| matches!(p.ty(), Ty::Proc { .. })) {
            bump(format!("{side}.com_procedural"));
        }
        if params.iter().any(|p| matches!(p.ty(), Ty::Array { .. })) {
            bump(format!("{side}.com_array"));
        }
        if params.iter().any(|p| p.mods().has(Mods::CLOSURE)) {
            bump(format!("{side}.com_closure"));
        }
    }
    let used = budget.used();
    let work = used.work - base.work;
    println!(
        "nomes={} bytes_nomes={} bytes_decorados={decorated_bytes} trabalho={work} \
         trabalho_max={max_work} acima_de_4b_64={over_bound} memoria={} cota_trabalho={} \
         permil_da_cota={:.3} permil_de_2gib={:.3}",
        names.len(),
        names.iter().map(|n| n.1.len() as u64).sum::<u64>(),
        used.memory_bytes - base.memory_bytes,
        limits.work,
        1000.0 * work as f64 / limits.work as f64,
        1000.0 * work as f64 / (2u64 << 30) as f64,
    );
    for (key, value) in counts {
        println!("{key}={value}");
    }
}

fn fnv1a(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |hash, &byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3)
    })
}
