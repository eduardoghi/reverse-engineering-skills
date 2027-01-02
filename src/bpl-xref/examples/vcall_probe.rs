//! vcall_probe LOT text|json SITES FILE [WITH...]. Runs `vcall` with the sites of a file and lots of
//! LOT functions, and prints counts only.
use bpl_xref::vcall::{VcallOptions, run_vcall};
use bpl_xref::{Budget, ImageBytes, Limits, PeView, Va};
use std::hash::{DefaultHasher, Hasher};

/// Counts and hashes the answers, which may take more than the memory.
#[derive(Default)]
struct Sink {
    bytes: u64,
    hash: DefaultHasher,
}

impl std::io::Write for Sink {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.bytes += bytes.len() as u64;
        self.hash.write(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let sites: Vec<Va> = std::fs::read_to_string(&args[2])
        .unwrap()
        .split_whitespace()
        .map(|s| Va(u64::from_str_radix(s.trim_start_matches("0x"), 16).unwrap()))
        .collect();
    let sizes: Vec<u64> = args[3..]
        .iter()
        .map(|p| std::fs::metadata(p).unwrap().len())
        .collect();
    let mut limits = Limits::for_inputs(sizes).unwrap();
    limits.memory_bytes = limits.memory_bytes.max(256 << 20);
    limits.work = limits.work.max(512 << 20);
    let mut budget = Budget::new(limits);
    let files: Vec<_> = args[3..]
        .iter()
        .map(|p| ImageBytes::open(p.as_ref(), &mut budget).unwrap())
        .collect();
    let images: Vec<_> = files
        .iter()
        .map(|f| PeView::parse(f.as_slice(), &mut budget).unwrap())
        .collect();
    let views: Vec<_> = images.iter().collect();
    let options = VcallOptions {
        lot: args[0].parse().unwrap(),
        json: args[1] == "json",
        ..VcallOptions::default()
    };
    let mut out = Sink::default();
    let start = std::time::Instant::now();
    let report = run_vcall(&mut out, &views, &sites, &options, &mut budget);
    println!(
        "lot {} sites {} {:?} bytes {} hash {} used {:?} of {:?} {} ms",
        args[0],
        sites.len(),
        report,
        out.bytes,
        out.hash.finish(),
        budget.used(),
        budget.limits(),
        start.elapsed().as_millis()
    );
}
