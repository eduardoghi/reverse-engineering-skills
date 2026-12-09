//! Development entry point for the PE foundation and its benchmarks.

#![forbid(unsafe_code)]

use std::env;
use std::ffi::OsStr;
use std::io::{self, BufWriter, Write};
use std::path::Path;
use std::process::ExitCode;
use std::time::Instant;

use bpl_xref::{
    Budget, ExportTable, ExportTarget, Highlow, ImageBytes, ImportTable, ImportTarget, Limits,
    PeView, Relocations, TableStatus,
};

fn main() -> ExitCode {
    let mut args = env::args_os().skip(1);
    let first = args.next();
    let tables = first.as_deref() == Some(OsStr::new("--tables"));
    let path = if tables { args.next() } else { first };
    let Some(path) = path.filter(|_| args.next().is_none()) else {
        eprintln!("Usage:\n  bpl-pe-inspect [--tables] FILE");
        return ExitCode::from(2);
    };
    let mut out = Output {
        writer: BufWriter::new(io::stdout().lock()),
        remaining: 128 << 20,
    };
    if let Err(err) = inspect(Path::new(&path), tables, &mut out) {
        eprintln!("bpl-pe-inspect failed ({err})");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}

fn inspect(path: &Path, tables: bool, out: &mut impl Write) -> bpl_xref::Result<()> {
    let start = Instant::now();
    let mut budget = Budget::new(Limits::for_inputs([path.metadata()?.len()])?);
    let file = ImageBytes::open(path, &mut budget)?;
    let image = PeView::parse(file.as_slice(), &mut budget)?;
    let load_ns = start.elapsed().as_nanos();
    let start = Instant::now();
    let exports = ExportTable::parse(&image, &mut budget)?;
    let imports = ImportTable::parse(&image, &mut budget)?;
    let relocations = Relocations::parse(&image, &mut budget)?;
    let index_ns = start.elapsed().as_nanos();
    let statuses = [
        ("exports", exports.status()),
        ("imports", imports.status()),
        ("relocations", relocations.status()),
    ];
    if tables {
        for (table, status) in statuses {
            write_status(out, table, status)?;
        }
        for (ordinal, target) in exports.slots() {
            match target {
                ExportTarget::Hole => writeln!(out, "export\t{ordinal}\thole")?,
                ExportTarget::Invalid(rva) => {
                    writeln!(out, "export\t{ordinal}\tinvalid\t{:08x}", rva.0)?
                }
                ExportTarget::Address(rva) => writeln!(out, "export\t{ordinal}\t{:08x}", rva.0)?,
                ExportTarget::Forwarder(forwarder) => {
                    write!(out, "export\t{ordinal}\tforward\t")?;
                    hex(out, forwarder.raw)?;
                    writeln!(out)?;
                }
            }
        }
        for name in exports.names() {
            write!(out, "name\t{}\t", name.ordinal)?;
            hex(out, name.name)?;
            writeln!(out)?;
        }
        for (module, import) in imports.entries() {
            write!(out, "import\t{:08x}\t", import.slot.0)?;
            hex(out, module)?;
            match import.target {
                ImportTarget::Ordinal(ordinal) => writeln!(out, "\tordinal\t{ordinal}")?,
                ImportTarget::Name { hint, name } => {
                    write!(out, "\tname\t{hint}\t")?;
                    hex(out, name)?;
                    writeln!(out)?;
                }
            }
        }
        for reloc in relocations.validated_entries() {
            write!(out, "reloc\t{:08x}\t{}", reloc.rva.0, reloc.kind)?;
            if let Some(adjustment) = reloc.highadj_addend() {
                write!(out, "\t{adjustment}")?;
            }
            writeln!(out)?;
        }
    } else {
        let budget = budget.used();
        writeln!(
            out,
            "load_ns={load_ns} index_ns={index_ns} exports={} export_slots={} imports={} highlow={} relocations={} read_bytes={} memory_bytes={} work={} exports_state={} imports_state={} relocations_state={}",
            exports.names().len(),
            exports.slot_count(),
            imports.entries().count(),
            match relocations.highlow() {
                Highlow::Complete(entries) | Highlow::Partial(entries) => entries.count(),
                Highlow::Absent | Highlow::Invalid => 0,
            },
            relocations.validated_entries().len(),
            budget.read_bytes,
            budget.memory_bytes,
            budget.work,
            exports.status().state().as_str(),
            imports.status().state().as_str(),
            relocations.status().state().as_str(),
        )?;
    }
    if !tables {
        for (table, status) in statuses {
            for (issue, count) in status.issues() {
                eprintln!("{table} {} ({count})", issue.as_str());
            }
        }
    }
    out.flush()?;
    Ok(())
}

fn write_status(out: &mut impl Write, table: &str, status: &TableStatus) -> io::Result<()> {
    writeln!(out, "state\t{table}\t{}", status.state().as_str())?;
    for (issue, count) in status.issues() {
        writeln!(out, "issue\t{table}\t{}\t{count}", issue.as_str())?;
    }
    Ok(())
}

fn hex(out: &mut impl Write, bytes: &[u8]) -> io::Result<()> {
    for byte in bytes {
        write!(out, "{byte:02x}")?;
    }
    Ok(())
}

struct Output<W> {
    writer: W,
    remaining: usize,
}

impl<W: Write> Write for Output<W> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if bytes.len() > self.remaining {
            return Err(io::Error::other("PE listing output limit exceeded"));
        }
        let written = self.writer.write(bytes)?;
        self.remaining -= written;
        Ok(written)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.writer.flush()
    }
}
