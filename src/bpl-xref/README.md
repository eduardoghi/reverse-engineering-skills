# bpl-xref PE foundation

This crate implements the PE layer for the Rust migration. The public `bin/bpl-xref`
launcher continues to run the Python CLI. The development executable reads a PE and
reports the time, counts, and analysis budget for its headers and symbol tables.

```sh
python src/bpl-xref/build.py
python src/bpl-xref/check_fixtures.py
src/bpl-xref/target/tools/bpl-pe-inspect FILE
```

Use `--tables` to inspect individual ordinals, aliases, forwarders, IAT slots and
base relocations. Names are hex encoded so arbitrary input bytes are preserved
and safe to write to a terminal. The text is a development format.

## Reading policy

- PE32 and PE32+ headers share an address mapper. A virtual address, RVA and file
  offset are different types. The mapper distinguishes file-backed data, zero-fill,
  missing bytes after truncation and gaps. Multi-byte reads stay in one file-backed
  region. Sections claim the greater of their declared virtual and raw sizes.
  Overlapping claims in the RVA or file space are rejected.
- Export tables are read by their own RVAs. Their placement before the directory
  header is supported by the existing fixtures. Only a forwarder string is
  constrained to the export directory interval, as prescribed by PE/COFF. Its
  library and target are separated at the first dot. Ordinals are interpreted
  unsigned, aliases retain name-table order and gaps remain holes.
- Imports use the lookup table or IAT as specified by the descriptor. A size
  field shorter than one descriptor permits inspecting one complete descriptor.
  Otherwise the descriptor terminator must occur within the declared size.
  Thunks and their terminators stay inside a file region, while IAT slots must
  refer to mapped image memory. Import names are borrowed raw bytes.
- Base relocation blocks are checked for extent and alignment. ABSOLUTE padding
  is omitted and HIGHADJ consumes its second word as data. Recognized types use
  their width when validating target spans. Other types are exposed as raw
  records. Delay imports and resource payload parsing belong to later stages.
- The budget limits an individual input, cumulative file reads, memory
  reservations and work. The probe scales those limits by input size with absolute
  ceilings. Work units account for scanned bytes and a sorting
  allowance. Memory charges include both reservations during vector growth.
  These counters describe work done by this crate and are not an RSS estimate
  or an isolation mechanism. The development listing also has an output cap.

The policy follows the [Microsoft PE/COFF specification](https://learn.microsoft.com/en-us/windows/win32/debug/pe-format)
and the Delphi fixture corpus. The low-level `object` layouts provide a borrowed
view of validated structures. Sections and symbol tables use the mapping and
limits above.

## Build verification

The script uses the exact toolchain in `rust-toolchain.toml` and Cargo's locked
resolver. `--offline` requires the toolchain and crate cache to be provisioned.
`--verify` builds from two source trees with remapped paths and compares SHA-256
on the same host and toolchain. CI exercises this check on Ubuntu and builds and
tests the executable on Ubuntu and Windows. The development executable runs
without Cargo or Python.

```sh
cd src/bpl-xref
cargo fmt --check
cargo clippy --locked --all-targets -- -D warnings
cargo test --locked
```
