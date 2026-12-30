---
name: golang-reverse
description: Reverse engineer Go executables (ELF, PE and Mach-O, with or without symbols) by reading the metadata the Go runtime keeps in every build, the compiler version, modules, build settings and the function table with files and lines, with go-inspect, and then naming the functions in Ghidra. Use when you need to know what a Go program is built from, which function does what, or where to start reading a stripped Go binary.
---

# Go executables

A Go program can't run without its own metadata, so `-ldflags="-s -w"`, which removes the symbol
table and DWARF, leaves most of it in place. The function table (pclntab) still has the name,
address, source file and line of every function with code of its own. The build information has the
compiler version, the main module, every dependency with its version and hash, and the build
settings (`-ldflags`, `CGO_ENABLED`, `GOOS`, `GOARCH`, `-trimpath`). A stripped Go binary is
therefore much easier to read than a stripped C one, as long as the tools understand the layout of
the release that built it.

`go-inspect` reads that metadata without running anything, for Go 1.2 to the newest release, in
ELF, PE and Mach-O files for 386, amd64 and arm64. It treats the file as hostile and says, for every
value, whether it was read from the file or inferred.

## Setup

- `go-inspect`. The installed plugin has it built for Linux and Windows on x86-64. In a clone of the
  development repository, and in any copy on macOS or ARM, build it, and again after each update. The build needs Go 1.21 or later, whose `go`
  command fetches the toolchain pinned in `src/go-inspect/go.mod` and checks it against the Go
  checksum database. `bin/go-inspect` runs the executable for the current platform and never builds
  or downloads anything itself.

  ```sh
  python3 src/go-inspect/build.py          # bin/native/<os>-<arch>/go-inspect
  python3 src/go-inspect/build.py --all    # Linux, Windows and macOS, amd64 and arm64
  ```

- Ghidra 12.2 or later for reading code, and `ghidra_scripts/ApplyNames.java` from this repository.

## Method

1. **Identify the build.** `info` gives the format, architecture, image base, compiler version,
   module path, dependencies and build settings, and says where the function table is and what its
   addresses are relative to.

   ```sh
   go-inspect info app.exe
   go-inspect info --json app.exe
   ```

   - The version comes from the build information (Go 1.13 and later), from the
     `runtime.buildVersion` symbol, or as a range inferred from the layout of the table
     (`1.2-1.15`, `1.16-1.17`, `1.18-1.19`, `1.20+`) when neither exists. A range is all that the
     file proves, so don't narrow it by guessing.
   - `-ldflags` in the build settings often carries `-X main.version=...` and similar values, and
     the module path and the file paths of the functions show how the project is organized. Without
     `-trimpath` the paths also reveal the build machine's directories.
   - "pclntab none" in a file that has a `.gopclntab` section, or a build without version, usually
     means an obfuscator such as garble rewrote the header. go-inspect reports that and stops,
     instead of decoding a table whose layout it can't confirm.
   - `info` exits with 3, after printing what it read, when the file has a table or build
     information that it can't read. "pclntab none" or "build info none" with exit status 0 means
     that the file has none that go-inspect can recognize.

2. **List the functions.** `funcs` prints one line per function with address, size, name and the
   file and line of its `func` keyword. The JSON form adds the RVA, the file offset and the package.

   ```sh
   go-inspect funcs app.exe | grep -F -e $'\tmain.' -e $'\texample.com/app'   # module path from info
   go-inspect funcs --json app.exe > funcs.json
   ```

   - The application is in `main` and in the packages under the module path that `info` shows.
     The table names some assembly functions of the runtime without their package (`gogo`,
     `memeqbody`), so filter for the application rather than against the runtime.
     Dependencies are the module paths of the build information. The standard library is the
     packages whose first path element has no dot. The `package` field is inferred from the name
     with the rules of `debug/gosym`, and the JSON says so in `field_sources`.
   - Functions the compiler inlined everywhere have no entry, so a small helper you see in the
     source may be missing. The pclntab of Go 1.18 to 1.21 writes the type arguments of generic
     instances as `[...]`.
   - `end` is the next larger entry in the table, so the size includes alignment padding.
   - Text output writes control characters and bytes that are not UTF-8 in names and paths as
     `\xNN`, so a hostile file can't drive the terminal. Read the exact names from the JSON.
   - Functions of C code linked with cgo are not in the table. Their Go stubs are, as
     `main._Cfunc_<name>`, which tells you which C functions exist and who calls them.
   - Exit status 3 means that the listing was written and something is missing from it, such as the
     files of every function or the name, line or end of some of them. stderr says what and how many.
     Don't read a missing value in such a listing as a fact about the program.
   - `funcs` and `names` also exit with 3 when the table header counts another number of functions
     than the moduledata, which is where the runtime of Go 1.5 and later takes them from. Such a
     listing may leave functions of the program out. `info` shows it as a warning.

3. **Name the functions in Ghidra.** Ghidra's own Go analyzer handles Go 1.18 to 1.26 well, with
   types and calling conventions. It fails on Go 1.27, aborts on some 1.16 binaries and doesn't
   support versions before 1.15. In those cases, and for any build it leaves unnamed, apply the names
   from `go-inspect` before the analysis.

   ```sh
   go-inspect names --base ghidra app.exe > app.names
   analyzeHeadless ~/ghidra-projects/app app -import app.exe \
       -scriptPath <this repo>/ghidra_scripts -preScript ApplyNames.java "$PWD/app.names"
   ```

   - `--base ghidra` moves the addresses to where Ghidra loads the file. That is the preferred
     address for PE, Mach-O and ELF files linked above 0. An ELF linked at 0, such as a PIE built
     by the external linker, goes to 0x100000 (0x10000 for 32-bit). `info` shows the base Ghidra
     uses when it differs.
   - `names` refuses (exit status 4) when the text start the addresses rest on is only inferred, or
     when the sources that record it disagree, because then every address may be shifted.
     `--allow-inferred-addresses` writes them anyway with a warning, and then check a few functions
     against the disassembly before applying the list. It also refuses a `--base` that would make an
     address overflow, before writing any line.
   - Ghidra rejects spaces in names, so `names` writes them as underscores, as Ghidra's Go
     analyzer does.
   - `names` exits with 3 when it left out functions that have no name it can trust, after writing
     the others.
   - `go:buildid` (`go.buildid` before Go 1.20) is in the table but sits on data, so ApplyNames
     reports one failure for it.
   - When Ghidra's analyzer does run, give it the source lines with
     "Golang Symbols.Output Source Info" in the analysis options. For 32-bit ELF and for PE on
     ARM64, import with `-processor x86:LE:32:default -cspec golang` or
     `-processor AARCH64:LE:64:v8A -cspec golang`, because the loader doesn't choose the Go
     compiler spec there. For a build without a version string, set
     "Golang Symbols.Fallback Go Version".

4. **Go from evidence to code.** Start from a string, a JSON tag, an error message or a dependency
   and follow the references in Ghidra. Go strings are not NUL-terminated and sit packed together in
   the read-only data, so search for the bytes and not for a C string. The file and line of each
   function point to the source of the dependency, which is public for most modules at the version
   the build information gives.

5. **Confirm in the assembly.** Since Go 1.17 on amd64 (1.18 on arm64) arguments go in registers,
   and 386 always uses the stack. Every prologue compares the stack pointer with the goroutine's
   limit and calls `runtime.morestack`, which is noise for the logic. Multiple results come back in
   several registers, which the decompiler shows as a struct or an array.

## Addresses

- `va` is the address in the file's own layout, which tools that honour the preferred image base
  use. `rva` is `va` minus the image base (`ImageBase` for PE, the lowest loaded address for ELF,
  `__TEXT` for Mach-O). `file_offset` is where the bytes are in the file, absent for addresses with
  no bytes in the file.
- From Go 1.18 the table stores offsets from the start of the Go text. `info` says where that start
  came from, which is the `runtime.text` symbol, the moduledata, the table header (1.18 to 1.25) or,
  as an inference with a warning, the start of the text section. With cgo the C code comes first, so
  the section start is wrong and the moduledata is the source to trust. The `addresses` field of
  `info --json` and `funcs --json` is `confirmed`, `inferred` or `unknown` accordingly.
- When two of these sources give different starts, the addresses are `inferred` too, and the
  warnings show both values.
- A damaged file or line table leaves the functions with their names and addresses. The warnings
  say which subtable was left out, and `funcs` exits with 3.

## Limits

go-inspect treats the file as hostile and meters each analysis.

- Every byte read, by go-inspect or by the debug/elf, debug/pe and debug/macho parsers it uses,
  counts against a memory budget of four times the file size plus 64 MiB, and no single read may
  pass 1 GiB. The records go-inspect derives from the tables count against the same budget. Scans
  and searches count against a work budget of sixteen times the file plus 256 MiB.
- Each function needs its own record in the table, so the function count is bounded by the table's
  bytes, and the names and paths a listing writes by twice the table size plus 16 MiB.
- The structures the standard library parsers build are not counted byte by byte. The headers are
  checked first so that those structures stay proportional to the bytes the parsers read, and the
  parsers never see the PE and Mach-O symbol records, which go-inspect reads itself. That bounds
  their memory to a small multiple of the metered reads, but it is a bound, not an exact count, and
  go-inspect is not a sandbox. Run unknown files under the usual isolation all the same.

On the executables tried, from small fixtures to an 86 MB rclone, the analysis read at most 1.06
times the file (1.45 for garble builds, scanned in full), examined at most 1.49 times it, and the
listings wrote less than the table, so these limits only stop forged files.
`info --json` reports both budgets and what was used in its `resources` object, in bytes, as
`memory_budget`, `memory_used`, `work_budget` and `work_used`. The used values cover the analysis up
to the info output, and a `funcs` or `names` run also charges its listing.

## Beyond go-inspect

go-inspect doesn't yet read types, interfaces, struct fields and tags, inlined calls, strings or
obfuscated builds. These tools cover parts of that. Treat their output like any other evidence and
cross-check it.

- **Ghidra** recovers types, method sets and signatures for Go 1.15 to 1.26.
- **redress** (`redress types`, `redress source`) prints types with tags and a projection of the
  source tree for every version through 1.27. Its output is text only, without addresses. AGPL.
- **unstrip** resolves inlined frames at a PC (`--addr`) and recovers types for 1.2 to 1.27, and
  detects garble. It is a recent project, so pin the version and run it isolated, without network.
- **GoReSym** gives JSON with functions and types for Go up to 1.26, and its repository is archived.
- **govulncheck -mode=binary** lists known vulnerabilities of the modules and the standard library
  from the build information and the function table.
- **go version -m** prints the same build information as `info`, for Go 1.13 and later.

Mach-O universal binaries must be split with `lipo -thin` first.
