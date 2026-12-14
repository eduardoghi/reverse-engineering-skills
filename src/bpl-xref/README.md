# bpl-xref PE foundation

This crate implements the PE layer for the Rust migration. The public `bin/bpl-xref`
launcher continues to run the Python CLI. The development executables read a PE and
either report the time, counts, and analysis budget of its headers and symbol tables
or run the experimental `strings` command.

```sh
python src/bpl-xref/build.py
python src/bpl-xref/check_fixtures.py
python src/bpl-xref/check_strings.py
src/bpl-xref/target/tools/bpl-pe-inspect FILE
src/bpl-xref/target/tools/bpl-xref strings FILE
```

Use `bpl-pe-inspect --tables` to inspect individual ordinals, aliases, forwarders, IAT
slots and base relocations. Names are hex encoded so arbitrary input bytes are preserved
and safe to write to a terminal. The text is a development format.

## strings

`strings` prints one sorted line per literal and string table entry, without addresses or
IDs, so two builds can be compared with `diff`. The Rust command reproduces the Python
contract, including AnsiString and UnicodeString headers, PChar and PWideChar candidates
found through relocated pointers, CP1252 and UTF-16LE decoding with the reference
replacement rules, control-character escaping, and RT_STRING entries labelled with the
exported name of their TResStringRec record. A file without a relocation directory uses
the header scan and the aligned word-pair fallback for records. Malformed resources and
records are skipped or reported as partial instead of hiding the usable entries.

The resource walker is bounded by the declared directory span, a per-directory entry
count, a cumulative entry count, a depth limit and a cycle check per path. Metadata and
payloads are validated separately. A directory that leaves its declared span is still
walked when its bytes are mapped, and the anomaly marks the table as partial. Literal
spans borrow one mapped file region and are decoded only when a line is built. Reads,
`memmem` and `memchr` scans, Unicode classification, `repr` construction, sorting and
output buffers all charge the budget before the work. Line and label sorts also charge
the compared width, not only the number of comparisons. Relocation targets are read
through `Relocations::scan_highlow`, which avoids materializing one record per relocation
in large packages. Unicode printability comes from a generated table for Python 3.14.10
`unicodedata` 16.0.0, not from a hand-written approximation. Partial or invalid resource
and relocation recovery is kept in the analysis result and reported on stderr, while
stdout stays identical for valid files.

## Reference index, str and flags

`str` and `flags` share a compact inverse reference index. With a relocation table,
one pass over the HIGHLOW slots stores `(target, site)` pairs sorted by target, so each
query is a binary search instead of another full scan. Without a relocation table the
fallback scans code once for the requested targets and caches the result. Complete,
partial, invalid and absent relocation states remain distinct. A partial table only
indexes validated slots, and an invalid table does not fall back to code scanning.

`str` is structural until the decoder and CFG stages. It reproduces the Python
no-Capstone path for `describe` and for raw CP1252 and UTF-16LE matches, with a
precomputed prologue index and the exported-function neighbours. `flags` reproduces the
Rizin flag names, import thunks, literal sanitization, collision suffixes, range mode and
stderr counts. The experimental commands use a bounded memory and work floor so dense
small packages with large relocation tables still fit, while the absolute caps remain.

## DFM forms

`dfm` reads RCDATA resources whose payload starts with `TPF0`, using the same bounded
resource walker as `strings`. The binary reader keeps typed integer, float, string,
identifier, set, list, collection and binary values. Text and JSON serializers consume
the same tree. Collections retain their optional index and property order, and the
`--no-geometry` filter is applied during serialization without cloning the tree.

Extended and Currency values keep their original encoding in the tree. Extended is
decoded as an IEEE 80-bit value with one correctly rounded scaling. Canonical normals
have a nonzero exponent and the explicit integer bit set. A nonzero exponent with a
clear integer bit is an unnormal, which x87 does not support, so it becomes NaN while
its bytes stay in the tree. Exponent zero with a clear integer bit is the canonical
subnormal encoding, and a clear integer bit with an all-ones exponent is a
pseudo-infinity or pseudo-NaN, also reported as NaN. This corrects the intermediate
`ldexp` underflow and the `mantissa << 1` test in the Python command. Currency is divided by 10000 with a single correctly rounded integer
ratio, so converting the integer to f64 first cannot round twice. A child position must be
an integer value; any other type is rejected so no unescaped text reaches the serializer.
The `--no-geometry` filter removes geometry properties from objects and collection items,
as the Python command does, but not from values inside lists.

The command supports listing, selection by resource, class or object name, text output,
JSON, events, PE32 and PE32+. Resource recovery states and diagnostics are reported on
stderr.

`--events` associates identifier properties with methods. A property is an event when
its name starts with `On` or when its handler is a method of the class that owns the
form or inline frame, which covers names such as `BeforePost`. An exact exported method
of the owner class comes first. Otherwise the published method tables of the owner class
and its ancestors are searched in order, so an override in a derived class wins. When
the ancestry continues in another module, the output names that module instead of
guessing. Without an exact or published match, exported methods with the handler name
are printed as guarded candidates, at most ten, and no candidate is chosen. An
unresolved handler with no candidate gets an explicit diagnostic. Collection items are
traversed and their component path includes the property and item index.

Exported and published targets must be file-backed code. An exported method pointing at
an invalid address is omitted and counted as skipped, while a published method with an
invalid target is shown as a guarded line with its target kind. Homonymous classes in
different units keep their unit in the exported index. Matching exported names that
point at one address are treated as aliases, but distinct addresses for the same class
and method stay guarded and name the unit ambiguity instead of being called exact.
When a derived published table is only partially recovered, a recovered method is still
proven, but a miss no longer falls through to a base method as a normal match because
the missing entries may hold an override. A partially recovered export table also makes
an exact or published association unproven, because a missing name could point at another
destination or take precedence. A valid export that shares its class and method with a
discarded invalid target is presented as guarded for the same reason. Partial or invalid
method, ancestry, export and import tables are reported on stderr.

The DFM commands use a bounded memory floor so large form packages fit the cumulative
parser and serializer accounting while the absolute caps remain in force.

## Instruction decoder

The `x86` module is the bounded 32-bit decoder built on `iced-x86`. It is an
internal foundation for the later commands and does not add a public CLI
command yet.

Decoding reads at most 15 bytes from one mapped, file-backed, executable RVA
region. It never crosses a section boundary, never reads zero-fill or truncated
bytes, and distinguishes an invalid instruction, a truncated instruction, an
unmapped address, an unbacked region and a budget failure. An invalid
instruction never supplies a length for control-flow advancement. `Decoder::new`
also rejects PE32+, non-I386 machines and images whose range leaves the 32-bit
address space.

The typed IR keeps the address, length, mnemonic and `Code` identity, explicit
operands, register and memory access, conditional access, flags, segment
prefixes, absolute and relative targets, stack effects and implicit memory.
General registers are stored as masks, partial writes retain their 8, 16 or 32
bit width, and memory operands retain base, index, scale, displacement, size,
address width and effective segment. Sixteen-bit forms use SI/DI, thirty-two-bit
forms use ESI/EDI, and string destinations keep ES while source overrides such
as FS remain visible. Repeated string accesses keep their element width and
conditional access, and an implicit memory access equal to an explicit operand
is not reported twice. The IR is fixed-size and contains no heap allocation.
Instruction is 184 bytes, Operand 16, MemoryOperand 12 and Access 76 on the
pinned toolchain. The 15 original bytes are not duplicated because they can be
recovered safely from the original `PeView` using the address and length.
`stack_pointer_increment` is only iced's push/pop/call/ret and fixed-adjustment
delta. It is not a complete model for `leave`, `mov esp, ebp`, `add esp, reg` or
`xchg esp, reg`.

The fixed-size masks aggregate general registers by their 32-bit index. Write
widths are kept, but AL and AH both map to EAX, and reads are not split by
width. The exact accesses, including LAHF/SAHF and explicit AL/AH operands, are
available from `Decoder::for_each_exact_register_access`, which re-decodes the
original bytes and charges the work to the budget. The fixed arrays for other
registers and implicit memory are bounded; `Access::is_complete` is false when
an exceptional instruction such as SKINIT, PUSHAD or ENTER with maximum nesting
exceeds them, so a truncated access list is never presented as complete.
Consumers must check `Access::is_complete`, and stage 4 must recover the full
implicit memory effects before using them in dataflow.

`Decoder::new` charges the iced factory collections before semantic
collection. iced has no API to reserve these capacities. The generated
`add_implied_accesses` arms bound implicit registers at 82 and explicit
operands add at most 10, while ENTER with nesting level 31 adds 62 implicit
memory writes. The charge therefore covers 320 register entries, 256 memory
entries and 40 work units per instruction, including the cumulative `Vec`
growth from the default capacities 10 and 8.

A separate compatibility renderer reproduces the initial Capstone text used by
the Python command. It is not used for semantic decisions. The preserved probe
corpus matches, with documented formatting differences. Capstone prints
`0x411000` for `66 e9 fc ff` while iced, GNU objdump and ndisasm agree on
`0x1000`. Capstone also formats a few negative logical immediates as hexadecimal
while the renderer keeps the signed value, and it hides the implicit `xlatb`
memory operand that the IR retains.

## Code index

`CodeIndex` builds one ordered start index per image from the export table,
published method entries, virtual method slots, direct call targets and Delphi
prologue bytes. It reuses the parsed `ExportTable`, `ImportTable` and
`ClassIndex` and does not duplicate their parsers. Export, published-method and
VMT targets are accepted only when `method_target` classifies them as
file-backed code. Import slots, zero-fill, truncated regions and addresses
outside executable code are not usable starts.

Export names are classified as `Function`, `Data` or `Unknown`. Resourcestrings
and class VMTs in CODE are kept in `exports()` with `Data` kind but are not
promoted to function starts. Unknown names remain candidates with
`EXPORT_UNKNOWN` evidence, and mangled `$` names stay functions even when they
start with `@` or contain `_`.

Every start keeps an evidence mask. Exported and published-method starts are
metadata evidence. VMT slots, including the negative TObject slots allowed by
the detected layout, direct calls and prologues are candidates. A call
target found in raw bytes does not prove that the address is an instruction
start, and a boundary match does not prove that it is a function. The `boundary`
helper checks four-byte alignment and the same previous-byte patterns used by
the Python implementation, reading the previous bytes through `PeView` and only
within the same mapped region. A file-backed executable section start is a
structural boundary with `SECTION_START` evidence, not a confirmed function.
The heuristic remains a heuristic.

The index records export and relocation table states, published-method table
states, import states, virtual classes without a known end, truncated or
unreadable executable sections and counts of rejected call and prologue
candidates. The VMT walk is
limited to the file-backed region and reads only complete four-byte slots.
Queries use binary search over one sorted vector. Aliases keep separate export records but merge
into one start with all evidence bits.

Starts are collected in a budgeted hash table and sorted once. The index charges
memory, every export entry, per-candidate work, rejection paths, hash growth,
transfer, comparisons and sorting. Queries by binary search are not charged by the index. Consumers
that iterate `starts`, `metadata_starts`, `candidate_starts`, `exports` or
repeat `previous_start`/`next_start` must charge their own work first. No CFG,
block recovery, exception handler or jump-table logic is part of this stage.

## VMT and RTTI

`vmt` finds Delphi classes through the `vmtSelfPtr` self pointer in both supported
layouts, the -0x4C slots of Delphi 2 to 2007 and the -0x58 slots of Delphi 2009 and
later. With a relocation table only relocated dwords are tested; an absent table
falls back to aligned dwords in each section. A candidate is kept only when the
layout's class name slot points at a printable ShortString. The layout with more
classes wins, and a tie keeps the older layout, as the reference does.

The class index stores the VMT, name and interface table entries once. Parent cells
resolve either to another class in the image or to an import slot; the imported name
is shortened only in the class listing, while the ancestry line keeps the full import
name. Published method and field tables are read with explicit lengths. Every compound
record, including its header and name, must fit in one file-backed mapped region.
Fields resolve their class through the class cell table, including imported classes.
The structure marks built from class cells, VMT header pointers and interface method
tables bound virtual slots and published tables, so a slot past the next structure is
not reported.

The relocation state is kept in the index. An absent directory allows the aligned
dword fallback. A present directory, even one that is damaged or has no readable
bytes, is never silently replaced by that fallback. Partial relocations only expose
validated records, and `vmt` reports the state and issue counts on stderr. Candidates
also record whether they came from relocations or from the dword scan.

Method, field, field-class and interface tables have their own complete, partial,
invalid and absent states. The status and issue counts reach `VmtReport` and the CLI.
A field class cell that cannot be read or an index outside the class table damages
the field-class state, while a readable reference to a class outside the image stays
a legitimate unknown. An ancestry chain interrupted by a cycle or a corrupt parent
is partial, not complete, and the invalid parent is kept in the list report.

`enum` scans the file once for `tkEnumeration` type infos and matches each requested
name whole or as the part after a class qualifier, case-insensitively. It validates
the ShortString length, the OrdType byte, the value range and every value name, and
resolves a subrange base through a local cell or an import slot. A local base must be
a complete `tkEnumeration` with valid value names, the same OrdType, and a range that
contains the subrange. An imported base is labelled external and not verified. A complete names
table and a validated base stay distinct from a structure whose names or base could
not be recovered. The output labels the last case instead of claiming a subrange.
A file offset that maps to more than one RVA is reported as ambiguous and skipped.
The whole record must fit in one mapped region; overlay candidates without an RVA are
reported and skipped, avoiding the Python traceback.

`vmt --names` only exports published methods whose address is a plausible byte in
file-backed executable code. Import slots, zero-fill, padding without content,
truncated regions and addresses outside executable sections are counted and reported
on stderr, not sent to Ghidra. This stage does not confirm that the byte is a real
function start; that needs the decoder and CFG from a later stage. `vmt` and `enum` reject PE32+ images, keep the Python exit codes
for absent classes and types, and escape names from the file before writing. Virtual
slot and interface metadata are exposed through `ClassIndex` for the later `vcall`
stage; call resolution is not implemented here.

## Reading policy

- RVA mappings are unique. Physical byte ranges may alias. Reverse lookup visits every
  matching RVA through an interval index. Regions distinguish available file bytes,
  declared content zero-fill, alignment padding with or without file backing,
  missing raw bytes and unmapped gaps. Readable spans stay within one file-backed
  mapping. Conflicting virtual ranges are a structural error.
- Round a nonzero VirtualSize up to SectionAlignment to obtain the virtual extent.
  Use SizeOfRawData in that calculation only when VirtualSize is zero. Raw backing is
  capped by the resulting virtual extent. The declared physical extent and actual
  available bytes remain separately observable. The mapped image extent rounds
  the declared SizeOfImage to SectionAlignment while keeping both values. This
  mapper uses the 4 KiB page
  convention of the tested Delphi corpus. Below that alignment it requires equal
  FileAlignment and SectionAlignment and matching file offsets and RVAs for backed
  sections. For page-aligned images it uses a 512-byte sector origin for raw
  offsets, without inferring file bytes past the declared raw end.
- Export tables have their own RVAs. This permits arrays before the directory
  header that the existing fixtures require. Forwarder strings stay in the directory
  interval. The parser distinguishes holes, invalid raw targets, forwarders and
  mapped addresses. Invalid associations are skipped and counted. Aliases retain
  name-table order, and indexes only confirm mapped targets.
- Imports read descriptors up to the null terminator inside a single backed region.
  Short, zero or overlong directory sizes are recorded. An undersized directory
  can still produce a complete table with a warning. Malformed descriptors and
  thunks do not erase validated records. Overlapping IAT slots are ambiguous and
  produce an error.
- Base relocation blocks are checked for extent and alignment. Truncation stops
  the block walk and keeps validated earlier records. A block with an unaligned
  page RVA is skipped as declared. An out-of-image target is excluded. ABSOLUTE
  padding is omitted. HIGHADJ consumes its second word as data. Other types may
  be exposed as raw records with architecture-specific semantics.
- Table states are absent, complete, partial and invalid. Partial tables contain
  validated entries and evidence of damage. Invalid tables have no usable entries.
  Absent directories have no damage. The HIGHLOW API exposes these states
  explicitly so a caller can distinguish byte-scan fallback from incomplete data.
  Limit, allocation and arithmetic failures propagate as errors. The development
  listing emits state and issue records alongside the data.
- A budget covers file I/O, requested memory and processing. File I/O reserves
  the bytes requested from disk and one EOF-check byte per input. Reading an
  in-memory slice charges work rather than I/O. Plan a shared budget from known
  input sizes using `Limits::for_inputs` and reuse it across image loads and table
  parsers. The per-file cap still applies, vector growth is charged cumulatively,
  and the debug listing has an output cap. These counters measure accounted work
  and do not express actual RSS or isolation.

Sources for the mapping policy are Microsoft's format, the Corkami samples and
the Wine implementation, with repository fixtures and real Delphi binaries as
compatibility checks. The parser models a bounded static view of image mappings.
[PE/COFF specification](https://learn.microsoft.com/en-us/windows/win32/debug/pe-format)
[Corkami PE notes](https://github.com/corkami/docs/blob/master/PE/PE.md)
[Wine image mapper](https://github.com/wine-mirror/wine/blob/master/dlls/ntdll/unix/virtual.c)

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

## CFG

`cfg` builds control-flow graphs on demand from a validated `PeView` and its
`CodeIndex`. It stores compact blocks and edges, not the 184-byte `Instruction`
IR. Instructions are re-decoded from the mapped image when a later stage needs
operands, text or accesses. A `Flow` keeps 16-byte `BasicBlock` records, 8-byte
`Edge` records, 12-byte `CallRef` records, 12-byte `UnresolvedEdge` records and a
sorted block index. `CallRef` and `UnresolvedEdge` keep an explicit presence flag
so an unknown target is not confused with RVA zero.

`FLOW_LIMIT` is an address span of `0x40000` bytes, measured from the flow start
and clipped to the containing section. It is not an instruction count.
`FLOW_CACHE_ENTRIES` limits the cache to 32 simultaneous flows by count and is
neither a work nor a memory budget. Instruction, block and edge limits are
separate.

### Budget

`CfgBudget` is a child of the session `Budget` and never creates an independent
allocation ceiling, because every reservation and every CFG-owned work unit is
charged to the parent first. Decoder work is charged by the decoder itself. The
CFG observes the parent's work counter before and after the call and attributes
the difference to initial decoding or reconstruction without charging it twice.
The decoder factory memory is reserved by the decoder in the parent and mirrored
in temporary accounting during the build.

The budget tracks temporary memory, retained memory, total live memory, peak live
memory, cumulative allocations, session work, per-flow work and work spent
re-decoding. The limits are `temp_live_bytes`, `cache_live_bytes` and
`total_live_bytes`, all below the remaining parent budget. Collections charge
their effective capacity when they grow, including blocks, edges, calls,
unresolved references, the temporary decode map, the pending queue, the leader
set and cache administrative entries. Releasing temporary or cache memory lowers
live bytes only. Cumulative allocations and work are never restored, so eviction
cannot make room by forgetting what was already spent.

Decoding reserves construction work and temporary bytes for finishing the
decoded prefix in both the internal quotas and the remaining parent budget. The
decoded map is already ordered, so finalization iterates it directly without a
candidate vector or sort. Leader and unresolved-key collections, block and edge
capacity, reachability arrays and in-place normalization are all charged before
the operation. Normalization compacts blocks, edges and calls without changing
the ordered block index until all reachability lookups finish. If the
normalization budget cannot be reserved, the result is discarded as an empty
coherent partial flow with an explicit reason instead of keeping possibly
disconnected blocks. The completion contract does not present a flow as complete when
a required fallthrough or branch continuation was stopped by span, section or a
quota. The pending target is kept as an unresolved `Deferred` or `OutsideSpan`
reference with the partial reason. The `single_flow_bytes` limit is checked
during construction and again before returning. A retained flow larger than the
limit is discarded as an empty partial flow with `SingleFlow`, avoiding vector
capacity loops and partially rebuilt edge ranges.

`CfgBudget::build_flow` returns the immutable `FlowLease`. Dropping the lease
releases the retained bytes recorded in private fields. Several leases can
coexist, and the budget stays queryable while they are alive. The lease does not
expose mutable access to vectors or byte counters. Temporary construction
memory is transferred to retained accounting without charging the parent
again. The decoder factory is reserved as temporary memory before the decoder is
constructed. The cache uses the same retained accounting and evicts entries to
stay within its count and memory limits.

### Cache

`FlowKey` contains the full `ImageId`, the start VA and the complete
`FlowOptions`, not a hash of the options. `ImageId` comes from `PeView` and must
match `CodeIndex::image_id()` and `ImportTable::image_id()`. A mismatch is an
error, never a cache hit. The cache is LRU by both entry count and live bytes.

A `Complete` flow is reusable. Partial flows built under a failed quota are
returned through the scratch slot and are not inserted in the cache. Eviction
does not try to finish a partial flow in place. The reference returned by
`FlowCache::get` borrows the cache, so a consumer cannot retain a flow across
eviction. On eviction only live bytes drop. Counters record hits, misses,
evictions, reconstructions and uncached results, including flows that exceeded
the single flow limit.

A cache binds to the first `CfgBudget` session that uses it. Queries and clear
from another budget return `SessionMismatch` without touching entries or
accounting. Dropping the cache without calling clear releases its entries,
scratch and administrative capacity in the bound session. `HashMap` and
`VecDeque` capacity is charged before growth and released only when the cache
shrinks or is cleared or dropped. Administrative bytes use the real
`size_of::<FlowKey>()` and `size_of::<Flow>()` plus conservative hashbrown and
queue-slot overhead, with cumulative growth charged before the operation. The
32-entry and memory limits are both rechecked after eviction attempts, so a
failed eviction charge never allows an extra entry to be inserted. Eviction work and LRU updates are charged
before they run. The reconstruction history is reserved before the key is
pushed and skips the entry if the reservation fails.

The cache keeps the last 128 evicted keys to classify a miss as a reconstruction.
A miss for a key older than that window is counted as an initial build. The
re-decode quota is therefore not an absolute bound on all rebuild work. The
session work quota is the absolute bound, and the re-decode quota bounds the
reconstructions inside the window plus boundary and semantic redecoding. The
history size stays fixed.

### Boundaries and evidence

The pending queue is ordered by address, so decoding always processes the lowest
pending target. A new instruction is rejected when its start lies inside a
decoded instruction or when its extent would overlap a decoded instruction at a
higher address. The lower start address wins deterministically, a rejected target
becomes an `InsideInstruction` unresolved reference, and blocks are built from
the resolved instruction set only. The same resolution is also applied as a
safety pass over the sorted candidates. A branch to a decoded instruction
boundary splits the block, and blocks are never emitted with overlapping ranges.
Blocks end at branch targets, after conditional or unconditional transfers and
after terminators. Interrupt, exception and indirect-branch instructions end the
flow without a fallthrough. A far branch is recorded as `FarBranch` without
following a target. A conditional branch with an invalid target still
records its valid fallthrough.

Only strong metadata (exports with function names, published methods and VMT
slots) marks a transfer as an exit to another function. `DIRECT_CALL`,
`PROLOGUE`, `SECTION_START` and `EXPORT_UNKNOWN` are not promoted and do not stop
a flow. `ExportKind::Data` never becomes a function start. An exit to a separate
function is recorded as `TargetFunction` without making the flow partial. A
target equal to the flow entry is never treated as an exit.

A call reference is created only from an instruction reached by a valid decoded
sequence. Each entry keeps its own site, optional target and classification
(`Local`, `ImportUnambiguous`, `ImportAmbiguous` or `Unresolved`). Two calls to
the same target remain two references. Calls do not expand the target flow. A
raw `E8` byte inside another instruction or in data does not create a reference.
A direct call whose target equals an import slot address is a local call to
that address, not proof of a call to the imported function. An indirect call is
resolved only when its operand is a 32-bit absolute memory slot without base,
index or segment prefix. The slot is looked up with both `slot_at` and
`by_slot`, so unambiguous and ambiguous import slots stay distinct. Other
indirect calls remain unresolved with an explicit reason.
Indirect branches record an unresolved `IndirectBranch` reference and do not make
the intraprocedural flow partial. `Near16` keeps the effective 16-bit target
produced by the decoder and is rejected only when that value does not map into
the image.

### States

`Complete` means complete within the enabled scope. Exception handlers, jump
tables and the final `stack_pointer_increment` model are not implemented, so a
flow that reaches only ordinary code is still complete. An unresolved indirect
call or indirect branch does not make the intraprocedural flow incomplete.

`Partial` carries a reason, either a resource (`Span`, `Instructions`, `Blocks`,
`Edges`, `SessionWork`, `FlowWork`, `LiveMemory`, `CacheMemory`, `SingleFlow` or
`Redecode`), an invalid instruction, a structural conflict or an unresolved
target. A flow can also be partial because of `InvalidInstruction`, with valid
prefix blocks preserved. `Failed` is reserved for an invalid start, image
mismatch or internal inconsistency. `SessionMismatch` rejects a cache bound to a
different budget session. Invalid instructions, overlaps and quotas
stay distinct, and a quota failure never surfaces as a fatal `Error::Limit`.

### Measurements

The probe builds real flows and reports budget and cache counters:

```sh
cargo run --release --example cfg_probe -- build FILE 200
cargo run --release --example cfg_probe -- alternate FILE 40 4
cargo run --release --example cfg_probe -- dump FILE 0xSTART,0xSTART
```

On package B, 200 metadata flows took 11.8 ms, 23 832 instructions,
1 302 blocks, 21.4 KiB for the largest flow, 542 KiB peak live memory and 4.2 MiB
cumulative allocations. package A took 3.5 ms, 7 402 instructions,
5.1 KiB largest flow, 376 KiB peak and 2.3 MiB cumulative. All 400 metadata flows
were complete. Alternating over 40 flows with a 32-entry cache produces only
misses, 120 reconstructions in 160 queries and about 2.4 times the work of
distinct builds, far below the re-decode quota. These caps are initial values to
be validated on wider corpora, not proven ceilings.
