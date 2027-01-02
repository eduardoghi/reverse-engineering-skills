# bpl-xref

This crate builds two programs. `bpl-xref` has the commands `strings`, `str`, `calls`,
`flags`, `dfm`, `vmt`, `vcall`, `enum`, `case` and `fingerprint`. `bpl-pe-inspect` reports
the time, the counts and the analysis budget of the headers and symbol tables of a PE. The
public `bin/bpl-xref` launcher runs the Python command.

```sh
python src/bpl-xref/build.py
python src/bpl-xref/check_fixtures.py
python src/bpl-xref/check_strings.py
src/bpl-xref/target/tools/bpl-pe-inspect FILE
src/bpl-xref/target/tools/bpl-xref COMMAND FILE [ARGUMENT...]
```

Use `bpl-pe-inspect --tables` to inspect individual ordinals, aliases, forwarders, IAT
slots and base relocations. Names are hex encoded so arbitrary input bytes are preserved
and safe to write to a terminal. The text is a development format.

## Command line

The first `--` ends the options of every command, so a file or a needle that starts with
a dash can follow it, as in `bpl-xref str FILE -- -x`. It stands after the command name.

The exit status says whether the answer is whole. The first row that holds gives it.

| Case | Status |
| --- | --- |
| The reader of a stream left, unless standard output failed in another way | 141 |
| The command line is wrong. No file is opened | 2 |
| The file cannot be read or is malformed, or a stream did not take what the command had to say | 1 |
| Something that the command gives is missing from the answer, or a quota stopped the command | 2 |
| There is no answer, as for a name that the file does not have | 1 |
| Any other case | 0 |

`vcall` reads its addresses after its files, as the Python command does, so an address that is
not hexadecimal ends it with 1.

An answer lacks something when a quota or a limit ended before the whole of it, when a table
or the resources of the file were read in part, when a file of `--with` was not used because it
cannot be loaded with the others ([Images and classes](#images-and-classes)), when the file ends before the bytes that its
sections declare, when a form that it names cannot be read, when `enum` or `vmt --names`
skipped a structure, and when a literal, a class or a type was left out for its length or for
letters outside ASCII and counted. What the command found is written before,
and a line on standard error always says what is missing. A search that found nothing also
ends with 2 when a part of it is missing, since the absence is not proven. A doubt that the
answer itself describes, such as `ref?`, `probably`, `reached from`, `owners disagree`, a line
of `evidence:` or `partial: open path`, is not a missing part. Neither is `nearest prologue` nor
`no owner was found` in `calls` and `str`, though a limit of a single flow, such as the one of
its edges, may have emptied the flow that held the address. `case`, `vcall` and `fingerprint`
tell that limit, and `case` also tells the ones of the search for the bound of a table.

A quota or a limit that stops a command before its end, as `FILE: memory limit exceeded` or
`FILE: file size limit exceeded` says on standard error, also ends it with 2, in every command
and for a file of `--with` too, whether a part of the answer is written or not. The status 1 of a
search always comes from a search of all that the command reads in the file. What it never reads,
such as a PChar with a letter outside ASCII, is in its section below.
The Python command does not make this difference, and ends with 0 when a part is missing.

When the reader of standard output leaves, as in `bpl-xref ... | head`, the command ends
without a message and with status 141, the one a shell shows for a program that
`SIGPIPE` ended. The Rust runtime ignores the signal, so the binary tells the case from
the error of the write. It is of kind `BrokenPipe`, which the standard library also gives
to `ERROR_BROKEN_PIPE` and `ERROR_NO_DATA` on Windows, or of kind `ConnectionReset` when
the output is a socket, as some programs give their children, and its reader closes it
with data still unread. Any other error of the output, such as a full disk, prints
`bpl-xref: cannot write output: ERROR` and exits with status 1, without naming the file
that was analysed. These rules hold for the help texts too. A command that has nothing to
write to a reader that left keeps its own status and message.

A standard output open only for reading, as with `1</dev/null`, refuses the write, and that
is an error like a full disk. One that is closed, as with `>&-`, takes the answer without an
error, because the standard library puts `/dev/null` in its place before the command starts
and, on Windows, takes a missing handle as written. The command then exits as if the answer
had been read, with status 0 when it succeeds.

Diagnostics go to standard error under the same rules. A reader that left there, as in
`2>&1 | head`, also gives status 141. A diagnostic lost to any other error leaves a wrong
command line with its status 2, and makes any other run exit with status 1, since its
summary, its warnings or what its answer lacks are gone. When standard output also fails, the
status is the one of its failure, whatever happens on standard error. A full disk on
standard output with a closed pipe on standard error gives status 1, and a closed pipe
on standard output with a full disk on standard error gives status 141.

A path or an argument in an error message is escaped, so a file name can't move the
cursor, break a line or reorder it in a terminal. Controls, format characters and line
separators of Unicode 16 become escapes such as `\u{1b}`, bytes that are not UTF-8
become `\xff`, a lone surrogate of Windows included, and every other character stays
as it is. An unknown command, address or export name is quoted with the escapes of Rust
or of Python.

## strings

`strings` prints one sorted line per literal and string table entry, without addresses or
IDs, so two builds can be compared with `diff`. The Rust command reproduces the Python
contract, including AnsiString and UnicodeString headers, PChar and PWideChar candidates
found through relocated pointers, CP1252 and UTF-16LE decoding with the reference
replacement rules, control-character escaping, and RT_STRING entries labelled with the
exported name of their TResStringRec record. A literal has at most 65,536 characters. The longer
ones are counted on stderr, by `str` and `flags` too, and so is a PChar of more than 4,095
characters or a PWideChar of more than 4,096. They are all read to their end, to tell them from
data, until what each kind of text has past its limit adds up to the size of the file. After
that, as when sections share bytes, a literal counts as too long by its header and other texts
by their first bytes, read again at each address. A PChar with a letter outside ASCII is not
recognized. A file without a relocation directory uses
the header scan and the aligned word-pair fallback for records. Such a file gets no PChar or
PWideChar line from `strings`, nor a flag for one from `flags` without a range, and neither
command warns about it. With a range, `flags` reads a pointer at every address in it and still
finds them. Malformed resources and records are skipped or reported as partial instead of
hiding the usable entries.

The resource walker is bounded by a per-directory entry
count, a cumulative entry count, a depth limit and a cycle check per path. Metadata and
payloads are validated separately. A directory that leaves its declared span is still
walked when its bytes are mapped, and the anomaly marks the table as partial. Literal
spans borrow one mapped file region and are decoded only when a line is built. Reads,
`memmem` and `memchr` scans, Unicode classification, `repr` construction, sorting and
output buffers all charge the budget before the work. Line and label sorts also charge
the compared width, not only the number of comparisons. The list of the export names by
address pays, before it visits any, one unit per name and the search of its ordinal
among the slots without an address. Relocation targets are read through
`Relocations::scan_highlow`, which avoids materializing one record per relocation in
large packages. That pass checks each target against the headers or the section that
held the previous one, and searches the section table, paying first, only for a target
outside them. `Patched` gives each consumer the dword at the target from the region that
the pass found, and only bytes that start in another region take, and pay for, one more
search. Unicode printability comes from a generated table for Python
3.14.10 `unicodedata` 16.0.0, not from a hand-written approximation. Partial or invalid
resource and relocation recovery is kept in the analysis result and reported on stderr,
while stdout stays identical for valid files.

## Reference index, str and flags

`str`, `calls` and the lists of callers use a compact inverse reference index, and
`flags` reads the relocations by itself. With a relocation table,
one pass over the HIGHLOW slots stores `(target, site)` pairs sorted by target, so each
query is a binary search instead of another full scan. Without a relocation table the
fallback scans code once for the requested targets and caches the result, and `str`
requests the targets of all its needles together. Complete,
partial, invalid and absent relocation states remain distinct. A partial table only
indexes validated slots, and an invalid table does not fall back to code scanning.

`str` runs on one `Analysis` session. It finds the raw CP1252 and UTF-16LE
matches, the literals and resourcestrings and their references as the Python
reference does, then asks `Analysis::operand_claims` once for every reference in
code, with the value its bytes encode, so the claims depend on the set of
references and never on the order of the needles. Each reference prints two
kinds of evidence apart. `ref?` instead of `ref` marks a pointer that no exact
flow confirms as the operand of an instruction, and the reference stays listed.
The owner line says no more than the owner claim:

| Owner claim | Line |
| --- | --- |
| `Exclusive` | `function 0x...`, the line of the Python reference |
| `Reached` | `reached from 0x..., not proven exclusive`, and `(the table at 0x... may end before it)` when that is the only doubt |
| `Conflict` | `owners disagree (0x... or 0x...)` |
| `Probable` | `probably in 0x... (partial flow, not verified)`, or a greedy, open or unreliable flow |
| `NotRecovered` | `nearest prologue 0x..., not checked to reach it`, the line of the Python reference without Capstone |
| `NotAnalyzed` | `owner not determined (work budget)`, or memory, re-decode budget, flow or batch limit, then the nearest prologue line |

When only a call or a jump says that a function starts where the line names one
(`Strength::Caller`, see [Code index](#code-index)), the next line is `only a
call or a jump says a function starts there`, or `only calls or jumps say that
functions start there` below `owners disagree`. It stands where the prologue
line would, which these claims do not print.

`str` places each raw match by binary search. A match inside a string table is
left to the resourcestring lines, and one that starts past the first byte of a
literal or PChar holding the needle is part of that text. The string tables are
merged into disjoint ranges once, and the interiors of the holders once per
needle, so a match costs the bits of their number and not one unit for each of
them. A merge pays its ranges before taking them, and each comparison of its
sort before making it, since the file chooses their order. A short needle held
by many literals can still be refused, by memory, since the lines of its matches
are kept until the claims are answered.

The export names that `str` and `calls` read are paid too. The list of the
exports around a site pays each name before classifying it, whether or not it is
listed. A resourcestring line of `str` pays each search before making it, of its
id among the texts and the records and, for each record, of its export name and
of its references. The records of an id come in the order in which the scan of the
relocations, or of the aligned pairs without them, finds them. The Python
reference takes the relocations from a set.

A frame stub that links an owner adds where the stub starts. The nearest
prologue (`55 8b ec` before the site in its section) and the exports around the
site are structural, built from the literal catalog, so a query without
references in code builds neither the code index nor the CFG session.

The lines are paid before the claims are asked. `str` first charges the lines
as they print without attribution (every reference in code marked `?` and its
nearest prologue, as the Python reference without Capstone prints it), then a
bound on the owner line of each reference in code, and the indexes and the session
get what is left. The bound is the worst owner line with its indented copy and,
for a reference without a structural line, the vector of its lines. A quota that
stops the indexes of the Locator leaves every site not analyzed, as one that
stops the batches does. Printing runs on a budget limited to what was paid, so
it never runs out after the claims, and a line that cost more than its bound
would be refused rather than charged to nobody. stderr ends with the owner line of
`WorkSummary`, an operand line and, when a reference has `?`, a note on the
mark. A budget that pays the lines but not the owner bound, or a quota that
stops the query itself, prints the lines without owner lines and with every
reference in code marked `?`, since no flow confirmed any operand, and says so
on stderr. Neither answer is whole (see [Command line](#command-line)).

`flags` prints no reference lines, as in the Python reference, so it does not
use the claims. It reproduces the Rizin flag names, import thunks, literal
sanitization, collision suffixes, range mode and stderr counts. The two tables
that keep the flag names unique are paid in full before each growth, from a
bound on what the standard hash table requests, with the old table still charged
while the entries are copied. The commands use a bounded memory and
work floor so dense small packages with large relocation tables still fit, while
the absolute caps remain.

## calls

`calls` lists the direct calls and jumps and the relocated pointers that lead to each
target, a hex address or an exact export name (a hex reading wins, so `face` is
0xface), in the order of the arguments and without repetition. A hex value is read as
Python `int(x, 16)` reads it, so a negative value or one above 64 bits is a target
without sites, written as the reference writes it, and the arguments follow argparse,
which takes a dash before a digit as a value. `sites::scan_direct_sites`
finds the same sites as the Python scan, every `E8`/`E9`, `0F 8x` and `7x`/`EB` whose
target is queried, in the file bytes of each executable section. It shares the loop
over direct calls with the code index, charges three units per byte for each block of
4 KiB before reading it, one search per candidate and 13 units per site found, which
pay for its place in the order of its block, and keeps the last address of the
last block scanned in full when a quota stops it. The sites found by then are in
order. A `jcc rel32` that ends at the last
byte of its section counts, which the Python scan misses by one byte. Pointers come from
the reference index, as in `str`.

Every site of every target is claimed in one analysis session, the branches with
`Analysis::branch_claims` and the pointers with `Analysis::operand_claims`, so the
claims depend only on the set of sites. A branch site is printed plain when an exact
flow confirms an instruction start there (or the checked start of an exception stub),
marked `?` otherwise, calls included, and left out only when the claim proves it inside
another instruction or table. A pointer in code is printed plain when an exact flow
confirms an instruction whose operand field at the site encodes the target, and marked
`ptr?` otherwise, such as a matching value inside another instruction or a pointer in data
that no metadata recognizes, like the self pointer of a VMT. It is never left out. A
pointer outside code stays plain, with its section line. The Python reference marks no
pointer. The lines below each site are those of `str`, from the same renderer
(`commands::Describer`). That is `in section NAME` outside code, and otherwise the owner
line of the table above, the nearest prologue when no flow names an owner, and the `prev
export` and `next export` lines.

stderr gets the work summary of the session. The owner and site counts cover every
site, branches and pointers, and an enumeration that a quota stopped is reported as
incomplete. A target without sites then says that the search stopped instead of
claiming that it has no references, and a target with sites ends with a line saying
that more may exist. Both lines name the quota that stopped the enumeration, `(work
budget)` or `(memory budget)`, the cause of the enumeration line in stderr. The sites left out as inside another instruction or table are
counted only in stderr. A target whose every site was left out says that it has no
references, as the reference does for the jumps it drops, so stdout keeps the text
of the reference where both agree.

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
pseudo-infinity or pseudo-NaN, also reported as NaN. The Python command differs
in the underflow of an intermediate `ldexp` and in its `mantissa << 1` test.
Currency is divided by 10000 with a single correctly rounded integer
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

The `x86` module is the bounded 32-bit decoder built on `iced-x86`.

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
address width and effective segment. `fields` keeps the offset and size of the
displacement and of the first immediate, as the decoder read them. Sixteen-bit forms use SI/DI, thirty-two-bit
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
Consumers must check `Access::is_complete`, as the dataflow and the reading of
a body do.

`Decoder::new` charges the iced factory collections before semantic
collection. iced has no API to reserve these capacities. The generated
`add_implied_accesses` arms bound implicit registers at 82 and explicit
operands add at most 10, while ENTER with nesting level 31 adds 62 implicit
memory writes. The charge therefore covers 320 register entries, 256 memory
entries and 40 work units per instruction, including the cumulative `Vec`
growth from the default capacities 10 and 8.

A separate compatibility renderer reproduces the Capstone 5 text used by the
Python command, and `fingerprint` hashes it. It is not used for semantic
decisions. Like Capstone, it leaves `st(0)` implicit in the x87 register forms
whose destination it is (`fxch st(1)`, `fmul st(0)` for `D8 C8`), prints F3
before `cmps` and `scas` as `repe`, prints negative `and`, `or`, `xor` and
`test` immediates as hexadecimal of the destination width (`and word ptr
[eax + 0x20], 0xfffd`) and hides the implicit `xlatb` memory operand that the
IR retains. It keeps the operand-size jump target that iced, GNU objdump and
ndisasm agree on, `0x1000` for `66 e9 fc ff` where Capstone prints
`0x411000`. Over the instructions of the corpus flows it matches Capstone
token for token, so the equality holds for what 32-bit Delphi code emits and
not for every encoding. Generated byte sequences still differ in forms that
the corpus does not contain, such as far branches (`ljmp`), `arpl`, `enter`
with a negative frame size, `bnd` and `notrack` prefixes, undocumented x87
aliases, the SSE comparison pseudo-operations (Capstone prints `cmpltps xmm0,
xmm1` where this renderer prints `cmpps xmm0, xmm1, 1`, for every predicate
from 0 to 7 in the `ps`, `pd`, `ss` and `sd` forms), `rcl byte ptr [eax]`
without the `, 1` that this renderer keeps for `d0 /2` with a memory operand,
and branches with an operand-size prefix, whose 16-bit target, as in `66 e9`,
this renderer keeps on purpose.

## Code index

`CodeIndex` builds one ordered start index per image from the export table,
published method entries, virtual method slots, direct call targets and Delphi
prologue bytes. It reuses the parsed `ExportTable`, `ImportTable` and
`ClassIndex` and does not duplicate their parsers. Export, published-method and
VMT targets are accepted only when `method_target` classifies them as
file-backed code. Import slots, zero-fill, truncated regions and addresses
outside executable code are not usable starts.

Export names are classified as `Function`, `Data` or `Unknown`. Resourcestrings,
RTTI and class VMTs in CODE are kept in `exports()` with `Data` kind but are not
promoted to function starts. A name of the form `@...@` is a VMT, that of a
generic class too, such as `@Unit@%TList__1$i%@`, whose type arguments carry a
`$` inside the name, and so is data. Unknown names remain candidates with
`EXPORT_UNKNOWN` evidence, and any other mangled `$` name stays a function even
when it starts with `@` or contains `_`. A resourcestring is recognized by the
`_` of the component after the first `@`, or of the last component, which is
where it falls for a unit with a dotted name, such as
`@System@Sysconst@_SUnknown`.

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

A direct call or a prologue target enters only with that boundary, with one
exception. The target of a direct call (`e8`) or of a direct jump (`e9`, `eb`)
that is aligned to four bytes and whose first three bytes are the prologue
enters without it, with `boundary` false and the `PROLOGUE` and
`BRANCH_WITHOUT_BOUNDARY` bits (`FunctionStart::needs_its_caller`), and
`DIRECT_CALL` for a call. Delphi puts the constants of a function after its
`ret`, and a `ShortString`, a GUID or a real number does not end as a function
does, so the function that follows is known only by its callers, or by the
interface stub that jumps to it. A target without that prologue, after such
constants, adds no start. A start that an export or a class gave keeps the
evidence it has, and such a branch does not outweigh what names an address data
(`Place::KnownData`).

The index records export and relocation table states, published-method table
states, import states, virtual classes without a known end, truncated or
unreadable executable sections and counts of rejected call and prologue
candidates. The VMT walk is
limited to the file-backed region and reads only complete four-byte slots.
Queries use binary search over one sorted vector. Aliases keep separate export records but merge
into one start with all evidence bits.

Starts are collected in a budgeted hash table and sorted once. The index charges
memory, every export entry and the search of its ordinal among the slots without an
address, per-candidate work, rejection paths, hash growth, transfer, comparisons and
sorting. The sort of the starts is charged by its worst case before it runs, since the
order in which the table yields them changes between processes, so the work of a build
depends only on the image. Queries by binary search are not charged by the index.
Consumers that iterate `starts`, `metadata_starts`, `candidate_starts`, `exports` or
repeat `previous_start`/`next_start` must charge their own work first. The index
builds no flow and reads no exception frame or jump table.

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
dword fallback, and so does one of size 0, whatever its address, as the loader
takes it. A present directory, even one that is damaged or has no readable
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
reported and skipped, avoiding the Python traceback. One with the same bytes as a record of the
image, as in a file with a copy of itself at its end, is not reported.

`vmt --names` only exports published methods whose address is a plausible byte in
file-backed executable code. Import slots, zero-fill, padding without content,
truncated regions and addresses outside executable sections are counted and reported
on stderr, not sent to Ghidra. So are the methods whose name is not an identifier in ASCII.
`vmt` builds no flow, so it does not confirm that the byte is a real function
start. `vmt`, `enum` and `dfm --events` read
only classes and types whose names are ASCII. Those that the answer is about and that have letters
outside it, in UTF-8, are counted on stderr. `vmt` and `enum` reject PE32+ images, keep the Python exit codes
for absent classes and types, and escape names from the file before writing.

## Images and classes

`ImageSet` holds the imports, the exports and the classes of the images of one analysis, all
charged to one budget. It builds no code index and no flow, and it takes only PE32 images. An
image given twice counts once. Its `ImageId` finds the repeated one and the bytes confirm it, so
two files that share a digest are an error and never one image.

An import names a module, which is looked up without case among the names that the images give
themselves in their export directories. An import that leads to no address of the set says why:

- no image has the name of the module, or more than one has it
- the module has no address for the symbol, which only a complete export table can say
- the module exports the name more than once and not always at the same address
- the module takes the symbol from another one, since forwarders are not followed
- the export table is damaged where the symbol should be

Windows does not load a program when a module lacks a symbol that is imported from it. So when the
complete export table of an image lacks one that another image of the set imports, one of the two is
not of that program, and it is left out (`ImageSet::mismatches`). The first image is the one asked
about, so it always stays and the other one leaves. Windows loads what the imports of the first
image lead to, straight or through others, so of one that they lead to and one that they do not, the
latter leaves. Between two others nothing says which one is wrong, and both leave. Those pairs are
taken in that order, and what is left is compared again after each kind. An import by ordinal counts
as one by name when the ordinal is past those of the table. An empty ordinal between others does
not, and neither does a symbol that the image takes from another module, which is not followed.
Delay-loaded imports are not read, since a program loads without them. The imports from an image
that left are those of a module that was not given.

A cell is read from the file only when no import fills a byte of it, because the loader replaces
what the file has there. When the import table is damaged, a lost import could fill any cell, so
none is read.

`ClassWorld` ties each class to its parent. A class is its VMT in its image and its name is only
text, because two units can have a class of the same name and a search by name would join their
descendants. The cell in `vmtParent` names the parent, in the same image or by an import. A
published field keeps the cell that names its class for the same reason. Every link of a cycle of
parents is cut, so the answer does not depend on where a walk starts.

The files cannot prove that the image given for a module is the one that will be loaded, which can
be another version of it. An answer that goes through an import says so in its `ProgramSet`, with
`given-modules`, and `assert_under` gives the fact only to who accepts that. The parent, the last
known class of a line, whether a class descends from another and the list of the classes below one
have each their own set, with the imports on the way of that answer and no other.

A list of the classes below another says why it may lack some. A class of another module names its
parent by an import, so only a class below an exported one can be out of the images. The list is
open when:

- `exported`, the class or one known to descend from it is imported or exported, by any address of
  its structure or by a cell with the address of its VMT, or the export table is damaged
- `invalid-line`, a class of the images has a parent cell that names no class, or has no parent and
  is not `TObject`, the only class of the language without one
- `unseen-classes`, the relocations of an image are damaged, its file ends before the bytes that a
  section declares, or something in it has the shape of a class that `ClassIndex` does not have and
  a known class as its parent

`ClassIndex` takes only names of printable ASCII, one VMT layout for the whole image, and only the
relocated addresses or, without relocations, the aligned dwords. `ClassWorld` looks again without
these conditions at every byte that the file has for the headers and the sections, in a scan of its
own. Of the commands only `vcall` runs it. `Descendants::complete_under` gives the list only when it
is not open.

A closed list still supposes two things of the images, which hold for the whole tool and which the
answers do not repeat. A class named `TObject` without a parent is the root, and not a class that
lost its parent. Every class has the shape of a VMT in one of the two layouts, with its bytes in the
file. The shape is a first cell with the address of the VMT, a name and a field for the parent, each
of these dwords whole in the headers or in one section. So are the cell that the field for the
parent leads to and each exported dword that has a VMT. What has that shape but no known class as
its parent opens nothing, since any large image has such data. Under the condition on the shape a
class that was not found but descends from a known one opens the list all the same, because the
first one below the known class has it as its parent.

## Slots of a VMT

`SlotReader` lists the code that a call through a VMT can reach, that of an object or of a class
reference, for `vcall`. The caller says what it knows of the receiver and the offset
that the call reads. The receiver is an exact class, a class or one below it, the class of an import
that the images do not have or one below that, or any class. The methods of `TObject` are at
negative offsets, between `vmtParent` and the VMT.

An answer always says how complete its list is. `Closed` has every target, under the suppositions of
the answer, the two conditions on the classes above and that nothing writes to a VMT while the
program runs. `Refused` means that the quota ran out. The list has the first targets of the whole
one, and the reasons seen until then are not given. `Open` gives the reasons why some may be
missing, those of the lists of classes and these:

- `class-not-given`, the class asked about is in a module that was not given, or the images do not
  resolve its symbol, as when two of them are the same module, the symbol is ambiguous, the export
  is forwarded or missing, or the table of exports is damaged
- `other-modules`, any other module can have more classes, as when nothing is known of the receiver
- `table-end-unknown`, the table does not end at a structure of its own class in its section, as
  the compilers write it, so the slot may be past the end. Its target is listed with `bounded`
  false, and what it holds may be no method
- `unread-slot`, a slot does not hold the address of code, or an import may fill it

A table of the VMT ends at the first structure after it, which has to be of the class itself and a
whole number of slots away. A field of another class that points into the table leaves the end
unknown. So does a field of its own, when it points inside a slot, which is never an end, or to the
start of one, because the loader relocates that dword. In an image without relocations, or where a
damaged table of them lacks that dword, only a field that points inside a slot is told apart, and
the end supposes that none points to the start of a slot of its own VMT.

A target is the address that the slot has, inside a section of code. That a routine starts there is
not checked, but the call goes there all the same.

`SlotAnswer::complete_under` gives the list only when it is closed and supposes no more than the
caller accepts. An empty one means that no class that the receiver can have has the slot, so what is
known of the receiver and the call contradict each other. An empty list can also come from images of
different versions, and then no supposition of the answer says so.

A slot of a package often holds a jump through an import, which `ImageSet::import_jump` follows to
the method in the other image. The slots of the abstract methods hold one routine of the RTL, and
`SlotReader::is_known_abstract` knows it by its symbol. An executable has the routine without a
symbol, so there the answer `false` does not say that the method has a body.

`SlotAnswer::lacking` counts the tables of the receiver that do not have the slot. When the list has
targets too, the call says that the object is of a class that has it, as in a method that turns
`Self` into a class below its own. A class has at least the slots of the one above it in the same
image, so the end of a shorter table is not known.

### Slots of an interface

`InterfaceWorld` reads the interface types of the images, by address and never by name, with the line
of each one up to the root, and the entries of the interface table of every class. A decorated name
has only the unit and the name of an interface, which `named` looks for among those types. Several
types with one GUID are one interface, and any others leave the name without one. With the world a
`SlotReader` also answers for a call through an interface, by its type or its GUID, or through any
interface. Such a list is never closed, since any module can implement an interface.

The slot of an interface holds a stub, and `Path` says what was read of it:

- `Interface`, the stub takes the offset of the entry back from the interface pointer and jumps to
  the method, so the call reaches a method of that object
- `Virtual`, the stub makes the same adjustment and calls a virtual method, which is listed for the
  class of the entry and for each one below it
- `Unadjusted`, the stub jumps to this code with another object or without that adjustment, as when
  a property gives the interface. The code is reached, but the file does not confirm the receiver
- `Stub`, the code is not of a known form, and the target is the stub itself

An entry has the interface of its GUID, whatever type the table names for it, as `GetInterface`
looks it up. A `dispinterface` with that GUID has a line of its own, and counts only when no other
type of the images declares the GUID. The type counts only for an entry without a GUID. A generic
interface without a GUID has one type in each module that uses it, and a question about one does not
list the entries of the other. `Receiver::Untied` lists the entries that may be of the interface or
not, which the answer about the interface only counts. Three reasons open the list besides those
above:

- `unknown-interface`, an entry may be of the interface asked about, but the images do not have its
  type or a type of its line, or have only a `dispinterface` with its GUID, whose line is another
  one, or it has no GUID and the table does not name its type
- `method-table-missing`, a class gives the interface by a property and has no method table for it.
  The call reads the table of the object that the property gives, which the list does not have
- `unread-interfaces`, the interface table of some class cannot be read

## Methods of the extended RTTI

From Delphi 2010 on, the table of methods of a class has a second part with a record for each method
that the compiler describes. `MethodWorld` reads it and finds the records of a routine by its
address, for the types of `vcall`. A record gives the kind of the method, which is static, instance,
class, constructor or destructor, and its entry gives the convention and where each parameter is,
in a register or in the frame. Parameters whose places do not fit the format leave the entry without
a signature.

A table gives all its records or none, because a count or a size that is wrong puts everything after
it out of place. The layout of Delphi 2 to 2007 has no second part. Delphi 2009 has the VMT of the
later ones without it, and what follows its table is taken for a part only when each record leads to
an entry that holds together, of code or of the one address in data that the linker of an executable
gives to every method that it drops. Not every method has a record. The compiler describes the public and
published ones by default, and a unit can ask for more or for none.

## Types of values

`Type` is what a value can be when it is an object, a class reference or an interface. It is a set of
alternatives, each with its class exact or as the one that it descends from, and it says apart
whether the value can be `nil`. A class is its VMT, or a symbol of its module when the module was not
given, and an interface is the identity that `InterfaceWorld` gives it. `vcall` uses the types.

A `TypeAnswer` is a type with what it rests on, or the reason why there is none, and `level` puts it
in one of five:

- `Proven`, by the files and the flow of the function alone. It says nothing of an execution of the
  program, and who states one also supposes `known-addresses`, as `vcall` does
- `Conditional`, proven under the hypotheses of the values, those of reaching the point, or the
  suppositions about the program that the answer lists
- `Candidate`, which would be proven if what it lists as missing held
- `Unknown`, with the reason
- `Incomplete`, a quota stopped the work

`assert_under` gives only a proof, and only to who accepts the hypotheses of its values and all that
it supposes of the program. Those of reaching the point do not change the type, and go with the
proof. `hint` also gives a candidate, with its evidence. What a candidate lacks is not one of the
suppositions, so no proof can be made to list it. Of two statements that contradict each other, the
one without a type says that it is not known, and not that the value is no object.

The value that comes from one of two places has the alternatives of both and rests on what each one
rests on. It is a candidate when one of them is, and without a type when one of them is. More
alternatives than `MAX_ALTS` leave it without a type. An alternative that another one covers stays
until the type is read with `reduced`, so the order of the joins does not change the answer. A type
that was reduced is only to be read. Joining it again would give another answer at the limit and
depend on the order. An alternative is covered only when the files show the descent without an
import.

`nil` says that the value can also be `nil`, and a type without it says that it cannot. Any caller
can pass `nil`, so every value on entry has it, and only what proves that the value is not `nil`
takes it away.

`EntryReader` says what a routine receives in EAX and in which register its first declared parameter
goes. That register has what it lacks and what it rests on too, even when nothing is said of EAX,
and is read in the same way. The record of the routine in the extended RTTI decides when there is
one. Otherwise its decorated names do, and the class is that of the VMT that the same image exports
with the symbol of the name, so the methods of a record give no class:

| routine | EAX |
|---|---|
| described as an instance method or a destructor | an object of the type of its `Self`, or of its class when the record has no type |
| described as a class method | a class reference |
| described as static | the first parameter, so nothing is said of it |
| constructor, by the record or by the name | the object or a class reference |
| destructor, by the name | an object |
| named in the layout of Delphi 2 to 2007 | an object |
| the same, with a class reference as the first parameter | the object or that class reference, since an instance method that takes a class has the same name |
| named in the later layout, where class and static methods have no mark | the same, as a candidate that lacks `instance-method` |
| method of a class helper, unless its record has the type | unknown |
| described without a signature, as the compiler leaves a method that takes an open array | by the kind of the record, when the image exports the routine only as that method and with the `register` convention, and unknown when it exports no name |
| constructor or destructor of a class and operator (`$bcctr$`, `$bcdtr$` and `_op_`), by the name | unknown |
| any convention other than `register` | unknown |

A record can have the address of another routine, as Delphi 2010 writes for a generic method. When
the image exports names for the routine, only a record of the method of one of them counts, with the
same kind, name and class of `Self`. The name of the method of a helper has the class of the helper
instead, which is the one with the record, and the answer supposes `given-modules` when only another
image shows that this class is a helper. When nothing given shows whether it is one, the routine is
what the record says or what the names say, so the answer has both. Without a record that counts, or
with more than one that differ and that every name can be of, the names alone decide. A record that
is of one name and not of another says nothing of EAX, and neither do records that differ in a
routine without a name. Their order does not matter. A record alone there has nothing to compare it
with, in a package as in an executable, and no mark for a generic method is known in it. Then only
`declared-types` covers it.

Giving a module takes nothing from what the name of an import says of its routine, unless the module
exports the routine with one more name, of another method.

A method that takes a class first can take a different number of bytes from the stack in each of its
two readings. When the effect of the call says which one the body proves (see Call effects), the
caller passes it to `EntryReader`, and only that reading stays. In the later layout the body can
only show that the method is static, because an object and the class of a class method take the same
register.

The layout of an image is the one that more of its classes fit. When as many fit the other, as in an
image without classes, a name says only what it says in the later layout, and the body adds nothing.

All of it supposes `declared-types`. The routine is what its name or its record says, and each value
is of the declared class, which a cast or a routine in assembly can break. The flag that the
constructor of a class receives in DL says whether EAX has a class or an object. The names of Delphi
2005 to 2007 do not tell a static method of a class from an instance one, and the supposition covers
it.
A routine of a module that was not given is of a class only when some image imports the VMT of that
class. Otherwise it can be of a record, and the answer is a candidate that lacks `instance-method`,
even when the name tells the kind.

A class whose line leaves the images can be a helper. A helper declares no data and descends only
from another helper, so each one has the size of `TClassHelperBase`, 20 bytes in the layout of
Delphi 2 to 2007 and 24 in the later one, and a class of another size is a common one whatever its
name and its line. A common class does not descend from a helper either, which `declared-types`
supposes. So when a class below the same import has another size, none of that family is a helper.
Otherwise the answer is a candidate that lacks `not-a-helper`. It supposes `given-modules` when only
another image shows the size or the rest of the line. One more image can turn a candidate into a
proof, and takes nothing from a proof that does not suppose `given-modules`, as long as the classes
of each image are all of one layout. One with classes of both can take a proof back, and never makes
a false one. A file that no compiler made can have a helper of another size, which is then taken for
a common class.

A common class can also be taken for a helper, and its module then takes the proof that the import
alone gave. One case is a class of another unit with the name `TClassHelperBase` and that same size,
in an image that does not export it, since the symbol of the export tells the two apart. The other is
a class without data right below the true one, which only a helper is meant to be.

The constructor of a helper of a record receives no flag in DL, as that of the record, so its first
parameter is not in ECX. That register is not said when `Self` is of no class or of a type that
cannot be read, nor when the class is a helper and the record does not have the type. When the class
can be a helper, the register is a candidate that lacks `not-a-helper`, and a call of the
constructor is not taken for one that gives back an object.

### Objects of a function

`ObjectReader` reads the list of a function that `Analysis::traces` gives (see Register definitions)
and says what each register asked can be. It reads the list and not the code. The type of a
definition is that of what any execution of it left in the register, for the executions that start
at the function:

| definition | type |
|---|---|
| entry of the function | what `EntryReader` says of EAX, and the declared class or `nil` for a parameter passed by value in EAX, EDX or ECX. When nothing declares it, what the callers pass, for whoever gave that to the reader (`ObjectReader::keep_passed`) |
| zero | `nil` |
| a constant that is the address of a VMT | a reference to exactly that class |
| a load from the slot of the import of a class, or from the pointer that a VMT has to itself | the same. Any other cell can be a variable, whatever it has in the file |
| a load from the slot of the import of a variable, and a load at offset 0 of what it gave | what the calls that use the variable say, only as a candidate and only for a reader made with `ObjectReader::with_variables` |
| a load at offset 0 of an object | a reference to its class |
| a load at the offset of a published field | `nil` or an object of the class of the field, supposing `published-field` |
| a constructor called with a class reference in EAX and 1 to 0x7F in DL | an object of that class, exact when the reference is |
| the same with 0 in DL | what EAX had |
| a constructor whose body was read and may give back something else (see Call effects) | none, and the answer names it |
| a constructor of a class whose `NewInstance` is in the files and is not known to give an object of it | none |
| in a class constructor, its call of `@ClassCreate` | an object of the class of the constructor or of one below it, supposing `plain-new-instance` |
| the cast of `as`, unless its body was read and may give back something else or raises no error | an object of the class in EDX, or `nil` |
| a load of a whole dword of the frame, through ESP or EBP, that holds what a register had on the entry of the function | what that register had |

Any other definition has no type, and the answer has the reason. Nothing is taken from the result of
a call only because it defines EAX, nor from the field that some other code writes.

`Objects::sources` says which definitions gave the class, from the nearest one back, and
`EntryReader::declaration` whether what a function receives is declared by a record or by a name.

- The class of a parameter comes from the record of the routine or from its name, by the rules of
  `EntryReader` for the routines whose names and records do not agree. A name gives a class only when
  the image of the routine exports or imports that symbol. A class of the same name in another file
  may be another one, so the answer is then `ClassNotNamed`.
- The name of a method places its parameters only when the image exports or imports its class, since
  a record and a unit with a dot in its name can be in the same place of the name. Without the class
  the answer is a candidate that lacks `instance-method`, since a routine without `Self` has each
  parameter one register before, and for a constructor there is none. That of a record and that of
  the helper of one take no flag, so their parameters are in other registers. In the layout of
  Delphi 2 to 2007, `declared-types` covers a unit `My.U` in the same image as a class `U` of a unit
  `My`. Both have one symbol, and a routine of the unit is taken for a method of the class.
- No file gives the type of a variable of another module, so its class comes from the calls of the
  same file that hand its value in EAX to a method that is known to receive an object. The answer is
  always a candidate that lacks `variable-type`. All the relocated places with the address of the
  slot are read, and each one only along a straight line up to the first call, so a jump into the
  middle of
  that line is not seen. A file whose relocations cannot all be read has none of those places. When
  the methods are of more than one class there is no type, even if one class is below the other,
  since nothing says which of the calls had a cast before. A method that only may receive an object
  gives no class, and one of another class takes the type away. `TObject` counts as another class,
  so a call of its `Free` next to one of a method of a class below it leaves no type, though both
  can be right. An image reads the places of its imports once, and those of a variable once.
- The class of a variable can be wrong, and then the target of the call may not be in the list. That
  is so when all the calls have a cast to one class. It is so without any cast too, when a static
  method receives the variable as its first parameter, since the name of one is that of a method
  with an object in the layout of Delphi 2 to 2007. And it is so when two variables of different
  classes are in one place, by `absolute` or in the variant part of a record, and only one of them
  is in those calls. The answer says that the target may be missing, and `--without declared-types`
  gives the list with every class.
- By a name, only one pointer to a class is an object. An open array and a pointer to an object have
  two.
- A constant or a fixed address is that of a class only when it follows the image, by a relocation or
  because the image cannot move. In an image that has relocations, one without them is a number.
- What the frame holds comes from the states of the dataflow right before the load. Whenever the
  dataflow does not give the value there as the one of an entry or as a constant, the load has the
  type of the registers that were stored in the place, by the pass over the frame (Stack positions),
  and supposes `private-locals` at least, so it is never proven. That is so after a write that the
  dataflow cannot place, and also
  of the result of a constructor that is loaded right after it was stored. Only who asks for it has
  it (`ObjectReader::with_places`). Zero stored there is `nil`. A place that may also have something
  else has no type, nor has one with another constant, an address of the frame or the value of an
  entry with something added. A `pop` is not followed.
- A constructor calls the `NewInstance` of the class, which can be any routine. The answer supposes
  `plain-new-instance` unless the slot of an exact class has the one of `TObject` or of
  `TInterfacedObject`, by name or because it is the one of the class at the top of the line.
- The code of any other `NewInstance` of the files is read in a straight line, up to 64 instructions
  and through four of them (`types/objects/allocators.rs`). It has to hand the class that it received
  to one of those two, to `InitInstance`, known by its name or by its first bytes, or to another one
  that does the same, and to give back what that gives. It may keep both in the first 16 dwords of
  its frame, call a routine while the object and the addresses of the frame are only in registers
  that it does not receive, and write in the object past its table. One that does anything else may
  give an object of another class, so the constructor gives no type. For a class that is not exact
  the ones of all the classes below it count too, and they are read once for each reader. One of a
  module that was not given is not read, and neither is what the other routines do, which
  `plain-new-instance` covers.
- A load through `nil` fails, so what follows it has only the other alternatives, unless the offset
  is large enough to reach memory in use.
- An exact class has no field past the size of its objects, and two published fields with different
  classes at one offset contradict each other. Both are conflicts, and none is chosen.
- Inside a class constructor every type supposes `constructor-frame` besides its own suppositions
  (Local dataflow), and so does each side of a conflict.
- What a class constructor receives in EAX is a class or an object, and past its call of
  `@ClassCreate` it is an object on every way. The call creates the object when DL is above zero and
  gives back the one that it received when DL is below, and with zero the constructor jumps over it.
  The object is never of exactly one class, since the constructor also runs for the classes below
  its own. It has no type when the code before the test of DL has another way out, reads the EAX
  that the constructor received or writes EAX or EDX, nor when no name or record says that the
  function is the constructor of a class. Who reads for something else can leave it without one too
  (`ObjectReader::with_created`), and `Objects::has_created` says of a definition whether what it
  leaves can come from it.
- The reader does not look for callers. `Objects::undeclared` gives the registers for which only they
  can say the type of an answer, and `Objects::handed` splits a value in what the function received
  undeclared, unchanged, and the rest. `vcall` asks them.

What the files declare is not used when the function itself denies it on every path, or on one, as
told further down (`Unknown::Overwritten`). The first is so when what it writes last in the first
dword of the object before the read, on every way to it, can be the table of no class that the
object may have. A number or an address says by itself whether it can. A value that the function
received, loaded or got from a call and that is not known can be any table, so it denies nothing.
One that the function calculates in a way that is not followed can only be a table that it has at
hand. So it denies the class when nothing in the function gives the table of one that the object may
have, which is its address in the code, a dword of the file that has it, or a load before the write
that may be of the first dword of an object. A write of part of the dword counts as such a value
too, and so do two changes in place that undo each other. So does a copy that goes through a
register that is not a general one, as by `movd`, `movq` or `fild`, and one that calculations give
back as it was, as two `bswap` do. An object whose own table is put back that way may lose its
class. The list has these writes (`Trace::written` and `Trace::sources`), and only of a flow that
shows every way.

A write that is in the object anyway denies the class also when only a hypothesis says which number
it leaves, as one that a call is supposed to keep in a register. The object does not keep its table
either way, and what gives the number is among the names that cannot hold together. The type stays
when one way has no such write, when the address may be the table of a class that was not read, and
when something after the write may have changed the dword. A call may, unless the body of the
routine was read and writes nothing in memory (`CallSummary::writes_nothing`). So may a write that
may not happen and one through an address that is not known to be of another part of the object or
of the frame of the function, below ESP at its entry. When such a write puts a number that the code
gives, its bytes say which tables it can leave there at any distance from the start of the object.
If none of them is of a class that the object may have, the class is denied all the same. A write in
the frame is passed over only when the object is not in it. That is known of an object that the
function received, and of any other while no address of the frame may have left the function. A
`push` is a write in the object when ESP got an address there from another register, EBP too when
that has more than the frame.

Some writes are not followed to the object, and compilers make none of them there. The class of an
object without a last write that is known is denied when the function has one of them, wherever it
is. They are a `push` at a place that is not known, in a function that puts in ESP what another
register has, a write with the object in the index of its address and something not known in the
base, and one that puts the table of a class that the object cannot have in the first dword of what
a place of the frame has.

The object of the write is that of the read when one definition gives both, straight or through a
place of the frame, with a number added once or not, or when both were loaded from one place that
nothing changed between. A store in a dword of the file and the load of the same dword right after
it have one value. An index is a part of the displacement when the code alone gives its value, and
so is the base when the object is in an index without a scale. A `rep stosd` writes one dword when
the code alone puts 1 in ECX.

What a routine that the function calls leaves for certain in what it receives in EAX or EDX (see
Call effects) counts as a write of the function there, and any other thing that the routine may
write ends the search as before. The caller has the object after the call in a register that the
routine keeps, so the answer rests on that and the write may rest on it too. A write that needs a
hypothesis that the object does not rest on leaves the type. When it would deny the class, the answer
rests on that hypothesis too and names it. The table that the routine
puts in the first dword is told from those of the object as above. When it puts a number in a
published field that the function loads after the call, in the same block and with no write between
the two, the number may be the address of an object of the module. The class of the field is denied
when the file has there the table of a class that the field cannot have. The file only says what
that object is when the module is loaded, so this denies a class and never gives one.

A routine can also have the object in a word of the frame of the function, which it reads as a stack
argument, or in EAX or EDX by a load of a variable. What it leaves there for certain, the table or a
field, counts when the function has the object after the call in the same block, with no write
between the two, to read it or to pass it on to another routine. The object then was loaded after
the call from the place that the routine got it from, or both have one value. All that tells this
has to be among what the object rests on, as above.

The same holds for what the function writes itself by another register. It denies nothing by a
hypothesis that the object does not rest on, and the answer names that one. An answer names it too
when only one of the ways to the read has such a write. A number that the function puts in a field
of what is known to be the same object denies nothing and has no name, since what creates the object
of that address may have changed its table.

These writes of a routine are not seen, and the class stays under `known-addresses`, or
`published-field` for a field:

- one of a routine that it calls itself;
- one by an address that it calculates, but for an index added to what it received, or that it takes
  by a `cmov`;
- one by an address that it gets by more than one load from what it received;
- one of an object that the routine gets from a variable of the module;
- one in the data of the image by an index that is not known, which is not seen in the function
  either.

Nor is one by what a routine gave back by a load or a sum, or in another register than EAX, seen as
of the object that it came from. What an `as` gives back is one of these.

One path is enough to take a class away. `Trace::reached` has what some path through the code may
leave in the first dword of each object of the list, and in each field that it loads, and the class
goes when the place cannot have that:

- the table keeps what it had, so any value that is not known to be the table of a class that the
  object may have takes the class away, one that the function received, loaded or calculated too.
  The table itself is no such value when a load of that very place gave it and no write came
  between;
- a field has a declared type, so a value that comes from outside keeps the answer, under the same
  names. An object of a class that is not above or below that of the field takes it away, and so
  does what the function calculates, a write of a part of the dword, and an address of the module
  that has the table of no class that the field admits, unless the function writes one there. A
  class that is only a candidate denies nothing. Zero and any other number that no memory can have
  as an address keep it, since the call by them fails. A constructor or a cast that was read and
  does not give its object back takes it away too.

What the body of a routine shows that it gives back in EAX (see Call effects) is that, for a value
and for an address. It is what the routine received there, a number, or an object that it puts at a
fixed address, whose table is known and whose address may be any. The value is followed through a
variable of the frame too, as long as the dataflow says what that has. After another call, or a
write that is not in the frame, what the function puts from there in a field counts as a value that
comes from outside, also when the body shows that it is of another class. So does what a body gives
back by a load or a sum, or from a stack argument, which is not followed.

Whether a write is in the place is told by where its address comes from. Each address has names,
which are what it came from (an entry, a stack argument, a call, a fixed address or a load of one of
these) with a displacement. Two addresses with one name are of one object, so a write with an index,
a count or a displacement that is not known may be anywhere in it. When such an index has a scale
below four, or what is known of it in a routine called lets it stop inside a dword, the write may
leave a part of its value there, which is no table and no object. A write by an address that the
function only calculates may be anywhere, and so may one by an address that `movd` brings from
another kind of register or that `movbe` makes of what it loads. One that a `mov` loads by a pointer
to one place of the frame has the names of what the frame has there. So has one that a `push` and a
`pop` of one block take through the stack, as far from it as what was added there. Where the
dataflow does not say what the frame has, what a `pop` or a `mov` takes from a known place has the
names of all that the function stores there by EBP, or of what it puts there by ESP when it stores
nothing by EBP. When the dataflow lost what ESP is, what they take by ESP has the names of all that
the function puts in the stack by ESP.

One by another name is supposed to be of another object. That is so of an address that the function:

- kept in a variable of the module or in another object and took from there again, whole, by a
  `cmov`, in parts or through a register of the FPU;
- takes from its own frame by an index, by a pointer that can be to two places of it, or by anything
  but a `mov` or a `pop`, as a `cmov`, a sum or `lodsd`;
- put in its frame by a pointer, when the dataflow has lost the place since;
- pushed to a place where it also stores by EBP on another path, or stored by EBP and takes with a
  `pop` when the dataflow has lost ESP;
- pushed as an argument of a routine, when the dataflow has lost ESP;
- put in a variable with a `pop` straight to the memory, or by an EBP that it took back from the
  stack after a call, and passes to a routine from there;
- changed in its frame by an operation on the memory. Only a sum at ESP is followed, from the `push`
  of a register to the `pop`, with no other write, `push`, call or branch between the two.

The exception is an object that the file has at a fixed address, or a field of one. When the
function writes over its table that of another class, or puts in its field what that cannot have,
the object of the answer may be that one, unless the file has there one of a class that it cannot
be.

The writes of a routine that the function calls are the ones of its list (see Call effects), by what
the function passes to it or at a fixed address, and the step says the address of the call. An
object may also be in a variable whose address the routine receives, or in the frame of the
function, which a nested routine receives. It is then what the function has there, or all that it
puts there when the dataflow lost the place. A write ends the path when every path of the routine
makes it and no other of the list may be over it.

The path goes back from the read and ends at a write that is certain to be in the place and of the
whole dword, whatever it leaves there. A call, a jump and a write at a place that is not known end
no path. An instruction that may write nothing, as `cmpxchg`, or a `rep` with a count that is not
known, does not end one either. A comparison of the table with a number of the code before `je` or
`jne` counts as a write of that number on the way where both are the same, so a test that lets only
another class through takes the class away and one that lets only its own through ends the path. A
load of the frame by EBP that the dataflow lost also has the names of every register that the
function stores in that place before the load, or in a loop around it, and only of the last one
when that is in the block of the load.

An address has at most eight names, with at most three loads each, at most 32 definitions are
followed for it, and a register has at most four of them. One that goes past any of these may be of
any object, so a write by it may be in every place, and every write may be in the place that it is
of. What a loop adds to an address is a displacement that is not known, and no limit. A value past
one of the two limits of definitions can be any, and another one that is not followed to where it
comes from counts as one that the function calculates. At most 16 comparisons of a function are
read, and with one more the class goes away. The list of a routine called tells up to 255 bytes of
each write, and one that may change more can be at any distance from the address that it is by.

`Objects::is_by_limit` says when the class goes away only by one of these limits, which are the
eight names, the three loads, the 32 definitions, the four of a register, the 16 comparisons and the
255 bytes, and `vcall` then gives the limit `AddressSearch`. It asks whether the class would stay
with what was found until there. A write that denies it by what the code shows takes the class by
itself, in any order, and no limit is told, though a comparison that is not read could end the path
to it. One exception is a write that comes before one by an address past a limit, when that one
leaves what the object can have and may be certain to be in the same place. It would hide the first
one, so the limit is told.

What this rests on is not told apart. The class goes away also when the path holds only by something
that the answer does not name, and `--without` never brings it back. Its `Denial` is never certain,
so it is no contradiction, and a step of the answer says which instruction may leave something else
there.

An object that the function puts in a published field denies the class of the field by itself, on
every path, only when the function also wrote its table, since what created the object may have
changed that. The load has to follow the store in one block, with nothing between them that may
write in the field.

`Objects::denial` gives what denied a type as a `Denial`, with the instruction, what it leaves there
and the names that cannot hold together. They are those that the class rests on, `declared-types`,
since an object keeps its table by it, and those of the frame that the write needs. `known-addresses`
holds up every reading of a flow, so a denial has it only when it is what the code denies. A denial
is certain, and a contradiction, when every way that gives the value goes through a write of a known
value and the class is not one that something lacks to prove. A way that gives `nil` does not count.
Any other denial only takes the type away.

The definitions of a loop read each other. They start with no value and each one is read again when
one that it reads changes, so the types are the smallest that agree with all. Each alternative of a
type is followed apart, which makes the answer the same in any order. An answer rests on all that
its links rest on, the hypotheses of the values included, while those of reaching the point are only
those of the point asked and of the loads of the frame. The reason of an answer without a type is
that of the definition where it starts and does not depend on what else was asked. What a routine
receives and gives back is read once, however many calls reach it, since a routine can have
thousands of records.

## Borland names and Delphi signatures

`abi::signature` decodes a Borland decorated name (`@Unit@Class@Member$qqr...`) and lays out
its parameters for the Delphi 32-bit conventions. The call effects use it. It follows the grammar
of Agner Fog's calling conventions manual (section 8.2) plus the forms measured in Delphi 5
packages (`y` method pointers, `z`, procedural `q...$`, `a<N>$` arrays, `t<n>` repeats and
`%...%` templates) and, in later ones, templates in the arguments of others. A method pointer is
two stack dwords even when written `ynp`, as the `ret N` of those routines shows, and one pointer
only by reference (`r`). Other pointers around `y` were not measured and make the name malformed.
The name never codes the return type, so the signature has no result location, and the constructor
of a class is the only routine said to return its object in EAX.

Register parameters take EAX, EDX and ECX after Self and the constructor or destructor flag in
DL. A location that depends on what the name does not say is `Loc::Unknown`. That covers named
types without a measured size, every parameter after one of them, the stack parameters when a
hidden result may be on the stack, all stdcall and cdecl parameters, and the parameters of
compiler helpers such as `@System@@LStrAsg`. The constructor of a record has the same name form
as the one of a class and takes no flag, so the name of a constructor gives only the locations
and the count that both readings share, and `Signature::class_stack` the count when the owner is
known to be a class. The dwords the callee removes are `Exact`, a
`Range` when a hidden result may add one, or `Unknown`. A member whose first parameter is a
metaclass is `SelfKind::Ambiguous` and keeps only the locations both readings share. Names of
253 bytes or more may have been cut or altered by the linker and are `Truncated`, without
locations, while a shorter name that breaks the grammar is `Malformed`.

Decoding charges the shared budget before it reads, at most `4 * bytes + 64` work units per
name, and an exhausted budget or the nesting and parameter bounds are a `Stop`, apart from a
malformed name. Unit names with dots (Delphi 2009 and later) only have grammar tests, since no
measured package uses them.

## Call effects

`abi::EffectCache` gives the dataflow the effect of each call (`dataflow::CallEffects`), with
the source of every field (`abi::EffectEvidence`). `vcall` uses it. The sources are the
body of a local callee, the RTL table (`abi::rtl_table`), the decorated name and the register
convention. Without a source the effect is the one of `ConservativeEffects`, which destroys
EAX, ECX and EDX, keeps EBX, ESI, EDI and EBP under the convention, leaves the stack unknown
and may not return.

- The body (`abi::read_body`) is read only from an exact flow and at depth 1. The only fact of
  another routine that it takes is how many bytes the returns of each routine that it calls remove,
  when a reading of up to 1,024 instructions sees them all and they agree. That rests on
  `AbiAssumed`, since the reading does not show where they find ESP. A jump out of the code read,
  also of a routine that is only a jump, a move of ESP by an amount that no instruction tells and a
  first instruction that takes the return address by `pop` leave it unknown. When the body would
  then return elsewhere than to its caller, it is read again with none of those counts. The flow of
  a class constructor is not exact, so its callers take nothing from its body. The normal `ret N`
  of a body give the bytes removed when they agree and the body has no tail and no other exit, such
  as a far return. The `ret` of a finally body goes to the pushed continuation and is left out.
  That count rests on where those `ret` find ESP (`abi::ReturnStack`), which the dataflow of the
  body shows. It carries nothing when ESP is back where the call left it, `AbiBodyUnderAbi` when
  that needs the convention for the calls of the body, as in a frame that ends with `mov esp, ebp`,
  and `AbiAssumed` when the body makes calls and changes ESP only by amounts that its instructions
  tell, so only its calls may have moved it. That holds if the routines called and the body itself
  follow the convention, also when a loop or two paths that meet left ESP unknown before a call. A
  body without calls gives no count when the dataflow does not show where its `ret` find ESP, even
  if each instruction tells its amount, as in a loop that reserves a large frame page by page. Such
  a body may leave ESP over the frame of its caller, so nothing is supposed of where the caller
  writes by the stack after the call (`CallSummary::moves_stack`), unless it has an `enter`, which
  the dataflow does not follow. One that moves ESP by a value, such as `sub esp, eax` with no frame
  to restore it, gives no count, and its name gives none either, since it may reserve a block of
  the stack for its caller, as `StackAlloc` of the `Grids` unit does. A body whose `ret N` do not
  agree, or that makes no call and leaves ESP at two known places, gives no count either, and
  nothing is supposed of where the caller writes by the stack after it. One that leaves ESP at
  another known place, whose `ret` finds a known address that is not the one of the call, or that
  does with its stack or its return address what the dataflow does not follow
  (`ReturnStack::Elsewhere`, [Local dataflow](#local-dataflow)), contradicts the table and the name
  too. The body proves `NoReturn` only when it has no `ret`, tail, unresolved call or other exit. A
  callee-saved register it writes while it cannot give the entry value back (no load or `pop`
  writes it, or nothing in the body reads it) is destroyed. The body may write it on some paths
  only, so its old value stays possible after the call. A read and a reload prove no restore. In a
  body that makes no call, a register that it writes is destroyed too when some `ret` is not shown
  to have its entry value, since nothing but the body may have given it back. One that they have
  only under `NoAlias` stays under the convention. So is the one that a body saves in a variable
  and loads again, which is not followed. In a body that makes calls, a register is destroyed when
  some `ret` that it reaches has another value there. That is a number, what the body received
  elsewhere, what it loads from out of its frame, the result of a routine or a calculation. Such a
  value denies nothing when it rests on a hypothesis, as a load after a call does, but for the
  result of a routine, nor when it may come from the frame, where a routine that the body calls may
  have left the saved one. The register stays under the convention then. The dataflow of the body,
  every call of it under `ConservativeEffects`, proves a register kept when every normal `ret` it
  reaches holds the entry value, restored from the stack or from another register, with no
  hypothesis but `PrivateFrame` (`BodyProven`) or also with the convention for its calls
  (`BodyProvenUnderAbi`). `CallSummary::proof` has `PrivateFrame` when some register of the body
  rests on it, and then every one that the call keeps lists it. Any other hypothesis, such as
  `NoAlias`, proves nothing, and a save that crosses a call is proven only when the returns of the
  routine called tell what they remove. A body whose `ret` are not shown to find ESP where the call
  left it, and whose calls do not explain it, may leave by another stack, as the switch of a fiber
  does. It proves none of the four kept. A body that calls nothing, moves ESP by a value that its
  instructions do not tell and returns by a stack that nobody can tell, or by a known place that is
  not the one of the call, gives back none of the registers that it writes, so they are destroyed.
  A `mov esp, ebp` or a `leave` moves ESP by a value unless EBP is there an address of the stack of
  the call, which the received EBP and a word taken from the stack may not be. That takes too the
  ones of a routine that aligns the stack or reserves a block by a value and restores ESP from
  memory. One that makes calls, has an `enter` or moves ESP only by amounts that its instructions
  tell, as in a loop, destroys only the ones that it writes and does not read, since what it saved
  may come back when the other side switches again. A body that writes none of the four, nor memory
  but by a `push`, nor ESP but by its calls and returns, and that has no exception handler and no
  call through a register or through memory keeps them without the dataflow, under the convention
  when it makes calls. This dataflow has the ceilings of a flow of its own, apart from those of the
  analysis of the function, so a function whose body needs it may pay both. A body with an
  instruction that gives the control to other code (Local dataflow) proves no register kept. A
  quota that stops it refuses the whole body, the bytes removed included, and the callers take the
  default effect with that quota as its cause.
- A body that uses the EBP it receives works in the frame of its caller
  (`CallSummary::caller_frame`), so it may write any position there and keep the address of one.
  A use is the received value in an address, a copy, a store or a result that depends on it, on
  some path from the entry. A write that may not happen, such as `cmovcc ebp, eax`, leaves the
  received value there. A `push ebp`, a `pushad`, an `enter` of up to one level, a write that
  does not depend on it, such as `xor ebp, ebp`, and a use of BP alone are none. An `enter` of
  more levels reads the frame of the caller. After `push ebp; mov ebp, esp` or `enter` the
  received value is in the frame of the body, and a read of `[ebp]` is a use while EBP still is
  that frame, though not the one that a `pop ebp` or a `leave` does.
- These bodies are taken to keep the frame of their caller under the convention, which the
  answers list as `AbiAssumed`. One that is not read, and one that only leaves the EBP it
  received to a routine that it calls or jumps to, as the `StartExe` of the Delphi runtime does.
  One that copies the received EBP through the stack, by `push ebp; pop eax`, by a `push ebp`
  that is an argument, or by a read of the saved one that is not `[ebp]`, such as `[esp+4]` or
  one through a copy of the frame pointer. One that saves EBP under other registers before
  `mov ebp, esp`. One that sets EBP, restores it by `pop ebp` and only then uses it. One that
  sets the frame by `lea ebp, [esp]`, or sets it again by `lea ebp, [ebp]` or by an operation on
  EBP such as `and ebp, -4`, before it reads `[ebp]`. No real routine that does so was found.
  One that receives the address of a local of its caller in ESI, EDI or EBX, and so may write
  that local. One that has no frame and calls or jumps to a routine that reads `[ebp]`, as one
  that only loads EAX before the jump. The body of a routine that ends by a jump gives no count,
  so there the caller loses the positions of its stack unless a name or the table gives one.
- A routine may write the words above its own return address, which are its arguments and the stack
  of its caller. The caller takes them as kept under the convention (`AbiAssumed`), unless the body
  shows that one of them has another value at every `ret`, or jump to other code, that it reaches
  (`CallSummary::left`). The body shows that when the last write of the dword is a number, by an
  address told by what it received in ESP, in another register or in an argument, with no hypothesis
  but the ones that every position of the caller rests on after the call, `AbiAssumed` and
  `PrivateFrame`. So one that calls another routine and then writes by its own frame pointer is
  read. In the caller that address may rest on what every position of it rests on after the call, as
  the ESP that an earlier call gives back does, and the value then lists it. The caller has that
  number there, as after a store of its own, or an unknown value over the bytes of the write when
  the number depends on the path or the write is not of a dword. An object of the same class is
  another value too, so the class of what was there is lost with it. The answer is then a candidate,
  and a step of it names the call that left the value, and what its address rests on. After a call
  of which nothing is known the ESP of the caller is not known either. A routine that then writes by
  ESP above the arguments that it removes may write over any position, also when it writes in its
  own arguments and leaves them to its caller, as a `cdecl` routine does. Nothing is supposed of the
  positions, and a step of the answer names that call too. A number in a part of a dword changes it,
  also when each path writes another part. What may have changed the dword hides the write, which is
  a later write by an address told by something else, one of a value that is not known, one that may
  not happen or a call. Of two writes over the same bytes only the last one of each path counts, so
  what every path clears later is not left. A variable of the module and the block of the thread are
  no place of a frame, so a write there hides nothing. The code that a jump leads to is not read,
  and keeps the frame by the convention, as a routine that is called does. A routine that is only
  the jump leaves what that code leaves, which is read once for all the routines that only jump
  there. A write by `fs` of no exception frame of the flow keeps a body from being exact, and what
  it leaves is read too when it returns with no frame linked. A value of any size that an
  instruction writes without reading memory, as `stosd`, `movd`, `movq` and `fstp` do, and a
  register with one of some numbers leave an unknown one there. When the paths leave different
  ones, all are told, and what was there is lost when the caller knows each of them and none is what
  it had. The parts of a dword that each path writes are of one dword of the caller when what the
  routine received is a multiple of four. With another pointer they may be of two, and a caller that has the
  object in one that only some paths change loses the class without need.
- What a routine may write is a list of its own (`dataflow/may.rs`), with every write by an
  address of what it received, or at a fixed one, that some path makes, whatever it puts there.
  Each one has the register or the argument that brings the address and the distance from it, or
  the fixed address, how many bytes may change and what they get. A position of the frame of the
  caller where one of them falls has no known value after the call, except in two cases. It stays
  as it was when the write puts there what the caller already has in it. When every path makes the
  write and no other of the list may be over it, which takes that the caller knows where the other
  ones are, the position has what the routine put there, a number or the value that the caller
  passed, and an object that is passed keeps its class. The list leaves out the bytes at each end
  of a write that every path from it to the return, the ones of the exception handlers included,
  writes again for certain, for up to 64 places. The certain writes in any other place take none
  out and count as ones that some path does not make, so the class may go away and no limit is
  told. In the requests to real files that were measured, some routines write in up to 278 places,
  and with 512 places every answer stays the same. It leaves out the write that puts back what a
  load read from the same place too, with the ones between the load and it. An index is taken to
  stay within what its known bits allow. So is the bit offset of a `bts`, `btr` or `btc`, which
  moves the write by whole dwords. With an offset of a byte, as in a routine that takes an element
  out of a set, the write is in the 32 bytes from the address on. A byte that may be a part of an
  address of the frame bounds only the bit offset, and as an index or a count it is as one of no
  known bits. A write by an index of no known bits, one that may change more than 255 bytes, and a
  repeated one whose count is not known may change every position from where they start up to the
  address that the routine received. Past it
  they get as far as anyone who has that address (see `upward-blocks` and `cleanup-bounds`). One
  by an index that starts in the frame of the routine may change every position of the caller when
  what is known of the index lets it get past the return address, and is taken to stay in the
  routine when nothing is known of it, as a repeated one of an unknown count is. No limit is told
  for what this takes of the frame. An index that does not go by whole dwords may leave parts of
  what is put in two of them, so nothing is known of what is there. After a string instruction the
  next one is as far as the count tells, in either direction. A write by an address that the
  routine calculates in another way, one by ESP after it moved it in a loop, and what the routines
  that it calls write are not in the list, and leave the convention in the answer.
- The summary of a routine has 32 parts (`dataflow::MOST_LEFT`). The bytes that change to nobody
  knows what take one for each run of up to 255 bytes, whatever is put over them, and each dword
  with a value takes one. So a routine that clears what is around a dword of the caller, which is
  two runs, and puts an argument in 30 separate dwords there is told whole, and with 31 it is not.
  When there is no room, the farthest numbers from what the routine received lose their value first,
  and join the runs if that is enough. The caller still knows that those places change, and the
  answer is `Incomplete` with the quota of the dataflow only when the caller reads one of them. When
  it is not enough, or the routine writes in more than 512 places, an answer that needs any position
  of the caller after the call is `Incomplete`. The table of an object, at 0, is always told, and
  the parts that are left out are the farthest ones. A load of a field right after the call is
  `Incomplete` too, when it is between the numbers left out that can be an address and the summary
  does not say what is there. The load of another object is too.
- The body also shows when every `ret` that it reaches has in EAX what the routine received there
  (`CallSummary::gives_eax`), or one number, whatever hypotheses it rests on. What was received and
  comes back from the stack after a call is not told, since the routine called may write over it as
  its argument, but for the object of a constructor with the frame of the compiler. Anything else
  that a body which was read has there is `GivesBack::Unshown`, and `GivesBack::Unknown` is left to
  the routines that were not read. The object that a call makes is of the class of the reference
  only when the constructor was not read, or when it has the frame that the compiler gives (Local
  dataflow) and no `ret` shows something else than what its call of `@ClassCreate` gave. What the
  dataflow does not follow to a `ret` counts as that object there, since the compiler keeps it in a
  register across calls or in the frame, so a constructor of that form that gives back another
  object which it loads is not told apart, nor is one that puts another table in its own. With 0 in
  DL, one that gives back what it received keeps the object. Every other constructor that was read
  gives no type, and a step of the answer says why. The body of one in another module is not read,
  also when that module was given.
- The body of the cast of `as` is read up to its jumps to other code, since many raise the error by
  one. It has to give back what it received, to have a branch, and to have a call or such a jump,
  because one without them raises no error for any object. What it compares is not read.
- The constructor of a record has the name form of the one of a class and takes no flag in DL,
  so with two parameters or more it removes 4 bytes less than the name of the other says. When
  the two readings of a name differ, its count is used only if the image shows that the owner is
  a class, by an import of its VMT (`@Unit@TClass@`) from the same module or, for a routine of
  the image, by its export, since only a class has a VMT. So the constructor of a class has no
  count when nothing of the image names that VMT, as when only the constructor of an ancestor is
  called. The constructor of a helper of a record takes no flag either and its owner has a VMT,
  so its count is wrong in an image that imports that VMT.
- A routine that reserves its outgoing arguments by an amount from a table, and leaves them to
  the routine that it calls, moves ESP by a value too. The `SetFloatProp` of the `TypInfo`
  unit does, and brings ESP back, but the body does not show it. So its count is unknown,
  though its name tells the right one, and what its callers keep on the stack is lost.
- A call to `TryFinallyExit`, known by its name or its bytes (`CallRef::runs_finally`), runs
  the innermost finally body of the function that makes it. It works in the frame of its
  caller and destroys EBX, ESI and EDI, whatever the sources say. EBP is kept under the
  convention. Which of the three a finally body really writes is not looked at, so a function
  loses the value of one that all its finally bodies keep, which few functions read after the
  call.
- A row of the table holds what the flow of an `@System@@` routine of a Delphi 5 package
  shows (the bytes removed, the callee-saved registers a leaf never writes, the ones it
  destroys) with the SHA-256 of its bytes. Only helpers that the public `System` unit of
  Delphi 5 declares have a row. It applies to a local export of that name whose
  bytes have that digest in an image with the marks of a Delphi 5 runtime, and never to an
  import, whose bytes are not in the image. The same bytes exist in later versions, so the
  image must have the time stamp the Borland linker wrote before Delphi 2006, the exports that
  came with the Delphi 5 runtime and none of a later one (`rtl_table::version_evidence`). The
  marks are a heuristic checked against public sources and one runtime package, not a general
  identification of the Delphi version. Without them the call keeps the conservative effect of
  the table (`OtherVersion`).
- Precedence per field. A body that proves the stack with no hypothesis comes first, then the
  table, then the count of any other body, then an exact count of the name. Two sources that
  disagree, or returns of the body that disagree, leave it unknown
  and count the conflict, and a name the body or the table contradicts is overruled. A count
  from the table carries `RtlMeasured`, from the name `AbiAssumed`.
  `Returns` is never given, and the result is always EAX, since no source shows a routine
  without one. A register destroyed by the body or by the table stays destroyed. Otherwise
  the table gives `Measured`, first among the sources, unless the body disagrees with it on
  the stack or its returns disagree. Then a proof of the body with no hypothesis gives
  `BodyProven`, a proof under the convention gives `BodyProvenUnderAbi`, and the rest stays
  `Assumed`. So `BodyProven` appears for a
  register only where no applied row gives `Measured`. The count the body removes
  also settles the reading of Self of a member whose first parameter is a metaclass
  (`abi::settle_self`).

`EffectCache::prepare` does the work of the callees before the dataflow asks, since
`CallEffects::effect` takes no budget. The evidence of `EbpHandler` is about the RTL routine
that the stub of an exception frame jumps to, `HandleFinally`, `HandleAnyException`,
`HandleOnException` or `HandleAutoException`. The name of an export or of an import gives it,
on the supposition that a routine of that name does what the measured ones do. A routine that
the flow knows by its first bytes has it only with the measured bytes up to where it gives
control to the handler, compared by digest with the relocated fields as zero, for the kind of
the frame. `EffectCache::prepare_handlers` checks those bytes, once per stub, and the value
queries refuse a function whose stub a cumulative quota left unprepared. A cache belongs to the image of its first
preparation, and the evidence of the version with it, so it refuses another image
(`CfgError::ImageMismatch`). A `CallRef` does not carry its image and the effect is found by
the RVA of the target, so the cache does not implement `CallEffects` itself. The dataflow
reads it only through `EffectCache::analyse` and `EffectCache::audit`, and `effect_of` takes
the flow with its call, all of which refuse a flow of another image before reading any call.
Their flows (`FlowOptions::LOCATE`), the reading of their bodies and of their names and the
bytes of the rows are charged to the session. Each export name at a target pays one unit per
walk of them, whatever it says. A refusal is classed by how its quota counts. The
work of the session and of the parent, the re-decode work and the memory of the parent
(`SessionWork`, `ParentWork`, `Redecode` and `ParentMemory`) only grow and never come back once
spent (cumulative), the quotas of one flow, the ceiling of its dataflow included, start again
with the next (per operation) and the temporary, retained and live memory comes back when a
construction ends or a flow leaves the cache (temporary).
The first cumulative quota that refuses a charge ends the preparation, and
every target not prepared keeps the default with that quota as its cause. A quota of one flow or
of the live memory refuses the body of its target only, and keeps the quota
(`BodyRefusal::Exhausted`). A fixed limit that leaves out a part of the body does the same, with
`Span` for a jump in the section of the start to 256 KiB or more past it, and `Edges` for a table of
more than 4096 entries, one whose bound may be further up than the `MAX_BOUND_CHAIN` instructions
before its jump and an `on` table of more than `MAX_ON_ENTRIES`. The edge that is not followed keeps
it (`UnresolvedEdge::limit`). A routine that is only a jump to code that starts no function, out of
its flow for being far ahead, before it or in another section, is read where it goes instead, with a
reach from there. That code is read once for all the routines that only jump there. When it goes on
in code that starts no function, at the routine or after it in the same section, no flow holds both
parts, and the body is refused with `Span` too. In both cases code starts a function when it has an
exported name or is a published method or a VMT slot. A call from another routine does not make it
one. A part left out may give back another EBP, remove any number of bytes or return
with a frame linked, so every answer of a caller names the limit, one before the call included, and
the exit code is 2. An effect that a quota refused, either way, has the default fields
and summary (`CallEffect::summary`, the one that `analyse`, `audit` and the value queries read),
whatever its name and the table say, since its body could contradict them. The name and the row
stay in the effect as what they said, and `CallEffect::refusal` gives the quota, apart from a
default for want of evidence (no name, a target outside the code, an invalid start). The entry
of a body that a quota of its flow refused stays, so it is not prepared again and gives the same
quota to every later call, the targets after it are still prepared, and the effects prepared
before it stay. The analysis of
a value query reads the body of its own function while it decodes the flow, and the cache keeps those facts, which are the ones
`read_body` gives for the same flow, so a later call to that function needs neither its flow
nor another reading.
`examples/effects_probe.rs FILE LABEL [table]` counts the sources and their costs per call
site, and with `table` measures the rows of a package. `BPL_XREF_EFFECTS=abi` makes
`examples/dataflow_probe.rs` use these effects.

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
- A hash table is more than its entries. For `t` bytes per entry and a capacity
  of `c`, one function bounds what the `hashbrown` of the pinned toolchain
  allocates by `(t + 1) * (c + c / 7 + 1) + 32` bytes. The maps of the DFM event
  index and the map of the properties of the DFM JSON charge it before the table
  is made or grows, so the old table and the new one are both covered while both
  live, and charge apart the text and the lists that the entries own. So do the
  tables of `flags`, of `fingerprint`, of the ancestors of a class and of the starts of the
  code index. The sets of
  the dataflow count their table by it, as Local dataflow describes. Counting
  allocator tests compare the bound with the real allocations at every size up
  to 14,337 for the entries charged, or for others of the same size. The maps
  that are made at once, those of the functions and of the JSON properties, are
  tested at the sizes around each growth. The layout is not one that the
  standard library promises, so those tests are what a new toolchain has to
  pass.
- `Budget::sort` charges `n` items `n * (log2(n) + 1)` units, with the logarithm
  rounded down, before their sort runs. The merge of `src/sorting.rs` never
  compares more than that, whatever the order of the items. A list of more than
  33 items out of order also takes up to the memory of half of it, and a list
  whose items own memory takes four bytes for each. Both are charged first.

Sources for the mapping policy are Microsoft's format, the Corkami samples and
the Wine implementation, with repository fixtures and real Delphi binaries as
compatibility checks. The parser models a bounded static view of image mappings.
[PE/COFF specification](https://learn.microsoft.com/en-us/windows/win32/debug/pe-format)
[Corkami PE notes](https://github.com/corkami/docs/blob/master/PE/PE.md)
[Wine image mapper](https://github.com/wine-mirror/wine/blob/master/dlls/ntdll/unix/virtual.c)

## Build verification

The script uses the exact toolchain in `rust-toolchain.toml` and Cargo's locked
resolver. `--offline` requires the toolchain and crate cache to be provisioned.

The executables are meant to hold no path of the machine that built them, so the
script remaps the source tree to `/bpl-xref`, the cargo home to `/cargo` and the
standard library sources that the `rust-src` component installs to
`/rustc/<commit>`, the name they have without it. These remaps are the only flags
`rustc` gets. `RUSTFLAGS`,
`CARGO_ENCODED_RUSTFLAGS` and the `rustflags` of config files are left out, so a
flag such as `target-cpu=native` on one machine never reaches the executables. A
different linker is set with `target.<triple>.linker`, which is not a flag and
still applies.

`--check-paths` fails if an executable holds the source tree, the cargo home, the
rustup home, the sysroot, the home or the temporary build directory, or any path under a
`home`, `Users`, `.cargo` or `.rustup` directory, in 8 bits or in UTF-16 and with
either separator. The message names the kind of path and never the path. A
directory already called `/cargo` or `/bpl-xref` is not searched, since the remaps
write that name.

`--verify` runs that check, then builds from two source trees and compares SHA-256
on the same host and toolchain. CI runs `--verify` on Ubuntu and `--check-paths`
on Windows, where two builds are not compared, and tests the crate on both. The
development executable runs without Cargo or Python.

```sh
cd src/bpl-xref
cargo fmt --check
cargo clippy --locked --all-targets -- -D warnings
cargo test --locked
```

## Third-party notices

`THIRD-PARTY-NOTICES` carries the license of every crate in `Cargo.lock`, taken
under MIT, and of the Unicode data behind `src/unicode_printable.rs`. It has to
accompany a copy of the executables. The notices of the Rust standard library and
of the C runtime are not in the file. After a change of `Cargo.lock` or of that
table, write it again with `python src/bpl-xref/notices.py`, which reads the crate
sources Cargo downloaded. The Python test suite compares the file with what the
script writes.

A crate gets its `LICENSE-MIT` and the lines of its `src/` that open a `//`, `///`
or `//!` comment with `Copyright`. A crate with no legal file at all and such a line
gets the standard MIT text with it. The script stops at a crate in any other case,
at one that is not offered under MIT, and at one holding a file named `LICENSE*`,
`LICENCE*`, `COPYING*`, `COPYRIGHT*`, `NOTICE*` or `UNLICENSE*`, Rust sources
aside, other than `LICENSE-MIT`, `LICENSE-APACHE`, `COPYING` and `UNLICENSE` at
its root. The last three are taken to state the other licenses of the crate and are
not read.

## CFG

`cfg` builds control-flow graphs on demand from a validated `PeView` and its
`CodeIndex`. It stores compact blocks and edges, not the 184-byte `Instruction`
IR. Instructions are re-decoded from the mapped image when a query needs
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

The budget tracks temporary memory, retained memory, session memory, total live
memory, peak live memory, the memory charged to the parent, the volume of every
reservation (`cumulative_bytes`, a cost statistic), session work, per-flow work
and work spent re-decoding. The limits are `temp_live_bytes`, `cache_live_bytes`
(memory retained by leases and the cache) and `total_live_bytes`, all below the
remaining parent budget. Collections charge their added capacity before they
grow, including blocks, edges, calls, unresolved references, the decode map, the
pending queue, the leader set, the sets of failed and rejected candidates, the
overlap-resolution arrays and the cache's administrative vectors. Memory is
released only after the buffers it covered are destroyed, including leases,
evicted and replaced cache entries and the relocation index of another image.
Releasing more than a pool or a builder holds is an accounting defect. Debug
builds assert, and release builds free only what is held and mark the session
inconsistent (`CfgBudget::accounting_consistent`). Two other defects are
recorded the same way, a transfer to retained memory of more temporary bytes
than are held and a live total above the parent charge. The session keeps the
first fault and counts the later ones (`AccountingFault`, with the pool, a
stable site name, the amounts and whether the session was already closed).
`CfgBudget::accounting_fault` reads it during the session, and an
`AccountingMonitor` taken from the session also reads it after the session,
its caches and its leases were dropped, since they release into the session's
counters when they drop. The record holds counts and static names only.
`AccountingFault::warning_line` gives one line for stderr. An inconsistent
session keeps its answers, which stay correct, and only loses the reuse of
memory. Leaks, releases smaller than the reservation, are not detected. Work
is never restored, so eviction cannot make room by forgetting work already
spent.

The parent is charged by the session's high-water mark. A reservation charges
the parent only for the part of the new live total above the highest live
total already charged (`parent_charged_bytes`). Released memory is therefore
reused by later reservations of the same session without a new charge
(`reusable_bytes`), and nothing is ever given back to the parent, which stays
cumulative. Each session leaves its own peak in the parent, so several
sessions over one parent pay the sum of their peaks. Leases and caches that
outlive their session release into its counters and never credit the parent.
After an inconsistent release the session stops reusing memory and charges
every later reservation in full. Locator answers belong to the consumer and are
charged directly to the parent for each batch.

The decoder scratch (`InstructionInfoFactory`) belongs to the session. The first
flow reserves it as session memory, and every later flow of the same
`CfgBudget` reuses it without a new charge. It holds no image state and iced
clears it before each instruction, so reuse does not leak data between flows or
images. Each flow still validates its own image before decoding. Session memory
stays live until the `CfgBudget` is dropped. A build or a re-decode borrows the
scratch through a loan that gives it back when dropped, also while unwinding
from a panic in a consumer's visitor, so the session neither loses it nor
reserves it again.

Vector growth is charged as the capacity it adds. A growing vector moves its
elements to a new buffer allocated apart, and the old capacity is also charged
until the old buffer is freed. If the allocator gives more capacity than asked
and that excess cannot be charged, the new buffer is dropped and the vector
keeps its old one. B-tree entries are charged from the node layout of the standard
library. A node holds up to 11 entries, an internal node adds 12 child pointers,
and every node except the root keeps at least 5 entries. Each entry is charged a
fifth of an internal node, and each tree charges one root node before its first
entry and keeps it until the tree is dropped. On 64-bit targets that is 66
bytes per decoded instruction, 31 for each queue, leader or rejected entry, and
800 bytes per flow for the roots of the decode, failed, rejected and pending
trees. The
layout is not a guarantee of the standard library, so a unit test checks these
bounds with a counting allocator. Another one checks, at every allocation and
reallocation, that the heap requested by construction, the cache, leases and
the Locator stays within the bytes charged for live memory, on minimal flows,
long and branching flows, overlapping candidates, calls, jump tables, exception
frames and Locator batches with evictions, with the four combinations of
`include_jump_tables` and `include_exceptions`. Sizes are the requested
layouts, so allocator rounding is outside the budget. The decoder tables that
iced builds on the first decode are a fixed cost of the process (about 0.34 MB
and 7 700 allocations). They are built once, do not grow with the input and are
outside every budget. The shared counters of a `CfgBudget` are allocated by its
infallible constructor before any charge.

Decoding keeps aside construction work and temporary bytes for finishing the
decoded prefix. The bytes are charged as temporary memory while decoding grows,
so nothing else can take them before `finish`, which then draws on them before
charging anything more. They are 144 per decoded instruction, 208 per flow and,
per recognized table or frame, 128 plus 48 per distinct target. The amounts per
instruction, per flow and per target follow from the element sizes. One instruction adds at most one block with its
index entry, one call reference and two unresolved references, a vector's
capacity reaches twice its length, and the vector that grows keeps its old
buffer until the copy ends, which is 136 bytes rounded up to 144. The first
growth of the five vectors that grow per instruction allocates four elements
each, which is the part per flow. A table or frame target outside the span is
one unresolved reference with no decoded instruction behind it, so its share
covers that reference twice plus its capacity, and one edge. The 128 per
table or frame is a fixed amount, not derived from the sizes. The first growth
of the table, range and frame vectors is covered by it together with the margin
of the instructions of the site, which the tests check on the first table
or frame of a flow. A flow whose
decoding started is therefore never emptied by a lack of memory in `finish`.
In the unit tests, every `finish` checks that the bytes it reserved minus the
ones it released never exceeded what it held, and the tests build the shapes
that need the most per instruction, per flow and per target, including tables
whose targets are all beyond the span, at sizes just above every doubling of
the vectors and on parents swept around the smallest memory that completes the
flow. The retained quota and `single_flow_bytes` still refuse a finished flow
on purpose, as described below.

Work cannot be given back once charged, so the work reserve is only kept out of
the CFG quotas and out of the parent's remaining work until the overlap
resolution of `finish` ends. Every increase of it is checked against what is
left of the session, the flow and the parent, and a refused increase of either
reserve stops decoding before the instruction that needed it. The reserve holds
96 units per decoded instruction for the linear part of `finish`, which
includes finding the overlaps and the first pass of the resolution. From the
first time two decoded candidates overlap, it also holds 117 units per
candidate and once more for a greedy fallback, more past 131 071 candidates as
described below. The rest of the exact resolution only uses the work above the
reserve.

When the exact resolution of `finish` is refused by `FlowWork`, `SessionWork`
or `ParentWork`, its arrays are released, and the fallback, paid by its share
of the reserve, runs from the decoded set on arrays of its own. It takes the
candidates by lowest address from the entry, keeps one unless a kept candidate
overlaps it, and follows only the successors of kept candidates, without
structural successors or data ranges. The kept set has no overlap, keeps the
entry, reaches every kept candidate from it and does not depend on the
discovery order. It is not a subset of the exact result, since in an overlap it
can keep the higher candidate that the exact resolution rejects. The flow
becomes partial with the resource that refused the exact resolution and keeps
its blocks, so a flow whose decoding started is never emptied by a lack of work
in `finish`. `Flow::overlap_resolution` is `Greedy` for such a flow and `Exact`
for every other one, so a consumer reads the fallback from the flow instead of
inferring it from a partial status and overlap conflicts. The field fits in the
padding of `Flow`, so the slot that the cache charges per entry is unchanged.
Such a flow can still be refused by the retained quota or
`single_flow_bytes` like any other. The 117 units bound the fallback below
131 072 candidates, which covers `MAX_FLOW_INSTRUCTIONS`. Per candidate it
makes at most 48 comparisons in its priority queue, 30 steps in the windows of
14 candidates on each side, 18 in the binary search of a branch target and 14
more for its arrays, marks and map operations. A map insertion or removal
counts as one unit, as elsewhere in the CFG work. The tests count each of these
operations. A flow built with a larger `max_instructions` holds 4 units more
per candidate for each bit of its candidate count above 17, for the three
comparisons of a deeper queue level and the one of a longer search, so 121
units from 131 072 candidates and 125 from 262 144. Decoding holds and the
fallback is charged the same function of the candidate count, and the increase
at a power of two is checked against the quotas like any other.

The share of the fallback is a cost in capacity. With the default limits, a
flow with one overlap at its start keeps the exact result up to about 30 400
candidates and ends in the fallback up to 31 300, where decoding stops and the
fallback keeps that prefix. The tests fix these limits.
Leader and block collections, edge capacity, reachability arrays and in-place
normalization are charged before the operation. Normalization compacts blocks,
edges and calls without changing the ordered block index until all reachability
lookups finish. If a finish reservation fails, or the `max_edges` limit stops
the generation of edges, the result is discarded as an empty coherent partial
flow instead of keeping blocks whose successors were not recorded. An emptied
flow reports the reason that emptied it, which replaces an earlier partial
reason. A block enters the block list only together with its index entry. A
failed leader reservation also empties the flow, because a missing leader would
merge blocks across a branch target. The `single_flow_bytes` limit is checked during
construction and again before returning. A retained flow larger than the limit is
discarded as an empty partial flow with `SingleFlow`.

`CfgBudget::build_flow` takes a `BuildKind`, either `InitialDecode` or
`Reconstruction`, so every build is charged to the per-flow quota. Charges,
reservations, releases and the finish reserve are crate-private, so a consumer
can read the counters but cannot unbalance them. `parent_mut` gives access to
the parent `Budget`, which only accepts further charges.

`CfgBudget::build_flow` returns the immutable `FlowLease`. Dropping the lease
releases the retained bytes recorded in private fields. Several leases can
coexist, and the budget stays queryable while they are alive. The lease does not
expose mutable access to vectors or byte counters. Temporary construction
memory is transferred to retained accounting without charging the parent
again. Leases and the cache share the retained limit.

### Session ceiling

The parent pays the peak live memory of a session, not every construction, so a
session that builds and drops flows one after another keeps the same parent
charge once it has seen its largest flow. What bounds a long session is then
its explicit work quota (`session_work`, eight units for each byte of the
image, between 4 and 256 Mi units) and the per-flow quotas, not the parent's memory.
Consumers that walk a whole binary (calls, fingerprints, interprocedural
analysis) can stay in one session as far as memory goes. Work is still
cumulative, so very large binaries may still need several sessions or a work
policy of their own.

### Cache

`FlowKey` contains the full `ImageId`, the start VA and the complete
`FlowOptions`, not a hash of the options. `ImageId` comes from `PeView` and must
match `CodeIndex::image_id()` and `ImportTable::image_id()`. A mismatch is an
error, never a cache hit.

`ImageId` is a 128-bit non-cryptographic digest of the file bytes (two 64-bit
FNV-style lanes). It separates images analyzed in one process by accident, and
identical bytes always share an identity, which is correct because they produce
identical flows. It does not resist an adversary who crafts two different files
with the same digest and analyzes both with one cache. That case is outside the
threat model of a session-local cache.

The cache keeps at most 32 complete flows in one vector ordered from least to
most recently used, plus the keys of the last 128 evicted flows. Both vectors
are allocated once, with exactly those capacities, the first time they are
needed, and the charge equals their real capacity. If the allocator returns
more capacity than charged and the excess does not fit the retained quota, the
allocation is undone and the cache works without that collection. They never grow afterwards,
so a full cache that evicts to make room is never charged again for growth.
Administrative bytes are released when the cache is cleared or dropped, and
an allocated administration stays charged until then, so a quota that holds a
flow alone may not hold it beside the administration.

When the transfer of a finished flow to the retained pool is refused, the build
asks the cache for room. The cache counts the least recently used entries whose
eviction makes the flow fit, charges the eviction work of all of them at once
as query work, and only then evicts them, so it evicts all of them or none.
Nothing is evicted when even an empty cache would not leave room (leases and
the administration stay), when the eviction work is refused, or for a flow
stopped by a resource, which is already truncated. A complete flow and a flow
that is partial for a structural reason (the final answer for its start) can
evict. A partial flow is not cached, so after it evicts, it stays in the
scratch slot and the victims are rebuilt when they are asked for again. The history of evicted keys is allocated only if it leaves the room of
the waiting flow, including any capacity the allocator gives above the charge.
Without it, a later miss of an evicted key is an initial build, which the
`redecode_work` quota does not bound and only the session quotas do. While the
cache evicts, the new flow is held as temporary memory and every victim is
destroyed before its bytes are released, so the live total never rises above
the peak of the build. A budget that is large enough never reaches this path.
A lease does not evict, so with a full cache `CfgBudget::build_flow` can come
out partial where `FlowCache::get` completes, and one cache never evicts the
entries of another cache of the same session.

A query charges its lookup and LRU work before it runs. If that charge fails,
the query returns an empty partial flow with the exhausted resource through the
scratch slot, and a stored flow and its LRU position stay unchanged. Query and
eviction work counts toward the session and the parent but not toward
`flow_work`, which bounds the construction of one flow, so a query neither
inherits the work of the previous build nor consumes the quota of the next. A
`Complete` flow is reusable. Partial flows are returned through the scratch slot
and are not inserted. The scratch flow of the previous query is released at
the start of every miss, before the build, so its retained bytes never decide
the status of the next flow. A hit keeps it. Eviction does not try to finish a
partial flow in place.
The reference returned by `FlowCache::get` borrows the cache, so a consumer
cannot retain a flow across eviction. It does not borrow the budget, so a
consumer can hold the flow and charge more work, such as re-decoding one of its
blocks, to the same `CfgBudget`. Counters record hits, misses, evictions,
reconstructions, uncached results and refused queries.

A cache binds to the first `CfgBudget` session that uses it. Queries and clear
from another budget return `SessionMismatch` without touching entries or
accounting. Dropping the cache without calling clear releases its entries,
scratch and administrative capacity in the bound session. The 32-entry and
memory limits are both rechecked after eviction attempts, so a failed eviction
charge never allows an extra entry to be inserted.

An entry may also keep the exact solution of the dataflow of its flow, for the
value queries. The fact is evicted, cleared and dropped with its flow, so it is
never read for a flow that the cache rebuilt, and a solution of another session
or of a flow the cache does not hold is not kept. Its slots are allocated with
the first fact, once, like the other administrative vectors, and its retained
bytes count toward the memory that makes the cache evict.

### Re-decoding and amplification

A miss for a key among the last 128 evicted keys is a reconstruction. Its
decoding is charged to the `redecode_work` quota as well as to the session and
flow quotas. The construction that follows (leaders, blocks, calls, edges and
normalization) is construction work, charged to the session and flow quotas
only, as in an initial build. A miss for an older key counts as an initial
build. There is no limit expressed
as a ratio of re-decoded to decoded work. The effective bounds are absolute.
`session_work` caps all CFG work of the session (at most 256 Mi units, and never
more than the parent's remaining work), `flow_work` caps the construction of
each flow (8 Mi units),
and `redecode_work` (half the session quota, at most 32 Mi units) caps
reconstructions inside the window. A consumer that alternates over more than 32
flows pays full construction for each miss until one of these quotas stops it.
Nothing produces `PartialReason::CacheThrash`.

A flow keeps no instructions. `CfgBudget::visit_block`, `instruction_in_block`
and `visit_range` decode the instructions of a block again from the image, with
the decoder scratch of the session, as `BoundaryQuery` or `SemanticRedecode`
work (`RedecodeKind`). Each query charges 64 units per instruction it may decode
before decoding starts, computed from the instruction count of the block and,
when the query stops at an address, from the offset of that address (each
instruction has at least one byte). The decoder then spends from an allowance of
exactly those units, so a query never charges more than it prepaid. If the
charge does not fit, the query fails with `CfgError::Exhausted` and decodes
nothing. `visit_range` refuses a range that needs more than
`MAX_BLOCK_INSTRUCTIONS` instructions with `Exhausted(Instructions)` before any
charge. Re-decoding is session and `redecode_work` work, not work of the last
built flow, so it does not depend on which flow was built before it. The flow
and the block must belong to the image (`ImageMismatch` otherwise), and a block
that is not part of the flow, or a re-decode that does not reproduce the block,
is `Internal`. Nothing is retained after the call. `CfgStats` counts one
`boundary_queries` or `semantic_redecodes` per prepaid query and the decoded
instructions in `redecoded_instructions`.

### Boundaries and evidence

Construction has two phases. Exploration decodes every candidate address
reachable from the entry through fallthroughs and followed branch targets. Each
address is decoded on its own, so the explored set does not depend on the queue
order unless a quota stops exploration. A failed decode (invalid bytes, or an
instruction that crosses the span or section end) ends only the path that
reached it.

Resolution then chooses the instructions of the flow. When two reachable
candidates overlap, the lower start wins and the higher one is rejected, unless
the lower one is reachable only through the higher one, in which case the lower
one is rejected. Reachability is recomputed after each rejection, so targets,
calls and references that depended only on a rejected candidate disappear with
it. Conflicts are settled one at a time in address order. A rejected candidate
that is reached again without being covered by a kept instruction is restored,
for at most 16 repair rounds. When one more could keep other candidates, the flow is
partial with `OverlapRepairs`. When the conflicts reject again exactly what the last
round restored, any number of rounds gives the same instructions, and the flow is not
partial for the rounds. Blocks, edges, calls and unresolved references are
derived only from the kept instructions, and every reference starts at a kept
instruction inside a kept block. The result does not depend on discovery order
when no quota stops construction.

Resolution first runs the classic loop, which recomputes reachability over
every candidate after each conflict, while its paid work stays within the fixed
cost of a decremental algorithm. That cost covers building the adjacency of the
candidates, a spanning tree that prefers paths through candidates that cannot
lose a conflict, one sweep and one repair round, and is linear in candidates,
structural successors and data ranges up to a binary search per edge. A flow
with no conflict, or with few, therefore pays exactly what the loop pays. Past
that cost the loop stops and the decremental algorithm runs from the start. It
settles the conflicts in the same order with the same rule and the same repair
rounds, and its result is the same set. When a rejection detaches part of the
tree, the detached candidates hang again from a reachable predecessor chosen by
a hash of its address, or are lost, and every operation of it is charged before
it runs. Its cost is linear on the overlap shapes measured, real and synthetic,
but it has no proven worst case. Addresses chosen against the hash make every
rejection move the same detached part, and the tests build such a case. The
work of a resolution is therefore the work of the loop when the loop ends within
the fixed cost, and otherwise that cost plus the work of the decremental
algorithm, with no bound relative to the loop. The quotas, not the algorithm,
bound what one flow can spend.

A branch to a kept instruction boundary splits the block, and blocks are never
emitted with overlapping ranges. Blocks end at branch targets, after conditional
or unconditional transfers and after terminators. Interrupt, exception and
indirect-branch instructions end the flow without a fallthrough. A far branch and a far
return (`retf`, `iretd`) are recorded as `FarBranch` without following a target.

Every required successor of a block end is either an edge or an unresolved
reference of that site. `OutsideSpan` marks a successor beyond the span or
section, `InvalidInstruction` a successor that does not decode, `InsideInstruction`
a successor inside an instruction that is in a block of the flow, `Overlap` a
successor rejected because it
covers a kept instruction it depends on, and `Deferred` a successor that a quota
left undecoded (including the fallthrough of a call). When the block quota
leaves out the instruction that covers a target, the target cannot be checked
against the flow and is `Deferred`, and the flow is partial with `Blocks`.

An instruction may also hold an address that is no successor, which is the
target of a call or of a jump that leaves for another function, the offset of a
far pointer, or a 32-bit constant, as in `push imm32`, `mov [m], imm32` and
`lea reg, [disp32]`. When that address is inside an instruction of the flow,
past its first byte, the code that starts there is not in the flow, as with a
jump to it. The site then has an `InsideInstruction` reference, which replaces
its `FarBranch` or `TargetFunction`, and the flow is partial with
`StructuralConflict`. A number that only happens to have the value of such an
address does the same, with or without a relocation. An address where an
instruction of the flow starts, or that none covers, does not change the status.

Only strong metadata (exports with function names, published methods and VMT
slots) marks a transfer as an exit to another function. The check runs before
the span limit, so a jump to a strong start before or after the entry is the
same `TargetFunction` exit. This records the metadata, not proof that the target
is an independent function. `DIRECT_CALL`, `PROLOGUE`, `SECTION_START` and
`EXPORT_UNKNOWN` are not promoted and do not stop a flow, and a backward jump to
such a start stays `OutsideSpan` and partial. It is never presumed to be a tail
call. `ExportKind::Data` never becomes a function start. A target equal to the
flow entry is never treated as an exit.

A fallthrough is not a transfer and does not consult function metadata. Code
that falls into a following strong start (for example after a call that does
not return) continues inline and can stay complete.

A call reference is created only from a kept instruction. Each entry keeps its
own site, optional target and classification (`Local`, `ImportUnambiguous`,
`ImportAmbiguous` or `Unresolved`). Two calls to the same target remain two
references. Calls do not expand the target flow. A raw `E8` byte inside another
instruction or in data does not create a reference. A direct call whose target
equals an import slot address is a local call to that address, not proof of a
call to the imported function. An indirect call is resolved only when its
operand is a 32-bit absolute memory slot without base, index or segment prefix.
The slot is looked up with both `slot_at` and `by_slot`, so unambiguous and
ambiguous import slots stay distinct. Other indirect calls remain unresolved with
an explicit reason. Indirect branches record an unresolved `IndirectBranch`
reference and do not make the intraprocedural flow partial. `Near16` keeps the
effective 16-bit target produced by the decoder and is rejected only when that
value does not map into the image.

### Jump tables

With `include_jump_tables`, construction runs in recovery rounds. Each round
explores the closure of the entry and of the targets of the current structures,
resolves overlaps with the structural successors and table bytes of that state,
and recognizes the tables again from the kept instructions. No recognizer
result of an earlier round is reused. The previous state only tells the
recognizer which tables were exclusion zones of this resolution, for the
dependency rule below. The explored set only grows. Rounds converge when the
recognized state (sites, descriptors, targets, reasons and confirmation) equals
the state used for the resolution and every table in it is confirmed. A table
is confirmed when every distinct target inside the span is the start of a kept
instruction. An unconfirmed table at that point is rejected, which changes the
state and runs another round. A repeated state or `MAX_RECOVERY_ROUNDS` starts
a monotonic reduction that keeps only records equal in consecutive states, and
the sites left out of it are `StructureUnsettled` with `RecoveryRounds`. The kept
set of the final state is applied once, at the end. With the option off,
construction is the single exploration and resolution described above.

A site is `jmp dword ptr [index*4 + disp32]` without a base register, with an
index other than `esp`. Its bound must dominate it on a linear chain of at most
`MAX_BOUND_CHAIN` kept instructions linked by fallthrough, the jump included.
No instruction of the chain after the comparison may be the target of a kept
branch, of a structure, or the entry, nor of a direct jump or call that leaves
for another function or goes through a far pointer. Its address may not be a
32-bit constant of a kept instruction either, as in `push imm32`,
`mov [m], imm32` and `lea reg, [disp32]`, since a `ret` or an indirect call may
go there. Only what the flow itself holds is checked, so other ways in do not
refuse the bound. The map of `case` has a line of evidence about these:

- what an exact flow does not follow, as the code after an interrupt, which
  [case](#case) lists;
- an address inside an instruction of the chain, which leaves the flow in
  `StructuralConflict`.

The line of the map with `for the program this assumes` is about these. Nothing
else in the map tells about them, unless the flow also has one of the above:

- what enters the chain past the start of the function by a way that the flow does
  not show, which every flow supposes that nothing does ([Local
  dataflow](#local-dataflow)). This holds for every map of `case`, whatever gave
  its bound;
- the flow of a start that only a call or a jump gives, which no claim reads when
  another start holds the jump ([Location queries](#location-queries)), unless the
  first answer about the jump named it ([Bounds from every
  path](#bounds-from-every-path));
- the handler of a frame that the flow does not show ([Local
  dataflow](#local-dataflow) lists these frames);
- the code after a call to a routine that is taken as one that does not return,
  and does;
- the code that the handler of another function goes on with after a fault, at the
  same instruction or at another one, with other values in the registers.

The accepted bounds are these:

- `cmp selector, imm` followed by `ja` (count `imm + 1`) or `jae` (count `imm`),
  with no flag write between them and the fallthrough leading to the jump;
- `and selector, 2^k - 1`, count `2^k`, when any value may reach the mask.

Between the comparison and the jump, the selector may only be copied with a
32-bit `mov`, zero-extended with `movzx` from an 8-bit or 16-bit register, or
replaced by one byte read from an index table (`movzx r32, byte [r + disp32]`, or
`mov r8, [r32 + disp32]` into the low byte of the register that addresses it). A
comparison of a narrow register is accepted only when the jump uses its zero
extension. The width of a narrow register is no bound. So a comparison of the
32-bit register is accepted before the extension of its low part only when
every value that it admits fits that part, never before the extension of `ah`
and the like, and a comparison of a narrow register with its largest value,
which excludes none, is refused. Adjustments before the comparison do not
matter, because the unsigned comparison tests the adjusted value. Only the
nearest bound is read, so a table may hold entries that a tighter comparison
farther from the jump keeps out of reach, as in
`cmp eax, 5; ja; cmp eax, 7; ja`. The two entries past the end are the bytes
after the table. With relocations they are read only when they are relocated too,
as the entries of another table that follows. The flow then takes the code that
they reach for code of the function. It may give a wrong owner, and drop a true
site inside the bytes that it decodes there. A `div` or `idiv` between the
comparison and the jump may trap on more values, and it is not read either.

An instruction between the bound and the jump that gives the control to other code
refuses the table, since that code may go on there with another selector. These are
the privileged ones (`hlt`, `in`, `out` and the like), `bound`, `getsec`, `enclu`,
`vmfunc` and the ones of VIA PadLock.

A mask caps the selector, but a test before it may leave some of its values
out, and the table then has fewer than `2^k` entries. So the chain goes on
above the `and`, within the same limit, up to the entry of the flow, where a
register is taken to hold any value. On the way the value may be copied,
extended, negated, inverted, shifted right by a constant, or added to a constant
(`add`, `sub`, `inc`, `dec`, and `lea` of one register and a displacement), and
no branch, call, `bound`, `div` or `idiv` may be crossed. The last three trap on
some values, and what they test may be a copy of this one. The value must be
wider than the mask, which otherwise is a zero extension, and not come from
`esp`, whose low bits are not free. Other paths into the mask do not matter,
because it admits every value that they bring. A test that a caller makes before
a call or a jump to the entry is not seen. The other instructions that trap
depending on a register, as a load of a segment register, `rdmsr` and `mov` to a
control register, do not count as a test.

These are the known forms that are refused even when the table does have every
entry that the bound admits, because the chain does not tell them from the ones
that have fewer. None of the 5,187 table jumps measured in 21 binaries and 17
public Delphi packages loses a right table to them:

- a mask of a value read from memory, as in
  `mov eax, [m]; and eax, 7; jmp [eax*4 + table]`, or returned by a call. It
  includes a parameter passed on the stack, as in
  `mov eax, [ebp+8]; and eax, 7; jmp [eax*4 + table]`, which is how a compiler
  may write `switch (x & 7)` in a `cdecl` or `stdcall` function. The program may
  have tested the value in memory, before it was stored there, or
  in a called function that does not return;
- a mask below any branch or call, even one that has nothing to do with the
  value, as in `test edx, edx; je; and eax, 7`;
- a mask that only a `jmp` reaches;
- a mask below a `bound`, `div` or `idiv`, even one that has nothing to do with
  the value;
- a mask whose chain to the entry of the flow has more than `MAX_BOUND_CHAIN`
  instructions, the jump included, as after a long prologue without a branch;
- a mask below any other write to the value, as in `add eax, ecx; and eax, 3`
  and `xor eax, ecx; and eax, 7`;
- a mask below a tighter test, when another way into the mask brings the values
  that the test leaves out, since only the instructions that fall into the mask
  are read;
- a mask that keeps every bit that an extension or a right shift leaves, as in
  `movzx eax, cl; shr eax, 5; and eax, 7`, since the width of the value is then
  the bound;
- a mask in bytes that no flow covers, which show no entry;
- 256 entries that only the width of the register bounds, as in
  `cmp cl, 255; ja; movzx eax, cl` and `cmp ecx, 1000; ja; movzx eax, cl`;
- a chain that a direct jump or call of the flow enters where another function
  starts;
- a chain with an instruction whose address the flow holds as a constant and
  does not go to.

Signed or reversed conditions, other masks, a mask that some value may not
reach and any other write to the selector make the site
`JumpTableAmbiguousBound` when the chain holds evidence of a bound for the
selector, which is a conditional branch, a `cmp` or `test` of the selector or
an `and` of it with an immediate. Without such evidence, as when a call, an
arithmetic write or a junction stops the chain before any branch, the site is
`JumpTableNoBound`. A count of zero is ambiguous, and a count above
`MAX_TABLE_ENTRIES` is `JumpTableTooLarge`.

The address table has `count` entries, or `max(index byte) + 1` entries behind
an index table of `count` bytes. Both tables must be file-backed bytes of the
jump's section (`JumpTableUnbacked`, `JumpTableTruncated`). When the image has a
relocation directory, the displacement of the jump, the displacement of the
index load and every address entry must carry a HIGHLOW relocation, and a
damaged directory rejects every table (`JumpTableUnrelocated`). The relocation
index is built once per session and image as session memory. Its scan spends only
the work that the session and the parent have above the reserve of `finish`, and
the quota that refuses it is the one of the two with less left. Relocations out
of order also pay for the comparisons and the moves that sort them. Every entry must
point into executable code, and no target inside the span may start inside a
kept instruction, at a failed decode or inside table data
(`JumpTableTargetInvalid`).

Table bytes become `DataRange`s of the state. In resolution, a kept instruction
that intersects a range loses unless the table's site is reachable only through
it, in which case the table is rejected with `JumpTableOverlap` in the next
recognition. A table that covers its own chain or jump is rejected. Sites that
share a table base and kind share one range with the largest extent. Any other
intersecting ranges, including an index table and an address table at the same
start, reject both tables. A range exists only while its
table is in the current state.

A confirmed table adds one `EDGE_TABLE_CASE` edge per distinct target in the
flow, and targets outside the flow become unresolved references of the site. The
flow keeps a `JumpTable` descriptor per table (site, table, index table, count,
entries and default target) and its `DataRange`s, but not the value-to-target
map, which is read again from the image when a consumer needs it. A rejected
site keeps its reason as an unresolved reference and makes the flow partial
with `UnresolvedTarget`, or `StructuralConflict` for `JumpTableOverlap`.
The code that only a rejected table reaches is not in the flow. It may be what
kept another table from being accepted, so rejecting one table may let another
one in, in a flow that is partial. `FlowMetrics` counts kept table sites (also
with the option off), confirmed tables and recovery rounds.

Rounds charge exploration as usual and charge in advance the resolution arrays,
one scan of the kept instructions for both families of structures, every
re-decoded chain instruction, every table entry, the sorts of the tables in
their worst case, the searches that check them, the comparison and the summary
of the states and every temporary vector. While the explored set holds a table
site, the scan fills two maps with one bit for each byte of the flow, and
clearing 64 bits costs one unit. One map tells where the kept instructions start
and the other which addresses are ways into them, so a step of a chain and the
check of a target read one bit each. The maps grow with the distance between the
blocks, so they are built only when clearing them costs at most the pass of the
scan or the searches that would replace them. Otherwise each way in is searched
in the instructions once and marked there, and each target is searched too. A
resolution that keeps every instruction has nothing to remove and pays for no
other pass. The finish reserve grows with the tables of the state. The first
round without a table site keeps the resolution without structures.

### Exception frames

With `include_exceptions`, Delphi exception frames are a second family of
structures in the same recovery rounds. The round state holds both families,
convergence compares the whole state, and the monotonic reduction runs over the
records of both. Turning the option off leaves construction as without it,
with no handler recovered and no RTL call marked.

An opening is `push ebp; push H; push fs:[r]; mov fs:[r], esp` with the same
base register in both `fs` instructions, or the same sequence with absolute
`fs:[0]` operands, and all four instructions must be kept. A kept `push ebp`
that starts the bytes of an opening whose other instructions are not kept is
`ExceptionOpening`. `H` is a stub `jmp rel32` to the routine or to an import
thunk `jmp dword [slot]` of it, the only stub form that is recognized. Parts
of the frame placed after the stub start at the end of that instruction. The
routine is identified by its export
name, by the name of the import behind the thunk, or by the byte signature of
the Delphi 2009 to 12 RTL. Names must be decorated
(`@System@@HandleFinally$qqrv` and the like). The code index resolves the export
names once, keeping at each address the first in name order, and charges each
name with the `@System@@` prefix before it reads it. Identifying a target then
reads no export name, whatever their number, and of an import name only the
bytes that can hold a known routine. A signature is accepted only for the
complete frame shape below, and an unknown routine is `ExceptionStub`. The
routine gives the kind.

- `HandleFinally` (finally). The stub is followed by `jmp L` with `L` before
  `H` and after the opening. The finally body starts at `L` and ends with
  `ret` at `H - 1` or `pop r; jmp r` at `H - 3`, the terminal. The normal
  continuation `CONT` is the value of a kept `push CONT` at `L - 5`, or before
  a kept `jmp L`, preceded by a kept closing (`xor eax, eax; pop edx; pop ecx;
  pop ecx; mov fs:[eax], edx` or `pop fs:[0]; add esp, 8`). Several values, or
  none while some candidate is kept, are `FinallyContinuation`. When no
  candidate is kept because the protected body never reaches its end, the frame
  keeps the value read at `L - 5` with `FRAME_CONT_UNREACHED` and gets no
  continuation edge.
- `HandleAnyException` (except) and `HandleAutoException` (safecall). The
  handler body starts right after the stub and may not begin with a direct
  jump back before `H`, which is the shape of a finally stub.
- `HandleOnException` (`on`). The stub is followed by a count between 1 and
  `MAX_ON_ENTRIES` and that many pairs of class cell and handler. A zero cell is
  `else` and is accepted only in the last pair. The table must be file-backed
  bytes of the stub's section, with every handler in code after the table, and
  with relocations on every address when the image has a relocation directory.
  A failure is `ExceptionTable`. The table becomes a `DataKind::ExceptionTable`
  range.

For every kind the stub comes after the opening, as the finally body does.
The closing and the `jmp` past the handler are not required right before the
stub, since real except, `on` and safecall frames have other code there, such
as a closing in dead code after the `jmp` or `pop eax; xor ebx, ebx` before it.

An `on` table is a data range of the resolution, under the rule of jump
tables. A kept instruction that intersects it loses unless the opening is
reachable only through it. Then the frame is rejected with `ExceptionTable` and
`StructuralConflict` in the next recognition. An `on` table that intersects a
jump table, or another `on` table with other bytes, rejects both structures. A
handler or table target inside an `on` table, or a handler target inside a jump
table, rejects its structure the same way.

Each frame adds one `EDGE_EXC_HANDLER` edge, flagged
`EDGE_FLAG_REGION_SUMMARY`, from the block that ends with the opening to each
handler body. The edge summarizes the protected region, whose bounds in
`ExceptionFrame` are approximate (`FRAME_REGION_APPROX`), as is the parent,
which comes from the nesting of the regions by address. A finally terminal
with a continuation gets one `EDGE_EXC_RETURN` edge to `CONT` and is not an
unresolved indirect branch. The exceptional continuation of a finally body,
re-raising through the RTL, gets no edge and is never taken as `CONT`. A
handler target outside the flow or inside a kept instruction becomes an
unresolved reference of the opening. Frames nested deeper than
`MAX_FRAME_DEPTH` are rejected with `ExceptionDepth`, which makes the flow
partial with the resource of the same name.

Calls to `RaiseExcept` and `RaiseAgain` do not return, so their fallthrough is
not explored and their block carries `BLOCK_NORETURN_CALL`. Calls to
`DoneExcept` and `TryFinallyExit` only mark their block. Block flags also mark
openings, handler and finally entries and finally terminals. `FlowMetrics`
counts opening sites (also with the option off) and recognized frames. Frame
recognition charges each opening, each `on` entry, each identified call,
each continuation candidate, each search and each pass over the tables in
advance. A sort starts only when the quotas cover the most comparisons that it
may make, and pays for the ones that it makes. The finish reserve grows with the
frames of the state, and holds the sort of their addresses and the passes over
them. The continuation is read once per finally body, so frames
that share a body do not multiply the jumps that lead into it.

One finally that follows another costs one more round when the first
continuation reaches the second opening, so a function with more sequential
frames than `MAX_RECOVERY_ROUNDS` ends with `RecoveryRounds`.

### States

`Complete` means complete within the enabled scope. A flow does not recover
exception handlers when `include_exceptions` is off, nor jump tables when
`include_jump_tables` is off, and can be complete without them.
An unresolved indirect call or
indirect branch does not make the intraprocedural flow incomplete.

`Complete` therefore does not mean that an address missing from the flow is not
code of the function. `Flow::exhaustive()` says whether recovery from the entry
left no successor pending under the hypotheses the CFG models. It requires both
structure families, a `Complete` status, no trap (`FlowMetrics::traps`, a kept
`int`, `int3`, `ud2`, `xbegin` or the like), no frame transition of a frame the
flow does not hold (`FlowMetrics::frame_orphans`), and no unresolved reference
other than an unresolved call or a direct jump to another function
(`TargetFunction`). An indirect or far branch, a far return, a target outside the span or the
code, a deferred or overlapping target and a rejected jump table or exception
frame leave a successor unknown.

The hypotheses are these:

- a call returns unless it calls `RaiseExcept` or `RaiseAgain`, so an unknown
  routine that does not return makes the flow larger, never smaller;
- a direct jump to a start with strong metadata leaves the function;
- the exceptional exit of a finally body, the propagation of an exception and
  the entry of a handler stub go through the RTL, which the CFG does not model;
- the entry is not inside the protected region of a frame opened before it.

The last one is checked through the frame transitions that the flow reaches. A
write through `fs` that is neither the link of a recognized frame nor a closing
write (`mov fs:[r1], r2` or `pop fs:[0]`) between the opening and the stub of
one, a `ret` before a `HandleFinally` stub that is not the terminal of a
recognized frame, and a call to `TryFinallyExit` outside every recognized
finally frame count as frame orphans. An entry whose paths never leave such a
region normally, because they all raise or exit through `TryFinallyExit`, shows
no transition and is not told apart. A frame opened by a called routine counts
as one the flow does not hold where the function unlinks it outside of the
recognized frames, so a Delphi constructor that unlinks the frame of
`ClassCreate` with `pop fs:[0]` is never exhaustive. Only the dataflow explains
that orphan (Local dataflow). A finally body with no
`ret` or `pop r; jmp r` right before its stub leaves the continuation unknown
(`FinallyContinuation`), which is not the unreached continuation of a body that
always raises. An exhaustive flow therefore says nothing about other functions.
It does not prove that an absent address is data, that no other function holds
it, that every function of the image was recovered, or that exceptional
execution is fully described.

The flow does not show the handler of every frame. It may be exhaustive without
one, and then what the dataflow says of the function may be false for an
execution that comes back from that handler. [Local dataflow](#local-dataflow)
lists these frames and says which functions the value queries refuse because of
one.

`FlowOptions::LOCATE` is the profile of the location queries, shared so they
reuse the same cached flows. It has the default limits and recovers exception
handlers and jump tables. A function with more sequential finally frames than
`MAX_RECOVERY_ROUNDS` is therefore partial in this profile and complete
without it. `FlowOptions::default()` keeps both families off.

`FlowOptions::EXTENDED` is the profile of the second pass of `case` ([Bounds
from every path](#bounds-from-every-path)). Construction settles the flow of
`LOCATE` first. When a table there lacks a bound, it goes on in the rounds that
are left, where the region of a jump, which is the code between it and the tests
on every path into it, may give the bound. The extended flow has every
instruction, table and frame of the first one, unchanged, and is exhaustive.
Otherwise the extension is refused, and the answer is the flow of `LOCATE`. The
regions of one flow do at most 524,288 units of work, and the search for one
jump at most 65,536 in a round. `FlowCache::get_extended` gives the flow with
what its regions proved (`RegionBound`), and `FlowCache::get` never gives an
extended flow. An extension that is refused after it found some bound shows its
flow to the caller before it goes, since a jump that it holds is not proven
exclusive to another start, and the next request builds it again. The cache
keeps the last 128 of the other refusals, with the limits that their regions came
to, and builds no extension for them. A
quota is no refusal. It leaves the flow partial with its resource, as in any
other profile.

`Partial` carries a reason, either a resource or a structural cause. Resources
keep the CFG's own quotas apart from the parent's. `SessionWork`, `FlowWork`,
`Redecode`, `TempMemory`, `RetainedMemory`, `LiveMemory` (total live),
`SingleFlow`, `Span`, `Instructions`, `Blocks`, `Edges`, `RecoveryRounds`,
`OverlapRepairs` and `ExceptionDepth` belong to the CFG, and
`ParentWork` and `ParentMemory` mean that the parent `Budget` refused a charge.
Structural causes are `InvalidInstruction`, `StructuralConflict` and
`UnresolvedTarget`. The first decoding stop wins, then structural causes in
address order. `Failed` is reserved for an invalid start, image mismatch or
internal inconsistency. `SessionMismatch` rejects a cache bound to a different
budget session. A quota never makes the construction of a flow fail, nor a request to
the cache. It gives a partial flow. When one charge exceeds several work quotas, the
reason follows the order `SessionWork`, `FlowWork`, `Redecode`, both in the
check before a charge and in the record after it.

### Location queries

`locate::Locator` groups the `PeView`, `ExportTable`, `ImportTable`,
`ClassIndex` and `CodeIndex` of one image and fails with `Malformed("image
identity mismatch")` if any of them comes from another image. It derives once,
under the session `Budget`, the list of exports that may name code.

- `place` classifies an address as outside the image, in the headers, in no
  section, in data, in code with or without file bytes, or as known data in
  the executable extent, with a few binary searches and no flow. Only
  file-backed code goes further, so an address in data, in the headers,
  without file bytes or proven to be data never builds a flow.
- Known data (`Place::KnownData`) needs metadata that delimits it. Every
  export at the address classified as data (resourcestrings, VMTs, RTTI) and
  a VMT start prove their own address, never the bytes after it, whose extent
  no metadata gives. An import slot proves its four bytes. Code evidence at
  the same address, an index start (call target, prologue, VMT slot or code
  export) or an export not classified as data, conflicts with the proof, and
  the address stays code for the flows to answer.
- `exports_around` gives the nearest exports before and after an address,
  leaving out exports classified as data (resourcestrings, VMTs, RTTI) and
  exports outside the executable extent.
- `symbols_at` visits the exports of any kind, the index start, the VMT, the
  import slot and the import thunk (`jmp dword [slot]` read at the address)
  that sit at an address. `call_target_name` prefers an export and falls back
  to an import thunk. Both reuse the existing indexes. Published methods are
  reported through the `PUBLISHED_METHOD` evidence of the start, without a
  reverse index of method names.
- `decoded_at`, `decoded_at_many`, `owner_of`, `owner_of_many` and `describe`
  read flows.

The candidates of a code address are at most four (`MAX_CANDIDATES`) index starts
at or before it, in its section and less than `FLOW_LIMIT` bytes before it.
Every candidate flow
is built with `FlowOptions::LOCATE`, and the block that covers the address is
re-decoded as a boundary query. Every candidate is always examined, so an answer
depends only on the address. It does not depend on the cache, on the order of a
batch or on the other addresses of a batch. A batch fetches each distinct
candidate flow once and walks each block once per flow for all its addresses,
so it only reduces work. A batch needs at most `MAX_BATCH_FLOWS` (1 024)
distinct candidate flows. In ascending address order, an address whose new
candidate flows would pass the ceiling is answered `Budget(BatchFlows)` before
any flow is built, and a later address that needs fewer new flows, or none,
still goes ahead.

A stray `e8`, `e9` or `eb` can name the middle of a function, so a start that
needs its caller is left out of those four. An address that none of their flows
holds, or is a stub in, is examined again with the four nearest starts that the
first examination left out, of any kind, when there are any. Both observations
then answer together, up to eight candidates, and only when one of the second
flows holds the address and no quota stopped or weakened them. The second
examination only adds an owner. The joined answer counts only when it gives
one, does not deny what was asked of a site (proven or probably inside another
instruction or table, flows that disagree on it, weak flows none of which starts
an instruction there, or inside a frame stub but not at its start) and passes
over no start that needs its caller and holds the address, which then has to be
the owner it names. A reference keeps its mark whatever its operand reads, so
only the last two apply to it. Otherwise the
first answer stands. A start that needs its caller therefore never disputes an
address that another candidate of the first examination holds, not even one of
a function that runs into it, and it is never a competitor of that owner. It
can still speak alone for bytes that no other start holds, data among them when
a branch in the raw bytes happens to name a prologue there. The second
examination builds at most four more flows for an address. A session, which
makes it after every batch, observes the first candidates again only for the
addresses that a left-out start holds.

The second examination comes after the first one of every address of the batch,
so it takes no quota from them. Its flows count under `MAX_BATCH_FLOWS` after
all the first ones, and an address beyond it keeps its first answer. This is the
batch query. The commands ask through the [analysis session](#analysis-session),
which says when a quota cut the second examination of an address.

The answers belong to the caller. Before any other work, their memory is
charged to the parent `Budget`, with the work of placing every address twice
(once to plan it and once to answer it from its place alone). When the parent
refuses either charge, the query or batch fails with
`CfgError::Exhausted(ParentMemory)` or `Exhausted(ParentWork)` and answers
nothing, and a single query, which is a batch of one, fails the same way. Past
that point a batch never fails for a quota. Its working memory is reserved as
temporary CFG memory in two parts, the order and slot of every requested
address (8 bytes each) and, once the batch is sorted, the planning of every
distinct address, so repeated addresses are planned once. Both sorts are
charged before they run, and one of more than 33 items out of order holds up to
the memory of half of them more while it runs. When a reservation or a sort
charge does not fit,
every code address is answered `Budget` and every other address `NotCode`, as
a single query with the same quota would answer, and the working memory is
released after every working buffer is dropped. The addresses examined again
reserve their planning a second time, and without room for it every address
keeps its first answer.

A flow answers for its instructions only as far as its status allows. A flow
that is `Complete` or partial by `UnresolvedTarget` is reliable. A flow stopped
by a quota of its own (`Instructions`, `Blocks`, `Edges`, `Span`, `FlowWork`,
`SingleFlow`, `RecoveryRounds`, `ExceptionDepth`) is reliable only when its
start has strong metadata (an exported function name or a published method). A
flow with an invalid instruction or a structural conflict, in its status or in
any unresolved reference, is not reliable alone, because the status keeps only
the first cause. Strong metadata at the start does not make the other boundaries
of such a flow reliable. A flow stopped by a quota shared with the rest of the
session (session or parent work, parent, temporary, retained or live memory, or
`Redecode`) depends on what ran before it, so it turns the answer into `Budget`,
as does a re-decode or a query charge that does not fit. Exhaustion is never
reported as another answer. A full cache evicts older entries when a finished
candidate flow does not fit the retained quota, so for a flow that completes or
is partial for a structural reason, the cache content does not change the
answer while the quota holds the administration already allocated and the
flow. Below that, or when leases or the eviction work leave no room, the answer
is `Budget(Cfg(RetainedMemory))`, never another one. A flow stopped by one of
its own quotas (blocks, instructions, edges, recovery rounds or `FlowWork`)
does not evict, so with a full cache it also becomes that answer.

The candidate flows recover exception handlers and jump tables, so handler
bodies, finally bodies, `on` handlers and case targets are covered like any
other instruction. An address in the table data that a flow recognized (an
address table, the index table of a two-level table or an `on` table) is
covered by that flow as data.

`decoded_at` answers `Start` or `Inside` from the nearest reliable covering
flow when no candidate disagrees, `Data` when that flow holds the address in
table data it recognized, `Conflict` with the first two disagreeing
observations (a start in one flow and an interior, another instruction or
table data in another, reliable or not), `Insufficient` when only unreliable
flows cover the address, `Budget` and `NotCode`. When no candidate covers the
address, the answer is `Absent` only if the candidates are every index start
of the section within the span that needs no caller, every candidate is
reliable and exhaustive and none of them leaves the address in code it knows of
but does not explore (the gap after a call that does not return, an unreached
finally continuation or the stub of a recognized frame, which only the RTL
enters).
Otherwise it is `NotRecovered`. `Absent` is an answer about the examined flows.
It does not prove that the address is data, that a function whose start is not
one of the candidates does not hold it, or that the address is dead, and
`owner_of` never names an owner from it. `Data` is data for that flow only,
not a proof like `Place::KnownData`. Every positive answer carries the
`FlowKey`, the start evidence, the status and the exhaustiveness of the flow
behind it. `owner_of` counts table data as covered and ranks reliable covering
flows by the strength of their start (exported function or published method,
then VMT slot or unclassified export, then call target, prologue or section
start, and last a start that only a call or a jump gives) before
distance, so a weak start never wins over a stronger one that
covers the address. When the strongest covering flow is not reliable, the
answer is `Insufficient` with its observation, even if a weaker reliable flow
covers the address. Within the winning strength, the nearest start wins when
all agree and the answer is `Ambiguous` otherwise. `NotRecovered` names the
nearest candidate start, which is not checked to reach the address.

Every positive answer also carries `Via::overlap_resolution`. `LocatorTables`
holds what `Locator::new` derives from the exports, and `Locator::from_tables`
groups the indexes of an image with tables already derived for it, without
work, so a session builds that part once.

### Claims

`claim::AddressClaim` is what a command may present about an address, and the
`claim` module is the only place that decides what the evidence of the
Locator allows. `Locator::claims_many`, `branch_claims_many` and
`operand_claims_many` answer it in batches, like `owner_of_many` and
`decoded_at_many`, from the same planned candidates. A claim has two
independent axes. The site axis (`SiteClaim` or `OperandClaim`, below) says
what lies at the address, `OwnerClaim` which start holds it and how strongly
that start is the function. A positive answer on one axis never waits for
the other, and not proving that an owner is exclusive never erases the
evidence that it reaches the address.

Only an exact flow gives positive evidence. It is `Complete`, with an
`Exact` overlap resolution, reliable for the Locator, and with every path it took
followed. A flow stopped by a quota of its own or by recovery rounds, a flow
of the greedy fallback, a failed flow, a flow with a structural conflict or an
invalid instruction, and a flow with a path left open (an unresolved jump
with an unknown target, a branch into another instruction or a rejected
overlap, an unsettled structure, `claim::opens`) are weak. A weak flow never
reaches an owner, confirms a site or drops one, but it counts against a claim.
Only a tail jump to another function, a far branch or return, a target outside
file-backed code or outside the image and an invalid instruction end a path,
and an unresolved call, which returns to the next instruction, leaves none
open.

What every examined candidate says about the address is gathered first and
decided together. A candidate holds the address in a block, in table data it
recognized, or in the stub of an exception frame it recognized. A stub is
structural evidence, not reach, since the flow pushes the stub start as a handler
address and does not decode the stub. The stub of a `finally` frame holds its
two jumps, and it ends where `jmp L` does, short or near. The owner of an
address in the stub is linked to the frame (`Link::FrameStub`, against
`Link::Flow` for an
address that a block or table of the flow holds). At the stub start, the
Locator decodes the first instruction under the re-decode quota, and the site
is confirmed (`SiteProof::FrameStub`, against `SiteProof::Flow`) only when
an exact flow recognized the frame and a direct near `jmp` or `call` decodes
there to the target that a branch scan read (`Analysis::branch_claims`).
That check compares the decoding with the target of the query, which read
the same bytes, so it proves that the instruction at the stub start is that
branch, not that a path reaches it. `Analysis::claims`, which has no target,
never confirms a stub start (`StubCheck::TargetUnchecked`). No other address
of a stub is confirmed by it. When the quota refuses that decoding, the owner keeps
its link to the frame, the site stays unverified (`StubCheck::Undecoded`) and
the claim keeps the refusal, while `owner_of` and `decoded_at` answer `Budget`.

Owner levels. `Exclusive` when the strongest start whose exact flow holds the
address has every examined competitor of at least its strength excluded, and
the window left no start out. `Reached` when the start holds the address with
exact evidence but exclusivity is unknown, with the first `Gap` (a competitor
not analyzed, an unsettled competitor, a competitor that is not exhaustive or
knows of code there that it does not explore, the window, a stronger start
that holds the address with a weak flow, or a jump table that may end before
it). `Conflict` when two candidates of the winning strength hold
the address, with how many of the two hold it with exact evidence, since a
broken flow that reaches the address is no less a sign of another owner.
`Probable` when only weak flows hold it, with the weakness, the candidates
examined and why the search stopped. `NotRecovered` when no candidate holds
it, with the nearest start, not checked to reach it. `NotAnalyzed` when a
quota stopped the work before any exact evidence, and `NotCode` outside
file-backed code.

Exclusivity is relative. The competitors are the starts of the `CodeIndex`
before the address in its section within `FlowOptions::LOCATE.max_span`
(256 KiB), the farthest a flow reaches. A start that needs its caller competes
only in the second examination. A function whose start is not in the
index is never excluded. The Locator examines only some of the
nearest starts, in one examination or two ([Location queries](#location-queries)),
so whenever the window left a start of the section out within the span,
exclusivity stays unknown, whatever the strength of that start, since its flow
could jump over the examined ones.
Only starts with evidence at
least as strong as the owner compete (`Strength`, whose weakest is `Caller`,
a start that only a call or a jump gives), and those that need their caller,
whatever their strength, since one that does not hold the address may still
fail to exclude it. A competitor is
excluded only when its flow does not hold the address and is settled,
reliable and exhaustive (`Flow::exhaustive`, the same requirement as
`DecodedAt::Absent`), or when its start decodes nothing. A flow that is
not exhaustive ([States](#states)) leaves a successor unmodeled, so it
excludes nothing (`Gap::NotExhaustive`), and neither does a flow that knows
of code at the address without exploring it (`Gap::Unexplored`). No
contiguity of functions is assumed. `OwnerClaim::exclusion_request` and
`SiteClaim::exclusion_request` describe what an on-demand proof would have to
examine when only unexamined or unsettled starts keep a claim unproven, and
`Exclusion::OnDemand` is reserved for that proof. No claim produces it.

The site axis depends on what a scan found. A branch, or any site where an
instruction must start, gets a `SiteClaim`. The operand of a reference to data
(the address of a literal inside `mov eax, imm32`, for one) lies inside the
instruction that reads it by construction, so `Analysis::operand_claims` gives
an `OperandClaim` instead. It is `Confirmed` with the start, length and field
(`OperandField::Immediate` or `Displacement`) of the instruction of an exact
flow whose field at the site encodes the target of the query, and no exact
flow reading the site otherwise. The field is the one whose offset and size
the decoder read (`Instruction::fields`), so a byte after the displacement
that is not an immediate operand (the 3DNow! suffix, the VEX `is4` register)
or a displacement shorter than four bytes never moves it. Otherwise it is
`Unverified` with an `OperandDoubt` (a reading that does not encode the
target, a conflict, only weak flows, a stub or no coverage), and an operand
site is never dropped.

Site levels. `Confirmed` when an exact flow starts an instruction there, or
the checked stub start, and no exact flow holds it inside an instruction or
table, with the candidate whose weak flow disagrees, if any. Dropping needs
more. `InsideInstruction` and `InsideData`, the only states that may drop a
scan candidate, need an exact flow that holds the site inside an instruction
or table, every other examined candidate of any strength either holding the
site the same way with an exact flow or excluded as for owners, every one
analyzed, no flow of any quality that starts an instruction
there, holds the site in a recognized stub or knows of code there that it
does not explore, and no start left out of the window. A jump table may
have entries past its end, and the flow takes the code that they reach for code
of the function ([Jump tables](#jump-tables)). So only an entry that carries a
relocation drops a site. The bytes of an index table and those of an address
table in an image without relocations never do. The code that entries past the
end reach is not told apart, so its instructions can still drop a site read
inside them. Every other site is
kept as `Unverified` with its `SiteDoubt`. The doubt is a site probably
inside, with the instruction or table that holds it (`within`) and the gap
that kept the omission unproven, a conflict between a
start reading (a flow or a stub start, of any quality) and an exact inside
reading or between two exact instructions, only weak flows, a stub that does
not confirm it (`StubCheck`), or no coverage. `NotAnalyzed` and `NotCode` as for owners.

A quota that refused the address or any of its candidates is kept in
`AddressClaim::refusal`, whatever the axes say, and the batches stop there.
Positive evidence that the address already had stays in the claim, with the
refusal as the gap that kept the rest unproven. A quota that only weakened the
flow of an examined candidate (`flow_work`, `single_flow_bytes`, or the greedy
fallback after the exact resolution ran out of work) is kept apart in
`AddressClaim::weakened`. That flow counts as any weak flow, and a command
whose answer must not change with the budget reads the mark. The structural
limits of a flow (instructions, blocks, edges, span, recovery rounds,
overlap repairs, exception depth) and the ones of its tables do not depend on the
budget and leave no mark there. `AddressClaim::limit` keeps the one that ended the
search for the bound of the jump at the address, or else the first one that cut short
the flow of a candidate or refused its extension. The limit of another reference of
the flow (`UnresolvedEdge::limit`) counts only when the flow does not hold the address
as a jump, or when the refused extension bounded that jump.

### Analysis session

`analysis::Analysis` holds what the commands of one image share, the
exports, imports, classes, code index, reference index, index of direct
branches, string literal catalog, Locator tables, CFG session and flow cache,
and builds each part the
first time a query needs it, at the same charge as building it by hand.
`Analysis::builds` counts the builds, so a test can show that a query built
nothing it does not use. The CFG session opens at the first flow query with
`CfgLimits::for_budget` of what the parent has left, unless the session was
created with explicit limits, and every flow query of the analysis shares its
cache. The session never hands out the raw Locator. Besides the claims, it
answers `place`, `exports_around`, `symbols_at` and `call_target_name`, which
state nothing about owners or instructions, and a test fails if
`commands.rs` reads the raw `Owner` or `DecodedAt` answers.

`claims`, `branch_claims`, `operand_claims` and `owner_claims` (the owner
axis alone, which keeps less memory per address) apply the batch policy of
whole-binary consumers. An empty query builds and charges nothing. Otherwise
the two sorts and the linear passes over the queries are charged before any
flow, with the memory that the query keeps, the claims in the order of the
input, the order, the distinct queries with their claims and one buffer of at
most `CLAIM_BATCH` answers that every batch reuses. Per query that is the size
of two claims, 4 bytes of order and the query itself (8 bytes for an address,
16 for a branch or operand site). On 64-bit targets that is 236 bytes for
`claims`, 244 for `branch_claims`, 212 for `operand_claims` and 108 for
`owner_claims`, and the buffer is fixed at 128 answers (14 KiB, or 12 KiB for
`operand_claims`). Queries out of order take up to 2 bytes more each, for their
sort. The
queries are deduplicated and sorted, then
asked in batches of `CLAIM_BATCH` (128) in ascending order. The first batch
with a query whose claim has a refusal, or that the parent refused as a
whole, is the last one asked, its answers are kept, and every later query is
`NotAnalyzed` with that quota, or `NotCode` outside file-backed code. When
the parent cannot pay for placing the addresses of a batch that is not asked,
they are `NotAnalyzed` by `ParentWork`, and the first refusal keeps the quota
that stopped the batches. The claims return in the order of the input, so
they depend on the set of queries, the budget and the batch size, never on
order or repetition. `Attribution` counts the claims of the distinct queries
on both axes by level, with exclusive and reached owners and confirmed sites
apart by link (`ByLink`, the CFG against only the stub of a frame), and keeps
the first refusal. `WorkSummary` joins it
with an `Enumeration`, which tells a complete scan for sites from one that a
quota stopped, after its last examined address or before its first one, so
the stderr summary of a command never reads an interrupted enumeration as
complete. It writes the owner line and, for a command that confirms or drops
scan candidates, the site line.

The second examination of the addresses that no candidate holds
([Location queries](#location-queries)) is made after every batch of the first
one, in batches of their own in ascending order, and it replaces only claims
without an owner, when it only adds one. A quota that keeps it from being made
whole for an address with starts left out is not silent. The owner claim of the
address becomes not analyzed, with the quota, and no longer says that nothing
covers it. That holds on both axes. A site that said only that no candidate
holds it becomes not analyzed too, so the two counts agree, and a site with any
other doubt keeps it. The same holds after a quota stopped the batches of the first
examination, after which there is no second one, and for a claim whose new text
cannot be paid. Searching the index for the starts left out of each address
without an owner, and listing those addresses, are charged to the parent first,
and a refusal gives its quota to every address without an owner.

`calls` and `case` first pay what writing their first answers charges, text and
names included, so that the second examination takes nothing from them. `calls`
pays it with the `owner not determined` line that a cut adds under each address
without an owner. When only the text of the first answers fits, there is no
second examination, that text is written without the line and the addresses
with starts left out count as not analyzed in the summary on stderr. The lines
of such an address claim nothing (`nearest prologue 0x..., not checked to reach
it`). The note on the lines marked `?` in `calls`, and the one on stderr in
`str`, ends with `and for some of them the work budget kept that from being
checked`, or the budget that ended, when a quota left one of those sites
unchecked. `str` pays its lines and a bound on every owner line before it asks any
claim. `vcall` has every answer of the first examination before it makes a second
one ([vcall](#vcall)).

`str`, `calls`, `case`, `vcall` and `fingerprint` run on the session. The other commands
need no flow and build what they use by themselves.

### Callers

`Analysis::branches` gives the direct branches of the executable sections to every start of
the code index, by target and then by address (`sites::BranchIndex`). It scans the image once,
at the first question, and keeps 12 bytes for each branch. A quota that stops the scan leaves
no part of a list, and the later questions get the same quota without another scan.

The index has more than `calls` lists, which stays as it is.

- `loop`, `loope`, `loopne` and `jecxz` (`E0..E3 rel8`).
- The branches with a 16-bit operand size (`66`), whose target is the low half of the address,
  so that only an image loaded below 64 KiB has any to a start.
- The branches past the declared size of an executable section, in the bytes that the file has
  for the rest of its last page. The loader maps them, and code added to a finished file often
  goes there. One whose bytes go on past those of the section is read as it is mapped, with the
  zeros that complete the page and the start of the next section.
- Every other `call rel32` to an address of an executable section, which may enter the middle of
  a function.

A branch is listed at its opcode, after any prefix, and `EntrySite::is` tells whether an
instruction that starts before it is that branch. The bytes alone do not say that an
instruction starts there, as in `calls`.

`Analysis::callers` lists the callers of a function, each one with the start of an exact flow
that has the branch, and says whether they are all of them (`callers` module). A branch that
two flows have gives two callers, since an owner claim would name only the strongest one. The
list is closed only when all of these hold.

- The address is a start of the code index.
- The image does not export it, by name or by ordinal, and its export table is not damaged.
- It is not the entry point nor a TLS callback, and the TLS directory can be read.
- The table of relocations is complete and changes no dword twice or in part, and no relocated
  dword has the address.
- No flow of another start holds the first instruction of the function, not even a weak one. A
  jump to a start of weak evidence, such as a prologue, is followed, so the flow of a jump to
  the function leaves the list open when its start is one of those examined for the function.
- Every branch of the index to the function either is an instruction of an exact flow, and in no
  other flow otherwise, or may be omitted under the rule of the claims. A branch with prefixes
  is the instruction that starts at the first of them.
- No start examined for the function or for one of the branches has a flow with an open path.
- When the function is the first of its section, the code at the end of the section before does not
  run into it.
- There is at least one caller.
- More than a call or a jump says that the function starts there (`called-only`). Without the end
  of another function, a name or a table, what comes before may run into it.
- Nothing enters a caller past its start and goes on to the branch, because a register would then
  have another value there than the one read from the start. An export or a published method there,
  the entry point or a TLS callback, a relocated dword with such an address, a `call` to it or a
  jump to it leaves the list open (`inside-named`, `inside-loader`, `inside-pointed`,
  `inside-called` and `inside-jumped`). An export counts with any name and with none. An address in
  the 64 bytes before a part of the caller counts as one of that part when the bytes from there on,
  read as code, get to the part past no `jmp`, no `ret` and no instruction of the caller, as from
  padding or from the middle of the instruction before it. Who goes farther back is looked for by
  the second search below. A named or relocated address there
  may be of data, as of a string, so it counts only when an exact flow has an instruction at it or
  has a `call` by the dword with the address. An export there with only an ordinal counts too, since
  no name tells that it is data. The dwords of a jump table that the flow of the caller recognizes
  do not count, nor do the two `push` that give an address of an exception frame to the RTL, nor
  does an address that is another caller by the same branch, nor the start of a block from which the
  edges of the flow do not lead to the branch. Any other dword with the address of such a table than
  the operand of its jump leaves the list open too when the table leads to the middle, since who has
  it, or who the caller gives it to, may jump by the table. A jump or a `call` counts when an exact
  flow has it as an instruction or when something that runs gets to it, which is looked for from it
  back. The bytes that run to it are read, then the branches, the jump tables and the exception
  frames that lead to one of them, and so on, with no limit of distance. It is certain when this
  gets to the entry of the loader, to a function that the image itself tells of, to a branch by
  which the function itself leaves its flow or to the start of an exact flow. Past a `call`, which
  may not return, only an exact flow will do, and a `call` to a routine whose flow is exact is
  looked for as the jump is. A flow is as good as an exact one there when all that it leaves out is
  where its jumps go out of it, as to before its start. The search takes at most the work of one
  flow, and the list is refused with `FlowWork` when that is not enough and nothing else opens it.
  The other bytes of a jump are what `indexed-owners` speaks of. A jump does not count when the flow
  of another caller by the same branch follows it, since the registers that it brings are read
  there. The function itself is held to this when it goes back to its own start. The bytes of a
  `call` to the middle do not count inside another instruction of an exact flow, which
  `indexed-owners` says that nothing decodes otherwise.
- No one that is certain to goes to one of the 64 bytes before the function and from there runs into
  it, as from its padding or from the middle of the instruction before it (`entered-before`). The
  second search below looks for who goes farther back, and `indexed-owners` speaks of any other.
- Neither the function nor a caller has a call through a register, or a place of its frame by EBP,
  that has the address of the function on every way by the code alone (`called-by-register`), as
  one that the code computes. An address past its start counts too, and so does one past the start
  of a caller from which the edges of the flow lead to the branch. A call through a place of the
  stack by ESP leaves the list open whatever is there, since that often rests on what a routine
  called before gives back. So does one of a function whose values are not stated for what it does
  with its stack ([Local dataflow](#local-dataflow)). A value that the code puts in memory and
  takes back, or calls through, before the next call is the same whatever the register of that
  place has, so it is followed to the register that had it. A value that is known only because a
  routine called before keeps the register is left to `known-addresses`, and so is a place that
  another write may have changed. The callers of a caller are only read when the class comes from
  there. Then their calls count for every list on the way (`Analysis::calls_near`), and for no list
  that the class does not come through. A session reads each function once for all the lists. For
  one list, the registers are read in functions with up to 4,096 instructions in all, in the order
  of their addresses. When one is left past that and no other opens the list, the list is refused
  by its quota of instructions, as when any other quota ends. The answer of `vcall` is then the one
  without the callers, and the run says so and ends with 2.

A second search asks what the first one left open (`Analysis::add_shown`), which is whether
something that runs gets to a branch that is not certain yet, and whether something that runs gets
to the bytes before a part and from there runs into it, however far back that is. The list is open
for both reasons as for the ones above, by `inside-jumped` or `entered-before`. In this search every
call returns, but the ones to a routine that by its name does not give the control back. So it finds
who comes after a `call` in a function whose flow is not exact, and it is a way that the files show
and not one that is certain to be taken. It goes back by the branches, by what falls into the next
instruction, by the exception frames, by a `jmp`, a `call` or a `push` with `ret` that has the
address or takes it from a relocated dword, and by the jump tables. A function that may read a table
is read forward from its start, and its table has the cells that its base and the bounds of its
index say, so `jmp [table - 8 + eax*4]` goes only to what it reads. What each path knows counts, so
code that paths with different numbers get to is read again for each one. From the fifth on, nothing
bounds an index there, and the code may go to any address that was pushed, which is also
read with nothing known. The list says the limit `BoundSearch` when more than 16 paths bring different
addresses to one place, and `TableEntries` when nothing bounds an index and the first 16 cells have
no address or the table has 65,536. Where some path does not say where a jump goes, or a limit cut
the reading, any cell of the row of the table counts. The search ends at the start of a function. It
does not go on from the instructions of the caller itself, whose flow says where they go, so it does
not find who comes after a `call` of the caller that by the flow does not give the control back.
Each question takes at most the work of one flow. When that is not enough, the list is refused with
the quota, as in the first search.

A closed list still supposes what the file does not say, and `CallerSet::every` asks who reads it to
accept that. `known-addresses` is that only the code of the executable sections runs, and that it
enters a function, at its start, past it or in the 64 bytes before it, only by a near direct branch
(`call`, `jmp`, one with a condition, `loop` or `jecxz`), a relocated address or an address that the
image gives to who loads it, as an export, the entry point or a TLS callback. Code in a section of
data or in the headers, a far branch, `xbegin` and an address that the code computes or that no
relocation shows, as one that `push` and `ret` go to, are not looked for, but for the calls by a
register or a place of the frame or of the stack of the function and of its callers. Nor is what
comes after a `call` of the function that by its flow does not give the control back, when it does.
It also has the conditions of what runs inside a function, below.

These ways into a function are not looked for either, and no answer says that it left one out. When
one of them is the only other way to some code, the list is given as closed and lacks it, so what
`vcall` affirms by that list can be wrong:

- a table whose base is more than 4,096 bytes before the cell that leads there. Only for a `jmp
  [table + register*4]` is it looked for further, when all the dwords from the base to the cell are
  addresses;
- a table of the function that another one reads from an address out of the table, as
  `jmp [table - 4 + eax*4]`;
- a table by a register that counts bytes, as `jmp [eax + table]`;
- a cell past the first dword that is no address, when nothing bounds the index or only a lowest
  number does. An index that the code compares as a signed number and that has no lowest one is taken
  as not below zero;
- an address that the function pushed before a call, for a `ret` after it.

What runs inside a function is supposed to go by these conditions:

- no handler goes on inside a function after a fault or an exception, except where the flow of the
  function shows, nor gives it back with anything changed in its registers, flags or frame;
- a call gives the control back once, and only to the instruction after it, and a routine that by
  its name does not give the control back does not;
- nothing else that runs at the same time changes the frame of a function;
- the code and the tables of the files do not change while the program runs, and an object keeps
  the table that it was created with.

`indexed-owners` is that no code outside of the examined flows, which code that the index does not
have never is, runs into the function or into one of its callers, whether it falls into them, jumps past their start or begins to decode inside an instruction. That instruction may be
one of the function itself, as a `call` whose four bytes of distance have the ones of a `loop`. For
each address the flows of the 4 nearest starts of the index before it are examined. The flow of a
start that only a call or a jump gives is not examined, so for an address that another flow holds it
is one of those too. So is a branch into a caller that does not count as certain above, as one that
comes only after a `call` in a function whose flow leaves another path open, or one in such a
function that nothing certain gets to, and so is the running of a flow that is not exact into what
comes after it.

The reasons are looked for in that order, from the cheapest, and the first one ends the search, with
the branches asked by lots of 128. So an open list has some callers, or none that were looked for. A
quota gives `Refused` and never a shorter list, closed or open, also when it only weakened a flow or
when another branch of the lot has a reason. So does a fixed limit of one flow that the search
reads, as the one of its blocks, which no budget changes (`Flow::first_limit`), but only when
nothing else opens the list. A `call` into the middle that the limit may hide opens it when the flow
already had a `jmp eax`, since that flow would leave the `call` open without the limit too. When its
bytes are inside an instruction of an exact flow, only the limited one may have it as code, and the
limit is told. When the limit came first, whether there is a `jmp eax` after it is not known, and
the limit is told. The span is a limit only for a jump that stays in the section, since a flow ends
there anyway. A way into a caller that a quota or a limit left open counts only when it goes on to
the branch. An answer is kept for the session, unless a quota shared by the session refused it.

`Analysis::received` says what a function receives in EAX, EDX or ECX, by the value of the
register before each branch of its closed list of callers. Each part names the caller and the
branch, and its value is in the terms of that caller.

- A caller that hands on what it received, unchanged, is asked the same of its own callers, also
  when that is one value of a set. Each function is asked once for each register, so callers
  that call one another end, and a cycle adds nothing by itself.
- A caller whose own list is open is named apart, with the register that it hands on and the
  reason. No part says what it received, so whoever reads the answer has to look at both lists.
- A value without a name ends the answer (`Unnamed`). That is any value, some known bits, what
  another register or a changed entry had, and what a flow that states no facts gives or that no
  known path reaches. A load and the result of a call count, by where they come from.
- `loop`, `loope` and `loopne` take one from ECX when they jump, so ECX has no name there.
- A function whose callers are all in a cycle that nothing enters receives `Nothing`.
- When the list of the function asked is open, the parts are what its known callers pass, and
  `Received::every` never gives them.
- The hypotheses are those of every value read, also of the callers that only handed the
  register on, and so is what the values suppose about the program (`Received::program`), as
  `constructor-frame` when a caller is a class constructor. `Received::every` asks who reads it
  to accept them and the two suppositions of a closed list. It does not ask for those of
  `Received::reach`, which say that some branch is reached only if a call returns. Without them
  a caller may not be one, so the answer may have more than the function receives and never less.

### case

`case FILE ADDR...` prints the value to target map of each `jmp dword
[reg*4 + table]`, in the format of the Python reference. One `Analysis` asks
the claims of the distinct addresses together, then reads them in ascending
order and fetches the flow of each owner once for all its addresses, so the
answers depend on the set of addresses and the budget, not on their order.

- An owner that holds the jump with an exact flow gives the table that its
  flow recognized (`Flow::jump_tables`, with `chain_rva` and `selector`).
  Only an `Exclusive` owner prints it without a qualifier. A `Reached` owner
  is not proven exclusive, so another start may reach the jump, possibly
  past the bound, and the map carries the line
  `evidence: reached from 0x..., not proven exclusive (...)` with the gap of
  the claim, which is either evidence against the owner (a stronger start
  holds it with a weak flow, a competitor is not exhaustive or knows of code
  there that it does not explore) or a start that was not examined (the
  search window, an unsettled competitor). The second question has [two more
  reasons](#bounds-from-every-path). A weak owner (partial, greedy, unreliable or
  with a path left open) gives its table under `evidence: flow is partial`.
- An exact flow does not follow the code after an interrupt (`int`, `into`), a
  trap (`int3`, `ud2`) or a transaction start (`xbegin`), nor the handler of an exception
  frame that it does not recognize, nor where a far `jmp` or return goes, nor
  another function that a `jmp` or a `jcc` goes to. The program may go on there and come
  back to the table jump with a value past the bound. The map then carries the
  line `evidence: the flow of 0x... does not follow ...`, with the first of
  these that the flow has (`Flow::unfollowed`). The flow stays exact for its
  owner, its fingerprint and the other commands, and a jump to another function
  does not prevent it from being exhaustive (`Flow::exhaustive`) either. A Delphi
  constructor that unlinks the frame of `ClassCreate` gives the line too. A far
  `call` returns, so it adds none. A map without the line may still have other
  ways in, which [Jump tables](#jump-tables) lists.
- A map of an exact flow has the line `no other value comes by the paths of the
  flow of 0x...; for the program this assumes ... (nothing else goes into
  0x...)`. The first part is proven. The names are the ones that [vcall](#vcall)
  has too, and [Callers](#callers) says what each one supposes. The addresses
  are the first and the last byte of the code between the tests and the jump,
  where who goes in may bring another value. It starts past the first byte of
  the `cmp`, the `test`, the `and` or the `mov` that bounds the value, since any
  value may get there, or at a jump by another table that bounds it. `known-addresses` is in every such map.
  `indexed-owners` is there when the image shows something that may go into that
  code and is not certain to. It may be the bytes of a branch in no exact flow,
  in the middle of another instruction, of the function itself or of another
  exact flow, or in a table of the function. Those in the middle of an
  instruction of that code itself do not count, since who runs them went into it
  before and was looked for there. It may also be
  something other than its jump with the address of a table of the function that
  leads there, or who goes to bytes before that code that may be data or may not
  run into it. It is also there when a part of that code, apart from the start
  of the function, comes right after something else than a `jmp` or a `ret` of
  an exact flow or the handler of an exception frame of the function, as code
  that no flow has. Up to 64 bytes of padding in between are looked through. A
  map under `evidence: flow is partial` or `evidence: unanchored` has no such
  line, since not even its first part is proven.
- Before that line is written, the image is searched for who goes into that code
  by no edge of the flow, which is a name, the loader, a relocated address or a
  near direct branch that is certain (`Analysis::ways_into`). Who goes to one of
  the 64 bytes before a part of that code counts when the bytes from there on
  run into it, and so does any code of the image that runs and gets there from farther
  back. [Callers](#callers) says which branches are certain, how far they are looked for
  and what the second search follows. When there is one, what the line
  assumes is false. A map bounded by every path is then refused, and the refusal
  says who goes in. A map bounded by a comparison or a mask stays, with that as
  a line of `evidence:` in place of this one. The jumps of the other starts of
  the map are no such way, since the map has their values.
- `--without NAME` leaves one of the two names out, or both with `all`. A map that
  needs it is refused or has a line of `evidence:`, as when the image shows who goes
  in.
- The search is the last work of the command, so it takes nothing from any answer. When
  the budget ends before it, or when a fixed limit cuts short a flow that the search
  reads, the map says so in a line of `evidence:`, one line on stderr counts these
  maps, and the exit status is 2. A budget of the whole command leaves the maps after it
  unsearched too, and a limit or the work of one flow only the maps that need that flow.
  A way in that is certain and was found before the budget ended still counts.
- A map under `evidence: flow is partial` is searched after those, and only for the bytes
  of a near branch that go to that code and that a quota or a limit left open, as a jump
  past a table that a limit refused. The code there may go into the jump without the test,
  so the line of `evidence:`, the count and the status are the same ones. A flow that a
  limit cut and that has no such bytes counts for nothing, and neither does a branch that
  is certain and that no limit touches, since that map proves nothing of who else gets to
  its jump. When a limit left open whether the branch runs, or another way to it, the limit
  is told also if the branch is certain by a way that the search found. A map that
  already names a limit of its own flow is not searched.
- A table that the flow refuses prints its reason and no target. `NoBound`
  uses the line of the Python reference. A weak flow proves no refusal
  either, so its refusal keeps the line `evidence: flow is partial`. Every
  refused table leaves its targets unfollowed, so the flow that holds it is
  weak at least by that open path, and the line names it. The code behind the
  refused table may hold a way into another jump, whose map then leaves out the
  values that come that way. That map has the line `evidence: flow is partial`,
  or `evidence: unanchored` when no flow reaches the jump any more. A selector
  changed after its bound (`FillChar` and `Move` in the RTL) is refused, where
  the Python reference prints a map that the jump does not follow.
- Every answer that cites the flow of a start that only a call or a jump gives,
  a map, a refusal for partial flow or a competitor that keeps an owner from
  being exclusive, carries the line
  `evidence: only a call or a jump says that a function starts at 0x...`.
  The sites that no function owns are answered again after all of them are read,
  paid and checked. A new answer takes the place of the first one only when its
  text is paid and its reading is checked (below), and only a map takes the
  place of a map read without a flow or of `not analyzed (work budget)`. A map
  that stays then says that the flow of that start gives no map there, with why
  when it refused the table, or that the flows of two starts both hold it,
  instead of `since no owner was found for it`. When a quota keeps a site with a
  start left out from any of this, a map stays and is counted as not checked,
  `no owner was found for this address` and a bound that the bytes do not show
  become `not analyzed (work budget)`, and a first answer that the bytes alone
  give (`no jump at`, `not a jump through a table`) stays. The kept map then says
  `since the budget ParentWork ended before the flow of a function could answer`,
  with the quota that ended. When not even the text of the first answers fits,
  the part that still prints says the same of every address without an owner. An
  address that such a start and another one reach, or that such a start holds
  inside an instruction, stays without an owner, and the answer does not say
  which starts hold it.
- Two owners of the same strength print `owners disagree (0x... or 0x...)`,
  since the claim does not resolve a conflict and the bytes before the jump
  cannot see the entry of either flow.
- Without a recovered flow, straight runs decoded from 1 to 0x40 bytes before the jump give the map only when the
  nearest run with a bound is not contradicted by another run that decodes the
  same comparison, alone or as the last bytes of a longer one, and its tables
  pass the checks of a recognized table. Only a longer `cmp` that ends where the
  found one ends contradicts it. When the real comparison is a `sub`, an `add` or
  a `test`, or when an instruction between it and the `ja` has a constant that
  ends like a `cmp`, the map read from the bytes may be wrong. A
  mask gives no map there, since a run does not show the entry of a function. The
  map is labelled `evidence: unanchored`, and the arithmetic keeps the
  qualifier of the Python reference.
- The arithmetic on the selector is read from the block of the comparison.
  When the comparison starts a block that a step on the selector falls into,
  it is unknown. When the steps are all `add reg, imm` on a 32-bit selector
  right after a load of the selector in the same block, the Pascal labels are
  printed with the slot in parentheses.
- The image states where a function starts only for an export of a function and
  a published method, and only an exact flow from one of them is taken as it
  reads. An export of the `Unknown` kind (see Code index) may point at data. When
  the flow that answers is partial or starts anywhere else (such an export, a
  VMT slot, a prologue or a call found in the bytes), its reading of the
  arithmetic is listed only when the decodings of the bytes before it reach it
  and none runs over it, with the qualifier `(read from the bytes, since the
  function start or flow is unverified)`. Otherwise the arithmetic is unknown
  and no label is derived, since the start may lie inside an instruction. The
  line then shows in parentheses what the flow reads, which the bytes do not
  confirm, as `(the flow reads add eax, -0x22)` or `(the flow reads none)`.
  The decodings begin at the 15 offsets that end 0x20 bytes before the reading,
  and the ones that meet invalid bytes count for nothing. The agreement is
  evidence that the reading is aligned and not proof, which data among those
  bytes would break. A mask of such a flow takes the qualifier without a check.
- The flow goes on after a `call`. When the routine called does not come back
  to the next instruction and data follows, what the flow reads past it is
  wrong, also in an exact flow from an export of a function.
- The check of a reading runs after every map of the query is read. It reads
  bytes and builds no flow, so it is charged to the process budget alone and no
  session quota stops it or counts it. It costs at most 46 decodes for each map
  and runs after the text of the maps is paid, so it takes nothing from their
  printing. When the process budget cannot pay it, the map is printed with its
  arithmetic unknown, `since the budget ParentWork ended before it was checked`
  (or `ParentMemory`), and without labels, and a mask whose start it cannot
  look up takes the qualifier. A line on stderr counts these maps and those that
  a quota kept from the second examination or from the [second
  question](#bounds-from-every-path), `N of M sites not checked`, apart from the
  one for the addresses that are not analyzed, and the exit status is 2.
- A target that the flow keeps outside its span is marked `(outside the flow
  span)`. A mask bound prints the mask and no default.

Each address gets one answer. An address outside
file-backed code, inside an instruction or table data of a flow, or stopped by
a quota has its own line. The budget never turns one answer into another. When
a quota stopped the work for an address, refused one of its candidates or
weakened the flow of one (`AddressClaim::weakened`), it is `not analyzed (work
budget)`, so a smaller budget only turns answers into that line, the
arithmetic of a map into unknown or its mask into a qualified one. It can also
leave the map read from the bytes where the second examination or the second
question gives the map of a flow, which the line of the maps not checked counts.
A quota leaves every later address `not analyzed (work budget)`. The exit status
is then 2, and one line on stderr counts those addresses. It is also 2, with a
line of its own, when a quota left the reading of a map unchecked and when a
limit cut short the flow of a site, another table of the flow of its map or the
block of its `cmp`, or refused its table, since a longer flow could accept a table
that this one refused or bring other ways into the jump, also when a map read from
the bytes answers the site. A malformed address is a usage error with exit 2, where the Python
reference ends with a traceback. A hexadecimal address is always read as an
address. A far `jmp` (which Capstone names `ljmp`) prints the `no jump at` line
of the Python reference unless an exact flow starts an instruction there, since
nothing else shows that its bytes are code.

The limits that no budget changes are told too, and the exit status is then 2. A
limit takes the place of an answer that says that nothing gives a map, as `no owner
was found for this address` or a bound that was not found. The line is `not analyzed
(limit NAME)`, and the other sites go on. A map stays, with the limit in its
`evidence:` line when it was read from the bytes or its flow is partial. The refusal
of a table that no bound would change stays as it is. The name is the one of the
limit that ended the search for the jump itself, or else of the first limit met:

- `BoundSearch` when the search for a bound went as far as it goes, which is 32
  instructions above the jump or one of the ceilings of [Bounds from every
  path](#bounds-from-every-path);
- `TableEntries` when the bound found is above 4,096 entries. The refusal `the bound
  exceeds 4096 entries` keeps its line;
- `RecoveryRounds` when the tables of a flow did not settle in 16 rounds;
- `OverlapRepairs` when the instructions of a flow that overlap did not settle in 16
  rounds and more rounds could keep other ones. When they repeat what the last round
  did, no number of rounds settles them, and that is no limit;
- `BlockInstructions` when the steps on the selector before the `cmp` go through the
  4,096 instructions of a block. The map says that the arithmetic is unknown;
- `OnEntries` when the `on` table of an exception frame has more than the entries that
  a flow reads, and its handlers may lead to the site;
- `Instructions`, `Blocks`, `Edges`, `Span` and `ExceptionDepth` when the flow of a
  start near the site stopped there. It is also `Span` when every known start before
  the site is farther than a flow goes.

The limit may be of the flow of another start than the one that holds the site,
since past the limit that flow could reach it. When the site has a map, that counts as
[who else goes into its code](#case) does. A jump beyond the span counts. One to
before the start of its flow or to another section does not, since no span takes a
flow there.

A flow may have a limit at one table, or at one jump beyond the span, and go on. A
jump that the flow holds without a bound does not take that limit, since more ways
into it give it none, and its line and the status stay. A jump that the flow does not
hold does take it, because the way that the limit hides may lead there with a bound.
The command does not tell whether it does.

These stay a doubt of the line and leave the status at 0. Only the nearest starts are
looked at, and a line of `evidence:` says so in a map, but `no owner was found` does
not. Without a flow, the bytes are read from at most 0x40 before the jump.

#### Bounds from every path

A jump whose table has no bound right above it is asked a second time, over all
the paths of the flow, as for the tests of a signed range in
`cmp eax, 3; jg X; test eax, eax; jl X; jmp [eax*4 + table]`. So is a jump that
only such a table leads to, when it has no map or only one read from the bytes.
There is a map when every path into the jump gives the selector a constant or
passes tests of it that end its values, and the values of all the paths make one
range without a gap. The width of a value is no test here, so a mask, a `movzx`
or a shift alone never ends a table, and a call between the tests and the jump
leaves no map. The map has the line `bound from every path into the jump in the
flow of 0x...`, its values are signed, and `other values` shows where the tests
send the rest.

When known starts reach such a jump with different values, the map has the
values of all of them, and the `evidence:` line has the range of each. What the
flow of one of them does not follow has a line of its own, even when all the
values are the same.

The jump keeps the first answer when the flow does not show every way into it.
That is a flow with an interrupt or a trap, an exception frame that it does not
recognize, a far `jmp` or return, an indirect `jmp` through no table, another table that
is still refused, two instructions over the same bytes, or a call that it takes
as one that never returns. So what refuses a table may be in another part of its
function. The flow that is given up is still a doubt for the jumps that it
holds, even the ones behind a table whose bound was lost, because that table is
in the bytes and only its size is not proven. The map that another start gives
to one of them then has an `evidence:` line with `not proven exclusive` and the
start of that flow. The doubt never takes away or changes a value.

A start that the first answer named and that the new map does not come from stays
in its `evidence:` line too, as `the weak flow of 0x... holds it`, or as `the flow
of 0x... holds it too` when that flow is exact. The first answer may be a map read
from the bytes that names a flow without a map. The line has room for one start.
It is this one and not the one of a flow that was given up, and of two that the
first answer named it is the one at the lower address.

The second question comes when the text of every other answer is paid, so it
takes no map from the command. A new map takes the place of an answer only when
its own text is paid and, if it has arithmetic, its reading is checked. A jump
that a quota keeps from it is `not analyzed (work budget)` and no longer has its
refusal, since a larger budget could give the map. `flows disagree on the
instruction here` stays, because one of those flows is exact and no bound changes
it.

The jumps with a map read from the bytes are asked after all the others. When the
flows that then hold the jump give no map either, that one stays and says that
they give none, unless its line names a flow already. When a quota keeps a jump
from the question, its map stays and is counted as not checked, and a line that
names no flow says that the budget ended before the flow of a function could
answer.

The two questions read two flows of a function, and only the second one has
these tables. In one run the line of a site may then call the flow of a start
partial or unsettled while the line of another site reads the flow of the same
start as exact. Each line is true of the flow that it was read from.

The line speaks of the flow of one function, and not of the program. What is
proven is that an execution that enters at the start cited and goes only by the
paths of that flow brings no other value. That a value goes to the target listed
for it depends on no path. That the program brings no other value is not proven,
and the line `for the program this assumes` names what that supposes. The ways into
the jump that a map only supposes not to exist, which [Jump tables](#jump-tables)
lists, are not in that flow, and may bring a value that the map leaves out. Here the chain is the
instructions between the tests and the jump. Only the code after a call that is
taken as one that does not return is no such way here, since a flow with that call
gives no map.

In 21 binaries and 17 public Delphi packages, nothing was found that goes into
the middle of the code of a table that this gives. Code that hides its control
flow may do it by an address that the program calculates, reads or gets, from
code that the flow does not hold or after a fault, and there the map needs a check
by hand. The first question refuses these jumps, so what it leaves as a refusal is
then an incomplete map.

An address that the flow shows does count. When it is one of the instructions
between the tests and the jump, or is inside one of them, there is no map. Nor is
there one when an exported function, a published method, a VMT slot or the entry
point of the image is one of those instructions.

The search has a ceiling for its instructions, its steps, the values and the tests
that it keeps, the entries and its work, for each jump and for all the ones of a
flow. A jump that one of them leaves without a map is `not analyzed (limit
BoundSearch)`, or `TableEntries` for the entries, and never has a map with less than
the paths bring. What the search does not tell apart, such as values with a gap, a
call on the way or a test that it does not read, is a refusal and not a limit.

A map may also have more values than the table, because the search stops at the
nearest tests that end the values. A tighter test farther from the jump, one made
in memory before the value was read, and a division that traps are not read.

### vcall

`vcall FILE ADDR... [--with FILE] [--without NAME] [--json]` says what the register of each
`call dword [reg + offset]` holds and lists the methods that the tables of the files have at
that offset (`vcall` module). The class of the object that the table was loaded from has the rules
of `ObjectReader` (Objects of a function). Without a class the table may be of any class or
interface of the files, so such a call has candidates and no target.

- Each answer has one level. `conditional` proves the class or the interface of the object, under
  the assumptions listed beside it, and lists the targets that the files have, which may be none.
  `proven` would do that without an assumption, and no answer has it, since what a flow says of a
  register always rests on `known-addresses` ([Callers](#callers)). The call goes to one of them for
  sure only when `open` is empty. `candidate` lists what the call may reach, and `incomplete` ran out
  of a quota before the answer. `unknown` has no table to look at, or only tables without the slot,
  which are those of a known class and of the ones below it in the files. The files may not have the
  table of the known class.
  It is also the level of an exact class whose slot does not hold the address of code.
- The level speaks of the class and `open` of the list. An object of a class or of one below it can
  be of a class of another module when the class is exported, so the line of its targets ends
  with `more may exist (exported)`. Giving that module can add rows and change `open`, and the
  level stays. A class whose table is not known from the files, as when its module was not given or
  when two different files are that module, lists the ones below it in the files, which may be none.
  A line of the text then says that what the class has at the slot is not known, with the module to
  give with `--with` when no file is it, and in the JSON `open` has `class-not-given` and the
  alternative has the module. A method of the class is still listed when a class below it inherits
  it.
- When a class that the object can be of has no such slot, or its slot cannot be told from
  what follows the table, the answer is a `candidate` that lacks `slot` or `table-end`. The text
  names the first class without the slot, before any below it, and `without_slot` in the JSON has
  how many there are. An interface that a class gives by a property has no table there, and is not
  one of them.
- `maybe` before the class says that something lacks to prove it, which `missing` names
  (`instance-method`, `not-a-helper`, `every-caller`, `variable-type`). When that is
  `instance-method`, the function can also be a class method, a static one or one of a record, and
  what it receives can be one register before. The candidates are those of that class only, and not
  every one that has the slot.
- `conflicts` has the contradictions of an answer, sets of names that cannot all hold by the code that
  was read, each with the address that shows it (`at`) and its `module`, which is null in the file of
  the call. The text gives them after `missing`. An answer with one is never `conditional`. Only what
  is so on every way that was read counts, by an exact flow, and what one way shows only takes the
  class away. No set has all the names of another one, `known-addresses` is in one only when it is
  what the code denies, and after four a step says how many others there are. A step tells each one in
  words. They do not depend on `--without`, but a call that has no function without `called-start` gets
  an error and no list. A quota that ends after one was found leaves it in the answer, which may be
  `incomplete`.
- An answer is in the first of these states that fits it:
  - a contradiction of one name, which the code alone denies. The function writes the table of
    another class in the object before the call, and the text says `missing object-type; contradicted
    declared-types at 0x00401234`;
  - a contradiction of more than one, that cannot all hold and of which the answer does not say which
    is false. The function does that by a register that another call is supposed to keep, and the text
    says `abi-assumed and declared-types cannot both hold at 0x00401234`;
  - an analysis that was cut, with `incomplete` and the name of the quota;
  - a statement, with `conditional`. What is not known is in `assumptions`, as in `assumes
    declared-types, known-addresses` for the class of what a method receives;
  - a possibility that is not stated, with `candidate` or `unknown`. `missing` says what lacks, as
    `object-type` for an object that a call gave back without a type.
- The class of an object is shown with where it comes from, a line for each place. That is the
  name or the RTTI of the function for what it receives, or the branches to it, a published field, a
  constructor, the call of `@ClassCreate` in a constructor, the cast of `as` or the reference of a
  class. After four places it says that there are others.
- A parameter that the name of the function says to be an interface, given by value or as `const`,
  gives the interface, under `declared-types`. The targets are what the classes of the files have in
  the tables of that interface and of the ones that descend from it. `open` always has
  `other-modules`, since any module can implement it. The JSON has `interface` as the `kind`. The
  type info that gives it has to have the unit and the name that the function names, and it is under
  `given-modules` when another file has it. When no file has one, or when they have several that no
  GUID ties, a line says so and the list has every class with the slot. An interface by `var` or
  `out`, in a field or given back by a call has no type, and neither has a value that can be of an
  interface or of something else.
- The files do not always say of what interface the entry of a class is, as for one without a GUID
  up to Delphi 2010 ([Slots of an interface](#slots-of-an-interface)). When some entry is known to
  be of the interface and has the slot, the list has only the known ones, and a line says how many
  classes have an unlisted entry that may be of it. One of those can be in the list by another
  entry. When none is known, the answer is a `candidate` that lacks `entry-type`, with the ones that
  may be. With neither, the list is empty and the level stays. A line then says that no class that
  the files show has an entry for the interface, that one gives it by a property or that the
  interfaces of some class cannot be read. The method can still be of the files, when a class of
  theirs has the interface from one above it, in a module that was not given. No table of an
  interface has a slot at a negative offset or at one that is not a multiple of 4, so the answer
  there is `unknown` and lacks `slot`.
- An object that a variable of another module holds has the class of the methods that the file of
  the call calls on it. That is never proven, so the answer is a `candidate` that lacks
  `variable-type`, and a line says how many calls there are, where the first one is and that the
  target may be missing from the list. When they are of more than one class, the list has every
  class with the slot, and a line names the first two classes and a call of each. A routine whose
  name does not tell a method from a routine of a unit with a dot in its name is named by the start
  of its name instead. The class of a variable of the file itself is not looked for. What a caller
  passes can come from a variable too, and then a line names the first one, with its calls, and
  another one says when there are others.
- What the class of the object rests on is part of the answer. With `--without` of any of it, the
  whole class goes away. The answer is then the one with every class, and `missing` has what was
  refused. When the class would come from the callers, from a variable or from a place of the frame
  that the dataflow lost, or the interface from the name of the function, `missing` has
  `object-type` or `class-value` instead, as if they had not been read.
- The class of a VMT is also known when every instruction that gives the register its value is a
  `mov` of the address of a VMT that the image relocates, or of any in an image whose headers say
  that it has no relocations and that has no table. A table of relocations with a repeated entry,
  two that overlap or one that is not of a whole dword proves no address of its image.
- A class that is known exactly gives one target, by a `mov`, by its reference or by its
  constructor, when its table is known from the files and the slot holds the address of code.
- When the slot that the call reads does not follow its image, in the table of the class, of one
  below it or of an interface, the class is known and the target is not, so the answer is a
  `candidate` and `missing` has `slot-relocation`. The same goes for the operand of a jump to an
  import that the slot leads to, and for the two addresses that lead from a class to the table of
  its interface. The slot is still listed as the file has it. An image without a table of
  relocations does not say which address moves. There only those of an exact class are refused,
  unless the headers say that the image has no relocations.
- The table of relocations is read as the file has it. An entry that changes the code, or another
  entry of the table itself, is not recognized. No linker writes one.
- A register that the call also hands over in EAX is taken for a class reference. Without a class,
  its list has only VMTs, and `open` says `interface-tables` because the value may be the table of
  an interface.
- When the flow of the function does not state what the registers hold, the answer is
  `unknown` and a step says why.
- Inside a class constructor every answer that says something of the register assumes
  `constructor-frame` ([Local dataflow](#local-dataflow)). When it is refused, or when the
  constructor does not have the call that links the frame and the `pop` that unlinks it in the
  form that the compilers give them, the answer is that of a flow that states nothing.
- The tables and the code are read as the files have them, so a program that writes over its own is
  not followed. The exception is a write that the function of the call makes at a known address
  inside the table of a class of its image, before or after the call. The answer is then a
  `candidate` without `slot`, and a step has the address of the write. One in a routine that the
  function calls, in the table of a class of another image or in the code is not seen.
- What a function that declares nothing received in EAX, EDX or ECX is of the classes that its
  callers pass (Callers), by the type of the register right before each branch. A caller that only
  hands on what it received undeclared, in a register or through its frame, is asked for its own
  callers. The class rests on all that was read there and on `known-addresses` and `indexed-owners`.
  It can be wrong, with no warning, when a caller gets there by one of the ways that are not looked
  for (Callers). A caller that passes something without a type leaves the call without a class,
  whatever the others pass, and so does a field read from an object that the caller itself received
  undeclared. When the list of callers is open, the classes that those found pass are candidates
  that lack `every-caller`, and without any found there is no class. An answer that lacks
  `every-caller` says that another caller may pass another class and that the target may then be
  missing from the list, in the line of the variable when it has one. The branches that it counts
  are the confirmed ones, and `calls` may show others with `?`.
- An object that the function keeps in its frame has the class of what was stored there, even after
  an address of the frame left the function, as when another local was passed by `var`. A place that
  such an address can reach has no class from it. The answer then assumes `private-locals`, and
  `upward-blocks`, `stack-below-locals` or `cleanup-bounds` when it needs them (Stack positions).
  A step says which load reads what each instruction stored, and whether some of it was in another
  place of the frame before. A store of zero has no step, nor has one in the frame of a caller. A
  register that a caller fills from its frame has its class in the same way, and so has an object
  whose field gives the one of the call.
- A call of a nested procedure, which gets the EBP of the function that contains it, may change
  every variable of that function, since what the procedure does to them is not read. So what was
  stored in a variable before such a call gives no class to the object that is read from it after
  the call, even when the procedure only reads. Neither does what is stored after the call, once
  another call comes before the load. The answer is then a `candidate` with every class that has the
  slot, and `missing` has `object-type`. An object that stays in a register through the call keeps
  its class.
- An object keeps the class that it was created with, unless what the function itself last writes in
  place of its table, on every way to the call, can be the table of no class that it may have
  ([Objects of a function](#objects-of-a-function)). The answer is then a `candidate` with every
  class that has the slot, and `conflicts` says where the write is when it is certain. It is a
  `candidate` too when only one path may leave there something that is not known to be such a table,
  or something in a field that its declared class does not admit, and then a step says which
  instruction does. What a routine that the function calls may write in what it receives counts too,
  but not what the ones that it calls itself may. Only a number that it leaves on every path, in what
  it receives in EAX, EDX or the stack, is certain.
- The class that a routine declares for what it receives is taken from the routine, and no caller is
  asked whether it passes another one. A test of the table before the call can take the class away
  (Objects of a function), but the classes that it excludes are still in the answer.
- `--without NAME` refuses an assumption by the name that the answers give it, and `all`
  refuses every one. What rests on it goes away and `missing` names it, so refusing only
  lowers an answer. Everything is read first with nothing refused, so a refusal hides no
  contradiction. The sites whose answer rests on a refused name are then read again without it, which
  takes more of the quota. These are the names, with the section that explains each one:
  - `given-modules`, that a module given with `--with` is the one that will be loaded ([Images and
    classes](#images-and-classes)). Of two that cannot be loaded together at least one is not used,
    standard error names both with the first symbol, and the exit status is 2;
  - `declared-types`, `published-field` and `plain-new-instance`, about the class of an object
    ([Types of values](#types-of-values) and [Objects of a function](#objects-of-a-function));
  - `constructor-frame`, about the flow of a class constructor, so without it `missing` has
    `exact-flow` ([Local dataflow](#local-dataflow));
  - `private-locals`, `upward-blocks`, `stack-below-locals` and `cleanup-bounds`, about what is kept
    in the frame ([Stack positions](#stack-positions));
  - `known-addresses` and `indexed-owners`, about what enters a function and what runs inside it
    ([Callers](#callers)). Every answer that has a value of a register rests on the first;
  - `called-start`, about the second examination, which is below;
  - the hypotheses of the values and of the reach, such as `abi-assumed` for `AbiAssumed` ([Local
    dataflow](#local-dataflow)).
- An answer is about every execution that goes through the call. What the register has is read from
  the start of the function that the answer names, which the text gives as `read from 0x...`, and
  supposes what every answer does ([Local dataflow](#local-dataflow)). When every path to the call
  has one before that may not return, the answer says so there (`returns`). When another function may have the call too, the text says `reached from
  0x..., not proven exclusive (...)`, as `case` does, and the level stays. When two functions are
  known to have it, the answer names none and is `unknown`.
- The function counts as the only one against the starts before the call that the claim
  examines (Claims).
- The text has one line for each address of each module, with the first three classes that
  have it. The JSON has every class, and the `module` of the class of each alternative. Its rows
  keep the five elements of the Python reference and add the VMT and an object of marks
  (`import`, `abstract`). Only a call with targets has rows in `targets`, and the others have
  theirs in `candidates`.
- The sites are traced by lots of 8 functions, and a list is read once for all the calls that
  need it, so an answer does not depend on the order or the repetition of the sites. The
  functions with fewer bytes for each site asked go first, by the distance between the starts
  around it, so a large function with few sites does not leave the others without an answer.
  The lists of a class are read before those of every class, so a quota that ends there takes the
  answers that say the least first.
- The callers of a function, the calls that use a variable and what was stored in a place that the
  dataflow lost can only narrow an answer, so they are read once every site of the run has its
  answer, in the same order. When a quota ends there, or
  before it, the answers that they could still narrow stay as they are, each one says that not all of
  it was read, and the exit status is 2. The sites read again for `--without
  indexed-owners` get nothing from the callers, those for `--without declared-types` nothing from the
  calls that use a variable, and those for `--without private-locals` nothing from the lost places.
- The interface that the name of a function gives is looked for after all of that, and after the
  second examination below too. Reading the types of the files can take most of a quota, and a quota
  that ends there also leaves the answers as they are, with the same line and the exit status 2.
  The sites read again for `--without declared-types` get no interface.
- The object of a class constructor is looked for last, after the interfaces, when the first reading
  of the constructor does not get to it. That is when the constructor keeps it in a place that the
  dataflow lost or passes it to a function that declares nothing, and when the object of the call
  can also be something else that none of the readings above knew. A quota that ends there does the
  same, so this takes nothing from any other answer. The sites read again for `--without
  declared-types` or `--without plain-new-instance` do without it.
- The ways to the call past the start of its function are looked for at the end of the run, once for
  each function that has an answer with targets. They are an export or a published method, the entry
  point or a TLS callback, a relocated dword with the address and the bytes of a `call`, a `jmp`, a
  branch with a condition, `loop` or `jecxz` to it. Only what goes on to the call by the edges of the
  flow counts. A `call` of the function to the instruction after it, by which code gets its own
  address, does not when the flow goes on there, since the dataflow keeps nothing of the stack past
  it. A second search follows back, however far, what may run into such a part or have such a branch,
  as for the callers ([Callers](#callers)). When it does not end in the work of one flow, the answer
  keeps its level and names the quota. One that is certain, as a branch in an exact flow, or that
  the second search finds leaves the answer a `candidate`
  that lacks `base-definition`, and a step says where it is. The answer names `indexed-owners` when
  something is not certain:
  - bytes that no exact flow has are right before a part of the function that goes on to the call.
    The padding between the two is looked through as for the callers ([Callers](#callers)), and a
    branch to it is a way to the call too. Nothing falls out of a `jmp` or a `ret` of an exact flow;
  - bytes read as a branch to it, and it is not certain that they are one, by the same rule as for
    the callers. They may be inside another instruction, one of the function too. A branch read
    inside of an instruction of the function that itself goes on to the call adds nothing, since who
    runs those bytes is already on a path to the call;
  - a name or a relocated address leads to the bytes right before such a part, which may be data and
    would run into the part as code;
  - a relocated dword that is not the operand of the jump of the function has the address of a table
    of the function that leads to the call;
  - the image has no relocations, or the exports or the entries of the loader were not all read;
  - a quota ended the search or came before it, or the search ran into a fixed limit of one flow.
    The answer keeps its level, `quota` names it and the exit status is 2.

  What the search reads of the flow of the function is kept from the time of its answer, if it fits in
  what the quota has left, and paid for then. The cache lets go of the flow before the end of a large
  run, and building it again costs more.

  `--without indexed-owners` does not leave the search out, and an answer that would name it is a
  `candidate`.
- An object that the caller keeps in a field of a record of its own stack, or in a variable there,
  and whose address it passes is not followed. The call then has every class with the slot, and
  `missing` says that the type of the object is not known.
- `quota` in the JSON names the quota that stopped part of the work of an answer. With the level
  `incomplete` there is no list. With any other, the answer holds as it is under what it assumes,
  and more work could narrow it, take a name from it or find that something enters the function past
  its start. It also names the limit of a single flow (blocks, edges, span, recovery rounds, overlap
  repairs, exception depth, entries of a jump table or of an `on` table, search for the bound of a
  table) that cut the flow of the function of a call, or left out a part of it, such as the cases of
  a jump, whose level is `unknown`, or a flow that leaves
  open who calls a function. A limit found after another reason is named only when the code, as a
  `jmp eax`, does not keep that flow from being exact as well.
- `quota` is `AddressSearch` when the search for where an address or a value comes from ended at a
  limit of its own, or a write of a routine called has more bytes than its list tells, and only that
  took the class of the object, in the function of the call or in one that passes the object to it
  ([Objects of a function](#objects-of-a-function)). The call keeps its level, which is a
  `candidate` that lacks `object-type`. A step says the limit too, with the instruction that may
  have written there. For an object of a caller the line of the evidence has it.
- A call that such a limit leaves `unknown`, or without a function when the cut flow could hold it,
  is counted on standard error with the limit, and the exit status is 2. The limit is the span when
  every known start before a call is farther than a flow goes. Fewer sites in a run do not change
  that. So is one whose answer could be narrower if a limit did not leave open who calls a function,
  or if `AddressSearch` did not take its class. A routine called whose flow a limit cut leaves the
  answer `incomplete` ([Local dataflow](#local-dataflow)). Neither the text nor the JSON says which
  calls without a function are in that count, and the line gives only the lowest address of all that
  it counts.
- After all of that, the second examination ([Location queries](#location-queries)) looks for the
  function of each
  site that has none, and what it finds goes through all of the above. It supposes `called-start`,
  that what reads as a call or a jump is one and that the address that it goes to starts a function
  though nothing else says so, and it takes nothing from the other answers. The bytes of that call
  may be inside an instruction of another function, and nobody looks. A site gets no function
  when such a start and any other one hold it, or when the flow of one of them puts it inside another
  instruction. A quota that keeps it from a site
  without a function, when such a start was left out before it, leaves that site `incomplete` and
  the exit status is 2, since code that covers it may exist. With `--without called-start` no
  answer uses the second examination, and a site without a function says when such a start was left
  out.
- The list of the callers of a function that only a call or a jump gives never closes, so what they
  pass gives at most a `candidate` that lacks `every-caller`. A branch that only such a start would
  hold still leaves the list of callers open, of any function.
- The first quota that stands for the rest of the session ends the questions. The sites left
  are `incomplete`, never with a shorter list, which the exit status shows. One quota serves all
  the sites of a run, so ask for those left again in more runs with fewer sites in each. In a
  large file 100 sites may not fit in one run.
- What is written costs one unit of work for each byte and, in the text, one more for each
  comparison that puts its rows in order. The price is that of the costlier format, so it is the
  same in both, and it is paid as many times as the site is asked. Measuring it before costs one
  more for each byte, once for each site and, in both formats, once for each list. The answers for
  every call of a large package do not fit in one
  run, so most of them are `incomplete`, and the sites have to be divided among more runs.
- The claims read the basic block of a call again for every 128 sites asked in it, so a block
  with more than a thousand of them may spend the quota of that reading before any site has an
  answer.
- A site that is not such a call gets an error of its own, also after a quota ended, which is
  an answer.

#### What only the Python command follows

The `vcall` of the Python command also looks for the class of an object in these places, and this
one does not:

- a field of a record whose address the caller passes, by what the caller stored in it;
- a field that the RTTI does not describe, by what the code of the files stores in it;
- what a function gives back, by the value that it leaves in EAX at each `ret`;
- an interface that `@IntfCopy`, `@IntfCast` or a function puts in a variable;
- a variable of the function after a call of a nested procedure, by what that procedure does to it.

The answer here is then a `candidate` with every class that has the slot, and `missing` has
`object-type`, or it is `unknown` when the flow states nothing. These places are left for later and
not dropped. The Python command shows the steps that give the class and not what they suppose, so
check in the code a class that only it gives.

### Fingerprints

`bpl-xref fingerprint FILE ADDR...` prints `v2:DIGEST  0xADDRESS[ NAME]` for
each function, from `fingerprint::Fingerprinter` over one `Analysis`. The
digest is the SHA-256 of the line `bpl-xref fingerprint v2` followed by one
line per instruction, joined by `\n`. The lines are the Capstone text of the
compatibility renderer with each hexadecimal value inside the image replaced
by the rules of the Python command, in this order. Inside the function it
becomes the distance from the start (`+0x1c`), then the export or import
name (`ord7` for an ordinal), then the `repr` of a string literal with an
`Assert` source path cut to the file name, and otherwise `address`. The domain line keeps a version 2 digest apart from
the Python digest (version 1); without it, the text of a function whose
instructions are the same in both walkers hashes to the Python digest, as
long as the renderer matches Capstone on them, which the corpus confirms and
the forms listed under the renderer do not. The
other output lines are those of the Python command, but for data, and an
unknown name exits with status 1 after the lines before it.

An address that only data names has no digest. That is one whose exports are
all classified as data (resourcestrings, VMTs, RTTI), with no prologue and where
the index of code has no start. The Python command hashes its bytes when they
decode, and this command prints instead

```text
0xADDRESS: no function starts at 0xADDRESS (exported as data)
```

Any other sign of a function keeps the answer of the bytes. The signs are a code
export at the same address, a published method, a virtual slot, a prologue at
the address, wherever it stands, and a direct call to an address that the scan
of the code index accepts as the start of a function. That call is one of the
scan of the raw bytes, so a `call` byte inside other bytes that happens to reach
a record at such an address keeps its digest.

The instructions are those of the `FlowOptions::LOCATE` flow, read block by
block with `visit_block`, plus the stub of each exception frame that the
flow recognized (the `jmp` to the RTL handler and the direct `jmp` after it),
in address order. Code after a call that does not return is not part of the
flow, so two functions that differ only there have the same digest, where
the Python walker, which decodes those bytes, separates them.

Only an exact flow gets a digest, under the rule of the claims
(`claim::flow_doubt`). It is complete, from the exact overlap resolution,
reliable and with every path followed, except the code after an interrupt, a trap or a far jump
or return. That code is not in the digest, so two functions that differ only there have the same
one. Any other flow prints
`0xADDRESS: partial: REASON` instead of a digest, and a refused shared quota
prints `partial: not analyzed (work budget RESOURCE)` as its reason, with
`ParentWork` and `ParentMemory` for the work and memory of the parent budget.
Any other limit of the parent prints `partial: not analyzed (limit NAME)`. A digest
therefore never depends on the budget, only whether there is one. A line on stderr counts the
functions without a digest because of a quota or a limit, `flow quota`, `greedy overlap
resolution` and `cache thrash` included, and names the first. The other reasons do not change
the status. All but one come from the code, as a jump whose target is not known. `open path
(OutsideSpan)` may come from the reach of the tool instead, when a path leaves the 256 KiB that a
flow covers from its start, which no quota extends.

With `--depth N`, a direct near call to a function in code without a name
becomes `function DIGEST`, the fingerprint of the callee at depth `N - 1`,
and a byte read through `byte ptr [e..]` outside the code becomes `bytes HEX`,
its first 64 bytes. A call back into the chain of callers is `function
recursion K`, `K` the position in the chain, 0 for the queried function. A
callee without a digest makes its callers partial, with
`partial: callee 0xADDRESS REASON` for the deepest such function on the first
failing path in address order, where Python writes `function ?` and still
hashes. A depth above the longest chain of distinct unnamed callees gives
the same fingerprints as any larger one, and a depth above `u32::MAX` reads
as `u32::MAX`. A negative depth is a usage error, where Python never reaches
depth 0 and so expands until a cycle, which a large `N` does too. The value of a
function depends on its depth and on the ancestors that it can reach again
within that depth, so the results are kept by `(f, d, chain ∩ R(f, d))`, with
the positions of those ancestors, and the answer does not depend on the order
of the queries. The evaluation uses an explicit stack. Its work grows with the
distinct functions and keys reached, not with the paths, and the parent pays
for the tables of the summaries, the reach sets and the memo by the bound of a
hash table (see [Reading policy](#reading-policy)), for the addresses that their
entries keep, and for each open frame, its stack entry and
the tokens of its callees. The search of the name of each queried address, the
read of its prologue and the check that it is data are charged by the number of
names, of sections and of starts before they run. The scan of the chain for a
recursion and the search of the ancestors in a reach set are charged by the
length of the chain before they run. The summary of a function reads the calls
that its flow keeps, so only the hashing pass decodes its blocks again,
once for each key. The name
at the end of a line is paid for before any of the line is written.

### Local dataflow

`dataflow::analyse` computes, for one flow already built, the value of each
register at the entry of every block, and `Solution::state_before` the
values before one instruction. `vcall` uses it. A value is a constant,
the entry value of a register plus a delta (for ESP, a frame address), an
incoming stack argument plus a delta, some value that one load or one call
gave (`Origin`, which says whether it may be a frame address), a set of two
to four of those atoms, known bits, any value that is not a frame address
(`Top`), a byte that may be of one (`Byte`), or any value (`TopF`). Partial
writes keep the other bits. At a loop head a set or known bits become `Top`,
which bounds the iterations, and a frame address joined with any other value
becomes `TopF`, so it never loses its origin through arithmetic on the value or
through use as a base or an index. A `Byte` keeps the origin too, since the
bytes may be put together again, and only the bit offset below takes it as the
small number that it is. It is what an `and` with a mask of up to eight bits
gives, as in a routine that reads the low byte of a place of the stack whose
other bytes are not known. The flags carry no such mark (the first condition of
`PrivateFrame`, below).

An instruction that gives the control to other code and goes on after it makes
every register and position `TopF` and the escape on, since the decoder does
not list what that code changes (`Instruction::hands_over`). These are the
privileged ones, `bound`, `getsec`, `enclu`, `vmfunc` and the ones of VIA
PadLock. The ones that the decoder gives as calls (`syscall`, `sysenter`,
`vmcall`, `vmmcall`, `vmgexit`, `tdcall`, `vmlaunch`, `vmresume` and `vmrun`,
the last three privileged) count as a call of an unknown target instead, so
what they leave lists `AbiAssumed`. A write to a segment register other than
CS has the same effect as the first ones, since no address says any longer
which memory it reaches. The flow does not treat it so.

What an instruction does also follows the manual where the decoder says less
or one processor does more. `fxsave`, `xsave`, `xsavec`, `xsaveopt`,
`fnstenv`, `stmxcsr`, `vstmxcsr`, `rdpkru` and `slwpcb` give state that
another instruction loaded, which may be a frame address or a part of one.
`rdsspd`, `tzcnt` and `lzcnt` may keep their destination, since a processor
without them runs the same bytes as no operation, `bsf` and `bsr`. So may
`sldt`, whose high half is undefined in a 32-bit register on the processors
before the Pentium Pro. A `bswap` of 16 bits, whose result is undefined, makes
the whole register unknown. `bndmov` to memory counts as no operation, as on
the current processors, which have no MPX. On one where MPX is on it writes 8
bytes that the engine does not see.

The state also follows the stack positions of the flow, the dwords at the
offsets from the entry ESP that its accesses name (at most 128), found by a
first fixed point without them and then solved with them, when there are any.
An access that finds the frame only under `EbpHandler` names none. A store
through a frame address replaces the position it covers or makes the positions
it may reach unknown. When the address rests on a hypothesis, such as an EBP
that a call keeps under `AbiBodyUnderAbi`, every other position takes that
hypothesis, since the write lands elsewhere if it is false. The pushes and the
return address of a call count too, through ESP. A `bts`, `btr` or `btc` on the
stack with its bit offset in a register may reach any of them, since the offset
is signed and moves the access above or below the address. Through a pointer
that is not a frame address it stays out of the stack, as any other store,
unless the offset may itself be made of a frame address. A `Byte` from an
address that the function received does not count as such, and one from any
other address does. A `clzero` may reach any position through any pointer,
since it clears the aligned line of 64 bytes that holds its address and not the
64 bytes from it on. A `push` of a segment register into 32 bits gives any
value, since the processor may leave the high half of the slot as it was. A
frame address stored where no position follows it, given to a callee or left in
arguments that the positions do not cover makes the frame escape. So does a
call to a routine that works in the frame of its caller, after which every
position is unknown. A callee receives the arguments it removes, and one that
removes none or an unknown amount, whose arguments the convention does not
bound, receives every position above ESP. The bound `[ESP, ESP+n)` of one that
removes `n > 0` bytes holds under the hypothesis that `n` is the real count,
which the body, a row of the table or a decorated name gives
(`stack_hypotheses` when not proven). A wrong `n` from an incomplete signature
leaves a frame address the callee reads above it untracked, so the escape stays
off and a later store through a pointer from memory keeps a position it could
change. That position lists `AbiAssumed` and the hypotheses of the count, which
the pointer carries. The results, the destroyed registers and the memory after
every call list both, also with `n` zero, since a callee that removes more
reads bytes that no position covers. After an escape a store through an unknown
pointer may reach any position, a load from memory and the result of a call may
give a frame address, and a load through such a value keeps only its site. A
load through `fs:` is such a value too, before any escape, since the block of
the thread holds the limits of the stack, the last exception record and its own
address. Only a load that stays in the four bytes at `fs:[2Ch]`, the pointer to
the thread variables, at an offset proven without a hypothesis, is as any other
load from memory. A store through `fs:` at a proven offset below 1000h stays in
that block and changes no position. Any other store through `fs:`, and every
access through `gs:`, whose segment is flat on a 64-bit Windows, may reach any
position. Before an escape a store through a pointer that is not a frame
address keeps the locals, and keeps the incoming arguments under `NoAlias`. A
function that calls itself with the address of an argument of that call, and
writes through it, has no value where one would list `NoAlias`, and the search
of `vcall` in the callers compares that address with the arguments that the
type rests on. It tells apart the addresses from 32 bytes below the first
argument to 92 above it. Positions left below ESP become unknown. Which ones
those are rests on the hypotheses of ESP, and the value of a position that
stays does not list them. If the real ESP is above it, only the system writes
there on its own, for an exception or an asynchronous call, since the next
`push` or `call` makes every position list the hypotheses of ESP. An exception
handler starts with every register and position `TopF` and the escape on. Only
EBP may be known there. The finally body, the except body, each `on` handler
and the safecall body receive the word that the function pushed as its EBP when
it opened the frame, under `EbpHandler`, when `CallEffects::handler_ebp` gives
the evidence of `EbpHandler` and the block of the edge holds that `push ebp`.
The hypothesis also covers that nothing changed the word on the stack, and that
the function reaches `TryFinallyExit` with the EBP that the frame saved, since
that routine runs the finally body with the EBP of its caller. A handler that
serves more than one frame joins what each of them saved.

`dataflow/records.rs` looks for the code that shows the contrary, over the
fixed point. A write of the function over the EBP of a record that is linked,
or `TryFinallyExit` with an EBP that is not known to be the one of the record, leaves
the handlers without EBP, and the function is solved again. A write over the
word of the handler makes the function `Degraded` with `HandlerReplaced`,
since a handler then runs without an edge. So does one over the link of a
record, because the exceptions get to the handler of the one outside it, which
may be of a caller, through the link. A write is seen when its address is
one of the frame, one that `dataflow/shown.rs` follows, or one that
`dataflow/places.rs` gives more than one place. `HandlerReplaced` gives the
hypotheses that the address rests on, and they take no write away. If they
hold, the record changes, and if they do not, the code denies something else
that the answer needs. A call writes what the
body of its callee leaves for certain (`dataflow/left.rs`), by an address of the
frame that it receives or by `fs:[0]`, over every record that is linked where
only some of the paths link one. A callee whose summary is cut may leave more than it says, so the flow
is `Incomplete` while a record is linked. These writes count too:

- all the bytes of a `rep movs` or `rep stos` with a known count, and what the block writes
  by the EDI that a string instruction leaves, with the direction flag clear;
- a write by an address that the function makes from the frame and that may have more than one
  place, over every record that is at one of them (`dataflow/places.rs`);
- a write by what `fs:[0]` gave where only some of the paths link a record, over every record
  that is linked;
- a write by an address that the function put in a variable before a call, as if the callee did
  not change the variable;
- a write of `fs:[0]` by the address of the block of the thread, which `fs:[18h]` gives, whether or
  not a record is linked.

A write by an address that comes ready, in an argument, from another object, or from a callee, keeps
the hypothesis of the record. The search and the two passes share a
ceiling of `1024 * instructions + 4096` units per flow, apart from the one of
the dataflow (`CfgResource::Dataflow`). A flow that gets to it is `Incomplete`. The
records are looked at in lots of 64, one lot at a time, so the memory of the
search, which counts toward the ceiling of the dataflow, is linear in the blocks.

`dataflow/places.rs` keeps for each register the lowest and the highest offset
of the address of the frame that it may have. Both paths of a branch, the two
sources of a `cmov` and each turn of a loop count, and an end that a loop still
moves after a few turns is open. An index adds the lowest and the highest of
its numbers. A constant, a `movzx`, a `movsx`, an `and`, a shift or a sum of
those bounds them, and a comparison does not, so an index that only a
comparison bounds may take the address anywhere. So may a sum that goes past 32
bits. A handler starts with ESP at any place below its own record, and so at
least the size of a record below the one outside it. When the RTL runs a
finally body, the end of the body goes back to the RTL, unless the body pushed
where it goes. A callee that removes an unknown number of bytes leaves ESP at
any place that is not above a record that is linked. A write of 8 or 16 bits of
a register leaves the address in it at any place. The words that a block pushes
from there on, up to four, come back as they went in, by a `pop`, by a load or
as an argument, while no call and no write by an address of the frame comes
between. An address that the function puts in a position or in a variable is
there at any time, and one that it puts anywhere else may be what any load of
another object gives. A record that is opened where ESP is not known has no
place. It counts for a write by ESP that goes above it, for one by an address
with an open end, and for one by any other address, of one place or more, that
may be below the last known ESP, where no local is. That is the highest ESP
that an operation loses, be it a callee that removes an unknown number of
bytes, an `and` or a `sub` of a register. Where paths with other ESPs meet,
such as after a loop of pushes, ESP is lost too but that ESP does not count,
since the locals may be below it. A callee without a known body that removes
two arguments or more opens room for a record that is not below that ESP, which
was taken with the arguments still there, so a write of one place over the
handler of that record does not count. Nor does it when the caller removes them
after the call. Two more writes over a handler are not seen. One is by a
register that a `popaw` changed, which keeps the address that it had. The other
is by a register that gets an address of the frame before a `jmp`, and another
one on only one of the paths after it. The pass runs only for a function that
reads `fs:[18h]`, and for one with a record where some write, some callee or
what the code does with ESP may take an address of the frame to a place that
the dataflow does not know.

`dataflow/shown.rs` follows the addresses of the frame that come back to the
function, from the first record of `fs:[0]`, from a variable at a known address
or from a callee whose body gives back the EAX that it received. The variable
has the address only while the write of it is the last one on every path, with
no call in between, but for the records above, and no write through a pointer
that is not known. What is added to the address counts when it is a number with
no hypothesis.

A value kept in a position across a call, or across a write through a pointer
that is not a frame address, lists `PrivateFrame`, printed `private-locals`.
So does a register that the body of a callee gives back from its own frame. It
has the two conditions below, about one value.

The first is about how an address is copied. The engine
follows a frame address through registers, memory and arithmetic. It does not
follow one copied in parts through a state smaller than the address, such as
the flags, the way that a branch went, or the status and control words of the
x87. A register that takes the bits of one only from such a state is no frame
address for it. With ECX a frame address and EAX zero, `add ecx, ecx` and
`adc eax, eax` repeated 32 times copy it to EAX, and `setc`, `lahf`, `pushfd`
or a `jc` around an `or eax, 1` can do the same. `fldenv` and `fnstsw ax`
copy up to 16 bits at a time. Only code that copies an address in parts does
this. Then, while the frame has not escaped, a write through that
register keeps the locals that it changes, a load through it is called no
frame address even where the local holds one, and storing the register or
giving it to a callee does not make the frame escape.

The second is about where a frame address can come from. Until the frame
escapes, what the function receives, in EBP, in another register or in an
argument, and what it loads from other memory than the block of the thread is
no frame address. That is false when a caller passes an address below its own
stack pointer, when an earlier call left the address of a local that was in
the same place, and when a limit of the stack or the address of the block of
the thread comes from a register or from memory. The engine then keeps a
local that a write changes.

A solution does not list what every one supposes, that a function is entered only at its start and
where its flow shows, and that every normal `ret` goes to the instruction after the call. The answers
of `vcall` name it `known-addresses` ([Callers](#callers)).

Each value lists the hypotheses it used, from the `CallEffects` of each call (the convention, a
proof by the body under the convention, or a measure of the RTL), `NoAlias`, `EbpHandler` and
`PrivateFrame`. The convention (`AbiAssumed`) also supposes that a callee leaves the stack
arguments it does not remove as they were. `Solution::hypotheses` unites the sets over every point.
A value made unknown keeps its hypotheses and takes those of the operands that made it so, so every
transfer is monotone with the hypotheses compared as sets. A call that may not return adds none; it
marks the points reached only if it returns, whose reach depends on `Returns`. A handler is reached
only after the instruction that opens its frame, so a call before it marks the handler too. The
result is `Exact` only for a flow that every claim may use (`claim::flow_doubt`), built with
exception frames and jump tables, without frame orphans, traps or a jump or return to another code
segment, and whose final states agree on the stack pointer and have no return that finds a known
address other than the one that the function received (`ReturnsElsewhere`), nor a call that gives
in a register other than EBP an address below ESP, where the routine called has the address of its
return and may write over it (the same cause). One that `dataflow/shown.rs` follows to there counts
when the body of the routine uses that register, and that does with its stack or its return address
nothing of the list below; a weak flow is `Degraded` with its cause, and a quota gives `Incomplete`
with no state. A refusal by `StackConflict` may rest on `EbpHandler`, as when a handler restores
ESP from its frame pointer, and does not list it. One orphan does not stop the analysis that the
value queries run, the `pop fs:[0]` of a class constructor that unlinks the frame of `ClassCreate`.
The call that links it at the start of the constructor and the `pop` at its end are found in the
form that the compilers give them (`abi/constructor.rs`), and the solution then supposes
`constructor-frame`, that both are of one frame (`Solution::program`,
`Supposition::ConstructorFrame`), so that every handler of the constructor is one that its code
shows. That makes the function as sure as one whose flow has no orphan. The call of `ClassCreate`
leaves ESP and every position unknown and turns the escape on, since the chain of frames has the
address of the frame. The work is charged to the session before it runs and is bounded per analysis
of a flow, both phases together, by `72 * instructions + 4096` units, and the entry states, the
positions and the sets by `96 * instructions + 4096` bytes, both reported as
`CfgResource::Dataflow`. Besides their current buffers the sets count the table that the last
growth of their index left behind, which also covers the buffer that the last growth of their list
left. The states and the sets are compared with the ceiling after each visit of a block, also one
that changes no successor, and after each change of an entry state. Each operation pays its weight,
and each search, walk, copy or shift of the positions pays before it runs a bound on its work that
the transfer computes in constant time, one unit per key or listed position, as does the copy of
the entry state of a block. The ranks of the offsets among the keys, a table of one byte per offset
that the keys span, turn the search of a key into one read. The flow builds them at once for a span
of at most 1024 offsets and, up to 4096, once the searches made without them cost what building
them costs, and their bytes count toward the memory ceiling. So does the list of the offsets that
the first phase finds, with the memory of its sort. `examples/dataflow_probe.rs FILE LABEL
[SAMPLE]` measures the steps, the work and the memory per instruction of every flow, counts per
exact flow the points with an unknown ESP, the accesses through a frame address that no position
follows, the values that rest on the convention and the losses of the abstraction at loop heads
(`dataflow::Census`), and checks the fixed point against other visit orders and less precise inputs
with `dataflow::audit`, whose work is charged to the session like the analysis but without the
ceilings of the flow. With the effects of `abi` it also counts the preservation of every call of an
exact flow and, for the registers that a row of the table measured kept, whether the body proves
them kept too, and how many targets with an applied row have no facts of their body, a quota among
the refusals (`EffectStats`). A solution of a degraded flow is a diagnostic, and it and its views
say so (`Solution::is_exact`, `StateView::is_fact`).

The dataflow follows an address of the frame while the function gets it from ESP by sums, and a
return address while it stays where the call put it. It states nothing of a function that does one
of the following, nor of one that calls a routine that does (`dataflow/strays.rs`):

- write something else over its return address and then return by what is not known to be the
  received one (`ReturnsElsewhere`). One that puts the received one back is followed, unless it
  calls something in between;
- put its return address out of its stack, where other code may take it (`ReturnKept`);
- calculate with an address of its frame by what is no sum, as `and`, `or`, `xor`, `neg`, `not`, a
  shift, a doubling or `imul`, take that address from another number or compare it by `cmp` or
  `test` (`FrameLost`). A shift and an `add` of a register to itself count for any value that may
  be such an address, as the one that a loop builds bit by bit. `inc` and `dec` are sums, the
  distance between two addresses is a number, and what an instruction does to ESP itself does not
  count, as in `and esp, -8`. An address that the calculation takes from memory is not seen;
- write through what it loaded from a variable where it puts an address of its frame (`FrameLost`).
  Only a variable told by its address in the instruction that loads it is seen;
- call a routine by a constant that it puts in a register (`CalledByRegister`), since no summary of
  that routine is used. Only `vcall` refuses the function for it, and what a function that does it
  passes to another one has no name. The other values are stated, since the list of the callers of
  the routine needs the ones before the call ([Callers](#callers)).

Whether an execution makes a wrong answer of it is not asked, so honest functions are refused too.
The known ones are a check of the stack that mixes a cookie with EBP, as `/GS` of the Microsoft
compiler does with `xor eax, ebp`, and a comparison of an address of the frame, as in a loop that
goes down page by page. A routine that a called one calls is not looked at, and neither is what one
does that makes no call through a register or through memory, writes in memory only by a `push` and
changes no register that a call keeps.

The flow does not show the handler of every frame. It may be exhaustive without one
([States](#states)), and then what the dataflow says of the function may be false for an
execution that comes back from that handler. The frames are these:

- a frame that is linked without a write through `fs`;
- one that is linked inside a recognized frame, where the write looks like its unlinking;
- one whose handler, or whose link to a frame outside it, is replaced after it is linked by a write
  that the search of `dataflow/records.rs` does not take to it. That is one by a pointer that comes
  ready from a caller, from a callee or from an object, by an address that the function gives to a
  routine and that the routine moves by a number that is not known, by one that is copied in parts
  or through a register that is not a general one, or by one that is pushed after a callee that
  removes an unknown number of bytes and read back by its position. It is also one over a record
  that is opened where ESP has another place on each path, since only the place of one path counts.
  The other writes refuse the function;
- one that a called routine opens, unless the function unlinks it outside of the recognized
  frames. In the code of the Microsoft compiler another called routine unlinks it.

The value queries refuse a function that calls a routine that returns with an exception frame that
it links, or one that the list above refuses, whatever the flow of the function says of it, since
the handler of that frame may come back into the function by a path that its flow does not have
(`DegradeCause::FrameLinkedByCall`). The Microsoft compiler links its frames so, and the RTL of
Delphi does at the start of a program and of a library. The routine is a local callee of a direct
call whose flow has frame orphans and that leaves on some way with more links than unlinks
(`abi/linked_frame.rs`). A write through `fs` may link, unless it stays away from the head of the
chain, the four bytes at 0, at a fixed address, or it puts back there a link that a frame saved. A
link is put back as a whole dword, by a `pop` or by a `mov` of a constant or of a register. That
register has what every way to the write has read from memory, or made a constant, and since then
it has not been computed nor used as the address of a write, for a saved link is no address to
write at. ESP and EBP are taken to hold addresses of the stack, and what is read at the head of the
chain while a frame of the routine may be linked is that frame. The address is 0 as it is written
or by a base register that holds zero, and with any other register it is not known. Each link put
back takes out the frame linked last. A constant takes one out too, and after one that is written
while a frame is linked, what is put back may link a frame again. A routine that links more than
three frames at a time, or whose flow does not know where a finally body goes on, is taken to
return linked. The call of `ClassCreate` that the frame of a constructor explains does not count. A
flow that a quota or a limit of its own cut does not show that the routine links nothing, so it
leaves the answer incomplete with that quota or limit. What no flow shows may link too. So a
routine whose flow has an interrupt, a trap or a far jump or return is taken to return linked, and
a direct call that does not go to code of the image, as one to its data, past its end or by a far
pointer, refuses the function that makes it. A routine whose `ret` finds a known address other than
the one of the call, as after `add dword [esp], 5`, goes to another place of the function, and is
taken to return linked too. That is seen only in a routine that makes no call, leaves only by `ret`
and has no instruction of unknown effects, as `in` or `enter`, and only when it writes a known
address over the one of the call, or adds a constant of a byte to that whole dword or takes one
from it. Even then it may go unseen, as after `pushad`, an `and esp` or a write through a copy of
ESP. After any other change the `ret` is taken to go back to the call, as after an `adc`, a write
of one byte of the address, a sum made in a loop, a write through an address that the routine
received or one that the dataflow does not know.

The body of a routine that calls one that may link proves nothing either, so who calls it
takes the default. One that calls a routine that returns to another place is read as any other.
For those callees, the flow is built only when a reading of the
instructions of the routine does not show that every way out of it has unlinked the frames
that it linked. The reading leaves the answer to the flow for a frame of the Delphi opening
whose handler is not that of a `finally`, a link without that opening inside another frame,
more than three frames linked at a time, what takes out the frame of an opening without the
push of its closing, a link put back after a constant, a finally body whose `ret` goes
where it did not see, an interrupt, a trap or a far jump or return, a jump through a table and
more than 1,024 readings of instructions.
It takes a frame for one of a `finally` when its handler stub jumps to
`@System@@HandleFinally` and back to code before it. The reading is made once for each
routine in a session and is charged to the parent budget, 32 units for each look for that
routine included, not to the quotas of the session.

The rule does not see the forms below, and in them an answer may be `Proven` and wrong:

- a link past a jump that the flow of the routine does not follow, as `jmp eax` or a jump by a
  table without a proven bound;
- a routine that is imported or called through a register;
- a link two calls below, or in a routine that the callee jumps to;
- an address of the stack that is read from memory, which is taken for a saved link, as
  after `push esp; pop eax`, `push esp; pop dword fs:[0]`, the head stored while a frame is
  linked and loaded again, or a frame that the caller builds and whose address it passes on
  the stack, unless the routine first writes the old link through the register that it then
  links;
- the same saved link put back twice;
- writes and reads of the chain through the TEB (`fs:[18h]`);
- a frame of a form that the flow holds, left linked at the return, as one that is built in
  the form of a `finally` and returns from inside it;
- a handler replaced after its frame is linked;
- a `ret` to another place in a routine, or after a change, where that is not seen;
- a frame that a routine links inside another of its own with a write of the form of that
  frame's unlinking, as `mov ecx, esp; mov fs:[eax], ecx`.

### Value queries

`Analysis::values` answers the value of a location before or after an
instruction of a function, or after a call (`values::ValueQuery`). The
location is a register, a part of one (`AL`, `AH`, `AX`), the dword at an
offset from the entry stack pointer (`Stack`) or the dword at an offset from
EBP (`Frame`). No command uses it. The answer is read only through
`ValueAnswer::assert`, which gives the value of a `Proven` answer that supposes
nothing about the program, `ValueAnswer::assert_under`, which gives it to who
accepts what it supposes, and `ValueAnswer::hint`, which gives any value with
its evidence and what both suppose. Only a `Proven` answer has
a value.

- `Proven` comes from an exact flow and an exact dataflow that reached the
  point. Its value is a constant, a number that lands at an address the
  image classifies (`Symbol`, an import slot, an export, code or data,
  without a name), an entry value, an incoming argument, an address of the
  frame in the coordinate of EBP where the frame is proven (`FrameAddr`), one
  of two to four of those or of the values a load or a call gave (`Set`), the
  value a load gave (`LoadOf`) or a call left in its result register
  (`CallResult`), known bits, or `Top` with what is known (not a frame
  address, the load or the call that gave a value that may be one). `LoadOf`
  and `CallResult` name where a value comes from, never that two values are
  equal. It carries the hypotheses of the value (none for the code alone,
  `RtlMeasured`, `AbiBodyUnderAbi` or `AbiAssumed` from the calls crossed,
  `NoAlias`, `EbpHandler`), those of EBP for a position of the frame, none
  for any value (`Top(Any)`), and, apart, the reach hypothesis `Returns` when
  the point is reached only if a call returns. For the calls crossed it
  names every kind of evidence the value rests on, never which calls they
  are, which the answer leaves out on purpose to keep its size.
  An answer about a class constructor supposes `constructor-frame` (Local
  dataflow), and no other supposes anything about the program.
- `Degraded` gives the cause of a weak flow, of a stack conflict, of a return to a known
  address that is not the one of the caller or of a routine that returns with a frame linked,
  without a value. A constructor is `Degraded` in a session
  that does not accept what it supposes (`Analysis::supposing`), and so is a point of one
  that the dataflow does not reach, since that is said without a value to suppose anything
  of.
- `Incomplete` gives the quota that stopped the flow, the effect of one of its
  calls, the analysis or the query, without a value.
- `NotAnalyzed` is a start where no flow begins, a point outside the
  instructions of the flow or inside one, `After` an instruction that does not
  go on to the next one alone (a branch, a return), `AfterCall` an instruction
  that is not a call, a point the dataflow does not reach, a location that is
  not a register or a part of one, or a position of the frame where the
  dataflow does not prove that EBP holds `Entry(ESP, c)` (`NoFrame`).

A stack position is what a load of a dword there gives, without hypotheses
of an address, so the value of the position when its offset is one of the
keys of the flow, any value otherwise. A position of the frame is the stack
position at `c` plus its offset where EBP is `Entry(ESP, c)` at the point,
and its answer also lists the hypotheses of EBP. An address of the frame is
shown as `FrameAddr` only where EBP rests on no hypothesis that the answer
does not already list, so the frame coordinate never weakens it, and as
`Entry` of ESP otherwise. A load or a call whose value may be an address of
the frame, or a call whose effect does not single out one result register,
gives `Top` with its site, and a set with such an atom gives `Top`.

Per function, the flow comes from the cache of the session, the targets of its
calls not prepared yet are prepared with the same cache and session (the flow
is asked again only when they did that), and one decoding of the flow serves
the program of the dataflow, the placement of the points and the reading of
the body of the function, whose registers kept the same program proves when
the body needs the dataflow and has no calls or handlers that it supposes less of. A body
is kept for its callers only with that proof, which is the one that it gets when
it is read for a caller, the search of the records and the second fixed point
included, so what a session was asked before changes no answer. Any other is
read when a caller asks for it. The exact solution stays with
its flow in the cache, so a later query of the function decodes only the
blocks of its points. A
quota that refused the effect of one of the calls of a function, before its
target or while reading its body, makes every answer of the function
`Incomplete`, since with more budget the call could have another effect. So a
`Proven` answer never changes with the budget. The answers of a function are
formed before the proof of the registers that its body keeps, which serves
only later callers, so for a function asked alone a larger limit on the work
never turns a `Proven` answer into `Incomplete`. A larger limit on the memory
may, in a range above the smallest limit that answers. In a query of several functions, one that a
small limit refuses leaves its work to the next ones, and a larger limit may
answer it and refuse them.

The queries are deduplicated, sorted by function and by the address of the
point, and asked in batches of `VALUE_BATCH` (128). The sorts and the linear
passes are charged before any flow, with the answers in the order of the
input, the order and the distinct queries with their answers. A function is
analysed once, with all its queries, in the batch where they begin, and the
buffers of its points and of the positions they read are charged as they
grow. The list of the positions costs a unit per query and per point, each
read of a position the search of the keys and of the positions its state
lists, and each answer, before it is formed, a unit, the classification of
each of its numbers by the image and the search of the result register of
each call it names, and a part of a register the known bits of a set.
A function that a quota
refused is refused again with that quota by every later query of the session,
without any work, so a repeated query repeats its refusals. A cumulative quota
([Call effects](#call-effects)) ends the batches of the query after the one that
it refused, so the answers of its last function in later batches are replaced.
The functions after it in that batch are still asked, and a refusal of one of
them is not kept, as for the later batches, since its quota stays spent and
the parent would pay for an entry per function. A later query is asked again,
and a spent quota refuses its functions only as their work reaches it. The
other quotas refuse the queries of their function alone. In the effects of the calls, a body
that one of them refused leaves the callers of that target alone `Incomplete`, and a
cumulative quota that stops the preparation leaves the calls not prepared yet without an
effect, and their functions `Incomplete`.
`Analysis::value_stats` and
`Analysis::effect_stats` count the work of each phase and the reuse of flows,
solutions and bodies.
`examples/values_probe.rs FILE LABEL integral|limits [SAMPLE]` asks the ESP
before every block and before and after every call of every indexed start.
With `BPL_XREF_EXTRA=1` it also asks, at each call, EAX after it and AL, the
frame position 8 and the stack position -4 before it, and with
`BPL_XREF_VCALLS=FILE` the base register of each call through `[reg+disp]`.

### Register definitions

`Analysis::definitions` answers which instruction left the value of a register at a point of a
function (`values::DefinitionQuery`), also where the value itself is unknown, such as one loaded
through an address that may be in the frame. The answer
(`dataflow::Definitions`) is one definition that reaches the point through every path, two to
four of them, or `Unknown`. A definition (`DefSite`) is an instruction and the register that it
wrote, the entry of the function or the entry of a handler, which are apart even where the
handler starts with an instruction that writes the same register.

- A copy of 32 bits (`mov`, `xchg`) moves the definition with the value. Any other write defines
  the whole register, one of 8 or 16 bits, `cmovcc` and one that gives back the same value
  included, except `and` and `or` of a register with itself, which only test it.
  An instruction that gives the control to other code defines every register.
- A call defines every register that its effect does not keep, EAX included, and a call to
  `TryFinallyExit` also EBX, ESI and EDI, which the finally body that it runs may write. The callee
  may not have written it, so the value may be the old one. That the routine gives a result is not
  in the answer. Who takes a type from it has to prove that from the signature or the body.
- A register that a call keeps also keeps its definition, and the answer lists the hypothesis of
  that evidence (`AbiAssumed`, `AbiBodyUnderAbi` or `RtlMeasured`, none for a proof of the body
  alone). `assert_under` gives the definitions only to who accepts every hypothesis listed and
  what the answer supposes about the program, `constructor-frame` in a class constructor and
  nothing elsewhere. The reach of the point (`Returns`) is listed apart. A proof by the code alone
  still supposes what an exact flow does (`Flow::exhaustive`), and every answer is about the
  executions that start at the entry of the function asked.
- With a single definition the register holds what the last execution of that instruction left in
  this activation of the function, inside a loop too, so two registers with the same single
  definition at one point hold the same value there. With a few, the value is what some execution of one of them left, not always the
  last, and two `Unknown` answers say nothing about each other. Definitions that come through
  different paths are never made one, even when they write the same value.
- The base of a call with the single definition `mov ecx, [ebx]` and an object with the same single
  definition in EBX before that load and in EAX at the call mean that the call gets the object
  whose table it reads. The module documentation of `dataflow/defs.rs` has the argument.

`Analysis::definitions_and_loads` answers also, for each definition of the answers that loads 32
bits through one register other than ESP and EBP (`mov ecx, [eax]`), what defines that register
right before the load. A call through a table has the object there. Each answer is the one that a
second query at the load would have, found in the same pass, without decoding the flow again.

`Analysis::traces` follows the definitions further. For each function it lends to a `TraceReader` a
list (`values::Trace`) with the registers asked and every definition that their answers can need.
`vcall` reads the registers of its calls from it.
Each definition has what its instruction did (`dataflow::Origin`), such as a load with the
definitions of its base, a constant or a call with those of EAX and EDX. The reader says by its
target which calls matter, so the arguments of the others are not followed and the engine knows no
name. The list also has the tables that the function writes in the objects that it reads
(`Trace::written`) and what some path may leave there or in a field (`Trace::reached`), which can
deny a type (Objects of a function). The reader is not asked about the
call that links the frame of a class constructor (Local dataflow),
whose result is the object of the constructor (`Origin::Created`) as long as nothing before it reads
the EAX that the constructor received or writes EAX or EDX, and only a zero in DL goes around it.
The list is closed, a definition in it once whatever the paths to it, and one that is not
followed says why. A load from a place of the frame that the dataflow lost ends the list there,
unless the reader accepts what the pass over the frame rests on (`TraceReader::past`). Then the list
goes on through the registers that were stored there (`Origin::Stored`). A session runs that pass at
most twice for one function, under one ceiling, and keeps what it found. The first time answers the
loads that the list came to and the second one all the others of the function. It starts again once,
under the same ceiling, when a reader accepts `cleanup-bounds` after one that did not and the
function has calls that clear.
A function without a proof has its refusal and no list. The buffers are kept from
one function to the next. Each block is read once more at most, and gone over once
more when it loads from the frame. That work is linear in the blocks read and in the list, and is
charged to the session and not to the ceiling of the pass. The pass over the frame has a ceiling
of its own (Stack positions).

The evidence is the one of a value query. A function whose flow is weak is `Degraded`, one that
a quota stopped is `Incomplete`, and a point that the dataflow does not reach is `NotAnalyzed`, or
`Degraded` in a class constructor. A list has the same evidence for each register asked.
The pass is apart from the dataflow and runs only for the functions of a query of definitions,
over the flow and the call effects of the kept solution. It gives nothing back to the states, to
the proof of a body or to the effect of a call. A function without a kept solution is analysed
first as a value query would, and one whose solution the cache does not hold is analysed again.
The functions are asked in sorted order, each once with all its queries, and a cumulative quota
of the session ends the query at the function that it refused.

The pass decodes the flow again, charged as a semantic re-decode, reads each block once and
iterates over blocks. Its work is charged to the session before it runs and is bounded per flow
by `72 * instructions + 4096` units of its own (`dataflow::definition_ceiling`), apart from the
ceiling of the dataflow. A flow that passes it is `Incomplete` with `CfgResource::Dataflow` for
its definitions alone, and its values stay as they are. The memory is a fixed number of bytes per
block, per instruction and per register asked, reserved as temporary memory. The loads read once
more the blocks that hold one of them, up to the last one. That work is linear, so it is charged to
the session and not to the ceiling, and a quota that stops it refuses the answers of the function
with it.
`Analysis::definition_stats` counts the functions, the refusals, the work and the visits.

### Stack positions

`dataflow::frame` is a pass of its own that says which operation last changed a stack position
before a load of four bytes reads it, also after the frame escaped, where the dataflow forgets the
position. The lists of `Analysis::traces` go on through it, for `vcall`. It gives no value, and
nothing that it finds goes back to the dataflow.

An answer has up to four definitions, or says that there are more. A definition is what the position
had when the function took its space, with what the push that took it wrote there, an argument, the
entry of a handler, a store of the four bytes with where they come from, or an operation that may
have changed some of them. It also has where the value was before it went through the stack,
followed from load to load.

An answer lists the hypotheses of the dataflow that it rests on and four suppositions of
`program::Supposition`, which the documentation there states in full.

- `private-locals`, that nothing reaches a position of the frame, nor gives back or leaves in the
  memory an address of it, except through an address that the function made and gave away in this
  activation. That is so of a callee, and of what the function receives in a register or an
  argument, EBP too, reads from the memory or from a position that it has not written, or takes from
  a limit of the stack. The other case is an old address that happens to fall in the same place. The
  same holds for the frame of a callee where it keeps the registers that it gives back, and is said
  of the callee as a whole, so what a register that it never writes has rests on it too. A position
  that a callee is seen to leave with another value has that value, and nothing is supposed of it.
- `upward-blocks`, that a block given away starts at its address, grows up and does not get to the
  saved EBP. Then an address that left does not reach the positions below it. The same is taken of a
  pointer that comes back to the function, from the memory or from a callee, and that the function
  moves. Where the code shows which address of the frame such a pointer is, a write through it
  reaches the position or not, and nothing is taken for granted. After the function adds a number
  that the code does not tell, or in a loop that moves it, a write through it reaches every position.
  That is so of what `dataflow/shown.rs` follows.
- `stack-below-locals`, that while ESP is unknown the stack is below every position that the
  function still reads. The `pop` and the `add esp` of the function count from the last place where
  ESP was known, with what a callee removes when its body says so, and a loop that only raises it
  gives everything back.
- `cleanup-bounds`, that each call in a `finally` of the function that goes on to its epilogue, to a
  routine of the RTL that clears strings, interfaces and the like, takes whole variables. Then a
  block given away does not get to a variable that is cleared above it, nor past the end of what is
  cleared around its address. The routines are known by their names and the sizes by the records of
  the types, so this is only for packages and other files with names.

The address of a record of the function, which it
reads back from `fs:[0]` for the link of the next record, is followed only by the RTL, and only
whole.

A function that writes a segment register has no answer. The work is charged to the session before
it runs and is bounded per flow by 4,096 units per instruction plus 65,536
(`dataflow::frame::local_ceiling`), apart from the other ceilings. All the questions of a query
about one flow share it. The memory is reserved as temporary memory and released when the pass ends.
A
quota that stops a part of the pass makes the answers that need it `Incomplete`, with the values and
the register definitions of the function as they are.

### Measurements

The probe builds real flows and reports budget and cache counters:

```sh
cargo run --release --example cfg_probe -- build FILE 200
cargo run --release --example cfg_probe -- alternate FILE 40 4
cargo run --release --example cfg_probe -- dump FILE 0 0xSTART,0xSTART
BPL_XREF_CFG_TABLES=1 cargo run --release --example cfg_probe -- tables FILE 1000000
BPL_XREF_CFG_TABLES=1 cargo run --release --example cfg_probe -- cover FILE 0 0xADDRESS
BPL_XREF_CFG_EXCEPTIONS=1 cargo run --release --example cfg_probe -- frames FILE 1000000
BPL_XREF_CFG_LOCATE=1 cargo run --release --example cfg_probe -- exhaustive FILE 1000000
```

`BPL_XREF_CFG_TABLES=1` enables `include_jump_tables`, `tables` prints one line
per table site, `BPL_XREF_CFG_EXCEPTIONS=1` enables `include_exceptions`,
`frames` prints one line per recognized frame and per rejected opening, and
`cover` builds the flow of the closest indexed start below each address.
`BPL_XREF_CFG_LOCATE=1` builds with `FlowOptions::LOCATE`, and `exhaustive`
prints whether each flow is exhaustive and every cause that keeps it from
being so. `BPL_XREF_CFG_ALL_STARTS=1` uses every indexed start instead of the
metadata starts, and `BPL_XREF_CFG_SESSION_WORK` raises the session quota for
whole-image sweeps.

The location probe prints the answers for a list of hexadecimal addresses, one
session per chunk, counts the work of batches against single queries, and
answers single queries in order in one session:

```sh
cargo run --release --example locate_probe -- query FILE ADDRESSES 200
cargo run --release --example locate_probe -- bench FILE ADDRESSES
cargo run --release --example locate_probe -- session FILE ADDRESSES
```

The cost of a location query is the construction of its candidate flows, not the
re-decoding, so one batch usually costs less than single queries that share a
cache. A candidate start that falls in data inside the code section can cost
millions of units by itself, so a consumer that locates many addresses must
split them over sessions, as for full sweeps. With every candidate flow
already in the cache, a single query costs 64 work units per re-decoded
instruction plus 66 to 160 units for the plan and the cache lookups. Its answer (144 bytes)
belongs to the consumer and is charged to the parent each time, while its
working memory (about 480 bytes) reuses the charge the session already paid. Each candidate flow also
costs one unit per unresolved reference for its reliability and, before
`Flow::exhaustive` runs, `Flow::exhaustive_work`, one binary search over its
calls per unresolved reference. An address outside the blocks of a flow costs a
binary search over its data ranges, one over its blocks and one unit per
exception frame, charged before they run.
