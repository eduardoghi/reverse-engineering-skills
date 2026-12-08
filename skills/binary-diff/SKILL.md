---
name: binary-diff
description: Compare two builds of a native binary (PE, ELF or Mach-O executable or library) with ghidriff to find the functions that were added, removed or changed. Use when you need to know what changed between versions, whether a fix landed in a newer build, or where a patch touched the code.
---

# Binary diffing with ghidriff

[ghidriff](https://github.com/eduardoghi/ghidriff), a fork of
[clearbluejar/ghidriff](https://github.com/clearbluejar/ghidriff) with matching and report fixes,
imports both files into a Ghidra project, analyzes them, matches functions (by symbol name first, then
by bytes, instructions, graph structure, strings and BSim similarity) and writes a Markdown report plus
JSON with every match and a decompiled diff of each changed function.

A function marked as changed is a lead, not a conclusion. The diff comes from decompiled code, so
register allocation, stack layout and moved callees all show up as changes. Read the diff, and when
the question depends on one branch or one store, confirm it in the disassembly of both builds.

## Setup

Install the fork from its `main` branch, which is not on PyPI, together with the PyGhidra wheel that
ships with the Ghidra install, so the Python package matches the Ghidra version.

```sh
uv venv ~/.venvs/ghidriff
uv pip install --python ~/.venvs/ghidriff/bin/python \
    /opt/ghidra/Ghidra/Features/PyGhidra/pypkg/dist/pyghidra-*-py3-none-any.whl \
    git+https://github.com/eduardoghi/ghidriff
```

The PyPI release (1.0.0) crashes at the end of a run on Python 3.14 when a function failed to
decompile, misses changes in functions matched by name that kept their size, and can pair one
function with two others through implied matches.

## Look at the exports first

For a library with exported names, compare the names before running ghidriff. It takes seconds and
answers what was added or removed.

```sh
rz-bin -E app_1.0.bpl | awk '{print $NF}' | sort > old.exports
rz-bin -E app_1.1.bpl | awk '{print $NF}' | sort > new.exports
comm -13 old.exports new.exports | grep 'TClassName@'   # only in 1.1
comm -23 old.exports new.exports | grep 'TClassName@'   # only in 1.0
```

New methods on a class are often most of the story of a regression, for example a setter that gained
helper methods because its body grew. Disassemble the function that exists in both builds, as the
`delphi-bpl` skill describes, and read what the new methods are called from.

## Run

Give the two files different names, because ghidriff names the programs and the project after them.

```sh
GHIDRA_INSTALL_DIR=/opt/ghidra ~/.venvs/ghidriff/bin/ghidriff --no-symbols \
    -p diff/proj -o diff/out --log-path diff/ghidriff.log app_1.0.bin app_1.1.bin
```

- `--no-symbols` skips the symbol server lookup. Leave it out only for Windows binaries that have
  public PDBs.
- `--force-diff` is needed when the two files differ too much in symbols or architecture. Without it
  the run stops with a message such as `Symbol counts differ by N`. The option tells ghidriff to match
  anyway. Use it when the difference is expected, for example when a build dropped a whole module, and
  expect more functions in the added and deleted lists.
- A 14 MB 32-bit library with 56,000 functions took 17 to 19 minutes on 20 cores the first time
  (import and analysis of both files) and 3 to 7 minutes on a rerun with the same `-p`, which reuses
  the analyzed programs. The project used 420 MB. Keep it while you iterate and delete it afterwards.
- Ghidra refuses a project path with any element that starts with a dot, such as `~/.cache/...`, so
  keep `-p` out of hidden directories.
- ghidriff turns on Ghidra's Decompiler Parameter ID analyzer, and turns off
  `Shared Return Calls.Assume Contiguous Functions Only` when a binary already has more than 1000
  functions before analysis, which in practice means a PDB was loaded. Override either with
  `--program-options opts.json`, for example
  `{"program_options": {"Analyzers": {"Decompiler Parameter ID": false}}}`. Both builds need the same
  options, so don't mix a `.gzf` analyzed elsewhere with a fresh import.
- Run it in the background and watch the log for `| ghidriff |` lines and `Traceback`. Ghidra prints a
  lot of harmless warnings.
- Both files are analyzed in parallel. An `OverlappingFileLockException` from
  `WindowsResourceReferenceAnalyzer` only means that analyzer was skipped on one side and doesn't
  affect the function matching.
- `Failed to decompile ... Low-level Error` warnings usually come from data that the loader turned into
  functions, such as exported type info or vtables. They don't stop the run.

## Read the results

The Markdown report lists at most 200 functions per section (`--max-section-funcs`), so a large diff
gets cut. The JSON in `out/json/*.ghidriff.json` has everything. Start from the counts:

```sh
jq '.stats | {added_funcs_len, deleted_funcs_len, matched_funcs_with_code_changes_len, func_match_overall_percent}' \
    diff/out/json/*.ghidriff.json
```

List functions whose code changed, most changed first, with the address in the old build:

```sh
jq -r '.functions.modified[] | select(.diff_type | index("code"))
       | "\(.ratio)\t\(.old.address)\t\(.old.name)"' diff/out/json/*.ghidriff.json | sort -n
```

Then narrow down by name (a class, module or namespace) and read one function's decompiled diff:

```sh
jq -r '.functions.modified[] | select(.old.name | test("Order")) | .diff' diff/out/json/*.ghidriff.json
jq -r '.functions.added[].name, .functions.deleted[].name' diff/out/json/*.ghidriff.json
```

- `ratio` is the similarity of the decompiled code without the signature. Near 1.0 is a small change,
  near 0 a rewrite.
- `diff_type` lists what changed. `address` alone means the function only moved. `called` means its
  callees changed, which can be the whole difference, so check the diff before assuming the body
  changed.
- Functions with the same size and reference count are compared instruction by instruction, with
  addresses masked, so a changed constant or field offset shows up even when nothing else moved. A
  pair sent to the diff that way is dropped when only its address changed.
- A function can appear more than once in `modified` when two correlators matched it.
- Functions in `added` and `deleted` had no match. A renamed or split function shows up as one deleted
  and one or more added, so search the new build for its strings before concluding it was removed.
- `strings` in the JSON lists added and removed string labels. It catches a changed text only in some
  cases, see below.

## What the report leaves out

The `strings` section doesn't compare the contents of the files. It lists the string labels Ghidra
created (`s_...`) that at least one reference points at, so a changed text shows up only when Ghidra
defined it as a string and disassembled code uses it. In a Delphi package with five changes of one
character each, all of the same length, the report caught one:

| Change | In the report |
| --- | --- |
| ASCII literal used by ordinary code | yes, as a deleted and an added string |
| Literal with accented characters used by ordinary code | no, Ghidra left it as `DAT_` |
| Literal used only in an except block | no, the handler isn't disassembled |
| resourcestring (string table entry) | no, it is defined in `.rsrc` with no label or reference |
| Form property (DFM) | no, forms are binary resources |

No function was marked as changed either, because the code still pointed at the same addresses. This
was checked with the fork above and Ghidra 12.1.4. For Delphi binaries, compare the texts and the
forms on their own:

```sh
bpl-xref strings app_1.0.bpl > old.txt
bpl-xref strings app_1.1.bpl > new.txt
diff old.txt new.txt
bpl-xref dfm --all --no-geometry app_1.0.bpl > old.dfm
bpl-xref dfm --all --no-geometry app_1.1.bpl > new.dfm
diff old.dfm new.dfm
```

`strings` lists every literal the code points at and every string table entry, sorted by text and
without addresses or string IDs, which move between builds, so the diff shows only texts that were
added or removed. Literals without a header, passed as `PChar` or `PWideChar`, come from the
relocation table, so an EXE without one shows only the literals with a header. `--no-geometry` drops `Left`, `Top`, `Width`, `Height` and similar properties,
which change whenever a form is opened in the designer.

## Delphi executables

For a single Delphi function, `bpl-xref fingerprint` on both builds says whether it changed without
a Ghidra run.

An executable without exports or symbols gives ghidriff no names to match on, and Ghidra's analysis
misses the event handlers that are only reached through a class's published method table, along
with the code they call. Name those handlers in the project between two ghidriff runs:

```sh
ghidriff ... -p diff/proj app_1.0.exe app_1.1.exe       # creates and analyzes the project
bpl-xref vmt --names app_1.0.exe > old.names
bpl-xref vmt --names app_1.1.exe > new.names
/opt/ghidra/support/analyzeHeadless diff/proj/ghidriff-app_1.0.exe-app_1.1.exe \
    ghidriff-app_1.0.exe-app_1.1.exe -process 'app_1.0.exe*' \
    -scriptPath <this repo>/ghidra_scripts -preScript ApplyNames.java "$PWD/old.names"
# the same for app_1.1.exe with new.names, then ghidriff again with the same -p
```

- `ApplyNames.java` names the functions it finds and creates the ones Ghidra doesn't have. As a
  pre-script, without `-noanalysis`, the analysis that follows also picks up the calls inside the
  new functions. With `-noanalysis` the names fix the pairing but that code stays out of the diff.
- ghidriff stores each program with a hash after its name, hence the wildcard in `-process`. The
  second ghidriff run reuses the analyzed programs and takes seconds.
- Run `analyzeHeadless` from a directory without a copy of `ApplyNames.java`. A file with the script's
  name in the current directory is taken first and then refused, because it isn't in a script
  directory.

On two builds of a Delphi 7 executable, the first run matched 1,396 functions and reported 4
changed ones, all of them similar event handlers paired with the wrong counterpart, while the real
changes were in handlers Ghidra hadn't made functions of. After naming 215 published methods, 2,538
functions matched and the report showed the 2 handlers that really changed and the imports that
moved to another package.

Delphi packages have their own notes in the `delphi-bpl` skill.

## Go executables

A Go executable keeps the name of every function in its function table, even without symbols, and
Ghidra's Go analyzer reads it for Go 1.18 to 1.26. For other versions, or when the analysis leaves
the functions unnamed, apply the names before ghidriff pairs them, as for Delphi above, with
`go-inspect names --base ghidra app_1.0.exe > old.names` in place of `bpl-xref vmt --names`.
`go-inspect info` on both builds shows the dependencies and the Go version that changed, which explain
much of a diff in the standard library and module code. The `golang-reverse` skill has the details.
