# bpl-xref migration contracts

Run from the repository root with the test dependencies installed.

```sh
python tests/bpl_xref_contracts.py
python tests/bpl_xref_contracts.py --candidate /path/to/bpl-xref --select strings
python tests/bpl_xref_contracts.py --candidate /path/to/bpl-xref --report /tmp/bpl-contracts.json
```

The default CI discovery runs the reference checks on generated fixtures. The original
`test_bpl_xref.py` remains the reference suite. `--candidate` adds an executable to compare.
Repeat `--select` for the commands to compare. A selected `calls`, `case` or `fingerprint`
that the candidate rejects with a usage error naming an unknown command is pending, its cases
run only on the reference and are counted and listed in the report as pending. Any other
failure of the candidate in those commands still fails the run. `--report` includes versions, fixture hashes,
arguments, and captured process observations. Keep reports from local corpora outside Git.

- Text contracts compare stdout and stderr separately after normalizing CRLF. This preserves
  names that rizin and Ghidra read, the sort order for string diffs, DFM text, and hashes.
- JSON contracts compare typed values. Key order and whitespace are presentation details.
  Array order, duplicate keys, scalar types, and the presence of fields affect the comparison.
- The candidate prints version 2 fingerprints. Its text cases compare with the reference run
  with the line `bpl-xref fingerprint v2` before the input of every SHA-256 and `v2:` before
  each digest, which is the version 2 definition over the same lines. A case lists the lines
  of the functions whose flow the candidate does not trust (`partial`), such as the case tables
  that a fixture with relocations leaves unrelocated.
- Usage and diagnostics compare the exit status, channel, and stable evidence. Exact help
  layout, platform-specific file errors, and Python traceback details are outside the contract.
- Independent assertions use fixture addresses and values for the nested case table,
  published method names, DFM collections and events, and the fingerprint of a fixture moved
  to another address, in version 1 for the reference and version 2 for the candidate, from the
  canonical lines written in the test. The test cases reproduce the patterns found during prior audits.
- The `str` cases compare the candidate with the reference without Capstone, which names the
  function by the nearest prologue. The report also records the reference with Capstone, whose
  attribution the candidate does not do yet.
- The reference-only decoder-blocked checks verify Python's documented fallback. The Rust
  executable will carry its decoder, so those invocations don't impose an optional Python
  dependency on the candidate.

The matrix covers CLI entry points. The fixture assertions and the existing test suite exercise
more cases than the comparisons alone. Check tables and field boundaries in the PE foundation
before it exposes a matching CLI.

The matrix uses the complete documented options. Argparse's abbreviation and positional
interleaving rules are outside the contract. Missing files must report a path and a
file-not-found diagnostic. Only the Python reference may include its legacy traceback.
The report replaces generated fixture paths in argv and in the captured output. It records
the installed distribution versions separately from the optional Capstone runtime version
and ABI. Use the versions in `requirements-test.txt` for a full run.
