# bpl-xref migration contracts

Run from the repository root with the test dependencies installed.

```sh
python tests/bpl_xref_contracts.py
python tests/bpl_xref_contracts.py --candidate /path/to/bpl-xref --select strings
python tests/bpl_xref_contracts.py --candidate /path/to/bpl-xref --report /tmp/bpl-contracts.json
```

The default CI discovery runs the reference checks on generated fixtures. The original
`test_bpl_xref.py` remains the reference suite. `--candidate` adds an executable to compare.
Repeat `--select` for the commands to compare. A selected `calls`, `case`, `fingerprint` or
`vcall` that the candidate rejects with a usage error naming an unknown command is pending, its cases
run only on the reference and are counted and listed in the report as pending. Any other
failure of the candidate in those commands still fails the run. `--report` includes versions, fixture hashes,
arguments, and captured process observations. Keep reports from local corpora outside Git.

- Text contracts compare stdout and stderr separately after normalizing CRLF. This preserves
  names that rizin and Ghidra read, the sort order for string diffs, DFM text, and hashes.
- A case may give the exit status and the stderr of the candidate (`candidate_status` and
  `candidate_stderr`) where its answer lacks something. The candidate then ends with 2 and says
  what is missing, and the reference ends with 0 and says nothing. The rest of the output is
  compared as in any other case. A jump that a limit leaves without a map is `not analyzed
  (limit NAME)` for the candidate, where the reference says that it found no bound. No case has one.
- JSON contracts compare typed values. Key order and whitespace are presentation details.
  Array order, duplicate keys, scalar types, and the presence of fields affect the comparison.
- The candidate prints version 2 fingerprints. Its text cases compare with the reference run
  with the line `bpl-xref fingerprint v2` before the input of every SHA-256 and `v2:` before
  each digest, which is the version 2 definition over the same lines. A case may list the
  lines of the functions whose flow the candidate does not trust (`partial`). No case needs
  one now, since the case tables of the fixtures are relocated.
- Usage and diagnostics compare the exit status, channel, and stable evidence. Exact help
  layout, platform-specific file errors, and Python traceback details are outside the contract.
- Independent assertions use fixture addresses and values for the nested case table,
  published method names, DFM collections and events, and the fingerprint of a fixture moved
  to another address, in version 1 for the reference and version 2 for the candidate, from the
  canonical lines written in the test. The test cases reproduce the patterns found during prior audits.
- The `str` cases compare the candidate with the reference with Capstone. Three differences
  are caveats, rewritten to the reference form before the comparison and listed per case in
  the report under `caveats`. Each case lists the exact lines that the first two caveats
  rewrite, so a line marked or demoted outside that list, or one of the list that is missing,
  fails, and so does any other difference.
  - `unverified operand`. The candidate writes `ref?` for a pointer that no exact flow confirms
    as the operand of an instruction. The reference does not check the operand.
  - `reached, not proven exclusive`. The candidate writes `reached from 0xX, not proven exclusive`
    where only the window of the claims keeps other starts from being excluded. The reference
    writes `function 0xX` for the nearest start whose flow reaches the site, which proves reach
    and not ownership.
  - `attribution summary`. The candidate ends stderr with its owner and operand counts, exactly
    when a reference in code is listed. The line that says no owner was determined is not part
    of it, and fails the comparison.
  `str without decoder` stays a reference-only check of the nearest prologue line.
- The `calls` cases compare the candidate with the reference with Capstone in the same way,
  with their own caveats, each case listing the exact lines that the first two rewrite.
  - `unverified operand`. The candidate writes `ptr?` for a pointer in code that no exact flow
    confirms as the operand of an instruction, and ends stdout with a note that says so. The
    note is one of the listed lines.
  - `reached, not proven exclusive`, as for `str`.
  - `work summary`. The candidate ends stderr with the enumeration, owner and site counts of
    its analysis session.
- The `case` cases have two caveats of the same kind.
  - `unverified start`. An exported name without a signature does not say whether it names a
    function or data, so the image does not state that a function starts there. The candidate
    checks the bytes before such a reading of the arithmetic and, when they agree, adds
    `(read from the bytes, since the function start or flow is unverified)` to it. The
    reference takes every export as a start.
  - `assumed of the program`. The candidate says of each map of a flow what it assumes so
    that no code outside of the flow brings the jump another value. The reference states the
    map without a condition.
- The `vcall` cases compare the candidate with the reference with Capstone in one form of both,
  and each case lists the level of evidence of every answer of the candidate, so an answer that
  gains or loses strength fails. The rest of the comparison covers the call, the offset, `kind`,
  `type`, `exact` and every address with its module, class, table and method, in order. These
  differences are left out of it.
  - `levels of evidence`. The reference lists every method as a target. The candidate lists it as
    a `target` only with a proof that the call goes there, and as a `candidate` otherwise.
  - The candidate has keys that the reference has not, the evidence with what it assumes and what
    it lacks, the function with whether it is the only one, why the list may lack methods, the
    module of the class of each alternative, and two more columns for each table. All of them
    must be there, and an alternative without a class has no module.
  - A table whose end no known structure gives says so beside its kind.
  - The steps that explain a call have other words, and must only exist in both. `origin` of an
    alternative, the text of a Python tuple, has no counterpart.
  - The text of the candidate has one line for each address, with how many classes have it and
    the first three. The count and those names must be the ones of the reference.
  - The reason of an answer with `error` has other words.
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
