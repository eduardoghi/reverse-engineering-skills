# HSP disassembly review fixtures

The official Windows HSP compilers from the parent corpus built these files under Wine.
The generator verifies the SDK ZIP hashes and sets up a temporary Japanese locale and Wine
prefix so the Windows compiler uses CP932 for its legacy code page. The manifest records
the source and output hashes, including the CP932 copy of `mixed.hsp` generated for the compiler.

- `*-mixed-cp932.ax` has CP932 names for a DLL, export and module command alongside a UTF-8 string literal.
- `*-mixed-utf8.ax` uses UTF-8 input and has UTF-8 names as well as the UTF-8 literal.
- `start.dpm` puts `extra.ax` before the different `start.ax`. The same packer produces
  `extra.dpm` with only `extra.ax`. Both use the official HSP 3.6 DPMX packer.
- `hgimg4.ax` contains an HGIMG4 command and an integer operand compiled with HSP 3.7.
  The disassembly test checks that both remain visible without an extension mnemonic.

Regenerate on Linux with Python, Wine with 32-bit support and Japanese locale data for
`localedef`. Use the pinned Windows SDK ZIPs from the parent corpus:

```sh
python3 tests/fixtures/hsp/make_disasm_review_fixtures.py /path/to/zips --output /tmp/hsp-disasm-review
```
