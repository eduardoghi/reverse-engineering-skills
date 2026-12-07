# Official AX encoding fixtures

The Windows HSP compilers generated these files under Wine. The SDK ZIPs, compiler hashes and license notices are recorded in the parent fixture directory. This directory's manifest records the source hashes, commands and output hashes.

- `*-utf8-marked.ax` selects the official UTF-8 runtime include. The outputs carry both the UTF-8 boot flag and the runtime name.
- `*-utf8-unmarked.ax` requests UTF-8 strings without naming a runtime. The outputs contain UTF-8 strings and neither header hint.
- `*-utf8-runtime-name.ax` selects `hsp3utf` directly. The 3.51 and 3.6 outputs contain UTF-8 strings and the runtime name, with no UTF-8 boot flag.
- `*-cp932-runtime-name.ax` selects the same runtime but compiles a CP932 source without a UTF-8 output option. All three releases retain the CP932 strings.

Run the recipe with the same pinned official ZIPs as the parent corpus:

```sh
python3 tests/fixtures/hsp/make_encoding_fixtures.py /path/to/zips
```
