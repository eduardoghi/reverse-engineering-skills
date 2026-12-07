# HSP fixtures

The corpus contains output from the official HSP 3.51, 3.6 and 3.7 releases for Windows. The source files and packed data were written for these tests. The compiler and packer run under Wine during generation. The tests read the archived outputs with Python and never execute them.

- `fixture.hsp` declares a DLL import, a `#regcmd` plug-in, three COM interfaces and two vtable calls. The script also contains a conditional and a 32-bit integer operand. `fixture37.hsp` includes it and adds a file under a directory with `#packdir`.
- `src/` contains the original payloads and the explicit pack list for a DPM2 with an unencrypted script.
- `*-release.ax` and `*-debug.ax` are the outputs of `hspcmp.exe`. The manifest's `packed_script` points to the corresponding unencrypted AX from the DLL build. The recipe stores that AX separately if it differs from the CLI release output.
- `*-standalone.dpm` is the output of `pack_make` with the package list produced by the compiler. `3.7-plainpack.dpm` is also an official DPM2, built with an explicit list that stores `start.ax` in cleartext.
- `*-trimmed.xz` contains the output of `hsc3_make` with the runtime region zeroed except for its patched 36-byte startup block. The block and the entire DPM overlay are kept at their original offsets. This preserves the startup options, archive offset, checksum and key fields, and removes the PE header and all executable code.
- `licenses/` holds the byte-for-byte `doclib/HSPLicense.txt` from each SDK ZIP. These files state the BSD three-clause terms for the HSP development components. The official manual permits redistribution of original programs generated with HSP. The corpus includes no SDK executables, plug-ins or sample assets. [HSP license for generated programs](https://github.com/onitama/OpenHSP/blob/v3.7/doclib_en/hsp3.htm#L205)
- `manifest.json` records the SDK URLs and SHA-256 hashes, the compiler, DLL, runtime and Wine version, the source and payload hashes, and the original and trimmed output metadata.

## Regeneration

Download these three ZIPs into one directory using the URLs and hashes in the manifest:

- `hsp351p.zip`, the official HSP 3.51 ProNama edition. Its CLI reports 3.51 and its bundled DLL reports 3.5. [Official HSP 3.51 page](https://hsp.tv/make/hsp351p.html)
- `hsp36.zip`, the HSP 3.6 full release. [Official download list](https://www.hsp.tv/make/downlist.html)
- `hsp37le.zip`, the HSP 3.7 Windows base-system release. [Official HSP 3.7 announcement](https://www.onionsoft.net/wp/archives/3951)

Use Python 3 and Wine with 32-bit Windows support. The generator verifies each ZIP and uses a temporary Wine prefix and SDK directory. The checked-in files were generated with Wine 11.23. For an isolated regeneration, pass an output directory:

```sh
python3 tests/fixtures/hsp/make_fixtures.py /path/to/zips --output /tmp/hsp-fixtures
```

Omit `--output` to refresh the checked-in outputs and manifest. The recipe runs the CLI twice per source with release and debug options, then runs the repository's `pack.hsp` with the matching `hsp3cl.exe` and `hspcmp.dll`. It repeats the packing step for the 3.7 cleartext archive using `src/plain.packlist`. It never calls `hsp-unpack` to build or trim an artifact.

Validate the recorded hashes against the checked-in specimens. Packed specimens can change between regenerations even when the AX and the original payloads are identical. The 3.7 packer varies its seed even for the cleartext archive. Compare the standalone AX files byte for byte and compare decoded content and archive metadata when verifying a fresh build. The recipe preserves the original EXE's hash in the manifest and stores neither the original EXE nor the SDK copies.
