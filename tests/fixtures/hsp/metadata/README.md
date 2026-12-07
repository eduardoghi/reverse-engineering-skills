# Official AX metadata fixtures

The Windows HSP compilers generated these fixtures under Wine 11.23. Use the matching SDK ZIP and license from the parent corpus. Copy the HSP sources in each version's directory to the corresponding extracted SDK and run these commands there:

```sh
wine hspcmp.exe -d -oreview-options.ax review-options.hsp
# HSP 3.7 only
wine hspcmp.exe -oreview-ds.ax review-ds.hsp
```

HSP 3.6 emits a DSINDEX record for `strexchange`. HSP 3.7 also emits a VARFIX record for the typed variable in the debug build. In both versions, the high word of the DSINDEX header counts 32-bit offsets. For VARFIX it counts bytes. The release build of `review-ds.hsp` places a double with bytes `ABCDEFGH` immediately before the string `normal string`. It also declares a COM class with a bare GUID. `SHA256SUMS` records the exact source and AX bytes.
