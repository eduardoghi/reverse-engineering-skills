# Official HSP bytecode fixtures

The official Windows HSP 3.51, 3.6 and 3.7 compilers generated these AX files under Wine.
The HSP 3.6 DLL also packed the same AX into the standalone DPMX. The parent corpus records the
pinned SDK ZIPs, tool hashes and license notices. The manifest here records the source and output
hashes, including the shared packing script.

`flow.hsp` exercises a conditional and its alternate branch, repeat and foreach loops, break
and continue, label operands, event and multi-way branches, and a jump through a label variable.
It also exercises postfix expression tokens, short and wide integers, doubles, strings,
built-in commands and functions, module functions and methods, and a DLL export. The wrappers
emit `resume` and `yield` on 3.6 and `varprop` on 3.7. The tests inspect these specimens without
running them. The COM fixtures from the parent corpus are also used by the disassembler tests.

Regenerate using the same pinned ZIPs as the parent corpus:

```sh
python3 tests/fixtures/hsp/make_disasm_fixtures.py /path/to/zips --output /tmp/hsp-disasm-fixtures
```

The standalone AX files reproduce byte for byte. The DPMX can vary between runs. The recipe
checks the compiler's cleartext `start.ax` against the standalone AX before archiving the DPMX.
