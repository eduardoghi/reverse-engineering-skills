# HSP operand fixtures

The official Windows HSP 3.6 compiler from the parent corpus built each `.hsp` file here into the
`.ax` file with the same name under Wine. The manifest records the source and output hashes.

Fifteen sources call a standard command with a mandatory operand missing inside `if 0 { ... }`,
such as `title` or `bload "a"` without its variable. The compiler accepts them, and the runtime
skips the block, so the program runs. The disassembler marks these instructions and lists the rest.
The other twelve sources are controls with complete operands, jumps through label variables,
`on`, event handlers and nested loops, which disassemble without any mark.

Regenerate with the pinned `hsp36.zip` from the parent corpus:

```sh
python3 tests/fixtures/hsp/make_disasm_operand_fixtures.py /path/to/zips --output /tmp/hsp-operands
```

The AX files reproduce byte for byte.
