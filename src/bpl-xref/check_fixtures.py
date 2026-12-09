"""Compare the PE foundation with Python on the repository's generated fixtures."""

import argparse
import importlib.machinery
import importlib.util
import os
from pathlib import Path
from collections import Counter
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent


def python_reference():
    loader = importlib.machinery.SourceFileLoader("bpl_reference", str(ROOT / "bin/bpl-xref"))
    module = importlib.util.module_from_spec(importlib.util.spec_from_loader(loader.name, loader))
    loader.exec_module(module)
    return module


def expected_rows(image):
    export = getattr(image.pe, "DIRECTORY_ENTRY_EXPORT", None)
    slots = {}
    rows = []
    if export is not None:
        for symbol in export.symbols:
            if symbol.forwarder:
                row = ("export", str(symbol.ordinal), "forward", symbol.forwarder.hex())
            elif symbol.address:
                row = ("export", str(symbol.ordinal), f"{symbol.address:08x}")
            else:
                row = ("export", str(symbol.ordinal), "hole")
            slots[symbol.ordinal] = row
            if symbol.name:
                rows.append(("name", str(symbol.ordinal), symbol.name.hex()))
    rows.extend(slots.values())
    # This corpus does not encode name thunks whose names collide with ordNN.
    for slot, (module, name) in image.iat().items():
        prefix = ("import", f"{slot - image.base:08x}", module.encode("latin-1").hex())
        suffix = ("ordinal", name[3:]) if name.startswith("ord") and name[3:].isdigit() else (
            "name", "0", name.encode("latin-1").hex())
        rows.append(prefix + suffix)
    rows.extend(("reloc", f"{rva:08x}", "3") for rva in (image.relocs or ()))
    return sorted(rows)


def check(executable):
    sys.path.insert(0, str(ROOT / "tests"))
    import test_bpl_xref as fixtures

    ref = python_reference()
    with tempfile.TemporaryDirectory(prefix="bpl-pe-fixtures-") as directory:
        path = Path(directory)
        cases = {
            "orders.bpl": lambda p: fixtures.build(p, True, True),
            "without-exports.exe": lambda p: fixtures.build(p, False, True),
            "without-relocs.exe": lambda p: fixtures.build(p, False, False),
            "delphi2009.exe": lambda p: fixtures.build(p, False, True, slot_count=22),
            "audit.bpl": fixtures.build_audit,
            "tables.bpl": lambda p: fixtures.build_tables(p, export_cases=True),
            "callers.bpl": fixtures.build_vcall,
        }
        for name, make in cases.items():
            fixture = path / name
            make(fixture)
            image = ref.Image(fixture)
            try:
                expected = expected_rows(image)
            finally:
                image.pe.close()
            output = subprocess.check_output([executable, "--tables", fixture], text=True, encoding="ascii", timeout=60)
            rows = [tuple(line.split("\t")) for line in output.splitlines()]
            states = {row[1]: row[2] for row in rows if row[0] == "state"}
            keys = {"exports": "export", "imports": "import", "relocations": "reloc"}
            assert states == {table: "complete" if any(row[0] == kind for row in expected) else "absent"
                              for table, kind in keys.items()}, (name, states)
            assert not any(row[0] == "issue" for row in rows), (name, rows)
            actual = sorted(row for row in rows if row[0] != "state")
            if expected != actual:
                missing, extra = Counter(expected) - Counter(actual), Counter(actual) - Counter(expected)
                raise AssertionError(f"{name} differs (missing {missing.most_common(5)}, extra {extra.most_common(5)})")
    print(f"{len(cases)} generated PE fixtures matched Python by table entry")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    name = "bpl-pe-inspect.exe" if os.name == "nt" else "bpl-pe-inspect"
    parser.add_argument("executable", type=Path, nargs="?", default=HERE / "target" / "tools" / name)
    args = parser.parse_args()
    check(args.executable.resolve(strict=True))


if __name__ == "__main__":
    main()
