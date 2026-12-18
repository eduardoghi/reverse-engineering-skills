"""Compare the Rust strings command with Python on fixtures and contracts."""

import argparse
import importlib.machinery
import importlib.util
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent


def reference():
    loader = importlib.machinery.SourceFileLoader("bpl_reference", str(ROOT / "bin" / "bpl-xref"))
    module = importlib.util.module_from_spec(importlib.util.spec_from_loader(loader.name, loader))
    loader.exec_module(module)
    return module


def text_output(result, name):
    try:
        return result.stdout.decode("utf-8")
    except UnicodeDecodeError as error:
        raise AssertionError(f"{name} produced invalid UTF-8: {error}") from error


def normalized(result, name):
    # The Python CLI writes text mode on Windows. Only the CRLF/LF difference
    # is outside the contract.
    return result.returncode, text_output(result, name).replace("\r\n", "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    name = "bpl-xref.exe" if os.name == "nt" else "bpl-xref"
    parser.add_argument("executable", type=Path, nargs="?", default=HERE / "target" / "tools" / name)
    args = parser.parse_args()
    candidate = args.executable.resolve(strict=True)
    sys.path.insert(0, str(ROOT / "tests"))
    import test_bpl_xref as fixtures

    reference()  # The module registers the cp1252 fallback used by the fixtures.
    environment = dict(os.environ, PYTHONIOENCODING="utf-8")
    with tempfile.TemporaryDirectory(prefix="bpl-strings-fixtures-") as directory:
        root = Path(directory)
        build = {
            "orders.bpl": lambda path: fixtures.build(path, True, True),
            "orders.exe": lambda path: fixtures.build(path, False, False),
            "delphi2009.exe": lambda path: fixtures.build(path, False, True, slot_count=22),
            "audit.bpl": fixtures.build_audit,
            "translated.exe": lambda path: fixtures.build(
                path,
                False,
                True,
                strings={
                    0x409: fixtures.string_block(["Invalid order %s", "Order saved"]),
                    0x416: fixtures.string_block(["Pedido inválido %s", "Pedido salvo"]),
                },
            ),
        }
        for name, make in build.items():
            fixture = root / name
            make(fixture)
            reference_result = subprocess.run(
                [sys.executable, str(ROOT / "bin" / "bpl-xref"), "strings", str(fixture)],
                capture_output=True, timeout=60, env=environment,
            )
            candidate_result = subprocess.run(
                [str(candidate), "strings", str(fixture)],
                capture_output=True, timeout=60,
            )
            if normalized(reference_result, name) != normalized(candidate_result, name):
                raise AssertionError(
                    f"{name} differs\n"
                    f"reference {reference_result.returncode}: {reference_result.stdout[:400]!r}\n"
                    f"candidate {candidate_result.returncode}: {candidate_result.stdout[:400]!r}\n"
                    f"{candidate_result.stderr.decode('utf-8', 'replace')}"
                )
    print(f"{len(build)} generated strings fixtures matched Python")

    import bpl_xref_contracts

    # The candidate has every command it is compared on, so none may be pending.
    pending = []
    selection = ("strings", "str", "flags", "dfm", "vmt", "enum", "calls", "case", "fingerprint")
    count = bpl_xref_contracts.check(candidate, selection, pending=pending)
    if pending:
        raise AssertionError(f"contracts pending in the candidate: {pending}")
    print(f"{count} string, reference, call, form, RTTI, case and fingerprint contracts matched Python")


if __name__ == "__main__":
    main()
