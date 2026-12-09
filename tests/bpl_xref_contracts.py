"""Run the bpl-xref CLI contracts on a generated corpus.

With --candidate EXECUTABLE, compare its output with the Python reference.
Use --report FILE to save both observations and the input hashes.
Use --select COMMAND for a partially implemented candidate.
"""

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

import test_bpl_xref as fixtures


COMMANDS = ("str", "calls", "flags", "strings", "dfm", "vmt", "vcall", "enum", "case", "fingerprint")
OPTIONS = {
    "dfm": ("--all", "--events", "--json", "--no-geometry"),
    "vmt": ("--names",),
    "vcall": ("--with", "--json"),
    "fingerprint": ("--depth",),
}


@dataclass(frozen=True)
class Case:
    name: str
    args: tuple[str, ...]
    mode: str
    status: int = 0
    evidence: tuple[str, ...] = ()
    no_capstone: bool = False


def corpus(root):
    orders = root / "orders example.bpl"
    exe = root / "orders.exe"
    damaged = root / "damaged.bpl"
    tables = root / "tables.bpl"
    audit = root / "audit.bpl"
    moved = root / "moved.bpl"
    bad = root / "not-pe"
    bad.write_bytes(b"not a PE")
    fixtures.build(orders, True, True)
    fixtures.build(exe, False, False, slot_count=22)
    fixtures.build(damaged, True, True)
    # Keep the valid resource directory but break the first serialized form.
    raw = damaged.read_bytes()
    assert b"TPF0\x07TFGhost" in raw
    damaged.write_bytes(raw.replace(b"TPF0\x07TFGhost", b"TPF0\xffTFGhost", 1))
    t = fixtures.build_tables(tables, export_cases=True)
    a = fixtures.build_audit(audit)
    m = fixtures.build_audit(moved, pad=0x50)
    root.joinpath("nocapstone", "capstone").mkdir(parents=True)
    root.joinpath("nocapstone", "capstone", "__init__.py").write_text(
        "raise ImportError('blocked for the reference test')\n", encoding="utf-8")
    cases = []

    def add(name, *args, mode="text", status=0, evidence=(), no_capstone=False):
        cases.append(Case(name, tuple(map(str, args)), mode, status, evidence, no_capstone))

    add("help", "--help", mode="help", evidence=COMMANDS)
    add("missing command", mode="diagnostic", status=2, evidence=("usage",))
    add("unknown command", "unknown", mode="diagnostic", status=2, evidence=("usage", "unknown"))
    for cmd in COMMANDS:
        add(f"{cmd} help", cmd, "-h", mode="help", evidence=(cmd, *OPTIONS.get(cmd, ())))
        add(f"{cmd} missing file", cmd, mode="diagnostic", status=2, evidence=("usage",))
    add("str literal and resource", "str", orders, fixtures.LITERAL, "Invalid order", "missing literal")
    add("str without relocations", "str", exe, fixtures.LITERAL)
    add("str fragment and option terminator", "str", audit, "--", "Audit\\Key")
    add("str absent", "str", orders, "missing literal", mode="diagnostic", status=1, evidence=("no match",))
    add("str without decoder", "str", audit, "Audit literal", no_capstone=True)
    add("calls name and hex and duplicate", "calls", orders, "@Uorders@TOrder@Post$qqrv",
        f"0x{fixtures.VA_SAVE:08x}", f"{fixtures.VA_SAVE:x}")
    add("calls conditional and short", "calls", audit, f"{a['after_je']:x}", f"{a['branchy']:x}")
    add("calls without decoder", "calls", audit, f"{a['after_je']:x}", no_capstone=True)
    add("calls missing export", "calls", orders, "NoSuchExport",
        mode="diagnostic", status=1, evidence=("NoSuchExport", "export"))
    add("flags whole", "flags", orders)
    add("flags range", "flags", orders, "401000", "402000")
    add("flags range without relocations", "flags", exe, "401000", "402000")
    add("flags missing end", "flags", orders, "401000", mode="diagnostic", status=2, evidence=("START", "END"))
    add("flags reversed range", "flags", orders, "402000", "401000",
        mode="diagnostic", status=2, evidence=("END", "START"))
    add("flags invalid hex", "flags", orders, "no", "402000",
        mode="diagnostic", status=2, evidence=("hex",))
    add("strings exact lines", "strings", audit)
    add("strings invalid PE", "strings", bad, mode="diagnostic", status=1, evidence=("PE",))
    add("dfm list", "dfm", orders)
    add("dfm object selection", "dfm", orders, "forderedit", "tfghost")
    add("dfm all stripped", "dfm", "--all", "--no-geometry", orders)
    add("dfm custom event", "dfm", audit, "--events")
    add("dfm event in executable", "dfm", exe, "--events", "TFORDEREDIT")
    add("dfm json precedence and abbreviation", "dfm", "--jso", orders, "fghost", "--events", mode="json")
    add("dfm json stripped", "dfm", orders, "--json", "--no-geometry", mode="json")
    add("dfm malformed payload", "dfm", damaged, "--json", mode="json")
    add("dfm absent form", "dfm", orders, "missing", mode="diagnostic", status=1, evidence=("no form",))
    add("dfm no resources", "dfm", tables, mode="diagnostic", status=1, evidence=("no form resources",))
    add("vmt list", "vmt", orders)
    add("vmt ancestry", "vmt", exe, "tfbaseedit", "TFORDEREDIT")
    add("vmt names", "vmt", "--names", exe, "tforderedit")
    add("vmt names missing class", "vmt", exe, "missing", "--names",
        mode="diagnostic", status=1, evidence=("no class",))
    add("vcall text", "vcall", audit, f"{a['site_slot0']:x}")
    add("vcall json repeated packages", "vcall", audit, f"{a['site_slot4']:x}",
        f"{a['site_slot0']:x}", f"--with={moved}", "--with", orders, "--json", mode="json")
    add("vcall valid and invalid sites", "vcall", audit, f"{a['site_slot0']:x}", "0", "--json", mode="json")
    add("vcall argument after options", "vcall", audit, f"{a['site_slot0']:x}", "--json", "0",
        mode="diagnostic", status=2, evidence=("usage", "0"))
    add("vcall bad hex", "vcall", audit, "no", mode="diagnostic", status=1, evidence=("hex",))
    add("enum casefold and subrange", "enum", tables, "tcolorish", "TWarm", "missing")
    add("enum absent", "enum", tables, "missing", mode="diagnostic", status=1, evidence=("no enumerated type",))
    add("case two shapes and partial failure", "case", tables, f"{t['jmp_plain']:x}", f"{t['jmp_two']:x}", "0",
        evidence=(f"    0, 2 -> 0x{t['one']:08x}", f"    0, 3 -> 0x{t['second']:08x}", "byte table"))
    add("fingerprint export and hex", "fingerprint", tables, "PlainCase", f"{t['two_level']:x}")
    add("fingerprint depth", "fingerprint", "--depth=1", audit, f"{a['calls_three']:x}")
    add("fingerprint relocated", "fingerprint", moved, f"{m['calls_three']:x}", "--depth", "1")
    add("fingerprint bad depth", "fingerprint", audit, f"{a['calls_three']:x}", "--depth", "one",
        mode="diagnostic", status=2, evidence=("--depth",))
    return cases


def run(prefix, case, root):
    env = dict(os.environ, PYTHONIOENCODING="utf-8", PYTHONHASHSEED="0", COLUMNS="80", NO_COLOR="1")
    if case.no_capstone:
        env["PYTHONPATH"] = str(root / "nocapstone")
    result = subprocess.run([*prefix, *case.args], cwd=root, env=env, capture_output=True, timeout=60)
    return (result.returncode, *(s.decode("utf-8").replace("\r\n", "\n")
                                 for s in (result.stdout, result.stderr)))


def json_value(text):
    def pairs(items):
        result = dict(items)
        if len(result) != len(items):
            raise ValueError("duplicate JSON object key")
        return result

    def constant(token):
        raise ValueError(f"invalid JSON constant {token}")

    def typed(value):
        if isinstance(value, dict):
            return {key: typed(item) for key, item in value.items()}
        if isinstance(value, list):
            return [typed(item) for item in value]
        return type(value), value

    return typed(json.loads(text, object_pairs_hook=pairs, parse_constant=constant))


def observe(case, result):
    status, stdout, stderr = result
    if status != case.status:
        raise AssertionError(f"status {status}, expected {case.status}\n{stderr}")
    if case.mode == "text":
        if not stdout:
            raise AssertionError("missing text output")
        return result
    if case.mode == "json":
        return status, json_value(stdout), stderr
    stream, empty = (stdout, stderr) if case.mode == "help" else (stderr, stdout)
    if empty:
        raise AssertionError(f"unexpected output on the other stream\n{empty}")
    for token in case.evidence:
        if not re.search(rf"(?<![\w-]){re.escape(token)}(?![\w-])", stream, re.I):
            raise AssertionError(f"missing {token!r} in output\n{stream}")
    if "Traceback" in stderr:
        raise AssertionError("unexpected traceback")
    return status


def independent(cases, results):
    """Expectations from fixture layout and Pascal semantics, without a reference CLI."""
    def output(name):
        return results[name][1]

    names = "vmt names"
    if names in results:
        expected = sorted([(fixtures.VA_SAVE, "BtnSaveClick"), (fixtures.VA_CANCEL, "BtnCancelClick")])
        assert output(names) == "".join(f"0x{va:08x} TFOrderEdit.{name}\n" for va, name in expected)
    forms = "dfm json stripped"
    if forms in results:
        edit = next(x for x in json.loads(output(forms)) if x["class"] == "TFOrderEdit")
        assert edit["props"]["Caption"] == fixtures.CAPTION
        assert "Left" not in edit["props"]
        assert edit["props"]["Columns"] == [{"index": None, "props": {"Title": "Customer"}}]
    fingerprints = ("fingerprint depth", "fingerprint relocated")
    if all(name in results for name in fingerprints):
        a, b = (output(name).split()[0] for name in fingerprints)
        expected = "3041fe62678b22f3b7cefcf1e5e8c6978acede089c352e33f70f2db1bce05285"
        assert a == b == expected, (a, b)
    damaged = "dfm malformed payload"
    if damaged in results:
        first, second = json.loads(output(damaged))
        assert first["resource"] == "TFGHOST" and first["error"]
        assert second["resource"] == "TFORDEREDIT"
    event = "dfm custom event"
    if event in results:
        assert "Orders.BeforePost = OrdersBeforePost" in output(event)
        assert "IndexType" not in output(event)
    for case in cases:
        if case.name not in results:
            continue
        if case.mode == "text":
            for expected in case.evidence:
                assert expected in output(case.name), (case.name, expected)
        if case.no_capstone:
            token = "nearest prologue" if case.args[0] == "str" else "without capstone"
            assert token in output(case.name)


def check(candidate=None, select=(), report=None):
    reference = [sys.executable, fixtures.BPL_XREF]
    with tempfile.TemporaryDirectory(prefix="bpl-contract-") as directory:
        root = Path(directory)
        cases = [c for c in corpus(root) if not select or (c.args and c.args[0] in select)]
        results, observations = {}, []
        for case in cases:
            try:
                original = run(reference, case, root)
                expected = observe(case, original)
                candidate_result = None
                if candidate is not None and not case.no_capstone:
                    result = run([candidate], case, root)
                    candidate_result = result
                    if observe(case, result) != expected:
                        raise AssertionError(f"reference {original!r}\ncandidate {result!r}")
                else:
                    result = original
                results[case.name] = result
                if report is not None:
                    observations.append({
                        "name": case.name, "mode": case.mode,
                        "args": [str(a).replace(str(root), "<fixtures>") for a in case.args],
                        "reference": original, "candidate": candidate_result,
                    })
            except (AssertionError, ValueError) as e:
                raise AssertionError(f"{case.name} failed\n{e}") from e
        independent(cases, results)
        if report is not None:
            import capstone
            import pefile

            inputs = {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                      for p in sorted(root.iterdir()) if p.is_file()}
            data = {"python": sys.version, "pefile": pefile.__version__,
                    "capstone": capstone.__version__, "capstone_abi": capstone.cs_version(),
                    "inputs_sha256": inputs, "cases": observations}
            report.write_text(json.dumps(data, ensure_ascii=True, indent=2) + "\n", encoding="utf-8")
        return len(cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate", type=Path)
    parser.add_argument("--select", choices=COMMANDS, action="append", default=[])
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    candidate = args.candidate.resolve(strict=True) if args.candidate else None
    count = check(candidate, args.select, args.report)
    print(f"{count} bpl-xref CLI contracts passed")


if __name__ == "__main__":
    main()
