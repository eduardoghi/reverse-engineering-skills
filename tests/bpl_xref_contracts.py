"""Run the bpl-xref CLI contracts on a generated corpus.

With --candidate EXECUTABLE, compare its output with the Python reference.
Use --report FILE to save both observations and the input hashes.
Use --select COMMAND for a partially implemented candidate. A selected command
that the candidate rejects as unknown is pending, its cases are reported but not
compared, so the selection can name commands before they are ported.
"""

import argparse
import hashlib
from importlib import metadata
import json
import os
import re
import struct
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

import test_bpl_xref as fixtures


COMMANDS = ("str", "calls", "flags", "strings", "dfm", "vmt", "vcall", "enum", "case", "fingerprint")
# Commands that a candidate may still lack while the migration goes on.
PORTABLE = ("calls", "case", "fingerprint", "vcall")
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
    evidence: tuple[str | tuple[str, ...], ...] = ()
    no_capstone: bool = False
    reference_only: bool = False
    reference_traceback: bool = False
    thunk_prefix: bool = False
    # Exact lines of the candidate output that state less than the
    # reference, each of which must appear (see `str_caveats` and `calls_caveats`).
    # For `vcall`, the level of each answer (see `vcall_forms`).
    candidate: tuple[str, ...] = ()
    # Lines of a version 2 candidate that replace the reference line of the
    # same address, for flows that the candidate does not trust.
    partial: tuple[str, ...] = ()
    # The exit status and the stderr of a candidate that tells what its answer
    # lacks, where the reference ends with `status` and says nothing.
    candidate_status: int | None = None
    candidate_stderr: str = ""


def pe32plus(source, output):
    """Widen the optional header of the fixture without changing its resources."""
    image = bytearray(source.read_bytes())
    nt, = struct.unpack_from("<I", image, 0x3c)
    size, = struct.unpack_from("<H", image, nt + 20)
    count, = struct.unpack_from("<H", image, nt + 6)
    start = nt + 24
    header = image[start:start + size]
    base, = struct.unpack_from("<I", header, 28)
    stack_and_heap = struct.unpack_from("<IIII", header, 72)
    wide = (struct.pack("<H", 0x20b) + header[2:24] + struct.pack("<Q", base)
            + header[32:72] + struct.pack("<QQQQ", *stack_and_heap) + header[88:])
    sections = image[start + size:start + size + 40 * count]
    struct.pack_into("<H", image, nt + 4, 0x8664)
    struct.pack_into("<H", image, nt + 20, len(wide))
    image[start:start + len(wide) + len(sections)] = wide + sections
    output.write_bytes(image)


def normalize_paths(value, root):
    for path, token in ((root, "<fixtures>"), (Path(fixtures.BPL_XREF), "<reference>")):
        for rendered in {str(path), path.as_posix(), repr(str(path))[1:-1], json.dumps(str(path))[1:-1]}:
            value = value.replace(rendered, token)
    return value


def corpus(root):
    orders = root / "orders example.bpl"
    exe = root / "orders.exe"
    damaged = root / "damaged.bpl"
    tables = root / "tables.bpl"
    audit = root / "audit.bpl"
    moved = root / "moved.bpl"
    norelocs = root / "norelocs.exe"
    unicode = root / "d2009.exe"
    bad = root / "not-pe"
    bad.write_bytes(b"not a PE")
    wide = root / "orders64.exe"
    empty = root / "empty.exe"
    empty.touch()
    truncated = root / "truncated.exe"
    missing = root / "missing-input.exe"
    translated = root / "translated.exe"
    fixtures.build(orders, True, True)
    pe32plus(orders, wide)
    truncated.write_bytes(orders.read_bytes()[:128])
    fixtures.build(exe, False, False, slot_count=22)
    fixtures.build(norelocs, False, False)
    fixtures.build(unicode, False, True, slot_count=22)
    fixtures.build(translated, False, True, strings={
        0x409: fixtures.string_block(["Invalid order %s", "Order saved"]),
        0x416: fixtures.string_block(["Pedido inválido %s", "Pedido salvo"]),
    })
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

    def add(name, *args, mode="text", status=0, evidence=(), no_capstone=False,
            reference_only=False, reference_traceback=False, thunk_prefix=False, candidate=(),
            partial=(), candidate_status=None, candidate_stderr=""):
        cases.append(Case(name, tuple(map(str, args)), mode, status, evidence, no_capstone,
                          reference_only, reference_traceback, thunk_prefix, tuple(candidate),
                          tuple(partial), candidate_status, candidate_stderr))

    add("help", "--help", mode="help", evidence=COMMANDS)
    add("missing command", mode="diagnostic", status=2, evidence=("usage", "required", "command"))
    add("unknown command", "unknown", mode="diagnostic", status=2, evidence=("usage", "invalid choice", "unknown"))
    for cmd in COMMANDS:
        add(f"{cmd} help", cmd, "-h", mode="help", evidence=(cmd, *OPTIONS.get(cmd, ())))
        add(f"{cmd} missing file", cmd, mode="diagnostic", status=2, evidence=("usage", "required", "file"))
    add("str literal and resource", "str", orders, fixtures.LITERAL, "Invalid order", "missing literal")
    add("str without relocations", "str", exe, fixtures.LITERAL)
    add("str fragment and option terminator", "str", audit, "--", "Audit\\Key",
        candidate=(f"        reached from 0x{a['strings']:08x}, not proven exclusive",))
    add("str absent", "str", orders, "missing literal", mode="diagnostic", status=1,
        evidence=("no match",))
    add("str start reached by a call", "str", audit, "Audit literal",
        candidate=(f"        reached from 0x{a['loads_literal']:08x}, not proven exclusive",))
    # The class name field of a VMT in the code section, which no instruction reads. No flow
    # holds it, so the owner is the nearest prologue line of the reference.
    add("str class name in a VMT", "str", audit, "TBase",
        candidate=(f"    ref? 0x{a['tbase'] - 0x2c:08x}",))
    add("str without decoder", "str", audit, "Audit literal", no_capstone=True)
    add("calls name and hex and duplicate", "calls", orders, "@Uorders@TOrder@Post$qqrv",
        f"0x{fixtures.VA_SAVE:08x}", f"{fixtures.VA_SAVE:x}")
    add("calls conditional and short", "calls", audit, f"{a['after_je']:x}", f"{a['branchy']:x}",
        candidate=(f"        reached from 0x{a['branchy']:08x}, not proven exclusive",))
    # A call and a jump that an exact flow reaches, and the self pointer of a VMT in the code
    # section, which no instruction reads.
    add("calls owner levels and pointers", "calls", audit, f"{a['callee']:x}", f"{a['block']:x}",
        f"{a['ta']:x}", candidate=(
            f"        reached from 0x{a['caller']:08x}, not proven exclusive",
            f"        reached from 0x{a['outer']:08x}, not proven exclusive",
            f"    ptr? 0x{a['ta'] - 0x4c:08x}",
            POINTER_NOTE,
        ))
    add("calls without decoder", "calls", audit, f"{a['after_je']:x}", no_capstone=True)
    # int(x, 16) reads a sign and any size, and argparse takes a dash before a digit as a
    # positional argument.
    add("calls negative and wide values", "calls", orders, "-1", "-0", "1" + "0" * 16, "-0x_1f")
    add("calls missing address", "calls", orders, mode="diagnostic", status=2,
        evidence=("usage", "required", "addr"))
    add("calls missing export", "calls", orders, "NoSuchExport",
        mode="diagnostic", status=1, evidence=("NoSuchExport", "address", "export name"))
    add("flags whole", "flags", orders, evidence=(
        f"f+ thunk.Dialogs_ShowMessage_qqrx17System_AnsiString 6 @ 0x{fixtures.IMAGE_BASE + fixtures.TEXT_RVA + fixtures.THUNK:08x}",
    ))
    add("flags range", "flags", orders, "401000", "402000")
    add("flags range without relocations", "flags", exe, "401000", "402000")
    add("flags outside image", "flags", exe, "70000000", "70001000",
        mode="diagnostic", status=1, evidence=("0x70000000", "inside the file"), thunk_prefix=True)
    add("flags missing end", "flags", orders, "401000", mode="diagnostic", status=2,
        evidence=("both", "START", "END"))
    add("flags reversed range", "flags", orders, "402000", "401000",
        mode="diagnostic", status=2, evidence=("END", "greater", "START"))
    add("flags invalid hex", "flags", orders, "no", "402000",
        mode="diagnostic", status=2, evidence=("hex",))
    add("strings exact lines", "strings", audit)
    add("strings without relocations", "strings", exe)
    add("strings every language", "strings", translated)
    for path in (bad, empty, truncated):
        add(f"strings malformed {path.name}", "strings", path, mode="diagnostic", status=1,
            evidence=(path.name, "PE"))
    add("strings missing file", "strings", missing, mode="diagnostic", status=1,
        evidence=(missing.name, ("no such file", "cannot find the file", "file not found")), reference_traceback=True)
    reject64 = {
        "str": ("literal",), "calls": ("401000",), "flags": (), "strings": (),
        "vmt": (), "vcall": ("401000",), "enum": ("TColorish",),
        "case": ("401000",), "fingerprint": ("401000",),
    }
    for cmd, args in reject64.items():
        add(f"{cmd} rejects PE32+", cmd, wide, *args, mode="diagnostic", status=1,
            evidence=(wide.name, "64-bit", "32-bit"))
    add("dfm PE32+", "dfm", wide, "--json", mode="json")
    add("dfm list", "dfm", orders)
    add("dfm object selection", "dfm", orders, "forderedit", "tfghost")
    add("dfm all stripped", "dfm", "--all", "--no-geometry", orders)
    add("dfm custom event", "dfm", audit, "--events")
    add("dfm events package", "dfm", orders, "--events")
    add("dfm event in executable", "dfm", exe, "--events", "TFORDEREDIT")
    add("dfm json precedence", "dfm", "--json", orders, "fghost", "--events", mode="json")
    add("dfm json stripped", "dfm", orders, "--json", "--no-geometry", mode="json")
    add("dfm malformed payload", "dfm", damaged, "--json", mode="json", status=0,
        candidate_status=2, candidate_stderr="bpl-xref: dfm: 1 forms could not be read\n")
    add("dfm absent form", "dfm", orders, "missing", mode="diagnostic", status=1, evidence=("no form",))
    add("dfm no resources", "dfm", tables, mode="diagnostic", status=1, evidence=("no form resources",))
    add("vmt absent", "vmt", tables, mode="diagnostic", status=1, evidence=("no VMTs found",))
    add("vmt list", "vmt", orders)
    add("vmt list without relocations", "vmt", norelocs)
    add("vmt list delphi 2009", "vmt", unicode)
    add("vmt ancestry", "vmt", exe, "tfbaseedit", "TFORDEREDIT")
    add("vmt ancestry delphi 2009", "vmt", unicode, "tforderedit")
    add("vmt names", "vmt", "--names", exe, "tforderedit")
    add("vmt names delphi 2009", "vmt", "--names", unicode, "tfbaseedit")
    add("vmt names missing class", "vmt", exe, "missing", "--names",
        mode="diagnostic", status=1, evidence=("no class",))
    add("vcall text", "vcall", audit, f"{a['site_slot0']:x}", candidate=("candidate",))
    add("vcall json repeated packages", "vcall", audit, f"{a['site_slot4']:x}",
        f"{a['site_slot0']:x}", f"--with={moved}", "--with", orders, "--json", mode="json",
        candidate=("candidate", "candidate"))
    add("vcall valid and invalid sites", "vcall", audit, f"{a['site_slot0']:x}", "0", "--json", mode="json",
        candidate=("candidate",))
    add("vcall invalid dependency", "vcall", audit, f"{a['site_slot0']:x}", "--with", bad,
        mode="diagnostic", status=1, evidence=(bad.name, "PE"))
    add("vcall bad hex", "vcall", audit, "no", mode="diagnostic", status=1, evidence=("no", "hex address"))
    add("enum casefold and subrange", "enum", tables, "tcolorish", "TWarm", "missing",
        evidence=(f"0x{t['color']:08x} TColorish (0..2)", "0 clRed\n    1 clGreen\n    2 clBlue", "subrange of TColorish"))
    add("enum class-qualified and short name", "enum", audit, "TOwner.TKind", "tkind")
    add("enum absent", "enum", tables, "missing", mode="diagnostic", status=1, evidence=("no enumerated type",))
    # The exports of the fixture have plain names, which don't say whether they
    # name a function or data, so the candidate checks each reading.
    add("case two shapes and partial failure", "case", tables, f"{t['jmp_plain']:x}", f"{t['jmp_two']:x}", "0",
        evidence=(f"    0, 2 -> 0x{t['one']:08x}", f"    0, 3 -> 0x{t['second']:08x}", "byte table"),
        candidate=(*(f"    selector after {step} {FROM_THE_BYTES}" for step in ("dec eax", "and eax, 0x7f")),
                   *(f"    no other value comes by the paths of the flow of 0x{t[start]:08x}; for the program this assumes "
                     f"known-addresses (nothing else goes into 0x{t[jump] - before:08x}..0x{t[jump] + 6:08x})"
                     for start, jump, before in (("plain", "jmp_plain", 4), ("two_level", "jmp_two", 10)))))
    add("fingerprint export and hex", "fingerprint", tables, "PlainCase", f"{t['two_level']:x}")
    add("fingerprint depth", "fingerprint", "--depth=1", audit, f"{a['calls_three']:x}")
    add("fingerprint relocated", "fingerprint", moved, f"{m['calls_three']:x}", "--depth", "1")
    add("fingerprint bad depth", "fingerprint", audit, f"{a['calls_three']:x}", "--depth", "one",
        mode="diagnostic", status=2, evidence=("--depth", "one", "int"))
    add("strings fixture oracle", "strings", orders)
    add("vcall interface dispatch", "vcall", audit, f"{a['site_slot0']:x}", "--json", mode="json",
        evidence=(str(a["get_base"]), str(a["get_sub"]), str(a["stub_reg"])), candidate=("candidate",))
    return cases


# The qualifier of a candidate case for a start that the image does not state,
# such as an export whose name has no signature and so does not say whether it
# names a function or data. The reference takes every export as a start.
FROM_THE_BYTES = "(read from the bytes, since the function start or flow is unverified)"
CASE_CAVEATS = (
    ("unverified start", re.compile(rf"^(    selector after .+) {re.escape(FROM_THE_BYTES)}$", re.M), r"\1"),
    ("assumed of the program",
     re.compile(r"^    no other value comes by the paths of the flow of 0x[0-9a-f]{8}; for the program this assumes "
                r"[a-z-]+(?:, [a-z-]+)* \(nothing else goes into .+\)(?:\n|\Z)", re.M), ""),
)


# What the candidate str says that the reference with Capstone does not
# distinguish, rewritten to the reference form before the comparison and
# listed in the report. bpl_xref_contracts.md gives the reason for each.
STR_CAVEATS = (
    ("unverified operand", re.compile(r"^(    ref)\? (0x[0-9a-f]{8})$", re.M), r"\1 \2"),
    ("reached, not proven exclusive",
     re.compile(r"^(        )reached from (0x[0-9a-f]{8}), not proven exclusive$", re.M), r"\1function \2"),
)
# The attribution summary of the candidate. A line of another shape, such as
# the one that says no owner was determined, is not part of it.
STR_SUMMARY = re.compile(r"^bpl-xref: owners: \d+ exclusive, .*\n"
                         r"bpl-xref: operands: \d+ read by an instruction of an exact flow, .*\n"
                         r"(?:bpl-xref: a ref marked \? .*\n)?", re.M)
STR_REFERENCE = re.compile(r"^    ref\?? 0x[0-9a-f]{8}$", re.M)


def str_caveats(case, result):
    """The candidate str result in the reference form, and the caveats applied.

    Every line that a caveat rewrites must be one of `case.candidate`, and
    every line of `case.candidate` must be in the output, so a candidate that
    marks or demotes another line, or that drops one, fails. The summary
    must be there exactly when a reference in code is.
    """
    status, stdout, stderr = result
    lines = stdout.splitlines()
    found = [line for line in lines if any(p.fullmatch(line) for _, p, _ in STR_CAVEATS)]
    unexpected = [line for line in found if line not in case.candidate]
    missing = [line for line in case.candidate if line not in lines]
    if unexpected or missing:
        raise AssertionError(f"caveat lines, unexpected {unexpected!r}, missing {missing!r}\n{stdout}")
    applied = []
    for name, pattern, replacement in STR_CAVEATS:
        stdout, count = pattern.subn(replacement, stdout)
        if count:
            applied.append(name)
    stderr, count = STR_SUMMARY.subn("", stderr)
    if count != (1 if STR_REFERENCE.search(stdout) else 0):
        raise AssertionError(f"{count} attribution summaries\n{result[2]}")
    if count:
        applied.append("attribution summary")
    return (status, stdout, stderr), applied


def case_caveats(case, result):
    """The candidate case result in the reference form, and the caveats applied.

    Every line that a caveat rewrites must be one of `case.candidate`, and
    every line of `case.candidate` must be in the output, as for str.
    """
    status, stdout, stderr = result
    lines = stdout.splitlines()
    found = [line for line in lines if any(p.fullmatch(line) for _, p, _ in CASE_CAVEATS)]
    unexpected = [line for line in found if line not in case.candidate]
    missing = [line for line in case.candidate if line not in lines]
    if unexpected or missing:
        raise AssertionError(f"caveat lines, unexpected {unexpected!r}, missing {missing!r}\n{stdout}")
    applied = []
    for name, pattern, replacement in CASE_CAVEATS:
        stdout, count = pattern.subn(replacement, stdout)
        if count:
            applied.append(name)
    return (status, stdout, stderr), applied


def run(prefix, case, root):
    env = dict(os.environ, PYTHONIOENCODING="utf-8", PYTHONHASHSEED="0", COLUMNS="80", NO_COLOR="1")
    if case.no_capstone:
        env["PYTHONPATH"] = str(root / "nocapstone")
    result = subprocess.run([*prefix, *case.args], cwd=root, env=env, capture_output=True, timeout=60)
    return (result.returncode, *(s.decode("utf-8").replace("\r\n", "\n")
                                 for s in (result.stdout, result.stderr)))


# Runs the reference with the input of every SHA-256 prefixed by the version 2
# domain line, the definition of the version 2 digest over the same lines.
FINGERPRINT_V2 = """
import hashlib, runpy, sys
sha256 = hashlib.sha256
hashlib.sha256 = lambda data=b"": sha256(b"bpl-xref fingerprint v2\\n" + data)
sys.argv = sys.argv[1:]
runpy.run_path(sys.argv[0], run_name="__main__")
"""


def fingerprint_v2(case, root):
    """The reference output of a fingerprint case with version 2 digests."""
    status, stdout, stderr = run([sys.executable, "-c", FINGERPRINT_V2, fixtures.BPL_XREF], case, root)
    stdout = re.sub(r"(?m)^(?=[0-9a-f]{64}  0x)", "v2:", stdout)
    for line in case.partial:
        address = line.split(":", 1)[0]
        stdout = re.sub(rf"(?m)^v2:[0-9a-f]{{64}}  {address}\b.*$", line, stdout)
    return status, stdout, stderr


def supports(prefix, command, root):
    """Whether the candidate knows `command`, from its help.

    Only a usage error that names the command as unknown marks it as pending,
    so a command that crashes or prints a wrong help still fails its cases.
    """
    result = run(prefix, Case(f"{command} support", (command, "-h"), "help"), root)
    status, _, stderr = result
    return not (status == 2 and re.search(r"unknown command", stderr, re.I))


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


# What the candidate calls says that the reference with Capstone does not
# distinguish, rewritten to the reference form before the comparison and
# listed in the report. bpl_xref_contracts.md gives the reason for each.
CALLS_CAVEATS = (
    ("unverified operand", re.compile(r"^(    ptr)\? (0x[0-9a-f]{8})$", re.M), r"\1 \2"),
    ("reached, not proven exclusive",
     re.compile(r"^(        )reached from (0x[0-9a-f]{8}), not proven exclusive$", re.M), r"\1function \2"),
)
POINTER_NOTE = ("a ptr marked ? lies in code where no complete flow confirms an instruction whose "
                "operand holds the address, so it may be data or part of another instruction")
# The work summary of the analysis session (`WorkSummary`), which the
# candidate writes to stderr and the reference does not have.
CALLS_SUMMARY = re.compile(r"^bpl-xref: (?:enumeration|owners|sites): .*\n?", re.M)


def calls_caveats(case, result):
    """The candidate calls result in the reference form, and the caveats applied.

    Every line that a caveat rewrites, and the note on marked pointers, must
    be one of `case.candidate`, and every line of `case.candidate` must be in
    the output, so a candidate that names an owner without proving it, or
    that drops a mark, fails.
    """
    status, stdout, stderr = result
    lines = stdout.splitlines()
    found = [line for line in lines
             if line == POINTER_NOTE or any(p.fullmatch(line) for _, p, _ in CALLS_CAVEATS)]
    unexpected = [line for line in found if line not in case.candidate]
    missing = [line for line in case.candidate if line not in lines]
    if unexpected or missing:
        raise AssertionError(f"caveat lines, unexpected {unexpected!r}, missing {missing!r}\n{stdout}")
    applied = []
    for name, pattern, replacement in CALLS_CAVEATS:
        stdout, count = pattern.subn(replacement, stdout)
        if count:
            applied.append(name)
    if POINTER_NOTE in lines:
        stdout = stdout.replace(POINTER_NOTE + "\n", "")
    stderr, count = CALLS_SUMMARY.subn("", stderr)
    if count:
        applied.append("work summary")
    return (status, stdout, stderr), applied


# What the reference writes for one table of `vcall` text, and the candidate for
# one address.
VCALL_ROW = re.compile(r"      (0x[0-9a-f]{8}) (\S+) \((.*), ([^,()]+)\)(?: (\S+))?")
VCALL_ADDRESS = re.compile(r"      (0x[0-9a-f]{8}) ([^\s,]+)(?: (\S+))?, (\d+) class(?:es)?: (.*?)(?: and \d+ more)?")
VCALL_NO_END = ", end of the table unknown"
# What the candidate `vcall` adds to the keys of the reference.
VCALL_KEYS = {"evidence", "assumptions", "missing", "conflicts", "function", "reach", "form",
              "candidates", "open", "modules", "without_slot", "quota"}


def vcall_text(text, row):
    """The call, the offset, and the addresses of each answer of `vcall`, with
    the module, the method and the classes of each address in order."""
    answers = []
    for line in text.splitlines():
        if not line.startswith(" "):
            answers.append([line, None, {}])
        elif found := re.match(r"    (?:targets|candidates) at offset (\S+): (\d+)", line):
            answers[-1][1] = found.groups()
        elif found := row.fullmatch(line):
            if row is VCALL_ROW:
                address, name, _, module, method = found.groups()
                names = [name]
            else:
                address, module, method, count, shown = found.groups()
                names = re.findall(r"(\w+) at 0x[0-9a-f]{8} \(", shown)
                names += [None] * (int(count) - len(names))
            classes = answers[-1][2].setdefault((address, module, method), [])
            classes.extend(name for name in names if name is None or name not in classes)
    return answers


def vcall_forms(case, original, result):
    """The `vcall` results of both in one form, with the differences between them.

    `case.candidate` has the level of each answer of the candidate in order,
    and every other field that both have must agree.
    """
    if case.mode == "text":
        levels = re.findall(r"^    evidence: (\w+)", result[1], re.M)
        expected = vcall_text(original[1], VCALL_ROW)
        found = vcall_text(result[1], VCALL_ADDRESS)
        for (*_, theirs), (*_, ours) in zip(expected, found):
            for address, names in ours.items():
                # Only the first classes of an address have a name in the text.
                known = theirs.get(address, [])
                if len(names) == len(known):
                    ours[address] = [name or other for name, other in zip(names, known)]
        original, shown = ((status, repr(answers) + "\n", stderr) for (status, _, stderr), answers
                           in ((original, expected), (result, found)))
    else:
        documents = [json.loads(original[1]), json.loads(result[1])]
        levels = [answer["evidence"] for answer in documents[1] if "error" not in answer]
        for answer in documents[1]:
            if "error" in answer:
                continue
            missing = VCALL_KEYS - set(answer)
            if missing:
                raise AssertionError(f"no {sorted(missing)} in {answer}")
            if answer["targets"] and answer["candidates"]:
                raise AssertionError(f"targets and candidates in {answer}")
            answer["targets"] = [[*row[:3], row[3].replace(VCALL_NO_END, ""), row[4]]
                                 for row in answer["targets"] + answer["candidates"]]
            for key in VCALL_KEYS:
                del answer[key]
            for one in answer["alternatives"]:
                if "module" not in one or one["type"] is None and one["module"] is not None:
                    raise AssertionError(f"wrong module in {one}")
                del one["module"]
        for document in documents:
            for answer in document:
                if "error" in answer:
                    answer["error"] = ""
                    continue
                for one in (answer, *answer["alternatives"]):
                    if not one.pop("steps"):
                        raise AssertionError(f"no steps in {answer}")
                    one.pop("origin", None)
                    one.pop("assumptions", None)
        original, shown = ((status, json.dumps(document), stderr) for (status, _, stderr), document
                           in zip((original, result), documents))
    if tuple(levels) != case.candidate:
        raise AssertionError(f"levels {levels}, expected {case.candidate}\n{result[1]}")
    return original, shown, ["levels of evidence"]


def incomplete_caveat(case, result):
    """The candidate result with the status and the stderr of the reference,
    and the caveat applied. Both must be those that the case says."""
    status, stdout, stderr = result
    if (status, stderr) != (case.candidate_status, case.candidate_stderr):
        raise AssertionError(f"status {status}, expected {case.candidate_status}\n{stderr}")
    return (case.status, stdout, ""), [f"status {status}: {stderr.rstrip()}"]


def observe(case, result, *, reference=False):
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
    if empty and not (case.thunk_prefix and all(line.startswith("f+ thunk.") for line in empty.splitlines())):
        raise AssertionError(f"unexpected output on the other stream\n{empty}")
    for token in case.evidence:
        alternatives = (token,) if isinstance(token, str) else token
        if not any(re.search(rf"(?<![\w-]){re.escape(part)}(?![\w-])", stream, re.I) for part in alternatives):
            raise AssertionError(f"missing {token!r} in output\n{stream}")
    if "Traceback (most recent call last)" in stderr and not (reference and case.reference_traceback):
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
    strings = "strings fixture oracle"
    if strings in results:
        assert output(strings).splitlines() == [
            f"ansi\t{fixtures.LITERAL!r}",
            "resourcestring\t-\t'Order saved'",
            "resourcestring\t@Uorders@SInvalidOrder\t'Invalid order %s'",
        ]
    string_ref = "str literal and resource"
    if string_ref in results:
        text = output(string_ref)
        assert f"{fixtures.LITERAL!r} (cp1252, AnsiString literal) at 0x" in text
        assert f"(resourcestring {fixtures.FIRST_STRING_ID}) in 'Invalid order %s'" in text
        assert "@Uorders@SInvalidOrder" in text
    flags = "flags whole"
    if flags in results:
        text = output(flags)
        thunk = fixtures.IMAGE_BASE + fixtures.TEXT_RVA + fixtures.THUNK
        assert f"f+ thunk.Dialogs_ShowMessage_qqrx17System_AnsiString 6 @ 0x{thunk:08x}" in text
        assert "f+ str.Pedido___cancelado 18 @ 0x" in text
    for name, expected in {
        "strings exact lines": [
            "ansi\t'Audit literal'",
            "ansi\t'Internal block literal'",
            "ansi\t'\\x07'",
            "pchar\t'kernel32.dll'",
            "pwidechar\t'Software\\\\Audit\\\\Key'",
        ],
        "strings without relocations": [
            "resourcestring\t-\t'Invalid order %s'",
            "resourcestring\t-\t'Order saved'",
        ],
        "strings every language": [
            f"ansi\t{fixtures.LITERAL!r}",
            "resourcestring\t-\t'Invalid order %s'",
            "resourcestring\t-\t'Order saved'",
            "resourcestring\t-\t'Pedido inválido %s'",
            "resourcestring\t-\t'Pedido salvo'",
        ],
    }.items():
        if name in results:
            assert output(name).splitlines() == expected
    wide = "dfm PE32+"
    if wide in results:
        forms64 = json.loads(output(wide))
        assert [f["class"] for f in forms64] == ["TFGhost", "TFOrderEdit"]
        assert forms64[1]["props"]["Caption"] == fixtures.CAPTION
    forms = "dfm json stripped"
    if forms in results:
        edit = next(x for x in json.loads(output(forms)) if x["class"] == "TFOrderEdit")
        assert edit["props"]["Caption"] == fixtures.CAPTION
        assert "Left" not in edit["props"]
        assert edit["props"]["Columns"] == [{"index": None, "props": {"Title": "Customer"}}]
    fingerprints = ("fingerprint depth", "fingerprint relocated")
    if all(name in results for name in fingerprints):
        a, b = (output(name).split()[0] for name in fingerprints)
        # CallsThree calls a, b and a again, each `mov eax, N; ret`, at depth 1.
        def digest(lines, domain):
            text = "\n".join(([domain] if domain else []) + lines)
            return hashlib.sha256(text.encode()).hexdigest()

        def calls_three(domain):
            callee = [digest([f"mov eax, {n}", "ret "], domain) for n in (1, 2)]
            body = ["push ebp", "mov ebp, esp", *(f"call function {callee[n]}" for n in (0, 1, 0)),
                    "pop ebp", "ret "]
            return digest(body, domain)

        expected = (calls_three(None), "v2:" + calls_three("bpl-xref fingerprint v2"))
        assert expected[0] == "3041fe62678b22f3b7cefcf1e5e8c6978acede089c352e33f70f2db1bce05285"
        assert a == b and a in expected, (a, b)
    damaged = "dfm malformed payload"
    if damaged in results:
        first, second = json.loads(output(damaged))
        assert first["resource"] == "TFGHOST" and first["error"]
        assert second["resource"] == "TFORDEREDIT"
    event = "dfm custom event"
    if event in results:
        assert "Orders.BeforePost = OrdersBeforePost" in output(event)
        assert "IndexType" not in output(event)
    package_events = "dfm events package"
    if package_events in results:
        text = output(package_events)
        assert (f"    0x{fixtures.VA_SAVE:08x} "
                "@Uorders@TFOrderEdit@BtnSaveClick$qqrp14System@TObject") in text
        assert f"    0x{fixtures.VA_CANCEL:08x} TFOrderEdit.BtnCancelClick (published)" in text
        assert f"    0x{fixtures.VA_SHOW:08x} TFBaseEdit.FormShow (published)" in text
        assert "no method with that name and no VMT for TFGhost" in text
    exec_events = "dfm event in executable"
    if exec_events in results:
        text = output(exec_events)
        assert f"    0x{fixtures.VA_SAVE:08x} TFOrderEdit.BtnSaveClick (published)" in text
        assert f"    0x{fixtures.VA_SHOW:08x} TFBaseEdit.FormShow (published)" in text
        assert "not in this file, TFBaseEdit inherits from @Forms@TForm@ in vcl70.bpl" in text
    flag_errors = ("flags missing end", "flags reversed range", "flags invalid hex")
    if all(name in results for name in flag_errors):
        messages = {results[name][2].strip().splitlines()[-1] for name in flag_errors}
        assert len(messages) == len(flag_errors), "flags errors need distinct diagnostics"
    for case in cases:
        if case.name not in results:
            continue
        if case.mode == "text":
            for expected in case.evidence:
                assert expected in output(case.name), (case.name, expected)
        if case.name == "vcall interface dispatch":
            base, derived, stub = map(int, case.evidence)
            observation, = json.loads(output(case.name))
            targets = {(target[0], target[2], target[3]) for target in observation["targets"]}
            dispatch = "interface, VMT +0x0 of TBase"
            assert (base, "TBase", dispatch) in targets
            assert (derived, "TSub", dispatch) in targets
            assert all(target[0] != stub for target in targets)
        if case.no_capstone:
            token = "nearest prologue" if case.args[0] == "str" else "without capstone"
            assert token in output(case.name)


def check(candidate=None, select=(), report=None, pending=None):
    """Run the contracts and return how many passed.

    `pending` receives the names of the cases of commands in PORTABLE that the
    candidate does not have yet. Their reference still runs.
    """
    reference = [sys.executable, fixtures.BPL_XREF]
    with tempfile.TemporaryDirectory(prefix="bpl-contract-") as directory:
        root = Path(directory)
        cases = [c for c in corpus(root) if not select or (c.args and c.args[0] in select)]
        missing = set()
        if candidate is not None:
            missing = {cmd for cmd in PORTABLE if (not select or cmd in select)
                       and not supports([candidate], cmd, root)}
        results, observations, waiting = {}, [], []
        for case in cases:
            try:
                original = run(reference, case, root)
                expected = observe(case, original, reference=True)
                candidate_result = None
                caveats = []
                is_pending = bool(case.args) and case.args[0] in missing
                if is_pending:
                    waiting.append(case.name)
                    result = original
                elif candidate is not None and not case.no_capstone and not case.reference_only:
                    result = run([candidate], case, root)
                    candidate_result = result
                    if case.args[0] == "fingerprint" and case.mode == "text":
                        # The candidate prints version 2 digests.
                        original = fingerprint_v2(case, root)
                        expected = observe(case, original, reference=True)
                    if case.args[0] == "vcall" and case.mode in ("text", "json"):
                        original, result, caveats = vcall_forms(case, original, result)
                        expected = observe(case, original, reference=True)
                    if case.args[0] == "str":
                        result, caveats = str_caveats(case, result)
                    elif case.args[0] == "calls":
                        result, caveats = calls_caveats(case, result)
                    elif case.args[0] == "case" and case.mode == "text":
                        result, caveats = case_caveats(case, result)
                    if case.candidate_status is not None:
                        result, caveats = incomplete_caveat(case, result)
                    if observe(case, result) != expected:
                        raise AssertionError(f"reference {original!r}\ncandidate {result!r}")
                else:
                    result = original
                results[case.name] = result
                if report is not None:
                    observations.append({
                        "name": case.name, "mode": case.mode,
                        "args": [normalize_paths(a, root) for a in case.args],
                        "reference": (original[0], *(normalize_paths(v, root) for v in original[1:])),
                        "candidate": None if candidate_result is None else (
                            candidate_result[0], *(normalize_paths(v, root) for v in candidate_result[1:])),
                        "caveats": caveats,
                        "pending": is_pending,
                    })
            except (AssertionError, ValueError) as e:
                raise AssertionError(f"{case.name} failed\n{e}") from e
        if pending is not None:
            pending.extend(waiting)
        independent(cases, results)
        if report is not None:
            versions = {}
            for package in ("pefile", "capstone", "xxhash", "pycryptodome"):
                try:
                    versions[package] = metadata.version(package)
                except metadata.PackageNotFoundError:
                    versions[package] = None
            try:
                import capstone
            except (ImportError, OSError):
                runtime = None
            else:
                runtime = {"module_version": capstone.__version__, "abi": capstone.cs_version()}

            inputs = {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                      for p in sorted(root.iterdir()) if p.is_file()}
            data = {"python": sys.version, "distribution_versions": versions, "capstone_runtime": runtime,
                    "inputs_sha256": inputs, "pending": waiting, "cases": observations}
            report.write_text(json.dumps(data, ensure_ascii=True, indent=2) + "\n", encoding="utf-8")
        return len(cases) - len(waiting)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate", type=Path)
    parser.add_argument("--select", choices=COMMANDS, action="append", default=[])
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    candidate = args.candidate.resolve(strict=True) if args.candidate else None
    pending = []
    count = check(candidate, args.select, args.report, pending)
    print(f"{count} bpl-xref CLI contracts passed")
    if pending:
        print(f"{len(pending)} bpl-xref CLI contracts pending in the candidate")


if __name__ == "__main__":
    main()
