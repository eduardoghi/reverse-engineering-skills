#!/usr/bin/env python3
"""Compile the operand fixtures with the official Windows HSP 3.6 compiler under Wine."""

import argparse
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

from make_fixtures import HERE, RELEASES, file_info, run, unpack_sdk

DIRECTORY = HERE / "disasm-operands"
VERSION = "3.6"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives", type=Path, help="directory containing the official HSP 3.6 ZIP file")
    parser.add_argument("--output", type=Path, default=DIRECTORY)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    original = json.loads((HERE / "manifest.json").read_text(encoding="utf-8"))
    sources = sorted(DIRECTORY.glob("*.hsp"))
    manifest = {
        "wine": subprocess.check_output(["wine", "--version"], text=True).strip(),
        "release": VERSION,
        "inputs": {path.name: file_info(path.read_bytes()) for path in sources},
        "fixtures": {},
    }
    with tempfile.TemporaryDirectory(prefix="hsp-operands-") as directory:
        root = Path(directory)
        env = dict(os.environ, WINEPREFIX=str(root / "wine"), WINEDEBUG="-all")
        folder, _, digest = RELEASES[VERSION]
        work = unpack_sdk(args.archives / original["releases"][VERSION]["zip"]["name"], folder, digest, root)
        for path in sources:
            shutil.copyfile(path, work / path.name)
            name = f"{path.stem}.ax"
            run(env, work, "hspcmp.exe", f"-o{name}", path.name)
            data = (work / name).read_bytes()
            if not data.startswith(b"HSP3"):
                raise ValueError(f"Invalid fixture header in {name}")
            (args.output / name).write_bytes(data)
            manifest["fixtures"][name] = {**file_info(data), "source": path.name}
    (args.output / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
