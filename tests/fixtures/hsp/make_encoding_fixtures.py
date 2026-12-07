#!/usr/bin/env python3
"""Generate AX encoding samples with the official Windows HSP tools under Wine."""

import argparse
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

from make_fixtures import HERE, RELEASES, file_info, run, unpack_sdk

DIRECTORY = HERE / "encoding"
VARIANTS = {
    "utf8-unmarked": ["-i", "unmarked.hsp"],
    "utf8-marked": ["-i", "runtime.hsp"],
    "utf8-runtime-name": ["-i", "runtime-name.hsp"],
    "cp932-runtime-name": ["cp932-runtime.hsp"],
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives", type=Path, help="directory containing the three official ZIP files")
    parser.add_argument("--output", type=Path, default=DIRECTORY)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    original = json.loads((HERE / "manifest.json").read_text(encoding="utf-8"))
    sources = sorted(DIRECTORY.glob("*.hsp"))
    manifest = {
        "wine": subprocess.check_output(["wine", "--version"], text=True).strip(),
        "inputs": {path.name: file_info(path.read_bytes()) for path in sources},
        "fixtures": {},
    }
    with tempfile.TemporaryDirectory(prefix="hsp-encoding-") as directory:
        root = Path(directory)
        env = dict(os.environ, WINEPREFIX=str(root / "wine"), WINEDEBUG="-all")
        for version, (folder, _, digest) in RELEASES.items():
            release = original["releases"][version]
            work = unpack_sdk(args.archives / release["zip"]["name"], folder, digest, root)
            for path in sources:
                shutil.copyfile(path, work / path.name)
            for variant, options in VARIANTS.items():
                # HSP 3.7 needs #cmpopt utf8 to preserve these UTF-8 strings.
                if version == "3.7" and variant == "utf8-runtime-name":
                    continue
                name = f"{version}-{variant}.ax"
                command = ["hspcmp.exe", f"-o{name}", *options]
                run(env, work, *command)
                data = (work / name).read_bytes()
                (args.output / name).write_bytes(data)
                manifest["fixtures"][name] = {
                    **file_info(data),
                    "release": version,
                    "command": command,
                }
    (args.output / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
