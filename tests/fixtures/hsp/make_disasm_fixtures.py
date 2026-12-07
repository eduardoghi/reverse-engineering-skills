#!/usr/bin/env python3
"""Generate bytecode fixtures with the official Windows HSP tools under Wine."""

import argparse
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

from make_fixtures import HERE, RELEASES, file_info, run, unpack_sdk

DIRECTORY = HERE / "disasm"
SOURCES = {"3.51": "flow.hsp", "3.6": "flow36.hsp", "3.7": "flow37.hsp"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives", type=Path, help="directory containing the three official ZIP files")
    parser.add_argument("--output", type=Path, default=DIRECTORY)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    original = json.loads((HERE / "manifest.json").read_text(encoding="utf-8"))
    inputs = [*(DIRECTORY / name for name in SOURCES.values()), HERE / "pack.hsp"]
    manifest = {
        "wine": subprocess.check_output(["wine", "--version"], text=True).strip(),
        "inputs": {path.name: file_info(path.read_bytes()) for path in inputs},
        "fixtures": {},
    }
    with tempfile.TemporaryDirectory(prefix="hsp-disasm-") as directory:
        root = Path(directory)
        env = dict(os.environ, WINEPREFIX=str(root / "wine"), WINEDEBUG="-all")
        for version, source in SOURCES.items():
            folder, _, digest = RELEASES[version]
            sdk = original["releases"][version]
            work = unpack_sdk(args.archives / sdk["zip"]["name"], folder, digest, root)
            for path in inputs:
                shutil.copyfile(path, work / path.name)
            shutil.copyfile(work / source, work / "input.hsp")

            name = f"{version}-flow.ax"
            run(env, work, "hspcmp.exe", f"-o{name}", "input.hsp")
            outputs = {"ax": name}
            if version == "3.6":
                run(env, work, "hspcmp.exe", "-opack.ax", "pack.hsp")
                run(env, work, "hsp3cl.exe", "pack.ax")
                if (work / "start.ax").read_bytes() != (work / name).read_bytes():
                    raise ValueError("The packed AX differs from the standalone AX")
                shutil.copyfile(work / "standalone.dpm", work / f"{version}-flow.dpm")
                outputs["dpm"] = f"{version}-flow.dpm"

            for kind, filename in outputs.items():
                data = (work / filename).read_bytes()
                if not data.startswith(b"HSP3" if kind == "ax" else b"DPMX"):
                    raise ValueError(f"Invalid fixture header in {filename}")
                (args.output / filename).write_bytes(data)
                manifest["fixtures"][filename] = {**file_info(data), "release": version, "source": source}

    (args.output / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
