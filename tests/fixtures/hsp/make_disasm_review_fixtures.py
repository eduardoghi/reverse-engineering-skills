#!/usr/bin/env python3
"""Build mixed-encoding, DPMX startup and HGIMG4 fixtures under Wine."""

import argparse
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

from make_fixtures import HERE, RELEASES, file_info, run, unpack_sdk

DIRECTORY = HERE / "disasm-review"


def save(work, out, files, source, destination):
    data = (work / source).read_bytes()
    (out / destination).write_bytes(data)
    files[destination] = file_info(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives", type=Path, help="directory containing the three official ZIP files")
    parser.add_argument("--output", type=Path, default=DIRECTORY)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    original = json.loads((HERE / "manifest.json").read_text(encoding="utf-8"))
    sources = sorted([*DIRECTORY.glob("*.hsp"), *DIRECTORY.glob("*.packlist")])
    mixed_cp932 = (DIRECTORY / "mixed.hsp").read_text(encoding="utf-8").encode("cp932")
    inputs = {path.name: file_info(path.read_bytes()) for path in sources}
    inputs["../pack_plain.hsp"] = file_info((HERE / "pack_plain.hsp").read_bytes())
    files = {}
    with tempfile.TemporaryDirectory(prefix="hsp-disasm-review-") as directory:
        root = Path(directory)
        locale = root / "locale"
        locale.mkdir()
        subprocess.run(["localedef", "-i", "ja_JP", "-f", "UTF-8", str(locale / "ja_JP.UTF-8")], check=True)
        env = dict(os.environ, WINEPREFIX=str(root / "wine"), WINEDEBUG="-all",
                   LOCPATH=str(locale), LC_ALL="ja_JP.UTF-8")
        for version, (folder, _, digest) in RELEASES.items():
            sdk = original["releases"][version]
            work = unpack_sdk(args.archives / sdk["zip"]["name"], folder, digest, root)
            for path in sources:
                shutil.copyfile(path, work / path.name)
            (work / "mixed-cp932.hsp").write_bytes(mixed_cp932)
            run(env, work, "hspcmp.exe", "-omixed-cp932.ax", "mixed-cp932.hsp")
            save(work, args.output, files, "mixed-cp932.ax", f"{version}-mixed-cp932.ax")
            run(env, work, "hspcmp.exe", "-i", "-omixed-utf8.ax", "mixed.hsp")
            save(work, args.output, files, "mixed-utf8.ax", f"{version}-mixed-utf8.ax")
            if version == "3.6":
                shutil.copyfile(HERE / "pack_plain.hsp", work / "pack_plain.hsp")
                run(env, work, "hspcmp.exe", "-oextra.ax", "extra.hsp")
                run(env, work, "hspcmp.exe", "-ostart.ax", "main.hsp")
                run(env, work, "hspcmp.exe", "-opack_plain.ax", "pack_plain.hsp")
                for variant in ("start", "extra"):
                    shutil.copyfile(work / f"{variant}.packlist", work / "packfile")
                    run(env, work, "hsp3cl.exe", "pack_plain.ax")
                    save(work, args.output, files, "plainpack.dpm", f"{variant}.dpm")
            elif version == "3.7":
                run(env, work, "hspcmp.exe", "-ohgimg4.ax", "hgimg4.hsp")
                save(work, args.output, files, "hgimg4.ax", "hgimg4.ax")
    manifest = {
        "wine": subprocess.check_output(["wine", "--version"], text=True).strip(),
        "inputs": inputs,
        "generated_cp932_input": file_info(mixed_cp932),
        "fixtures": files,
    }
    (args.output / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
