#!/usr/bin/env python3
"""Generate the hsp-unpack corpus with the official Windows HSP tools under Wine."""

import argparse
import hashlib
import json
import lzma
import os
import shutil
import subprocess
import tempfile
import zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
RELEASES = {
    "3.51": (
        "hsp351p", "https://www.onionsoft.net/hsp/file/hsp351p.zip",
        "76882cee1f146583c47bbf1a738aaad03b94c92200be30069c46ffaede5dfd5c",
    ),
    "3.6": (
        "hsp36", "https://www.onionsoft.net/hsp/file/hsp36.zip",
        "4c6f452644f0b9af362cb91582d150509c4f72f6f09cf0a0aa173fc447cf5231",
    ),
    "3.7": (
        "hsp37", "https://www.onionsoft.net/wp/download/113/",
        "77915041e1c78b42169dcdbe2ef35648555d34a2f608f94fb2aa46f96f864110",
    ),
}
TOOLS = ("hspcmp.exe", "hspcmp.dll", "hsp3cl.exe", "hsprt")
SOURCES = ("fixture.hsp", "fixture37.hsp", "pack.hsp", "pack_plain.hsp")
LICENSE = "doclib/HSPLicense.txt"


def file_info(data):
    return {"size": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def unpack_sdk(path, folder, digest, work):
    if file_info(path.read_bytes())["sha256"] != digest:
        raise ValueError(f"Wrong SHA-256 for {path}")
    with zipfile.ZipFile(path) as archive:
        for member in archive.infolist():
            root, _, relative = member.filename.partition("/")
            if root != folder or member.is_dir():
                continue
            if relative in (*TOOLS, LICENSE) or relative.startswith("common/"):
                archive.extract(member, work)
    return work / folder


def run(env, work, *args):
    result = subprocess.run(["wine", *args], env=env, cwd=work, capture_output=True, timeout=120)
    if result.returncode:
        log = (result.stdout + result.stderr).decode("cp932", errors="replace")
        raise RuntimeError(f"{' '.join(args)} failed with status {result.returncode}\n{log}")


def trim(executable, runtime, magic):
    """Keep the patched startup parameters and the complete archive at their original offsets."""
    header = runtime.index(b"HSPHED~~")
    end = header + 36
    overlay = executable[len(runtime):]
    startup = executable[header:end]
    if (executable[:header] != runtime[:header] or executable[end:len(runtime)] != runtime[end:]
            or not overlay.startswith(magic) or startup[:9] != bytes(9)
            or int(startup[9:].split(b"\0", 1)[0]) + 0x10000 != len(runtime)
            or startup[19:32:3] != b"xydsk"):
        raise ValueError("Unexpected HSP executable layout")
    trimmed = bytes(header) + startup + bytes(len(runtime) - end) + overlay
    return lzma.compress(trimmed), {
        "original": file_info(executable),
        "startup_offset": header,
        "startup": file_info(startup),
        "overlay_offset": len(runtime),
        "overlay": file_info(overlay),
    }


def build(version, work, env, output):
    for name in SOURCES:
        shutil.copyfile(HERE / name, work / name)
    shutil.copytree(HERE / "src", work, dirs_exist_ok=True)
    shutil.copyfile(HERE / ("fixture37.hsp" if version == "3.7" else "fixture.hsp"), work / "input.hsp")

    run(env, work, "hspcmp.exe", "-orelease.ax", "input.hsp")
    run(env, work, "hspcmp.exe", "-d", "-odebug.ax", "input.hsp")
    run(env, work, "hspcmp.exe", "-opack.ax", "pack.hsp")
    run(env, work, "hsp3cl.exe", "pack.ax")
    if version == "3.7":
        shutil.copyfile(work / "plain.packlist", work / "packfile")
        run(env, work, "hspcmp.exe", "-opack_plain.ax", "pack_plain.hsp")
        run(env, work, "hsp3cl.exe", "pack_plain.ax")

    magic = b"DPM2" if version == "3.7" else b"DPMX"
    runtime = (work / "hsprt").read_bytes()
    files = {}
    for name in ("release.ax", "debug.ax", "start.ax"):
        data = (work / name).read_bytes()
        if not data.startswith(b"HSP3"):
            raise ValueError(f"Unexpected AX header in {name}")
        files[name] = data
    if files["start.ax"] == files["release.ax"]:
        del files["start.ax"]
    for name in ("standalone.dpm", "plainpack.dpm") if version == "3.7" else ("standalone.dpm",):
        files[name] = (work / name).read_bytes()
        if not files[name].startswith(magic):
            raise ValueError(f"Unexpected archive header in {name}")

    files["trimmed.xz"], layout = trim((work / "fixture.exe").read_bytes(), runtime, magic)
    (output / "licenses").mkdir(exist_ok=True)
    files[f"licenses/{version}-HSPLicense.txt"] = (work / LICENSE).read_bytes()
    artifacts = {}
    for name, data in files.items():
        filename = name if name.startswith("licenses/") else f"{version}-{name}"
        (output / filename).write_bytes(data)
        artifacts[filename] = file_info(data)

    return {
        "sdk_files": {name: file_info((work / name).read_bytes()) for name in TOOLS},
        "format": magic.decode("ascii"),
        "packed_script": f"{version}-{'start.ax' if 'start.ax' in files else 'release.ax'}",
        "executable_layout": layout,
        "artifacts": artifacts,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives", type=Path, help="directory containing the three official ZIP files")
    parser.add_argument("--output", type=Path, default=HERE, help="directory for fixtures and manifest")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    inputs = [*(HERE / source for source in SOURCES), *sorted((HERE / "src").rglob("*"))]
    manifest = {
        "wine": subprocess.check_output(["wine", "--version"], text=True).strip(),
        "inputs": {str(path.relative_to(HERE)): file_info(path.read_bytes()) for path in inputs if path.is_file()},
        "releases": {},
    }
    with tempfile.TemporaryDirectory(prefix="hsp-fixtures-") as directory:
        root = Path(directory)
        env = dict(os.environ, WINEPREFIX=str(root / "wine"), WINEDEBUG="-all")
        for version, (folder, url, digest) in RELEASES.items():
            filename = f"{folder if version != '3.7' else 'hsp37le'}.zip"
            work = unpack_sdk(args.archives / filename, folder, digest, root)
            manifest["releases"][version] = {
                "zip": {"name": filename, "url": url, "sha256": digest},
                **build(version, work, env, args.output),
            }
    (args.output / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
