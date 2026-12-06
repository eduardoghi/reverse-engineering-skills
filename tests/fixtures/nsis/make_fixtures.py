#!/usr/bin/env python3
"""Build the NSIS fixtures that tests/test_nsis_script.py reads, with the official compilers.

Each fixture is fixture.nsi compiled with the defines of its variant. NSIS 3.13 is compiled with a
makensis built here from the official source, with the stubs of the official zip, and every 3.13
fixture is compiled again with the makensis.exe of that zip under Wine, which has to give the same
bytes. NSIS 3.0 is compiled with its official makensis.exe under Wine. The stub before the first
header, the program that runs the installer, is set to zero, which takes out every byte of NSIS
code, and the result is compressed with xz. manifest.json records where each compiler came from and
the SHA-256 of every input and output. README.md says why these files may be kept here.

It doesn't use bin/nsis-script. In each build the first signature of a first header has to be the
one of the installer, without the uninstaller flag, at a multiple of 512, and declare the size of
everything from there to the end, and the file has to end with the CRC32 that NSIS computes over it
after its first 512 bytes. The data of the uninstaller holds a first header of its own further on.

Needs a C++ compiler, the zlib headers, Wine and, the first time, network access. The downloads,
the build of makensis and the Wine prefix go to NSIS_FIXTURES_CACHE, by default
~/.cache/nsis-fixtures. Run it as

    python3 tests/fixtures/nsis/make_fixtures.py [fixture ...]
"""
import hashlib
import json
import lzma
import os
import shutil
import struct
import subprocess
import sys
import tarfile
import urllib.request
import zipfile
import zlib
from pathlib import Path

HERE = Path(__file__).resolve().parent
CACHE = Path(os.environ.get("NSIS_FIXTURES_CACHE", Path.home() / ".cache" / "nsis-fixtures"))
SIGNATURE = b"\xef\xbe\xad\xdeNullsoftInst"
FH_FLAGS_UNINSTALL = 1
SCONS = "scons==4.11.1"
# NSIS keeps the time of each file it extracts, in UTC, so the copies of src get this time.
FILE_TIME = 1796515200  # 2026-12-06 00:00:00 UTC

SOURCEFORGE = "https://downloads.sourceforge.net/project/nsis/NSIS%203"
RELEASES = {
    "3.13": {
        "source": (f"{SOURCEFORGE}/3.13/nsis-3.13-src.tar.bz2",
                   "a8ffe024602d46b6d766f9e1ce30c324ad2a24daeacd3efc2642d436a0c157ac"),
        "zip": (f"{SOURCEFORGE}/3.13/nsis-3.13.zip", "ba63dffc4410ee89193e1cb5a41989991bd77c61068da17e3156d136b7b0b3d8"),
        "defines": {"LATEST": "1"},
    },
    "3.0": {
        "zip": (f"{SOURCEFORGE}/3.0/nsis-3.0.zip", "87b1d36765bb2f6e0fe531fdd8c9282b28e86b88d1f6b61842777bb791955372"),
        "defines": {},
    },
}
VARIANTS = {
    "zlib": {"COMPRESSOR": "zlib"},
    "zlib-solid": {"COMPRESSOR": "zlib", "SOLID": "1"},
    "lzma": {"COMPRESSOR": "lzma"},
    "lzma-solid": {"COMPRESSOR": "lzma", "SOLID": "1"},
    "stored": {"STORED": "1"},
    "bzip2": {"COMPRESSOR": "bzip2"},
    "bzip2-solid": {"COMPRESSOR": "bzip2", "SOLID": "1"},
    "ansi": {"COMPRESSOR": "lzma", "SOLID": "1", "ANSI": "1"},
}
FIXTURES = [("3.13", variant) for variant in VARIANTS] + [("3.0", "lzma-solid")]


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def download(url, digest):
    path = CACHE / "downloads" / url.rsplit("/", 1)[1]
    if not path.exists():
        path.parent.mkdir(parents=True, exist_ok=True)
        with urllib.request.urlopen(url) as response:
            path.write_bytes(response.read())
    if sha256(path.read_bytes()) != digest:
        sys.exit(f"{path}: SHA-256 differs from the one this script pins")
    return path


def official(release):
    """The folder of the official zip of a release, with makensis.exe and the stubs."""
    folder = CACHE / f"dist-{release}"
    if not folder.exists():
        with zipfile.ZipFile(download(*RELEASES[release]["zip"])) as archive:
            archive.extractall(folder)
    return folder / f"nsis-{release}"


def native(release):
    """makensis built from the official source of a release, next to the data of its zip."""
    prefix = CACHE / f"inst-{release}"
    makensis = prefix / "Bin" / "makensis"
    if makensis.exists():
        return makensis
    source = CACHE / f"src-{release}"
    shutil.rmtree(source, ignore_errors=True)
    with tarfile.open(download(*RELEASES[release]["source"])) as archive:
        archive.extractall(source, filter="data")
    venv = CACHE / "venv"
    if not (venv / "bin" / "scons").exists():
        subprocess.run([sys.executable, "-m", "venv", str(venv)], check=True)
        subprocess.run([str(venv / "bin" / "pip"), "install", "-q", SCONS], check=True)
    major, minor = release.split(".")
    subprocess.run([str(venv / "bin" / "scons"), "-j4", f"VERSION={release}", f"VER_MAJOR={major}", f"VER_MINOR={minor}",
                    "VER_REVISION=0", "VER_BUILD=0", "SKIPSTUBS=all", "SKIPPLUGINS=all", "SKIPUTILS=all",
                    "SKIPMISC=all", "NSIS_CONFIG_CONST_DATA_PATH=no", f"PREFIX={prefix}", "install-compiler"],
                   cwd=next(source.iterdir()), check=True, stdout=subprocess.DEVNULL)
    # makensis finds Stubs, Include and Contrib one folder above itself.
    makensis.parent.mkdir(parents=True, exist_ok=True)
    (prefix / "makensis").rename(makensis)
    for name in ("Stubs", "Include", "Contrib"):
        shutil.copytree(official(release) / name, prefix / name)
    return makensis


def compile_with(command, work, defines, out):
    args = [f"{'/' if command[0] == 'wine' else '-'}D{key}={value}" for key, value in defines.items()]
    args.append(f"{'/' if command[0] == 'wine' else '-'}DOUTFILE={out}")
    env = dict(os.environ, WINEPREFIX=str(CACHE / "wine"), WINEDEBUG="-all")
    result = subprocess.run([*command, "/V1" if command[0] == "wine" else "-V1", *args, "fixture.nsi"],
                            cwd=work, env=env, capture_output=True, text=True, errors="replace")
    if result.returncode:
        sys.exit(f"{' '.join(command)} failed\n{result.stdout}{result.stderr}")
    return (work / out).read_bytes()


def build(release, variant):
    """The installer of a fixture, and whether the official makensis.exe gave the same bytes."""
    work = CACHE / "work" / f"{release}-{variant}"
    shutil.rmtree(work, ignore_errors=True)
    shutil.copytree(HERE / "src", work / "src")
    for path in (work / "src").iterdir():
        os.utime(path, (FILE_TIME, FILE_TIME))
    shutil.copy(HERE / "fixture.nsi", work)
    defines = dict(VARIANTS[variant], **RELEASES[release]["defines"])
    exe = ["wine", str(official(release) / "makensis.exe")]
    if "source" in RELEASES[release]:
        data = compile_with([str(native(release))], work, defines, "native.exe")
        if compile_with(exe, work, defines, "official.exe") != data:
            sys.exit(f"{release} {variant}: the native makensis and makensis.exe give different bytes")
        return data, defines, "native makensis, the same bytes as makensis.exe"
    return compile_with(exe, work, defines, "official.exe"), defines, "makensis.exe"


def trim(data):
    """The installer with zeros before the first header, after checking its layout."""
    start = data.find(SIGNATURE) - 4
    if start < 0 or struct.unpack_from("<I", data, start)[0] & FH_FLAGS_UNINSTALL:
        raise ValueError("the first signature isn't the first header of the installer")
    if start % 512:
        raise ValueError(f"the first header is at {start}, not a multiple of 512")
    declared = struct.unpack_from("<I", data, start + 24)[0]
    if declared != len(data) - start:
        raise ValueError(f"the first header declares {declared} bytes and {len(data) - start} follow")
    if zlib.crc32(data[512:-4]) != struct.unpack_from("<I", data, len(data) - 4)[0]:
        raise ValueError("the CRC32 at the end doesn't match the file")
    return bytes(start) + data[start:], start


def main(names):
    manifest_path = HERE / "manifest.json"
    manifest = json.loads(manifest_path.read_text())["fixtures"] if manifest_path.exists() else {}
    for release, variant in FIXTURES:
        name = f"{release}-{variant}"
        if names and name not in names:
            continue
        data, defines, compiler = build(release, variant)
        trimmed, start = trim(data)
        out = f"{name}.trimmed.xz"
        (HERE / out).write_bytes(lzma.compress(trimmed, preset=9 | lzma.PRESET_EXTREME))
        zip_url, zip_digest = RELEASES[release]["zip"]
        source = RELEASES[release].get("source")
        manifest[name] = {
            "file": out, "release": release, "variant": variant, "defines": defines, "compiler": compiler,
            "zip": {"url": zip_url, "sha256": zip_digest},
            "source": {"url": source[0], "sha256": source[1]} if source else None,
            "script_sha256": sha256((HERE / "fixture.nsi").read_bytes()),
            "built": {"size": len(data), "sha256": sha256(data)}, "first_header": start,
            "trimmed": {"sha256": sha256(trimmed), "xz_size": (HERE / out).stat().st_size},
        }
        print(f"{name}: {len(data)} bytes, first header at {start}, xz {(HERE / out).stat().st_size}")
        notice = ("Trimmed copies of installers that the official NSIS compilers built, for tests. The stub "
                  "before the first header is zeros, so they don't run and hold no NSIS code. README.md says "
                  "what they hold and which licenses apply.")
        manifest_path.write_text(json.dumps({"notice": notice, "fixtures": manifest}, indent=1, sort_keys=True) + "\n")


if __name__ == "__main__":
    main(set(sys.argv[1:]))
