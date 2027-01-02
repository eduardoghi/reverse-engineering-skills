"""Wall time of one call through each way of starting a tool on Windows."""
import hashlib
import json
import lzma
import os
import random
import shutil
import statistics
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TOOLS = ("ue-locres", "ue-save", "nsis-script", "inno-unpack")
ROUNDS, WARMUP = 120, 5
VARIANTS = ("exe", "entry", "oldcmd", "today", "python")


def xz(path):
    return lzma.decompress(path.read_bytes())


def inputs(folder):
    sys.path.insert(0, str(ROOT / "tests"))
    import test_nsis_script
    fixtures = ROOT / "tests" / "fixtures"
    locres = folder / "MainGame.locres"
    shutil.copyfile(fixtures / "ue/locres/ue4.27/MainGame/en/MainGame.locres", locres)
    save = folder / "Slot1.sav"
    shutil.copyfile(fixtures / "ue/saves/Slot1.sav", save)
    nsis = folder / "nsis-setup.exe"
    nsis.write_bytes(test_nsis_script.code("deflate", False, section=2072) + xz(fixtures / "nsis/3.13-zlib.trimmed.xz")[512:])
    inno = folder / "inno-setup.bin"
    inno.write_bytes(xz(fixtures / "inno/7.1.1-base.trimmed.xz"))
    for path in (locres, save, nsis, inno):
        print(f"INPUT\t{path.name}\t{path.stat().st_size}")
    return {"ue-locres": [str(locres)], "ue-save": ["props", str(save)], "nsis-script": [str(nsis)],
            "inno-unpack": ["info", str(inno)]}


def main():
    release, work = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
    shutil.rmtree(work, ignore_errors=True)
    today = work / "today" / "bin"
    today.mkdir(parents=True)
    (work / "temp").mkdir()
    assert not (release / ".git").exists() and (release / "bin/native/release.json").is_file()
    shutil.copyfile(ROOT / "lab/oldcmd/launch.cmd", release / "src/native/launch.cmd")
    for tool in TOOLS:
        shutil.copyfile(ROOT / "lab/oldcmd" / f"{tool}.cmd", release / "bin" / f"{tool}.cmd")
        shutil.copyfile(release / "bin" / f"{tool}.exe", today / f"{tool}.exe")
        (today / tool).write_bytes((ROOT / "lab/today" / tool).read_bytes().replace(b"\r\n", b"\n"))
    files = inputs(work)

    system = os.environ["SystemRoot"]
    env = {name: os.environ[name] for name in ("SystemRoot", "SystemDrive", "ComSpec", "PATHEXT", "NUMBER_OF_PROCESSORS",
                                               "PROCESSOR_ARCHITECTURE", "USERPROFILE", "LOCALAPPDATA") if name in os.environ}
    env["PATH"] = os.pathsep.join((str(Path(sys.executable).parent), system + r"\System32", system))
    env["TEMP"] = env["TMP"] = str(work / "temp")

    def command(tool, variant):
        return {"exe": [str(release / "bin/native/windows-amd64" / f"{tool}.exe")],
                "entry": [str(release / "bin" / f"{tool}.exe")],
                "oldcmd": [str(release / "bin" / f"{tool}.cmd")],
                "today": [str(today / f"{tool}.exe")],
                "python": [sys.executable, str(today / tool)]}[variant]

    def call(argv):
        return subprocess.run(argv, capture_output=True, env=env, cwd=work, timeout=60)

    cases = {}
    for tool in TOOLS:
        for load in ("version", "file"):
            for variant in VARIANTS:
                args = files[tool]
                if load == "version":
                    args = ["--version"]
                    if call(command(tool, variant) + args).returncode:
                        args = ["--help"]
                argv = command(tool, variant) + args
                result = call(argv)
                out = result.stdout.replace(b"\r\n", b"\n")
                shown = args[0] if load == "version" else "file"
                print(f"CHECK\t{tool}\t{load}\t{variant}\t{shown}\tstatus {result.returncode}\t{len(out)} bytes\t"
                      f"{hashlib.sha256(out).hexdigest()[:12]}\t{result.stderr[:200]!r}")
                assert result.returncode == 0 and out, (tool, load, variant)
                cases[tool, load, variant] = argv

    samples = {key: [] for key in cases}
    order, chooser = list(cases), random.Random(20270102)
    for number in range(WARMUP + ROUNDS):
        chooser.shuffle(order)
        for key in order:
            start = time.perf_counter_ns()
            result = subprocess.run(cases[key], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, env=env, cwd=work, timeout=60)
            spent = (time.perf_counter_ns() - start) / 1e6
            assert result.returncode == 0, key
            if number >= WARMUP:
                samples[key].append(spent)

    def row(values):
        ranked = sorted(values)
        return f"{ranked[0]:.2f}\t{statistics.median(ranked):.2f}\t{ranked[int(0.9 * (len(ranked) - 1))]:.2f}"

    print(f"TABLE\ttool\tload\tvariant\tmin\tmedian\tp90\t(ms, {ROUNDS} rounds)")
    for key in cases:
        print("TABLE\t" + "\t".join(key) + "\t" + row(samples[key]))
    print("DIFF\ttool\tload\tpair\tmin\tmedian\tp90\t(ms, difference within each round)")
    for tool in TOOLS:
        for load in ("version", "file"):
            for one, other in (("entry", "exe"), ("oldcmd", "exe"), ("oldcmd", "entry"), ("today", "entry"), ("today", "python")):
                diff = [a - b for a, b in zip(samples[tool, load, one], samples[tool, load, other])]
                print(f"DIFF\t{tool}\t{load}\t{one}-{other}\t{row(diff)}")
    for key, values in samples.items():
        print("RAW\t" + "\t".join(key) + "\t" + ",".join(f"{value:.2f}" for value in values))


main()
