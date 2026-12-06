#!/usr/bin/env python3
"""Fetch the Unreal Engine fixtures that tests/test_ue_data.py reads, from the commits in
manifest.json.

Each file comes from https://raw.githubusercontent.com at the commit the manifest gives and is
written only when its SHA-256 matches. With --check it reads the files already here and fetches
nothing. Neither the tests nor the CI run it. Run it as

    python3 tests/fixtures/ue/fetch_fixtures.py [--check]
"""
import hashlib
import json
import sys
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main(check):
    manifest = json.loads((HERE / "manifest.json").read_text(encoding="utf-8"))
    failed = 0
    for entry in manifest["files"]:
        dest = (HERE / entry["file"]).resolve()
        if HERE not in dest.parents:
            sys.exit(f"{entry['file']}: outside {HERE}")
        if check:
            if not dest.exists():
                print(f"{entry['file']}: missing", file=sys.stderr)
                failed += 1
                continue
            data = dest.read_bytes()
        else:
            repository = manifest["sources"][entry["source"]].removeprefix("https://github.com/")
            url = f"https://raw.githubusercontent.com/{repository}/{entry['commit']}/{entry['path']}"
            with urllib.request.urlopen(url) as response:
                data = response.read()
        if hashlib.sha256(data).hexdigest() != entry["sha256"]:
            print(f"{entry['file']}: SHA-256 differs from the manifest", file=sys.stderr)
            failed += 1
            continue
        if not check:
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
    print(f"{len(manifest['files']) - failed} of {len(manifest['files'])} files match the manifest")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main("--check" in sys.argv[1:]))
