# Releases

The plugin can be installed with its executables already built, from a second repository that only holds
releases. Users add the marketplace by the address of this repository or of the release one.

- `.claude-plugin/marketplace.json` here names one commit of the release repository, and both CLIs install
  exactly that commit. While the `source` there is `"./"`, the plugin is installed from this repository
  without executables.
- The `.claude-plugin/marketplace.json` of the release repository has the `source` `"./plugin"`, so both CLIs
  install what its `main` branch has, which only moves after the merge here.

`release.py` writes a release as one commit, and `check.py` checks the pull request that points the
marketplace at it. `.github/workflows/release.yml` runs the tests and the check on every pull request.

## Publish

1. Run it from a clean checkout of `main`, on Linux, with Go on `PATH` and with Docker, which builds the tools in Rust
   and the program of `src/entry`. The build takes 1.2 GB of the temporary directory, which `TMPDIR` can move:

   ```sh
   git clone --bare URL ../dist.git
   python3 src/release/release.py --version X.Y.Z --dist ../dist.git
   git -C ../dist.git push origin candidate
   ```

   The release is on the `candidate` branch, after `main`, and nobody receives it yet. If the remote still has the
   `candidate` of an abandoned release, push with `--force`.
2. Open a pull request that changes only the `sha` in `.claude-plugin/marketplace.json`, to the one that
   `release.py` printed. Both `Release` checks have to pass, and the log of `pin` shows the version and
   the source commit to compare with what `release.py` printed. `pin` takes the `sha` from `main` or
   `candidate` of the release repository, and its `marketplace.json` has to name the same marketplace and
   plugin as the one here, from `./plugin`. It also fails while `main` there has something that was never
   installed from here, unless its root only has `README.md` and `plugin/`, as a release without a marketplace
   file, which nobody can install by that address.
3. Merge it. That is the moment when users of this repository's address can update.
4. Move `main` of the release repository to the same commit, with the `sha` of the release:

   ```sh
   git -C ../dist.git push origin SHA:main
   ```

   That is the moment when users of the release repository's address can update. Never push there a release
   that wasn't merged here.

Skills and Python tools reach users only through a release too, so publish one for a change in them.

The check refuses any other change to `marketplace.json`, except the one in "Stop the releases". The maintainer
merges a refused change over the failed check, after reading it. The check runs from the pull request, so
read the diff of one that touches `.github/` or `src/release/`.

The rules of the `main` branch have to require both `Release` checks and a branch that is up to date. A pull
request that was checked before another one was merged can still merge without a conflict, and bring back a
release that was taken out or a change to `marketplace.json` that the check would refuse now.

## Version

The version is the one given to `release.py`, higher than every release before it. It goes into the
`.claude-plugin/plugin.json` of the release and into `bin/native/release.json`, beside the source commit.
The `plugin.json` in this repository doesn't decide it. Claude Code compares only the version, so a
published version is never used again for other content.

Codex names the installation directory after the version and deletes the one it replaces, which would
break the `PATH` that its users set at every release. The release has a `.codex-plugin/plugin.json`
without a version for it, so the directory is always `.../reverse-engineering-skills/local`, and only
`bin/native/release.json` there tells the version.

## Checksums

`bin/native/release.json` has the SHA-256 of each executable, with the copies of the program that starts the tools on
Windows under `launchers`, and `SHA256SUMS` the one of every file.
`release.py` prints the SHA-256 of `SHA256SUMS`, which stands for the whole release. `release.json` also names the
image that the tools in Rust were built in.

- Git checks the commit in `marketplace.json` during an installation by this repository's address.
- The `Release` check builds the source commit again with its own `release.py` and compares the whole Git
  tree, then compares the files with `SHA256SUMS` and runs the test suite on them, on Linux and Windows. Each tool
  in Rust also runs its own tests there, through its launcher and with the published executable.
- Anyone can check an installed copy with `sha256sum -c --quiet SHA256SUMS` in its directory.

A program that reads `release.json` has to ignore the fields that it doesn't know, because a later release
can have more of them.

## The build of the tools in Rust

`container.py` gives the same bytes on every machine, because all that takes part in them is pinned in it:

- `IMAGE`, a `manylinux_2_28` image by its digest, with the C compiler and the glibc 2.28 that the Linux
  executables are linked with. They run on systems with that version or a newer one.
- `ARCHIVES`, the Rust toolchain by the SHA-256 of each file. The Windows executables are linked with `rust-lld`
  and the C runtime in it, and nothing of the image is in them.
- `Cargo.lock` of each tool, for the crates.

The toolchain and the crates are downloaded in one container, and compiled in another one without a network.
`python3 src/release/container.py --out DIR TOOL` builds any tool alone, also one that the plugin doesn't run yet.
The Rust and the C runtime that are installed on the machine are never used. A crate that pins another version of
Rust is refused until `RUST`, `SERVER` and `ARCHIVES` change with it.

What a release already has doesn't depend on any of this. A new image or toolchain only counts for the next one,
because the check builds a release with the `container.py` of its own source commit.

### When something doesn't match or is gone

| What | What happens | What to do |
| --- | --- | --- |
| A file of `static.rust-lang.org` has another SHA-256 | the build stops, and shows both | Look for a proxy or a damaged download first, because a published version never changes. Don't take the new hash from the same server. `lib/rustlib/multirust-channel-manifest.toml` of a toolchain that `rustup` installed earlier has the `xz_hash` of every file |
| The image has another digest | can't happen quietly, since Docker checks the content against the digest | |
| The build is interrupted | the container ends and its files are removed | `docker ps --all` shows a container that was left, named `release-container-` |
| `static.rust-lang.org` doesn't answer | the build stops, and says so | Run it again later. Nothing of a build is kept |
| A crate has another checksum | `cargo` stops | the same, with `Cargo.lock` as the reference |
| The executables of `check.py tree` differ | the check fails and lists them | Don't merge. The machine that published isn't clean, or the build isn't reproducible |
| quay.io no longer has the image | Docker says so, and nothing is built | see below |

The digest says what the image is, whatever registry it comes from. A copy in another one serves the check of old
releases too, with `RELEASE_IMAGE_FROM=<registry>/<repository>` in the environment of `release.py` or `check.py`.
Whoever still has the image can make that copy.

Without any copy, a release can still be checked:

- The files, with `SHA256SUMS`, and the commit, by the `sha` that the marketplace pins.
- The Windows executables, by building them without the image. In a checkout of the source commit that
  `release.json` names, on Linux with a C compiler, run this and compare with the `sha256` of `release.json`:

  ```sh
  python3 src/release/container.py --windows-only --out ../again
  sha256sum ../again/windows-amd64/*
  ```

  `entry.exe` is what `release.json` lists under `launchers` with the name of each tool.

  Outside of a container `cargo` also reads a `.cargo/config.toml` in the directories above the checkout, which can
  change the bytes.

- The Linux executables, by the merged pull request that published them. Its `Release` check passed because another
  machine built the same bytes, and shows their hashes while GitHub keeps the log. They can't be built again.

In that case `check.py tree` fails for a pull request that goes back to such a release. `pin` and `suite` still
work, and the maintainer decides over the failure after these steps. For the next release, choose a newer
`manylinux_2_28` image.

## Licenses

`release.json` lists every executable with the files that have the licenses of the code linked into it, and
`release.py` refuses a listed file that the plugin doesn't have.

| Executable | Files |
| --- | --- |
| `go-inspect` | `src/go-inspect/THIRD-PARTY-NOTICES`, with the license of Go and the notices of the standard library files that came from elsewhere |
| every tool in Rust, and `src/entry` | `src/<tool>/THIRD-PARTY-NOTICES`, for its crates, and `bin/native/licenses/rust-library.html`, for the standard library, which is `COPYRIGHT-library.html` of the toolchain. `src/native/notices/rust-library-crates` has the crates of the standard library that this file leaves out |
| on Linux | `src/native/notices/gcc-runtime` and `glibc-startup` |
| on Windows | `src/native/notices/gcc-runtime` and `mingw-w64-runtime` |

After changing the toolchain or the packages that `go-inspect` uses, run `python3 src/go-inspect/notices.py`. After
changing the crates of a tool, run `python3 src/native/notices.py <tool>`. The tests fail while either is out of date.

The files in `src/native/notices/` name the objects of the C runtime and the crates of the standard library that the
executables hold, which a map of the linker shows. A new `IMAGE`, `RUST` or crate can add others. Look at the map
again after changing one of them, with `-Clink-arg=-Wl,-Map=FILE` in the flags of `rustc` on Linux and
`-Clink-arg=--Map=FILE` for Windows. No executable holds winpthreads, for example, which has a license of its own.

## Update

| | Command | Afterwards |
| --- | --- | --- |
| Claude Code | `claude plugin marketplace update reverse-engineering-skills`, then `claude plugin update reverse-engineering-skills@reverse-engineering-skills` | restart it or run `/reload-plugins` |
| Codex | `codex plugin marketplace upgrade` | start a new session |

The same commands take a copy installed from this repository to the first release. In Codex, a copy
installed while `plugin.json` had a version is in a directory named after it, and moves to `local` with the
update, so a `PATH` with the old directory has to be changed that one time.

If the release repository can't be reached, both keep the version they have, and it still runs. Claude
Code updates on the next `plugin update`. Codex reports that the marketplace is up to date from then on,
and needs `codex plugin add reverse-engineering-skills@reverse-engineering-skills`.

## Roll back

Open a pull request that sets the `sha` of the earlier release, with this line in a commit message:

```text
Rollback-to: X.Y.Z
```

The check builds the earlier release again as usual. After the merge, put the files of that release in a new
commit on `main` of the release repository, for the users of its address. `SHA` is the `sha` of the earlier
release, and `COMMIT` what `commit-tree` prints:

```sh
git clone --bare URL ../dist.git
git -C ../dist.git commit-tree -p main -m "release: back to X.Y.Z" "SHA^{tree}"
git -C ../dist.git push origin COMMIT:main
```

Users get the lower version with the update commands above, and whoever doesn't run them stays on the bad
one. The repository of releases keeps the bad commit, the source on `main` keeps the change, and the next
release needs a version higher than the bad one. `pin` refuses a release that was written before the new
commit, so write it again.

Don't rewrite the `main` branch of the release repository. Its commits are what installations fetch.

## Stop the releases

When there is no good release to go back to, such as with a bad first one, go back to installing from this
repository, without executables. The pull request only gives `.claude-plugin/marketplace.json` the content that it
had before the first release, and says which release it stops by its `sha`:

```sh
git fetch origin
git switch -c stop-releases origin/main
SHA=$(git show origin/main:.claude-plugin/marketplace.json | python3 -c 'import json, sys; print(json.load(sys.stdin)["plugins"][0]["source"]["sha"])')
FIRST=$(git log --first-parent --reverse --format=%H -G'"sha"' origin/main -- .claude-plugin/marketplace.json | head -n 1)
git checkout "$FIRST^" -- .claude-plugin/marketplace.json
git commit -m "fix(release): stop the releases" -m "Stop-releases: $SHA"
```

`pin` shows the line that it expects when the message has another one. Both checks pass, without a failed one to
merge over. Nothing is read from the release repository, so this works when it is gone or can't be trusted.

| Installed by the address of | After the merge |
| --- | --- |
| this repository | the update commands above give the files of `main` here, without executables, as before the first release, and its later changes too. `go-inspect` asks to be built, and on Windows each tool is run with its interpreter, such as `python <bin>\go-inspect`. While `.claude-plugin/plugin.json` has no version, Claude Code shows the commit in its place, and Codex keeps the directory `local`, so a `PATH` with it still works |
| the release repository | nothing changes, because that address gives what `main` there has. Publish a release with a higher version, or ask them to change the address |

To change the address:

```sh
claude plugin marketplace remove reverse-engineering-skills
claude plugin marketplace add eduardoghi/reverse-engineering-skills
claude plugin install reverse-engineering-skills@reverse-engineering-skills
codex plugin marketplace remove reverse-engineering-skills
codex plugin marketplace add eduardoghi/reverse-engineering-skills
codex plugin add reverse-engineering-skills@reverse-engineering-skills
```

The next release is published as in "Publish", with a higher version. Its pull request changes only
`marketplace.json`, to the `source` that it had before the stop, with the new `sha`. A release has to come after
the one that was stopped, so write it on a `main` that has that one. If `main` of the release repository doesn't
have it yet, move it only in your clone, with the `sha` of the stopped one:

```sh
git clone --bare URL ../dist.git
git -C ../dist.git merge-base --is-ancestor SHA main || git -C ../dist.git update-ref refs/heads/main SHA
python3 src/release/release.py --version X.Y.Z --dist ../dist.git
git -C ../dist.git push origin candidate
```

Don't replace `candidate` before that, because it can be the only branch that has the stopped release. A stopped
release can be installed again, with the line "Rollback-to: X.Y.Z" as in "Roll back".

## When the program that starts the tools is at fault

1. Publish a release with a higher version that fixes it.
2. When that can't be done in time, take the program out. Revert these, in this order:

   1. each merge that changed `src/entry` after `fe17e63a`, which brought the program in, from the newest to the oldest,
      with `git revert -m 1 <merge>`. This lists them in that order:
      `git log --first-parent --merges --format='%h %s' fe17e63a..main -- src/entry`
   2. then the commit `88cfca3d2` alone, with `git revert 88cfca3d2`.

   Don't revert `fe17e63a` itself. It also removed the `.cmd` files of `bin/`, and they would come back. Publish what is
   left only if `git ls-files 'bin/*.cmd' 'bin/*.bat'` prints nothing.

   Reverting a merge also undoes what else came with it. With the one that made the program start the tools in Rust,
   `launch.sh` again runs the Python version of a `rust-or-python` tool whose executable is missing or damaged in a
   release, on Linux and in Git Bash, and says so. The note of the release has to say it.

   What is left has no `.exe` and no `.cmd` in `bin/` itself. On Windows each tool is then run as
   `python <bin>\<tool>`, a tool in Rust as `<bin>\native\windows-amd64\<tool>.exe`, and `java-decompile` with the
   bash of Git by its whole path, as
   `& "C:\Program Files\Git\bin\bash.exe" <bin>\java-decompile`. Calling a tool by name from PowerShell 5.1 or 7
   then runs nothing and may show no error, so the note of the release has to say it too. From Git Bash a tool in Python
   runs by name only with a `python3` on `PATH`, without which the status is 127. Copy this procedure first, because the
   revert takes it out of this file. This works only while those merges and that commit are in `main` as commits of
   their own, so merge with a merge commit.
3. The releases up to 0.3.0 don't have this program. Go back to one of them only when nothing else works, after reading
   the note of the release that added it, and say in the pull request and in the note of the release what that gives up.

## Compatibility

- Claude Code 2.1.288. `git-subdir` sources exist since 2.1.69, and before 2.1.288 they could install
  incompletely with Git older than 2.39. Older than 2.1.69, it can't read the marketplace at all.
- Codex 0.131.0, the first with `codex plugin add`.
- Linux and Windows on x86-64. On another platform `go-inspect` says how to build it, as in a clone.
- The tools in Rust need glibc 2.28 or newer and `libgcc_s.so.1` on Linux.

## Add an executable

A tool in Rust is in the next release once its launcher is in `bin/` and its Python code in `src/<tool>/reference/`,
as `src/native/README.md` says. The program that starts it on Windows goes beside it when `starts` of
`src/entry/Cargo.toml` names it. Nothing changes here.

Another one goes in `build()` and `contents()` of `release.py`, and what its build needs in
`.github/workflows/release.yml`, which repeats it on Linux. The build has to give the same bytes on the machine of
the maintainer and on the runner.

The tests in `tests/` run on the published files, without `.git`, `.github/` and `src/release/`, so the ones that
need these belong elsewhere.
