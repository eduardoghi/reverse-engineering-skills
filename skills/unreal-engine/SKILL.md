---
name: unreal-engine
description: Reverse engineer the game logic of an Unreal Engine 4 game from its pak files, going from the text a player sees to the map or blueprint that runs it and reading the blueprint bytecode with kismet-trace. Use when you need to know why a mission, trigger or NPC behaves the way it does, what a level script does after a save is loaded, or where a game keeps a piece of data.
---

# Unreal Engine game logic

Much of the gameplay logic of an Unreal Engine game (missions, triggers, NPC routes, what happens
when the player walks into a volume) is written in blueprints. A packaged game keeps them as Kismet
bytecode inside `.uasset` and `.umap` files in the paks. The rest is native C++ in the executable. A
blueprint can call a native function, but only the function's name is visible in the assets.

[CUE4Parse](https://github.com/FabianFG/CUE4Parse) reads the paks and exports assets as JSON. From
this repo's `bin/`, `kismet-trace` reads the bytecode in that JSON, `ue-locres` the localized
strings and `ue-save` the save files.

## Setup

CUE4Parse is a .NET library. Clone it and build a small exporter against it with the .NET SDK.
`CUE4PARSE_SKIP_NATIVE=1` skips its optional native part, which needs CMake.

```sh
git clone --depth 1 https://github.com/FabianFG/CUE4Parse
dotnet new console -o ue-export
dotnet add ue-export reference CUE4Parse/CUE4Parse/CUE4Parse.csproj
cp <this repo>/bin/ue-export.cs ue-export/Program.cs
CUE4PARSE_SKIP_NATIVE=1 dotnet build -c Release ue-export -o ue-export/out -clp:ErrorsOnly
```

`ue-export` was tried with CUE4Parse at `158f746974212528a4db518ffe7e2bbe10b30e83`. If a later one doesn't build,
clone that one with `--revision`.

The program is `ue-export/out/ue-export`:

```
ue-export GAME_DIR EGAME list PATTERN...       file paths that contain a pattern
ue-export GAME_DIR EGAME json OUTDIR PATH...   exports of each package as JSON, with bytecode
ue-export GAME_DIR EGAME raw OUTDIR PATTERN... decompressed bytes of matching files
```

- `GAME_DIR` is the folder that holds `Content/Paks`. `EGAME` is a value of CUE4Parse's `EGame` enum
  (`UE4/Versions/EGame.cs`). Pick the game's own entry when it has one, because some games change the
  asset format, otherwise `GAME_UE4_<minor>` for the engine version. A stack trace with `IoGlobalData`
  means that the version is wrong or that the global container (`global.utoc`) is damaged or encrypted.
  `ue-export` can't read an encrypted one, even with the key.
- Oodle compression (method 4 in older paks) needs `oodle-data-shared.dll`. `ue-export` downloads it
  from the OodleUE releases on GitHub the first time.
- Paks with an encrypted index need the AES key, given as `--aes 0x...` before `GAME_DIR`. The key is only
  used when it opens an encrypted index, because CUE4Parse can't check it against a pak with an open one, and
  a wrong one would give garbage. It and IoStore containers (`.utoc`/`.ucas`) were tried on the public test
  files of CUE4Parse, not on a game.
- A single asset can fail with a message from CUE4Parse while the rest export fine. In a sample of
  400 assets of one game, 43 failed on the game's own structures.
- `ue-export` exits with 1 when something can't be read or written, after giving the rest, or when no
  `raw` pattern matches anything. `FAIL` marks what wasn't written, such as a name that leads outside
  `OUTDIR`, `PARTIAL` a JSON that lacks what CUE4Parse couldn't read, and stderr says why. `ok` doesn't prove
  that a JSON is whole, because CUE4Parse can stop early in an object without a word. A pak that needs
  a key or is damaged is left out with all its files. A pattern that matches nothing and a reference to a
  package that no pak has get a line on stderr, and neither changes the status while something else is found.
- Keep the game files and the exports out of any repository.

## Method

1. **Look at the layout.** `Content/Paks` holds the main pak. Games may add folders of smaller paks
   (per region or mission) and a pak per language. An unencrypted index lists every path, and
   `ue-export ... list` is the quickest way to see what the game has. Map scripts usually live in
   `.umap` files under `Content/Maps`, and data assets (mission definitions, tables) in `.uasset`
   files next to the blueprints.

2. **Go from the text to the asset.** The player sees a title or a message, and the assets use keys
   and internal names. The strings live in `Content/Localization/<target>/<culture>/<target>.locres`.
   Extract it with `ue-export ... raw` and search it with `ue-locres`, which prints namespace, key and
   text per line and reads every format version:

   ```sh
   ue-locres Content/Localization/Game/en/Game.locres "old door"   # entries whose key or text match
   ```

   It fails on a file with no magic number that has bytes left over, which is what a file of another kind
   looks like, and reports on stderr what doesn't add up in the others, such as texts that no entry uses.
   When entries or their texts are missing, or a reference count says that an entry has the text of another,
   it says so on stderr and exits with 1 after printing the rest. With a status of 0 an empty result means that
   no entry matches. Two entries with their texts swapped can't be noticed.

   It is a compiled program on Linux and Windows on x86-64, and where there is no executable a version in
   Python runs. `ue-locres --version` tells which one it is. Only the first call says on stderr that Python
   runs, and that can have been in another session. If it doesn't start, as on Alpine or on a Linux with a
   glibc older than 2.28, set `UE_LOCRES_BACKEND=python`. A text that starts with a hyphen goes after `--`,
   as in `ue-locres Game.locres -- -5`.

   CUE4Parse's own culture lookup can fail on a game's custom localization folders, which is why the
   file is read directly. The key can carry the internal code of what it labels (a mission title key
   holding the mission's code), which leads to its data asset, and a mission data asset names the map
   that runs it.

3. **Export the map or blueprint as JSON** with `ue-export ... json`, using the path as `list`
   prints it. A map export holds the level script (`<map>_C`, with an `ExecuteUbergraph` function),
   every placed actor and its components.

4. **Read the logic with `kismet-trace`.**

   ```sh
   kismet-trace events Level.umap.json                 # each event and where its code starts
   kismet-trace follow Level.umap.json OnDoorOpened    # what one event runs, branch by branch
   kismet-trace list Level.umap.json --hide DoOnce     # everything as pseudocode, minus the noise
   ```

   A blueprint compiles all its event graphs into one `ExecuteUbergraph` function full of jumps, so
   reading `list` from top to bottom doesn't work. Start from the event that matters and `follow` it.
   Each `if not (...)` prints its target as its own branch afterwards, and a latent action such as
   `Delay` or `Wait` prints where the event resumes later. Statements already shown are not repeated,
   but a path that reaches them still carries its own flow stack. `pop -> N, from this path's flow
   stack` marks where it resumes, even when the code there was shown too. A conditional pop also
   shows its condition on that line.
   `--hide` takes a regular expression for bookkeeping that repeats everywhere, such as the arrays
   behind a project's own DoOnce macros. Check what a pattern hides before trusting the output,
   because a broad one can drop the call you are looking for.

   A warning that CUE4Parse didn't read some functions to the end means that `EGAME` is probably wrong or
   that the game changed the bytecode. `ue-export` marks that package `PARTIAL`, and the functions it did read can
   be wrong too, so export again before concluding anything. The point where a function stops is marked
   in `list` and `follow`, and `events` ends with a line that says when events can be missing.

   `kismet-trace` exits with status 1, after printing what it could, when the export has such a
   function, even if the one you asked about was read whole. It does the same when a statement shows
   as `<EX_...>` because its kind isn't understood, when a name shows as `<unresolved>` because
   CUE4Parse didn't find what it refers to (mount every pak of the game), when the events of the export
   can't all be told and when `follow` stops at 20000 statements or reaches an offset that isn't a
   statement. The message on stderr says which. A jump whose target the game computes when it runs
   isn't followed either, and `follow` says so on stderr without failing.

5. **Connect events to actors in the JSON.** Events bound to a placed actor are named
   `BndEvt__<Actor>_K2Node_..._<Delegate>`, with the actor name from when the event was created. If
   the actor was renamed later, the name in the function is stale. The binding that counts is in the
   actor itself, in the `InvocationList` of its delegate property (`OnActorBeginOverlap`, for
   example), which names the function. Component positions (`RelativeLocation`) are
   relative to their `AttachParent`, so add up the chain to place a trigger or waypoint in the world.

## Bugs that appear after loading a save

A level script runs its normal flow once, and a different path when a checkpoint is restored. Look
for state that the normal flow builds and the restore path doesn't:

- When the game saves actors through Unreal's SaveGame flag, the properties with `SaveGame` in their
  `PropertyFlags` are the blueprint variables that come back from the save. Everything else starts
  from its default after a load.
- Compare what the events the game calls on a restore run with the normal start. They are the game's
  own (one game named them `OnRestoreCheckpoint` and `ReceivePreSaveGameLoaded`), so look for them
  in `kismet-trace events`. A delegate bound only in the normal flow (`+=` or
  `bind` in `follow`) is never bound after a load, and whatever waits on it never fires.
- An overlap event that doesn't check which actor entered fires for NPCs and vehicles too. Combined
  with a DoOnce gate, one wrong overlap can use up the only trigger.
- A step that only continues when another event succeeds (a conversation, an animation) has no way
  forward when that event fails, unless the script retries.

Native code decides part of the outcome. What a called C++ function does, and when it reports
failure, isn't in the assets. Before concluding, check that the symptom the code predicts matches
what players report, including where it happens. A plausible chain that predicts the wrong place is
the wrong chain.

## Save files

Saves written through Unreal's SaveGame system are GVAS files. They start with the magic `GVAS`, the
save and package versions, the engine version and the save class name, followed by tagged properties
until `None`. Games may wrap them in their own header and compress them in Unreal's chunk format (a
64-bit tag `0x9E2A83C1`, the block size, compressed and uncompressed totals, then the size of each
block) with zlib or Oodle. `ue-save` reads both:

```sh
ue-save props slot1.sav                               # header and top-level properties
ue-save props slot1.sav --depth 2                     # fields of structs and struct arrays
ue-save unpack slot1.sav slot1.gvas                   # the plain GVAS, for a hex editor
ue-save props slot1.sav --oodle "$OODLE"              # when it says the blocks are compressed with Oodle
```

`props` decodes numbers, booleans, texts, names, enums and the structs that Unreal writes as raw
bytes, and counts the items of arrays. Object and soft object references, texts (`TextProperty`),
maps, sets and delegates show only their type and size. Their values are in the save, so read their
bytes in the output of `unpack` when one matters.

`ue-save` is a compiled program on Linux and Windows on x86-64, and where there is no executable a version in
Python runs. `ue-save --version` tells which one it is. A copy where nothing was built, or a system without
an executable, says on stderr that Python runs only in its first call, which can have been in another
session. A release whose executable is missing says it in every call, and with `UE_SAVE_BACKEND=python` no
call says it. If it doesn't start, as on Alpine or on a Linux with a glibc older than 2.28, set that variable.
A call with `--oodle` always runs the Python version, which is slower and needs Python 3, on Windows as
`python.exe` or pyenv-win, so leave the option out for a save that doesn't need it.

`OODLE` is the path of the library the exporter downloaded. Don't use one that came with the save, since
its code runs. `ue-save` reads the custom version block from save
version 2 on, as the format says, but one game built on UE 4.11 had no block in its header. A class
name where the block should be is read as no block, and the header line then says `no custom version
block`. The tag before the items of struct arrays is found from the bytes, because the same game
declared package version 500, from which Unreal writes that tag, and its saves had none. After the
property list Unreal writes a 32-bit flag that says whether a 16-byte GUID of the object follows,
and `props` prints the GUID when there is one. A GUID is printed as Unreal prints it, its four 32-bit
words as 32 hex digits, so it matches the one an asset exported by CUE4Parse shows, without the dashes. Games can append their own data after that, and
`props` says how many bytes follow.
`(N bytes after the fields aren't read)` marks a struct whose declared items end before its bytes do,
so the listing of it may be missing fields. `props` exits with status 1 when something is marked
`(unreadable: ...)`, after listing the rest, and that covers an array with fewer items than it declares and
a list of fields that breaks after one of them. `(not a tagged property list: ...)` marks a struct that
doesn't start as a list of fields, such as a `GameplayTagContainer`, and leaves the status at 0. A
compressed save cut in the middle of a chunk is an error.
One cut right between two chunks looks complete, since the format doesn't store the total.
Property tags of UE 5.4 and newer use a different layout, which the compiled program reads
and the Python version refuses, so `props --oodle` refuses them too. For such a save with Oodle blocks, run
`unpack` with `--oodle`, then `props` on the `.gvas` without it, where the compiled program runs.

Work on copies. Before putting a save from elsewhere in the game's folder, back up the folder and
turn off Steam Cloud for the game, or the swapped save can be uploaded over the real one.
