# Read by the launchers in bin/, each of which calls
#
#   launch TOOL DEFAULT BACKEND "$@"
#
# with $bin as the directory of the launcher. DEFAULT is rust, python, or rust-or-python, which is Python when
# no executable is expected for this machine. BACKEND is what the user asked for in <TOOL>_BACKEND, rust or python,
# or empty. src/entry does the same on cmd and PowerShell.
#
# A release, which has bin/native/release.json, that lacks the executable of its system or has a damaged one is an
# error, and no other version takes its place. Where nobody expects an executable, Python runs with rust-or-python
# and says it on one line of stderr, only in the first call. That is a copy that isn't a release, a system that the
# releases don't have, or one that the tool isn't for.
#
# The executable replaces the shell, so signals and the exit status are the ones of the tool. The status is 127
# when nothing ran, because the tools use 1 and 2 for what they found in a file. When the system can't start the
# executable the status is the one of the system, which is 1 or 127 where glibc is older than the executable needs.
# shellcheck shell=sh

say() {
    printf '%s\n' "$tool: $1" >&2
}

refuse() {
    say "$1"
    exit 127
}

# Says that Python runs, unless an earlier call did. A directory remembers it, because mkdir follows no link and
# writes over nothing. It only counts when it is of this user, since anyone can create one in /tmp. Where it can't
# be created every call says it.
say_once() {
    once='' user=$(id -u 2>/dev/null)
    said=${TMPDIR:-/tmp}/$tool-python-$user
    if [ -n "$user" ]; then
        if mkdir -- "$said" 2>/dev/null; then
            once='. This is said once'
        elif [ -n "$(find "$said" -prune -type d -user "$user" 2>/dev/null)" ]; then
            return
        fi
    fi
    say "$missing, so the Python version runs$once$1"
}

# Whether $exe starts as an executable of its system does. A shell takes any other file for a script, and one that
# has only blank lines, or in busybox only zeros, for a script that worked. `read` starts no process, and it stops at
# the first line break. A file that the user can't read is left to the system, and no shell can take it for a script.
is_executable() {
    start=''
    [ -f "$exe" ] && [ -x "$exe" ] || return 1
    [ -r "$exe" ] || return 0
    IFS= read -r start <"$exe"
    case $target:$start in
        # No release has an executable for macOS, and there any first line will do.
        linux-*:?ELF* | windows-*:MZ* | darwin-*:?*) ;;
        *) return 1 ;;
    esac
}

# Whether the crate of the tool names the systems that it runs on and leaves this one out. It then sets `only` to the
# names of those. Without the line it runs on all of them. The line is read here, because a shell has no TOML parser.
other_system() {
    only='' manifest=$source/$tool/Cargo.toml system=${target%%-*}
    # A Linux on another machine, which has no target.
    case $machine in 'Linux '*) system=linux ;; esac
    [ -f "$manifest" ] || return 1
    while IFS= read -r line; do
        case $line in
            'systems = '*"\"$system\""*) return 1 ;;
            'systems = '*)
                case $line in *'"linux"'*) only=Linux ;; esac
                case $line in *'"windows"'*) only="${only:+$only and }Windows" ;; esac
                case $line in *'"darwin"'*) only="${only:+$only and }macOS" ;; esac
                return 0
                ;;
        esac
    done <"$manifest"
    return 1
}

launch() {
    # Everything used below is set here, so nothing of the same name in the environment counts.
    # shellcheck disable=SC2154 # the launcher sets it
    tool=$1 default=$2 backend=$3 native=$bin/native source=$bin/../src
    shift 3
    case $backend in
        rust | python) ;;
        '') backend=$default ;;
        *) refuse "the backend is '$backend', and has to be rust or python" ;;
    esac

    # A release has the executables of the systems with released=yes.
    python=python3 suffix='' released=''
    # Git Bash is told by its library, without a process. There each one costs more than the rest of this launcher.
    if [ -e /usr/bin/msys-2.0.dll ]; then machine=Windows; else machine=$(uname -sm); fi
    case $machine in
        'Linux x86_64') target=linux-amd64 released=yes ;;
        'Linux aarch64') target=linux-arm64 ;;
        'Darwin x86_64') target=darwin-amd64 ;;
        'Darwin arm64') target=darwin-arm64 ;;
        # Git Bash and Cygwin. Windows on ARM runs x86-64 executables.
        Windows | MINGW* | MSYS* | CYGWIN*) target=windows-amd64 released=yes python=python suffix=.exe ;;
        *) target=unknown ;;
    esac
    reference=$source/$tool/reference/$tool
    build=". To build it, which needs Rust, run: $python \"$source/native/build.py\" $tool"
    # build.py has no name for this system either.
    [ "$target" != unknown ] || build=''

    if [ "$backend" != python ]; then
        exe=$native/$target/$tool$suffix
        if is_executable; then
            # Only a clone can hold an executable that was built from another version of the source.
            if [ -e "$bin/../.git" ]; then
                command -v "$python" >/dev/null || refuse "$python is not on PATH"
                # It only needs the standard library, and Python starts faster without looking for more.
                "$python" -I -S "$source/native/build.py" --check --target "$target" "$tool" >&2 || exit 127
            fi
            exec "$exe" "$@"
        fi
        missing="there is no working executable for $machine"
        if other_system; then
            # build.py refuses it too.
            missing="this tool is only for $only and has no executable for $machine" build=''
        elif [ -n "$released" ] && [ -e "$native/release.json" ]; then
            # A release has it, so no other version takes its place unless the caller asks.
            backend=rust missing="the executable for $machine is missing or damaged" build='. Install the plugin again'
        fi
        if [ "$backend" = rust ]; then
            [ ! -f "$reference" ] ||
                build="$build. To run the Python version, set $(echo "$tool" | tr 'a-z-' 'A-Z_')_BACKEND=python"
            refuse "$missing$build"
        fi
        command -v "$python" >/dev/null || refuse "$missing, and $python is not on PATH to run the Python version"
        if [ -e "$native/release.json" ]; then
            say_once ''
        else
            say_once "$build"
        fi
    fi

    [ -f "$reference" ] || refuse "the Python version is not in this copy"
    command -v "$python" >/dev/null || refuse "$python is not on PATH"
    exec "$python" "$reference" "$@"
}
