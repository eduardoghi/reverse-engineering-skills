# Read by the launchers in bin/, each of which calls
#
#   launch TOOL DEFAULT BACKEND "$@"
#
# with $bin as the directory of the launcher. DEFAULT is rust, python, or rust-or-python, which is Python when
# there is no executable for this machine. BACKEND is what the user asked for in <TOOL>_BACKEND, rust or python,
# or empty. launch.cmd does the same on cmd and PowerShell.
#
# Python in place of an executable is always said, on one line of stderr. Where nobody expects an executable, only
# the first call says it. That is a copy that isn't a release, which has bin/native/release.json, or a system that
# the releases don't have.
#
# The executable replaces the shell, so signals and the exit status are the ones of the tool. The status is 127
# when nothing ran, or 126 when the system can't start the file, because the tools use 1 and 2 for what they
# found in one.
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
    python=python3 suffix='' released='' machine=$(uname -sm)
    case $machine in
        'Linux x86_64') target=linux-amd64 released=yes ;;
        'Linux aarch64') target=linux-arm64 ;;
        'Darwin x86_64') target=darwin-amd64 ;;
        'Darwin arm64') target=darwin-arm64 ;;
        # Git Bash and Cygwin. Windows on ARM runs x86-64 executables.
        MINGW* | MSYS* | CYGWIN*) target=windows-amd64 released=yes python=python suffix=.exe ;;
        *) target=unknown ;;
    esac
    reference=$source/$tool/reference/$tool
    build=". To build it, which needs Rust, run: $python \"$source/native/build.py\" $tool"
    # build.py has no name for this system either.
    [ "$target" != unknown ] || build=''

    if [ "$backend" != python ]; then
        exe=$native/$target/$tool$suffix
        # A shell takes an empty file for a script that does nothing, and that would be a success.
        if [ -f "$exe" ] && [ -x "$exe" ] && [ -s "$exe" ]; then
            # Only a clone can hold an executable that was built from another version of the source.
            if [ -e "$bin/../.git" ]; then
                command -v "$python" >/dev/null || refuse "$python is not on PATH"
                # It only needs the standard library, and Python starts faster without looking for more.
                "$python" -I -S "$source/native/build.py" --check --target "$target" "$tool" >&2 || exit 127
            fi
            exec "$exe" "$@"
        fi
        missing="there is no executable for $machine"
        [ "$backend" = rust-or-python ] || refuse "$missing$build"
        command -v "$python" >/dev/null || refuse "$missing, and $python is not on PATH to run the Python version"
        if ! [ -e "$native/release.json" ]; then
            say_once "$build"
        elif [ -z "$released" ]; then
            say_once ""
        else
            say "the executable for $machine is missing or damaged, so the Python version runs. Install the plugin again"
        fi
    fi

    [ -f "$reference" ] || refuse "the Python version is not in this copy"
    command -v "$python" >/dev/null || refuse "$python is not on PATH"
    exec "$python" "$reference" "$@"
}
