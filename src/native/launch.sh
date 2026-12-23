# Read by the launchers in bin/, each of which calls
#
#   launch TOOL DEFAULT BACKEND "$@"
#
# with $bin as the directory of the launcher. DEFAULT is rust, python, or rust-or-python, which is Python with
# a warning when there is no executable for this machine. BACKEND is what the user asked for in <TOOL>_BACKEND,
# rust or python, or empty. launch.cmd does the same on cmd and PowerShell.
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

    python=python3 suffix='' machine=$(uname -sm)
    case $machine in
        'Linux x86_64') target=linux-amd64 ;;
        'Linux aarch64') target=linux-arm64 ;;
        'Darwin x86_64') target=darwin-amd64 ;;
        'Darwin arm64') target=darwin-arm64 ;;
        # Git Bash and Cygwin. Windows on ARM runs x86-64 executables.
        MINGW* | MSYS* | CYGWIN*) target=windows-amd64 python=python suffix=.exe ;;
        *) target=unknown ;;
    esac

    if [ "$backend" != python ]; then
        exe=$native/$target/$tool$suffix
        # A shell takes an empty file for a script that does nothing, and that would be a success.
        if [ -f "$exe" ] && [ -x "$exe" ] && [ -s "$exe" ]; then
            # Only a clone can hold an executable that was built from another version of the source.
            if [ -e "$bin/../.git" ]; then
                command -v "$python" >/dev/null || refuse "$python is not on PATH"
                "$python" "$source/native/build.py" --check --target "$target" "$tool" >&2 || exit 127
            fi
            exec "$exe" "$@"
        fi
        say "there is no executable for $machine. To build it, run: $python \"$source/native/build.py\" $tool"
        [ "$backend" = rust-or-python ] || exit 127
        say "using the Python version"
    fi

    [ -f "$source/$tool/reference/$tool" ] || refuse "the Python version is not in this copy"
    command -v "$python" >/dev/null || refuse "$python is not on PATH"
    exec "$python" "$source/$tool/reference/$tool" "$@"
}
