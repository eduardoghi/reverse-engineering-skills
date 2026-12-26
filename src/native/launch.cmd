@echo off
rem Runs a tool on cmd and PowerShell, by the rules in launch.sh. The launcher in bin sets native_tool,
rem native_default, native_backend and native_bin, which ends with a backslash.
if not defined native_backend set "native_backend=%native_default%"
set "native_source=%native_bin%..\src"
set "native_exe=%native_bin%native\windows-amd64\%native_tool%.exe"
set "native_reference=%native_source%\%native_tool%\reference\%native_tool%"
rem Only PATH, because cmd looks first in the current directory, which can be the one under analysis.
set "native_python="
for %%P in (python.exe) do set "native_python=%%~$PATH:P"
if "%native_backend%"=="python" goto python
if "%native_backend%"=="rust" goto rust
if "%native_backend%"=="rust-or-python" goto rust
>&2 echo %native_tool%: the backend has to be rust or python
exit /b 127

:rust
if not exist "%native_exe%" goto missing
for %%F in ("%native_exe%") do if "%%~zF"=="0" goto missing
if not exist "%native_bin%..\.git" goto run
if not defined native_python goto nopython
"%native_python%" -I -S "%native_source%\native\build.py" --check --target windows-amd64 %native_tool% >&2 || exit /b 127
:run
set "native_program=%native_exe%"
set "native_script="
goto last

:missing
if "%native_backend%"=="rust" (
    >&2 echo %native_tool%: there is no executable for Windows. To build it, which needs Rust, run: python "%native_source%\native\build.py" %native_tool%
    exit /b 127
)
if not defined native_python (
    >&2 echo %native_tool%: there is no executable for Windows, and python.exe is not on PATH to run the Python version
    exit /b 127
)
if not exist "%native_bin%native\release.json" goto copy
>&2 echo %native_tool%: the executable for Windows is missing or damaged, so the Python version runs. Install the plugin again
goto python

rem Nobody expects an executable in a copy that isn't a release, so only the first call says it. A directory
rem remembers that, and where it can't be created every call says it.
:copy
set "native_once="
if not defined TEMP goto unbuilt
if not exist "%TEMP%\" goto unbuilt
mkdir "%TEMP%\%native_tool%-python" 2>nul && set "native_once= This is said once."
if defined native_once goto unbuilt
if exist "%TEMP%\%native_tool%-python\" goto python
:unbuilt
>&2 echo %native_tool%: there is no executable for Windows, so the Python version runs.%native_once% To build it, which needs Rust, run: python "%native_source%\native\build.py" %native_tool%

:python
if not exist "%native_reference%" (
    >&2 echo %native_tool%: the Python version is not in this copy
    exit /b 127
)
if not defined native_python goto nopython
set "native_program=%native_python%"
set native_script="%native_reference%"
goto last

:nopython
>&2 echo %native_tool%: python.exe is not on PATH
exit /b 127

rem Nothing goes below the program, because && and || after the launcher can miss a status that exit /b sets.
:last
"%native_program%" %native_script% %*
