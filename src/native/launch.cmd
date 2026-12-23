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
if not exist "%native_bin%..\.git" goto run
if not defined native_python goto nopython
"%native_python%" "%native_source%\native\build.py" --check --target windows-amd64 %native_tool% >&2 || exit /b 127
:run
set "native_program=%native_exe%"
set "native_script="
goto last

:missing
>&2 echo %native_tool%: there is no executable for Windows. To build it, run: python "%native_source%\native\build.py" %native_tool%
if "%native_backend%"=="rust" exit /b 127
>&2 echo %native_tool%: using the Python version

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
