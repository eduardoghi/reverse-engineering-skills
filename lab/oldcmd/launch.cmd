@echo off
rem Runs a tool on cmd and PowerShell, by the rules in launch.sh. The launcher in bin sets native_tool,
rem native_default, native_backend and native_bin, which ends with a backslash.
rem Only the launcher may say rust-or-python.
if "%native_backend%"=="rust-or-python" goto wrong
if not defined native_backend set "native_backend=%native_default%"
set "native_source=%native_bin%..\src"
set "native_exe=%native_bin%native\windows-amd64\%native_tool%.exe"
set "native_reference=%native_source%\%native_tool%\reference\%native_tool%"
set "native_python="
if "%native_backend%"=="python" goto python
if "%native_backend%"=="rust" goto rust
if "%native_backend%"=="rust-or-python" goto rust
:wrong
>&2 echo %native_tool%: the backend has to be rust or python
exit /b 127

:rust
if not exist "%native_exe%" goto missing
rem An executable starts with MZ. The two letters can be anything in a damaged file, so cmd must not parse them.
set "native_start="
2>nul (set /p "native_start=" <"%native_exe%")
setlocal EnableDelayedExpansion
if "!native_start:~0,2!"=="MZ" (endlocal & goto started)
endlocal
rem A directory. Not exist with a backslash at the end, which is true for a file in a folder mounted in a Windows container.
for %%I in ("%native_exe%") do set "native_attributes=%%~aI"
if "%native_attributes:~0,1%"=="d" goto missing
rem This redirection only fails for a file that the user can't read, and the system decides about that one.
2>nul (<"%native_exe%" (call )) && goto missing
:started
if not exist "%native_bin%..\.git" goto run
call :find
if not defined native_python goto nopython
"%native_python%" -I -S "%native_source%\native\build.py" --check --target windows-amd64 %native_tool% >&2 || exit /b 127
:run
set "native_program=%native_exe%"
set "native_script="
goto last

:missing
set "native_missing=there is no working executable for Windows"
set native_build=. To build it, which needs Rust, run: python "%native_source%\native\build.py" %native_tool%
if not exist "%native_bin%native\release.json" goto report
set "native_missing=the executable for Windows is missing or damaged"
set "native_build=. Install the plugin again"
:report
if "%native_backend%"=="rust" goto refuse
call :find
if not defined native_python (
    >&2 echo %native_tool%: %native_missing%, and python.exe is not on PATH to run the Python version
    exit /b 127
)
if not exist "%native_bin%native\release.json" goto copy
>&2 echo %native_tool%: %native_missing%, so the Python version runs%native_build%
goto python

:refuse
set "native_other="
if not exist "%native_reference%" goto refused
rem The name of the variable, in the capitals of the documentation.
set "native_name=%native_tool:-=_%"
for %%L in (A B C D E F G H I J K L M N O P Q R S T U V W X Y Z) do call set "native_name=%%native_name:%%L=%%L%%"
set "native_other=. To run the Python version, set %native_name%_BACKEND=python"
:refused
>&2 echo %native_tool%: %native_missing%%native_build%%native_other%
exit /b 127

rem Nobody expects an executable in a copy that isn't a release, so only the first call says it. A directory
rem remembers that, and where it can't be created every call says it.
:copy
set "native_once="
if not defined TEMP goto unbuilt
if not exist "%TEMP%\" goto unbuilt
mkdir "%TEMP%\%native_tool%-python" 2>nul && set "native_once=. This is said once"
if defined native_once goto unbuilt
if exist "%TEMP%\%native_tool%-python\" goto python
:unbuilt
>&2 echo %native_tool%: %native_missing%, so the Python version runs%native_once%%native_build%

:python
if not exist "%native_reference%" (
    >&2 echo %native_tool%: the Python version is not in this copy
    exit /b 127
)
if not defined native_python call :find
if not defined native_python goto nopython
set "native_program=%native_python%"
set native_script="%native_reference%"
goto last

:nopython
>&2 echo %native_tool%: python.exe is not on PATH
exit /b 127

rem Finds the Python that cmd would run. cmd also looks in the current directory, which can be the one under analysis, and
rem an entry of PATH that is empty or relative leads there too, so the search is made from the directory of Windows.
:find
pushd "%SystemRoot%\" || exit /b
for %%P in (python.exe) do set "native_python=%%~$PATH:P"
rem Again without the quotes, because cmd looks in a directory in quotes and this search doesn't. PATH has to fit in a line
rem of cmd, of 8191 characters. A longer one expands to nothing, and cmd itself finds no program in it.
set "native_long=%PATH:~8000,1%"
set "native_path=%PATH:~0,1%"
if defined native_long goto found
if not defined native_path goto found
set "native_path=%PATH:"=%"
for %%P in (python.exe) do set "native_python=%%~$NATIVE_PATH:P"
rem pyenv-win has a python.bat instead, in shims. It calls other programs by name and takes the version from the current
rem directory, so it must not run. pyenv.vbs says the version, which from here is the global one or PYENV_VERSION. It runs
rem when no python.exe comes before it in PATH.
for %%P in (python.bat) do if "%%~$NATIVE_PATH:P"=="" goto found
set "native_python="
:next
set "native_path=" & for /f "eol=| tokens=1* delims=;" %%C in ("%native_path%") do (
    set "native_path=%%D"
    if exist "%%C\python.exe" (set "native_python=%%C\python.exe") else if exist "%%C\python.bat" if exist "%%C\..\libexec\pyenv.vbs" (
        set "native_pyenv=%%C\..\libexec\pyenv.vbs"
        for /f "delims=" %%V in ('%SystemRoot%\System32\cscript.exe //nologo "%%native_pyenv%%" vname') do if not defined native_python (
            if exist "%%C\..\versions\%%V\python.exe" set "native_python=%%C\..\versions\%%V\python.exe"
        )
    )
)
if not defined native_python if defined native_path goto next
if defined native_python for %%P in ("%native_python%") do set "native_python=%%~fP"
:found
popd
exit /b

rem Nothing goes below the program, because && and || after the launcher can miss a status that exit /b sets.
:last
"%native_program%" %native_script% %*
