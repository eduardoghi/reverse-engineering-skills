@echo off
rem Runs nsis-script on cmd and PowerShell. See src\native\launch.cmd.
setlocal EnableExtensions DisableDelayedExpansion
set "native_tool=nsis-script"
set "native_default=rust-or-python"
set "native_backend=%NSIS_SCRIPT_BACKEND%"
rem A subroutine, because outside of one the directory of this file comes out as the current directory
rem when the name was given in quotes and found through PATH.
call :here
if not exist "%native_bin%..\src\native\launch.cmd" (
    >&2 echo %native_tool%: src\native\launch.cmd is not in this copy
    exit /b 127
)
"%native_bin%..\src\native\launch.cmd" %*

:here
set "native_bin=%~dp0"
exit /b
