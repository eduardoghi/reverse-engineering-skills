@echo off
rem Runs example-tool on cmd and PowerShell. See src\native\launch.cmd.
setlocal EnableExtensions DisableDelayedExpansion
set "native_tool=example-tool"
set "native_default=rust"
set "native_backend=%EXAMPLE_TOOL_BACKEND%"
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
