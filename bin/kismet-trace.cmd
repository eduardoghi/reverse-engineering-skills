@rem cmd looks first in the current directory, which can be under analysis.
@setlocal EnableExtensions EnableDelayedExpansion
@set "NoDefaultCurrentDirectoryInExePath=1"
@rem With the variable, a PATH starting with ; finds nothing.
@if "!PATH:~0,1!"==";" set "PATH=%SystemRoot%!PATH!"
@setlocal DisableDelayedExpansion
@rem Outside a subroutine, a name in quotes gives the current folder.
@call :here
@goto run
:here
@set "wrapper_bin=%~dp0"
@exit /b
:run
@python "%wrapper_bin%kismet-trace" %*
