; Script of the NSIS fixtures. make_fixtures.py compiles it once for each fixture with /D defines.
; COMPRESSOR with SOLID, or STORED, picks the compression, ANSI builds an ANSI installer and LATEST
; adds what NSIS 3.0 doesn't have. tests/test_nsis_script.py expects what each line asks for.
!ifdef ANSI
  Unicode false
!else
  Unicode true
!endif
!ifdef STORED
  SetCompress off
!else ifdef SOLID
  SetCompressor /SOLID ${COMPRESSOR}
!else
  SetCompressor ${COMPRESSOR}
!endif
OutFile "${OUTFILE}"
Name "NSIS Fixture"
RequestExecutionLevel user
InstallDir "$TEMP\NsisFixture"
Icon "src\install.ico"
UninstallIcon "src\uninstall.ico"
InstType "Full"

; Two languages give a language string a text in each.
LoadLanguageFile "${NSISDIR}\Contrib\Language files\English.nlf"
LoadLanguageFile "${NSISDIR}\Contrib\Language files\PortugueseBR.nlf"
LangString FIX_RUN ${LANG_ENGLISH} "C:\X\lang-en.exe"
LangString FIX_RUN ${LANG_PORTUGUESEBR} "C:\X\lang-pt.exe"
LangString FIX_KEY ${LANG_ENGLISH} "Software\NsisFixture\Lang"
LangString FIX_KEY ${LANG_PORTUGUESEBR} "Software\NsisFixture\Lang"

; v97 is the 129th variable, past what one run of 7 bits holds.
Var v1
Var v2
Var v3
Var v4
Var v5
Var v6
Var v7
Var v8
Var v9
Var v10
Var v11
Var v12
Var v13
Var v14
Var v15
Var v16
Var v17
Var v18
Var v19
Var v20
Var v21
Var v22
Var v23
Var v24
Var v25
Var v26
Var v27
Var v28
Var v29
Var v30
Var v31
Var v32
Var v33
Var v34
Var v35
Var v36
Var v37
Var v38
Var v39
Var v40
Var v41
Var v42
Var v43
Var v44
Var v45
Var v46
Var v47
Var v48
Var v49
Var v50
Var v51
Var v52
Var v53
Var v54
Var v55
Var v56
Var v57
Var v58
Var v59
Var v60
Var v61
Var v62
Var v63
Var v64
Var v65
Var v66
Var v67
Var v68
Var v69
Var v70
Var v71
Var v72
Var v73
Var v74
Var v75
Var v76
Var v77
Var v78
Var v79
Var v80
Var v81
Var v82
Var v83
Var v84
Var v85
Var v86
Var v87
Var v88
Var v89
Var v90
Var v91
Var v92
Var v93
Var v94
Var v95
Var v96
Var v97

Section "Main" SecMain
  SetOutPath "$INSTDIR"
  File "src\readme.txt"
  File "src\data.bin"
  SetFileAttributes "C:\X\attributes.txt" READONLY
  CreateDirectory "C:\X\created"
  Rename "C:\X\old.txt" "C:\X\new.txt"
  GetFullPathName $0 "C:\X\full.txt"
  SearchPath $0 "searched.exe"
  Delete "C:\X\deleted.txt"
  RMDir /r "C:\X\removed"
  ReadEnvStr $0 "READ_VAR"
  ExpandEnvStrings $0 "%EXPAND_VAR%\x"
  ExecShell "open" "C:\X\shell.exe" "/shell"
  Exec '"C:\X\run.exe" /run'
  ExecWait '"C:\X\wait.exe" /wait' $1
  RegDLL "C:\X\reg.dll"
  UnRegDLL "C:\X\unreg.dll"
  CallInstDLL "C:\X\call.dll" CallMe
  CreateShortcut "C:\X\link.lnk" "C:\X\target.exe" "/params"
  CopyFiles "C:\X\from\*.*" "C:\X\to"
  WriteINIStr "C:\X\file.ini" "Section" "Key" "Value"
  DeleteINIStr "C:\X\file.ini" "Section" "Gone"
  DeleteINISec "C:\X\file.ini" "Old"
  FlushINI "C:\X\file.ini"
  WriteRegStr HKCU "Software\NsisFixture" "Str" "text"
  WriteRegExpandStr HKLM "Software\NsisFixture" "Expand" "%TEMP%\x"
  WriteRegDWORD SHCTX "Software\NsisFixture" "Dword" 0x1234
  WriteRegBin HKCR "Software\NsisFixture" "Bin" DEADBEEF
  DeleteRegValue HKCU "Software\NsisFixture" "Str"
  DeleteRegKey HKU "Software\NsisFixture"
  FileOpen $2 "C:\X\opened.txt" w
  FileWrite $2 "line"
  FileRead $2 $3
  FileSeek $2 0 SET
  FileClose $2
  FindFirst $4 $5 "C:\X\*.log"
  FindNext $4 $5
  FindClose $4
  SectionSetText ${SecMain} "Main section"
  InstTypeSetText 0 "Everything"
  LockWindow on
  Abort "stopped"
  Delete "$0\a"
  Delete "$9\a"
  Delete "$R0\a"
  Delete "$R9\a"
  Delete "$CMDLINE\a"
  Delete "$INSTDIR\a"
  Delete "$OUTDIR\a"
  Delete "$EXEDIR\a"
  Delete "$LANGUAGE\a"
  Delete "$TEMP\a"
  Delete "$PLUGINSDIR\a"
  Delete "$EXEPATH\a"
  Delete "$EXEFILE\a"
  Delete "$HWNDPARENT\a"
  Delete "$_CLICK\a"
  Delete "$_OUTDIR\a"
  Delete "$v1\a"
  Delete "$v96\a"
  Delete "$v97\a"
  Delete "$WINDIR\a"
  Delete "$SYSDIR\a"
  Delete "$LOCALAPPDATA\a"
  Delete "C:\X\$$dollar"
!ifndef ANSI
  FileWriteUTF16LE $2 "wide"
  FileReadUTF16LE $2 $3
  Delete "C:\X\Olá ção"
  Delete "C:\X\日本語"
  Delete "C:\X\${U+1F600}"
  Delete "C:\X\a${U+1}b${U+4}c$\td"
!endif
!ifdef LATEST
  GetKnownFolderPath $6 {905e63b6-c1bf-494e-b29c-65b732d3d21a}
  GetWinVer $6 Major
  WriteRegMultiStr /REGEDIT5 HKCU32 "Software\NsisFixture" "Multi" 41,00,00,00,00,00
  WriteRegNone HKLM64 "Software\NsisFixture" "None"
  DeleteRegKey HKLM64 "Software\NsisFixture"
!endif
  ; Parameters that are only a language string, and instructions that differ from others above
  ; only in an empty parameter or an option.
  Exec "$(FIX_RUN)"
  WriteRegStr HKCU "$(FIX_KEY)" "Lang" "$(FIX_RUN)"
  ExecShell "" "C:\X\verbless.exe"
  ExecShell "open" "C:\X\hidden.exe" "" SW_HIDE
  WriteRegStr HKCU "Software\NsisFixture" "" "default"
  DeleteRegValue HKCU "Software\NsisFixture" ""
  DeleteRegKey /ifempty HKCU "Software\NsisFixture\Empty"
  RMDir "C:\X\empty"
  RMDir /REBOOTOK "C:\X\later"
  Delete /REBOOTOK "C:\X\later.txt"
  Rename /REBOOTOK "C:\X\a.txt" "C:\X\b.txt"
  GetFullPathName /SHORT $0 "C:\X\short.txt"
  CopyFiles /SILENT /FILESONLY "C:\X\from\*.*" "C:\X\to"
  FileOpen $2 "C:\X\read.txt" r
  FileOpen $2 "C:\X\append.txt" a
  WriteUninstaller "C:\X\uninst.exe"
SectionEnd

Section "Uninstall"
  Delete "C:\X\uninst.exe"
SectionEnd
