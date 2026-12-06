; Script of the Inno Setup fixtures. make_fixtures.py fills the fields between at signs for each fixture
; and compiles it twice, with UseSetupLdr=yes and UseSetupLdr=no.
[Setup]
AppId=DemoFixture
AppName=Demo Fixture
AppVersion=1.0
AppPublisher=Example Publisher
DefaultDirName=@PROGRAMS@\DemoFixture
DefaultGroupName=Demo Fixture
OutputBaseFilename=demo
OutputDir=@OUTPUT@
UseSetupLdr=@SETUPLDR@
Compression=@COMPRESSION@
SolidCompression=@SOLID@
WizardImageFile=src\wizard.bmp
WizardSmallImageFile=src\small.bmp
PrivilegesRequired=lowest
@ENCRYPTION@

[Languages]
Name: "english"; MessagesFile: "compiler:Default.isl"

[Files]
Source: "src\readme.txt"; DestDir: "{app}"
Source: "src\data.bin"; DestDir: "{app}\data"; Check: WantData
Source: "src\tool.exe"; DestDir: "{app}"
Source: "src\readme.txt"; DestDir: "{app}\docs"; DestName: "copy.txt"

[Icons]
Name: "{group}\Demo Tool"; Filename: "{app}\tool.exe"

[INI]
Filename: "{app}\demo.ini"; Section: "Main"; Key: "Path"; String: "{app}"

[Registry]
Root: HKCU; Subkey: "Software\DemoFixture"; ValueType: string; ValueName: "Path"; ValueData: "{app}"; Flags: uninsdeletekey
Root: HKCU; Subkey: "Software\DemoFixture"; ValueType: dword; ValueName: "Runs"; ValueData: "1"

[InstallDelete]
Type: files; Name: "{app}\old.txt"

[Run]
Filename: "{app}\tool.exe"; Parameters: "/first"; Flags: nowait postinstall skipifsilent

[UninstallRun]
Filename: "{app}\tool.exe"; Parameters: "/remove"

[Code]
function WantData: Boolean;
begin
  Result := MsgBox('Install the data file?', mbConfirmation, MB_YESNO) = IDYES;
end;
