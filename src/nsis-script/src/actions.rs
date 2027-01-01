//! The name and the parameters of each instruction that touches the system.

use crate::script::{Entry, LOG_TEXT, SELF_COPY};

/// A parameter of an instruction as the script gives it.
#[derive(Debug, PartialEq)]
pub enum Field {
    /// The offset of a text.
    Text(i32),
    /// The offset of a name that is stored between percent signs.
    EnvironmentName(i32),
    Fixed(String),
}

use Field::{EnvironmentName, Text};

fn fixed(text: &str) -> Field {
    Field::Fixed(text.to_owned())
}

#[derive(Debug, PartialEq)]
pub struct Action<'a> {
    pub name: String,
    pub fields: Vec<Field>,
    /// The offsets of the texts that a plug-in takes after them, the last one first. There can be millions.
    pub pushed: &'a [i32],
    /// How many of the first parameters hold their place even when they are empty.
    pub keep: usize,
}

/// Opcode names, as fileform.h of the exehead numbers them without NSIS_CONFIG_LOG. 66 is a free slot since 3.06, and
/// GetLabelAddress and GetFunctionAddress never reach the installer, since makensis turns them into AssignVar.
#[rustfmt::skip]
const OPCODES: [&str; 70] = [
    "", "Return", "Nop", "Abort", "Quit", "Call", "DetailPrint", "Sleep", "BringToFront", "SetDetailsView",
    "SetFileAttributes", "CreateDirectory", "IfFileExists", "SetFlag", "IfFlag", "GetFlag", "Rename",
    "GetFullPathName", "SearchPath", "GetTempFileName", "ExtractFile", "DeleteFile", "MessageBox", "RMDir",
    "StrLen", "AssignVar", "StrCmp", "ReadEnvStr", "IntCmp", "IntOp", "IntFmt", "PushPop", "FindWindow",
    "SendMessage", "IsWindow", "GetDlgItem", "SetCtlColors", "SetBrandingImage", "CreateFont", "ShowWindow",
    "ExecShell", "Exec", "GetFileTime", "GetDllVersion", "RegisterDLL", "CreateShortcut", "CopyFiles", "Reboot",
    "WriteINI", "ReadINI", "DeleteReg", "WriteReg", "ReadReg", "EnumReg", "FileClose", "FileOpen", "FileWrite",
    "FileRead", "FileSeek", "FindClose", "FindNext", "FindFirst", "WriteUninstaller", "SectionSet",
    "InstTypeSet", "GetOSInfo", "", "LockWindow", "FileWriteUTF16", "FileReadUTF16",
];

/// The name that an instruction is counted under when it isn't an action.
pub fn count_name(opcode: i64) -> String {
    let name = usize::try_from(opcode)
        .ok()
        .and_then(|opcode| OPCODES.get(opcode));
    match name {
        Some(name) if !name.is_empty() => (*name).to_owned(),
        _ if opcode == LOG_TEXT => "LogText".to_owned(),
        _ if (0..1000).contains(&opcode) => format!("op{opcode}"),
        _ => "op1000 or more".to_owned(),
    }
}

const VIEW_32: u32 = 0x4000_0000;
const VIEW_64: u32 = 0x2000_0000;

/// An option the script gives an instruction, as the value makensis keeps for it under a mask.
type Switch = (i32, i32, &'static str);

const RENAME: &[Switch] = &[(1, 1, "/REBOOTOK")];
const FULL_PATH: &[Switch] = &[(1, 0, "/SHORT")];
const DELETE: &[Switch] = &[(4, 4, "/REBOOTOK")];
const RMDIR: &[Switch] = &[(2, 2, "/r"), (4, 4, "/REBOOTOK")];
const COPY_FILES: &[Switch] = &[(0x4, 0x4, "/SILENT"), (0x80, 0x80, "/FILESONLY")];
/// ExecShell keeps its options among the SEE_MASK bits it hands to ShellExecuteEx, next to SEE_MASK_FLAG_DDEWAIT, and
/// /ALLOWERRORUI leaves out SEE_MASK_FLAG_NO_UI (script.cpp). Compilers before the options, such as 3.0, leave the field
/// at zero.
const EXEC_SHELL: &[Switch] = &[
    (0xc, 0xc, "/INVOKEIDLIST"),
    (0x80, 0x80, "/CONNECTNETDRV"),
    (0x200, 0x200, "/DOENVSUBST"),
    (0x1000, 0x1000, "/NOIDLIST"),
    (0x8000, 0x8000, "/NOCONSOLE"),
    (0x80_0000, 0x80_0000, "/NOZONECHECKS"),
    (0x200_0000, 0x200_0000, "/WAITFORINPUTIDLE"),
    (0x400_0000, 0x400_0000, "/LOGUSAGE"),
    (0x10_0000, 0x10_0000, "/ASYNCOK"),
    (0x500, 0x100, "/ALLOWERRORUI"),
];
/// The other flags of DeleteRegKey, after the bit that marks a key.
const DELETE_KEY: &[Switch] = &[
    (6, 6, "/ifempty"),
    (6, 2, "/ifnosubkeys"),
    (6, 4, "/ifnovalues"),
];

/// The options that a parameter holds, each after a space.
fn given(value: i32, switches: &[Switch]) -> String {
    let given = switches
        .iter()
        .filter(|(mask, wanted, _)| value & mask == *wanted);
    given.flat_map(|(_, _, switch)| [" ", switch]).collect()
}

/// The name of a registry root key as makensis stores it, the HKEY itself or 0 for SHCTX, with the view it is forced to,
/// whose bits are added to it.
fn root_key(value: i32, view: u32) -> Field {
    let value = value as u32;
    let view = view | value & (VIEW_32 | VIEW_64);
    let name = match value & !(VIEW_32 | VIEW_64) {
        0 => "SHCTX",
        0x8000_0000 => "HKCR",
        0x8000_0001 => "HKCU",
        0x8000_0002 => "HKLM",
        0x8000_0003 => "HKU",
        0x8000_0004 => "HKPD",
        0x8000_0005 => "HKCC",
        0x8000_0006 => "HKDD",
        _ => return Field::Fixed(format!("root {value:#x}")),
    };
    let view = match view {
        0 => "",
        VIEW_32 => "32",
        VIEW_64 => "64",
        _ => "ANY",
    };
    Field::Fixed(format!("{name}{view}"))
}

/// The action of an instruction, or none when it is only counted. `pushed` holds the texts on the stack for a plug-in,
/// the last one last.
pub fn action<'a>(entry: &Entry, pushed: &'a [i32]) -> Option<Action<'a>> {
    let [p0, p1, p2, p3, p4, p5] = entry.parameters;
    let (mut options, mut keep, mut taken) = (String::new(), 0, &[][..]);
    // Some opcodes serve several instructions, told apart by their parameters.
    let (name, fields) = match entry.opcode {
        3 => ("Abort", vec![Text(p0)]),
        10 => ("SetFileAttributes", vec![Text(p0)]),
        // SetOutPath is CreateDirectory that also sets $OUTDIR.
        11 if p1 & 1 != 0 => ("SetOutPath", vec![Text(p0)]),
        11 => ("CreateDirectory", vec![Text(p0)]),
        16 => {
            options = given(p2, RENAME);
            ("Rename", vec![Text(p0), Text(p1)])
        }
        17 => {
            options = given(p2, FULL_PATH);
            ("GetFullPathName", vec![Text(p0)])
        }
        18 => ("SearchPath", vec![Text(p1)]),
        20 => ("ExtractFile", vec![Text(p1)]),
        21 => {
            options = given(p1, DELETE);
            ("DeleteFile", vec![Text(p0)])
        }
        23 => {
            options = given(p1, RMDIR);
            ("RMDir", vec![Text(p0)])
        }
        27 if p2 == 1 => ("ReadEnvStr", vec![EnvironmentName(p1)]),
        27 => ("ExpandEnvStrings", vec![Text(p1)]),
        40 => {
            // ExecShellWait asks ShellExecuteEx for the process, SEE_MASK_NOCLOSEPROCESS.
            let name = if p4 & 0x40 != 0 {
                "ExecShellWait"
            } else {
                "ExecShell"
            };
            let mut fields = vec![Text(p0), Text(p1), Text(p2)];
            match p3 {
                0 => fields.push(fixed("SW_HIDE")),
                1 => {}
                2 => fields.push(fixed("SW_SHOWMINIMIZED")),
                3 => fields.push(fixed("SW_SHOWMAXIMIZED")),
                5 => fields.push(fixed("SW_SHOW")),
                7 => fields.push(fixed("SW_SHOWMINNOACTIVE")),
                8 => fields.push(fixed("SW_SHOWNA")),
                10 => fields.push(fixed("SW_SHOWDEFAULT")),
                other => fields.push(Field::Fixed(format!("show {other}"))),
            }
            options = given(p4, EXEC_SHELL);
            (name, fields)
        }
        41 if p2 & 1 != 0 => ("ExecWait", vec![Text(p0)]),
        41 => ("Exec", vec![Text(p0)]),
        // RegDLL and UnRegDLL keep the text they show while they run, CallInstDLL keeps none.
        44 if p2 != 0 => ("RegisterDLL", vec![Text(p0), Text(p1)]),
        44 => {
            if !pushed.is_empty() {
                keep = 2 + pushed.len();
            }
            taken = pushed;
            ("CallInstDLL", vec![Text(p0), Text(p1)])
        }
        45 => ("CreateShortcut", vec![Text(p0), Text(p1), Text(p2)]),
        46 => {
            options = given(p2, COPY_FILES);
            ("CopyFiles", vec![Text(p0), Text(p1)])
        }
        // Writes set parameter 4. A delete leaves the value at zero, and the key too for a section, and FlushINI leaves
        // everything but the file.
        48 if p4 == 1 => ("WriteINIStr", vec![Text(p3), Text(p0), Text(p1), Text(p2)]),
        48 if p0 == 0 => ("FlushINI", vec![Text(p3)]),
        48 if p1 == 0 => ("DeleteINISec", vec![Text(p3), Text(p0)]),
        48 => ("DeleteINIStr", vec![Text(p3), Text(p0), Text(p1)]),
        50 if p4 & 1 != 0 => {
            // DeleteRegKey keeps the view in its flags, as KEY_WOW64_32KEY and KEY_WOW64_64KEY moved one bit up, next to
            // the bit that marks a key.
            let view = if p4 & 0x400 != 0 { VIEW_32 } else { 0 }
                | if p4 & 0x200 != 0 { VIEW_64 } else { 0 };
            (options, keep) = (given(p4, DELETE_KEY), 2);
            ("DeleteRegKey", vec![root_key(p1, view), Text(p2)])
        }
        50 => {
            keep = 3;
            ("DeleteRegValue", vec![root_key(p1, 0), Text(p2), Text(p3)])
        }
        51 => {
            let name = match p5 {
                0 => "WriteRegNone",
                1 => "WriteRegStr",
                2 => "WriteRegExpandStr",
                3 => "WriteRegBin",
                4 => "WriteRegDWORD",
                7 => "WriteRegMultiStr",
                other => {
                    options = format!(" type {other}");
                    "WriteReg"
                }
            };
            // WriteRegBin, WriteRegMultiStr and WriteRegNone keep their data in the data block, not in the string table.
            // Their entries hold REG_BINARY in parameter 4 and the real type in parameter 5.
            let data = match (p4, p5) {
                (3, 0) => fixed("(REG_NONE data)"),
                (3, 3) => fixed("(REG_BINARY data)"),
                (3, 7) => fixed("(REG_MULTI_SZ data)"),
                (3, other) => Field::Fixed(format!("(type {other} data)")),
                _ => Text(p3),
            };
            keep = 4;
            (name, vec![root_key(p0, 0), Text(p1), Text(p2), data])
        }
        55 => {
            // FileOpen keeps the access it asks for, GENERIC_READ, GENERIC_WRITE or both.
            let mode = match p1 as u32 {
                0x8000_0000 => fixed("r"),
                0x4000_0000 => fixed("w"),
                0xc000_0000 => fixed("a"),
                other => Field::Fixed(format!("access {other:#x}")),
            };
            ("FileOpen", vec![Text(p3), mode])
        }
        61 => ("FindFirst", vec![Text(p2)]),
        62 => ("WriteUninstaller", vec![Text(p0)]),
        SELF_COPY => ("CopyAndRunItself", vec![Text(p0), Text(p1)]),
        _ => return None,
    };
    Some(Action {
        name: name.to_owned() + &options,
        fields,
        pushed: taken,
        keep,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn roots_show_their_view() {
        let hklm = 0x8000_0002_u32 as i32;
        assert_eq!(root_key(hklm, 0), fixed("HKLM"));
        assert_eq!(root_key(hklm | VIEW_64 as i32, 0), fixed("HKLM64"));
        assert_eq!(root_key(hklm, VIEW_32 | VIEW_64), fixed("HKLMANY"));
        assert_eq!(root_key(0x123, 0), fixed("root 0x123"));
    }

    #[test]
    fn numbers_without_a_name_are_grouped() {
        for (opcode, name) in [
            (41, "Exec"),
            (66, "op66"),
            (0, "op0"),
            (999, "op999"),
            (1000, "op1000 or more"),
            (-1, "op1000 or more"),
            (LOG_TEXT, "LogText"),
        ] {
            assert_eq!(count_name(opcode), name);
        }
    }

    #[test]
    fn delete_key_flags_exclude_each_other() {
        let name = |flags| {
            let entry = Entry {
                opcode: 50,
                parameters: [0, 0, 0, 0, flags, 0],
            };
            action(&entry, &[]).unwrap().name
        };
        assert_eq!(name(7), "DeleteRegKey /ifempty");
        assert_eq!(name(3), "DeleteRegKey /ifnosubkeys");
        assert_eq!(name(1), "DeleteRegKey");
        assert_eq!(name(0), "DeleteRegValue");
    }
}
