//! What a script loads and says, for the `script` command.

use std::fmt::Write as _;
use std::io::Write;

use crate::ax::{LIBDAT_COM, LIBDAT_DLL, Script};
use crate::error::Result;
use crate::output::Output;
use crate::text::{Encoding, escape};
use crate::tokens::References;

/// Runs of text in DS that nothing explains, which may be strings.
pub fn candidates(unexplained: &[u8]) -> impl Iterator<Item = &[u8]> {
    // A run of zeros is one part here, so a DS full of them costs little.
    unexplained
        .chunk_by(|a, b| (*a == 0) == (*b == 0))
        .filter(|part| part.len() >= 4 && !part.starts_with(&[0]))
}

pub fn write(
    script: &Script,
    references: &References,
    unexplained: &[u8],
    [encoding, candidate_encoding]: [Encoding; 2],
    out: &mut Output<impl Write>,
) -> Result<()> {
    let name = |index: i32, missing: &str| {
        let name = script.name(index);
        name.map_or(missing.to_owned(), |name| escape(&name))
    };
    let functions = script.functions_by_library();
    let by_flag = |flag: i32| {
        let libraries = script.libraries.iter().zip(&functions);
        libraries.filter(move |(library, _)| library.flag == flag)
    };
    out.line("[Imports]")?;
    for (library, functions) in by_flag(LIBDAT_DLL) {
        out.part(&name(library.name, "<dynamic library>"))?;
        // Any number of functions can have one long name.
        for function in functions {
            out.part("\t")?;
            out.part(&name(function.name, "<dynamic export>"))?;
        }
        out.line("")?;
    }
    for plugin in &script.plugins {
        let (library, function) = (name(plugin.library, ""), name(plugin.function, ""));
        let loaded = match plugin.flag {
            0 => "loaded at start".to_owned(),
            flag => format!("flag {flag}"),
        };
        out.line(&format!("{library}\t#regcmd {function} ({loaded})"))?;
    }
    for (position, (library, methods)) in by_flag(LIBDAT_COM).enumerate() {
        if position == 0 {
            out.line("\n[COM]")?;
        }
        let (iid, class) = script.com_interface(library);
        let mut line = format!("IID {{{iid}}}");
        // Writing to a String can't fail.
        if let Some((kind, class)) = class {
            let _ = write!(line, "\t{kind} {}", escape(&class));
        }
        for method in methods.iter().filter(|method| method.target >= 0) {
            let _ = write!(line, "\tvtable slot {}", method.target);
        }
        out.line(&line)?;
    }
    let mut title = Some("\n[Modules]");
    for (index, function) in script.functions.iter().enumerate() {
        if let Some(role) = function.role() {
            title.take().map_or(Ok(()), |title| out.line(title))?;
            let name = name(function.name, "");
            out.line(&format!("FINFO[{index}]\t{role}\t{name}"))?;
        }
    }
    let mut title = Some("\n[String literals]");
    for literal in references.literals(script) {
        title.take().map_or(Ok(()), |title| out.line(title))?;
        out.line(&escape(&encoding.decode(literal)))?;
    }
    out.line("\n[Text candidates from DS]")?;
    for candidate in candidates(unexplained) {
        out.line(&escape(&candidate_encoding.decode(candidate)))?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::io;

    use super::*;

    /// The size of the longest write.
    struct Longest(usize);

    impl Write for Longest {
        fn write(&mut self, data: &[u8]) -> io::Result<usize> {
            self.0 = self.0.max(data.len());
            Ok(data.len())
        }

        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    #[test]
    fn functions_that_share_a_long_name_are_not_held_in_memory() {
        // A library and 100 functions of it, all with the only name of DS.
        let library = [LIBDAT_DLL, 0, 0, -1].map(i32::to_le_bytes);
        let function = [-3 << 16, 0, 0, 0, 0, 0, 0].map(i32::to_le_bytes);
        let functions = function.as_flattened().repeat(100);
        let names = [vec![b'a'; 1000], vec![0]].concat();
        let mut header = [0; 28];
        header[0] = u32::from_le_bytes(*b"HSP3");
        header[1] = 0x360;
        header[4] = 112;
        let mut end = 112;
        let sections = [
            (6, &names[..]),
            (12, library.as_flattened()),
            (14, &functions),
        ];
        for (field, section) in sections {
            header[field] = end;
            header[field + 1] = section.len() as u32;
            end += section.len() as u32;
        }
        header[3] = end;
        let header = header.map(u32::to_le_bytes);
        let sections = sections.map(|(_, section)| section).concat();
        let file = [header.as_flattened(), &sections].concat();
        let script = Script::read(&file, None).unwrap();
        let references = References::read(&script).unwrap();
        let mut longest = Longest(0);
        let mut out = Output::new(&mut longest);
        write(&script, &references, &[], [Encoding::Cp932; 2], &mut out).unwrap();
        assert_eq!(longest.0, 1000);
    }
}
