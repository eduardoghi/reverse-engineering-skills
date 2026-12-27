//! The metadata of an installer, called setup-0, and what the commands read from it.

use std::ffi::OsStr;
use std::ops::Range;

use chacha20::XChaCha20;

use crate::TOOL;
use crate::block::{self, Format};
use crate::common::complain;
use crate::crypto::{Checksum, Kdf, Key, Scheme, Special};
use crate::cursor::{Cursor, array, i32_at, u8_at, u16_at, u32_at};
use crate::error::{Error, Result, fail};
use crate::layout::{COMPRESSION, LAYOUTS, Layout, MODIFIED, MODIFIED_COMPRESSION, Method};
use crate::layout::{Shape, shape};
use crate::output::utf16;
use crate::pe;
use crate::source::Source;
use crate::table::{self, SETUP_ID, Table};

/// Entries that a command would print or extract. Real installers stay below a few tens of thousands.
const MAX_ENTRIES: usize = 1 << 20;
/// Entries of all the tables. Checking the ones that no command shows takes time as well.
const MAX_CHECKED_ENTRIES: usize = 1 << 24;
/// Where 6.4 keeps the password test in the header, before the salt, the iterations and the nonce.
const HEADER_PASSWORD_TEST: usize = 94;
/// Size of the encryption header, which came in 6.5.
const ENCRYPTION_HEADER: usize = 53;

/// Positions of the strings that the commands read, in the records of Shared.Struct.pas.
pub mod header {
    pub const APP_NAME: usize = 0;
    pub const APP_ID: usize = 2;
    pub const APP_PUBLISHER: usize = 4;
    pub const APP_VERSION: usize = 9;
    /// The compiled script, among the byte strings.
    pub const CODE: usize = 3;
    /// SevenZipLibraryName. It exists from 6.5 on, and 7.1.1 dropped the BaseFilename that came before it.
    pub fn seven_zip(version: &str) -> usize {
        if version == "7.1.1" { 32 } else { 33 }
    }
}

pub struct Entry<'a> {
    strings: Vec<&'a [u8]>,
    pub fixed: &'a [u8],
}

impl<'a> Entry<'a> {
    fn read(cursor: &mut Cursor<'a>, shape: Shape) -> Result<Self> {
        let mut strings = Vec::with_capacity(shape.strings);
        for _ in 0..shape.strings {
            strings.push(cursor.utf16()?);
        }
        for _ in 0..shape.ansi {
            cursor.blob()?;
        }
        let fixed = cursor.take(shape.fixed)?;
        Ok(Entry { strings, fixed })
    }

    /// Checks an entry without keeping it.
    fn skip(cursor: &mut Cursor, shape: Shape) -> Result<()> {
        for _ in 0..shape.strings {
            cursor.utf16()?;
        }
        for _ in 0..shape.ansi {
            cursor.blob()?;
        }
        cursor.take(shape.fixed).map(|_| ())
    }

    /// The UTF-16 text at this position, or nothing in a format that doesn't have it.
    pub fn raw(&self, index: usize) -> &'a [u8] {
        self.strings.get(index).copied().unwrap_or_default()
    }

    /// The text as a name that a file can have, with U+FFFD for each unpaired surrogate.
    pub fn text(&self, index: usize) -> String {
        let chars = utf16(self.raw(index));
        chars
            .map(|char| char.unwrap_or(char::REPLACEMENT_CHARACTER))
            .collect()
    }
}

/// Entries of one kind. Only their positions are kept, so that many small ones don't take many times their size.
#[derive(Default)]
pub struct Section {
    shape: Shape,
    starts: Vec<u32>,
}

impl Section {
    pub fn len(&self) -> usize {
        self.starts.len()
    }

    pub fn entries<'a>(&'a self, setup: &'a Setup) -> impl Iterator<Item = Result<Entry<'a>>> {
        self.starts
            .iter()
            .map(|&start| Entry::read(&mut Cursor::new(&setup.data, start as usize), self.shape))
    }
}

#[derive(Default)]
pub struct Sections {
    pub languages: Section,
    pub dirs: Section,
    pub files: Section,
    pub icons: Section,
    pub ini: Section,
    pub registry: Section,
    pub install_delete: Section,
    pub uninstall_delete: Section,
    pub run: Section,
    pub uninstall_run: Section,
}

#[derive(Clone, Copy)]
pub enum Digest {
    Sha1,
    Sha256,
    Xxh128,
}

impl Digest {
    pub fn name(self) -> &'static str {
        match self {
            Digest::Sha1 => "sha1",
            Digest::Sha256 => "sha256",
            Digest::Xxh128 => "xxh128",
        }
    }
}

pub struct Location {
    pub first_slice: i32,
    pub last_slice: i32,
    pub start_offset: u64,
    pub chunk_suboffset: u64,
    pub size: u64,
    pub compressed_size: u64,
    pub digest: Vec<u8>,
    pub digest_kind: Digest,
    pub call_filter: bool,
    pub encrypted: bool,
    pub compressed: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Encryption {
    None,
    Files,
    Full,
    Unknown,
}

impl Encryption {
    pub fn name(self) -> &'static str {
        match self {
            Encryption::None => "none",
            Encryption::Files => "files",
            Encryption::Full => "full",
            Encryption::Unknown => "unknown",
        }
    }
}

/// The format of an installer.
#[derive(Clone, Copy)]
pub struct Release {
    pub modified: bool,
    pub layout: Layout,
}

impl Release {
    /// Finds the format that the ID at the start of the metadata names.
    fn read(source: &Source, pos: u64, modified: bool) -> Result<Self> {
        let id = source.bytes(pos, 64)?;
        let Some((version, unicode)) = setup_id(&id) else {
            return fail(format!(
                "no setup data at {pos:#x}, the installer may use a modified format"
            ));
        };
        let mut parts = version.split('.');
        if parts.clone().any(str::is_empty) {
            return fail(format!("format {version} isn't a version number"));
        }
        if version == "5.5.7" && !unicode {
            return fail("format 5.5.7 without Unicode is older than 6.0, use innoextract");
        }
        let Some(&layout) = LAYOUTS.iter().find(|layout| layout.version == version) else {
            let first = parts.next().unwrap_or_default().parse::<u64>();
            return fail(if first.is_ok_and(|first| first < 6) {
                format!("format {version} is older than 6.0, use innoextract")
            } else {
                format!("format {version} isn't known, the newest here is 7.1.1")
            });
        };
        if modified && version != MODIFIED.version {
            return fail(format!(
                "modified build of format {version} isn't known, only {} can be read",
                MODIFIED.version
            ));
        }
        let layout = if modified { MODIFIED } else { layout };
        Ok(Release { modified, layout })
    }

    pub fn version(&self) -> &'static str {
        self.layout.version
    }

    fn is_from(&self, version: &str) -> bool {
        self.version() >= version
    }
}

/// The version in the ID at the start of the metadata, and whether it is a Unicode build.
fn setup_id(raw: &[u8]) -> Option<(&str, bool)> {
    let rest = raw.strip_prefix(SETUP_ID)?;
    let is_version = |byte: &&u8| byte.is_ascii_digit() || **byte == b'.';
    let (version, rest) = rest.split_at(rest.iter().take_while(is_version).count());
    let rest = rest.strip_prefix(b")")?;
    let version = str::from_utf8(version).ok()?;
    (!version.is_empty()).then_some((version, rest.starts_with(b" (u)")))
}

/// A TSetupVersionData as the documentation of Inno Setup writes it, such as 6.1sp1, or nothing when it isn't set.
/// The version of Windows 9x that comes first is ignored, because no engine since 5.5 runs there.
pub fn windows_version(fixed: &[u8], pos: usize) -> Result<String> {
    let (version, pack) = (u32_at(fixed, pos + 4)?, u16_at(fixed, pos + 8)?);
    if version == 0 && pack == 0 {
        return Ok(String::new());
    }
    let mut text = format!("{}.{}", version >> 24, version >> 16 & 0xFF);
    if version & 0xFFFF != 0 {
        text += &format!(".{}", version & 0xFFFF);
    }
    if pack != 0 {
        text += &format!("sp{}", pack >> 8);
        if pack & 0xFF != 0 {
            text += &format!(".{}", pack & 0xFF);
        }
    }
    Ok(text)
}

/// What the metadata says.
pub struct Contents {
    pub sections: Sections,
    pub compression: Method,
    /// The versions of Windows the whole installer is limited to.
    pub min_version: String,
    pub below_version: String,
    /// The DLLs that Setup writes to its temporary directory and loads before anything else.
    libraries: Vec<(&'static str, Range<usize>)>,
    /// Whether the script was compiled for a 64-bit engine, or None when only the engine tells.
    pub code_is_64bit: Option<bool>,
    /// How many locations the second block should have.
    locations: usize,
}

impl Contents {
    fn read(data: &[u8], release: Release) -> Result<Self> {
        const NO_FIT: &str = "the layout doesn't fit this file";
        let layout = release.layout;
        let has_issig = release.is_from("6.5");
        let mut sections = Sections::default();
        let mut cursor = Cursor::new(data, 0);
        let header = Entry::read(&mut cursor, layout.header)?;
        // In the order of the counts and of the entries. The ones without a section are only checked.
        let kinds = [
            (layout.language, Some(&mut sections.languages)),
            (shape(2, 0, 4), None),  // messages
            (shape(0, 1, 0), None),  // permissions
            (shape(4, 0, 30), None), // types
            (layout.component, None),
            (layout.task, None),
            (shape(7, 0, 27), Some(&mut sections.dirs)),
            (shape(3, 0, 0), None), // ISSigKeys
            (layout.file, Some(&mut sections.files)),
            (shape(0, 0, 0), None), // locations, which have a block of their own
            (layout.icon, Some(&mut sections.icons)),
            (shape(10, 0, 21), Some(&mut sections.ini)),
            (layout.registry, Some(&mut sections.registry)),
            (shape(7, 0, 21), Some(&mut sections.install_delete)),
            (shape(7, 0, 21), Some(&mut sections.uninstall_delete)),
            (layout.run, Some(&mut sections.run)),
            (layout.run, Some(&mut sections.uninstall_run)),
        ];
        let mut fixed = Cursor::new(header.fixed, 0);
        let mut counts = [0; 17];
        let (mut kept, mut checked, mut locations) = (0, 0, 0);
        for (index, (count, (_, section))) in counts.iter_mut().zip(&kinds).enumerate() {
            // ISSigKeys came in 6.5, and earlier headers don't have its count.
            if index == 7 && !has_issig {
                continue;
            }
            *count = match usize::try_from(fixed.i32()?) {
                Ok(count) if count <= data.len() => count,
                _ => return fail(format!("entry counts make no sense, {NO_FIT}")),
            };
            checked += *count;
            kept += if section.is_some() { *count } else { 0 };
            if index == 9 {
                locations = *count;
            }
        }
        for (total, limit) in [
            (checked, MAX_CHECKED_ENTRIES),
            (kept, MAX_ENTRIES),
            (locations, MAX_ENTRIES),
        ] {
            if total > limit {
                return fail(format!("{total} entries are more than an installer has"));
            }
        }
        let code_is_64bit = match layout.version {
            // CompiledCodeVersion, with 64-bit PascalScript in its high bit.
            "7.0.0.3" | "7.1.1" => Some(fixed.u32()? >> 31 == 1),
            // The previews compile the script for the engine they embed.
            "7.0.0.1" => None,
            _ => Some(false),
        };
        let methods: &[Method] = if release.modified {
            &MODIFIED_COMPRESSION
        } else {
            &COMPRESSION
        };
        let method = u8_at(header.fixed, layout.compress_offset)?;
        let Some(&compression) = methods.get(usize::from(method)) else {
            return fail(format!("unknown compression method, {NO_FIT}"));
        };
        for ((shape, mut section), count) in kinds.into_iter().zip(counts) {
            for _ in 0..count {
                if let Some(section) = &mut section {
                    section.shape = shape;
                    section.starts.push(cursor.pos as u32); // a block has at most 256 MiB
                }
                Entry::skip(&mut cursor, shape)?;
            }
        }
        skip_images(&mut cursor, release)?;
        let mut libraries = Vec::new();
        for name in library_names(&header, release, compression)? {
            let size = stream(&mut cursor, name)?.len();
            libraries.push((name, cursor.pos - size..cursor.pos));
        }
        if cursor.left() > 0 {
            let left = cursor.left();
            complain(
                TOOL,
                &format!("{left} bytes after the metadata, which Setup doesn't read"),
            );
        }
        Ok(Contents {
            sections,
            compression,
            min_version: windows_version(header.fixed, fixed.pos)?,
            below_version: windows_version(header.fixed, fixed.pos + 10)?,
            libraries,
            code_is_64bit,
            locations,
        })
    }
}

/// A length and that many bytes, the way Setup keeps images and DLLs after the entries.
fn stream<'a>(cursor: &mut Cursor<'a>, what: &str) -> Result<&'a [u8]> {
    match usize::try_from(cursor.i32()?) {
        Ok(size) if size <= cursor.left() => cursor.take(size),
        _ => fail(format!(
            "no {what} after the entries, the layout doesn't fit this file"
        )),
    }
}

/// 5.5 stores exactly one wizard image and one small image. From 6.0 on each of the two is a list with its count, 6.6 adds
/// the same lists for the dark style and 6.7 a list of background images to each style. A dark list with a count of -1 is
/// the same as the other one.
fn skip_images(cursor: &mut Cursor, release: Release) -> Result<()> {
    const IMAGES: &str = "wizard images";
    let lists = if release.is_from("6.7") {
        6
    } else if release.is_from("6.6") {
        4
    } else {
        2
    };
    for _ in 0..lists {
        let count = if release.is_from("6.0") {
            cursor.i32()?
        } else {
            1
        };
        // An image is at least the 4 bytes of its length, so a wrong count ends at the end of the data.
        if count < -1 {
            return fail("no wizard images after the entries, the layout doesn't fit this file");
        }
        for _ in 0..count {
            stream(cursor, IMAGES)?;
        }
    }
    Ok(())
}

fn library_names(
    header: &Entry,
    release: Release,
    compression: Method,
) -> Result<Vec<&'static str>> {
    let mut names = Vec::new();
    if matches!(compression, Method::Zip | Method::Bzip2) {
        names.push("_isdecmp.dll");
    }
    // shEncryptionUsed, in the set of options that ends the header. ARC4 came in a DLL until 6.3.
    let (options, bit) = match release.version() {
        "5.5.7" => (6, 5),
        "6.3.0" => (7, 4),
        _ => (6, 4),
    };
    let options = u8_at(header.fixed, header.fixed.len() + 4 - options)?;
    if !release.is_from("6.4") && options >> bit & 1 == 1 {
        names.push("_iscrypt.dll");
    }
    let seven_zip = header.raw(header::seven_zip(release.version()));
    if release.is_from("6.5") && !seven_zip.is_empty() {
        names.push("_is7z.dll");
    }
    Ok(names)
}

pub struct Setup {
    pub source: Source,
    pub table: Table,
    pub release: Release,
    pub format: Format,
    pub encryption: Encryption,
    pub contents: Contents,
    scheme: Option<Scheme>,
    key: Option<Key>,
    data: Vec<u8>,
    location_data: Vec<u8>,
    /// Files whose data is stored without an entry that uses it, so Setup never installs them.
    pub unused: usize,
}

impl Setup {
    pub fn open(name: &OsStr, password: Option<&OsStr>) -> Result<Self> {
        let source = Source::open(name)?;
        let (table, checksum) = table::find(&source)?;
        let modified = checksum == Checksum::Xxh32;
        let release = Release::read(&source, table.setup_offset, modified)?;
        let format = Format {
            checksum,
            wide: release.is_from("6.7"),
        };
        let mut pos = table.setup_offset + 64;
        let mut encryption = Encryption::None;
        let mut scheme = None;
        if release.is_from("6.5") {
            let header;
            (encryption, header) = encryption_header(&source, pos, format)?;
            scheme = Some(header);
            pos += ENCRYPTION_HEADER as u64;
        }
        let mut key = None;
        if encryption == Encryption::Full {
            let (Some(password), Some(scheme)) = (password, &scheme) else {
                return fail(format!(
                    "format {} with everything encrypted, nothing can be read without --password",
                    release.version()
                ));
            };
            key = Some(scheme.unlock(password)?);
        }
        // Only full encryption has a key at this point.
        let cipher = |context| Some(scheme.as_ref()?.special(key.as_ref()?, context));
        let (data, pos) = block::read(&source, pos, format, cipher(Special::SetupBlock))?;
        let locations = cipher(Special::LocationsBlock);
        let (location_data, _) = block::read(&source, pos, format, locations)?;
        let contents = Contents::read(&data, release)?;
        let mut setup = Setup {
            source,
            table,
            release,
            format,
            encryption,
            contents,
            scheme,
            key,
            data,
            location_data,
            unused: 0,
        };
        setup.check_locations()?;
        if setup.scheme.is_none() && release.is_from("6.4") {
            setup.scheme = Some(header_scheme(setup.header()?.fixed, release.modified)?);
        }
        if let Some(password) = password.filter(|_| setup.encryption == Encryption::Files) {
            let Some(scheme) = &setup.scheme else {
                let version = release.version();
                return fail(format!(
                    "format {version} uses ARC4, decrypting it needs innoextract"
                ));
            };
            setup.key = Some(scheme.unlock(password)?);
        }
        Ok(setup)
    }

    /// Whether a password can decrypt the files here, which isn't so with ARC4.
    pub fn is_unlockable(&self) -> bool {
        self.scheme.is_some()
    }

    pub fn is_unlocked(&self) -> bool {
        self.key.is_some()
    }

    /// The decryption of the chunk of a file, or nothing when it isn't encrypted. Its offset was a signed 32 bits before 6.5.2,
    /// and the nonce takes it sign-extended.
    pub fn chunk_cipher(&self, file: &Location) -> Option<XChaCha20> {
        let offset = if self.has_wide_offsets() {
            file.start_offset as i64
        } else {
            i64::from(file.start_offset as u32 as i32)
        };
        let key = self.key.as_ref().filter(|_| file.encrypted)?;
        Some(self.scheme.as_ref()?.cipher(key, offset, file.first_slice))
    }

    fn has_wide_offsets(&self) -> bool {
        self.release.is_from("6.5.2")
    }

    pub fn header(&self) -> Result<Entry<'_>> {
        Entry::read(&mut Cursor::new(&self.data, 0), self.release.layout.header)
    }

    /// The compiled [Code] script.
    pub fn code(&self) -> Result<&[u8]> {
        let mut cursor = Cursor::new(&self.data, 0);
        let before = shape(self.release.layout.header.strings, header::CODE, 0);
        Entry::skip(&mut cursor, before)?;
        cursor.blob()
    }

    pub fn libraries(&self) -> impl Iterator<Item = (&'static str, &[u8])> {
        let libraries = self.contents.libraries.iter();
        libraries.map(|(name, at)| (*name, self.data.get(at.clone()).unwrap_or_default()))
    }

    fn check_locations(&mut self) -> Result<()> {
        let (count, size) = (self.contents.locations, self.release.layout.location);
        let found = self.location_data.len();
        if found != count * size {
            return fail(format!(
                "{found} bytes of file locations for {count} entries of {size}, \
                 the layout doesn't fit this file"
            ));
        }
        for index in 0..count {
            if self.location(index)?.encrypted && self.encryption == Encryption::None {
                self.encryption = Encryption::Files;
            }
        }
        let mut unused = vec![true; count];
        for entry in self.contents.sections.files.entries(self) {
            let location = self.file_location(&entry?)?;
            if let Some(unused) = location.and_then(|index| unused.get_mut(index)) {
                *unused = false;
            }
        }
        self.unused = unused.into_iter().filter(|unused| *unused).count();
        Ok(())
    }

    /// How many bytes come after everything the installer uses, without its signature, and where they start. It finds what
    /// was only appended. All the sizes are claims of the file, so one that was edited can cover the bytes.
    pub fn after_end(&self) -> Result<Option<(u64, u64)>> {
        let position = self.table.engine_offset;
        let mut end = match block::header(&self.source, position, self.format) {
            // The engine comes last. The size in the table is easier to change than the one of the engine.
            Ok((start, stored, _)) => start.saturating_add(stored),
            Err(Error::Installer(_)) => self.table.total_size,
            Err(error) => return Err(error),
        };
        let (mut count, mut first) = (0, None);
        let len = self.source.len;
        for (start, stop) in pe::signatures(&self.source)?
            .into_iter()
            .chain([(len, len)])
        {
            // A signature starts at a multiple of 8, and so does what follows it.
            let gap = start.saturating_sub(end);
            if gap >= 8
                || self
                    .source
                    .bytes(end, gap as usize)?
                    .iter()
                    .any(|byte| *byte != 0)
            {
                count += gap;
                first.get_or_insert(end);
            }
            end = end.max(stop);
        }
        Ok(first.map(|first| (count, first)))
    }

    pub fn locations(&self) -> impl Iterator<Item = Result<Location>> {
        (0..self.contents.locations).map(|index| self.location(index))
    }

    pub fn location(&self, index: usize) -> Result<Location> {
        let size = self.release.layout.location;
        let raw = index * size..(index + 1) * size;
        let mut record = Cursor::new(self.location_data.get(raw).unwrap_or_default(), 0);
        let (digest_kind, digest_size) = match size {
            71 => (Digest::Xxh128, 16),
            74 | 75 => (Digest::Sha1, 20),
            _ => (Digest::Sha256, 32),
        };
        let (first_slice, last_slice) = (record.i32()?, record.i32()?);
        let start_offset = if self.has_wide_offsets() {
            u64::from_le_bytes(record.array()?)
        } else {
            record.u32()?.into()
        };
        let mut numbers = [0; 3];
        for number in &mut numbers {
            *number = i64::from_le_bytes(record.array()?);
        }
        if first_slice < 0 || last_slice < 0 || numbers.iter().any(|&number| number < 0) {
            return fail(format!("negative size or offset in file location {index}"));
        }
        let [chunk_suboffset, file_size, compressed_size] = numbers.map(i64::cast_unsigned);
        let mut digest = record.take(digest_size)?.to_vec();
        if matches!(digest_kind, Digest::Xxh128) {
            digest.reverse(); // stored as a little-endian number, printed the way xxhash does
        }
        record.take(16)?; // timestamp and file version
        let flags = u16::from(record.u8()?);
        // The flags took two bytes until 6.4.2, with others among them.
        let bits = if record.left() > 0 {
            [4, 6, 7]
        } else {
            [2, 3, 4]
        };
        let [call_filter, encrypted, compressed] = bits.map(|bit| flags >> bit & 1 == 1);
        Ok(Location {
            first_slice,
            last_slice,
            start_offset,
            chunk_suboffset,
            size: file_size,
            compressed_size,
            digest,
            digest_kind,
            call_filter,
            encrypted,
            compressed,
        })
    }

    /// Index of the data of a file entry, or None for one that isn't stored in the installer.
    pub fn file_location(&self, entry: &Entry) -> Result<Option<usize>> {
        let index = i32_at(entry.fixed, 33 * self.release.layout.file.ansi + 20)?;
        match usize::try_from(index) {
            Ok(index) if index < self.contents.locations => Ok(Some(index)),
            Err(_) if index == -1 => Ok(None),
            _ => fail(format!(
                "a file entry points to location {index}, which doesn't exist"
            )),
        }
    }

    /// One byte of the options of a file entry. The bitness comes before them from 7.0.0.3 on.
    pub fn file_options(&self, entry: &Entry, byte: usize) -> Result<u8> {
        let bitness = usize::from(self.release.is_from("7.0.0.3"));
        let start = 33 * self.release.layout.file.ansi + 38 + bitness;
        u8_at(entry.fixed, start + byte)
    }
}

/// A checksum, the use of encryption, salt, iterations, nonce and password test, which 6.5 and later keep before the
/// metadata.
fn encryption_header(source: &Source, pos: u64, format: Format) -> Result<(Encryption, Scheme)> {
    let raw = source.bytes(pos, ENCRYPTION_HEADER)?;
    let covered = raw.get(4..).unwrap_or_default();
    if raw.len() < ENCRYPTION_HEADER || format.checksum.of(covered) != u32_at(&raw, 0)? {
        return fail("bad CRC in the encryption header");
    }
    let encryption = match u8_at(&raw, 4)? {
        0 => Encryption::None,
        1 => Encryption::Files,
        2 => Encryption::Full,
        _ => Encryption::Unknown,
    };
    let scheme = Scheme {
        kdf: Kdf::Pbkdf2 {
            salt: array(&raw, 5)?,
            iterations: i32_at(&raw, 21)?,
        },
        nonce: array(&raw, 25)?,
        test: array(&raw, 49)?,
    };
    Ok((encryption, scheme))
}

/// The same fields in the header, where 6.4 keeps them.
fn header_scheme(fixed: &[u8], modified: bool) -> Result<Scheme> {
    let start = HEADER_PASSWORD_TEST + 4;
    let (kdf, size) = if modified {
        let salt = array(fixed, start)?;
        (Kdf::Blake2b { salt }, 64)
    } else {
        let salt = array(fixed, start)?;
        let iterations = i32_at(fixed, start + 16)?;
        (Kdf::Pbkdf2 { salt, iterations }, 16)
    };
    Ok(Scheme {
        kdf,
        // After the salt and the iterations, which the modified build also has and ignores.
        nonce: array(fixed, start + size + 4)?,
        test: array(fixed, HEADER_PASSWORD_TEST)?,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn versions_read_like_the_documentation() {
        let version = |number: u32, pack: u16| {
            let raw = [&[0; 4][..], &number.to_le_bytes(), &pack.to_le_bytes()].concat();
            windows_version(&raw, 0).unwrap()
        };
        assert_eq!(version(0, 0), "");
        assert_eq!(version(0x0601_0000, 0x0100), "6.1sp1");
        assert_eq!(version(0x0601_0000, 0x0203), "6.1sp2.3");
        assert_eq!(version(0x0A00_4563, 0), "10.0.17763");
    }

    #[test]
    fn setup_ids_are_read_whole() {
        let ids: [(&[u8], _); 4] = [
            (b"5.5.7) (u)", Some(("5.5.7", true))),
            (b"6.4.0.1)\0", Some(("6.4.0.1", false))),
            (b"6.4.0.1", None),
            (b")", None),
        ];
        for (id, expected) in ids {
            let raw = [SETUP_ID, id].concat();
            assert_eq!(setup_id(&raw), expected);
        }
    }

    #[test]
    fn the_nonce_comes_after_the_salt_of_each_build() {
        // Each byte is its own position. The nonce has 4 bytes of iterations before it.
        let fixed: Vec<_> = (0..=255).collect();
        let read = |modified| header_scheme(&fixed, modified).unwrap();
        let [official, modified] = [false, true].map(read);
        assert!(matches!(
            official.kdf,
            Kdf::Pbkdf2 {
                salt: [98, .., 113],
                iterations: 0x7574_7372
            }
        ));
        assert_eq!(official.nonce, array(&fixed, 118).unwrap());
        assert!(matches!(
            modified.kdf,
            Kdf::Blake2b {
                salt: [98, .., 161]
            }
        ));
        assert_eq!(modified.nonce, array(&fixed, 166).unwrap());
        assert_eq!([official.test, modified.test], [[94, 95, 96, 97]; 2]);
    }
}
