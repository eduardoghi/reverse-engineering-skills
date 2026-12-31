//! Who a file belongs to and who can open it, read from the bytes of a security descriptor.
//!
//! Windows gives and takes a descriptor in the self-relative format, whose bytes [MS-DTYP] fixes in
//! 2.4.6 (`SECURITY_DESCRIPTOR`), 2.4.5 (`ACL`), 2.4.4.1 (`ACE_HEADER`) and 2.4.2.2 (`SID`). Every
//! offset and size in it is checked here, so what is written from it points only inside itself.

use std::fmt;

const DACL_PRESENT: u16 = 0x0004;
const SACL_PRESENT: u16 = 0x0010;
/// Asks Windows to keep `DACL_AUTO_INHERITED`, which it clears otherwise.
const DACL_AUTO_INHERIT_REQ: u16 = 0x0100;
/// The entries of the folder are marked and follow it.
const DACL_AUTO_INHERITED: u16 = 0x0400;
const DACL_PROTECTED: u16 = 0x1000;
const SELF_RELATIVE: u16 = 0x8000;
/// The entry came from the folder.
const INHERITED: u8 = 0x10;
const REVISION: u8 = 1;
const HEADER: usize = 20;
const LIST_HEADER: usize = 8;

/// The owner, the group, the access list and the integrity label of a file, with its resource
/// attributes and its central policy. Of what Windows audits there is only whether there can be any,
/// since reading that takes a privilege.
///
/// Two are equal when they say the same, also about what is inherited from the folder.
#[derive(Clone, PartialEq, Eq)]
pub struct Security {
    owner: Vec<u8>,
    group: Vec<u8>,
    /// `None` lets everyone do everything, and an empty list lets nobody do anything.
    access: Option<List>,
    /// Whether the access list takes nothing from the folder.
    is_protected: bool,
    /// Whether Windows says that the list was made with marks for what comes from the folder.
    is_auto_inherited: bool,
    /// The entries that aren't about access. Whether they are inherited isn't kept.
    labels: Option<List>,
    /// Whether the file has a list for the labels and the audit entries, also one that looks empty.
    has_system_list: bool,
}

#[derive(Clone)]
struct List {
    revision: u8,
    entries: Vec<Vec<u8>>,
}

/// The revision only tells which kinds of entry there can be, and Windows may write another one.
impl PartialEq for List {
    fn eq(&self, other: &Self) -> bool {
        self.entries == other.entries
    }
}

impl Eq for List {}

impl Security {
    /// Reads a self-relative descriptor, and returns `None` if a part of it isn't whole.
    pub fn parse(bytes: &[u8]) -> Option<Self> {
        let control = u16_at(bytes, 2)?;
        if *bytes.first()? != REVISION || control & SELF_RELATIVE == 0 {
            return None;
        }
        let list = |is_present, at| match u32_at(bytes, at)? {
            0 => Some(None),
            _ if control & is_present == 0 => Some(None),
            start => List::parse(bytes.get(start..)?).map(Some),
        };
        let labels = list(SACL_PRESENT, 12)?;
        Some(Self {
            owner: sid(bytes, u32_at(bytes, 4)?)?,
            group: sid(bytes, u32_at(bytes, 8)?)?,
            access: list(DACL_PRESENT, 16)?,
            is_protected: control & DACL_PROTECTED != 0,
            is_auto_inherited: control & DACL_AUTO_INHERITED != 0,
            has_system_list: labels.is_some(),
            labels: labels
                .map(|labels| labels.as_own())
                .filter(|labels| !labels.entries.is_empty()),
        })
    }

    /// Whether both let the same people do the same, wherever the entries came from.
    #[cfg(test)]
    pub(crate) fn is_as_closed_as(&self, other: &Self) -> bool {
        let entries = |one: &Self| one.access.as_ref().map(List::as_own);
        (&self.owner, &self.group, &self.labels) == (&other.owner, &other.group, &other.labels)
            && entries(self) == entries(other)
    }

    /// Whether the file can have audit entries, or others that take a privilege to read.
    ///
    /// Who asks only for the labels gets the list of the file without the entries that it can't read, and
    /// no list when the file has none, as [MS-FSA] 2.1.5.14 says and NTFS, ReFS and a share of Windows
    /// do. So an empty list hides something, but for one without entries that ReFS can keep, and one with
    /// a label can. Samba gives no list to who can't read all of it.
    pub fn can_be_audited(&self) -> bool {
        self.has_system_list
    }

    /// Whether the entries that can be read are any, as an integrity label.
    pub fn has_labels(&self) -> bool {
        self.labels.is_some()
    }

    /// Whether both say the same but for whether they can be audited, which the folder decides for a
    /// new file.
    pub fn is_same_access(&self, other: &Self) -> bool {
        let has_system_list = other.has_system_list;
        *other
            == Self {
                has_system_list,
                ..self.clone()
            }
    }

    /// Whether both have the same owner.
    pub fn has_owner_of(&self, other: &Self) -> bool {
        self.owner == other.owner
    }

    /// The same, with one more entry before the others of the access list, which lets the owner of
    /// `other` change the list and nothing else. `None` without an access list.
    pub fn letting_change_access(&self, other: &Self) -> Option<Self> {
        let mut access = self.access.clone()?;
        // An entry that allows, with no flags, its size, WRITE_DAC and the SID.
        let size = ((8 + other.owner.len()) as u16).to_le_bytes();
        let mask = 0x0004_0000_u32.to_le_bytes();
        let entry = [&[0, 0][..], &size, &mask, &other.owner].concat();
        access.entries.insert(0, entry);
        Some(Self {
            access: Some(access),
            ..self.clone()
        })
    }

    /// The descriptor to create a file with, so that it gets this access and nothing of the folder.
    pub(crate) fn for_new_file(&self) -> Vec<u8> {
        // Without DACL_PROTECTED the entries that the folder gives would be added, and Windows could
        // leave out the ones marked as inherited.
        let mut control = SELF_RELATIVE | DACL_PRESENT | DACL_PROTECTED;
        if self.labels.is_some() {
            control |= SACL_PRESENT;
        }
        let access = self.access.as_ref().map(List::as_own);
        write(
            control,
            [
                &self.owner,
                &self.group,
                &to_bytes(&self.labels),
                &to_bytes(&access),
            ],
        )
    }

    /// The access list alone as it is, with what it says about the folder.
    pub(crate) fn for_access_alone(&self) -> Vec<u8> {
        let mut control = SELF_RELATIVE | DACL_PRESENT;
        if self.is_protected {
            control |= DACL_PROTECTED;
        }
        if self.is_auto_inherited {
            control |= DACL_AUTO_INHERITED | DACL_AUTO_INHERIT_REQ;
        }
        write(control, [&[], &[], &[], &to_bytes(&self.access)])
    }
}

/// A descriptor with an owner, a group, an audit list and an access list. One that is empty isn't
/// there, which for the access list lets everyone in.
fn write(control: u16, parts: [&[u8]; 4]) -> Vec<u8> {
    let mut bytes = vec![REVISION, 0];
    bytes.extend(control.to_le_bytes());
    let mut end = HEADER;
    for part in parts {
        let start = if part.is_empty() { 0 } else { end };
        bytes.extend((start as u32).to_le_bytes());
        end += part.len();
    }
    bytes.extend(parts.concat());
    bytes
}

fn to_bytes(list: &Option<List>) -> Vec<u8> {
    list.as_ref().map_or_else(Vec::new, List::to_bytes)
}

impl List {
    fn parse(bytes: &[u8]) -> Option<Self> {
        let mut left = bytes.get(LIST_HEADER..usize::from(u16_at(bytes, 2)?))?;
        let mut entries = Vec::new();
        for _ in 0..u16_at(bytes, 4)? {
            let size = usize::from(u16_at(left, 2)?);
            // An entry has at least its kind, flags and size, and the next one starts aligned.
            if size < 4 || size % 4 != 0 {
                return None;
            }
            let (entry, rest) = left.split_at_checked(size)?;
            entries.push(entry.to_vec());
            left = rest;
        }
        let revision = *bytes.first()?;
        Some(Self { revision, entries })
    }

    /// The same entries, as the ones of the file itself.
    fn as_own(&self) -> Self {
        let mut own = self.clone();
        for flags in own.entries.iter_mut().filter_map(|entry| entry.get_mut(1)) {
            *flags &= !INHERITED;
        }
        own
    }

    fn to_bytes(&self) -> Vec<u8> {
        let entries = self.entries.concat();
        // Both numbers fit, as they did in the list that this was read from.
        let numbers = [LIST_HEADER + entries.len(), self.entries.len(), 0];
        let numbers = numbers.map(|number| (number as u16).to_le_bytes());
        [&[self.revision, 0], numbers.as_flattened(), &entries].concat()
    }
}

/// The SID at an offset, where 0 stands for none.
fn sid(bytes: &[u8], at: usize) -> Option<Vec<u8>> {
    if at == 0 {
        return Some(Vec::new());
    }
    let bytes = bytes.get(at..)?;
    let size = 8 + 4 * usize::from(*bytes.get(1)?);
    Some(bytes.get(..size)?.to_vec())
}

fn u16_at(bytes: &[u8], at: usize) -> Option<u16> {
    let bytes = bytes.get(at..)?.first_chunk()?;
    Some(u16::from_le_bytes(*bytes))
}

pub(crate) fn u32_at(bytes: &[u8], at: usize) -> Option<usize> {
    let bytes = bytes.get(at..)?.first_chunk()?;
    usize::try_from(u32::from_le_bytes(*bytes)).ok()
}

/// For the messages of the tests.
impl fmt::Debug for Security {
    fn fmt(&self, to: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(to, "owner {}", SidText(&self.owner))?;
        write!(to, ", group {}", SidText(&self.group))?;
        match &self.access {
            None => write!(to, ", access for everyone")?,
            Some(list) => write!(to, ", access {list:?}")?,
        }
        if self.is_protected {
            write!(to, ", protected")?;
        }
        if self.is_auto_inherited {
            write!(to, ", auto-inherited")?;
        }
        match &self.labels {
            None => Ok(()),
            Some(labels) => write!(to, ", labels {labels:?}"),
        }?;
        if self.has_system_list && self.labels.is_none() {
            write!(to, ", with entries that aren't shown")?;
        }
        Ok(())
    }
}

/// Each entry as its kind, flags and rights in hexadecimal and its SID, which is there in the simple
/// kinds.
impl fmt::Debug for List {
    fn fmt(&self, to: &mut fmt::Formatter<'_>) -> fmt::Result {
        let entries = self.entries.iter().map(|entry| {
            let (kind, flags) = (entry.first(), entry.get(1));
            let rights = u32_at(entry, 4).unwrap_or_default();
            let sid = SidText(entry.get(8..).unwrap_or_default());
            let [kind, flags] = [kind, flags].map(|byte| byte.copied().unwrap_or_default());
            format!("({kind:x} {flags:x} {rights:x} {sid})")
        });
        to.write_str("[")?;
        entries
            .into_iter()
            .try_for_each(|entry| to.write_str(&entry))?;
        to.write_str("]")
    }
}

/// A SID as `S-1-5-32-544`.
struct SidText<'a>(&'a [u8]);

impl fmt::Display for SidText<'_> {
    fn fmt(&self, to: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Some((head, numbers)) = self.0.split_first_chunk::<8>() else {
            return to.write_str("none");
        };
        let [revision, _, authority @ ..] = head;
        let authority = authority
            .iter()
            .fold(0, |all, byte| all << 8 | u64::from(*byte));
        write!(to, "S-{revision}-{authority}")?;
        let mut numbers = numbers.as_chunks::<4>().0.iter();
        numbers.try_for_each(|number| write!(to, "-{}", u32::from_le_bytes(*number)))
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    pub(crate) const SYSTEM: &[u8] = &[1, 1, 0, 0, 0, 0, 0, 5, 18, 0, 0, 0];
    pub(crate) const EVERYONE: &[u8] = &[1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0];
    const LOW: &[u8] = &[1, 1, 0, 0, 0, 0, 0, 16, 0, 16, 0, 0];

    /// An entry that says something of a SID.
    pub(crate) fn entry(kind: u8, flags: u8, rights: u32, sid: &[u8]) -> Vec<u8> {
        let size = (8 + sid.len()) as u8;
        [&[kind, flags, size, 0], &rights.to_le_bytes()[..], sid].concat()
    }

    /// A label that keeps programs of a lower level from writing.
    pub(crate) fn low_label(flags: u8) -> Vec<u8> {
        entry(0x11, flags, 1, LOW)
    }

    pub(crate) fn list(entries: &[Vec<u8>]) -> Vec<u8> {
        let (revision, entries) = (2, entries.to_vec());
        List { revision, entries }.to_bytes()
    }

    /// A descriptor with these parts, where an empty one isn't there, in the order that Windows
    /// writes them.
    pub(crate) fn descriptor(control: u16, parts: [&[u8]; 4]) -> Vec<u8> {
        let [owner, group, labels, access] = parts;
        let mut bytes = vec![1, 0];
        bytes.extend((control | SELF_RELATIVE).to_le_bytes());
        // The two lists come first.
        let mut end = HEADER;
        let mut starts = [labels, access, owner, group].map(|part| {
            let start = if part.is_empty() { 0 } else { end };
            end += part.len();
            start as u32
        });
        starts.rotate_left(2);
        bytes.extend(starts.map(u32::to_le_bytes).as_flattened());
        bytes.extend([labels, access, owner, group].concat());
        bytes
    }

    const LISTS: u16 = DACL_PRESENT | SACL_PRESENT;

    /// A file with one entry of its own, one from the folder and a label from the folder.
    fn sample() -> Vec<u8> {
        let access = [entry(1, 0, 2, EVERYONE), entry(0, INHERITED, 1, EVERYONE)];
        let labels = list(&[low_label(INHERITED)]);
        descriptor(LISTS, [SYSTEM, EVERYONE, &labels, &list(&access)])
    }

    fn parse(bytes: &[u8]) -> Security {
        Security::parse(bytes).unwrap()
    }

    #[test]
    fn a_descriptor_is_read_as_windows_writes_it() {
        let text = format!("{:?}", parse(&sample()));
        let expected = "owner S-1-5-18, group S-1-1-0, access [(1 0 2 S-1-1-0)(0 10 1 S-1-1-0)], \
                        labels [(11 0 1 S-1-16-4096)]";
        assert_eq!(text, expected);
        // What isn't marked as present isn't there, whatever its offset says.
        let mut absent = sample();
        absent[2..4].copy_from_slice(&SELF_RELATIVE.to_le_bytes());
        let text = format!("{:?}", parse(&absent));
        assert_eq!(text, "owner S-1-5-18, group S-1-1-0, access for everyone");
    }

    #[test]
    fn a_new_file_gets_the_same_access_and_nothing_of_the_folder() {
        let old = parse(&sample());
        let new = parse(&old.for_new_file());
        assert!(new.is_as_closed_as(&old), "{new:?} for {old:?}");
        assert!(new.is_protected);
        assert_ne!(new, old);
        assert_eq!(
            format!("{:?}", new.access.unwrap()),
            "[(1 0 2 S-1-1-0)(0 0 1 S-1-1-0)]"
        );
    }

    #[test]
    fn the_list_to_create_with_where_changing_it_is_denied_only_adds_that_for_one() {
        let old = parse(&sample());
        // Neither the owner of the file nor someone that its list names.
        let administrators = &[1, 2, 0, 0, 0, 0, 0, 5, 32, 0, 0, 0, 0x20, 2, 0, 0];
        let other = parse(&descriptor(0, [administrators, SYSTEM, &[], &[]]));
        let asked = old.letting_change_access(&other).unwrap();
        let text = format!("{:?}", asked.access.as_ref().unwrap());
        let of_the_old_one = "(1 0 2 S-1-1-0)(0 10 1 S-1-1-0)";
        assert_eq!(text, format!("[(0 0 40000 S-1-5-32-544){of_the_old_one}]"));
        let access = old.access.clone();
        assert_eq!(Security { access, ..asked }, old);
    }

    #[test]
    fn an_access_list_is_given_alone_and_as_it_is() {
        for marks in [
            0,
            DACL_PROTECTED,
            DACL_AUTO_INHERITED,
            DACL_PROTECTED | DACL_AUTO_INHERITED,
        ] {
            let mut bytes = sample();
            bytes[2..4].copy_from_slice(&(SELF_RELATIVE | LISTS | marks).to_le_bytes());
            let old = parse(&bytes);
            let written = old.for_access_alone();
            let expected = Security {
                owner: Vec::new(),
                group: Vec::new(),
                labels: None,
                has_system_list: false,
                ..old
            };
            assert_eq!(parse(&written), expected);
            // Windows drops the mark unless it is asked to keep it.
            let control = u16_at(&written, 2).unwrap();
            let is_asked = control & DACL_AUTO_INHERIT_REQ != 0;
            assert_eq!(is_asked, marks & DACL_AUTO_INHERITED != 0);
        }
    }

    #[test]
    fn the_revision_of_a_list_stays_and_an_empty_audit_list_is_none() {
        // The kinds of entry with an object need revision 4.
        let mut access = list(&[entry(5, 0, 1, EVERYONE)]);
        access[0] = 4;
        let bytes = descriptor(LISTS, [SYSTEM, SYSTEM, &list(&[]), &access]);
        let security = parse(&bytes);
        assert_eq!(security.labels, None);
        let new = security.for_new_file();
        // Even an empty one takes a privilege to give.
        assert_eq!(u16_at(&new, 2).unwrap() & SACL_PRESENT, 0);
        for written in [new, security.for_access_alone()] {
            let start = u32_at(&written, 16).unwrap();
            assert_eq!(written[start], 4);
        }
    }

    /// What Windows gives for each kind of file to who can't read the audit entries.
    #[test]
    fn a_list_for_audit_entries_is_seen_also_when_it_looks_empty() {
        let access = list(&[entry(0, 0, 1, EVERYONE)]);
        let with =
            |control, labels: &[u8]| parse(&descriptor(control, [SYSTEM, SYSTEM, labels, &access]));
        let none = with(DACL_PRESENT, &[]);
        // As a file is that had its entries removed.
        let null = with(LISTS, &[]);
        assert!(!none.can_be_audited() && !null.can_be_audited());
        assert_eq!(none, null);
        let hidden = with(LISTS, &list(&[]));
        let labeled = with(LISTS, &list(&[low_label(0)]));
        for security in [&hidden, &labeled] {
            assert!(security.can_be_audited(), "{security:?}");
            assert_ne!(*security, none);
        }
        assert!(labeled.has_labels() && !hidden.has_labels());
        assert!(format!("{hidden:?}").ends_with("with entries that aren't shown"));
        // The folder can have the new file audited when the old one isn't.
        assert!(hidden.is_same_access(&none) && none.is_same_access(&hidden));
        assert!(!labeled.is_same_access(&hidden) && !hidden.is_same_access(&labeled));
    }

    /// The first lets everyone in and the second nobody, so one must never become the other.
    #[test]
    fn no_access_list_and_an_empty_one_are_told_apart() {
        let none = parse(&descriptor(DACL_PRESENT, [SYSTEM, SYSTEM, &[], &[]]));
        let empty = parse(&descriptor(DACL_PRESENT, [SYSTEM, SYSTEM, &[], &list(&[])]));
        assert_ne!(none, empty);
        assert!(!none.is_as_closed_as(&empty) && !empty.is_as_closed_as(&none));
        for security in [none, empty] {
            let bytes = security.for_new_file();
            assert!(parse(&bytes).is_as_closed_as(&security), "{security:?}");
            // Without this mark, Windows would take the list of the folder.
            assert_ne!(u16_at(&bytes, 2).unwrap() & DACL_PRESENT, 0);
        }
    }

    #[test]
    fn every_difference_is_seen() {
        let base = parse(&sample());
        let access = |entries: &[Vec<u8>]| {
            let labels = list(&[low_label(0)]);
            parse(&descriptor(
                LISTS,
                [SYSTEM, EVERYONE, &labels, &list(entries)],
            ))
        };
        let (deny, allow) = (entry(1, 0, 2, EVERYONE), entry(0, INHERITED, 1, EVERYONE));
        assert_eq!(base, access(&[deny.clone(), allow.clone()]));
        for other in [
            access(&[allow.clone(), deny.clone()]),
            access(std::slice::from_ref(&deny)),
            access(&[deny.clone(), entry(0, INHERITED, 3, EVERYONE)]),
            access(&[deny.clone(), entry(0, INHERITED, 1, SYSTEM)]),
            access(&[deny.clone(), entry(0, INHERITED | 8, 1, EVERYONE)]),
            Security {
                labels: None,
                ..base.clone()
            },
            Security {
                owner: EVERYONE.to_vec(),
                ..base.clone()
            },
            Security {
                group: SYSTEM.to_vec(),
                ..base.clone()
            },
        ] {
            assert!(!other.is_as_closed_as(&base), "{other:?} for {base:?}");
            assert_ne!(other, base);
        }
        // These let the same people in, but not as the folder says.
        for other in [
            access(&[deny, entry(0, 0, 1, EVERYONE)]),
            Security {
                is_protected: true,
                ..base.clone()
            },
            Security {
                is_auto_inherited: true,
                ..base.clone()
            },
        ] {
            assert!(other.is_as_closed_as(&base), "{other:?} for {base:?}");
            assert_ne!(other, base);
        }
        let other = Security {
            owner: EVERYONE.to_vec(),
            ..base.clone()
        };
        assert!(base.has_owner_of(&base) && !base.has_owner_of(&other));
    }

    #[test]
    fn a_list_that_is_not_whole_is_refused() {
        let read = |list: &[u8]| {
            let bytes = descriptor(DACL_PRESENT, [SYSTEM, SYSTEM, &[], list]);
            Security::parse(&bytes).map(|security| format!("{:?}", security.access.unwrap()))
        };
        let list = list(&[entry(0, 0, 1, EVERYONE)]);
        assert_eq!(read(&list).unwrap(), "[(0 0 1 S-1-1-0)]");
        // The size of the list, the number of its entries and the size of the entry.
        for (at, values) in [(2, &[0, 7, 8, 24][..]), (4, &[2]), (10, &[0, 3, 18, 24])] {
            for value in values {
                let mut wrong = list.clone();
                wrong[at] = *value;
                assert_eq!(read(&wrong), None, "{value} at {at}");
            }
        }
        // Room that no entry uses isn't an entry.
        let roomy = [&[2, 0, 36, 0], &list[4..], &[0; 8]].concat();
        assert_eq!(read(&roomy), read(&list));
        let mut other = descriptor(DACL_PRESENT, [SYSTEM, SYSTEM, &[], &list]);
        other[0] = 2;
        assert!(Security::parse(&other).is_none(), "another revision");
        let mut other = descriptor(DACL_PRESENT, [SYSTEM, SYSTEM, &[], &list]);
        other[3] &= 0x7F;
        assert!(Security::parse(&other).is_none(), "with pointers");
    }

    /// Whatever the bytes are, reading them doesn't fail in another way, and what is written from
    /// them can be read, so it points only inside itself.
    #[test]
    fn bytes_that_are_not_a_descriptor_are_refused() {
        let whole = sample();
        for size in 0..whole.len() {
            assert!(Security::parse(&whole[..size]).is_none(), "{size} bytes");
        }
        let (mut read, mut refused) = (0, 0);
        for at in 0..whole.len() {
            for value in 0..=u8::MAX {
                let mut bytes = whole.clone();
                bytes[at] = value;
                match Security::parse(&bytes) {
                    None => refused += 1,
                    Some(security) => {
                        let new = parse(&security.for_new_file());
                        assert!(new.is_as_closed_as(&security), "{value} at {at}");
                        read += 1;
                    }
                }
            }
        }
        assert!(read > 1000 && refused > 1000, "{read} and {refused}");
    }
}
