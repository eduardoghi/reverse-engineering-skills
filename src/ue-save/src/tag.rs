//! The tag that Unreal writes before the value of each property.

use crate::cursor::{Cursor, Data};
use crate::error::{Result, malformed};
use crate::text::quoted;

// Package versions that change the tag, from Unreal's object versions.
const STRUCT_GUID_IN_PROPERTY_TAG: i32 = 441;
const PROPERTY_GUID_IN_PROPERTY_TAG: i32 = 503;
const PROPERTY_TAG_SET_MAP_SUPPORT: i32 = 509;
const PROPERTY_TAG_EXTENSION: i32 = 1011;
const PROPERTY_TAG_COMPLETE_TYPE_NAME: i32 = 1012;

// Flags of a tag with the complete type name.
const HAS_ARRAY_INDEX: u8 = 0x01;
const HAS_PROPERTY_GUID: u8 = 0x02;
const HAS_EXTENSIONS: u8 = 0x04;
const HAS_BINARY_SERIALIZE: u8 = 0x08;
const BOOL_TRUE: u8 = 0x10;
const SKIPPED_SERIALIZE: u8 = 0x20;
const OVERRIDABLE_INFORMATION: u8 = 0x02;

const MAX_TYPE_DEPTH: usize = 8;

/// The package versions of a save, of UE4 and of UE5.
#[derive(Clone, Copy)]
pub struct Versions {
    pub ue4: i32,
    pub ue5: Option<i32>,
}

impl Versions {
    pub fn has_extensions(self) -> bool {
        self.ue5 >= Some(PROPERTY_TAG_EXTENSION)
    }

    pub fn has_complete_types(self) -> bool {
        self.ue5 >= Some(PROPERTY_TAG_COMPLETE_TYPE_NAME)
    }
}

#[derive(Default)]
pub struct Tag {
    pub name: String,
    pub kind: String,
    pub size: u64,
    /// The element of a fixed-size array.
    pub index: i32,
    /// The value of a bool, which has no bytes of its own.
    pub truth: bool,
    /// The struct, the enum or the type of the items or keys.
    pub inner: Option<String>,
    /// The type of the values of a map.
    pub value: Option<String>,
    /// The type inside `inner`, such as the struct of the items of an array. Only a complete type
    /// name has it.
    pub item: Option<String>,
    /// Whether structs are raw bytes and not property lists, which only newer tags say.
    pub binary: Option<bool>,
    /// Whether Unreal left the value out.
    pub skipped: bool,
}

impl Tag {
    /// Reads the next tag, or None at the end of a list.
    pub fn read(at: &mut Cursor, data: &mut impl Data, versions: Versions) -> Result<Option<Self>> {
        let name = at.name(data)?;
        if name == "None" {
            return Ok(None);
        }
        let mut tag = Self {
            name,
            ..Self::default()
        };
        let size = if versions.has_complete_types() {
            tag.read_complete(at, data)?
        } else {
            tag.read_old(at, data, versions)?
        };
        // The value has to fit in what is left, which also keeps every tag moving the reader on.
        match u64::try_from(size) {
            Ok(size) if size <= at.left() => tag.size = size,
            _ => {
                let (name, pos, left) = (quoted(&tag.name), at.pos, at.left());
                return Err(malformed!(
                    "property {name} declares {size} bytes at {pos} with {left} left"
                ));
            }
        }
        Ok(Some(tag))
    }

    fn read_old(
        &mut self,
        at: &mut Cursor,
        data: &mut impl Data,
        versions: Versions,
    ) -> Result<i32> {
        self.kind = at.name(data)?;
        let size = at.i32(data)?;
        self.index = at.i32(data)?;
        match self.kind.as_str() {
            "StructProperty" => {
                self.inner = Some(at.name(data)?);
                if versions.ue4 >= STRUCT_GUID_IN_PROPERTY_TAG {
                    at.skip(16)?;
                }
            }
            "BoolProperty" => self.truth = at.u8(data)? != 0,
            "ByteProperty" | "EnumProperty" | "ArrayProperty" => {
                self.inner = Some(at.name(data)?);
            }
            "SetProperty" | "MapProperty" if versions.ue4 >= PROPERTY_TAG_SET_MAP_SUPPORT => {
                self.inner = Some(at.name(data)?);
                if self.kind == "MapProperty" {
                    self.value = Some(at.name(data)?);
                }
            }
            _ => {}
        }
        if versions.ue4 >= PROPERTY_GUID_IN_PROPERTY_TAG && at.u8(data)? != 0 {
            at.skip(16)?;
        }
        if versions.has_extensions() {
            skip_extensions(at, data)?;
        }
        Ok(size)
    }

    fn read_complete(&mut self, at: &mut Cursor, data: &mut impl Data) -> Result<i32> {
        let kind = Type::read(at, data, 0)?;
        let size = at.i32(data)?;
        let flags = at.u8(data)?;
        if flags & HAS_ARRAY_INDEX != 0 {
            self.index = at.i32(data)?;
        }
        if flags & HAS_PROPERTY_GUID != 0 {
            at.skip(16)?;
        }
        if flags & HAS_EXTENSIONS != 0 {
            skip_extensions(at, data)?;
        }
        self.truth = flags & BOOL_TRUE != 0;
        self.binary = Some(flags & HAS_BINARY_SERIALIZE != 0);
        self.skipped = flags & SKIPPED_SERIALIZE != 0;
        self.kind = kind.name;
        let mut parameters = kind.parameters.into_iter();
        if let Some(first) = parameters.next() {
            self.item = first.parameters.into_iter().next().map(|item| item.name);
            self.inner = Some(first.name);
        } else if self.kind == "ByteProperty" {
            // An older tag writes this for a byte that isn't an enum.
            self.inner = Some("None".to_owned());
        }
        if self.kind == "MapProperty" {
            self.value = parameters.next().map(|value| value.name);
        }
        if self.kind == "StructProperty" && self.inner.is_none() {
            let name = quoted(&self.name);
            return Err(malformed!("property {name} is a struct without a type"));
        }
        Ok(size)
    }
}

/// A type and its parameters, such as the struct of a StructProperty and the package it is in.
struct Type {
    name: String,
    parameters: Vec<Type>,
}

impl Type {
    fn read(at: &mut Cursor, data: &mut impl Data, depth: usize) -> Result<Self> {
        let name = at.name(data)?;
        let count = at.i32(data)?;
        if !(0..=2).contains(&count) || depth > MAX_TYPE_DEPTH {
            let name = quoted(&name);
            return Err(malformed!("type {name} with {count} parameters"));
        }
        let parameters = (0..count)
            .map(|_| Self::read(at, data, depth + 1))
            .collect::<Result<_>>()?;
        Ok(Self { name, parameters })
    }
}

fn skip_extensions(at: &mut Cursor, data: &mut impl Data) -> Result<()> {
    if at.u8(data)? & OVERRIDABLE_INFORMATION != 0 {
        // The operation in a byte and a 32-bit bool.
        at.skip(5)?;
    }
    Ok(())
}
