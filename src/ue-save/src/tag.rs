//! The tag that Unreal writes before the value of each property.

use crate::cursor::{Cursor, Data};
use crate::error::{Result, malformed};
use crate::text::quoted;

// Package versions that change the tag, from Unreal's object versions.
const STRUCT_GUID_IN_PROPERTY_TAG: i32 = 441;
const PROPERTY_GUID_IN_PROPERTY_TAG: i32 = 503;
const PROPERTY_TAG_SET_MAP_SUPPORT: i32 = 509;
const PROPERTY_TAG_EXTENSION: i32 = 1011;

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
        let size = tag.read_rest(at, data, versions)?;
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

    fn read_rest(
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
        Ok(size)
    }
}
