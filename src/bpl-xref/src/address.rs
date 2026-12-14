#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Rva(pub u32);

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Va(pub u64);

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct FileOffset(pub u64);

impl Rva {
    pub fn checked_add(self, bytes: u32) -> Option<Self> {
        self.0.checked_add(bytes).map(Self)
    }
}

impl Va {
    pub fn checked_add_rva(self, rva: Rva) -> Option<Self> {
        self.0.checked_add(u64::from(rva.0)).map(Self)
    }

    pub fn checked_sub_base(self, base: Self) -> Option<Rva> {
        u32::try_from(self.0.checked_sub(base.0)?).ok().map(Rva)
    }
}
