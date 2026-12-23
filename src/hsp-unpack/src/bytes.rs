//! Little-endian fields of a record whose length the caller has checked. A field past the end reads
//! as zero.

pub fn u16_at(data: &[u8], at: usize) -> u16 {
    data.get(at..)
        .and_then(<[u8]>::first_chunk)
        .map_or(0, |bytes| u16::from_le_bytes(*bytes))
}

pub fn u32_at(data: &[u8], at: usize) -> u32 {
    data.get(at..)
        .and_then(<[u8]>::first_chunk)
        .map_or(0, |bytes| u32::from_le_bytes(*bytes))
}
