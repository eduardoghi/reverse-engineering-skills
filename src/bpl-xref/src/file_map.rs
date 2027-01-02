use crate::{Budget, FileOffset, Result, Rva};

#[derive(Clone, Copy)]
pub(crate) struct FileMapping {
    pub start: FileOffset,
    pub end: u64,
    pub rva: Rva,
    max_end: u64,
}

impl FileMapping {
    pub fn new(start: FileOffset, bytes: u32, rva: Rva) -> Self {
        let end = start.0 + u64::from(bytes);
        Self {
            start,
            end,
            rva,
            max_end: end,
        }
    }
}

/// Sorted by start, with each implicit subtree augmented by its greatest end.
pub(crate) fn index(mappings: &mut [FileMapping]) -> u64 {
    let middle = mappings.len() / 2;
    let (left, rest) = mappings.split_at_mut(middle);
    let Some((node, right)) = rest.split_first_mut() else {
        return 0;
    };
    node.max_end = node.end.max(index(left)).max(index(right));
    node.max_end
}

pub(crate) fn visit(
    mappings: &[FileMapping],
    offset: FileOffset,
    budget: &mut Budget,
    callback: &mut impl FnMut(Rva),
) -> Result<()> {
    let (left, rest) = mappings.split_at(mappings.len() / 2);
    let Some((node, right)) = rest.split_first() else {
        return Ok(());
    };
    budget.work(1)?;
    if node.max_end <= offset.0 {
        return Ok(());
    }
    visit(left, offset, budget, callback)?;
    if node.start <= offset {
        if offset.0 < node.end {
            callback(Rva(node.rva.0 + (offset.0 - node.start.0) as u32));
        }
        visit(right, offset, budget, callback)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn offset_lookup_prunes_expired_ranges() {
        let mut entries = vec![FileMapping::new(FileOffset(0), 32768, Rva(0x10000))];
        entries.extend((1..4096).map(|n| FileMapping::new(FileOffset(4 * n), 2, Rva(n as u32))));
        index(&mut entries);
        let mut budget = Budget::default();
        let mut hits = Vec::new();
        visit(&entries, FileOffset(16383), &mut budget, &mut |rva| {
            hits.push(rva)
        })
        .unwrap();
        assert_eq!(hits, [Rva(0x10000 + 16383)]);
        assert!(budget.used().work < 32);
    }
}
