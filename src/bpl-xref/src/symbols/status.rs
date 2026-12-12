use crate::image::Directory;
use crate::{Error, PeView, Result};

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum TableState {
    /// No advertised directory.
    #[default]
    Absent,
    /// All navigable records were validated. Size inconsistencies may still be reported.
    Complete,
    /// The table is damaged. Some independently validated records are usable.
    Partial,
    /// The table is damaged and no usable records survived.
    Invalid,
}

impl TableState {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Absent => "absent",
            Self::Complete => "complete",
            Self::Partial => "partial",
            Self::Invalid => "invalid",
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TableIssue {
    Directory,
    DeclaredImportSize,
    ExportAddresses,
    ExportNames,
    ExportNameAssociation,
    ExportTarget,
    Forwarder,
    ImportDescriptor,
    ImportThunk,
    ImportTerminator,
    RelocationBlock,
    RelocationPage,
    RelocationTarget,
    RelocationAddend,
    ResourceDirectory,
    ResourceEntry,
    ResourceData,
    ResourceDepth,
    ResourceCycle,
    ResourceEntries,
    ResourceOutsideSize,
    ResourceName,
    VmtHeader,
    MethodTable,
    FieldTable,
    FieldClassTable,
    InterfaceTable,
    Ancestry,
}

const ISSUES: [TableIssue; 28] = [
    TableIssue::Directory,
    TableIssue::DeclaredImportSize,
    TableIssue::ExportAddresses,
    TableIssue::ExportNames,
    TableIssue::ExportNameAssociation,
    TableIssue::ExportTarget,
    TableIssue::Forwarder,
    TableIssue::ImportDescriptor,
    TableIssue::ImportThunk,
    TableIssue::ImportTerminator,
    TableIssue::RelocationBlock,
    TableIssue::RelocationPage,
    TableIssue::RelocationTarget,
    TableIssue::RelocationAddend,
    TableIssue::ResourceDirectory,
    TableIssue::ResourceEntry,
    TableIssue::ResourceData,
    TableIssue::ResourceDepth,
    TableIssue::ResourceCycle,
    TableIssue::ResourceEntries,
    TableIssue::ResourceOutsideSize,
    TableIssue::ResourceName,
    TableIssue::VmtHeader,
    TableIssue::MethodTable,
    TableIssue::FieldTable,
    TableIssue::FieldClassTable,
    TableIssue::InterfaceTable,
    TableIssue::Ancestry,
];

impl TableIssue {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Directory => "directory",
            Self::DeclaredImportSize => "declared-import-size",
            Self::ExportAddresses => "export-addresses",
            Self::ExportNames => "export-names",
            Self::ExportNameAssociation => "export-name-association",
            Self::ExportTarget => "export-target",
            Self::Forwarder => "forwarder",
            Self::ImportDescriptor => "import-descriptor",
            Self::ImportThunk => "import-thunk",
            Self::ImportTerminator => "import-terminator",
            Self::RelocationBlock => "relocation-block",
            Self::RelocationPage => "relocation-page",
            Self::RelocationTarget => "relocation-target",
            Self::RelocationAddend => "relocation-addend",
            Self::ResourceDirectory => "resource-directory",
            Self::ResourceEntry => "resource-entry",
            Self::ResourceData => "resource-data",
            Self::ResourceDepth => "resource-depth",
            Self::ResourceCycle => "resource-cycle",
            Self::ResourceEntries => "resource-entries",
            Self::ResourceOutsideSize => "resource-outside-size",
            Self::ResourceName => "resource-name",
            Self::VmtHeader => "vmt-header",
            Self::MethodTable => "method-table",
            Self::FieldTable => "field-table",
            Self::FieldClassTable => "field-class-table",
            Self::InterfaceTable => "interface-table",
            Self::Ancestry => "ancestry",
        }
    }
}

#[derive(Clone, Debug)]
pub struct TableStatus {
    state: TableState,
    counts: [u64; ISSUES.len()],
}

impl TableStatus {
    pub(crate) fn new() -> Self {
        Self {
            state: TableState::Absent,
            counts: [0; ISSUES.len()],
        }
    }

    pub fn state(&self) -> TableState {
        self.state
    }

    pub fn issues(&self) -> impl Iterator<Item = (TableIssue, u64)> + '_ {
        ISSUES
            .into_iter()
            .zip(self.counts)
            .filter(|&(_, count)| count != 0)
    }

    pub(crate) fn directory(
        &mut self,
        image: &PeView<'_>,
        index: usize,
    ) -> Result<Option<Directory>> {
        match image.directory(index) {
            Ok(None) => Ok(None),
            Ok(Some(dir)) => {
                self.state = TableState::Complete;
                Ok(Some(dir))
            }
            Err(Error::Malformed(_)) => {
                self.damage(TableIssue::Directory);
                Ok(None)
            }
            Err(err) => Err(err),
        }
    }

    pub(crate) fn present(&mut self) {
        if self.state == TableState::Absent {
            self.state = TableState::Complete;
        }
    }

    pub(crate) fn warn(&mut self, issue: TableIssue) {
        self.counts[issue as usize] += 1;
    }

    pub(crate) fn damage(&mut self, issue: TableIssue) {
        self.warn(issue);
        self.state = TableState::Invalid;
    }

    pub(crate) fn finish(&mut self, has_usable_records: bool) {
        if self.state == TableState::Invalid && has_usable_records {
            self.state = TableState::Partial;
        }
    }

    pub(crate) fn recover<T>(&mut self, result: Result<T>, issue: TableIssue) -> Result<Option<T>> {
        match result {
            Ok(value) => Ok(Some(value)),
            Err(Error::Malformed(_)) => {
                self.damage(issue);
                Ok(None)
            }
            Err(err) => Err(err),
        }
    }
}
