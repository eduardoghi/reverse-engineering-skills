//! CFG budget accounting, subordinate to the session [`Budget`].

use std::cell::RefCell;
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

use iced_x86::InstructionInfoFactory;

use super::build::RelocationIndex;
use super::*;
use crate::code_index::CodeIndex;
use crate::symbols::ImportTable;
use crate::x86::Decoder;
use crate::{Budget, Error, Limits, PeView};

/// Total CFG work and memory ceilings. These are children of the session
/// [`Budget`], never independent global limits.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CfgLimits {
    pub session_work: u64,
    pub flow_work: u64,
    pub cache_live_bytes: u64,
    pub temp_live_bytes: u64,
    pub total_live_bytes: u64,
    pub single_flow_bytes: u64,
    pub redecode_work: u64,
}

impl CfgLimits {
    pub fn for_budget(parent: &Budget, executable_bytes: u64) -> Self {
        let remaining_work = parent.remaining_work();
        let remaining_memory = parent.remaining_memory();
        let session_work =
            remaining_work.min(executable_bytes.saturating_mul(8).clamp(4 << 20, 256 << 20));
        let total_live_bytes = remaining_memory.min(64 << 20);
        let cache_live_bytes = total_live_bytes / 2;
        let temp_live_bytes = total_live_bytes - cache_live_bytes;
        let single_flow_bytes = cache_live_bytes.min(16 << 20);
        let redecode_work = (session_work / 2).min(32 << 20);
        Self {
            session_work,
            flow_work: session_work.min(8 << 20),
            cache_live_bytes,
            temp_live_bytes,
            total_live_bytes,
            single_flow_bytes,
            redecode_work,
        }
    }
}

impl Default for CfgLimits {
    fn default() -> Self {
        Self {
            session_work: 8 << 20,
            flow_work: 8 << 20,
            cache_live_bytes: 64 << 20,
            temp_live_bytes: 64 << 20,
            total_live_bytes: 128 << 20,
            single_flow_bytes: 16 << 20,
            redecode_work: 4 << 20,
        }
    }
}

/// The quota that stopped an operation. Parent budget exhaustion is kept
/// apart from the CFG's own quotas.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum CfgResource {
    /// CFG work for the whole session (`CfgLimits::session_work`).
    SessionWork,
    /// CFG work for one flow (`CfgLimits::flow_work`).
    FlowWork,
    /// Cumulative work of the parent [`Budget`].
    ParentWork,
    /// Memory of the parent [`Budget`]. The session's peak live memory, plus
    /// what the parent already holds, does not fit its limit.
    ParentMemory,
    /// Temporary construction memory (`CfgLimits::temp_live_bytes`).
    TempMemory,
    /// Memory retained by leases and the cache (`CfgLimits::cache_live_bytes`).
    RetainedMemory,
    /// Total live CFG memory (`CfgLimits::total_live_bytes`).
    LiveMemory,
    /// Reconstruction and re-decode work (`CfgLimits::redecode_work`).
    Redecode,
    Instructions,
    Blocks,
    Edges,
    Span,
    SingleFlow,
    /// Structural recovery rounds of one flow (`MAX_RECOVERY_ROUNDS`).
    RecoveryRounds,
    /// Nesting of exception frames in one flow (`MAX_FRAME_DEPTH`).
    ExceptionDepth,
    /// Work or state memory of the local dataflow of one flow, whose ceilings
    /// derive from the size of the flow (`crate::dataflow`), or the places that
    /// the summary of a callee holds (`crate::dataflow::MOST_LEFT`).
    Dataflow,
    /// How far the search for the bound of one jump table goes, in the
    /// instructions of its chain (`MAX_BOUND_CHAIN`) and in what the paths into
    /// its jump may take.
    BoundSearch,
    /// Entries of one jump table (`MAX_TABLE_ENTRIES`).
    TableEntries,
    /// Rounds that restore the instructions of a flow that an overlap rejected
    /// (`MAX_REPAIR_ROUNDS`).
    OverlapRepairs,
    /// Instructions of one basic block (`MAX_BLOCK_INSTRUCTIONS`). A longer one is
    /// split.
    BlockInstructions,
    /// Entries of the `on` table of one exception frame (`MAX_ON_ENTRIES`).
    OnEntries,
    /// How far the search for what an address or a value comes from goes, when a function may write it
    /// over the class of an object (the constants of `crate::dataflow::defs::close::reached`), or how many
    /// bytes of a write of a routine called are told (`crate::dataflow::may::Extent`).
    AddressSearch,
}

/// How a quota behaves once it refused a charge, by how its budget counts
/// and not by its name. This is the one classification of refusals for the
/// preparation of effects and the value queries.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum QuotaKind {
    /// The count only grows for the rest of the session. The work of the
    /// session and of the parent, the re-decode work, and the memory of the
    /// parent, whose charges stay after a buffer is released.
    Cumulative,
    /// The count starts again with each flow or analysis. The work, the
    /// instructions, blocks, edges, span, bytes, recovery rounds and frame
    /// depth of one flow, the ceilings of its dataflow and of its tables, and
    /// the flows of one batch of the locator.
    PerOperation,
    /// Live memory, which comes back when a construction ends or a flow
    /// leaves the cache. The temporary, retained and total live bytes.
    Temporary,
}

impl CfgResource {
    /// How this quota behaves once it refused a charge.
    pub const fn kind(self) -> QuotaKind {
        match self {
            Self::SessionWork | Self::ParentWork | Self::ParentMemory | Self::Redecode => {
                QuotaKind::Cumulative
            }
            Self::TempMemory | Self::RetainedMemory | Self::LiveMemory => QuotaKind::Temporary,
            Self::FlowWork
            | Self::Instructions
            | Self::Blocks
            | Self::Edges
            | Self::Span
            | Self::SingleFlow
            | Self::RecoveryRounds
            | Self::ExceptionDepth
            | Self::Dataflow
            | Self::BoundSearch
            | Self::TableEntries
            | Self::OverlapRepairs
            | Self::BlockInstructions
            | Self::OnEntries
            | Self::AddressSearch => QuotaKind::PerOperation,
        }
    }
}

/// Decoding that starts a flow. Only these kinds can build one, so a build
/// is always charged to the per-flow quota. Other work kinds are not
/// accepted by `CfgBudget::build_flow`.
///
/// ```compile_fail
/// use bpl_xref::cfg::{BuildKind, WorkKind};
/// std::convert::identity::<BuildKind>(WorkKind::Query);
/// ```
///
/// Charges and reservations are internal to the CFG. A consumer cannot
/// call them.
///
/// ```compile_fail
/// use bpl_xref::Budget;
/// use bpl_xref::cfg::{CfgBudget, CfgLimits, WorkKind};
/// let mut parent = Budget::default();
/// let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
/// budget.charge_work(1, WorkKind::Query).unwrap();
/// ```
///
/// ```compile_fail
/// use bpl_xref::Budget;
/// use bpl_xref::cfg::{CfgBudget, CfgLimits};
/// let mut parent = Budget::default();
/// let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
/// budget.release_retained(1);
/// ```
///
/// The public surface that a consumer uses compiles.
///
/// ```
/// use bpl_xref::Budget;
/// use bpl_xref::cfg::{BuildKind, CfgBudget, CfgLimits, WorkKind};
/// let mut parent = Budget::default();
/// let budget = CfgBudget::new(&mut parent, CfgLimits::default());
/// assert_eq!(WorkKind::from(BuildKind::Reconstruction), WorkKind::Reconstruction);
/// assert_eq!(budget.live_bytes(), 0);
/// ```
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BuildKind {
    InitialDecode,
    Reconstruction,
}

impl From<BuildKind> for WorkKind {
    fn from(kind: BuildKind) -> Self {
        match kind {
            BuildKind::InitialDecode => WorkKind::InitialDecode,
            BuildKind::Reconstruction => WorkKind::Reconstruction,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WorkKind {
    InitialDecode,
    Reconstruction,
    Construction,
    BoundaryQuery,
    SemanticRedecode,
    Query,
    /// Session-owned indexes built once for an image, such as the relocation
    /// index of jump tables. Charged to the session, not to the flow that
    /// happened to need it first.
    SessionIndex,
    /// Transfer steps and joins of the local dataflow, charged to the
    /// session. The ceiling of each flow is kept by `crate::dataflow`.
    Dataflow,
}

#[derive(Debug)]
pub enum CfgStop {
    Resource(CfgResource),
    Budget(Error),
}

impl CfgStop {
    /// The exhausted quota. A parent failure is classified by the parent
    /// counter that refused the charge.
    pub fn resource(&self) -> CfgResource {
        match self {
            CfgStop::Resource(resource) => *resource,
            CfgStop::Budget(error) => parent_resource(error),
        }
    }
}

pub(crate) fn parent_resource(error: &Error) -> CfgResource {
    match error {
        Error::Limit("work") => CfgResource::ParentWork,
        _ => CfgResource::ParentMemory,
    }
}

impl From<CfgStop> for CfgError {
    fn from(stop: CfgStop) -> Self {
        CfgError::Exhausted(stop.resource())
    }
}

#[derive(Debug)]
pub enum CfgError {
    ImageMismatch,
    InvalidStart,
    Exhausted(CfgResource),
    SessionMismatch,
    Internal(&'static str),
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct CfgStats {
    pub initial_decodes: u64,
    pub reconstructions: u64,
    /// Prepaid boundary re-decodes, one per charge.
    pub boundary_queries: u64,
    /// Prepaid semantic re-decodes, one per charge.
    pub semantic_redecodes: u64,
    pub construction_work: u64,
    pub query_work: u64,
    pub session_index_work: u64,
    /// Work of the local dataflow, its fixed points and state readings.
    pub dataflow_work: u64,
    /// Instructions decoded again by boundary and semantic re-decodes.
    pub redecoded_instructions: u64,
}

/// Pool whose accounting a fault concerns. `Builder` is the temporary memory
/// tracked by one flow builder, which must not exceed what the builder
/// reserved from the session's temporary pool.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum FaultPool {
    Temp,
    Retained,
    Session,
    Builder,
    /// The parent charge fell below the live memory.
    Charge,
}

impl FaultPool {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Temp => "temp",
            Self::Retained => "retained",
            Self::Session => "session",
            Self::Builder => "builder",
            Self::Charge => "charge",
        }
    }
}

/// Stable identifier of the code path that detected a fault. The names are
/// part of the diagnostic and do not follow source lines.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum FaultSite {
    FinishReserveLowered,
    FinishEnded,
    RelocationsForeign,
    RelocationsBuildFailed,
    RelocationsExcess,
    RelocationsObserved,
    SessionClosed,
    GrowthRefused,
    GrowthExcessRefused,
    GrowthOldBuffer,
    JumpTables,
    LocatorBatch,
    BuilderTemp,
    BuilderReachable,
    CacheClear,
    CacheAdminExcess,
    CacheAdminRefused,
    CacheEvict,
    CacheScratch,
    CacheRefusal,
    CacheDropped,
    LeaseDropped,
    TransferTempToRetained,
    ParentCharge,
    /// The temporary memory of a dataflow analysis or state reading.
    DataflowTemp,
    /// A dataflow solution, whose states were retained, was dropped.
    DataflowDropped,
    /// Only for the tests that call the budget directly.
    #[cfg(test)]
    Unit,
}

impl FaultSite {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::FinishReserveLowered => "finish-reserve-lowered",
            Self::FinishEnded => "finish-ended",
            Self::RelocationsForeign => "relocations-foreign",
            Self::RelocationsBuildFailed => "relocations-build-failed",
            Self::RelocationsExcess => "relocations-excess",
            Self::RelocationsObserved => "relocations-observed",
            Self::SessionClosed => "session-closed",
            Self::GrowthRefused => "growth-refused",
            Self::GrowthExcessRefused => "growth-excess-refused",
            Self::GrowthOldBuffer => "growth-old-buffer",
            Self::JumpTables => "jump-tables",
            Self::LocatorBatch => "locator-batch",
            Self::BuilderTemp => "builder-temp",
            Self::BuilderReachable => "builder-reachable",
            Self::CacheClear => "cache-clear",
            Self::CacheAdminExcess => "cache-admin-excess",
            Self::CacheAdminRefused => "cache-admin-refused",
            Self::CacheEvict => "cache-evict",
            Self::CacheScratch => "cache-scratch",
            Self::CacheRefusal => "cache-refusal",
            Self::CacheDropped => "cache-dropped",
            Self::LeaseDropped => "lease-dropped",
            Self::TransferTempToRetained => "transfer-temp-to-retained",
            Self::ParentCharge => "parent-charge",
            Self::DataflowTemp => "dataflow-temp",
            Self::DataflowDropped => "dataflow-dropped",
            #[cfg(test)]
            Self::Unit => "unit",
        }
    }
}

/// The first accounting inconsistency of a session and how often it
/// recurred. After it, the session charges every reservation to the parent in
/// full. The record holds counts and static names only, never image data.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AccountingFault {
    pub pool: FaultPool,
    pub site: FaultSite,
    /// Bytes the first faulty release or transfer asked for, or the live
    /// bytes when the parent charge fell below them.
    pub requested: u64,
    /// Bytes the pool or the builder held at that moment, or the parent
    /// charge.
    pub held: u64,
    /// The session was already closed, so only a lease or a cache that
    /// outlived it could report it.
    pub after_close: bool,
    /// Faults of this session, the first one included.
    pub count: u64,
}

impl AccountingFault {
    /// One stderr line, with the `bpl-xref: ` prefix of the other warnings.
    pub fn warning_line(&self) -> String {
        let amounts = match (self.pool, self.site) {
            (FaultPool::Charge, _) => {
                format!("{} live above {} charged", self.requested, self.held)
            }
            (_, FaultSite::TransferTempToRetained) => {
                format!("transfer of {} above {} held", self.requested, self.held)
            }
            _ => format!("released {} of {} held", self.requested, self.held),
        };
        format!(
            "bpl-xref: cfg: accounting inconsistent, memory charged in full ({} pool, site {}, {}{}, {} occurrence{})",
            self.pool.as_str(),
            self.site.as_str(),
            amounts,
            if self.after_close {
                ", after close"
            } else {
                ""
            },
            self.count,
            if self.count == 1 { "" } else { "s" },
        )
    }
}

/// The check of the last `finish` that `Builder::finish` armed.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct FinishProbe {
    /// Bytes held when the check started.
    pub held: u64,
    /// Instructions decoded by the flow.
    pub decoded: usize,
    /// Bytes reserved minus bytes released since then.
    pub net: i64,
    pub peak_net: i64,
    /// Real heap peak above the heap when the check started.
    pub real_peak: i64,
    pub armed: bool,
    /// Work reserve when the check started.
    pub work_reserve: u64,
    /// Work left in the session, the flow and the parent then, the smallest.
    pub work_room: u64,
    /// Construction work that `finish` charged on the reserve, everything
    /// but the work charged above it.
    pub linear_work: u64,
    /// Work that `finish` charged above the reserve.
    pub above_work: u64,
}

#[cfg(test)]
thread_local! {
    pub(crate) static FINISH_PROBE: std::cell::Cell<FinishProbe> =
        std::cell::Cell::new(FinishProbe::default());
    pub(crate) static LAST_FINISH: std::cell::Cell<FinishProbe> =
        std::cell::Cell::new(FinishProbe::default());
}

static NEXT_SESSION: AtomicU64 = AtomicU64::new(1);

#[derive(Debug, Default)]
struct Shared {
    session_work: u64,
    flow_work: u64,
    redecode_work: u64,
    live_bytes: u64,
    peak_live_bytes: u64,
    cumulative_bytes: u64,
    /// Memory charged to the parent, the highest live memory of the session
    /// so far. It never decreases, and nothing is given back to the parent.
    parent_charged: u64,
    temp_bytes: u64,
    retained_bytes: u64,
    session_bytes: u64,
    reserved_work: u64,
    /// Temporary bytes charged for finishing the decoded prefix and not
    /// yet used. They are part of `temp_bytes`.
    held_temp: u64,
    /// `finish` runs, so temporary reservations draw on `held_temp` first.
    finishing: bool,
    /// A release exceeded the bytes held by its pool or by its builder.
    inconsistent: bool,
    /// The first inconsistency and the count, set together with
    /// `inconsistent`.
    fault: Option<AccountingFault>,
    /// The `CfgBudget` was dropped, so nothing is kept for later use.
    closed: bool,
    /// Decoder scratch reused by every flow of the session, charged once as
    /// session memory. It holds no image state, and iced clears it before
    /// each instruction. It is absent while lent.
    factory: Option<InstructionInfoFactory>,
    stats: CfgStats,
}

#[cfg(test)]
thread_local! {
    /// Lets a unit test exercise the release-build handling of an
    /// inconsistent release, which debug builds assert against.
    pub(crate) static TOLERATE_INCONSISTENCY: std::cell::Cell<bool> =
        const { std::cell::Cell::new(false) };
}

/// Reports a release that exceeds what was reserved. Debug builds stop
/// there, unless the thread is already unwinding. Release builds keep the
/// conservative state set by the caller.
fn report_inconsistency() {
    #[cfg(test)]
    if TOLERATE_INCONSISTENCY.with(std::cell::Cell::get) {
        return;
    }
    debug_assert!(
        std::thread::panicking(),
        "a release exceeds the bytes held by its pool"
    );
}

impl Shared {
    /// Lowers `pool` by `bytes`, after the memory they covered was destroyed.
    /// Releasing more than the pool holds releases only what it holds and
    /// marks the session inconsistent, so no capacity that was not charged
    /// becomes reusable.
    #[cfg_attr(test, track_caller)]
    fn release(&mut self, pool: Pool, bytes: u64, site: FaultSite) {
        let held = match pool {
            Pool::Temp => &mut self.temp_bytes,
            Pool::Retained => &mut self.retained_bytes,
            Pool::Session => &mut self.session_bytes,
        };
        let before = *held;
        let released = bytes.min(before);
        *held -= released;
        if released < bytes {
            let fault_pool = match pool {
                Pool::Temp => FaultPool::Temp,
                Pool::Retained => FaultPool::Retained,
                Pool::Session => FaultPool::Session,
            };
            self.record_fault(fault_pool, site, bytes, before);
            report_inconsistency();
        }
        self.live_bytes = self.temp_bytes + self.retained_bytes + self.session_bytes;
        #[cfg(test)]
        crate::test_alloc::charge(-(released as i64));
    }

    /// Marks the session inconsistent and keeps the first fault. It
    /// allocates nothing.
    #[cold]
    fn record_fault(&mut self, pool: FaultPool, site: FaultSite, requested: u64, held: u64) {
        self.inconsistent = true;
        match &mut self.fault {
            Some(fault) => fault.count = fault.count.saturating_add(1),
            None => {
                self.fault = Some(AccountingFault {
                    pool,
                    site,
                    requested,
                    held,
                    after_close: self.closed,
                    count: 1,
                });
            }
        }
    }
}

/// Session-local child budget. Decoder work is observed from the parent after
/// the call; CFG-owned work is charged to the parent before the operation.
pub struct CfgBudget<'a> {
    parent: &'a mut Budget,
    pub limits: CfgLimits,
    session_id: u64,
    shared: Rc<RefCell<Shared>>,
    /// Relocation index of the image whose jump tables were last checked.
    relocations: Option<RelocationIndex>,
}

#[derive(Clone, Copy)]
enum Pool {
    Temp,
    Retained,
    Session,
}

#[derive(Clone)]
pub(crate) struct CfgSessionHandle {
    session_id: u64,
    shared: Rc<RefCell<Shared>>,
}

impl CfgSessionHandle {
    pub(crate) fn session_id(&self) -> u64 {
        self.session_id
    }

    #[cfg_attr(test, track_caller)]
    pub(crate) fn release_retained(&self, bytes: u64, site: FaultSite) {
        self.shared
            .borrow_mut()
            .release(Pool::Retained, bytes, site);
    }
}

/// Reads the accounting fault of a session, also after the `CfgBudget`, its
/// caches and its leases were dropped, which can still report a fault while
/// they release.
#[derive(Clone)]
pub struct AccountingMonitor {
    shared: Rc<RefCell<Shared>>,
}

impl AccountingMonitor {
    /// The first accounting fault of the session and how many followed it,
    /// or `None` while every release matched a reservation.
    pub fn fault(&self) -> Option<AccountingFault> {
        self.shared.borrow().fault
    }
}

impl std::fmt::Debug for AccountingMonitor {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("AccountingMonitor")
            .field("fault", &self.fault())
            .finish()
    }
}

/// Whether `kind` is construction work of the current flow. Cache queries,
/// evictions, re-decodes and session indexes such as the relocation index
/// are session work only, so they neither inherit the flow quota of the
/// previous build nor consume the quota of the next one.
fn counts_for_flow(kind: WorkKind) -> bool {
    matches!(
        kind,
        WorkKind::InitialDecode | WorkKind::Reconstruction | WorkKind::Construction
    )
}

impl<'a> CfgBudget<'a> {
    pub fn new(parent: &'a mut Budget, limits: CfgLimits) -> Self {
        Self {
            parent,
            limits,
            session_id: NEXT_SESSION.fetch_add(1, Ordering::Relaxed),
            shared: Rc::new(RefCell::new(Shared::default())),
            relocations: None,
        }
    }

    pub fn session_id(&self) -> u64 {
        self.session_id
    }

    pub(crate) fn session_handle(&self) -> CfgSessionHandle {
        CfgSessionHandle {
            session_id: self.session_id,
            shared: Rc::clone(&self.shared),
        }
    }

    /// The parent budget, for charges that belong to the consumer, such as
    /// the answers of the Locator. Memory of the CFG itself is never reserved
    /// through it, since the session would not account for it.
    pub fn parent_mut(&mut self) -> &mut Budget {
        self.parent
    }

    pub fn parent_used_work(&self) -> u64 {
        self.parent.used().work
    }

    pub fn parent_used_memory(&self) -> u64 {
        self.parent.used().memory_bytes
    }

    pub fn session_work(&self) -> u64 {
        self.shared.borrow().session_work
    }

    pub fn flow_work(&self) -> u64 {
        self.shared.borrow().flow_work
    }

    pub fn redecode_work(&self) -> u64 {
        self.shared.borrow().redecode_work
    }

    pub fn live_bytes(&self) -> u64 {
        self.shared.borrow().live_bytes
    }

    pub fn temp_bytes(&self) -> u64 {
        self.shared.borrow().temp_bytes
    }

    pub fn retained_bytes(&self) -> u64 {
        self.shared.borrow().retained_bytes
    }

    /// Live bytes owned by the session itself, currently the decoder scratch
    /// shared by all flows. Released when the budget is dropped.
    pub fn session_bytes(&self) -> u64 {
        self.shared.borrow().session_bytes
    }

    pub fn peak_live_bytes(&self) -> u64 {
        self.shared.borrow().peak_live_bytes
    }

    /// Volume of every reservation of the session. It is a cost statistic,
    /// not a limit, and grows with released and reused memory too.
    pub fn cumulative_bytes(&self) -> u64 {
        self.shared.borrow().cumulative_bytes
    }

    /// Memory this session charged to the parent. While every release
    /// matches a reservation, it is the session's peak live memory, since
    /// released memory is reused before the parent is charged again.
    pub fn parent_charged_bytes(&self) -> u64 {
        self.shared.borrow().parent_charged
    }

    /// Memory charged to the parent and not live now, which later
    /// reservations of this session use first. Zero after an inconsistent
    /// release.
    pub fn reusable_bytes(&self) -> u64 {
        let shared = self.shared.borrow();
        if shared.inconsistent {
            0
        } else {
            shared.parent_charged.saturating_sub(shared.live_bytes)
        }
    }

    pub fn stats(&self) -> CfgStats {
        self.shared.borrow().stats
    }

    pub(crate) fn reset_flow_work(&mut self) {
        self.end_finish();
        let mut shared = self.shared.borrow_mut();
        shared.flow_work = 0;
        shared.reserved_work = 0;
    }

    /// Keeps aside the work and temporary bytes that finishing blocks and
    /// edges needs, so `finish` can always run after decoding stops on a
    /// quota. The bytes are charged now, as temporary memory held for
    /// `finish`. Work cannot be given back once charged, so it is only kept
    /// out of the quotas and of the parent's remaining work. A larger work
    /// reserve must fit what is left of the session, the flow and the parent,
    /// so that `finish` always has it. A refused increase leaves both
    /// reserves unchanged.
    pub(crate) fn set_finish_reserve(&mut self, work: u64, temp: u64) -> Result<(), CfgStop> {
        self.check_work_reserve(work)?;
        let held = self.shared.borrow().held_temp;
        if temp > held {
            self.reserve_temp(temp - held)?;
            self.shared.borrow_mut().held_temp = temp;
        } else if temp < held {
            self.shared.borrow_mut().held_temp = temp;
            self.release_temp(held - temp, FaultSite::FinishReserveLowered);
        }
        self.shared.borrow_mut().reserved_work = work;
        Ok(())
    }

    /// Refuses a work reserve above the current one that exceeds what is
    /// left of the session, the flow or the parent, in the precedence of
    /// `check_work`.
    fn check_work_reserve(&self, work: u64) -> Result<(), CfgStop> {
        let shared = self.shared.borrow();
        if work <= shared.reserved_work {
            return Ok(());
        }
        if work > self.limits.session_work.saturating_sub(shared.session_work) {
            return Err(CfgStop::Resource(CfgResource::SessionWork));
        }
        if work > self.limits.flow_work.saturating_sub(shared.flow_work) {
            return Err(CfgStop::Resource(CfgResource::FlowWork));
        }
        if self.parent.remaining_work() < work {
            return Err(CfgStop::Resource(CfgResource::ParentWork));
        }
        Ok(())
    }

    /// Starts `finish`. The held bytes serve the temporary reservations of
    /// `finish` without a second charge. The work reserve stays aside until
    /// `release_work_reserve`, so that work charged with
    /// `charge_reserved_work` before it cannot take it.
    pub(crate) fn begin_finish(&mut self) {
        let mut shared = self.shared.borrow_mut();
        shared.finishing = true;
    }

    /// Returns the work reserve to the quotas, for the stages of `finish`
    /// that it was kept for.
    pub(crate) fn release_work_reserve(&mut self) {
        self.shared.borrow_mut().reserved_work = 0;
    }

    /// Starts the check of one `finish` built by `Builder::finish`, once the
    /// pending queue is gone. From here on, the bytes that `finish` reserves
    /// minus the ones it releases must never exceed the held bytes, or a
    /// flow could lack memory with nothing left to charge.
    #[cfg(test)]
    pub(crate) fn arm_finish_probe(&self, decoded: usize) {
        let shared = self.shared.borrow();
        let held = shared.held_temp;
        let work_room = (self.limits.session_work.saturating_sub(shared.session_work))
            .min(self.limits.flow_work.saturating_sub(shared.flow_work))
            .min(self.parent.remaining_work());
        // Every increase of the reserve was checked against the quotas.
        assert!(
            shared.reserved_work <= work_room,
            "finish starts with a work reserve of {} and {} left",
            shared.reserved_work,
            work_room
        );
        FINISH_PROBE.with(|probe| {
            probe.set(FinishProbe {
                held,
                decoded,
                armed: true,
                work_reserve: shared.reserved_work,
                work_room,
                ..FinishProbe::default()
            });
        });
        drop(shared);
        crate::test_alloc::finish_begin();
    }

    #[cfg(test)]
    fn note_finish_probe(delta: i64) {
        FINISH_PROBE.with(|cell| {
            let mut probe = cell.get();
            if probe.armed {
                probe.net += delta;
                probe.peak_net = probe.peak_net.max(probe.net);
                cell.set(probe);
            }
        });
    }

    #[cfg(test)]
    pub(crate) fn reserved_work(&self) -> u64 {
        self.shared.borrow().reserved_work
    }

    /// Whether `finish` runs.
    pub(crate) fn finishing(&self) -> bool {
        self.shared.borrow().finishing
    }

    /// Ends `finish` and releases the held bytes it did not use.
    pub(crate) fn end_finish(&mut self) {
        #[cfg(test)]
        {
            let mut probe = FINISH_PROBE.with(std::cell::Cell::get);
            if probe.armed {
                probe.armed = false;
                probe.real_peak = crate::test_alloc::finish_end();
                FINISH_PROBE.with(|cell| cell.set(probe));
                LAST_FINISH.with(|last| last.set(probe));
                assert!(
                    probe.peak_net <= probe.held as i64 || std::thread::panicking(),
                    "finish needed {} bytes at once and held {}",
                    probe.peak_net,
                    probe.held
                );
                // The fallback and the linear stages fit the work reserve.
                assert!(
                    probe.linear_work <= probe.work_reserve || std::thread::panicking(),
                    "finish charged {} units on a reserve of {}",
                    probe.linear_work,
                    probe.work_reserve
                );
            }
        }
        let held = {
            let mut shared = self.shared.borrow_mut();
            shared.finishing = false;
            shared.reserved_work = 0;
            std::mem::take(&mut shared.held_temp)
        };
        if held > 0 {
            self.release_temp(held, FaultSite::FinishEnded);
        }
    }

    fn touch_live(shared: &mut Shared) {
        shared.peak_live_bytes = shared.peak_live_bytes.max(shared.live_bytes);
    }

    pub(crate) fn ensure_decode_budget(&self, kind: WorkKind) -> Result<(), CfgStop> {
        let shared = self.shared.borrow();
        let reserve = if matches!(
            kind,
            WorkKind::InitialDecode | WorkKind::Reconstruction | WorkKind::Construction
        ) {
            shared.reserved_work
        } else {
            0
        };
        self.check_work(&shared, DECODE_WORK, kind, reserve)?;
        if self.parent.remaining_work() < DECODE_WORK.saturating_add(reserve) {
            return Err(CfgStop::Resource(CfgResource::ParentWork));
        }
        // Memory is checked by each reservation, and the bytes for finishing
        // are already held, so no headroom is asked for here. A headroom
        // above live memory would also refuse to rebuild a flow within the
        // peak that the parent already paid for.
        Ok(())
    }

    pub(crate) fn observe_decoder_work(
        &mut self,
        before: u64,
        kind: WorkKind,
    ) -> Result<(), CfgStop> {
        let after = self.parent.used().work;
        let units = after.saturating_sub(before);
        self.record_work(units, kind)
    }

    /// Lends the session decoder for `image`. The first loan reserves the
    /// decoder scratch as session-owned live bytes, and later loans reuse it
    /// without a new charge. The scratch goes back to the session when the
    /// loan is dropped, also while unwinding from a panic in a consumer
    /// callback, so a panic never makes the session reserve it again.
    pub(crate) fn lend_decoder<'i>(
        &mut self,
        image: &'i PeView<'i>,
    ) -> Result<DecoderLoan<'i>, LoanError> {
        let stored = self.shared.borrow_mut().factory.take();
        let factory = match stored {
            Some(factory) => factory,
            None => {
                self.reserve_bytes(Decoder::factory_bytes() as u64, Pool::Session)
                    .map_err(LoanError::Stop)?;
                InstructionInfoFactory::new()
            }
        };
        let mut loan = DecoderLoan {
            decoder: None,
            shared: Rc::clone(&self.shared),
        };
        match Decoder::with_factory(image, factory) {
            Ok(decoder) => {
                loan.decoder = Some(decoder);
                Ok(loan)
            }
            Err((_, factory)) => {
                loan.store(factory);
                Err(LoanError::Image)
            }
        }
    }

    /// Lends the relocation index of `image`, building it once per image as
    /// session memory. An index of another image is released first. Its
    /// memory is reserved from the directory size before the scan, and the
    /// excess is released once the real size is known. The scan may run
    /// before `finish`, so it spends at most what is left above its reserve.
    pub(crate) fn take_relocations(
        &mut self,
        image: &PeView<'_>,
    ) -> Result<RelocationIndex, CfgStop> {
        if let Some(index) = self.relocations.take() {
            if index.image_id() == image.id() {
                return Ok(index);
            }
            let bytes = index.bytes();
            drop(index);
            self.release_session(bytes, FaultSite::RelocationsForeign);
        }
        let bound = RelocationIndex::reserve_bound(image);
        self.reserve_bytes(bound, Pool::Session)?;
        let (work, refusal) = self.work_above_reserve();
        // The scan charges nothing but work.
        let mut allowance = Budget::new(Limits {
            file_bytes: 0,
            read_bytes: 0,
            memory_bytes: 0,
            work,
        });
        let built = RelocationIndex::build(image, &mut allowance);
        let charged = self.charge_work(allowance.used().work, WorkKind::SessionIndex);
        let index = match built {
            Ok(index) => index,
            Err(error) => {
                self.release_session(bound, FaultSite::RelocationsBuildFailed);
                return Err(match error {
                    Error::Limit("work") => CfgStop::Resource(refusal),
                    error => CfgStop::Budget(error),
                });
            }
        };
        self.release_session(
            bound.saturating_sub(index.bytes()),
            FaultSite::RelocationsExcess,
        );
        if let Err(stop) = charged {
            let bytes = index.bytes();
            drop(index);
            self.release_session(bytes, FaultSite::RelocationsObserved);
            return Err(stop);
        }
        Ok(index)
    }

    /// Session work that can be spent now without taking the finish reserve,
    /// and the quota that refuses more than that.
    fn work_above_reserve(&self) -> (u64, CfgResource) {
        let shared = self.shared.borrow();
        let session = self.limits.session_work.saturating_sub(shared.session_work);
        let parent = self.parent.remaining_work();
        let (left, refusal) = if session <= parent {
            (session, CfgResource::SessionWork)
        } else {
            (parent, CfgResource::ParentWork)
        };
        (left.saturating_sub(shared.reserved_work), refusal)
    }

    pub(crate) fn return_relocations(&mut self, index: RelocationIndex) {
        self.relocations = Some(index);
    }

    #[cfg_attr(test, track_caller)]
    fn release_session(&mut self, bytes: u64, site: FaultSite) {
        self.shared.borrow_mut().release(Pool::Session, bytes, site);
    }

    /// Marks the session inconsistent after a builder released more than it
    /// held. Later reservations are then charged in full.
    pub(crate) fn note_inconsistency(&mut self, site: FaultSite, requested: u64, held: u64) {
        self.shared
            .borrow_mut()
            .record_fault(FaultPool::Builder, site, requested, held);
        report_inconsistency();
    }

    /// Whether every release so far matched a reservation. After a release
    /// that exceeded its pool, the session no longer reuses released
    /// capacity and charges every later reservation to the parent in full.
    pub fn accounting_consistent(&self) -> bool {
        !self.shared.borrow().inconsistent
    }

    /// The first accounting fault of the session and how many followed it,
    /// or `None` while every release matched a reservation. A consumer
    /// reports it once, after the session's work, and keeps the answers.
    pub fn accounting_fault(&self) -> Option<AccountingFault> {
        self.shared.borrow().fault
    }

    /// A reader of the session's accounting fault that outlives the session,
    /// so a fault reported by a cache or a lease dropped later is seen too.
    pub fn accounting_monitor(&self) -> AccountingMonitor {
        AccountingMonitor {
            shared: Rc::clone(&self.shared),
        }
    }

    /// Refuses `units` of construction that the quotas cannot pay, without charging them. Before
    /// `finish` they stay above its reserve, and in `finish` they are part of what it holds.
    pub(crate) fn cover_construction(&self, units: u64) -> Result<(), CfgStop> {
        let shared = self.shared.borrow();
        let reserve = if shared.finishing {
            0
        } else {
            shared.reserved_work
        };
        self.check_work(&shared, units, WorkKind::Construction, reserve)?;
        if self.parent.remaining_work() < units.saturating_add(reserve) {
            return Err(CfgStop::Resource(CfgResource::ParentWork));
        }
        Ok(())
    }

    /// Charges construction work before `finish`, keeping the finish reserve
    /// aside in the CFG quotas and in the parent.
    pub(crate) fn charge_reserved_work(&mut self, units: u64) -> Result<(), CfgStop> {
        #[cfg(test)]
        let finishing = self.shared.borrow().finishing;
        {
            let shared = self.shared.borrow();
            let reserve = shared.reserved_work;
            self.check_work(&shared, units, WorkKind::Construction, reserve)?;
            if self.parent.remaining_work() < units.saturating_add(reserve) {
                return Err(CfgStop::Resource(CfgResource::ParentWork));
            }
        }
        self.parent.work(units).map_err(CfgStop::Budget)?;
        #[cfg(test)]
        if finishing {
            Self::note_finish_work(0, units);
        }
        self.record_work(units, WorkKind::Construction)
    }

    #[cfg(test)]
    fn note_finish_work(linear: u64, above: u64) {
        FINISH_PROBE.with(|cell| {
            let mut probe = cell.get();
            if probe.armed {
                probe.linear_work += linear;
                probe.above_work += above;
                cell.set(probe);
            }
        });
    }

    pub(crate) fn record_redecoded(&mut self, instructions: u64) {
        let mut shared = self.shared.borrow_mut();
        shared.stats.redecoded_instructions = shared
            .stats
            .redecoded_instructions
            .saturating_add(instructions);
    }

    pub(crate) fn charge_work(&mut self, units: u64, kind: WorkKind) -> Result<(), CfgStop> {
        {
            let shared = self.shared.borrow();
            self.check_work(&shared, units, kind, 0)?;
            #[cfg(test)]
            if shared.finishing && kind == WorkKind::Construction {
                Self::note_finish_work(units, 0);
            }
        }
        self.parent.work(units).map_err(CfgStop::Budget)?;
        self.record_work(units, kind)
    }

    fn check_work(
        &self,
        shared: &Shared,
        units: u64,
        kind: WorkKind,
        reserve: u64,
    ) -> Result<(), CfgStop> {
        // Same precedence as `record_work`: session, then flow, then redecode.
        if units
            > self
                .limits
                .session_work
                .saturating_sub(shared.session_work)
                .saturating_sub(reserve)
        {
            return Err(CfgStop::Resource(CfgResource::SessionWork));
        }
        if counts_for_flow(kind)
            && units
                > self
                    .limits
                    .flow_work
                    .saturating_sub(shared.flow_work)
                    .saturating_sub(reserve)
        {
            return Err(CfgStop::Resource(CfgResource::FlowWork));
        }
        if matches!(
            kind,
            WorkKind::Reconstruction | WorkKind::BoundaryQuery | WorkKind::SemanticRedecode
        ) && units
            > self
                .limits
                .redecode_work
                .saturating_sub(shared.redecode_work)
        {
            return Err(CfgStop::Resource(CfgResource::Redecode));
        }
        Ok(())
    }

    fn record_work(&mut self, units: u64, kind: WorkKind) -> Result<(), CfgStop> {
        let mut shared = self.shared.borrow_mut();
        shared.session_work = shared.session_work.saturating_add(units);
        if counts_for_flow(kind) {
            shared.flow_work = shared.flow_work.saturating_add(units);
        }
        if matches!(
            kind,
            WorkKind::Reconstruction | WorkKind::BoundaryQuery | WorkKind::SemanticRedecode
        ) {
            shared.redecode_work = shared.redecode_work.saturating_add(units);
        }
        match kind {
            WorkKind::InitialDecode => shared.stats.initial_decodes += 1,
            WorkKind::Reconstruction => shared.stats.reconstructions += 1,
            WorkKind::BoundaryQuery => shared.stats.boundary_queries += 1,
            WorkKind::SemanticRedecode => shared.stats.semantic_redecodes += 1,
            WorkKind::Query => shared.stats.query_work += units,
            WorkKind::SessionIndex => shared.stats.session_index_work += units,
            WorkKind::Dataflow => shared.stats.dataflow_work += units,
            WorkKind::Construction => shared.stats.construction_work += units,
        }
        #[cfg(test)]
        self.assert_reserve_kept(&shared);
        if shared.session_work > self.limits.session_work {
            return Err(CfgStop::Resource(CfgResource::SessionWork));
        }
        if shared.flow_work > self.limits.flow_work {
            return Err(CfgStop::Resource(CfgResource::FlowWork));
        }
        if shared.redecode_work > self.limits.redecode_work {
            return Err(CfgStop::Resource(CfgResource::Redecode));
        }
        Ok(())
    }

    /// Checks that work charged before `finish` left its reserve whole.
    #[cfg(test)]
    fn assert_reserve_kept(&self, shared: &Shared) {
        let left = (self.limits.session_work.saturating_sub(shared.session_work))
            .min(self.limits.flow_work.saturating_sub(shared.flow_work))
            .min(self.parent.remaining_work());
        assert!(
            shared.finishing || shared.reserved_work <= left || std::thread::panicking(),
            "a charge before finish left {left} units for a reserve of {}",
            shared.reserved_work
        );
    }

    /// Reserves temporary memory. During `finish`, the bytes held for it
    /// are used first, and only the rest is charged.
    #[cfg_attr(test, track_caller)]
    pub(crate) fn reserve_temp(&mut self, bytes: u64) -> Result<(), CfgStop> {
        if bytes > u64::from(u32::MAX) {
            return Err(CfgStop::Resource(CfgResource::TempMemory));
        }
        let held = {
            let shared = self.shared.borrow();
            if shared.finishing {
                shared.held_temp.min(bytes)
            } else {
                0
            }
        };
        let charged = bytes - held;
        if charged > 0 {
            {
                let shared = self.shared.borrow();
                if charged
                    > self
                        .limits
                        .temp_live_bytes
                        .saturating_sub(shared.temp_bytes)
                {
                    return Err(CfgStop::Resource(CfgResource::TempMemory));
                }
            }
            self.reserve_bytes(charged, Pool::Temp)?;
        }
        self.shared.borrow_mut().held_temp -= held;
        #[cfg(test)]
        Self::note_finish_probe(bytes as i64);
        Ok(())
    }

    #[cfg_attr(test, track_caller)]
    pub(crate) fn release_temp(&mut self, bytes: u64, site: FaultSite) {
        #[cfg(test)]
        Self::note_finish_probe(-(bytes as i64));
        self.shared.borrow_mut().release(Pool::Temp, bytes, site);
    }

    /// Reserve memory whose lifetime outlives construction. It is capped by
    /// the retained-memory limit and by the total live-memory limit.
    #[cfg_attr(test, track_caller)]
    pub(crate) fn reserve_retained(&mut self, bytes: u64) -> Result<(), CfgStop> {
        if bytes > u64::from(u32::MAX) {
            return Err(CfgStop::Resource(CfgResource::RetainedMemory));
        }
        {
            let shared = self.shared.borrow();
            if bytes
                > self
                    .limits
                    .cache_live_bytes
                    .saturating_sub(shared.retained_bytes)
            {
                return Err(CfgStop::Resource(CfgResource::RetainedMemory));
            }
        }
        self.reserve_bytes(bytes, Pool::Retained)
    }

    #[cfg_attr(test, track_caller)]
    pub(crate) fn release_retained(&mut self, bytes: u64, site: FaultSite) {
        self.shared
            .borrow_mut()
            .release(Pool::Retained, bytes, site);
    }

    /// Move accounted temporary memory to retained memory without charging
    /// the parent again or lowering live bytes.
    pub(crate) fn transfer_temp_to_retained(&mut self, bytes: u64) -> Result<(), CfgStop> {
        let mut shared = self.shared.borrow_mut();
        if bytes > shared.temp_bytes {
            let held = shared.temp_bytes;
            shared.record_fault(
                FaultPool::Temp,
                FaultSite::TransferTempToRetained,
                bytes,
                held,
            );
            report_inconsistency();
            return Err(CfgStop::Resource(CfgResource::TempMemory));
        }
        if bytes
            > self
                .limits
                .cache_live_bytes
                .saturating_sub(shared.retained_bytes)
        {
            return Err(CfgStop::Resource(CfgResource::RetainedMemory));
        }
        shared.temp_bytes -= bytes;
        shared.retained_bytes += bytes;
        Self::touch_live(&mut shared);
        Ok(())
    }

    #[cfg_attr(test, track_caller)]
    fn reserve_bytes(&mut self, bytes: u64, pool: Pool) -> Result<(), CfgStop> {
        {
            let shared = self.shared.borrow();
            if bytes
                > self
                    .limits
                    .total_live_bytes
                    .saturating_sub(shared.live_bytes)
            {
                return Err(CfgStop::Resource(CfgResource::LiveMemory));
            }
        }
        // The parent pays only the growth above the highest live memory it
        // was charged for. After an inconsistent release the live counter
        // may be low, so every reservation is then charged in full.
        let charged = {
            let shared = self.shared.borrow();
            if shared.inconsistent {
                bytes
            } else {
                (shared.live_bytes + bytes).saturating_sub(shared.parent_charged)
            }
        };
        if charged > 0 {
            self.parent.reserve(charged).map_err(CfgStop::Budget)?;
        }
        let mut shared = self.shared.borrow_mut();
        shared.parent_charged += charged;
        shared.cumulative_bytes = shared.cumulative_bytes.saturating_add(bytes);
        match pool {
            Pool::Temp => shared.temp_bytes = shared.temp_bytes.saturating_add(bytes),
            Pool::Retained => shared.retained_bytes = shared.retained_bytes.saturating_add(bytes),
            Pool::Session => shared.session_bytes = shared.session_bytes.saturating_add(bytes),
        }
        shared.live_bytes = shared
            .temp_bytes
            .saturating_add(shared.retained_bytes)
            .saturating_add(shared.session_bytes);
        Self::touch_live(&mut shared);
        if !shared.inconsistent && shared.live_bytes > shared.parent_charged {
            let (live, charged) = (shared.live_bytes, shared.parent_charged);
            shared.record_fault(FaultPool::Charge, FaultSite::ParentCharge, live, charged);
            report_inconsistency();
        }
        #[cfg(test)]
        crate::test_alloc::charge(bytes as i64);
        Ok(())
    }
}

impl Drop for CfgBudget<'_> {
    /// Session-owned bytes stop being live. The parent keeps the session's
    /// charge, as for every other release.
    fn drop(&mut self) {
        self.relocations = None;
        let mut shared = self.shared.borrow_mut();
        shared.factory = None;
        let bytes = shared.session_bytes;
        shared.release(Pool::Session, bytes, FaultSite::SessionClosed);
        // Only the releases of caches and leases that outlive the session
        // count as after its close.
        shared.closed = true;
    }
}

/// Why the session decoder could not be lent.
pub(crate) enum LoanError {
    /// Reserving the decoder scratch was refused.
    Stop(CfgStop),
    /// The image is not a 32-bit PE image.
    Image,
}

/// Session decoder lent to one build or one re-decode.
pub(crate) struct DecoderLoan<'i> {
    decoder: Option<Decoder<'i>>,
    shared: Rc<RefCell<Shared>>,
}

impl DecoderLoan<'_> {
    /// Gives the scratch back to an open session. A closed session already
    /// released its bytes, so the scratch is destroyed instead. While the
    /// counters are borrowed, which only an unwinding panic can cause, it is
    /// destroyed too and the next loan reserves a new one.
    fn store(&self, factory: InstructionInfoFactory) {
        if let Ok(mut shared) = self.shared.try_borrow_mut()
            && !shared.closed
            && shared.factory.is_none()
        {
            shared.factory = Some(factory);
        }
    }
}

impl<'i> std::ops::Deref for DecoderLoan<'i> {
    type Target = Decoder<'i>;

    fn deref(&self) -> &Decoder<'i> {
        self.decoder
            .as_ref()
            .expect("a loan holds its decoder until dropped")
    }
}

impl std::ops::DerefMut for DecoderLoan<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.decoder
            .as_mut()
            .expect("a loan holds its decoder until dropped")
    }
}

impl Drop for DecoderLoan<'_> {
    fn drop(&mut self) {
        if let Some(decoder) = self.decoder.take() {
            self.store(decoder.into_factory());
        }
    }
}

/// Owned flow that keeps its retained memory accounted until it is dropped.
pub struct FlowLease {
    flow: Flow,
    shared: Rc<RefCell<Shared>>,
}

impl FlowLease {
    fn new(flow: Flow, shared: Rc<RefCell<Shared>>) -> Self {
        Self { flow, shared }
    }
}

impl std::ops::Deref for FlowLease {
    type Target = Flow;

    fn deref(&self) -> &Flow {
        &self.flow
    }
}

impl Drop for FlowLease {
    /// The vectors are destroyed before their bytes are released.
    fn drop(&mut self) {
        let bytes = self.flow.live_bytes;
        let empty = Flow::empty(self.flow.key, self.flow.status);
        drop(std::mem::replace(&mut self.flow, empty));
        self.shared
            .borrow_mut()
            .release(Pool::Retained, bytes, FaultSite::LeaseDropped);
    }
}

impl<'a> CfgBudget<'a> {
    /// Build an owned flow whose retained memory is released only when the
    /// returned lease is dropped.
    pub fn build_flow(
        &mut self,
        image: &PeView<'_>,
        index: &CodeIndex<'_>,
        imports: &ImportTable<'_>,
        start: Va,
        options: FlowOptions,
        kind: BuildKind,
    ) -> Result<FlowLease, CfgError> {
        let flow = build::build_flow_accounted(
            image, index, imports, start, options, self, kind, None, None,
        )?;
        Ok(FlowLease::new(flow, Rc::clone(&self.shared)))
    }
}
