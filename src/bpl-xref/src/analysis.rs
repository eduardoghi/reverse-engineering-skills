//! Analysis session of one image.
//!
//! [`Analysis`] holds the indexes that the commands share and builds each one
//! the first time a query needs it, under the session [`Budget`]. A command
//! that never asks for flows never builds the code index, the Locator tables
//! or the CFG session. The image itself is borrowed, since every index
//! borrows its bytes.
//!
//! Claims about many addresses go through [`Analysis::claims`],
//! [`Analysis::branch_claims`], [`Analysis::operand_claims`] and
//! [`Analysis::owner_claims`], which apply the work policy of whole-binary
//! consumers. The queries are deduplicated and
//! sorted, asked in batches of [`CLAIM_BATCH`] in ascending order in one CFG
//! session and one flow cache, and the first batch with a query that a quota
//! refused, alone or through one of its candidates, is the last one asked.
//! Its answers are kept, with the evidence they had before the refusal.
//! Every later query is answered from its place alone, `NotCode` outside
//! file-backed code and `NotAnalyzed` with the quota that stopped the batches
//! otherwise. A batch that the parent budget refuses is treated the same way,
//! from its first query. So the claims depend on the set of queries, the
//! budget and the batch size, never on their order or repetition.
//!
//! Values of registers go through [`Analysis::values`], with the same policy
//! of batches ([`crate::values::VALUE_BATCH`]). The first batch with a query
//! that a quota of the session refused is the last one asked, and every
//! later query, of this call and of later ones, is `Incomplete` with that
//! quota. A quota of one flow refuses the queries of its function alone,
//! since it does not depend on what the session did before.
//!
//! The session hands out claims and the location queries that state nothing
//! about owners or instructions ([`Analysis::place`],
//! [`Analysis::exports_around`], [`Analysis::symbols_at`],
//! [`Analysis::call_target_name`]), never the raw answers of the Locator, so
//! every consumer goes through the policy of [`crate::claim`]. A consumer of
//! whole flows reads a flow only through `Analysis::with_exact_flow`, which
//! lends it once [`crate::claim::flow_doubt`] finds it exact.

use std::fmt;

use crate::callers::CallerSession;
use crate::cfg::{
    CacheStats, CfgBudget, CfgError, CfgLimits, CfgResource, CfgStats, Flow, FlowCache,
    FlowOptions, search_work,
};
use crate::claim::{
    self, AddressClaim, ClaimQuery, FlowDoubt, Link, OperandClaim, OwnerClaim, SiteAxis, SiteLevel,
};
pub use crate::claim::{BranchSite, OperandSite};
use crate::code_index::CodeIndex;
use crate::dataflow::DefinitionStats;
use crate::events::safe_budgeted;
use crate::locate::{Exhaustion, ExportNeighbors, Locator, LocatorTables, Place, Symbol};
use crate::program::ProgramSet;
use crate::sites::BranchIndex;
use crate::strings::{StringCatalog, catalog};
use crate::symbols::{ExportTable, ImportTable, ImportTarget};
use crate::values::local::{LocalAnswer, LocalQuery, answer_locals};
use crate::values::{
    self, Buffers, DefinitionAnswer, DefinitionQuery, Load, TraceReader, Traced, VALUE_BATCH,
    ValueAnswer, ValueQuery, ValueSession, ValueStats,
};
use crate::xref::ReferenceIndex;
use crate::{Budget, ClassIndex, Error, FileTables, PeView, Va};

/// Addresses asked of the Locator at once. Fixed, since the address where a
/// quota stops the batches depends on it.
pub const CLAIM_BATCH: usize = 128;
/// Linear passes of a claim query over its addresses, charged with its
/// sorts.
const LINEAR_PASSES: u64 = 4;
/// Linear passes of a value query over its queries. The order, the distinct
/// queries, their counts by evidence and, per function, the count of its
/// points and stack positions, their list, the two passes of the replay over
/// the list (before and after each point), their places and states and the
/// answers.
const VALUE_PASSES: u64 = 10;

/// How many times each part of the session was built.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Builds {
    pub exports: u32,
    pub imports: u32,
    pub classes: u32,
    pub code_index: u32,
    pub references: u32,
    pub branches: u32,
    pub catalog: u32,
    pub locator_tables: u32,
    /// CFG sessions, each with its flow cache.
    pub sessions: u32,
}

#[derive(Debug)]
pub enum AnalysisError {
    /// An index could not be built.
    Index(Error),
    /// A flow query failed for a reason other than a quota.
    Flow(CfgError),
}

impl From<Error> for AnalysisError {
    fn from(error: Error) -> Self {
        Self::Index(error)
    }
}

impl AnalysisError {
    /// The same as [`Error::is_limit`].
    pub fn is_limit(&self) -> bool {
        match self {
            Self::Index(error) => error.is_limit(),
            Self::Flow(error) => matches!(error, CfgError::Exhausted(_)),
        }
    }
}

impl fmt::Display for AnalysisError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Index(error) => error.fmt(f),
            Self::Flow(error) => write!(f, "flow query failed ({error:?})"),
        }
    }
}

impl std::error::Error for AnalysisError {}

/// The parent budget, alone or lent to the CFG session. One per analysis,
/// kept inline so the session needs no allocation outside the budget.
#[allow(clippy::large_enum_variant)]
enum Funds<'p> {
    Parent(&'p mut Budget),
    /// The cache is declared first so it is dropped before its session.
    Session {
        cache: FlowCache,
        cfg: CfgBudget<'p>,
    },
    /// Only while the parent moves into a new session.
    Moving,
}

impl Funds<'_> {
    fn budget(&mut self) -> &mut Budget {
        match self {
            Funds::Parent(budget) => budget,
            Funds::Session { cfg, .. } => cfg.parent_mut(),
            Funds::Moving => unreachable!("the parent budget is moving"),
        }
    }
}

/// The tables that [`Analysis::with_tables`] and
/// [`Analysis::with_exact_flow`] lend.
pub(crate) struct FlowTables<'s, 'a> {
    pub image: &'a PeView<'a>,
    pub exports: &'s ExportTable<'a>,
    pub imports: &'s ImportTable<'a>,
    pub index: &'s CodeIndex<'a>,
}

/// Why [`Analysis::with_exact_flow`] lends no flow.
pub(crate) enum FlowRefusal {
    /// A quota refused the construction of the flow.
    Exhausted(CfgResource),
    /// The flow does not prove its own instructions.
    Doubt(FlowDoubt),
    /// The parent budget refused the work of the verdict.
    Parent(Error),
}

/// Shared indexes and flow session of one image, built on demand.
pub struct Analysis<'a, 'p> {
    image: &'a PeView<'a>,
    funds: Funds<'p>,
    session_limits: Option<CfgLimits>,
    exports: Option<ExportTable<'a>>,
    imports: Option<ImportTable<'a>>,
    classes: Option<ClassIndex>,
    code_index: Option<CodeIndex<'a>>,
    references: Option<ReferenceIndex>,
    branches: Option<BranchIndex>,
    catalog: Option<StringCatalog<'a>>,
    tables: Option<LocatorTables>,
    values: ValueSession,
    pub(crate) callers: CallerSession,
    builds: Builds,
}

impl<'a, 'p> Analysis<'a, 'p> {
    /// A session that has built nothing yet. The CFG session gets
    /// `CfgLimits::for_budget` of what the parent has left when the first
    /// flow query opens it.
    pub fn new(image: &'a PeView<'a>, budget: &'p mut Budget) -> Self {
        Self {
            image,
            funds: Funds::Parent(budget),
            session_limits: None,
            exports: None,
            imports: None,
            classes: None,
            code_index: None,
            references: None,
            branches: None,
            catalog: None,
            tables: None,
            values: ValueSession::new(),
            callers: CallerSession::default(),
            builds: Builds::default(),
        }
    }

    /// A session whose CFG session, when it opens, gets `limits`.
    pub fn with_session_limits(
        image: &'a PeView<'a>,
        budget: &'p mut Budget,
        limits: CfgLimits,
    ) -> Self {
        Self {
            session_limits: Some(limits),
            ..Self::new(image, budget)
        }
    }

    /// The session, with `accepted` as what its queries of values and of
    /// definitions, and its lists, may suppose about the program. A new
    /// session accepts [`crate::program::Supposition::ConstructorFrame`], the
    /// only one that they use, and an answer that supposes it says so.
    pub fn supposing(mut self, accepted: ProgramSet) -> Self {
        self.values.accepted = accepted;
        self
    }

    /// What the answers of the session may suppose about the program.
    pub(crate) fn accepted(&self) -> ProgramSet {
        self.values.accepted
    }

    pub fn image(&self) -> &'a PeView<'a> {
        self.image
    }

    pub fn builds(&self) -> Builds {
        self.builds
    }

    /// The parent budget, for the work of the command itself.
    pub fn budget(&mut self) -> &mut Budget {
        self.funds.budget()
    }

    /// Counters of the CFG session and of its flow cache, `None` until a
    /// flow query opens the session.
    pub fn session_stats(&self) -> Option<(CfgStats, CacheStats)> {
        match &self.funds {
            Funds::Session { cache, cfg } => Some((cfg.stats(), cache.stats.clone())),
            _ => None,
        }
    }

    /// How the tables that the session has read so far were read.
    pub fn tables_read(&self) -> FileTables {
        let mut tables = FileTables::default();
        if let Some(exports) = &self.exports {
            tables.add_exports(exports);
        }
        if let Some(imports) = &self.imports {
            tables.add_imports(imports);
        }
        if let Some(classes) = &self.classes {
            tables.add_relocations(classes);
        }
        tables
    }

    pub fn exports(&mut self) -> Result<&ExportTable<'a>, Error> {
        self.ensure_exports()?;
        Ok(self.exports.as_ref().unwrap())
    }

    /// The export table with the parent budget that its queries charge.
    pub fn exports_with_budget(&mut self) -> Result<(&ExportTable<'a>, &mut Budget), Error> {
        self.ensure_exports()?;
        Ok((self.exports.as_ref().unwrap(), self.funds.budget()))
    }

    pub fn imports(&mut self) -> Result<&ImportTable<'a>, Error> {
        self.ensure_imports()?;
        Ok(self.imports.as_ref().unwrap())
    }

    pub fn classes(&mut self) -> Result<&ClassIndex, Error> {
        self.ensure_classes()?;
        Ok(self.classes.as_ref().unwrap())
    }

    pub fn code_index(&mut self) -> Result<&CodeIndex<'a>, Error> {
        self.ensure_code_index()?;
        Ok(self.code_index.as_ref().unwrap())
    }

    /// The reference index with the parent budget that its queries charge.
    pub fn references(&mut self) -> Result<(&mut ReferenceIndex, &mut Budget), Error> {
        if self.references.is_none() {
            let index = ReferenceIndex::build(self.image, self.funds.budget())?;
            self.references = Some(index);
            self.builds.references += 1;
        }
        Ok((self.references.as_mut().unwrap(), self.funds.budget()))
    }

    /// The direct branches of the image to every start of its code index,
    /// from one scan. One that a quota stopped stays stopped.
    pub fn branches(&mut self) -> Result<&BranchIndex, Error> {
        if self.branches.is_none() {
            self.ensure_code_index()?;
            let starts = self.code_index.as_ref().unwrap().starts();
            let index = BranchIndex::build(self.image, starts, self.funds.budget())?;
            self.branches = Some(index);
            self.builds.branches += 1;
        }
        Ok(self.branches.as_ref().unwrap())
    }

    /// [`Analysis::branches`] with the budget, for a query that charges as it
    /// reads.
    pub(crate) fn branches_and_budget(&mut self) -> Result<(&BranchIndex, &mut Budget), Error> {
        self.branches()?;
        Ok((self.branches.as_ref().unwrap(), self.funds.budget()))
    }

    /// The string literal catalog of `str`.
    pub(crate) fn catalog(&mut self) -> Result<&StringCatalog<'a>, Error> {
        if self.catalog.is_none() {
            self.ensure_exports()?;
            let built = catalog(
                self.image,
                self.exports.as_ref().unwrap(),
                self.funds.budget(),
            )?;
            self.catalog = Some(built);
            self.builds.catalog += 1;
        }
        Ok(self.catalog.as_ref().unwrap())
    }

    /// The literal catalog, the reference index and the parent budget at
    /// once, for a command that reads the catalog while it asks the index.
    pub(crate) fn literals_and_references(
        &mut self,
    ) -> Result<(&StringCatalog<'a>, &mut ReferenceIndex, &mut Budget), Error> {
        self.catalog()?;
        self.references()?;
        Ok((
            self.catalog.as_ref().unwrap(),
            self.references.as_mut().unwrap(),
            self.funds.budget(),
        ))
    }

    /// Addresses of the string literals of the catalog, then of its PChar
    /// strings, each in catalog order.
    pub fn literal_vas(&mut self) -> Result<impl Iterator<Item = Va> + '_, Error> {
        let catalog = self.catalog()?;
        Ok(catalog
            .literals
            .iter()
            .chain(&catalog.pchars)
            .map(|literal| literal.va))
    }

    fn ensure_exports(&mut self) -> Result<(), Error> {
        if self.exports.is_none() {
            self.exports = Some(ExportTable::parse(self.image, self.funds.budget())?);
            self.builds.exports += 1;
        }
        Ok(())
    }

    fn ensure_imports(&mut self) -> Result<(), Error> {
        if self.imports.is_none() {
            self.imports = Some(ImportTable::parse(self.image, self.funds.budget())?);
            self.builds.imports += 1;
        }
        Ok(())
    }

    fn ensure_classes(&mut self) -> Result<(), Error> {
        if self.classes.is_none() {
            self.classes = Some(ClassIndex::discover(self.image, self.funds.budget())?);
            self.builds.classes += 1;
        }
        Ok(())
    }

    fn ensure_code_index(&mut self) -> Result<(), Error> {
        if self.code_index.is_none() {
            self.ensure_exports()?;
            self.ensure_imports()?;
            self.ensure_classes()?;
            let index = CodeIndex::build(
                self.image,
                self.exports.as_ref().unwrap(),
                self.imports.as_ref().unwrap(),
                self.classes.as_ref().unwrap(),
                self.funds.budget(),
            )?;
            self.code_index = Some(index);
            self.builds.code_index += 1;
        }
        Ok(())
    }

    /// Builds the indexes and tables of the Locator, without opening the
    /// CFG session.
    pub fn prepare_locator(&mut self) -> Result<(), Error> {
        if self.tables.is_none() {
            self.ensure_code_index()?;
            let tables = LocatorTables::build(
                self.image,
                self.exports.as_ref().unwrap(),
                self.imports.as_ref().unwrap(),
                self.classes.as_ref().unwrap(),
                self.code_index.as_ref().unwrap(),
                self.funds.budget(),
            )?;
            self.tables = Some(tables);
            self.builds.locator_tables += 1;
        }
        Ok(())
    }

    fn ensure_session(&mut self) {
        if !matches!(self.funds, Funds::Parent(_)) {
            return;
        }
        let Funds::Parent(parent) = std::mem::replace(&mut self.funds, Funds::Moving) else {
            unreachable!()
        };
        let limits = self
            .session_limits
            .unwrap_or_else(|| CfgLimits::for_budget(parent, u64::from(self.image.image_size())));
        self.funds = Funds::Session {
            cache: FlowCache::new(),
            cfg: CfgBudget::new(parent, limits),
        };
        self.builds.sessions += 1;
    }

    /// Runs `query` with the CFG session, building no index.
    pub(crate) fn with_session<R>(&mut self, query: impl FnOnce(&mut CfgBudget<'p>) -> R) -> R {
        self.ensure_session();
        let Funds::Session { cfg, .. } = &mut self.funds else {
            unreachable!("the session was just opened")
        };
        query(cfg)
    }

    /// Runs `query` with the Locator, the flow cache and the CFG session,
    /// building what is missing first. Every flow query of the session goes
    /// through it, so all of them share one cache with `FlowOptions::LOCATE`.
    pub(crate) fn with_locator<R>(
        &mut self,
        query: impl FnOnce(&Locator<'_>, &mut FlowCache, &mut CfgBudget<'p>) -> R,
    ) -> Result<R, Error> {
        self.prepare_locator()?;
        self.ensure_session();
        let Funds::Session { cache, cfg } = &mut self.funds else {
            unreachable!("the session was just opened")
        };
        let locator = Locator::from_tables(
            self.image,
            self.imports.as_ref().unwrap(),
            self.classes.as_ref().unwrap(),
            self.code_index.as_ref().unwrap(),
            self.tables.as_ref().unwrap(),
        )?;
        Ok(query(&locator, cache, cfg))
    }

    /// Runs `query` with the code index, the symbol tables and the parent
    /// budget inside the CFG session, building what is missing first. It
    /// lends no flow and does not build the Locator tables.
    pub(crate) fn with_tables<R>(
        &mut self,
        query: impl FnOnce(&FlowTables<'_, 'a>, &mut Budget) -> R,
    ) -> Result<R, Error> {
        self.ensure_code_index()?;
        self.ensure_session();
        let Funds::Session { cfg, .. } = &mut self.funds else {
            unreachable!("the session was just opened")
        };
        let tables = FlowTables {
            image: self.image,
            exports: self.exports.as_ref().unwrap(),
            imports: self.imports.as_ref().unwrap(),
            index: self.code_index.as_ref().unwrap(),
        };
        Ok(query(&tables, cfg.parent_mut()))
    }

    /// Runs `query` with the `FlowOptions::LOCATE` flow of `start` once
    /// [`claim::flow_doubt`] finds it exact, or with why it does not, so a
    /// consumer of whole flows, such as `fingerprint`, never reads a flow
    /// that the claims would not trust. The flow comes from the cache and the
    /// session of the claims. A flow error other than a quota is returned.
    pub(crate) fn with_exact_flow<R>(
        &mut self,
        start: Va,
        query: impl FnOnce(&FlowTables<'_, 'a>, Result<&Flow, FlowRefusal>, &mut CfgBudget<'p>) -> R,
    ) -> Result<R, AnalysisError> {
        self.ensure_code_index()?;
        self.ensure_session();
        let Funds::Session { cache, cfg } = &mut self.funds else {
            unreachable!("the session was just opened")
        };
        let tables = FlowTables {
            image: self.image,
            exports: self.exports.as_ref().unwrap(),
            imports: self.imports.as_ref().unwrap(),
            index: self.code_index.as_ref().unwrap(),
        };
        let built = cache.get(
            tables.image,
            tables.index,
            tables.imports,
            start,
            FlowOptions::LOCATE,
            cfg,
        );
        let verdict = match built {
            // The verdict reads every unresolved reference once.
            Ok(flow) => match cfg.parent_mut().work(flow.unresolved.len() as u64 + 1) {
                Err(error) => Err(FlowRefusal::Parent(error)),
                Ok(()) => match claim::flow_doubt(flow) {
                    Some(doubt) => Err(FlowRefusal::Doubt(doubt)),
                    None => Ok(flow),
                },
            },
            Err(CfgError::Exhausted(resource)) => Err(FlowRefusal::Exhausted(resource)),
            Err(error) => return Err(AnalysisError::Flow(error)),
        };
        Ok(query(&tables, verdict, cfg))
    }

    /// Runs `query` with the flow cache and the CFG session, building what is
    /// missing first, so a consumer of a claim can read the flow of the start
    /// that the claim names. [`Flows::get`] uses `FlowOptions::LOCATE`, the
    /// profile of the claims, so both share the cached flows. What a flow
    /// allows a command to state stays the claim's decision.
    pub(crate) fn with_flows<R>(
        &mut self,
        query: impl FnOnce(&Flows<'_, 'a>, &mut FlowCache, &mut CfgBudget<'p>) -> R,
    ) -> Result<R, Error> {
        self.prepare_locator()?;
        self.ensure_session();
        let Funds::Session { cache, cfg } = &mut self.funds else {
            unreachable!("the session was just opened")
        };
        let flows = Flows {
            image: self.image,
            index: self.code_index.as_ref().unwrap(),
            imports: self.imports.as_ref().unwrap(),
        };
        Ok(query(&flows, cache, cfg))
    }

    /// The Locator over the prepared indexes, borrowing only them.
    fn locator(&self) -> Result<Locator<'_>, Error> {
        Locator::from_tables(
            self.image,
            self.imports.as_ref().unwrap(),
            self.classes.as_ref().unwrap(),
            self.code_index.as_ref().unwrap(),
            self.tables.as_ref().unwrap(),
        )
    }

    /// Where `va` lies in the image, without building any flow.
    pub fn place(&mut self, va: Va) -> Result<Place, Error> {
        self.prepare_locator()?;
        Ok(self.locator()?.place(va))
    }

    /// Nearest exports around `va` that may name code.
    pub fn exports_around(&mut self, va: Va) -> Result<ExportNeighbors<'_>, Error> {
        self.prepare_locator()?;
        let locator = self.locator()?;
        Ok(locator.exports_around(va))
    }

    /// Visits every symbol that sits exactly at `va`, charged to the parent.
    pub fn symbols_at(&mut self, va: Va, visit: impl FnMut(Symbol<'_>)) -> Result<(), Error> {
        self.prepare_locator()?;
        let locator = Locator::from_tables(
            self.image,
            self.imports.as_ref().unwrap(),
            self.classes.as_ref().unwrap(),
            self.code_index.as_ref().unwrap(),
            self.tables.as_ref().unwrap(),
        )?;
        locator.symbols_at(va, self.funds.budget(), visit)
    }

    /// Whether the address in the dword at `at` stays right when the image is
    /// loaded somewhere else, because a relocation has that dword or because
    /// the headers say that the image cannot be. Any other one is only a
    /// number, as is every one of an image whose table changes a dword twice
    /// or in part. A quota may refuse the index of the relocations, which is that
    /// of the flow session.
    pub(crate) fn follows_image(&mut self, at: Va) -> Result<Result<bool, Exhaustion>, Error> {
        let Some(rva) = self.image.va_to_rva(at) else {
            return Ok(Ok(false));
        };
        self.ensure_session();
        let Funds::Session { cfg, .. } = &mut self.funds else {
            unreachable!("the session was just opened")
        };
        let relocations = match cfg.take_relocations(self.image) {
            Ok(relocations) => relocations,
            Err(stop) => return Ok(Err(Exhaustion::Cfg(stop.resource()))),
        };
        let paid = cfg.parent_mut().work(search_work(relocations.len()));
        let follows = relocations.follows_image(rva.0);
        cfg.return_relocations(relocations);
        paid.map(|()| Ok(follows))
    }

    /// Name of a call or jump target, charged to the parent.
    pub fn call_target_name(&mut self, target: Va) -> Result<Option<Symbol<'_>>, Error> {
        self.prepare_locator()?;
        let locator = Locator::from_tables(
            self.image,
            self.imports.as_ref().unwrap(),
            self.classes.as_ref().unwrap(),
            self.code_index.as_ref().unwrap(),
            self.tables.as_ref().unwrap(),
        )?;
        locator.call_target_name(target, self.funds.budget())
    }

    /// The same as a text, for a target that has a name.
    pub(crate) fn call_target_text(&mut self, target: Va) -> Result<Option<String>, Error> {
        self.prepare_locator()?;
        let locator = Locator::from_tables(
            self.image,
            self.imports.as_ref().unwrap(),
            self.classes.as_ref().unwrap(),
            self.code_index.as_ref().unwrap(),
            self.tables.as_ref().unwrap(),
        )?;
        let budget = self.funds.budget();
        let name = match locator.call_target_name(target, budget)? {
            Some(Symbol::Export(export)) => export.name,
            Some(Symbol::ImportThunk {
                target: ImportTarget::Name { name, .. },
                ..
            }) => name,
            _ => return Ok(None),
        };
        safe_budgeted(name, budget).map(Some)
    }

    /// Claims of `vas`, sites where an instruction must start and whose
    /// branch target, if any, is unknown, on both axes, in the same order,
    /// under the batch policy of the session. Without a target, the start
    /// of an exception stub is never confirmed (`StubCheck::TargetUnchecked`),
    /// so a branch scan asks [`Analysis::branch_claims`] instead.
    pub fn claims(&mut self, vas: &[Va]) -> Result<Claims<AddressClaim>, AnalysisError> {
        self.run(vas, |claim| claim)
    }

    /// Owner claims of `vas`, in the same order, under the batch policy of
    /// the session. Each claim is the owner axis of [`Analysis::claims`],
    /// kept alone so that a query of many addresses pays for less memory.
    pub fn owner_claims(&mut self, vas: &[Va]) -> Result<Claims<OwnerClaim>, AnalysisError> {
        self.run(vas, |claim| claim.owner)
    }

    /// Claims of sites found by a branch scan, in the same order. A site
    /// that only the start of an exception stub confirms has the branch
    /// decoded there checked against the target that the scan read.
    pub fn branch_claims(
        &mut self,
        sites: &[BranchSite],
    ) -> Result<Claims<AddressClaim>, AnalysisError> {
        self.run(sites, |claim| claim)
    }

    /// Claims of the operand sites of references to data, in the same order,
    /// with the operand axis ([`OperandClaim`]) in place of the site axis. An
    /// operand lies inside the instruction that reads it, so it is never
    /// dropped as inside another instruction.
    pub fn operand_claims(
        &mut self,
        sites: &[OperandSite],
    ) -> Result<Claims<AddressClaim<OperandClaim>>, AnalysisError> {
        self.run(sites, |claim| claim)
    }

    fn run<K: ClaimQuery + Ord, T: Copy>(
        &mut self,
        keys: &[K],
        project: impl Fn(AddressClaim<K::Site>) -> T,
    ) -> Result<Claims<T>, AnalysisError> {
        let address = K::va;
        // Nothing to place, so nothing is built.
        if keys.is_empty() {
            return Ok(Claims {
                claims: Vec::new(),
                attribution: Attribution::default(),
            });
        }
        self.prepare_locator()?;
        // The claims, the order and the distinct queries belong to the
        // caller and are charged before any flow.
        let budget = self.funds.budget();
        let mut order: Vec<u32> = Vec::new();
        budget.allocate(&mut order, keys.len())?;
        // Once to sort, once to map each query back by binary search, and
        // the linear passes that fill the order, count and list the distinct
        // queries and count their claims.
        budget.sort(keys.len())?;
        budget.sort(keys.len())?;
        budget.work((keys.len() as u64).saturating_mul(LINEAR_PASSES))?;
        order.extend(0..u32::try_from(keys.len()).map_err(|_| Error::Limit("addresses"))?);
        order.sort_unstable_by_key(|&at| keys[at as usize]);
        let distinct = usize::from(!order.is_empty())
            + order
                .windows(2)
                .filter(|pair| keys[pair[0] as usize] != keys[pair[1] as usize])
                .count();
        let mut sites: Vec<K> = Vec::new();
        budget.allocate(&mut sites, distinct)?;
        let mut per_site: Vec<T> = Vec::new();
        budget.allocate(&mut per_site, distinct)?;
        let mut claims: Vec<T> = Vec::new();
        budget.allocate(&mut claims, keys.len())?;
        // One answer buffer serves every batch, paid for once.
        let mut answers: Vec<AddressClaim<K::Site>> = Vec::new();
        budget.allocate(&mut answers, distinct.min(CLAIM_BATCH))?;
        for &at in &order {
            let key = keys[at as usize];
            if sites.last() != Some(&key) {
                sites.push(key);
            }
        }
        drop(order);

        let mut attribution = Attribution::default();
        let mut stop: Option<Refusal> = None;
        for batch in sites.chunks(CLAIM_BATCH) {
            // The answers of an asked batch, or whether the parent paid for
            // placing a batch that is not asked and the quota of its claims.
            let mut refused = stop.map(|refusal| refusal.cause);
            answers.clear();
            if refused.is_none() {
                let asked = self.with_locator(|locator, cache, cfg| {
                    locator.claims_into(cache, cfg, batch, &mut answers)
                })?;
                match asked {
                    Ok(()) => {}
                    Err(CfgError::Exhausted(resource)) => {
                        let cause = Exhaustion::Cfg(resource);
                        stop = Some(Refusal {
                            site: address(&batch[0]),
                            cause,
                        });
                        refused = Some(cause);
                    }
                    Err(error) => return Err(AnalysisError::Flow(error)),
                }
            }
            let unasked = refused.map(|cause| self.unasked(batch.len(), cause));
            let locator = self.locator()?;
            for (at, key) in batch.iter().enumerate() {
                let claim = match unasked {
                    None => answers[at],
                    Some((placed, cause)) => {
                        let place = locator.place(address(key));
                        if placed && !place.is_backed_code() {
                            AddressClaim::not_code(place)
                        } else {
                            AddressClaim::not_analyzed(cause)
                        }
                    }
                };
                if stop.is_none()
                    && let Some(cause) = claim.refusal
                {
                    stop = Some(Refusal {
                        site: address(key),
                        cause,
                    });
                }
                attribution.count(&claim);
                per_site.push(project(claim));
            }
        }
        attribution.first_refusal = stop;
        for key in keys {
            let at = sites.partition_point(|site| site < key);
            claims.push(per_site[at]);
        }
        Ok(Claims {
            claims,
            attribution,
        })
    }

    /// Values of registers at points of functions, in the order of `queries`,
    /// under the batch policy of the session. An empty query builds and
    /// charges nothing. Otherwise the sorts and the linear passes over the
    /// queries are charged before any flow, with the memory that the query
    /// keeps, the answers in the order of the input, the order and the
    /// distinct queries with their answers. The queries are deduplicated,
    /// sorted by function and point and asked in batches of `VALUE_BATCH`. A
    /// function is analysed once, with all its queries, in the batch where
    /// they begin, and the buffers of its points are charged as they grow.
    /// See [`crate::values`] for the answer of each function.
    pub fn values(&mut self, queries: &[ValueQuery]) -> Result<Values, AnalysisError> {
        if queries.is_empty() {
            return Ok(Values::default());
        }
        self.ensure_code_index()?;
        let budget = self.funds.budget();
        let mut order: Vec<u32> = Vec::new();
        budget.allocate(&mut order, queries.len())?;
        // Once to sort, once to map each query back by binary search, once
        // for the search of each point among the points of its function, and
        // the linear passes.
        for _ in 0..3 {
            budget.sort(queries.len())?;
        }
        budget.work((queries.len() as u64).saturating_mul(VALUE_PASSES))?;
        // One search per function among the functions refused before, at
        // most one more per query.
        budget
            .work((queries.len() as u64).saturating_mul(self.values.search_work(queries.len())))?;
        order.extend(0..u32::try_from(queries.len()).map_err(|_| Error::Limit("queries"))?);
        order.sort_unstable_by_key(|&at| queries[at as usize]);
        let distinct = usize::from(!order.is_empty())
            + order
                .windows(2)
                .filter(|pair| queries[pair[0] as usize] != queries[pair[1] as usize])
                .count();
        let mut sites: Vec<ValueQuery> = Vec::new();
        budget.allocate(&mut sites, distinct)?;
        let mut per_site: Vec<ValueAnswer> = Vec::new();
        budget.allocate(&mut per_site, distinct)?;
        let mut answers: Vec<ValueAnswer> = Vec::new();
        budget.allocate(&mut answers, queries.len())?;
        let mut buffers = Buffers::default();
        for &at in &order {
            let query = queries[at as usize];
            if sites.last() != Some(&query) {
                sites.push(query);
            }
        }
        drop(order);

        self.ensure_session();
        let Funds::Session { cache, cfg } = &mut self.funds else {
            unreachable!("the session was just opened")
        };
        let tables = FlowTables {
            image: self.image,
            exports: self.exports.as_ref().unwrap(),
            imports: self.imports.as_ref().unwrap(),
            index: self.code_index.as_ref().unwrap(),
        };
        let session = &mut self.values;
        // A function is analysed once, in the batch where its queries begin,
        // with all of them. Its answers in later batches stand only if those
        // batches are asked. A cumulative quota of the session ends the
        // batches after the one that it refused, for this query alone.
        let mut stop = None;
        for start in (0..sites.len()).step_by(VALUE_BATCH) {
            let end = (start + VALUE_BATCH).min(sites.len());
            if let Some(stop) = stop {
                let evidence = values::Evidence::Incomplete(stop);
                per_site.truncate(start);
                per_site.extend(
                    sites[start..end]
                        .iter()
                        .map(|query| values::without(query, evidence)),
                );
                continue;
            }
            session.stats.batches += 1;
            while per_site.len() < end {
                let at = per_site.len();
                let function = sites[at].function;
                let group = at + sites[at..].partition_point(|query| query.function == function);
                let refused = values::answer_function(
                    session,
                    &tables,
                    cache,
                    cfg,
                    &sites[at..group],
                    &mut buffers,
                    &mut per_site,
                    stop.is_some(),
                )
                .map_err(AnalysisError::Flow)?;
                stop = stop.or(refused);
            }
        }
        let mut first_refusal = None;
        for (query, answer) in sites.iter().zip(&per_site) {
            let stats = &mut session.stats;
            match answer.evidence() {
                values::Evidence::Proven { .. } => stats.proven += 1,
                values::Evidence::Degraded(_) => stats.degraded += 1,
                values::Evidence::Incomplete(cause) => {
                    stats.incomplete += 1;
                    first_refusal = first_refusal.or(Some((*query, cause)));
                }
                values::Evidence::NotAnalyzed(_) => stats.not_analyzed += 1,
            }
        }
        for query in queries {
            let at = sites.partition_point(|site| site < query);
            answers.push(per_site[at]);
        }
        Ok(Values {
            answers,
            first_refusal,
        })
    }

    /// The definitions of registers at points of functions, in the order of `queries`. An empty
    /// query builds and charges nothing. The queries are deduplicated and sorted by function
    /// and point, charged with the memory of the answers before any flow, and each function is
    /// asked once with all its queries. A cumulative quota of the session that refuses a
    /// function ends the query there, and the functions after it are answered with that quota.
    /// See [`crate::values::DefinitionQuery`].
    pub fn definitions(
        &mut self,
        queries: &[DefinitionQuery],
    ) -> Result<DefinitionAnswers, AnalysisError> {
        self.define(queries, None)
    }

    /// The answers of [`Analysis::definitions`] and, for each definition of theirs that loads the
    /// register through another one, the definitions of that one before the load, found in the
    /// same pass of the function. A quota that refuses the loads of a function refuses its
    /// answers too.
    pub fn definitions_and_loads(
        &mut self,
        queries: &[DefinitionQuery],
    ) -> Result<(DefinitionAnswers, Loads), AnalysisError> {
        let mut loads = Vec::new();
        let answers = self.define(queries, Some(&mut loads))?;
        Ok((answers, Loads(loads)))
    }

    fn define(
        &mut self,
        queries: &[DefinitionQuery],
        mut loads: Option<&mut Vec<Load>>,
    ) -> Result<DefinitionAnswers, AnalysisError> {
        if queries.is_empty() {
            return Ok(DefinitionAnswers::default());
        }
        self.ensure_code_index()?;
        let budget = self.funds.budget();
        let count = queries.len();
        let mut sites: Vec<DefinitionQuery> = Vec::new();
        budget.allocate(&mut sites, count)?;
        let mut per_site: Vec<DefinitionAnswer> = Vec::new();
        budget.allocate(&mut per_site, count)?;
        let mut answers: Vec<DefinitionAnswer> = Vec::new();
        budget.allocate(&mut answers, count)?;
        // Once to sort and once to map each query back by binary search, the linear passes, and
        // a search per function among the functions that a value query refused.
        budget.sort(count)?;
        budget.sort(count)?;
        budget.work((count as u64).saturating_mul(VALUE_PASSES))?;
        budget.work((count as u64).saturating_mul(self.values.search_work(count)))?;
        sites.extend_from_slice(queries);
        sites.sort_unstable();
        sites.dedup();

        self.ensure_session();
        let Funds::Session { cache, cfg } = &mut self.funds else {
            unreachable!("the session was just opened")
        };
        let tables = FlowTables {
            image: self.image,
            exports: self.exports.as_ref().unwrap(),
            imports: self.imports.as_ref().unwrap(),
            index: self.code_index.as_ref().unwrap(),
        };
        let mut buffers = Default::default();
        let mut stop = None;
        while let Some(first) = sites.get(per_site.len()) {
            let at = per_site.len();
            if let Some(stop) = stop {
                per_site.extend(sites[at..].iter().map(|query| values::unasked(query, stop)));
                break;
            }
            let group = at + sites[at..].partition_point(|query| query.function == first.function);
            stop = values::answer_definitions(
                &mut self.values,
                &tables,
                cache,
                cfg,
                &sites[at..group],
                &mut buffers,
                &mut per_site,
                loads.as_deref_mut(),
            )
            .map_err(AnalysisError::Flow)?;
        }
        let first_refusal =
            sites
                .iter()
                .zip(&per_site)
                .find_map(|(query, answer)| match answer.evidence() {
                    values::DefEvidence::Incomplete(cause) => Some((*query, cause)),
                    _ => None,
                });
        for query in queries {
            answers.push(per_site[sites.partition_point(|site| site < query)]);
        }
        Ok(DefinitionAnswers {
            answers,
            first_refusal,
        })
    }

    /// What the loads of `queries` find in the stack positions that they read, in the order of
    /// the queries, each function asked once as in [`Analysis::definitions`]. The queries after a
    /// cumulative quota of the session are answered with that quota.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "no command asks for the stack positions yet")
    )]
    pub(crate) fn locals(
        &mut self,
        queries: &[LocalQuery],
    ) -> Result<Vec<LocalAnswer>, AnalysisError> {
        if queries.is_empty() {
            return Ok(Vec::new());
        }
        self.ensure_code_index()?;
        let budget = self.funds.budget();
        let count = queries.len();
        let mut sites: Vec<LocalQuery> = Vec::new();
        budget.allocate(&mut sites, count)?;
        let mut per_site: Vec<LocalAnswer> = Vec::new();
        budget.allocate(&mut per_site, count)?;
        let mut answers: Vec<LocalAnswer> = Vec::new();
        budget.allocate(&mut answers, count)?;
        // As for the definitions.
        budget.sort(count)?;
        budget.sort(count)?;
        budget.work((count as u64).saturating_mul(VALUE_PASSES))?;
        budget.work((count as u64).saturating_mul(self.values.search_work(count)))?;
        sites.extend_from_slice(queries);
        sites.sort_unstable();
        sites.dedup();

        self.ensure_session();
        let Funds::Session { cache, cfg } = &mut self.funds else {
            unreachable!("the session was just opened")
        };
        let tables = FlowTables {
            image: self.image,
            exports: self.exports.as_ref().unwrap(),
            imports: self.imports.as_ref().unwrap(),
            index: self.code_index.as_ref().unwrap(),
        };
        let mut buffers = Default::default();
        let mut stop = None;
        while let Some(first) = sites.get(per_site.len()) {
            let at = per_site.len();
            if let Some(stop) = stop {
                per_site.resize(sites.len(), LocalAnswer::unasked(stop));
                break;
            }
            let group = at + sites[at..].partition_point(|query| query.function == first.function);
            stop = answer_locals(
                &mut self.values,
                &tables,
                cache,
                cfg,
                &sites[at..group],
                &mut buffers,
                &mut per_site,
            )
            .map_err(AnalysisError::Flow)?;
        }
        for query in queries {
            answers.push(per_site[sites.partition_point(|site| site < query)]);
        }
        Ok(answers)
    }

    /// Lends to `reader` the list of each function of `queries`, by address, with what its
    /// answers need ([`crate::values::trace`]). Each function is read once whatever the order of
    /// the questions. One that a quota refuses has no list, and the functions after a quota that
    /// ends everything have the same refusal.
    pub fn traces(
        &mut self,
        queries: &[DefinitionQuery],
        reader: &mut dyn TraceReader,
    ) -> Result<(), AnalysisError> {
        if queries.is_empty() {
            return Ok(());
        }
        self.ensure_code_index()?;
        let budget = self.funds.budget();
        let mut sites: Vec<DefinitionQuery> = Vec::new();
        budget.allocate(&mut sites, queries.len())?;
        budget.sort(queries.len())?;
        budget
            .work((queries.len() as u64).saturating_mul(self.values.search_work(queries.len())))?;
        sites.extend_from_slice(queries);
        sites.sort_unstable();
        sites.dedup();

        self.ensure_session();
        let Funds::Session { cache, cfg } = &mut self.funds else {
            unreachable!("the session was just opened")
        };
        let tables = FlowTables {
            image: self.image,
            exports: self.exports.as_ref().unwrap(),
            imports: self.imports.as_ref().unwrap(),
            index: self.code_index.as_ref().unwrap(),
        };
        let mut buffers = values::TraceBuffers::new();
        let mut stop = None;
        for queries in sites.chunk_by(|one, two| one.function == two.function) {
            let refusal = match stop {
                Some(refusal) => Err(refusal),
                None => values::trace_function(
                    &mut self.values,
                    &tables,
                    cache,
                    cfg,
                    queries,
                    &mut |target, budget| reader.wants(target, budget),
                    &mut buffers,
                )
                .map_err(AnalysisError::Flow)?,
            };
            if let Err(values::Refusal::Incomplete(exhaustion)) = refusal
                && exhaustion.spent()
            {
                stop = refusal.err();
            }
            let traced = Traced {
                function: queries[0].function,
                queries,
                list: refusal.map(|()| &buffers.trace),
            };
            reader.read(traced, cfg.parent_mut())?;
        }
        Ok(())
    }

    /// Counters of the queries of definitions of the session.
    pub fn definition_stats(&self) -> DefinitionStats {
        self.values.definitions
    }

    /// The CFG session, `None` until a flow query opens it, for its
    /// counters and pools.
    pub fn session_budget(&self) -> Option<&CfgBudget<'p>> {
        match &self.funds {
            Funds::Session { cfg, .. } => Some(cfg),
            _ => None,
        }
    }

    /// The flow cache of the session, `None` until a flow query opens it.
    pub fn flow_cache(&self) -> Option<&FlowCache> {
        match &self.funds {
            Funds::Session { cache, .. } => Some(cache),
            _ => None,
        }
    }

    /// Counters of the value queries of the session.
    pub fn value_stats(&self) -> ValueStats {
        self.values.stats
    }

    /// The effects of the calls that the value queries prepared.
    pub fn effects(&self) -> &crate::abi::EffectCache {
        &self.values.effects
    }

    /// Counters of the effects of the calls that the value queries prepared.
    pub fn effect_stats(&self) -> crate::abi::EffectStats {
        self.values.effects.stats()
    }

    /// Claims of `keys`, in the same order, for a query whose own charges
    /// the parent refused with `cause`, as [`Analysis::run`] answers a batch
    /// that is not asked. The claims and the distinct addresses are charged
    /// to the parent first, and a refusal of them is the error. The first
    /// refusal is the lowest address, since every one was refused at once.
    pub(crate) fn refused<K: ClaimQuery + Ord>(
        &mut self,
        keys: &[K],
        cause: Exhaustion,
    ) -> Result<Claims<AddressClaim<K::Site>>, Error> {
        let budget = self.funds.budget();
        let mut claims: Vec<AddressClaim<K::Site>> = Vec::new();
        budget.allocate(&mut claims, keys.len())?;
        let mut distinct: Vec<Va> = Vec::new();
        budget.allocate(&mut distinct, keys.len())?;
        // Once to sort, once to map each query back by binary search, and
        // the passes that list the distinct addresses.
        budget.sort(keys.len())?;
        budget.sort(keys.len())?;
        budget.work((keys.len() as u64).saturating_mul(2))?;
        distinct.extend(keys.iter().map(K::va));
        distinct.sort_unstable();
        distinct.dedup();
        let mut per_site: Vec<AddressClaim<K::Site>> = Vec::new();
        self.funds
            .budget()
            .allocate(&mut per_site, distinct.len())?;
        let (placed, cause) = self.unasked(distinct.len(), cause);
        let locator = match self.tables {
            Some(_) if placed => Some(self.locator()?),
            _ => None,
        };
        let mut attribution = Attribution::default();
        for &va in &distinct {
            let place = locator.as_ref().map(|locator| locator.place(va));
            let claim = match place {
                Some(place) if !place.is_backed_code() => AddressClaim::not_code(place),
                _ => AddressClaim::not_analyzed(cause),
            };
            if attribution.first_refusal.is_none() && claim.refusal.is_some() {
                attribution.first_refusal = Some(Refusal { site: va, cause });
            }
            attribution.count(&claim);
            per_site.push(claim);
        }
        for key in keys {
            claims.push(per_site[distinct.partition_point(|&va| va < key.va())]);
        }
        Ok(Claims {
            claims,
            attribution,
        })
    }

    /// Charges the placement of the `len` addresses of a batch that is not
    /// asked, at one unit of parent work each, and the quota they are
    /// answered with. Placed, each one is answered from its place alone.
    /// Without that work every one is `NotAnalyzed` by it.
    fn unasked(&mut self, len: usize, cause: Exhaustion) -> (bool, Exhaustion) {
        if self.funds.budget().work(len as u64).is_ok() {
            (true, cause)
        } else {
            (false, Exhaustion::Cfg(CfgResource::ParentWork))
        }
    }
}

/// The indexes that build a flow of the session.
pub(crate) struct Flows<'s, 'a> {
    pub image: &'a PeView<'a>,
    pub(crate) index: &'s CodeIndex<'a>,
    imports: &'s ImportTable<'a>,
}

impl Flows<'_, '_> {
    /// The flow of `start` with `FlowOptions::LOCATE`, from the cache or
    /// built now.
    pub fn get<'c>(
        &self,
        cache: &'c mut FlowCache,
        cfg: &mut CfgBudget<'_>,
        start: Va,
    ) -> Result<&'c Flow, CfgError> {
        cache.get(
            self.image,
            self.index,
            self.imports,
            start,
            FlowOptions::LOCATE,
            cfg,
        )
    }
}

/// Answers of a value query, in the order of its queries, and the first
/// distinct query, in sorted order, that a quota refused.
#[derive(Debug, Default)]
pub struct Values {
    pub answers: Vec<ValueAnswer>,
    pub first_refusal: Option<(ValueQuery, Exhaustion)>,
}

/// Answers of a query of definitions, in the order of its queries, and the first distinct
/// query, in sorted order, that a quota refused.
#[derive(Debug, Default)]
pub struct DefinitionAnswers {
    pub answers: Vec<DefinitionAnswer>,
    pub first_refusal: Option<(DefinitionQuery, Exhaustion)>,
}

/// The loads of a query of definitions, by function and then by address.
#[derive(Debug, Default)]
pub struct Loads(Vec<Load>);

impl Loads {
    pub fn as_slice(&self) -> &[Load] {
        &self.0
    }

    /// The load at `site` in the flow of `function`, `None` when no answer has a definition there
    /// that reads through a register. One binary search.
    pub fn at(&self, function: Va, site: Va) -> Option<&Load> {
        let key = |load: &Load| (load.function, load.site);
        let at = self.0.binary_search_by_key(&(function, site), key).ok()?;
        self.0.get(at)
    }
}

/// Claims of a query, in the order of its addresses, and the attribution
/// summary of its distinct addresses.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Claims<T> {
    pub claims: Vec<T>,
    pub attribution: Attribution,
}

/// The first address, in ascending order, that a quota stopped, and the
/// quota.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Refusal {
    pub site: Va,
    pub cause: Exhaustion,
}

/// Claims of one positive level, apart by how the evidence holds the
/// address. `flow` counts the ones that the CFG reaches, `frame_stub` the
/// ones that only the stub of an exception frame associates with the frame
/// (`Link::FrameStub`, `SiteProof::FrameStub`), a structural association
/// rather than reach.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ByLink {
    pub flow: u64,
    pub frame_stub: u64,
}

impl ByLink {
    pub fn total(&self) -> u64 {
        self.flow + self.frame_stub
    }

    fn add(&mut self, frame_stub: bool) {
        if frame_stub {
            self.frame_stub += 1;
        } else {
            self.flow += 1;
        }
    }
}

/// Owner claims of the distinct queries, by level.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct OwnerCounts {
    pub exclusive: ByLink,
    pub reached: ByLink,
    pub conflict: u64,
    pub probable: u64,
    pub not_recovered: u64,
    pub not_analyzed: u64,
    pub not_code: u64,
}

/// Site claims of the distinct queries, by level. `omitted` counts the
/// sites proven inside another instruction or table.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct SiteCounts {
    pub confirmed: ByLink,
    pub omitted: u64,
    pub unverified: u64,
    pub not_analyzed: u64,
    pub not_code: u64,
}

/// Counts of the claims of the distinct queries on both axes, and the first
/// refusal.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Attribution {
    pub owners: OwnerCounts,
    pub sites: SiteCounts,
    pub first_refusal: Option<Refusal>,
}

impl Attribution {
    fn count<S: SiteAxis>(&mut self, claim: &AddressClaim<S>) {
        let owners = &mut self.owners;
        let by_stub = |link: Link| matches!(link, Link::FrameStub { .. });
        match claim.owner {
            OwnerClaim::Exclusive { link, .. } => owners.exclusive.add(by_stub(link)),
            OwnerClaim::Reached { link, .. } => owners.reached.add(by_stub(link)),
            OwnerClaim::Conflict { .. } => owners.conflict += 1,
            OwnerClaim::Probable { .. } => owners.probable += 1,
            OwnerClaim::NotRecovered { .. } => owners.not_recovered += 1,
            OwnerClaim::NotAnalyzed { .. } => owners.not_analyzed += 1,
            OwnerClaim::NotCode(_) => owners.not_code += 1,
        }
        let sites = &mut self.sites;
        match claim.site.level() {
            SiteLevel::Confirmed { by_stub } => sites.confirmed.add(by_stub),
            SiteLevel::Omitted => sites.omitted += 1,
            SiteLevel::Unverified => sites.unverified += 1,
            SiteLevel::NotAnalyzed => sites.not_analyzed += 1,
            SiteLevel::NotCode => sites.not_code += 1,
        }
    }
}

/// How the enumeration of the sites of a command ended, before any of them
/// was attributed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Enumeration {
    /// Every site of the scanned extent was found.
    Complete { sites: u64 },
    /// A quota stopped the scan after `reached`, the last address it
    /// examined, or before its first address when `reached` is `None`, so
    /// other sites may exist after it. A command with several scans reports
    /// the one that stopped.
    Interrupted {
        sites: u64,
        reached: Option<Va>,
        cause: Exhaustion,
    },
}

/// Work summary of one command over many sites, for stderr. Exhaustion while
/// the sites are enumerated and exhaustion while they are attributed are
/// reported apart, and an interrupted enumeration never reads as a complete
/// one. The owner line is always written, the site line only when `sites`
/// is set, for a command that confirms or drops scan candidates.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct WorkSummary {
    pub enumeration: Enumeration,
    pub attribution: Attribution,
    pub sites: bool,
}

impl WorkSummary {
    /// Whether a quota left out a site, or refused any of the work that its
    /// owner and what stands there needed. Every site that is not analyzed
    /// has a refusal.
    pub fn incomplete(&self) -> bool {
        matches!(self.enumeration, Enumeration::Interrupted { .. })
            || self.attribution.first_refusal.is_some()
    }
}

fn exhaustion_name(cause: Exhaustion) -> String {
    match cause {
        Exhaustion::Cfg(resource) => format!("{resource:?}"),
        Exhaustion::BatchFlows => "BatchFlows".to_owned(),
    }
}

impl fmt::Display for WorkSummary {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let attribution = &self.attribution;
        let interrupted = matches!(self.enumeration, Enumeration::Interrupted { .. });
        if let Enumeration::Interrupted {
            sites,
            reached,
            cause,
        } = self.enumeration
        {
            let stopped = match reached {
                Some(va) => format!("after 0x{:08x}", va.0),
                None => "before its first address".to_owned(),
            };
            writeln!(
                f,
                "bpl-xref: enumeration: incomplete, the scan stopped {stopped} (budget {}), {sites} sites found and more may exist",
                exhaustion_name(cause)
            )?;
        }
        let tail = |f: &mut fmt::Formatter<'_>, not_code: u64| {
            if not_code > 0 {
                write!(f, ", {not_code} outside code")?;
            }
            if interrupted {
                f.write_str(", of the sites found")?;
            }
            Ok(())
        };
        let owners = &attribution.owners;
        // Only the stub of a frame links some owners, which is not reach.
        let stub = |count: ByLink, what: &str| {
            if count.frame_stub > 0 {
                format!(" ({} {what})", count.frame_stub)
            } else {
                String::new()
            }
        };
        write!(
            f,
            "bpl-xref: owners: {} exclusive{}, {} reached but not proven exclusive{}, \
             {} in conflict, {} probable, {} not recovered, {} not analyzed",
            owners.exclusive.total(),
            stub(owners.exclusive, "only through a frame stub"),
            owners.reached.total(),
            stub(owners.reached, "only through a frame stub"),
            owners.conflict,
            owners.probable,
            owners.not_recovered,
            owners.not_analyzed
        )?;
        if let Some(refusal) = attribution.first_refusal {
            write!(
                f,
                " (budget {}, first at site 0x{:08x})",
                exhaustion_name(refusal.cause),
                refusal.site.0
            )?;
        }
        tail(f, owners.not_code)?;
        if self.sites {
            let sites = &attribution.sites;
            write!(
                f,
                "\nbpl-xref: sites: {} confirmed{}, {} inside another instruction, {} unverified, \
                 {} not analyzed",
                sites.confirmed.total(),
                stub(sites.confirmed, "by the start of a frame stub"),
                sites.omitted,
                sites.unverified,
                sites.not_analyzed
            )?;
            tail(f, sites.not_code)?;
        }
        Ok(())
    }
}
