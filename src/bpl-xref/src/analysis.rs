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
    FlowOptions, RegionBound, search_work,
};
use crate::claim::{
    self, AddressClaim, ClaimQuery, FlowDoubt, JumpClaim, JumpSite, Link, OperandClaim, OwnerClaim,
    Reclaimable, SiteAxis, SiteLevel,
};
pub use crate::claim::{BranchSite, OperandSite};
use crate::code_index::CodeIndex;
use crate::dataflow::{ClassTables, DefinitionStats, DegradeCause};
use crate::locate::{
    Again, Exhaustion, ExportNeighbors, LEFT_OUT_WORK, Locator, LocatorTables, Place, Symbol,
};
use crate::program::{ProgramSet, Supposition};
use crate::sites::{BranchIndex, parent_exhaustion};
use crate::sorting::{sort_by_key, sort_held, sort_room};
use crate::strings::{StringCatalog, catalog, safe_budgeted};
use crate::symbols::{ExportTable, ImportTable, ImportTarget};
#[cfg(test)]
use crate::values::local::{LocalAnswer, LocalQuery, answer_locals};
use crate::values::{
    self, Buffers, DefinitionAnswer, DefinitionQuery, Load, TraceReader, Traced, VALUE_BATCH,
    ValueAnswer, ValueQuery, ValueSession, ValueStats,
};
use crate::xref::ReferenceIndex;
use crate::{Budget, ClassIndex, Error, FileTables, PeView, Va};

#[cfg(test)]
thread_local! {
    /// Turns the second examination off, for the test that compares runs with
    /// and without it.
    static NO_SECOND_EXAMINATION: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// The claims that have no owner, which the second examination may give one
/// or find a quota hiding one. It reads what the query of the claims already
/// paid to list, so it charges nothing.
pub(crate) fn unowned_claims<T: Reclaimable>(claims: &Claims<T>) -> usize {
    claims
        .claims
        .iter()
        .filter(|claim| is_unowned(*claim))
        .count()
}

fn is_unowned<T: Reclaimable>(claim: &T) -> bool {
    matches!(claim.owner(), OwnerClaim::NotRecovered { .. })
}

/// For claims whose use charges nothing more.
fn keep_all<K, T>(_: &mut Budget, _: &[(K, u32)], _: T) -> Result<(), Exhaustion> {
    Ok(())
}

/// The quota that a refusal of the parent stands for.
fn parent_cause(error: &Error) -> Exhaustion {
    parent_exhaustion(error).unwrap_or(Exhaustion::Cfg(CfgResource::ParentWork))
}

/// Gives the claims at `positions`, those of one address, the quota that kept
/// its second examination from being made, and counts the address so.
fn cut_address<K: ClaimQuery, T: Reclaimable>(
    claims: &mut Claims<T>,
    positions: &[(K, u32)],
    cause: Exhaustion,
) {
    let Some(&(key, _)) = positions.first() else {
        return;
    };
    let uncovered = positions
        .iter()
        .any(|&(_, at)| claims.claims[at as usize].uncovered());
    for &(_, at) in positions {
        claims.claims[at as usize] = claims.claims[at as usize].cut(cause);
    }
    let attribution = &mut claims.attribution;
    attribution.owners.not_recovered -= 1;
    attribution.owners.not_analyzed += 1;
    if uncovered {
        attribution.sites.unverified -= 1;
        attribution.sites.not_analyzed += 1;
    }
    attribution.first_refusal.get_or_insert(Refusal {
        site: key.va(),
        cause,
    });
}

/// [`cut_address`] for every address without an owner, for a command that
/// cannot even tell which of them have starts left out. It allocates nothing.
fn cut_unowned<K: ClaimQuery, T: Reclaimable>(
    keys: &[K],
    claims: &mut Claims<T>,
    cause: Exhaustion,
) {
    let mut first: Option<Va> = None;
    for (key, claim) in keys.iter().zip(&mut claims.claims) {
        if is_unowned(claim) {
            first = Some(first.map_or(key.va(), |first| first.min(key.va())));
            *claim = claim.cut(cause);
        }
    }
    let attribution = &mut claims.attribution;
    attribution.owners.not_analyzed += attribution.owners.not_recovered;
    attribution.owners.not_recovered = 0;
    attribution.sites.unverified -= claims.uncovered;
    attribution.sites.not_analyzed += claims.uncovered;
    if let Some(site) = first {
        attribution
            .first_refusal
            .get_or_insert(Refusal { site, cause });
    }
}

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

    /// Makes the queries from here on suppose `accepted`. What the session keeps of the values and of
    /// the callers may rest on what it accepted before, so it goes away when that changes any flow.
    pub(crate) fn suppose(&mut self, accepted: ProgramSet) {
        let frame = Supposition::ConstructorFrame;
        if accepted.contains(frame) != self.values.accepted.contains(frame) {
            let tables = std::mem::take(&mut self.values.effects.tables);
            self.values = ValueSession::new();
            self.values.effects.tables = tables;
            self.callers = CallerSession::default();
        }
        self.values.accepted = accepted;
    }

    /// Tells the lists of the functions asked from here on whether one writes in one of `tables`
    /// ([`crate::values::Trace::whole`]), which are in order and apart from each other.
    pub(crate) fn watch_tables(&mut self, tables: ClassTables) {
        self.values.effects.tables = tables;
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
        self.with_profile(FlowOptions::LOCATE, query)
    }

    /// [`Analysis::with_locator`] over the flows of `profile`. Only the second
    /// pass of `case` asks for another one.
    fn with_profile<R>(
        &mut self,
        profile: FlowOptions,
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
        )?
        .with_profile(profile);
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

    /// Whether every start before `va` in its section is farther than a flow
    /// goes, so that none was examined and one could hold the address.
    pub(crate) fn past_every_span(&mut self, va: Va) -> Result<bool, Error> {
        self.prepare_locator()?;
        self.funds.budget().work(LEFT_OUT_WORK)?;
        Ok(self.locator()?.past_every_span(va))
    }

    /// Whether the first examination of `va`, which no start holds, left out
    /// one that only a call or a jump gives.
    pub(crate) fn leaves_a_called_start(&mut self, va: Va) -> Result<bool, Error> {
        self.prepare_locator()?;
        self.funds.budget().work(LEFT_OUT_WORK)?;
        Ok(self.locator()?.leaves_a_called_start(va))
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

    /// The same as a text, for a target that has a name. An import by ordinal
    /// has none.
    pub(crate) fn call_target_text(&mut self, target: Va) -> Result<Option<String>, Error> {
        self.prepare_locator()?;
        let locator = Locator::from_tables(
            self.image,
            self.imports.as_ref().unwrap(),
            self.classes.as_ref().unwrap(),
            self.code_index.as_ref().unwrap(),
            self.tables.as_ref().unwrap(),
        )?;
        target_text(&locator, target, self.funds.budget(), |_| None)
    }

    /// [`Analysis::call_target_text`] charged to `budget`, the trial or the
    /// paid budget of a piece of writing, with the text that `ordinal` gives to
    /// an import without a name.
    pub(crate) fn call_target_text_on(
        &mut self,
        target: Va,
        budget: &mut Budget,
        ordinal: impl FnOnce(u16) -> Option<String>,
    ) -> Result<Option<String>, Error> {
        self.prepare_locator()?;
        let locator = Locator::from_tables(
            self.image,
            self.imports.as_ref().unwrap(),
            self.classes.as_ref().unwrap(),
            self.code_index.as_ref().unwrap(),
            self.tables.as_ref().unwrap(),
        )?;
        target_text(&locator, target, budget, ordinal)
    }

    /// Claims of `vas`, sites where an instruction must start and whose
    /// branch target, if any, is unknown, on both axes, in the same order,
    /// under the batch policy of the session. Without a target, the start
    /// of an exception stub is never confirmed (`StubCheck::TargetUnchecked`),
    /// so a branch scan asks [`Analysis::branch_claims`] instead.
    ///
    /// Every address is examined once, and then the ones that no candidate
    /// holds are examined again with the starts left out
    /// ([`crate::locate`]).
    pub fn claims(&mut self, vas: &[Va]) -> Result<Claims<AddressClaim>, AnalysisError> {
        let mut claims = self.first_claims(vas)?;
        self.reclaim(vas, &mut claims, |claim| claim, None, keep_all)?;
        Ok(claims)
    }

    /// [`Analysis::claims`] without the second examination, for a command
    /// that makes it with [`Analysis::reclaim`] after the rest of its work.
    pub(crate) fn first_claims(
        &mut self,
        vas: &[Va],
    ) -> Result<Claims<AddressClaim>, AnalysisError> {
        self.run(vas, |claim| claim)
    }

    /// Claims of jumps through tables over the extended flows, which both
    /// examinations read, in the same order and with every examined start that
    /// reaches each jump.
    pub fn jump_claims(
        &mut self,
        sites: &[JumpSite],
    ) -> Result<Claims<AddressClaim<JumpClaim>>, AnalysisError> {
        let profile = FlowOptions::EXTENDED;
        let mut claims = self.run_with(sites, profile, |claim| claim)?;
        self.reclaim_with(sites, profile, &mut claims, |claim| claim, None, keep_all)?;
        Ok(claims)
    }

    /// Owner claims of `vas`, in the same order, under the batch policy of
    /// the session. Each claim is the owner axis of [`Analysis::claims`],
    /// kept alone so that a query of many addresses pays for less memory.
    pub fn owner_claims(&mut self, vas: &[Va]) -> Result<Claims<OwnerClaim>, AnalysisError> {
        let mut claims = self.run(vas, |claim| claim.owner)?;
        self.reclaim(vas, &mut claims, |claim| claim.owner, None, keep_all)?;
        Ok(claims)
    }

    /// Claims of sites found by a branch scan, in the same order. A site
    /// that only the start of an exception stub confirms has the branch
    /// decoded there checked against the target that the scan read.
    pub fn branch_claims(
        &mut self,
        sites: &[BranchSite],
    ) -> Result<Claims<AddressClaim>, AnalysisError> {
        let mut claims = self.first_branch_claims(sites)?;
        self.reclaim(sites, &mut claims, |claim| claim, None, keep_all)?;
        Ok(claims)
    }

    /// [`Analysis::branch_claims`] without the second examination.
    pub(crate) fn first_branch_claims(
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
        let mut claims = self.first_operand_claims(sites)?;
        self.reclaim(sites, &mut claims, |claim| claim, None, keep_all)?;
        Ok(claims)
    }

    /// [`Analysis::operand_claims`] without the second examination.
    pub(crate) fn first_operand_claims(
        &mut self,
        sites: &[OperandSite],
    ) -> Result<Claims<AddressClaim<OperandClaim>>, AnalysisError> {
        self.run(sites, |claim| claim)
    }

    /// Makes the second examination for the addresses of `keys` that no
    /// candidate of the first one holds, in batches of [`CLAIM_BATCH`] in
    /// ascending order. A command calls it after it has paid for everything
    /// that the claims of the first examination still have to charge, so that
    /// the second one takes nothing from that. `claims` are those of `keys`
    /// and `project` turns a claim into one of them. `keep` is asked, with
    /// each address and its positions in `keys`, whether the claim that the
    /// second examination gives may take the place of theirs, and pays for
    /// what the new one charges.
    ///
    /// Only an address with starts left out can gain an owner. When a quota
    /// keeps the examination of such an address from being made whole, its
    /// claim says so and no longer that nothing covers it
    /// ([`Reclaimable::cut`]). There is no examination after a quota stopped
    /// the batches of the first one, nor when the caller gives `halted`, the
    /// quota that left no room for one. A parent that cannot even pay the
    /// search for the starts left out, or hold the list of the addresses,
    /// gives that quota to every address without an owner. An address that
    /// the examination adds no owner to keeps its claim. Gives the positions
    /// of `claims` that took an owner, in ascending order of their keys.
    pub(crate) fn reclaim<K: ClaimQuery + Ord, T: Reclaimable>(
        &mut self,
        keys: &[K],
        claims: &mut Claims<T>,
        project: impl Fn(AddressClaim<K::Site>) -> T,
        halted: Option<Exhaustion>,
        keep: impl FnMut(&mut Budget, &[(K, u32)], T) -> Result<(), Exhaustion>,
    ) -> Result<Vec<u32>, AnalysisError> {
        self.reclaim_with(keys, FlowOptions::LOCATE, claims, project, halted, keep)
    }

    /// [`Analysis::reclaim`] over the flows of `profile`, the one of the first
    /// examination.
    fn reclaim_with<K: ClaimQuery + Ord, T: Reclaimable>(
        &mut self,
        keys: &[K],
        profile: FlowOptions,
        claims: &mut Claims<T>,
        project: impl Fn(AddressClaim<K::Site>) -> T,
        halted: Option<Exhaustion>,
        mut keep: impl FnMut(&mut Budget, &[(K, u32)], T) -> Result<(), Exhaustion>,
    ) -> Result<Vec<u32>, AnalysisError> {
        let mut changed: Vec<u32> = Vec::new();
        #[cfg(test)]
        if NO_SECOND_EXAMINATION.get() {
            return Ok(changed);
        }
        let count = unowned_claims(claims);
        if count == 0 {
            return Ok(changed);
        }
        let halted = claims
            .attribution
            .first_refusal
            .map(|refusal| refusal.cause)
            .or(halted);
        // What the list of the addresses needs, and each address without an
        // owner searched for starts left out, once to count those with any and
        // once to list them.
        let budget = self.funds.budget();
        let passes = (claims.claims.len() as u64).saturating_mul(LINEAR_PASSES);
        let search = (count as u64).saturating_mul(2 * LEFT_OUT_WORK);
        if let Err(error) = budget.work(passes).and_then(|()| budget.work(search)) {
            cut_unowned(keys, claims, halted.unwrap_or(parent_cause(&error)));
            return Ok(changed);
        }
        let flagged = |locator: &Locator<'_>, key: &K, claim: &T| {
            is_unowned(claim) && locator.has_left_out(key.va())
        };
        // Without any address with a start left out there is nothing to list.
        let locator = self.locator()?;
        let asked = keys
            .iter()
            .zip(&claims.claims)
            .filter(|(key, claim)| flagged(&locator, key, claim))
            .count();
        if asked == 0 {
            return Ok(changed);
        }
        let budget = self.funds.budget();
        let mut waiting: Vec<(K, u32)> = Vec::new();
        let mut sites: Vec<K> = Vec::new();
        let mut answers: Vec<Again<K::Site>> = Vec::new();
        let paid = budget
            .sort(asked)
            // One pass to drop the repeated addresses and one to walk them.
            .and_then(|()| budget.work(2 * asked as u64))
            .and_then(|()| budget.allocate(&mut waiting, asked))
            .and_then(|()| budget.reserve(sort_room::<(K, u32)>(asked)))
            .and_then(|()| budget.allocate(&mut sites, asked))
            .and_then(|()| budget.allocate(&mut answers, asked.min(CLAIM_BATCH)))
            .and_then(|()| budget.allocate(&mut changed, asked));
        if let Err(error) = paid {
            cut_unowned(keys, claims, halted.unwrap_or(parent_cause(&error)));
            return Ok(Vec::new());
        }
        let locator = self.locator()?;
        for (at, (&key, claim)) in keys.iter().zip(&claims.claims).enumerate() {
            if flagged(&locator, &key, claim) {
                let at = u32::try_from(at).map_err(|_| Error::Limit("addresses"))?;
                waiting.push((key, at));
            }
        }
        sort_held(&mut waiting);
        sites.extend(waiting.iter().map(|&(key, _)| key));
        sites.dedup();
        // The positions in `keys` of each address of `sites`, in that order.
        let mut waiting = waiting.chunk_by(|(one, _), (next, _)| one == next);
        let mut halted = halted;
        for batch in sites.chunks(CLAIM_BATCH) {
            if halted.is_some() {
                break;
            }
            answers.clear();
            let asked = self.with_profile(profile, |locator, cache, cfg| {
                locator.claims_again(cache, cfg, batch, &mut answers)
            });
            match asked {
                Ok(Ok(())) => {}
                Ok(Err(CfgError::Exhausted(resource))) => {
                    halted = Some(Exhaustion::Cfg(resource));
                    break;
                }
                Ok(Err(error)) => return Err(AnalysisError::Flow(error)),
                Err(error @ Error::Limit(_)) => {
                    halted = Some(parent_cause(&error));
                    break;
                }
                Err(error) => return Err(error.into()),
            }
            for (&answer, positions) in answers.iter().zip(waiting.by_ref()) {
                match answer {
                    Again::Nothing {
                        extendable: false,
                        limit: None,
                        cut: None,
                    } => {}
                    Again::Nothing {
                        extendable,
                        limit,
                        cut,
                    } => {
                        for &(_, at) in positions {
                            let claim = &mut claims.claims[at as usize];
                            *claim = claim.read(extendable, limit, cut);
                        }
                    }
                    Again::Cut(cause) => cut_address(claims, positions, cause),
                    Again::Owner(claim) => {
                        let new = project(claim);
                        if let Err(cause) = keep(self.funds.budget(), positions, new) {
                            cut_address(claims, positions, cause);
                            continue;
                        }
                        claims.attribution.claim_unowned(&claim);
                        for &(_, at) in positions {
                            claims.claims[at as usize] = new;
                            changed.push(at);
                        }
                    }
                }
            }
        }
        if let Some(cause) = halted {
            for positions in waiting {
                cut_address(claims, positions, cause);
            }
        }
        Ok(changed)
    }

    fn run<K: ClaimQuery + Ord, T: Copy>(
        &mut self,
        keys: &[K],
        project: impl Fn(AddressClaim<K::Site>) -> T,
    ) -> Result<Claims<T>, AnalysisError> {
        self.run_with(keys, FlowOptions::LOCATE, project)
    }

    fn run_with<K: ClaimQuery + Ord, T: Copy>(
        &mut self,
        keys: &[K],
        profile: FlowOptions,
        project: impl Fn(AddressClaim<K::Site>) -> T,
    ) -> Result<Claims<T>, AnalysisError> {
        let address = K::va;
        // Nothing to place, so nothing is built.
        if keys.is_empty() {
            return Ok(Claims {
                claims: Vec::new(),
                attribution: Attribution::default(),
                uncovered: 0,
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
        sort_by_key(&mut order, budget, |&at| keys[at as usize])?;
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
        let mut uncovered = 0;
        let mut stop: Option<Refusal> = None;
        for batch in sites.chunks(CLAIM_BATCH) {
            // The answers of an asked batch, or whether the parent paid for
            // placing a batch that is not asked and the quota of its claims.
            let mut refused = stop.map(|refusal| refusal.cause);
            answers.clear();
            if refused.is_none() {
                let asked = self.with_profile(profile, |locator, cache, cfg| {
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
                uncovered += u64::from(claim.uncovered());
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
            uncovered,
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
        sort_by_key(&mut order, budget, |&at| queries[at as usize])?;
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
        sort_by_key(&mut sites, budget, |&item| item)?;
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
    #[cfg(test)]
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
        sort_by_key(&mut sites, budget, |&item| item)?;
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
        sort_by_key(&mut sites, budget, |&item| item)?;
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
        let past = reader.past();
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
                    past,
                    &mut buffers,
                )
                .map_err(AnalysisError::Flow)?,
            };
            if let Err(values::Refusal::Incomplete(exhaustion)) = refusal
                && exhaustion.spent()
            {
                stop = refusal.err();
            }
            let list = refusal.and_then(|()| match buffers.trace.whole().calls_known {
                true => Err(values::Refusal::Degraded(DegradeCause::CalledByRegister)),
                false => Ok(&buffers.trace),
            });
            let traced = Traced {
                function: queries[0].function,
                queries,
                list,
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
        sort_by_key(&mut distinct, budget, |&item| item)?;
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
        // No claim here is without an owner, since none was asked.
        Ok(Claims {
            claims,
            attribution,
            uncovered: 0,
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
    pub(crate) imports: &'s ImportTable<'a>,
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

    /// The extended flow of `start`, the one of [`Analysis::jump_claims`], and
    /// what its regions proved.
    pub fn get_extended<'c>(
        &self,
        cache: &'c mut FlowCache,
        cfg: &mut CfgBudget<'_>,
        start: Va,
    ) -> Result<(&'c Flow, &'c [RegionBound]), CfgError> {
        cache.get_extended(
            self.image,
            self.index,
            self.imports,
            start,
            FlowOptions::EXTENDED,
            cfg,
            &mut |_, _| {},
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
    /// The distinct addresses without an owner whose site says only that
    /// nothing covers it, as the first examination left them.
    pub(crate) uncovered: u64,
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
    /// Counts `claim` in place of the claim without an owner that its address
    /// had, whose site was not verified.
    fn claim_unowned<S: SiteAxis>(&mut self, claim: &AddressClaim<S>) {
        self.owners.not_recovered -= 1;
        self.sites.unverified -= 1;
        self.count(claim);
    }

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

/// The text of the name of a call or jump target, paid for as it is read and as
/// it is shown.
fn target_text(
    locator: &Locator<'_>,
    target: Va,
    budget: &mut Budget,
    ordinal: impl FnOnce(u16) -> Option<String>,
) -> Result<Option<String>, Error> {
    let name = match locator.call_target_name(target, budget)? {
        Some(Symbol::Export(export)) => export.name,
        Some(Symbol::ImportThunk { target, .. }) => match target {
            ImportTarget::Name { name, .. } => name,
            ImportTarget::Ordinal(number) => return Ok(ordinal(number)),
        },
        _ => return Ok(None),
    };
    safe_budgeted(name, budget).map(Some)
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

#[cfg(test)]
#[allow(clippy::duplicate_mod)]
#[path = "../tests/support/locate_images.rs"]
mod locate_images;
#[cfg(test)]
#[path = "../tests/support/ways_text.rs"]
mod ways_text;

#[cfg(test)]
mod tests {
    use super::locate_images::{DATA_RVA, Pe, TEXT_RVA, put32};
    use super::ways_text::without_ways;
    use super::*;
    use crate::Limits;
    use crate::cfg::sort_work;
    use crate::claim::HolderQuery;
    use crate::locate::{PLACE_WORK, PLAN_WORK};

    const FUNCTIONS: u32 = 8;

    /// Functions that the first examination of their sites answers, and as
    /// many that follow constants and only their callers tell about, with the
    /// sites of all of them.
    fn image() -> (Vec<u8>, Vec<Va>) {
        let mut pe = Pe::new();
        // push ebp; mov ebp, esp; pop ebp; ret
        let function = [0x55, 0x8b, 0xec, 0x5d, 0xc3];
        let base = 0x40_0000;
        let mut sites = Vec::new();
        for number in 0..FUNCTIONS {
            let at = TEXT_RVA + 16 * number;
            pe.code(at, &function);
            pe.export(&format!("@Unit@Run{number}$qqrv"), at);
            sites.push(Va(base + u64::from(at) + 3));
        }
        for number in 0..FUNCTIONS {
            let at = TEXT_RVA + 0x400 + 32 * number;
            pe.code(at - 4, b"\x03ABC").code(at, &function);
            let call = TEXT_RVA + 0x800 + 8 * number;
            let rel = at.wrapping_sub(call + 5);
            pe.code(call, &[0xe8])
                .code(call + 1, &rel.to_le_bytes())
                .code(call + 5, &[0xc3]);
            sites.push(Va(base + u64::from(at) + 3));
        }
        (pe.build(), sites)
    }

    /// The claims of `sites` in a session of `work`, after the first
    /// examination alone or after both.
    fn claimed(data: &[u8], sites: &[Va], work: u64, both: bool) -> Vec<AddressClaim> {
        let mut budget = Budget::default();
        let view = PeView::parse(data, &mut budget).unwrap();
        let limits = CfgLimits {
            session_work: work,
            ..CfgLimits::default()
        };
        let mut analysis = Analysis::with_session_limits(&view, &mut budget, limits);
        let claims = if both {
            analysis.claims(sites)
        } else {
            analysis.first_claims(sites)
        };
        claims.unwrap().claims
    }

    /// The second examination denies no instruction.
    #[test]
    fn the_second_examination_keeps_a_site_it_would_drop() {
        let mut pe = Pe::new();
        let function = [0x55, 0x8b, 0xec, 0x5d, 0xc3];
        pe.code(TEXT_RVA, &function);
        pe.export("@Unit@Run$qqrv", TEXT_RVA);
        let at = TEXT_RVA + 0x20;
        pe.code(at - 4, b"\x03ABC").code(at, &function);
        let call = TEXT_RVA + 0x40;
        let rel = at.wrapping_sub(call + 5);
        pe.code(call, &[0xe8])
            .code(call + 1, &rel.to_le_bytes())
            .code(call + 5, &[0xc3]);
        let data = pe.build();
        // The second byte of `mov ebp, esp`.
        let site = Va(0x40_0000 + u64::from(at) + 2);
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        let claims = analysis.claims(&[site]).unwrap();
        assert!(
            matches!(claims.claims[0].owner, OwnerClaim::NotRecovered { .. }),
            "{:?}",
            claims.claims[0]
        );
        assert_eq!(claims.attribution.sites.omitted, 0);
    }

    /// The holders of an address deny what the claim of its instruction does,
    /// also where that does not allow to omit it.
    #[test]
    fn the_holders_of_an_address_deny_what_its_claim_denies() {
        let (data, sites) = image();
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        let first = sites.iter().map(|site| site.0).min().unwrap() - 3;
        let all: Vec<Va> = (first..first + 0x400).map(Va).collect();
        let holders: Vec<HolderQuery> = all.iter().map(|&va| HolderQuery(va)).collect();
        let claims = analysis.run(&all, |claim| claim.site).unwrap().claims;
        let holders = analysis.run(&holders, |claim| claim.site).unwrap().claims;
        let mut denied = [0; 2];
        for ((va, claim), holders) in all.iter().zip(&claims).zip(&holders) {
            assert_eq!(holders.denies(), claim.denies(), "{va:?} {claim:?}");
            denied[usize::from(holders.omitted)] += usize::from(claim.denies());
        }
        assert!(denied.iter().all(|&count| count > 0), "{denied:?}");
    }

    /// The holders of an address are uncovered and unread where the claim of
    /// its instruction is.
    #[test]
    fn the_holders_of_an_address_are_uncovered_where_its_claim_is() {
        let (data, sites) = image();
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        let first = sites.iter().map(|site| site.0).min().unwrap() - 3;
        let all: Vec<Va> = (first..first + 0x400).map(Va).collect();
        let keys: Vec<crate::claim::HolderQuery> = all
            .iter()
            .map(|&va| crate::claim::HolderQuery(va))
            .collect();
        let claims = analysis.run(&all, |claim| claim.site).unwrap().claims;
        let holders = analysis.run(&keys, |claim| claim.site).unwrap().claims;
        let mut uncovered = [0; 2];
        for ((va, claim), holders) in all.iter().zip(&claims).zip(&holders) {
            assert_eq!(holders.uncovered(), claim.uncovered(), "{va:?} {claim:?}");
            assert_eq!(holders.unread(), claim.unread(), "{va:?} {claim:?}");
            uncovered[usize::from(claim.uncovered())] += 1;
        }
        assert!(uncovered.iter().all(|&count| count > 0), "{uncovered:?}");
        // An address that a quota refused before any reading.
        let cause = Exhaustion::BatchFlows;
        let claim = AddressClaim::<crate::claim::SiteClaim>::not_analyzed(cause).site;
        let holders = AddressClaim::<crate::claim::Holders>::not_analyzed(cause).site;
        assert_eq!(holders.unread(), claim.unread());
    }

    /// The claims that the second examination replaces are counted once.
    #[test]
    fn the_attribution_counts_the_replaced_claims() {
        let (data, sites) = image();
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        let claims = analysis.claims(&sites).unwrap();
        let owners = &claims.attribution.owners;
        assert_eq!(owners.not_recovered, 0);
        assert_eq!(
            owners.exclusive.total() + owners.reached.total(),
            sites.len() as u64
        );
        assert_eq!(claims.attribution.sites.unverified, 0);
    }

    /// The second examination that comes after every batch answers as the one
    /// that the locator makes within a batch.
    #[test]
    fn the_session_answers_as_the_locator_does_by_hand() {
        let (data, sites) = image();
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        let by_hand = analysis
            .with_locator(|locator, cache, cfg| locator.claims_many(cache, cfg, &sites))
            .unwrap()
            .unwrap();
        assert_eq!(claimed(&data, &sites, u64::MAX, true), by_hand);
    }

    /// The search for starts left out is paid, also when no address has one,
    /// and claims that all have an owner cost nothing.
    #[test]
    fn the_search_for_starts_left_out_is_paid() {
        let mut pe = Pe::new();
        pe.code(TEXT_RVA, &[0x90; 0x80]);
        let data = pe.build();
        let sites: Vec<Va> = (0..100)
            .map(|at| Va(0x40_0000 + u64::from(TEXT_RVA) + at))
            .collect();
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        let mut claims = analysis.first_claims(&sites).unwrap();
        let price =
            |analysis: &mut Analysis<'_, '_>, before: u64| analysis.budget().used().work - before;

        let before = analysis.budget().used().work;
        let memory = analysis.budget().used().memory_bytes;
        let changed = analysis
            .reclaim(&sites, &mut claims, |claim| claim, None, keep_all)
            .unwrap();
        assert!(changed.is_empty());
        assert!(price(&mut analysis, before) >= 100 * (LINEAR_PASSES + 2 * LEFT_OUT_WORK));
        // Without an address to ask there is no list to hold.
        assert_eq!(analysis.budget().used().memory_bytes, memory);

        let mut owned = claims.clone();
        for claim in &mut owned.claims {
            claim.owner = OwnerClaim::NotCode(Place::Headers);
        }
        let before = analysis.budget().used().work;
        let none = analysis.reclaim(&sites, &mut owned, |claim| claim, None, keep_all);
        assert!(none.unwrap().is_empty());
        assert_eq!(price(&mut analysis, before), 0);

        // Two placements, the sort and the plan of one address, and then the
        // search for the starts left out of it.
        let before = analysis.budget().used().work;
        analysis
            .with_locator(|locator, cache, cfg| locator.claims_many(cache, cfg, &sites[..1]))
            .unwrap()
            .unwrap();
        assert_eq!(
            price(&mut analysis, before),
            2 * PLACE_WORK + sort_work(1) + PLAN_WORK + LEFT_OUT_WORK
        );
    }

    /// A caller that stopped before the second examination gets none, and every
    /// address that waited for it names the quota that stopped the caller.
    #[test]
    fn a_caller_that_stopped_gets_no_second_examination() {
        let (data, sites) = image();
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        let mut claims = analysis.first_claims(&sites).unwrap();
        let cause = Exhaustion::Cfg(CfgResource::FlowWork);
        let changed = analysis
            .reclaim(&sites, &mut claims, |claim| claim, Some(cause), keep_all)
            .unwrap();
        assert!(changed.is_empty());
        let unowned = &claims.claims[sites.len() - FUNCTIONS as usize..];
        for claim in unowned {
            assert!(
                matches!(claim.owner, OwnerClaim::NotAnalyzed { cause: given, .. } if given == cause),
                "{claim:?}"
            );
        }
    }

    /// A parent that cannot pay the search for the starts left out leaves no
    /// address without an owner saying that nothing covers it.
    #[test]
    fn a_search_that_the_parent_cannot_pay_hides_no_owner_behind_a_denial() {
        let (data, sites) = image();
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        let mut claims = analysis.first_claims(&sites).unwrap();
        let first = claims.claims.clone();
        let waiting = FUNCTIONS as usize;
        assert_eq!(unowned_claims(&claims), waiting);
        // The first examination leaves the parent with nothing.
        let used = analysis.budget().used().work;
        analysis
            .budget()
            .work(Limits::default().work - used)
            .unwrap();
        let changed = analysis
            .reclaim(&sites, &mut claims, |claim| claim, None, keep_all)
            .unwrap();
        assert!(changed.is_empty());
        let cause = Exhaustion::Cfg(CfgResource::ParentWork);
        let (owned, unowned) = claims.claims.split_at(sites.len() - waiting);
        assert_eq!(owned, &first[..owned.len()]);
        for claim in unowned {
            assert!(
                matches!(claim.owner, OwnerClaim::NotAnalyzed { cause: given, .. } if given == cause),
                "{claim:?}"
            );
            assert_eq!(claim.refusal, Some(cause));
        }
        let attribution = claims.attribution;
        assert_eq!(attribution.owners.not_recovered, 0);
        assert_eq!(attribution.owners.not_analyzed, waiting as u64);
        assert_eq!(
            attribution.first_refusal,
            Some(Refusal {
                site: sites[owned.len()],
                cause
            })
        );
    }

    /// Whatever the session holds, the second examination only adds owners to
    /// the addresses that the first one left without any, and says so of the
    /// ones that it could not examine, so none keeps a denial.
    #[test]
    fn a_quota_that_ends_in_the_second_examination_takes_nothing_from_the_first() {
        let (data, sites) = image();
        let unowned = |claim: &AddressClaim| matches!(claim.owner, OwnerClaim::NotRecovered { .. });
        let full = claimed(&data, &sites, u64::MAX, true);
        let first = claimed(&data, &sites, u64::MAX, false);
        let waiting = first.iter().filter(|claim| unowned(claim)).count();
        assert_eq!(waiting, FUNCTIONS as usize);
        assert!(!full.iter().any(unowned));

        let (mut none, mut some) = (false, false);
        for step in 0..4000 {
            let first = claimed(&data, &sites, step * 8, false);
            let both = claimed(&data, &sites, step * 8, true);
            let mut added = 0;
            for (before, after) in first.iter().zip(&both) {
                assert!(!unowned(after), "{step}: {after:?}");
                if before != after {
                    let site = if before.site.uncovered() {
                        after.site.unread().is_some()
                    } else {
                        after.site == before.site
                    };
                    let cut = matches!(after.owner, OwnerClaim::NotAnalyzed { .. }) && site;
                    assert!(
                        unowned(before)
                            && (cut
                                || after.adds_an_owner()
                                    && after.site.level() != SiteLevel::Omitted),
                        "{step}: {before:?} {after:?}"
                    );
                    added += usize::from(!cut);
                }
            }
            // Every address has its first answer and some none of the second.
            let asked = first.iter().filter(|claim| unowned(claim)).count() == waiting;
            none |= asked && added == 0;
            some |= added > 0 && added < waiting;
            if both == full {
                break;
            }
        }
        assert!(none && some, "{none} {some}");
    }

    /// Three functions that only a call to their prologue gives, two exported
    /// ones, and in each a literal used, a call, and a switch.
    fn switches() -> (Vec<u8>, Vec<u32>, Vec<u32>) {
        const LITERAL: u32 = DATA_RVA + 0x10;
        const TARGET: u32 = 0x1000;
        let bounded = vec![0x1100, 0x1200];
        let hidden = vec![0x1404, 0x1504, 0x1604];
        let va = |rva: u32| (0x40_0000 + rva).to_le_bytes();
        let mut pe = Pe::new();
        let at = (LITERAL - DATA_RVA) as usize;
        pe.data[at - 8..at - 4].fill(0xff);
        put32(&mut pe.data, at - 4, 6);
        pe.data[at..at + 6].copy_from_slice(b"needle");
        pe.code(TARGET, &[0xc3]);
        pe.export("@Unit@Target$qqrv", TARGET);
        for &start in bounded.iter().chain(&hidden) {
            // push ebp; mov ebp, esp; push LITERAL; call TARGET; cmp eax, 1;
            // ja; jmp [eax*4+table]; pop ebp; ret; pop ebp; ret
            let mut code = vec![0x55, 0x8b, 0xec, 0x68, 0, 0, 0, 0, 0xe8];
            code.extend_from_slice(&TARGET.wrapping_sub(start + 13).to_le_bytes());
            code.extend_from_slice(&[0x83, 0xf8, 0x01, 0x77, 0x09, 0xff, 0x24, 0x85]);
            code.extend_from_slice(&va(start + 29));
            code.extend_from_slice(&[0x5d, 0xc3, 0x5d, 0xc3]);
            pe.code(start, &code);
            pe.pointer(start + 4, LITERAL);
            pe.relocations.push(start + 21);
            pe.pointer(start + 29, start + 25)
                .pointer(start + 33, start + 27);
        }
        for (number, &start) in bounded.iter().enumerate() {
            pe.export(&format!("@Unit@Run{number}$qqrv"), start);
        }
        let caller = 0x1800;
        pe.code(caller, &[0x55, 0x8b, 0xec]);
        for (number, &start) in hidden.iter().enumerate() {
            pe.code(start - 4, b"\x03ABC");
            let at = caller + 3 + 5 * number as u32;
            pe.code(at, &[0xe8])
                .code(at + 1, &start.wrapping_sub(at + 5).to_le_bytes());
        }
        pe.code(caller + 18, &[0x5d, 0xc3]);
        pe.export("@Unit@Caller$qqrv", caller);
        (pe.build(), bounded, hidden)
    }

    /// The sites that the second examination answers are found among the
    /// others in whatever order they are asked, and as many times as they are.
    #[test]
    fn the_second_examination_answers_each_site_wherever_it_is_asked() {
        let (data, bounded, hidden) = switches();
        let ask = |sites: &[Va]| -> Vec<crate::case::CaseOutcome> {
            let mut budget = Budget::default();
            let view = PeView::parse(&data, &mut budget).unwrap();
            let mut analysis = Analysis::new(&view, &mut budget);
            let report = crate::case::case_maps(&mut analysis, sites).unwrap();
            report.outcomes().cloned().collect()
        };
        let jumps: Vec<Va> = bounded
            .iter()
            .chain(&hidden)
            .map(|&at| Va(u64::from(0x40_0000 + at + 18)))
            .collect();
        let alone: Vec<_> = jumps.iter().map(|&jump| ask(&[jump]).remove(0)).collect();
        // Each one three times, in no order.
        let mixed: Vec<usize> = (0..3 * jumps.len())
            .map(|at| at * 7 % (3 * jumps.len()) % jumps.len())
            .collect();
        let sites: Vec<Va> = mixed.iter().map(|&at| jumps[at]).collect();
        let expected: Vec<_> = mixed.iter().map(|&at| alone[at].clone()).collect();
        assert_eq!(ask(&sites), expected);
    }

    #[test]
    fn no_answer_that_a_quota_keeps_from_the_second_examination_denies_cover() {
        let (data, _, hidden) = switches();
        let jumps: Vec<u64> = hidden
            .iter()
            .map(|&at| u64::from(0x40_0000 + at + 18))
            .collect();
        let free = (u64::MAX >> 2, u64::MAX >> 2);
        let whole = command("case", &data, &hidden, free);
        assert!(
            !whole.out.contains("ended before the flow"),
            "{}",
            whole.out
        );
        // The cuts that leave a map with the quota in it, in an answer that
        // ends and in one that fails after a part of it.
        let mut kept = [0; 2];
        for step in 0..=512 {
            let cut = (whole.used.0 * step / 512, free.1);
            let run = command("case", &data, &hidden, cut);
            for part in parts(&run.out, 0) {
                if !jumps
                    .iter()
                    .any(|jump| part.contains(&format!("{jump:08x}")))
                    || part.contains("only a call or a jump says")
                {
                    continue;
                }
                assert!(!part.contains("no owner was found"), "{cut:?}: {part}");
                if part.contains("evidence: unanchored") {
                    assert!(
                        part.contains(
                            "since the budget ParentWork ended before the flow of a function \
                             could answer (nearest start 0x"
                        ),
                        "{cut:?}: {part}"
                    );
                    kept[usize::from(run.failed)] += 1;
                }
            }
        }
        assert!(kept[0] > 0 && kept[1] > 0, "{kept:?}");
    }

    #[test]
    fn a_quota_that_cuts_a_second_examination_counts_both_axes_and_says_so() {
        let (data, bounded, hidden) = switches();
        let sites: Vec<u32> = bounded.iter().chain(&hidden).copied().collect();
        let free = (u64::MAX >> 2, u64::MAX >> 2);
        for name in ["str", "calls"] {
            let whole = command(name, &data, &sites, free);
            // Cut answers, with owner lines that say so and without any.
            let mut cuts = [0; 2];
            for step in 0..=1024 {
                for cut in [
                    (whole.used.0 * step / 1024, free.1),
                    (free.0, whole.used.1 * step / 1024),
                ] {
                    let run = command(name, &data, &sites, cut);
                    let Some((attribution, summary)) = run.summary.filter(|_| !run.failed) else {
                        continue;
                    };
                    let cut_sites = attribution.sites.not_analyzed;
                    assert!(
                        attribution.owners.not_analyzed == 0 || attribution.first_refusal.is_some(),
                        "{name} {cut:?}: {summary}"
                    );
                    assert_eq!(
                        attribution.owners.not_analyzed, cut_sites,
                        "{name} {cut:?}: {}{summary}",
                        run.out
                    );
                    let said = [&run.out, &summary]
                        .iter()
                        .any(|text| text.contains("budget kept that from being checked"));
                    assert_eq!(said, cut_sites > 0, "{name} {cut:?}: {}{summary}", run.out);
                    let lines = run.out.matches("owner not determined").count() as u64;
                    assert!(
                        lines == cut_sites || name == "calls" && lines == 0,
                        "{name} {cut:?}: {}{summary}",
                        run.out
                    );
                    if cut_sites > 0 {
                        cuts[usize::from(lines == 0)] += 1;
                    }
                }
            }
            assert!(cuts[0] > 0, "{name}: {cuts:?}");
        }
    }

    /// A function at 0x401404 that only a call reaches and that no end of a
    /// function precedes, with a `jmp` through a table whose bytes show a bound
    /// that the flow reaches the `jmp` without, with any value. With `mask` the
    /// bytes show a mask instead, which gives no map. With `shared`, four more
    /// bytes come before the function and a second such start is at its first
    /// instruction, so that both reach the `jmp`. Gives the image and the
    /// address of the `jmp`.
    fn called_switch(shared: bool, mask: bool) -> (Vec<u8>, Va) {
        const FIRST: u32 = 0x1404;
        let start = FIRST + if shared { 4 } else { 0 };
        let va = |rva: u32| (0x40_0000 + rva).to_le_bytes();
        // push ebp; mov ebp, esp; test ecx, ecx; je to the jmp; cmp eax, 1;
        // ja, or and eax, 1; nop; nop; jmp [eax*4+table]; pop ebp; ret;
        // pop ebp; ret.
        let mut code = vec![0x55, 0x8b, 0xec, 0x85, 0xc9, 0x74, 0x05];
        code.extend_from_slice(if mask {
            &[0x83, 0xe0, 0x01, 0x90, 0x90]
        } else {
            &[0x83, 0xf8, 0x01, 0x77, 0x09]
        });
        code.extend_from_slice(&[0xff, 0x24, 0x85]);
        code.extend_from_slice(&va(start + 23));
        code.extend_from_slice(&[0x5d, 0xc3, 0x5d, 0xc3]);
        let mut pe = Pe::new();
        pe.code(FIRST - 4, b"\x03ABC").code(start, &code);
        pe.relocations.push(start + 15);
        pe.pointer(start + 23, start + 19)
            .pointer(start + 27, start + 21);
        let caller = 0x1800;
        let mut body = vec![0x55, 0x8b, 0xec];
        let mut targets = vec![start];
        if shared {
            // push ebp; mov ebp, esp; inc eax.
            pe.code(FIRST, &[0x55, 0x8b, 0xec, 0x40]);
            targets.push(FIRST);
        }
        for target in targets {
            let next = caller + body.len() as u32 + 5;
            body.push(0xe8);
            body.extend_from_slice(&target.wrapping_sub(next).to_le_bytes());
        }
        body.extend_from_slice(&[0x5d, 0xc3]);
        pe.code(caller, &body);
        pe.export("@Unit@Caller$qqrv", caller);
        (pe.build(), Va(u64::from(0x40_0000 + start + 12)))
    }

    /// The answer of `case` for the jump of `data` under the parent quotas
    /// `cut`, what it wrote and the work and memory that it used.
    fn case_of(data: &[u8], jump: Va, cut: (u64, u64)) -> (String, (u64, u64)) {
        let mut budget = Budget::new(Limits {
            work: cut.0,
            memory_bytes: cut.1,
            ..Limits::default()
        });
        let mut out = Vec::new();
        if let Ok(view) = PeView::parse(data, &mut budget) {
            let limits = CfgLimits::default();
            let mut analysis = Analysis::with_session_limits(&view, &mut budget, limits);
            let sites = [(format!("{:08x}", jump.0), jump)];
            // A failure leaves what was written before it.
            let _ = crate::case::run_case(&mut out, &mut analysis, &sites);
        }
        let used = budget.used();
        (
            without_ways(&String::from_utf8(out).unwrap()),
            (used.work, used.memory_bytes),
        )
    }

    const UNANCHORED: &str =
        "    evidence: unanchored, read from the bytes before the jump, since ";

    #[test]
    fn an_answer_without_a_map_does_not_take_the_place_of_the_map_of_the_bytes() {
        let free = (u64::MAX >> 2, u64::MAX >> 2);
        let (data, jump) = called_switch(false, false);
        let (out, _) = case_of(&data, jump, free);
        let lines = format!(
            "{UNANCHORED}the flow of 0x00401404 gives no map there (a bound check exists, \
             but it is not proven to bound the selector at the jump)\n    \
             evidence: only a call or a jump says that a function starts at 0x00401404\n"
        );
        assert!(out.starts_with("0x00401410 case on eax (0..1)"), "{out}");
        assert!(out.contains(&lines), "{out}");
        assert!(!out.contains("no owner was found for it"), "{out}");
    }

    /// Two starts that only a call gives reach one `jmp`, so no second
    /// examination gives it to either, and the answer says that no owner was
    /// found, with a map read from the bytes and without one.
    #[test]
    fn a_jump_that_two_called_starts_reach_has_no_owner_found() {
        let free = (u64::MAX >> 2, u64::MAX >> 2);
        for mask in [false, true] {
            let (data, jump) = called_switch(true, mask);
            let mut budget = Budget::default();
            let view = PeView::parse(&data, &mut budget).unwrap();
            let mut analysis = Analysis::new(&view, &mut budget);
            for start in [0x40_1404, 0x40_1408] {
                let start = analysis.code_index().unwrap().start(Va(start)).copied();
                assert!(start.is_some_and(|start| start.needs_its_caller()));
            }
            let claim = analysis.claims(&[jump]).unwrap().claims[0];
            assert!(
                matches!(claim.owner, OwnerClaim::NotRecovered { .. }),
                "{claim:?}"
            );
            drop(analysis);
            let (out, _) = case_of(&data, jump, free);
            if mask {
                assert_eq!(out, "00401414: no owner was found for this address\n");
            } else {
                let line = format!("{UNANCHORED}no owner was found for it\n");
                assert!(out.contains(&line), "{out}");
                assert!(!out.contains("only a call or a jump"), "{out}");
            }
        }
    }

    /// Where a flow covers the jump, no quota of the parent leaves the map
    /// with a line that says that none does.
    #[test]
    fn no_quota_makes_a_kept_map_deny_the_flow_that_covers_its_jump() {
        let free = (u64::MAX >> 2, u64::MAX >> 2);
        let (data, jump) = called_switch(false, false);
        let (_, used) = case_of(&data, jump, free);
        // Maps that name the flow, and the ones that name a quota.
        let mut said = [0; 2];
        for step in 0..=1024 {
            for cut in [
                (used.0 * step / 1024, free.1),
                (free.0, used.1 * step / 1024),
            ] {
                let (out, _) = case_of(&data, jump, cut);
                assert!(!out.contains("no owner was found"), "{cut:?}: {out}");
                said[0] += usize::from(out.contains("gives no map there"));
                said[1] += usize::from(out.contains("ended before the flow of a function"));
            }
        }
        assert!(said.iter().all(|&count| count > 0), "{said:?}");
    }

    /// The new reason of a map that stays is paid before it takes the place of
    /// the first one, and a refusal of that payment keeps the map, says which
    /// quota ended and counts the site as not checked.
    #[test]
    fn the_new_reason_of_a_kept_map_is_paid_before_it_is_said() {
        use crate::case::{CaseEvidence, CaseOutcome, FromBytes};

        let (data, jump) = called_switch(false, false);
        for refuse in [false, true] {
            let mut budget = Budget::default();
            let view = PeView::parse(&data, &mut budget).unwrap();
            let mut analysis = Analysis::new(&view, &mut budget);
            let mut texts = 0;
            let (report, _) =
                crate::case::answers(&mut analysis, &[jump], &mut |_, _, outcome, _| {
                    let CaseOutcome::Map(map) = outcome else {
                        return Ok(());
                    };
                    let CaseEvidence::Unanchored {
                        why: FromBytes::NoMap { .. },
                    } = map.evidence
                    else {
                        return Ok(());
                    };
                    texts += 1;
                    if refuse {
                        return Err(Exhaustion::Cfg(CfgResource::ParentWork));
                    }
                    Ok(())
                })
                .unwrap();
            assert_eq!(texts, 1, "{report:?}");
            let Some(CaseOutcome::Map(map)) = report.outcomes().next() else {
                panic!("{report:?}");
            };
            let CaseEvidence::Unanchored { why } = map.evidence else {
                panic!("{report:?}");
            };
            if refuse {
                let cause = Exhaustion::Cfg(CfgResource::ParentWork);
                assert!(
                    matches!(why, FromBytes::Cut { cause: found, .. } if found == cause),
                    "{why:?}"
                );
                assert_eq!(report.unchecked, 1);
            } else {
                assert!(matches!(why, FromBytes::NoMap { .. }), "{why:?}");
                assert_eq!(report.unchecked, 0);
            }
        }
    }

    #[test]
    fn asking_whether_a_called_start_was_left_out_is_paid() {
        let (data, jump) = called_switch(false, false);
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        // The first question prepares the locator.
        analysis.leaves_a_called_start(jump).unwrap();
        let before = analysis.budget().used().work;
        analysis.leaves_a_called_start(jump).unwrap();
        let paid = analysis.budget().used().work - before;
        assert_eq!(paid, crate::locate::LEFT_OUT_WORK);
    }

    #[test]
    fn a_new_map_of_the_second_examination_is_charged_to_the_parent() {
        // More than all the rest of the command takes.
        const TEXT: u64 = 1_000_000;
        let (data, bounded, hidden) = switches();
        let sites: Vec<Va> = bounded
            .iter()
            .chain(&hidden)
            .map(|&at| Va(u64::from(0x40_0000 + at + 18)))
            .collect();
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::with_session_limits(&view, &mut budget, CfgLimits::default());
        let mut texts = 0;
        let (_, paid) = crate::case::answers(&mut analysis, &sites, &mut |_, _, _, budget| {
            texts += 1;
            budget
                .work(TEXT)
                .map_err(|_| Exhaustion::Cfg(CfgResource::ParentWork))
        })
        .unwrap();
        drop(analysis);
        // Each first answer, and each new one that the second examination
        // gives.
        assert_eq!(texts, sites.len() + hidden.len());
        assert_eq!(paid.unwrap().work, texts as u64 * TEXT);
        assert!(budget.used().work >= texts as u64 * TEXT);
    }

    /// The output of a command under a parent quota, whether it failed, how
    /// many sites it says it could not analyze whole, and the work and memory
    /// that it used.
    struct Run {
        out: String,
        failed: bool,
        short: u64,
        used: (u64, u64),
        /// The counts of an answer of `str` or `calls`, and its summary.
        summary: Option<(Attribution, String)>,
    }

    fn command(name: &str, data: &[u8], sites: &[u32], cut: (u64, u64)) -> Run {
        let mut budget = Budget::new(Limits {
            work: cut.0,
            memory_bytes: cut.1,
            ..Limits::default()
        });
        let mut out = Vec::new();
        let mut summary = None;
        let short = match PeView::parse(data, &mut budget) {
            Err(_) => None,
            Ok(view) if name == "calls" => {
                let options = crate::CallsOptions {
                    session_limits: Some(CfgLimits::default()),
                };
                // The function and the literal, for branches and pointers.
                let targets = ["@Unit@Target$qqrv".to_owned(), "0x404010".to_owned()];
                crate::calls_command(&mut out, &view, &targets, options, &mut budget)
                    .ok()
                    .map(|report| {
                        summary = Some((report.summary.attribution, report.summary.to_string()));
                        report.summary.attribution.owners.not_analyzed
                    })
            }
            Ok(view) => {
                let limits = CfgLimits::default();
                let mut analysis = Analysis::with_session_limits(&view, &mut budget, limits);
                if name == "str" {
                    crate::str_command(&mut out, &mut analysis, &["needle".to_owned()])
                        .ok()
                        .map(|report| match report.references {
                            Some(
                                ref references @ crate::ReferenceSummary::Attributed(ref work),
                            ) => {
                                summary = Some((work.attribution, references.to_string()));
                                work.attribution.owners.not_analyzed
                            }
                            Some(crate::ReferenceSummary::Unpaid { references }) => references,
                            None => 0,
                        })
                } else {
                    let sites: Vec<(String, Va)> = sites
                        .iter()
                        .map(|&at| Va(u64::from(0x40_0000 + at + 18)))
                        .map(|site| (format!("{:08x}", site.0), site))
                        .collect();
                    crate::case::run_case(&mut out, &mut analysis, &sites)
                        .ok()
                        .map(|report| report.not_analyzed + report.unchecked)
                }
            }
        };
        let used = budget.used();
        Run {
            out: without_ways(&String::from_utf8(out).unwrap()),
            failed: short.is_none(),
            short: short.unwrap_or(0),
            used: (used.work, used.memory_bytes),
            summary,
        }
    }

    /// The parts of an output, each a line that begins no deeper than `depth`
    /// and the deeper ones below it.
    fn parts(out: &str, depth: usize) -> Vec<String> {
        let mut parts: Vec<String> = Vec::new();
        for line in out.lines() {
            match parts.last_mut() {
                Some(part) if line.len() - line.trim_start().len() > depth => {
                    part.push('\n');
                    part.push_str(line);
                }
                _ => parts.push(line.to_owned()),
            }
        }
        parts
    }

    /// The smallest quota of the parent with which `calls` answers is the one
    /// with which it answers without a second examination, in work and in
    /// memory, though its notes then say more.
    #[test]
    fn the_second_examination_asks_calls_for_no_more_quota() {
        let (data, ..) = switches();
        let free = u64::MAX >> 2;
        for memory in [false, true] {
            let cut = |quota| {
                if memory { (free, quota) } else { (quota, free) }
            };
            // The smallest quota that the command answers with, and the
            // answer there.
            let smallest = |second: bool| {
                NO_SECOND_EXAMINATION.set(!second);
                let (mut low, mut high) = (0, 1 << 32);
                while high - low > 1 {
                    let middle = (low + high) / 2;
                    if command("calls", &data, &[], cut(middle)).failed {
                        low = middle;
                    } else {
                        high = middle;
                    }
                }
                let run = command("calls", &data, &[], cut(high));
                NO_SECOND_EXAMINATION.set(false);
                (high, run)
            };
            let (without, _) = smallest(false);
            let (with, run) = smallest(true);
            assert_eq!(with, without, "memory {memory}");
            assert!(
                !run.failed && run.out.contains("budget kept that from being checked"),
                "memory {memory}: {}",
                run.out
            );
        }
    }

    /// `out` without the end that a note gets when a quota kept one of its
    /// sites from being checked.
    fn without_note_ends(out: &str) -> String {
        out.split_inclusive('\n')
            .map(
                |line| match line.split_once(", and for some of them the ") {
                    Some((note, _)) => format!("{note}\n"),
                    None => line.to_owned(),
                },
            )
            .collect()
    }

    /// Whatever quota of the parent ends, the second examination takes
    /// nothing from the first answers, whose text is paid before it, and no
    /// command fails because of it. An address that only a second examination
    /// gives an owner either has it or counts as not analyzed.
    #[test]
    fn no_quota_of_the_parent_lets_the_second_examination_cost_a_first_answer() {
        let (data, bounded, hidden) = switches();
        let sites: Vec<u32> = bounded.iter().chain(&hidden).copied().collect();
        let lines_of = |starts: &[u32]| -> Vec<String> {
            starts
                .iter()
                .flat_map(|at| [at + 3, at + 8, at + 18])
                .map(|at| format!("{:08x}", 0x40_0000 + at))
                .collect()
        };
        let (kept, gained) = (lines_of(&bounded), lines_of(&hidden));
        let of = |part: &str, addresses: &[String]| {
            let line = part.lines().next().unwrap_or_default();
            addresses.iter().any(|at| line.contains(at.as_str()))
        };
        for (name, depth) in [("calls", 4), ("case", 0), ("str", 4)] {
            let run = |second: bool, cut| {
                NO_SECOND_EXAMINATION.set(!second);
                let run = command(name, &data, &sites, cut);
                NO_SECOND_EXAMINATION.set(false);
                run
            };
            let free = (u64::MAX >> 2, u64::MAX >> 2);
            let (without, with) = (run(false, free), run(true, free));
            assert_ne!(
                without.out, with.out,
                "{name}: the second examination says nothing"
            );
            let (work, memory) = with.used;
            let cuts = (0..=256u64)
                .flat_map(|step| [(work * step / 256, free.1), (free.0, memory * step / 256)]);
            for cut in cuts {
                let (first, both) = (run(false, cut), run(true, cut));
                if first.failed {
                    // A note written before the failure says what was cut,
                    // which costs nothing, so the two may differ in that end.
                    assert_eq!(
                        (without_note_ends(&both.out), both.failed),
                        (without_note_ends(&first.out), true),
                        "{name} {cut:?}"
                    );
                    continue;
                }
                assert!(!both.failed, "{name} {cut:?}: {}", both.out);
                let (before, after) = (parts(&first.out, depth), parts(&both.out, depth));
                for address in kept.iter().chain(&gained) {
                    assert!(
                        !first.out.contains(address.as_str())
                            || both.out.contains(address.as_str()),
                        "{name} {cut:?}: {address}\n{}",
                        both.out
                    );
                }
                for part in before {
                    if of(&part, &kept) {
                        assert!(
                            after.contains(&part),
                            "{name} {cut:?}: {part}\n{}",
                            both.out
                        );
                    }
                }
                let unexamined = after
                    .iter()
                    .filter(|part| of(part, &gained))
                    .filter(|part| !part.contains("only a call or a jump says"))
                    .count() as u64;
                assert!(
                    unexamined <= both.short,
                    "{name} {cut:?}: {} short\n{}",
                    both.short,
                    both.out
                );
            }
        }
    }
}
