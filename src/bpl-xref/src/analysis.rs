//! Analysis session of one image.
//!
//! [`Analysis`] holds the indexes that the commands share and builds each one
//! the first time a query needs it, under the session [`Budget`]. A command
//! that never asks for flows never builds the code index, the Locator tables
//! or the CFG session. The image itself is borrowed, since every index
//! borrows its bytes.
//!
//! Claims about many addresses go through [`Analysis::owner_claims`] and
//! [`Analysis::site_claims`], which apply the work policy of whole-binary
//! consumers. The addresses are deduplicated and sorted, asked in batches of
//! [`CLAIM_BATCH`] in ascending order in one CFG session and one flow cache,
//! and the first batch with an address that a quota stopped is the last one
//! asked. Its answers are kept. Every later address is answered from its
//! place alone, `NotCode` outside file-backed code and `NotAnalyzed` with
//! the quota that stopped the batches otherwise. A batch that the parent
//! budget refuses is treated the same way, from its first address. So the
//! claims depend on the set of addresses, the budget and the batch size,
//! never on their order or repetition.

use std::fmt;

use crate::cfg::{CacheStats, CfgBudget, CfgError, CfgLimits, CfgResource, CfgStats, FlowCache};
use crate::claim::{OwnerClaim, SiteClaim};
use crate::code_index::CodeIndex;
use crate::locate::{Exhaustion, Locator, LocatorTables, Place};
use crate::strings::{StringCatalog, catalog};
use crate::symbols::{ExportTable, ImportTable};
use crate::xref::ReferenceIndex;
use crate::{Budget, ClassIndex, Error, PeView, Va};

/// Addresses asked of the Locator at once. Fixed, since the address where a
/// quota stops the batches depends on it.
pub const CLAIM_BATCH: usize = 128;
/// Linear passes of a claim query over its addresses, charged with its
/// sorts.
const LINEAR_PASSES: u64 = 4;

/// How many times each part of the session was built.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Builds {
    pub exports: u32,
    pub imports: u32,
    pub classes: u32,
    pub code_index: u32,
    pub references: u32,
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
    catalog: Option<StringCatalog<'a>>,
    tables: Option<LocatorTables>,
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
            catalog: None,
            tables: None,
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

    pub fn exports(&mut self) -> Result<&ExportTable<'a>, Error> {
        self.ensure_exports()?;
        Ok(self.exports.as_ref().unwrap())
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

    /// Runs `query` with the Locator, the flow cache and the CFG session,
    /// building what is missing first. Every flow query of the session goes
    /// through it, so all of them share one cache with `FlowOptions::LOCATE`.
    pub fn with_locator<R>(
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

    /// Owner claims of `vas`, in the same order, under the batch policy of
    /// the session.
    pub fn owner_claims(&mut self, vas: &[Va]) -> Result<Claims<OwnerClaim>, AnalysisError> {
        self.claims(vas, |locator, cache, cfg, batch| {
            locator.owner_claims_many(cache, cfg, batch)
        })
    }

    /// Site claims of `vas`, in the same order, under the batch policy of
    /// the session.
    pub fn site_claims(&mut self, vas: &[Va]) -> Result<Claims<SiteClaim>, AnalysisError> {
        self.claims(vas, |locator, cache, cfg, batch| {
            locator.site_claims_many(cache, cfg, batch)
        })
    }

    fn claims<T: Claim>(
        &mut self,
        vas: &[Va],
        ask: impl Fn(
            &Locator<'_>,
            &mut FlowCache,
            &mut CfgBudget<'p>,
            &[Va],
        ) -> Result<Vec<T>, CfgError>,
    ) -> Result<Claims<T>, AnalysisError> {
        // Nothing to place, so nothing is built.
        if vas.is_empty() {
            return Ok(Claims {
                claims: Vec::new(),
                attribution: Attribution::default(),
            });
        }
        self.prepare_locator()?;
        // The claims, the order and the distinct addresses belong to the
        // caller and are charged before any flow.
        let budget = self.funds.budget();
        let mut order: Vec<u32> = Vec::new();
        budget.allocate(&mut order, vas.len())?;
        // Once to sort, once to map each address back by binary search, and
        // the linear passes that fill the order, count and list the distinct
        // addresses and count their claims.
        budget.sort(vas.len())?;
        budget.sort(vas.len())?;
        budget.work((vas.len() as u64).saturating_mul(LINEAR_PASSES))?;
        order.extend(0..u32::try_from(vas.len()).map_err(|_| Error::Limit("addresses"))?);
        order.sort_unstable_by_key(|&at| vas[at as usize]);
        let distinct = usize::from(!order.is_empty())
            + order
                .windows(2)
                .filter(|pair| vas[pair[0] as usize] != vas[pair[1] as usize])
                .count();
        let mut sites: Vec<Va> = Vec::new();
        budget.allocate(&mut sites, distinct)?;
        let mut per_site: Vec<T> = Vec::new();
        budget.allocate(&mut per_site, distinct)?;
        let mut claims: Vec<T> = Vec::new();
        budget.allocate(&mut claims, vas.len())?;
        for &at in &order {
            let va = vas[at as usize];
            if sites.last() != Some(&va) {
                sites.push(va);
            }
        }
        drop(order);

        let mut stop: Option<Refusal> = None;
        for batch in sites.chunks(CLAIM_BATCH) {
            if let Some(refusal) = stop {
                self.unasked(batch, refusal.cause, &mut per_site)?;
                continue;
            }
            let answers =
                self.with_locator(|locator, cache, cfg| ask(locator, cache, cfg, batch))?;
            match answers {
                Ok(answers) => {
                    stop = batch.iter().zip(&answers).find_map(|(&site, claim)| {
                        claim.exhaustion().map(|cause| Refusal { site, cause })
                    });
                    per_site.extend(answers);
                }
                Err(CfgError::Exhausted(resource)) => {
                    let cause = Exhaustion::Cfg(resource);
                    stop = Some(Refusal {
                        site: batch[0],
                        cause,
                    });
                    self.unasked(batch, cause, &mut per_site)?;
                }
                Err(error) => return Err(AnalysisError::Flow(error)),
            }
        }
        let mut attribution = Attribution {
            first_refusal: stop,
            ..Attribution::default()
        };
        for claim in &per_site {
            match claim.class() {
                Class::Fact => attribution.verified += 1,
                Class::Heuristic => attribution.heuristic += 1,
                Class::NotAnalyzed => attribution.not_analyzed += 1,
                Class::NotCode => attribution.not_code += 1,
            }
        }
        for &va in vas {
            let at = sites.partition_point(|&site| site < va);
            claims.push(per_site[at]);
        }
        Ok(Claims {
            claims,
            attribution,
        })
    }

    /// Answers the addresses of a batch that is not asked, from their place
    /// alone, at one unit of parent work each. Without that work every one
    /// is `NotAnalyzed`.
    fn unasked<T: Claim>(
        &mut self,
        batch: &[Va],
        cause: Exhaustion,
        out: &mut Vec<T>,
    ) -> Result<(), Error> {
        let placed = self.funds.budget().work(batch.len() as u64).is_ok();
        let locator = Locator::from_tables(
            self.image,
            self.imports.as_ref().unwrap(),
            self.classes.as_ref().unwrap(),
            self.code_index.as_ref().unwrap(),
            self.tables.as_ref().unwrap(),
        )?;
        let cause = if placed {
            cause
        } else {
            Exhaustion::Cfg(CfgResource::ParentWork)
        };
        out.extend(batch.iter().map(|&va| {
            let place = locator.place(va);
            if placed && !place.is_backed_code() {
                T::not_code(place)
            } else {
                T::not_analyzed(cause)
            }
        }));
        Ok(())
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

/// Counts of the claims of the distinct addresses of a query. `verified`
/// counts verified owners, and confirmed or dropped sites.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Attribution {
    pub verified: u64,
    pub heuristic: u64,
    pub not_analyzed: u64,
    pub not_code: u64,
    pub first_refusal: Option<Refusal>,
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
/// one.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct WorkSummary {
    pub enumeration: Enumeration,
    pub attribution: Attribution,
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
        write!(
            f,
            "bpl-xref: attribution: {} verified, {} heuristic, {} not analyzed",
            attribution.verified, attribution.heuristic, attribution.not_analyzed
        )?;
        if attribution.not_code > 0 {
            write!(f, ", {} outside code", attribution.not_code)?;
        }
        if let Some(refusal) = attribution.first_refusal {
            write!(
                f,
                " (budget {}, first at site 0x{:08x})",
                exhaustion_name(refusal.cause),
                refusal.site.0
            )?;
        }
        if matches!(self.enumeration, Enumeration::Interrupted { .. }) {
            f.write_str(", of the sites found")?;
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Class {
    Fact,
    Heuristic,
    NotAnalyzed,
    NotCode,
}

/// A claim that the batch policy can produce and count.
trait Claim: Copy {
    fn class(&self) -> Class;
    fn exhaustion(&self) -> Option<Exhaustion>;
    fn not_analyzed(cause: Exhaustion) -> Self;
    fn not_code(place: Place) -> Self;
}

impl Claim for OwnerClaim {
    fn class(&self) -> Class {
        match self {
            OwnerClaim::Verified { .. } => Class::Fact,
            OwnerClaim::Heuristic { .. } => Class::Heuristic,
            OwnerClaim::NotAnalyzed(_) => Class::NotAnalyzed,
            OwnerClaim::NotCode(_) => Class::NotCode,
        }
    }

    fn exhaustion(&self) -> Option<Exhaustion> {
        match self {
            OwnerClaim::NotAnalyzed(cause) => Some(*cause),
            _ => None,
        }
    }

    fn not_analyzed(cause: Exhaustion) -> Self {
        OwnerClaim::NotAnalyzed(cause)
    }

    fn not_code(place: Place) -> Self {
        OwnerClaim::NotCode(place)
    }
}

impl Claim for SiteClaim {
    fn class(&self) -> Class {
        match self {
            SiteClaim::Confirmed { .. }
            | SiteClaim::InsideInstruction { .. }
            | SiteClaim::InsideData { .. } => Class::Fact,
            SiteClaim::Unverified { .. } => Class::Heuristic,
            SiteClaim::NotAnalyzed(_) => Class::NotAnalyzed,
            SiteClaim::NotCode(_) => Class::NotCode,
        }
    }

    fn exhaustion(&self) -> Option<Exhaustion> {
        match self {
            SiteClaim::NotAnalyzed(cause) => Some(*cause),
            _ => None,
        }
    }

    fn not_analyzed(cause: Exhaustion) -> Self {
        SiteClaim::NotAnalyzed(cause)
    }

    fn not_code(place: Place) -> Self {
        SiteClaim::NotCode(place)
    }
}
