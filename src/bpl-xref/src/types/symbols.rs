//! The classes that the images name and do not have.

use std::cmp::Ordering;

use crate::cfg::search_work;
use crate::sorting::sort_with;
use crate::{Budget, Error, Result};

/// A class of a module that was not given, in one [`Symbols`].
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct SymbolId(u32);

/// The symbol of a class in a module. The names of modules have no case.
#[derive(Clone, Copy, Debug)]
pub struct ClassSymbol<'a> {
    pub module: &'a [u8],
    pub symbol: &'a [u8],
}

impl ClassSymbol<'_> {
    fn order(&self, other: &ClassSymbol<'_>) -> Ordering {
        let lower = |byte: &u8| byte.to_ascii_lowercase();
        let modules = self.module.iter().map(lower);
        self.symbol
            .cmp(other.symbol)
            .then_with(|| modules.cmp(other.module.iter().map(lower)))
    }

    fn work(&self) -> u64 {
        (self.module.len() + self.symbol.len()) as u64 + 2
    }
}

/// Gives one number to each symbol. The number is only an identity, and says
/// nothing of the order of the names.
pub struct Symbols<'a> {
    symbols: Vec<ClassSymbol<'a>>,
    /// Positions of `symbols`, in the order of the names.
    order: Vec<u32>,
    /// How many were there from the start.
    first: usize,
}

impl<'a> Symbols<'a> {
    /// Numbers `symbols`, which can repeat.
    pub(super) fn build(mut symbols: Vec<ClassSymbol<'a>>, budget: &mut Budget) -> Result<Self> {
        budget.work(symbols.len() as u64)?;
        let bytes: u64 = symbols.iter().map(ClassSymbol::work).sum();
        budget.sort(symbols.len())?;
        budget.work(2 * search_work(symbols.len()) * bytes)?;
        sort_with(
            &mut symbols,
            |one, other| one.order(other).is_lt(),
            |room, half| budget.allocate(room, half),
        )?;
        symbols.dedup_by(|one, other| one.order(other).is_eq());
        let count = u32::try_from(symbols.len()).map_err(|_| Error::Limit("symbol count"))?;
        let mut order = Vec::new();
        budget.allocate(&mut order, symbols.len())?;
        order.extend(0..count);
        Ok(Self {
            first: symbols.len(),
            symbols,
            order,
        })
    }

    pub fn len(&self) -> usize {
        self.symbols.len()
    }

    pub fn is_empty(&self) -> bool {
        self.symbols.is_empty()
    }

    pub fn get(&self, id: SymbolId) -> ClassSymbol<'a> {
        self.symbols[id.0 as usize]
    }

    /// Whether the symbol was there from the start.
    pub(super) fn is_first(&self, id: SymbolId) -> bool {
        (id.0 as usize) < self.first
    }

    /// Where the symbol is in the order, or its place there.
    fn place(
        &self,
        symbol: ClassSymbol<'_>,
        budget: &mut Budget,
    ) -> Result<std::result::Result<usize, usize>> {
        budget.work(search_work(self.order.len()) * symbol.work())?;
        Ok(self.order.binary_search_by(|&at| {
            crate::look();
            self.symbols[at as usize].order(&symbol)
        }))
    }

    /// The number of the symbol, when it has one.
    pub(super) fn find(
        &self,
        symbol: ClassSymbol<'_>,
        budget: &mut Budget,
    ) -> Result<Option<SymbolId>> {
        let at = self.place(symbol, budget)?.ok();
        Ok(at.map(|at| SymbolId(self.order[at])))
    }

    pub(super) fn number(
        &mut self,
        symbol: ClassSymbol<'a>,
        budget: &mut Budget,
    ) -> Result<SymbolId> {
        let at = match self.place(symbol, budget)? {
            Ok(at) => return Ok(SymbolId(self.order[at])),
            Err(at) => at,
        };
        let id = u32::try_from(self.symbols.len()).map_err(|_| Error::Limit("symbol count"))?;
        // The ones after it move.
        budget.work((self.order.len() - at) as u64)?;
        budget.push(&mut self.symbols, symbol)?;
        budget.push(&mut self.order, id)?;
        self.order[at..].rotate_right(1);
        Ok(SymbolId(id))
    }
}
