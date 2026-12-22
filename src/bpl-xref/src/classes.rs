//! The classes of a set of images and the parent of each.
//!
//! A class is its VMT in its image. Its name is only text, since two units
//! can have a class of the same name, so a [`ClassWorld`] ties a class to its
//! parent by the cell of its VMT that names it, and an imported parent by
//! module and symbol ([`crate::images`]).
//!
//! A parent found by an import supposes that the image given for its module
//! is the one that will be loaded. Each answer has that supposition
//! ([`Supposing`]) and none is dropped on the way.

use crate::cfg::search_work;
use crate::images::{CellTarget, External, ImageSet, ImageVa};
use crate::program::{ProgramSet, Supposing};
use crate::{Budget, ClassEntry, Error, Result, Va};

#[cfg(test)]
mod tests;

/// One class of a [`ClassWorld`]. The world numbers its classes by image and
/// then by VMT, so the number stands for that pair and only in that world.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ClassId(u32);

impl ClassId {
    fn index(self) -> usize {
        self.0 as usize
    }
}

/// The class that a class cell names. A VMT has a cell for its parent, a
/// published field one for its class, and code one for each class it uses.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ClassLink<'a> {
    Known(Supposing<ClassId>),
    /// An import that the images do not resolve.
    External(External<'a>),
    /// The cell cannot be read or names no class of the images, or it closes
    /// a cycle of parents.
    Invalid,
}

/// The parent of a class, with the parents outside the images apart.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Link {
    /// The class has no parent, as `TObject`.
    Root,
    Known(ClassId),
    /// A position in `ClassWorld::external`.
    External(u32),
    Invalid,
}

#[derive(Clone, Copy)]
struct Node {
    link: Link,
    /// What the link supposes.
    program: ProgramSet,
    image: u32,
}

/// The classes of the images of a set, by image and VMT.
pub struct ClassWorld<'s, 'a> {
    set: &'s ImageSet<'a>,
    /// The first class of each image.
    first: Vec<u32>,
    nodes: Vec<Node>,
    external: Vec<(ClassId, External<'a>)>,
}

impl<'s, 'a> ClassWorld<'s, 'a> {
    pub fn build(set: &'s ImageSet<'a>, budget: &mut Budget) -> Result<Self> {
        let mut world = Self {
            set,
            first: Vec::new(),
            nodes: Vec::new(),
            external: Vec::new(),
        };
        budget.work(set.images().len() as u64)?;
        budget.allocate(&mut world.first, set.images().len())?;
        let mut total = 0usize;
        for tables in set.images() {
            let first = u32::try_from(total).map_err(|_| Error::Limit("class count"))?;
            world.first.push(first);
            total += tables.classes().classes().len();
        }
        u32::try_from(total).map_err(|_| Error::Limit("class count"))?;
        budget.allocate(&mut world.nodes, total)?;
        for (image, tables) in set.images().iter().enumerate() {
            for class in tables.classes().classes() {
                let id = ClassId(world.nodes.len() as u32);
                let (link, program) = world.read_parent(image, id, class.vmt, budget)?;
                world.nodes.push(Node {
                    link,
                    program,
                    image: image as u32,
                });
            }
        }
        world.cut_cycles(budget)?;
        Ok(world)
    }

    pub fn set(&self) -> &'s ImageSet<'a> {
        self.set
    }

    /// Every class, by image and then by VMT.
    pub fn classes(&self) -> impl ExactSizeIterator<Item = ClassId> + use<> {
        (0..self.nodes.len() as u32).map(ClassId)
    }

    pub fn vmt(&self, class: ClassId) -> ImageVa {
        ImageVa {
            image: self.nodes[class.index()].image as usize,
            va: self.entry(class).vmt,
        }
    }

    pub fn entry(&self, class: ClassId) -> &'s ClassEntry {
        let image = self.nodes[class.index()].image as usize;
        let at = class.0 - self.first[image];
        &self.set.images()[image].classes().classes()[at as usize]
    }

    /// The class whose VMT is at `vmt`.
    pub fn find(&self, vmt: ImageVa, budget: &mut Budget) -> Result<Option<ClassId>> {
        let classes = self.set.images()[vmt.image].classes();
        budget.work(search_work(classes.classes().len()))?;
        Ok(classes
            .position(vmt.va)
            .map(|at| ClassId(self.first[vmt.image] + at as u32)))
    }

    /// The class that the cell at `cell` names.
    pub fn follow(&self, cell: ImageVa, budget: &mut Budget) -> Result<ClassLink<'a>> {
        Ok(match self.set.follow(cell.image, cell.va, budget)? {
            CellTarget::Address(vmt) => match self.find(vmt.fact, budget)? {
                Some(class) => ClassLink::Known(Supposing {
                    fact: class,
                    program: vmt.program,
                }),
                None => ClassLink::Invalid,
            },
            CellTarget::External(external) => ClassLink::External(external),
            CellTarget::Unreadable => ClassLink::Invalid,
        })
    }

    /// The parent of `class`, `None` for a class that declares none.
    pub fn parent(&self, class: ClassId) -> Option<ClassLink<'a>> {
        let node = &self.nodes[class.index()];
        Some(match node.link {
            Link::Root => return None,
            Link::Known(parent) => ClassLink::Known(Supposing {
                fact: parent,
                program: node.program,
            }),
            Link::External(at) => ClassLink::External(self.external[at as usize].1),
            Link::Invalid => ClassLink::Invalid,
        })
    }

    /// The classes whose parent is an import that the images do not resolve,
    /// in order. The line of each class below them leaves the images there.
    pub fn external(&self) -> &[(ClassId, External<'a>)] {
        &self.external
    }

    /// What the field of a VMT for its parent leads to, `None` when it is
    /// zero. The field holds the address of the cell that names the parent. An
    /// import can fill either of them.
    fn follow_parent(&self, field: ImageVa, budget: &mut Budget) -> Result<Option<ClassLink<'a>>> {
        let CellTarget::Address(cell) = self.set.follow(field.image, field.va, budget)? else {
            return Ok(Some(ClassLink::Invalid));
        };
        if cell.fact.va == Va(0) {
            return Ok(None);
        }
        Ok(Some(match self.follow(cell.fact, budget)? {
            ClassLink::Known(parent) => ClassLink::Known(Supposing {
                fact: parent.fact,
                program: parent.program.union(cell.program),
            }),
            // The import of a cell in another image would lose what the way to
            // it supposes.
            ClassLink::External(external) if cell.program.is_empty() => {
                ClassLink::External(external)
            }
            ClassLink::External(_) | ClassLink::Invalid => ClassLink::Invalid,
        }))
    }

    fn read_parent(
        &mut self,
        image: usize,
        class: ClassId,
        vmt: Va,
        budget: &mut Budget,
    ) -> Result<(Link, ProgramSet)> {
        let offset = self.set.images()[image].classes().parent_offset();
        let Some(va) = vmt.0.checked_add_signed(i64::from(offset)).map(Va) else {
            return Ok((Link::Invalid, ProgramSet::EMPTY));
        };
        let link = match self.follow_parent(ImageVa { image, va }, budget)? {
            None => Link::Root,
            Some(ClassLink::Known(parent)) => {
                return Ok((Link::Known(parent.fact), parent.program));
            }
            Some(ClassLink::External(external)) => {
                let at = self.external.len() as u32;
                budget.push(&mut self.external, (class, external))?;
                Link::External(at)
            }
            Some(ClassLink::Invalid) => Link::Invalid,
        };
        Ok((link, ProgramSet::EMPTY))
    }

    /// Makes invalid each link of a cycle of parents. No class is above
    /// itself, so none of them can be right, and the links left form trees.
    fn cut_cycles(&mut self, budget: &mut Budget) -> Result<()> {
        const UNSEEN: u32 = u32::MAX;
        let count = self.nodes.len();
        // Each class is reached for the first time once, ends one walk and
        // has at most one link to cut.
        budget.work(3 * count as u64)?;
        let mut walks = Vec::new();
        budget.allocate(&mut walks, count)?;
        walks.resize(count, UNSEEN);
        for walk in 0..count {
            let mut at = walk;
            while walks[at] == UNSEEN {
                crate::look();
                walks[at] = walk as u32;
                match self.nodes[at].link {
                    Link::Known(parent) => at = parent.index(),
                    _ => break,
                }
            }
            crate::look();
            if walks[at] != walk as u32 {
                continue;
            }
            // The walk came back to a class of its own, unless `at` has no
            // known parent.
            while let Link::Known(parent) = self.nodes[at].link {
                crate::look();
                self.nodes[at].link = Link::Invalid;
                at = parent.index();
            }
        }
        Ok(())
    }
}
