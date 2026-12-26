//! The classes of synthetic files and a reader of their slots, with what the
//! tests see of an answer, shared by the tests of the slots.

#![allow(dead_code)]

use bpl_xref::classes::{ClassId, ClassWorld, OpenCause, OpenSet};
use bpl_xref::images::{ImageSet, ImageVa};
use bpl_xref::program::{ProgramSet, Supposition};
use bpl_xref::slots::{Bound, Receiver, SlotReader, SlotTarget};
use bpl_xref::{Budget, PeView, Va};

use crate::class_images::{Class, Package, Vmt};

pub const GIVEN: ProgramSet = ProgramSet::of(Supposition::GivenModules);
pub const NOTHING: ProgramSet = ProgramSet::EMPTY;

/// The code of a target, the VMT of its class and how the slot leads there.
pub type Target = (ImageVa, ImageVa, String);

#[derive(Debug, Eq, PartialEq)]
pub struct Seen {
    pub targets: Vec<Target>,
    pub bound: Bound,
    pub program: ProgramSet,
}

pub struct Worlds<'w, 's, 'a> {
    pub classes: &'w ClassWorld<'s, 'a>,
    pub reader: SlotReader<'w, 's, 'a>,
}

pub fn with_worlds<R>(files: &[Vec<u8>], check: impl FnOnce(Worlds<'_, '_, '_>) -> R) -> R {
    let mut budget = Budget::default();
    let views: Vec<_> = files
        .iter()
        .map(|file| PeView::parse(file, &mut budget).unwrap())
        .collect();
    let views: Vec<_> = views.iter().collect();
    let set = ImageSet::build(&views, &mut budget).unwrap();
    let classes = &ClassWorld::build(&set, &mut budget).unwrap();
    let reader = SlotReader::new(classes, &mut budget).unwrap();
    check(Worlds { classes, reader })
}

impl Worlds<'_, '_, '_> {
    pub fn class(&self, image: usize, class: Vmt) -> ClassId {
        let vmt = at(image, class.vmt);
        let found = self.classes.find(vmt, &mut Budget::default());
        found.unwrap().unwrap()
    }

    pub fn ask(&mut self, receiver: Receiver<'_>, offset: i32) -> Seen {
        let answer = self
            .reader
            .targets(receiver, offset, &mut Budget::default())
            .unwrap();
        let targets = answer.targets.iter().map(|target| {
            let class = self.classes.vmt(target.class);
            let code = ImageVa {
                image: class.image,
                va: target.code,
            };
            (code, class, path(target))
        });
        Seen {
            targets: targets.collect(),
            bound: answer.bound,
            program: answer.program,
        }
    }

    pub fn below(&mut self, image: usize, class: Vmt, offset: i32) -> Seen {
        self.ask(Receiver::Below(self.class(image, class)), offset)
    }

    pub fn exactly(&mut self, image: usize, class: Vmt, offset: i32) -> Seen {
        self.ask(Receiver::Exactly(self.class(image, class)), offset)
    }
}

fn path(target: &SlotTarget) -> String {
    let end = if target.bounded { "" } else { ", end unknown" };
    format!("vmt{end}")
}

pub fn at(image: usize, va: u32) -> ImageVa {
    ImageVa {
        image,
        va: Va(u64::from(va)),
    }
}

/// The method in a slot of the VMT of `class`, whose end is known.
pub fn vmt(image: usize, code: u32, class: Vmt) -> Target {
    (at(image, code), at(image, class.vmt), "vmt".into())
}

/// The method in a slot of a VMT without a known end.
pub fn endless(image: usize, code: u32, class: Vmt) -> Target {
    let path = "vmt, end unknown".into();
    (at(image, code), at(image, class.vmt), path)
}

pub fn open(causes: &[OpenCause]) -> Bound {
    Bound::Open(
        causes
            .iter()
            .fold(OpenSet::CLOSED, |set, &cause| set.with(cause)),
    )
}

/// An answer that supposes nothing.
pub fn seen(targets: &[Target], bound: Bound) -> Seen {
    Seen {
        targets: targets.to_vec(),
        bound,
        program: NOTHING,
    }
}

/// The last structure of the image, so that every table before it has an end.
pub fn close(package: &mut Package) -> Vmt {
    package.class(Class {
        name: b"TObject",
        ..Class::default()
    })
}
