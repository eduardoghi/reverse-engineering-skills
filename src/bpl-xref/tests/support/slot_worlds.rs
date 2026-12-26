//! The classes of synthetic files and a reader of their slots, with what the
//! tests see of an answer, shared by the tests of the slots.

#![allow(dead_code)]

use bpl_xref::classes::{ClassId, ClassWorld, OpenCause, OpenSet};
use bpl_xref::images::{ImageSet, ImageVa};
use bpl_xref::interfaces::{InterfaceId, InterfaceKey, InterfaceWorld};
use bpl_xref::program::{ProgramSet, Supposition};
use bpl_xref::slots::{Bound, Path, Receiver, SlotReader, SlotTarget};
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
    pub interfaces: &'w InterfaceWorld<'a>,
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
    let interfaces = &InterfaceWorld::build(classes, &mut budget).unwrap();
    let reader = SlotReader::new(classes, interfaces, &mut budget).unwrap();
    check(Worlds {
        classes,
        interfaces,
        reader,
    })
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
            (code, class, path(self.classes, target))
        });
        Seen {
            targets: targets.collect(),
            bound: answer.bound,
            program: answer.program,
        }
    }

    /// How many targets a slot has and how many tables do not have it.
    pub fn counts(&mut self, receiver: Receiver<'_>, offset: i32) -> (usize, usize) {
        let answer = self
            .reader
            .targets(receiver, offset, &mut Budget::default())
            .unwrap();
        (answer.targets.len(), answer.lacking)
    }

    pub fn kind(&self, image: usize, info: u32) -> InterfaceId {
        let found = self
            .interfaces
            .find(at(image, info), &mut Budget::default());
        found.unwrap().unwrap()
    }

    /// Asks for a slot of the interface with this type info.
    pub fn typed(&mut self, image: usize, info: u32, offset: i32) -> Seen {
        let key = InterfaceKey::Type(self.kind(image, info));
        self.ask(Receiver::Interface(key), offset)
    }

    pub fn below(&mut self, image: usize, class: Vmt, offset: i32) -> Seen {
        self.ask(Receiver::Below(self.class(image, class)), offset)
    }

    pub fn exactly(&mut self, image: usize, class: Vmt, offset: i32) -> Seen {
        self.ask(Receiver::Exactly(self.class(image, class)), offset)
    }
}

fn path(classes: &ClassWorld<'_, '_>, target: &SlotTarget) -> String {
    let path = match target.path {
        Path::Vmt => "vmt".to_owned(),
        Path::Interface { entry } => format!("interface {entry}"),
        Path::Virtual { of, entry, slot } => {
            format!("virtual {slot:#x} of {:#x} {entry}", classes.vmt(of).va.0)
        }
        Path::Unadjusted { entry } => format!("unadjusted {entry}"),
        Path::Stub { entry } => format!("stub {entry}"),
    };
    let end = if target.bounded { "" } else { ", end unknown" };
    path + end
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

/// A target by another path, as `path` writes it.
pub fn by(path: &str, image: usize, code: u32, class: Vmt) -> Target {
    (at(image, code), at(image, class.vmt), path.into())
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
