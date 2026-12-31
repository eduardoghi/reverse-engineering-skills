#![forbid(unsafe_code)]

//! The work charged to the parent budget depends on the image and on the
//! query alone. Each build of a hash map draws new keys, so repeated builds
//! in one process visit its entries in different orders, as separate
//! processes do.

use bpl_xref::analysis::Analysis;
use bpl_xref::dataflow::EAX;
use bpl_xref::values::{Location, Point, ValueQuery};
use bpl_xref::{Budget, ClassIndex, CodeIndex, ExportTable, ImportTable, Limits, PeView, Va};

#[path = "support/table_images.rs"]
mod table_images;
use table_images::*;

const BUILDS: usize = 64;
const STRIDE: u32 = 16;

/// Aligned prologues every 16 bytes, each after padding.
fn image_with_many_starts() -> Vec<u8> {
    let mut text = Text::new();
    for offset in (0..TEXT_RAW as u32).step_by(STRIDE as usize) {
        text.at(
            TEXT_RVA + offset,
            &[0x55, 0x8b, 0xec, 0x33, 0xc0, 0x5d, 0xc3],
        );
    }
    image(&text, None)
}

fn limits(work: u64) -> Limits {
    Limits {
        work,
        ..Limits::default()
    }
}

fn index_under(data: &[u8], work: u64) -> (Option<usize>, u64) {
    let mut budget = Budget::new(limits(work));
    let built = (|| {
        let view = PeView::parse(data, &mut budget)?;
        let exports = ExportTable::parse(&view, &mut budget)?;
        let imports = ImportTable::parse(&view, &mut budget)?;
        let classes = ClassIndex::discover(&view, &mut budget)?;
        let index = CodeIndex::build(&view, &exports, &imports, &classes, &mut budget)?;
        Ok::<_, bpl_xref::Error>(index.starts().len())
    })();
    (built.ok(), budget.used().work)
}

#[test]
fn every_build_of_the_index_charges_the_same_work() {
    let data = image_with_many_starts();
    let (starts, work) = index_under(&data, u64::MAX);
    assert_eq!(starts, Some(TEXT_RAW / STRIDE as usize));
    for _ in 0..BUILDS {
        assert_eq!(index_under(&data, u64::MAX), (starts, work));
    }
}

#[test]
fn the_index_refuses_at_one_exact_limit() {
    let data = image_with_many_starts();
    let (starts, work) = index_under(&data, u64::MAX);
    for _ in 0..BUILDS {
        assert_eq!(index_under(&data, work), (starts, work));
        assert_eq!(index_under(&data, work - 1).0, None);
    }
}

/// The answers of one value query per start, or the refusal, under a parent
/// budget with `work`.
fn values_under(data: &[u8], work: u64) -> String {
    let mut budget = Budget::new(limits(work));
    let Ok(view) = PeView::parse(data, &mut budget) else {
        return "parse refused".to_owned();
    };
    let queries: Vec<ValueQuery> = (0..TEXT_RAW as u32)
        .step_by(STRIDE as usize)
        .map(|offset| {
            let function = Va(u64::from(BASE + TEXT_RVA + offset));
            ValueQuery {
                function,
                point: Point::Before(function),
                location: Location::Reg(EAX),
            }
        })
        .collect();
    let mut analysis = Analysis::new(&view, &mut budget);
    match analysis.values(&queries) {
        Ok(values) => values
            .answers
            .iter()
            .map(|answer| format!("{:?};", answer.evidence()))
            .collect(),
        Err(error) => format!("{error}"),
    }
}

/// At a limit that gives the answers of a run without limit and is refused
/// them one unit below, every run gives the same outcome.
#[test]
fn a_query_at_the_margin_of_the_parent_has_one_outcome() {
    let data = image_with_many_starts();
    let free = values_under(&data, u64::MAX);
    let (mut low, mut high) = (0u64, Limits::default().work);
    assert_eq!(values_under(&data, high), free);
    while high - low > 1 {
        let middle = low + (high - low) / 2;
        if values_under(&data, middle) == free {
            high = middle;
        } else {
            low = middle;
        }
    }
    let below = values_under(&data, high - 1);
    assert_ne!(below, free);
    for _ in 0..BUILDS {
        assert_eq!(values_under(&data, high), free);
        assert_eq!(values_under(&data, high - 1), below);
    }
}
